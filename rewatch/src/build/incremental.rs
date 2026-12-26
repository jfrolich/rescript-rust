//! Incremental builds for the in-process compiler.
//!
//! In-process builds keep no compiler artifacts on disk, so a new process
//! knows nothing about the previous build except its outputs: the JavaScript
//! files and each package's build record in [`super::state_db`]. Besides
//! timestamps, the record keeps for every module:
//!
//! - the digest of what other modules can read of it (its signature and JS
//!   metadata, see `ModuleRegistry::interface_digest`), and per top-level
//!   item (`rescript_compiler::cmi::item_deps`);
//! - for every unit its compile read (the units the compiler loaded, not the
//!   syntactic dependencies), that unit's digest then, and which of its
//!   items the compile read with their combined digest. The items read come
//!   from the typed tree, closed over the declarations they reach and over
//!   module aliases; `open`, `include` and whole-module uses read all items.
//!
//! A module is stale when its own sources or configuration changed since its
//! JavaScript was written, when a module it references is new, or when an
//! item it read of another unit now has a different digest. A build then
//! compiles in rounds:
//!
//! - the modules to write compile and write their JavaScript;
//! - support modules, their unchanged dependencies, compile without rendering
//!   or writing JavaScript: the registry needs their signatures and backend
//!   metadata, which nothing on disk records;
//! - once a round is done, the modules that read an item that changed are
//!   written in the next round (see [`next_round`]). An edit that keeps a
//!   module's interface recompiles only that module, and one that changes
//!   some items only the modules that read those.
//!
//! Every other module is not compiled, nor parsed. A watcher builds the same
//! way: it records each build as it finishes and starts the next one from
//! that record (`build::record_and_release`).
//!
//! The warnings of the previous build are recorded with it and reported again
//! for the modules that are not recompiled, as the build does for any module
//! it does not recompile.

use super::build_types::{BuildCommandState, Module, PendingReads, SourceType};
use super::packages::Package;
use super::state_db::{self, ItemDigests, ModuleRow, PackageState, SourceDeps, UnitReads};
use crate::config::Config;
use ahash::{AHashMap, AHashSet};
use rayon::prelude::*;
use rescript_compiler::binary_ast::Dependencies;
use rescript_compiler::cmi::item_deps::{self, ItemKey};
use rescript_compiler::name::Name;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::MutexGuard;
use std::time::SystemTime;

/// What one package's database recorded about the previous build.
#[derive(Debug, Default)]
pub struct PackageRecord {
    /// The record as read, to write back only what changed.
    pub state: PackageState,
    /// When the previous build started, if it finished without errors.
    pub clean_build_started_at: Option<SystemTime>,
    /// Each module's recorded source paths, sorted.
    pub sources: AHashMap<String, Vec<PathBuf>>,
}

impl PackageRecord {
    pub fn new(state: PackageState) -> Self {
        let clean_build_started_at = (state.meta.get(state_db::META_BUILD_OK).map(String::as_str)
            == Some("1"))
        .then(|| state_db::meta_time(&state.meta, state_db::META_BUILD_STARTED_AT))
        .flatten();
        let mut sources: AHashMap<String, Vec<PathBuf>> = AHashMap::new();
        for (path, module) in &state.sources {
            sources.entry(module.clone()).or_default().push(path.clone());
        }
        for paths in sources.values_mut() {
            paths.sort();
        }
        Self {
            state,
            clean_build_started_at,
            sources,
        }
    }

    fn js_confirmed_at(&self, module_name: &str) -> Option<SystemTime> {
        self.state.modules.get(module_name)?.js_confirmed_at
    }
}

/// The previous in-process build, as recorded by the package databases.
#[derive(Debug, Default)]
pub struct PreviousInProcessBuild {
    pub packages: AHashMap<String, PackageRecord>,
}

/// A unit's interface digest (its whole-unit item digest) with its item
/// digests, shared so lookups do not copy the map.
type UnitDigest = (u64, std::sync::Arc<ItemDigests>);

fn whole_and_items(items: ItemDigests) -> UnitDigest {
    (items[item_deps::WHOLE], std::sync::Arc::new(items))
}

/// The interface and item digests of registered modules, computed once for
/// a set of lookups.
pub struct UnitDigests {
    registry: rescript_compiler::cmi::persistent_env::ModuleRegistry,
    /// One cell per module of the build, so parallel lookups (recording
    /// reads every module's imports) take no lock.
    cache: AHashMap<String, std::sync::OnceLock<Option<UnitDigest>>>,
    /// The other units looked up (not modules of the build).
    other: std::sync::Mutex<AHashMap<String, Option<UnitDigest>>>,
    /// The recorded interface digests of the modules this build loaded from
    /// their stored interface instead of compiling: what was recorded with
    /// that interface, so they need not be decoded and hashed again.
    recorded: AHashMap<String, u64>,
}

impl UnitDigests {
    pub fn new(build_state: &BuildCommandState) -> Self {
        let recorded = build_state
            .loaded_modules
            .iter()
            .filter(|module_name| !build_state.compiled_modules.contains(*module_name))
            .filter_map(|module_name| {
                Some((
                    module_name.clone(),
                    recorded_row(build_state, module_name)?.interface_digest?,
                ))
            })
            .collect();
        // The digests the scheduler computed of modules whose registration
        // has not changed since are those of this snapshot.
        let registry = build_state.snapshot_module_registry();
        let published = build_state.published_item_digests.lock().unwrap();
        let cache = build_state
            .modules
            .keys()
            .map(|module_name| {
                let cell = match published.get(module_name) {
                    Some(items) => std::sync::OnceLock::from(Some((items[item_deps::WHOLE], items.clone()))),
                    None => std::sync::OnceLock::new(),
                };
                (module_name.clone(), cell)
            })
            .collect();
        drop(published);
        Self {
            registry,
            cache,
            other: std::sync::Mutex::new(AHashMap::new()),
            recorded,
        }
    }

    /// [`UnitDigests::new`], with the digests of the modules this build
    /// compiled computed up front, in parallel.
    pub fn of_compiled(build_state: &BuildCommandState) -> Self {
        let digests = Self::new(build_state);
        build_state.compiled_modules.par_iter().for_each(|module_name| {
            digests.get(module_name);
        });
        digests
    }

    /// The module's interface digest: the recorded one for a module loaded
    /// from its stored interface, `None` when it is not registered.
    pub fn whole(&self, module_name: &str) -> Option<u64> {
        if let Some(digest) = self.recorded.get(module_name) {
            return Some(*digest);
        }
        Some(self.get(module_name)?.0)
    }

    /// What the inlinable bodies of the items in `resolved` refer to (see
    /// `ModuleRegistry::lambda_reads`), with every module's JS metadata final.
    pub fn lambda_reads(&self, resolved: &item_deps::ResolvedReads) -> item_deps::ResolvedReads {
        self.registry.lambda_reads(resolved)
    }

    /// The module's interface encoded for storage, as its extras (`None` for
    /// none) and core.
    pub fn encode_parts(&self, module_name: &str) -> Option<(Option<Vec<u8>>, Vec<u8>)> {
        self.registry.encode_stored_module_parts(module_name)
    }

    /// The module's interface digest and item digests, `None` when it is not
    /// registered.
    pub fn get(&self, module_name: &str) -> Option<UnitDigest> {
        let compute = || self.registry.item_digests(module_name).map(whole_and_items);
        if let Some(cell) = self.cache.get(module_name) {
            return cell.get_or_init(compute).clone();
        }
        if let Some(known) = self.other.lock().unwrap().get(module_name) {
            return known.clone();
        }
        let computed = compute();
        self.other
            .lock()
            .unwrap()
            .insert(module_name.to_string(), computed.clone());
        computed
    }
}

/// The files the sources of `package_name` compile to under the current
/// configuration, relative to the package: the JavaScript of every package
/// spec and, with genType on, the generated TypeScript. Kept in the record so
/// a later build can remove what a configuration change made obsolete (see
/// `clean::remove_obsolete_outputs`).
pub fn expected_outputs(build_state: &BuildCommandState, package_name: &str) -> Vec<String> {
    let Some(package) = build_state.get_package(package_name) else {
        return Vec::new();
    };
    let root_config = build_state.get_root_config();
    let gentype_extension = package.config.gentype_config.as_ref().map(|gentype| {
        gentype
            .generated_file_extension
            .as_deref()
            .unwrap_or(".gen.tsx")
            .to_string()
    });
    let mut outputs = Vec::new();
    for module in build_state.modules.values() {
        if module.package_name != package_name {
            continue;
        }
        let SourceType::SourceFile(source_file) = &module.source_type else {
            continue;
        };
        let source = &source_file.implementation.path;
        for target in super::compile::js_output_targets_for_source(package, source, root_config) {
            if let Ok(relative) = target.path.strip_prefix(&package.path) {
                outputs.push(relative.to_string_lossy().into_owned());
            }
        }
        if let (Some(extension), Some(stem)) = (&gentype_extension, source.file_stem()) {
            let file = source.with_file_name(format!("{}{extension}", stem.to_string_lossy()));
            outputs.push(file.to_string_lossy().into_owned());
        }
    }
    outputs.sort();
    outputs.dedup();
    outputs
}

/// The build record to save for `package` after this build.
pub fn current_record(
    build_state: &BuildCommandState,
    compiles: &CompileRecords,
    package_name: &str,
    digests: &UnitDigests,
) -> PackageState {
    let mut record = PackageState::default();
    let previous = build_state
        .previous_in_process
        .as_ref()
        .and_then(|previous| previous.packages.get(package_name));
    let changed =
        previous.and_then(|previous| changed_modules(build_state, compiles, package_name, previous));
    record.partial = changed.is_some();
    let outputs = match previous
        .filter(|previous| record.partial && outputs_as_recorded(build_state, package_name, previous))
    {
        Some(previous) => previous
            .state
            .meta
            .get(state_db::META_OUTPUTS)
            .cloned()
            .unwrap_or_default(),
        None => expected_outputs(build_state, package_name).join("\n"),
    };
    record.meta.insert(state_db::META_OUTPUTS.to_string(), outputs);
    if build_state
        .get_package(package_name)
        .is_some_and(|package| package.is_root)
    {
        record
            .meta
            .insert(META_MODULE_SET.to_string(), module_set_digest(build_state));
    }
    if let Some(started) = build_state.build_run.started_at() {
        record.meta.insert(
            state_db::META_BUILD_STARTED_AT.to_string(),
            state_db::nanos_from_time(started).to_string(),
        );
        record.meta.insert(
            state_db::META_BUILD_OK.to_string(),
            if build_state.build_run.succeeded() {
                "1"
            } else {
                "0"
            }
            .to_string(),
        );
    }
    // The interfaces of the modules this build compiled, where they differ
    // from the stored ones (by content: the interface digest leaves out
    // locations, which the stored interface keeps).
    let stored = build_state
        .previous_in_process
        .as_ref()
        .and_then(|previous| previous.packages.get(package_name))
        .map(|record| &record.state.stored_interfaces);
    record.interface_updates = build_state
        .compiled_modules
        .par_iter()
        .filter(|module_name| {
            build_state
                .get_module(module_name)
                .is_some_and(|module| module.package_name == package_name && !module.compile_dirty)
        })
        .filter_map(|module_name| {
            // Encoded when the module completed, unless its registration
            // changed since.
            let prepared = build_state
                .prepared_interfaces
                .lock()
                .unwrap()
                .remove(module_name);
            let interface = match prepared {
                Some(interface) => interface,
                None => {
                    let (extras, core) = digests.encode_parts(module_name)?;
                    state_db::StoredInterface::new(extras, core)
                }
            };
            if stored.and_then(|stored| stored.get(module_name)) == Some(&interface.hash) {
                return None;
            }
            Some((module_name.clone(), interface))
        })
        .collect::<Vec<_>>()
        .into_iter()
        .collect();
    let mut written: AHashMap<&String, WrittenRecord> = build_state
        .modules
        .par_iter()
        .filter(|(_, module)| module.package_name == package_name)
        .filter_map(|(module_name, _)| {
            Some((
                module_name,
                written_interface(build_state, compiles, module_name, digests)?,
            ))
        })
        .collect::<Vec<_>>()
        .into_iter()
        .collect();
    let modules: Box<dyn Iterator<Item = (&String, &Module)>> = match &changed {
        Some(changed) => Box::new(
            changed
                .iter()
                .filter_map(|module_name| build_state.modules.get_key_value(*module_name)),
        ),
        None => Box::new(build_state.modules.iter()),
    };
    let warned_files = build_state.warned_files.lock().unwrap();
    for (module_name, module) in modules {
        if module.package_name != package_name {
            continue;
        }
        let SourceType::SourceFile(source_file) = &module.source_type else {
            continue;
        };
        if !record.partial {
            record
                .sources
                .insert(source_file.implementation.path.clone(), module_name.clone());
            if let Some(interface) = &source_file.interface {
                record.sources.insert(interface.path.clone(), module_name.clone());
            }
        }
        // A module this build did not write keeps what its last written
        // compile read and published, with the imports this build checked
        // item by item brought up to date.
        let (interface_digest, imports) = match written.remove(module_name) {
            Some(written) => {
                record.reads_updates.insert(module_name.clone(), written.reads);
                record.items_updates.insert(module_name.clone(), written.items);
                (
                    Some(written.digest),
                    Some(state_db::Imports::new(written.imports)),
                )
            }
            None => recorded_row(build_state, module_name)
                .filter(|_| !build_state.written_modules.contains(module_name))
                .map_or((None, None), |row| {
                    let verified = &compiles.verified_imports;
                    let imports = row
                        .imports
                        .as_ref()
                        .map(|imports| match verified.get(module_name) {
                            // Unchanged: keep the recorded (possibly undecoded) row.
                            None => imports.clone(),
                            Some(units) => state_db::Imports::new(
                                imports
                                    .list()
                                    .iter()
                                    .map(|(unit, digest)| {
                                        (unit.clone(), units.get(unit).copied().unwrap_or(*digest))
                                    })
                                    .collect(),
                            ),
                        });
                    (row.interface_digest, imports)
                }),
        };
        // A module that is still dirty was stale but not compiled (a failed
        // module, or one depending on it): what it records must not make it
        // look up to date to the next build.
        let invalidated = build_state.invalidated_modules.contains(module_name) || module.compile_dirty;
        let (interface_digest, imports) = if invalidated {
            (None, None)
        } else {
            (interface_digest, imports)
        };
        let row = ModuleRow {
            js_confirmed_at: (!invalidated)
                .then(|| build_state.js_confirmed_at.get(module_name).copied())
                .flatten(),
            implementation_warnings: source_file.implementation.compile_warnings.clone(),
            interface_warnings: source_file
                .interface
                .as_ref()
                .and_then(|interface| interface.compile_warnings.clone()),
            warned_files: warned_files.get(module_name).map(|files| {
                let files: Vec<_> = files.iter().map(|file| file.to_string_lossy()).collect();
                files.join("\n")
            }),
            interface_digest,
            imports,
        };
        if record.partial
            && previous.and_then(|previous| previous.state.modules.get(module_name)) == Some(&row)
        {
            continue;
        }
        record.modules.insert(module_name.clone(), row);
    }
    let in_memory_deps = &compiles.in_memory_deps;
    // A partial record sets the rows of the sources this build parsed; the
    // others are as recorded.
    let parsed: Option<AHashSet<String>> = record.partial.then(|| {
        build_state
            .stored_asts
            .lock()
            .unwrap()
            .keys()
            .filter_map(|key| Some(key.rsplit_once(':')?.0.to_string()))
            // Successful compiles consume their ASTs. Their parse flags and
            // declaration availability must still replace the stored row.
            .chain(build_state.compiled_modules.iter().cloned())
            .collect()
    });
    let modules: Box<dyn Iterator<Item = (&String, &Module)>> = match &parsed {
        Some(parsed) => Box::new(
            parsed
                .iter()
                .filter_map(|module_name| build_state.modules.get_key_value(module_name)),
        ),
        None => Box::new(build_state.modules.iter()),
    };
    for (module_name, module) in modules {
        if module.package_name != package_name {
            continue;
        }
        let SourceType::SourceFile(source_file) = &module.source_type else {
            continue;
        };
        let kinds: &[&str] = if source_file.interface.is_some() {
            &["impl", "intf"]
        } else {
            &["impl"]
        };
        for kind in kinds {
            let key = format!("{module_name}:{kind}");
            // A partial record keeps the rows of sources not parsed since
            // they were recorded (same modification time).
            if record.partial
                && !build_state.compiled_modules.contains(module_name)
                && let Some(previous) = previous.and_then(|previous| previous.state.deps.get(&key))
                && source_mtime(build_state, &key) == Some(previous.mtime)
            {
                continue;
            }
            let row = match (in_memory_deps.get(&key), source_mtime(build_state, &key)) {
                (Some(deps), Some(mtime)) => Some(SourceDeps {
                    mtime,
                    deps: deps.iter().cloned().collect(),
                    gentype_annotations: source_file.gentype_annotations[usize::from(*kind == "intf")]
                        .unwrap_or(true),
                    gentype_declarations: if build_state.packages[package_name]
                        .config
                        .gentype_config
                        .is_none()
                    {
                        false
                    } else if build_state.compiled_modules.contains(module_name) {
                        build_state.gentype_needed.as_ref()
                            .is_none_or(|needed| needed.contains(module_name))
                            && rescript_compiler::gentype::main::has_type_declarations_for_module(module_name)
                    } else {
                        previous
                            .and_then(|p| p.state.deps.get(&key))
                            .is_some_and(|row| row.gentype_declarations)
                    },
                }),
                // Not parsed in this build: the recorded row still holds.
                _ => previous.and_then(|previous| previous.state.deps.get(&key).cloned()),
            };
            if let Some(row) = row {
                record.deps.insert(key, row);
            }
        }
    }
    record.parse_warnings = build_state
        .parse_warnings
        .lock()
        .unwrap()
        .iter()
        .filter(|(_, (package, _))| package == package_name)
        .map(|(key, (_, text))| (key.clone(), text.clone()))
        .collect::<BTreeMap<_, _>>();
    record
}

/// Whether `package_name`'s outputs are those `previous` recorded, for a
/// partial record (the same sources): the outputs follow from the sources
/// and the package's and root configuration, so they are the same when
/// neither configuration changed since the recorded build started.
fn outputs_as_recorded(
    build_state: &BuildCommandState,
    package_name: &str,
    previous: &PackageRecord,
) -> bool {
    let Some(started) = previous.clean_build_started_at else {
        return false;
    };
    let Some(package) = build_state.get_package(package_name) else {
        return false;
    };
    [&build_state.get_root_config().path, &package.config.path]
        .into_iter()
        .all(|config| mtime(config).is_some_and(|modified| modified < started))
        && previous.state.meta.contains_key(state_db::META_OUTPUTS)
}

/// For a build that kept `package_name`'s sources as `previous` recorded
/// them, the modules of the package whose recorded row may differ
/// from `previous`: those this build compiled, wrote, invalidated or left
/// dirty, those whose imports it verified, and those without a recorded
/// row. Every other module's row is the recorded one: the build restored its
/// warnings and confirmation time and kept its digests. `None` when the
/// whole record must be rebuilt (changed sources).
fn changed_modules<'a>(
    build_state: &'a BuildCommandState,
    compiles: &CompileRecords,
    package_name: &str,
    previous: &PackageRecord,
) -> Option<AHashSet<&'a String>> {
    let mut source_count = 0;
    let mut changed = AHashSet::new();
    for (module_name, module) in build_state.modules.iter() {
        if module.package_name != package_name || !matches!(module.source_type, SourceType::SourceFile(_)) {
            continue;
        }
        if !recorded_as_is(module_name, module, Some(previous)) {
            return None;
        }
        source_count += source_paths(module).map_or(0, |paths| paths.len());
        if module.compile_dirty || !previous.state.modules.contains_key(module_name) {
            changed.insert(module_name);
        }
    }
    if source_count != previous.state.sources.len() {
        return None;
    }
    let verified = &compiles.verified_imports;
    for set in [
        &build_state.written_modules,
        &build_state.compiled_modules,
        &build_state.invalidated_modules,
    ] {
        changed.extend(set.iter().filter(|module_name| {
            build_state
                .get_module(module_name)
                .is_some_and(|module| module.package_name == package_name)
        }));
    }
    changed.extend(verified.keys().filter_map(|module_name| {
        let (key, module) = build_state.modules.get_key_value(module_name)?;
        (module.package_name == package_name).then_some(key)
    }));
    Some(changed)
}

/// The saved parse warnings, restored for a build that parses nothing:
/// recorded for the next build record and appended to each package's log.
/// Returns them for printing.
pub fn restore_parse_warnings(build_state: &BuildCommandState) -> String {
    let Some(previous) = build_state.previous_in_process.as_ref() else {
        return String::new();
    };
    let mut packages: Vec<&String> = previous.packages.keys().collect();
    packages.sort();
    let mut all = String::new();
    let mut recorded = build_state.parse_warnings.lock().unwrap();
    for package_name in packages {
        let Some(package) = build_state.get_package(package_name) else {
            continue;
        };
        for (key, text) in &previous.packages[package_name].state.parse_warnings {
            super::logs::append(package, text);
            recorded.insert(key.clone(), (package_name.clone(), text.clone()));
            all.push_str(text);
        }
    }
    all
}

/// Report the saved warnings of the modules in `up_to_date` again.
fn restore_warnings(build_state: &mut BuildCommandState, up_to_date: &dyn Fn(&str) -> bool) {
    let Some(previous) = build_state.previous_in_process.as_ref() else {
        return;
    };
    let mut warned_files = build_state.warned_files.lock().unwrap();
    for (module_name, module) in build_state.build_state.modules.iter_mut() {
        if !up_to_date(module_name) {
            continue;
        }
        let Some(stored) = previous
            .packages
            .get(&module.package_name)
            .and_then(|record| record.state.modules.get(module_name))
        else {
            continue;
        };
        let SourceType::SourceFile(source_file) = &mut module.source_type else {
            continue;
        };
        source_file.implementation.compile_warnings = stored.implementation_warnings.clone();
        if let Some(interface) = source_file.interface.as_mut() {
            interface.compile_warnings = stored.interface_warnings.clone();
        }
        if let Some(files) = &stored.warned_files {
            let files = files.lines().map(PathBuf::from).collect();
            warned_files.insert(module_name.clone(), files);
        }
    }
}

/// Mark for this build the modules whose kept warnings give a place in a file that
/// is parsed again: the place and the quoted source are out of date. For a build in
/// a process that has the state of the last one; [`plan`] sees such a file as an
/// input of the module. Cost: one test without such a warning, else O(modules).
pub fn mark_outdated_warnings(build_state: &mut BuildCommandState) {
    let warned_files = std::mem::take(build_state.warned_files.get_mut().unwrap());
    if warned_files.is_empty() {
        return;
    }
    let mut changed: AHashSet<PathBuf> = AHashSet::new();
    for module in build_state.modules.values() {
        let SourceType::SourceFile(source) = &module.source_type else {
            continue;
        };
        let package = &build_state.packages[&module.package_name];
        let interface = source.interface.as_ref();
        let interface = interface.map(|interface| (interface.parse_dirty, &interface.path));
        let implementation = (
            source.implementation.parse_dirty,
            &source.implementation.path,
        );
        for (parse_dirty, path) in [implementation].into_iter().chain(interface) {
            if parse_dirty {
                changed.insert(crate::helpers::ocaml_absname(&package.path.join(path)));
            }
        }
    }
    for (module_name, files) in &warned_files {
        if files.iter().any(|file| changed.contains(file))
            && let Some(module) = build_state.build_state.modules.get_mut(module_name)
            && let SourceType::SourceFile(source) = &mut module.source_type
        {
            source.implementation.parse_dirty = true;
            if let Some(interface) = source.interface.as_mut() {
                interface.parse_dirty = true;
            }
        }
    }
    *build_state.warned_files.get_mut().unwrap() = warned_files;
}

/// The source files of a module, keyed `Module:impl` / `Module:intf`, with
/// their paths relative to the package.
fn source_keys<'a>(module_name: &str, module: &'a Module) -> Vec<(String, &'a Path)> {
    let SourceType::SourceFile(source_file) = &module.source_type else {
        return Vec::new();
    };
    let mut keys = vec![(
        format!("{module_name}:impl"),
        source_file.implementation.path.as_path(),
    )];
    if let Some(interface) = &source_file.interface {
        keys.push((format!("{module_name}:intf"), interface.path.as_path()));
    }
    keys
}

/// The modification time of a source file, keyed `Module:impl` /
/// `Module:intf`, as source discovery or the watcher last read it. Nothing
/// updates it while a build runs, so it is the time the source had when
/// the build started; it is recorded with the source's dependencies.
fn source_mtime(build_state: &BuildCommandState, key: &str) -> Option<i64> {
    let (module_name, kind) = key.rsplit_once(':')?;
    let SourceType::SourceFile(source_file) = &build_state.modules.get(module_name)?.source_type else {
        return None;
    };
    let time = match kind {
        "impl" => source_file.implementation.last_modified,
        "intf" => source_file.interface.as_ref()?.last_modified,
        _ => return None,
    };
    Some(state_db::nanos_from_time(time))
}

/// Whether a module's implementation or interface is marked for parsing.
fn marked_for_parsing(module: &Module) -> bool {
    match &module.source_type {
        SourceType::SourceFile(source_file) => {
            source_file.implementation.parse_dirty
                || source_file
                    .interface
                    .as_ref()
                    .is_some_and(|interface| interface.parse_dirty)
        }
        SourceType::MlMap(_) => false,
    }
}

/// Use the recorded module references of every source file that has not
/// changed since it was last parsed, and mark the others for parsing.
///
/// Once the module graph is known (every build after a watch session's
/// first), each module keeps its resolved dependencies, and the record
/// holds the modification time of every source as the session knows it: a
/// source's time changes only through an edit the watcher reported, which
/// marks the source for parsing. Only the sources marked for parsing are
/// then compared with the record; one whose recorded row is current (a
/// source parsed again only to repeat its warnings) is not parsed again.
pub fn seed_recorded_deps(build_state: &mut BuildCommandState) {
    let Some(previous) = build_state.previous_in_process.as_ref() else {
        return;
    };
    let graph_known = build_state.deps_initialized;
    let mut seeded = Vec::new();
    let mut current = Vec::new();
    let mut to_parse = AHashSet::new();
    for (module_name, module) in build_state.build_state.modules.iter() {
        if graph_known && !marked_for_parsing(module) {
            continue;
        }
        let keys = source_keys(module_name, module);
        if keys.is_empty() {
            continue;
        }
        let record = previous.packages.get(&module.package_name);
        let recorded: Option<Vec<(String, &SourceDeps)>> = keys
            .iter()
            .map(|(key, _)| {
                let row = record?.state.deps.get(key)?;
                (source_mtime(build_state, key) == Some(row.mtime)).then(|| (key.clone(), row))
            })
            .collect();
        match recorded {
            Some(_) if graph_known => current.push(module_name.clone()),
            Some(rows) => seeded.extend(rows),
            None => {
                to_parse.insert(module_name.clone());
            }
        }
    }
    if graph_known {
        // The plan decides what compiles.
        for module_name in current {
            if let Some(module) = build_state.build_state.modules.get_mut(&module_name)
                && let SourceType::SourceFile(source_file) = &mut module.source_type
            {
                source_file.implementation.parse_dirty = false;
                if let Some(interface) = source_file.interface.as_mut() {
                    interface.parse_dirty = false;
                }
            }
        }
        return;
    }
    {
        let mut in_memory_deps = build_state.in_memory_deps.lock().unwrap();
        for (key, row) in seeded {
            if let Some((name, kind)) = key.rsplit_once(':')
                && let Some(module) = build_state.build_state.modules.get_mut(name)
                && let SourceType::SourceFile(source) = &mut module.source_type
            {
                source.gentype_annotations[usize::from(kind == "intf")] = Some(row.gentype_annotations);
            }
            in_memory_deps.insert(key, row.deps.iter().cloned().collect());
        }
    }
    for (module_name, module) in build_state.build_state.modules.iter_mut() {
        let parse = to_parse.contains(module_name);
        if let SourceType::SourceFile(source_file) = &mut module.source_type {
            source_file.implementation.parse_dirty = parse;
            if let Some(interface) = source_file.interface.as_mut() {
                interface.parse_dirty = parse;
            }
        }
        module.compile_dirty = parse;
    }
}

/// The modules a compile of `stale` touches: those it compiles and writes,
/// and the support modules it compiles for the registry.
fn modules_to_compile(build_state: &BuildCommandState, stale: &AHashSet<String>) -> AHashSet<String> {
    assert!(
        build_state.incremental_plan,
        "planned before choosing what to parse"
    );
    // The dependents of a stale module are decided round by round, once its
    // new interface digest is known (see `next_round`).
    let mut universe = stale.clone();
    let support = support_modules(build_state, &universe);
    // Support modules with a stored interface are loaded, not parsed.
    let loadable = stored_loadable(build_state, stale, &support);
    universe.extend(
        support
            .into_iter()
            .filter(|module_name| !loadable.contains(module_name)),
    );
    universe
}

/// Of the support modules of a round, those whose stored interface can
/// stand in for compiling them: modules with a stored interface that are not
/// stale and do not depend, transitively, on a module the round compiles
/// (whose interface may still change). A stored interface is the one the
/// module's last compile published: it holds while the module's sources are
/// unchanged and no item it read changed, which is what not being stale
/// means.
pub fn stored_loadable(
    build_state: &BuildCommandState,
    round: &AHashSet<String>,
    support: &AHashSet<String>,
) -> AHashSet<String> {
    let Some(previous) = build_state.previous_in_process.as_ref() else {
        return AHashSet::new();
    };
    let downstream = downstream_of(build_state, round);
    support
        .iter()
        .filter(|module_name| {
            let Some(module) = build_state.get_module(module_name) else {
                return false;
            };
            !module.is_mlmap()
                && !module.compile_dirty
                && !downstream.contains(*module_name)
                && !build_state.compiled_modules.contains(*module_name)
                && previous
                    .packages
                    .get(&module.package_name)
                    .is_some_and(|record| record.state.stored_interfaces.contains_key(*module_name))
        })
        .cloned()
        .collect()
}

/// Load the stored interfaces of `modules` into the registry. Returns the
/// modules loaded; any other must be compiled.
pub fn load_stored(build_state: &BuildCommandState, modules: &AHashSet<String>) -> AHashSet<String> {
    if modules.is_empty() {
        return AHashSet::new();
    }
    let mut by_package: AHashMap<&str, Vec<&str>> = AHashMap::new();
    for module_name in modules {
        if let Some(module) = build_state.get_module(module_name) {
            by_package
                .entry(module.package_name.as_str())
                .or_default()
                .push(module_name.as_str());
        }
    }
    // Each module's extras (alias rewrites and GenType declarations) are
    // registered now; its core (signature and JS metadata) is read from the
    // database and decoded when a compile first looks the module up.
    let extras: Vec<(
        String,
        Option<Vec<u8>>,
        rescript_compiler::cmi::persistent_env::CoreFetcher,
    )> = by_package
        .into_iter()
        .collect::<Vec<_>>()
        .into_par_iter()
        .flat_map_iter(|(package_name, modules)| {
            let Some(package) = build_state.get_package(package_name) else {
                return Vec::new();
            };
            let mut extras = state_db::read_interface_extras(package, &modules);
            let cores = std::sync::Arc::new(state_db::InterfaceCores::new(package));
            let fetch: rescript_compiler::cmi::persistent_env::CoreFetcher =
                std::sync::Arc::new(move |module: &str| cores.read(module));
            modules
                .into_iter()
                .map(|module_name| (module_name.to_string(), extras.remove(module_name), fetch.clone()))
                .collect()
        })
        .collect();
    let mut loaded = AHashSet::new();
    let mut registry = build_state.module_registry.lock().unwrap();
    for (module_name, _, _) in &extras {
        build_state.forget_item_digests(module_name);
    }
    for (module_name, extras, fetch) in extras {
        let core = rescript_compiler::cmi::persistent_env::PendingCore::Fetch(fetch);
        if registry
            .register_stored_parts(&module_name, extras.as_deref(), core)
            .is_none()
        {
            continue;
        }
        loaded.insert(module_name);
    }
    log::debug!(
        "incremental build: loaded {} of {} stored interfaces",
        loaded.len(),
        modules.len()
    );
    loaded
}

/// Load the stored interfaces of those of `modules` that this build neither
/// compiled nor loaded, for tooling that type-checks a module against them
/// after the build. A build loads only the interfaces its compiles read: a
/// check with nothing stale loads none.
/// Cost: one pass over `modules`, and [`load_stored`] of those it keeps:
/// one database read of each one's extras; cores are read on first lookup.
pub fn load_stored_for_tooling(build_state: &mut BuildCommandState, modules: &AHashSet<String>) {
    let Some(previous) = build_state.previous_in_process.as_ref() else {
        return;
    };
    let missing: AHashSet<String> = modules
        .iter()
        .filter(|module_name| {
            build_state.get_module(module_name).is_some_and(|module| {
                !module.is_mlmap()
                    && !build_state.packages[&module.package_name].prebuilt
                    && !build_state.compiled_modules.contains(*module_name)
                    && !build_state.loaded_modules.contains(*module_name)
                    && previous
                        .packages
                        .get(&module.package_name)
                        .is_some_and(|record| record.state.stored_interfaces.contains_key(*module_name))
            })
        })
        .cloned()
        .collect();
    let loaded = load_stored(build_state, &missing);
    build_state.loaded_modules.extend(loaded);
}

/// Compute the module graph of a build that found everything up to date
/// (which returns before it computes the graph), from the module references
/// the record keeps for each source. Returns whether the graph is known:
/// not when a source changed since its references were recorded.
/// Cost: one file-system `stat` per source, then the graph's resolution
/// (`deps::get_deps`), linear in the modules and their references.
pub fn graph_from_record(build_state: &mut BuildCommandState) -> bool {
    if build_state.deps_initialized {
        return true;
    }
    if build_state.previous_in_process.is_none() {
        return false;
    }
    seed_recorded_deps(build_state);
    // The modules of a prebuilt package (the Belt snapshot) have no recorded
    // references; the graph resolves none for them either.
    let unrecorded = build_state
        .modules
        .values()
        .any(|module| match &module.source_type {
            _ if build_state.packages[&module.package_name].prebuilt => false,
            SourceType::SourceFile(source_file) => {
                source_file.implementation.parse_dirty
                    || source_file
                        .interface
                        .as_ref()
                        .is_some_and(|interface| interface.parse_dirty)
            }
            SourceType::MlMap(_) => false,
        });
    for module in build_state.build_state.modules.values_mut() {
        module.compile_dirty = false;
        if let SourceType::SourceFile(source_file) = &mut module.source_type {
            source_file.implementation.parse_dirty = false;
            if let Some(interface) = source_file.interface.as_mut() {
                interface.parse_dirty = false;
            }
        }
    }
    if unrecorded {
        return false;
    }
    let deleted = build_state.deleted_modules.clone();
    super::deps::get_deps(build_state, &deleted);
    true
}

/// The JS metadata recorded with `module_name`'s stored interface, `None`
/// when the previous build stored none.
///
/// A check-only build generates no code, so a module it checks has no JS
/// metadata of its own, while a unit's digests cover that metadata (see
/// `item_deps::item_digests`). Publishing the checked signature with the
/// recorded metadata makes an item's digest differ from the recorded one
/// exactly when its declaration changed, so only the modules that read a
/// changed declaration are checked again. Nothing reads the metadata itself:
/// only code generation does.
pub fn recorded_js_metadata(
    build_state: &BuildCommandState,
    module_name: &str,
) -> Option<rescript_compiler::cmi::persistent_env::InMemoryModuleInfo> {
    let module = build_state.get_module(module_name)?;
    build_state
        .previous_in_process
        .as_ref()?
        .packages
        .get(&module.package_name)?
        .state
        .stored_interfaces
        .get(module_name)?;
    let cores = build_state
        .recorded_cores
        .lock()
        .unwrap()
        .entry(module.package_name.clone())
        .or_insert_with(|| {
            let package = build_state.get_package(&module.package_name).expect("package");
            std::sync::Arc::new(state_db::InterfaceCores::new(package))
        })
        .clone();
    let core = cores.read(module_name)?;
    Some(rescript_compiler::cmi::stored_module::decode_core(&core)?.info)
}

/// Decode, in parallel, the stored interfaces of `loaded` that the last
/// compile of a module of `round` read (its recorded imports): the compiles
/// of the round would otherwise decode them one by one as they look them up.
pub fn decode_recorded_imports(
    build_state: &BuildCommandState,
    round: &AHashSet<String>,
    loaded: &AHashSet<String>,
) {
    let imports: AHashSet<&str> = round
        .iter()
        .filter_map(|module_name| recorded_row(build_state, module_name)?.imports.as_ref())
        .flat_map(state_db::Imports::list)
        .map(|(import, _)| import.as_str())
        .filter(|import| loaded.contains(*import))
        .collect();
    if imports.is_empty() {
        return;
    }
    let registry = build_state.snapshot_module_registry();
    imports
        .into_iter()
        .collect::<Vec<_>>()
        .into_par_iter()
        .for_each(|module_name| registry.decode_stored(module_name, None));
}

/// Closure growth is a compile input even when source and signature digests
/// are unchanged. Run after the incremental plan (which sets compile_dirty)
/// and before choosing the second parse round. Watch builds use it too.
/// Returns whether any newly required source still needs parsing.
pub fn mark_missing_gentype_declarations(build_state: &mut BuildCommandState) -> bool {
    let Some(needed) = &build_state.gentype_needed else {
        return false;
    };
    let mut reparse = false;
    let asts = build_state.stored_asts.lock().unwrap();
    for name in needed {
        let Some(module) = build_state.build_state.modules.get_mut(name) else {
            continue;
        };
        let SourceType::SourceFile(source) = &mut module.source_type else {
            continue;
        };
        if build_state.build_state.packages[&module.package_name]
            .config
            .gentype_config
            .is_none()
        {
            continue;
        }
        let available = if build_state.compiled_modules.contains(name) {
            rescript_compiler::gentype::main::has_type_declarations_for_module(name)
        } else {
            build_state
                .previous_in_process
                .as_ref()
                .and_then(|previous| previous.packages.get(&module.package_name))
                .and_then(|package| package.state.deps.get(&format!("{name}:impl")))
                .is_some_and(|row| row.gentype_declarations)
        };
        if available {
            continue;
        }
        module.compile_dirty = true;
        if !asts.contains_key(&format!("{name}:impl")) {
            source.implementation.parse_dirty = true;
            reparse = true;
        }
        if let Some(interface) = &mut source.interface
            && !asts.contains_key(&format!("{name}:intf"))
        {
            interface.parse_dirty = true;
            reparse = true;
        }
    }
    reparse
}

/// Parse an incremental build in two rounds: first the source files that
/// changed (the rest of the dependency graph is recorded), then, once the
/// plan is known, the unchanged modules it compiles. Every other module is
/// never parsed. Returns the parse warnings to report.
pub fn parse_and_plan(build_state: &mut BuildCommandState, inc: impl Fn() + Sync) -> anyhow::Result<String> {
    let mut warnings = super::parse::generate_asts(build_state, &inc, super::parse::ParseWarningLog::Append)?;
    let deleted_modules = build_state.deleted_modules.clone();
    super::deps::get_deps(build_state, &deleted_modules);
    super::deps::plan_gentype(build_state);
    plan(build_state);
    mark_missing_gentype_declarations(build_state);
    super::compile::mark_modules_with_deleted_deps_dirty(&mut build_state.build_state);
    let stale: AHashSet<String> = build_state
        .modules
        .iter()
        .filter(|(_, module)| module.compile_dirty)
        .map(|(module_name, _)| module_name.clone())
        .collect();
    let needed = modules_to_compile(build_state, &stale);
    let mut deferred_parse_dirty = Vec::new();
    {
        let stored_asts = build_state.stored_asts.lock().unwrap();
        // Skip already parsed warning sources only for this second round.
        // Their dirty flags must survive for subsequent watch builds.
        for (module_name, module) in build_state.build_state.modules.iter_mut() {
            if let SourceType::SourceFile(source_file) = &mut module.source_type {
                let implementation = source_file.implementation.parse_dirty
                    && stored_asts.contains_key(&format!("{module_name}:impl"));
                let interface = source_file.interface.as_ref().is_some_and(|interface| {
                    interface.parse_dirty
                        && stored_asts.contains_key(&format!("{module_name}:intf"))
                });
                if implementation || interface {
                    deferred_parse_dirty.push((module_name.clone(), implementation, interface));
                    if implementation {
                        source_file.implementation.parse_dirty = false;
                    }
                    if interface {
                        source_file.interface.as_mut().unwrap().parse_dirty = false;
                    }
                }
            }
        }
        let unparsed: Vec<String> = needed
            .into_iter()
            .filter(|module_name| !stored_asts.contains_key(&format!("{module_name}:impl")))
            .collect();
        drop(stored_asts);
        for module_name in unparsed {
            if let Some(module) = build_state.build_state.modules.get_mut(&module_name)
                && let SourceType::SourceFile(source_file) = &mut module.source_type
            {
                source_file.implementation.parse_dirty = true;
                if let Some(interface) = source_file.interface.as_mut() {
                    interface.parse_dirty = true;
                }
            }
        }
    }
    let second_round = super::parse::generate_asts(
        build_state,
        &inc,
        super::parse::ParseWarningLog::Append,
    );
    // Restore before propagating a parse failure too: watch mode retains this
    // state and must report the warnings again after the error is corrected.
    for (module_name, implementation, interface) in deferred_parse_dirty {
        if let Some(module) = build_state.build_state.modules.get_mut(&module_name)
            && let SourceType::SourceFile(source_file) = &mut module.source_type
        {
            source_file.implementation.parse_dirty |= implementation;
            if let Some(source_interface) = &mut source_file.interface {
                source_interface.parse_dirty |= interface;
            }
        }
    }
    warnings.push_str(&second_round?);
    // Parsing marks what it parsed for compilation; the plan decides.
    for (module_name, module) in build_state.build_state.modules.iter_mut() {
        module.compile_dirty = stale.contains(module_name)
            && !build_state.build_state.packages[&module.package_name].prebuilt;
    }
    warnings.push_str(&restore_unparsed_parse_warnings(build_state));
    Ok(warnings)
}

/// Parse the modules a later round compiles that this build has not parsed.
/// Their saved parse warnings were already reported, so the parse only
/// records them.
pub fn parse_for_round(
    build_state: &mut BuildCommandState,
    modules: &AHashSet<String>,
) -> anyhow::Result<()> {
    let unparsed: Vec<String> = {
        let stored_asts = build_state.stored_asts.lock().unwrap();
        modules
            .iter()
            .filter(|module_name| {
                // Namespace maps have no AST to parse.
                build_state
                    .build_state
                    .modules
                    .get(*module_name)
                    .is_some_and(|module| matches!(module.source_type, SourceType::SourceFile(_)))
                    && !stored_asts.contains_key(&format!("{module_name}:impl"))
            })
            .cloned()
            .collect()
    };
    if unparsed.is_empty() {
        return Ok(());
    }
    for module_name in &unparsed {
        if let Some(module) = build_state.build_state.modules.get_mut(module_name)
            && let SourceType::SourceFile(source_file) = &mut module.source_type
        {
            source_file.implementation.parse_dirty = true;
            if let Some(interface) = source_file.interface.as_mut() {
                interface.parse_dirty = true;
            }
        }
    }
    super::parse::generate_asts(build_state, || (), super::parse::ParseWarningLog::AlreadyWritten).map(drop)
}

/// The saved parse warnings of source files this build did not parse:
/// recorded for the next build record and appended to the package log.
/// Returns them for printing.
fn restore_unparsed_parse_warnings(build_state: &BuildCommandState) -> String {
    let Some(previous) = build_state.previous_in_process.as_ref() else {
        return String::new();
    };
    let stored_asts = build_state.stored_asts.lock().unwrap();
    let mut recorded = build_state.parse_warnings.lock().unwrap();
    let mut restored: Vec<(&String, &String, &String)> = Vec::new();
    for (package_name, record) in &previous.packages {
        for (key, text) in &record.state.parse_warnings {
            let module_name = key.rsplit_once(':').map_or(key.as_str(), |(name, _)| name);
            let still_this_package = build_state
                .modules
                .get(module_name)
                .is_some_and(|module| &module.package_name == package_name);
            if still_this_package && !stored_asts.contains_key(key) && !recorded.contains_key(key) {
                restored.push((package_name, key, text));
            }
        }
    }
    restored.sort();
    let mut all = String::new();
    for (package_name, key, text) in restored {
        if let Some(package) = build_state.get_package(package_name) {
            super::logs::append(package, text);
        }
        recorded.insert(key.clone(), (package_name.clone(), text.clone()));
        all.push_str(text);
    }
    all
}

/// Whether incremental planning applies: a fresh build with a record of the
/// previous one.
pub fn applies(build_state: &BuildCommandState) -> bool {
    build_state.previous_in_process.is_some()
        && build_state.dump.is_none()
        && std::env::var_os("RESCRIPT_FULL_BUILD").is_none()
}

fn mtime(path: &Path) -> Option<SystemTime> {
    std::fs::metadata(path)
        .and_then(|metadata| metadata.modified())
        .ok()
}

/// The modification times of the source files a module is compiled from, as
/// the package scan read them (`packages::read_folders`, which follows
/// symlinks like [`mtime`]).
fn source_times(module: &Module) -> Option<Vec<SystemTime>> {
    let SourceType::SourceFile(source_file) = &module.source_type else {
        return None;
    };
    let mut times = vec![source_file.implementation.last_modified];
    if let Some(interface) = &source_file.interface {
        times.push(interface.last_modified);
    }
    Some(times)
}

/// The source files a module is compiled from, relative to its package.
fn source_paths(module: &Module) -> Option<Vec<&Path>> {
    let SourceType::SourceFile(source_file) = &module.source_type else {
        return None;
    };
    let mut paths = vec![source_file.implementation.path.as_path()];
    if let Some(interface) = &source_file.interface {
        paths.push(interface.path.as_path());
    }
    Some(paths)
}

/// The newest of a module's own inputs: its sources, `config_time`, the newer
/// of its package's and the root configuration, and the other files its recorded
/// warnings give places in. `None` if one is unreadable.
fn newest_own_input(
    module: &Module,
    config_time: Option<SystemTime>,
    warned_files: Option<&str>,
) -> Option<SystemTime> {
    let mut newest = config_time?;
    for file in warned_files.into_iter().flat_map(str::lines) {
        newest = newest.max(mtime(Path::new(file))?);
    }
    for time in source_times(module)? {
        newest = newest.max(time);
    }
    Some(newest)
}

/// The oldest modification time of a module's JavaScript outputs, `None` if
/// one is missing.
fn oldest_output(module: &Module, package: &Package, root_config: &Config) -> Option<SystemTime> {
    let SourceType::SourceFile(source_file) = &module.source_type else {
        return None;
    };
    let targets =
        super::compile::js_output_targets_for_source(package, &source_file.implementation.path, root_config);
    let mut oldest: Option<SystemTime> = None;
    for target in targets {
        let time = mtime(&target.path)?;
        oldest = Some(oldest.map_or(time, |oldest| oldest.min(time)));
    }
    oldest
}

/// Whether the manifest recorded exactly this module's current sources.
fn recorded_as_is(module_name: &str, module: &Module, record: Option<&PackageRecord>) -> bool {
    let (Some(record), Some(mut paths)) = (record, source_paths(module)) else {
        return false;
    };
    paths.sort();
    record
        .sources
        .get(module_name)
        .is_some_and(|recorded| recorded.iter().map(PathBuf::as_path).eq(paths))
}

/// Facts about one source module, gathered from the file system.
pub enum ModuleTimes {
    /// The previous build did not record the module as it is now: it is
    /// stale whatever its files say, and so is everything that depends on it.
    Unrecorded,
    Recorded(RecordedTimes),
}

pub struct RecordedTimes {
    newest_input: Option<SystemTime>,
    /// When the JavaScript was last known to be up to date: the oldest output
    /// file's modification time, or the recorded build start if later. `None`
    /// when an output is missing.
    output: Option<SystemTime>,
    js_confirmed_at: Option<SystemTime>,
}

/// [`compute_module_times`], once per build: the no-op check and the plan
/// both read them, and nothing between the two changes the files they read.
fn module_times(build_state: &mut BuildCommandState) -> AHashMap<String, ModuleTimes> {
    match build_state.module_times.take() {
        Some(times) => times,
        None => compute_module_times(build_state),
    }
}

fn compute_module_times(build_state: &BuildCommandState) -> AHashMap<String, ModuleTimes> {
    let previous = build_state.previous_in_process.as_ref();
    let root_config = build_state.get_root_config();
    let root_config_time = mtime(&root_config.path);
    let config_times: AHashMap<&String, Option<SystemTime>> = build_state
        .packages
        .iter()
        .map(|(name, package)| {
            let package_time = mtime(&package.config.path);
            (name, root_config_time.zip(package_time).map(|(a, b)| a.max(b)))
        })
        .collect();
    build_state
        .modules
        .par_iter()
        .filter(|(_, module)| !module.is_mlmap())
        .map(|(module_name, module)| {
            let package = build_state.get_package(&module.package_name).expect("package");
            let record = previous.and_then(|previous| previous.packages.get(&module.package_name));
            if !recorded_as_is(module_name, module, record) {
                return (module_name.clone(), ModuleTimes::Unrecorded);
            }
            let js_confirmed_at = record.and_then(|record| record.js_confirmed_at(module_name));
            let output = oldest_output(module, package, root_config)
                .map(|oldest| js_confirmed_at.map_or(oldest, |confirmed| oldest.max(confirmed)));
            let times = ModuleTimes::Recorded(RecordedTimes {
                newest_input: newest_own_input(
                    module,
                    config_times[&module.package_name],
                    record
                        .and_then(|record| record.state.modules.get(module_name))
                        .and_then(|row| row.warned_files.as_deref()),
                ),
                output,
                js_confirmed_at,
            });
            (module_name.clone(), times)
        })
        .collect::<Vec<_>>()
        .into_iter()
        .collect()
}

/// Whether the previous build left every module up to date, decided before
/// any source is parsed. This holds when the previous build finished without
/// errors, recorded exactly the current sources, and started after every
/// input was last modified, and every JavaScript output still exists. The
/// saved warnings are then restored for reporting.
pub fn everything_up_to_date(build_state: &mut BuildCommandState) -> bool {
    if build_state.previous_in_process.is_none() || !build_state.deleted_modules.is_empty() {
        return false;
    }
    let times = module_times(build_state);
    let previous = build_state.previous_in_process.as_ref().expect("checked above");
    let up_to_date = times.iter().all(|(module_name, times)| {
        let module = &build_state.modules[module_name];
        let Some(started) = previous
            .packages
            .get(&module.package_name)
            .and_then(|record| record.clean_build_started_at)
        else {
            return false;
        };
        matches!(
            times,
            ModuleTimes::Recorded(RecordedTimes { newest_input: Some(newest), output: Some(_), .. })
                if *newest < started
        ) && !has_unreplayable_warnings(build_state, module_name)
    });
    if up_to_date {
        restore_warnings(build_state, &|_| true);
        carry_js_confirmed_at(build_state, &times, &|_| true);
    } else {
        build_state.module_times = Some(times);
    }
    up_to_date
}

/// Whether a check has to take `module_name`'s inputs as changed since the
/// recorded build, whatever its JavaScript says. A check takes no build
/// lock, so a watcher may be building beside it. The watcher's JavaScript is
/// then newer than the sources it compiled, while the record, which the
/// watcher writes once that build is done, still holds their earlier
/// interfaces. The
/// record covers only inputs older than the start of the build it records,
/// and only when that build finished without errors.
fn changed_beside_record(build_state: &BuildCommandState, module_name: &str, times: &ModuleTimes) -> bool {
    if !build_state.check_only {
        return false;
    }
    let started = build_state
        .get_module(module_name)
        .zip(build_state.previous_in_process.as_ref())
        .and_then(|(module, previous)| previous.packages.get(&module.package_name))
        .and_then(|record| record.clean_build_started_at);
    !matches!(
        (times, started),
        (ModuleTimes::Recorded(RecordedTimes { newest_input: Some(newest), .. }), Some(started))
            if *newest < started
    )
}

/// Whether this build cannot report `module_name`'s recorded warnings as
/// they are. A build that generated code recorded them, and some may be
/// warnings only code generation reports. A check generates no code and
/// reports none of those, so it checks such a module again instead, unless
/// it prints no warnings (a tooling check).
fn has_unreplayable_warnings(build_state: &BuildCommandState, module_name: &str) -> bool {
    build_state.check_only
        && build_state.print_warnings
        && recorded_row(build_state, module_name)
            .is_some_and(|row| row.implementation_warnings.is_some() || row.interface_warnings.is_some())
}

/// Keep the recorded confirmation times of modules this build does not
/// recompile, for the next manifest.
fn carry_js_confirmed_at(
    build_state: &mut BuildCommandState,
    times: &AHashMap<String, ModuleTimes>,
    up_to_date: &dyn Fn(&str) -> bool,
) {
    for (module_name, times) in times {
        if let ModuleTimes::Recorded(RecordedTimes {
            js_confirmed_at: Some(confirmed),
            ..
        }) = times
            && up_to_date(module_name)
        {
            build_state
                .js_confirmed_at
                .insert(module_name.clone(), *confirmed);
        }
    }
}

/// Mark the stale modules `compile_dirty` and the rest clean, and record the
/// plan for [`super::compile::compile`]. Needs the dependency graph.
pub fn plan(build_state: &mut BuildCommandState) {
    let times = module_times(build_state);

    let mut stale = AHashSet::new();
    // A module is stale when its own inputs changed, when a module it
    // references is new (a name may now resolve to it), or when a module
    // whose interface its compile read now has a different digest.
    // Dependents of a recompiled module are decided once its new digest
    // is known (see `next_round`).
    // After a build that succeeded in every package, with the same
    // modules, every recorded import is consistent: it names an existing
    // module, with that module's recorded digest (the build compiled or
    // verified every module whose imports changed). Only a build after a
    // failed one, or with modules added or removed, compares them.
    let check_imports = !imports_consistent(build_state);
    let digests = if check_imports {
        recorded_digests(build_state)
    } else {
        AHashMap::new()
    };
    let mut import_candidates: Vec<(String, Vec<(String, u64)>)> = Vec::new();
    for (module_name, own) in &times {
        let own_stale = !matches!(
            own,
            ModuleTimes::Recorded(RecordedTimes { newest_input: Some(newest), output: Some(output), .. })
                if newest <= output
        ) || changed_beside_record(build_state, module_name, own);
        let row = recorded_row(build_state, module_name);
        let unknown_imports = row.is_none_or(|row| row.interface_digest.is_none() || row.imports.is_none());
        let references_new_module = build_state.get_module(module_name).is_some_and(|module| {
            module
                .deps
                .iter()
                .any(|dep| matches!(times.get(dep), Some(ModuleTimes::Unrecorded)))
        });
        let import_removed = check_imports
            && row.and_then(|row| row.imports.as_ref()).is_some_and(|imports| {
                imports
                    .list()
                    .iter()
                    .any(|(import, _)| !build_state.modules.contains_key(import))
            });
        let unreplayable_warnings = has_unreplayable_warnings(build_state, module_name);
        // Its recorded interface was compiled without locations.
        let located = build_state.located_modules.contains(module_name);
        if build_state
            .get_module(module_name)
            .is_some_and(|module| build_state.packages[&module.package_name].prebuilt)
        {
            continue;
        }
        if own_stale
            || unknown_imports
            || references_new_module
            || import_removed
            || unreplayable_warnings
            || located
        {
            stale.insert(module_name.clone());
            continue;
        }
        if !check_imports {
            continue;
        }
        let changed: Vec<(String, u64)> = row
            .and_then(|row| row.imports.as_ref())
            .into_iter()
            .flat_map(state_db::Imports::list)
            .filter_map(|(import, digest)| {
                let current = *digests.get(import)?;
                (current != *digest).then(|| (import.clone(), current))
            })
            .collect();
        if !changed.is_empty() {
            import_candidates.push((module_name.clone(), changed));
        }
    }
    // An import's digest changed since the module was compiled (an
    // earlier build stopped before deciding about it): compare the items
    // it read with what the unit's record says now.
    if !import_candidates.is_empty() {
        let mut by_package: AHashMap<&str, Vec<&str>> = AHashMap::new();
        for (_, changed) in &import_candidates {
            for (unit, _) in changed {
                if let Some(module) = build_state.get_module(unit) {
                    by_package
                        .entry(module.package_name.as_str())
                        .or_default()
                        .push(unit.as_str());
                }
            }
        }
        let mut recorded_items: AHashMap<String, std::sync::Arc<ItemDigests>> = AHashMap::new();
        for (package_name, mut units) in by_package {
            units.sort();
            units.dedup();
            if let Some(package) = build_state.get_package(package_name) {
                recorded_items.extend(
                    state_db::read_items(package, &units)
                        .into_iter()
                        .map(|(unit, items)| (unit, std::sync::Arc::new(items))),
                );
            }
        }
        stale.extend(affected_by_changed_imports(
            build_state,
            std::mem::take(&mut import_candidates),
            &|unit| recorded_items.get(unit).cloned(),
        ));
    }

    log::debug!(
        "incremental build: {} of {} modules are stale",
        stale.len(),
        times.len()
    );
    for (module_name, module) in build_state.build_state.modules.iter_mut() {
        module.compile_dirty = stale.contains(module_name)
            && !build_state.build_state.packages[&module.package_name].prebuilt;
    }
    restore_warnings(build_state, &|module_name| !stale.contains(module_name));
    carry_js_confirmed_at(build_state, &times, &|module_name| !stale.contains(module_name));
    build_state.incremental_plan = true;
}

/// The recorded row of a module, from its package's database.
fn recorded_row<'a>(build_state: &'a BuildCommandState, module_name: &str) -> Option<&'a ModuleRow> {
    let module = build_state.get_module(module_name)?;
    build_state
        .previous_in_process
        .as_ref()?
        .packages
        .get(&module.package_name)?
        .state
        .modules
        .get(module_name)
}

/// The metadata key, in the root package's record, of [`module_set_digest`].
const META_MODULE_SET: &str = "module_set";

/// A digest of the names of every module of the build.
fn module_set_digest(build_state: &BuildCommandState) -> String {
    let mut names: Vec<&String> = build_state.modules.keys().collect();
    names.sort_unstable();
    let mut hasher = blake3::Hasher::new();
    for name in names {
        hasher.update(name.as_bytes());
        hasher.update(b"\n");
    }
    hasher.finalize().to_hex()[..16].to_string()
}

/// Whether the previous build left every recorded import consistent (see
/// `plan`): it finished without errors in every package of this build, and
/// built the same modules.
fn imports_consistent(build_state: &BuildCommandState) -> bool {
    let Some(previous) = build_state.previous_in_process.as_ref() else {
        return false;
    };
    let all_clean = build_state.packages.keys().all(|package_name| {
        previous
            .packages
            .get(package_name)
            .is_some_and(|record| record.clean_build_started_at.is_some())
    });
    let root_meta = build_state
        .packages
        .values()
        .find(|package| package.is_root)
        .and_then(|root| previous.packages.get(&root.name))
        .map(|record| &record.state.meta);
    all_clean && root_meta.and_then(|meta| meta.get(META_MODULE_SET)) == Some(&module_set_digest(build_state))
}

/// Every module's recorded interface digest.
fn recorded_digests(build_state: &BuildCommandState) -> AHashMap<String, u64> {
    let Some(previous) = build_state.previous_in_process.as_ref() else {
        return AHashMap::new();
    };
    previous
        .packages
        .values()
        .flat_map(|record| record.state.modules.iter())
        .filter_map(|(module_name, row)| Some((module_name.clone(), row.interface_digest?)))
        .collect()
}

/// The modules to write in the next round of a cut-off build: those not yet
/// written whose recorded imports include a module that now has a different
/// interface digest. A module's current digest is the registry's when this
/// build registered it, the recorded one otherwise.
///
/// After the plan, every module not compiled records, for each unit it
/// imports, the unit's recorded digest (the plan made the others stale or
/// verified their imports). So only a module `compiled` this build whose
/// digest now differs from its recorded one can change what an import
/// reads; when there is none, as for an edit that keeps the interface, no
/// module needs checking.
pub fn next_round(
    build_state: &BuildCommandState,
    written: &AHashSet<String>,
    compiled: &AHashSet<String>,
) -> AHashSet<String> {
    let digests = UnitDigests::new(build_state);
    let interface_changed = compiled.iter().any(|module_name| {
        let recorded = recorded_row(build_state, module_name).and_then(|row| row.interface_digest);
        recorded.is_none() || digests.whole(module_name) != recorded
    });
    if !interface_changed {
        return AHashSet::new();
    }
    let mut candidates = Vec::new();
    for (module_name, module) in build_state.modules.iter() {
        if written.contains(module_name) || module.is_mlmap() {
            continue;
        }
        let Some(imports) = recorded_row(build_state, module_name).and_then(|row| row.imports.as_ref())
        else {
            continue;
        };
        let verified = build_state.verified_imports.lock().unwrap();
        let checked = verified.get(module_name);
        // Units this build did not compile are as recorded.
        let changed: Vec<(String, u64)> = imports
            .list()
            .iter()
            .filter_map(|(import, digest)| {
                let now = digests.whole(import)?;
                let seen = checked.and_then(|units| units.get(import)).unwrap_or(digest);
                (now != *seen).then(|| (import.clone(), now))
            })
            .collect();
        drop(verified);
        if !changed.is_empty() {
            candidates.push((module_name.clone(), changed));
        }
    }
    affected_by_changed_imports(build_state, candidates, &|unit| {
        digests.get(unit).map(|digests| digests.1)
    })
}

/// The modules that depend, transitively, on one of `modules`.
pub fn downstream_of(build_state: &BuildCommandState, modules: &AHashSet<String>) -> AHashSet<String> {
    let mut downstream: AHashSet<String> = AHashSet::new();
    let mut frontier: Vec<&String> = modules.iter().collect();
    while let Some(module_name) = frontier.pop() {
        if let Some(module) = build_state.get_module(module_name) {
            for dependent in &module.dependents {
                if downstream.insert(dependent.clone()) {
                    frontier.push(dependent);
                }
            }
        }
    }
    downstream
}

/// The support modules of a compile universe: the modules to compile without
/// writing JavaScript.
pub fn support_modules(build_state: &BuildCommandState, universe: &AHashSet<String>) -> AHashSet<String> {
    dependency_closure(build_state, universe, |_| false)
}

/// The support modules of a later round: the dependencies of `universe`
/// that this build has not compiled yet.
pub fn round_support(
    build_state: &BuildCommandState,
    universe: &AHashSet<String>,
    compiled: &AHashSet<String>,
) -> AHashSet<String> {
    // A namespace map is a no-op in the scheduler, but its members are what
    // a reference through the namespace needs.
    dependency_closure(build_state, universe, |dep| compiled.contains(dep))
}

/// The modules `universe` depends on, transitively, outside `universe`,
/// not entering (or including) modules for which `exclude` holds.
fn dependency_closure(
    build_state: &BuildCommandState,
    universe: &AHashSet<String>,
    exclude: impl Fn(&str) -> bool,
) -> AHashSet<String> {
    let mut support = AHashSet::new();
    let mut frontier: Vec<&String> = universe.iter().collect();
    while let Some(module_name) = frontier.pop() {
        let Some(module) = build_state.get_module(module_name) else {
            continue;
        };
        for dep in &module.deps {
            if build_state.get_module(dep).is_some()
                && !universe.contains(dep)
                && !exclude(dep)
                && !build_state.get_module(dep).is_some_and(|module| build_state.packages[&module.package_name].prebuilt)
                && support.insert(dep.clone())
            {
                frontier.push(dep);
            }
        }
    }
    support
}

/// What this build's compiles left in the build state for its record, locked
/// once while the build is recorded: the compiles are done by then, and
/// taking these locks for each module serialized the parallel recording.
/// Nothing that runs while this is held may take one of these locks.
pub struct CompileRecords<'a> {
    loaded_units: MutexGuard<'a, AHashMap<String, AHashSet<Name>>>,
    unit_reads: MutexGuard<'a, AHashMap<String, PendingReads>>,
    verified_imports: MutexGuard<'a, AHashMap<String, AHashMap<String, u64>>>,
    in_memory_deps: MutexGuard<'a, AHashMap<String, Dependencies>>,
}

impl<'a> CompileRecords<'a> {
    pub fn lock(build_state: &'a BuildCommandState) -> Self {
        Self {
            loaded_units: build_state.loaded_units.lock().unwrap(),
            unit_reads: build_state.unit_reads.lock().unwrap(),
            verified_imports: build_state.verified_imports.lock().unwrap(),
            in_memory_deps: build_state.in_memory_deps.lock().unwrap(),
        }
    }
}

/// What a module written by this build read and published, for its record.
struct WrittenRecord {
    digest: u64,
    imports: Vec<(String, u64)>,
    reads: UnitReads,
    items: ItemDigests,
}

fn written_interface(
    build_state: &BuildCommandState,
    compiles: &CompileRecords,
    module_name: &str,
    digests: &UnitDigests,
) -> Option<WrittenRecord> {
    if !build_state.written_modules.contains(module_name) {
        return None;
    }
    let own = digests.get(module_name)?;
    // What inlinable bodies refer to is added now, with dependencies' JS
    // metadata final (they may publish it after this module compiled).
    let mut read_keys: item_deps::ResolvedReads = match compiles.unit_reads.get(module_name) {
        Some(pending) => {
            let mut keys = pending.resolved.clone();
            for (unit, unit_keys) in digests.lambda_reads(&pending.resolved) {
                keys.entry(unit).or_default().extend(unit_keys);
            }
            for unit in &pending.module_level {
                keys.entry(*unit).or_default().insert(ItemKey::ModuleLevel);
            }
            keys
        }
        None => item_deps::ResolvedReads::default(),
    };
    // A unit the compile loaded without a recorded read is read whole.
    for unit in compiles.loaded_units.get(module_name)? {
        read_keys
            .entry(*unit)
            .or_insert_with(|| [ItemKey::Whole, ItemKey::ModuleLevel].into_iter().collect());
    }
    let mut imports = Vec::new();
    let mut reads = UnitReads::new();
    for (unit, keys) in read_keys {
        let unit = unit.as_str();
        if unit == module_name || !build_state.modules.contains_key(unit) {
            continue;
        }
        // The digest of every item covers the others.
        let keys: Vec<String> = if keys.contains(&ItemKey::Whole) {
            vec![item_deps::WHOLE.to_string()]
        } else {
            // Stored in the keys' string order.
            let mut keys: Vec<ItemKey> = keys.into_iter().collect();
            keys.sort_unstable();
            keys.into_iter().map(ItemKey::to_key_string).collect()
        };
        let unit_digests = digests.get(unit)?;
        let read_digest = item_deps::read_digest(&unit_digests.1, keys.iter());
        imports.push((unit.to_string(), unit_digests.0));
        reads.insert(unit.to_string(), (read_digest, keys));
    }
    imports.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    Some(WrittenRecord {
        digest: own.0,
        imports,
        reads,
        items: ItemDigests::clone(&own.1),
    })
}

/// Of `candidates` (modules with recorded imports whose unit's interface
/// digest is now different), the ones that read an item of those units that
/// changed. For the others, the imports are recorded as verified. `items`
/// gives a unit's current item digests.
fn affected_by_changed_imports(
    build_state: &BuildCommandState,
    candidates: Vec<(String, Vec<(String, u64)>)>,
    items: &dyn Fn(&str) -> Option<std::sync::Arc<ItemDigests>>,
) -> AHashSet<String> {
    let mut by_package: AHashMap<&str, Vec<&str>> = AHashMap::new();
    for (module_name, _) in &candidates {
        if let Some(module) = build_state.get_module(module_name) {
            by_package
                .entry(module.package_name.as_str())
                .or_default()
                .push(module_name.as_str());
        }
    }
    let mut recorded_reads: AHashMap<String, UnitReads> = AHashMap::new();
    for (package_name, modules) in by_package {
        if let Some(package) = build_state.get_package(package_name) {
            recorded_reads.extend(state_db::read_reads(package, &modules));
        }
    }
    let mut affected = AHashSet::new();
    let mut verified = build_state.verified_imports.lock().unwrap();
    for (module_name, changed) in candidates {
        let reads = recorded_reads.get(&module_name);
        let unaffected = changed.iter().all(|(unit, _)| {
            let Some((digest, keys)) = reads.and_then(|reads| reads.get(unit)) else {
                return false;
            };
            let same =
                items(unit).is_some_and(|items| item_deps::read_digest(&items, keys.iter()) == *digest);
            if !same {
                log::debug!("{module_name} recompiles: an item it reads of {unit} changed");
            }
            same
        });
        if unaffected {
            let entry = verified.entry(module_name).or_default();
            for (unit, now) in changed {
                entry.insert(unit, now);
            }
        } else {
            affected.insert(module_name);
        }
    }
    affected
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{Duration, UNIX_EPOCH};

    #[test]
    fn a_record_knows_its_clean_start_and_sources() {
        let started = UNIX_EPOCH + Duration::new(1_700_000_000, 123_456_789);
        let mut state = PackageState::default();
        state.meta.insert(
            state_db::META_BUILD_STARTED_AT.to_string(),
            state_db::nanos_from_time(started).to_string(),
        );
        state
            .meta
            .insert(state_db::META_BUILD_OK.to_string(), "1".to_string());
        state.sources.insert(PathBuf::from("src/A.resi"), "A".to_string());
        state.sources.insert(PathBuf::from("src/A.res"), "A".to_string());
        let record = PackageRecord::new(state.clone());
        assert_eq!(record.clean_build_started_at, Some(started));
        assert_eq!(
            record.sources["A"],
            vec![PathBuf::from("src/A.res"), PathBuf::from("src/A.resi")]
        );

        state
            .meta
            .insert(state_db::META_BUILD_OK.to_string(), "0".to_string());
        assert_eq!(PackageRecord::new(state).clean_build_started_at, None);
    }
}
