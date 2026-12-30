use super::build_types::*;
use super::packages;
use crate::build;
use crate::build::packages::Package;
use crate::build::roots::{self, BuildRoot, Roots};
use crate::config::{Config, SourceMapCommand};
use crate::helpers;
use crate::helpers::emojis::*;
use crate::lock::BuildLock;
use crate::project_context::ProjectContext;
use ahash::{AHashMap, AHashSet};
use anyhow::Result;
use console::style;
use rayon::prelude::*;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::time::Instant;
use tracing::instrument;

fn remove_mjs_file(source_file: &Path, suffix: &str) {
    let js_file = source_file.with_extension(
        // suffix.to_string includes the ., so we need to remove it
        &suffix[1..],
    );
    remove_with_source_map(js_file);
}

fn remove_with_source_map(js_file: PathBuf) {
    let _ = std::fs::remove_file(&js_file);

    let mut map_file = js_file.into_os_string();
    map_file.push(".map");
    let _ = std::fs::remove_file(PathBuf::from(map_file));
}

fn clean_source_files(packages: &AHashMap<String, Package>, root_config: &Config) {
    let mut rescript_file_locations = Vec::new();
    for package in packages.values() {
        let Some(source_files) = &package.source_files else {
            continue;
        };
        for source_file in source_files.keys().filter(|source_file| {
            source_file
                .extension()
                .and_then(|extension| extension.to_str())
                .is_some_and(helpers::is_implementation_file)
        }) {
            for spec in root_config.get_package_specs() {
                let output_base = if spec.in_source {
                    package.path.join(source_file)
                } else {
                    package
                        .path
                        .join("lib")
                        .join(spec.get_out_of_source_dir())
                        .join(source_file)
                };
                let suffix = match &spec.suffix {
                    None => root_config.get_suffix(&spec),
                    Some(suffix) => suffix.clone(),
                };
                rescript_file_locations.push((output_base, suffix));
            }
        }
    }

    rescript_file_locations
        .par_iter()
        .for_each(|(rescript_file_location, suffix)| remove_mjs_file(rescript_file_location, suffix));
}

fn in_process_source_paths(build_state: &BuildCommandState) -> AHashMap<String, Vec<(String, PathBuf)>> {
    let mut by_package: AHashMap<String, Vec<(String, PathBuf)>> = AHashMap::new();
    for (module_name, module) in build_state.modules.iter() {
        if let SourceType::SourceFile(source_file) = &module.source_type {
            let entries = by_package.entry(module.package_name.clone()).or_default();
            entries.push((module_name.clone(), source_file.implementation.path.clone()));
            if let Some(interface) = &source_file.interface {
                entries.push((module_name.clone(), interface.path.clone()));
            }
        }
    }
    by_package
}

/// Record this in-process build in each package's database (see
/// [`build::state_db`]): the sources it compiled, when each module's
/// JavaScript was confirmed up to date, and the warnings to report again. A
/// failed build is recorded too, so every record names the compiler and the
/// configuration that made it: another one must not go on from it.
pub fn write_in_process_record(build_state: &BuildCommandState) {
    if build_state.build_run.stopped_at_parse() {
        return;
    }
    let digests = build::incremental::UnitDigests::of_compiled(build_state);
    crate::build::phase_mark("record-digests");
    let root = BuildRoot::of(
        build_state.get_root_config(),
        build_state.source_map_command,
    );
    // What is stored of the packages that this build has no record of: they
    // were cleaned, or this is the retry with locations.
    let stored: AHashMap<&String, build::state_db::PackageState> = build_state
        .packages
        .par_iter()
        .filter(|(package_name, _)| recorded_state(build_state, package_name).is_none())
        .map(|(package_name, package)| {
            (
                package_name,
                build::state_db::read(package).unwrap_or_default(),
            )
        })
        .collect::<Vec<_>>()
        .into_iter()
        .collect();
    let compiles = build::incremental::CompileRecords::lock(build_state);
    let mut records: Vec<build::incremental::RecordToWrite> = build_state
        .packages
        .par_iter()
        .map(|(package_name, package)| {
            let stored =
                recorded_state(build_state, package_name).unwrap_or_else(|| &stored[package_name]);
            let mut record = build::incremental::current_record(
                build_state,
                &compiles,
                package_name,
                &digests,
                &root,
                stored,
            );
            if let Some(entries) = build::compiler_info::recorded_entries(build_state, package) {
                for (key, value) in entries {
                    record.meta.insert(key.to_string(), value);
                }
            }
            remove_obsolete_outputs(package, &stored.roots, &record.roots);
            build::incremental::RecordToWrite::new(package, stored, record)
        })
        .collect();
    drop(compiles);
    build::incremental::seal_records(&mut records);
    records.into_par_iter().for_each(|record| {
        let recorded = !record.changed
            || build::state_db::write_record(record.package, Some(record.previous), &record.new);
        if recorded {
            build_state.unfinished.recorded(record.package);
        }
        drop_in_background(record.new);
    });
}

/// The record of the package that this build started from.
fn recorded_state<'a>(
    build_state: &'a BuildCommandState,
    package_name: &str,
) -> Option<&'a build::state_db::PackageState> {
    let previous = build_state.previous_in_process.as_ref()?;
    Some(&previous.packages.get(package_name)?.state)
}

/// Drop `value` on a thread of its own. A large package's record takes tens
/// of milliseconds to free, which would otherwise end every build.
fn drop_in_background<T: Send + 'static>(value: T) {
    if let Err(err) = std::thread::Builder::new()
        .name("record-drop".to_string())
        .spawn(move || drop(value))
    {
        log::debug!("could not spawn a thread to free the build record: {err}");
    }
}

/// Remove the files of the package that `previous` gives and `current` does
/// not (another suffix or package spec of a root, genType turned off, or a
/// removed source). GenType files are removed only when genType wrote them.
/// Cost: nothing when the two are the same, else O(sources of all roots).
fn remove_obsolete_outputs(package: &Package, previous: &Roots, current: &Roots) {
    if previous == current {
        return;
    }
    let kept = current.outputs(package);
    for output in previous.outputs(package).difference(&kept) {
        let file = package.path.join(output);
        let gentype = previous.gentype.as_deref();
        if gentype.is_some_and(|extension| output.to_string_lossy().ends_with(extension))
            && !written_by_gentype(&file)
        {
            continue;
        }
        remove_with_source_map(file);
    }
}

/// Remove the JavaScript that `root` compiled the present sources to with an
/// earlier suffix or package spec: after a clean no record names it. A file that
/// does not start as a generated one stays, for somebody may have written it.
/// So do the files of other roots, and the output of a source that is gone,
/// which may be kept on purpose in the place of that source.
/// Cost: one read of the roots. Only after such a change also O(sources of all
/// roots), and a few file system calls for each source.
fn remove_earlier_outputs(package: &Package, root: &BuildRoot) {
    let recorded = build::state_db::read_roots(package);
    let earlier = recorded.earlier_layouts(package, root);
    if earlier.rows.is_empty() {
        return;
    }
    let earlier = earlier.without_gone_sources(package, &[]);
    let others = recorded.without(package, root).outputs(package);
    for output in earlier.outputs(package).difference(&others) {
        let file = package.path.join(output);
        if crate::helpers::wrong(58) || starts_with(&file, b"// Generated by ReScript, PLEASE EDIT WITH CARE\n") {
            remove_with_source_map(file);
        }
    }
}

/// Whether `file` starts with the header genType writes, i.e. genType owns it.
fn written_by_gentype(file: &Path) -> bool {
    starts_with(file, b"/* TypeScript file generated from")
}

fn starts_with(file: &Path, header: &[u8]) -> bool {
    let mut prefix = vec![0u8; header.len()];
    std::fs::File::open(file)
        .and_then(|mut f| std::io::Read::read_exact(&mut f, &mut prefix))
        .is_ok_and(|()| prefix == header)
}

/// Read the previous in-process build's records and remove the outputs of
/// sources it compiled that no longer exist: the JS output and any typed
/// artifacts in `lib/rescript`. Returns the number of removed sources.
pub fn cleanup_previous_in_process_build(build_state: &mut BuildCommandState) -> usize {
    read_previous_in_process_build(build_state, PreviousOutputs::Remove, &AHashSet::new())
}

/// What reading the previous build's record does about the outputs of
/// sources that are gone.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PreviousOutputs {
    /// Remove them, as a build does.
    Remove,
    /// Leave them: a build that writes nothing removes nothing either.
    Keep,
}

/// Read the record of the previous in-process build of every package but
/// those of `skip`, for [`build::incremental`]. Returns the number of
/// recorded sources that are gone.
pub fn read_previous_in_process_build(
    build_state: &mut BuildCommandState,
    outputs: PreviousOutputs,
    skip: &AHashSet<String>,
) -> usize {
    let packages = build_state.build_state.packages.values();
    build_state.unfinished = build::unfinished::Unfinished::read(packages);
    let current = in_process_source_paths(build_state);
    // A check has no lock, and a record is read over several connections: it
    // takes the ids before the first, so a write in between shows afterwards.
    let check_only = build_state.check_only;
    let mut record_ids: AHashMap<String, Option<String>> = build_state
        .packages
        .par_iter()
        .filter(|(name, _)| !skip.contains(*name))
        .map(|(name, package)| {
            let id = check_only.then(|| build::state_db::record_id(package));
            (name.clone(), id.flatten())
        })
        .collect::<Vec<_>>()
        .into_iter()
        .collect();
    let mut removed = 0;
    let mut deleted_modules = AHashSet::new();
    let mut previous = build::incremental::PreviousInProcessBuild::default();
    let states: Vec<(&String, build::state_db::PackageState)> = build_state
        .packages
        .par_iter()
        .filter(|(name, _)| !skip.contains(*name))
        .filter_map(|(name, package)| build::state_db::read(package).map(|state| (name, state)))
        .collect();
    for (package_name, state) in states {
        if !check_only {
            record_ids.insert(package_name.clone(), state.record_id().map(str::to_string));
        }
        let package = &build_state.packages[package_name];
        let current_paths: AHashSet<&PathBuf> = current
            .get(package_name)
            .map(|entries| entries.iter().map(|(_, path)| path).collect())
            .unwrap_or_default();
        let removed_before = removed;
        for (path, module_name) in &state.sources {
            if current_paths.contains(path) {
                continue;
            }
            removed += 1;
            if !build_state.modules.contains_key(module_name) {
                deleted_modules.insert(module_name.to_string());
            }
            if outputs == PreviousOutputs::Keep {
                continue;
            }
            let basename = helpers::file_path_to_compiler_asset_basename(path, &package.namespace);
            // Another build (such as rescript-ocaml's) may have left the
            // removed module's typed artifacts, which dependents would
            // otherwise still find on the `-I` path.
            for extension in ["cmi", "cmt", "cmti", "cmj"] {
                let _ =
                    std::fs::remove_file(package.get_build_path().join(format!("{basename}.{extension}")));
            }
        }
        // Not only when the build is recorded: one that stops at a syntax error
        // is not. The sources only other roots have are looked at there.
        if outputs == PreviousOutputs::Remove && removed > removed_before {
            let sources = state.sources.keys().filter(|path| current_paths.contains(path));
            let sources = roots::implementations(sources);
            let kept = state.roots.without_gone_sources(package, &sources);
            remove_obsolete_outputs(package, &state.roots, &kept);
        }
        // No build is recorded, only the files of earlier ones: the same as no
        // record.
        if state.is_cleaned() {
            continue;
        }
        previous.packages.insert(
            package_name.clone(),
            build::incremental::PackageRecord::new(state),
        );
    }
    build_state.deleted_modules = deleted_modules;
    build_state.previous_in_process = Some(previous);
    build_state.record_ids = record_ids;
    removed
}

pub fn cleanup_after_build(build_state: &BuildCommandState) {
    // Recording a large build encodes and hashes every module it compiled.
    build::pools::with_pool_for(build_state.compiled_modules.len(), || {
        write_in_process_record(build_state)
    });
    crate::build::phase_mark("record-written");
}

#[instrument(name = "clean.clean", skip_all)]
pub fn clean(
    lock: &mut BuildLock,
    path: &Path,
    show_progress: bool,
    plain_output: bool,
    prod: bool,
) -> Result<()> {
    let project_context = ProjectContext::new(path)?;
    // `clean` always acts on the full set of source directories regardless of which features are
    // active. We explicitly pass `None` so every tagged source folder is included and its
    // artifacts can be removed, even for features the user hasn't enabled for this build.
    // A dependency that cannot be used, such as one not installed yet, holds
    // nothing a build wrote: it is skipped and the other packages cleaned.
    let (read_again, packages) =
        build::read_and_lock_packages(Some(lock), path, &project_context, |context| {
            packages::read(
                context,
                show_progress,
                prod,
                packages::UnusableDependencies::Skip,
            )
        })?;
    let project_context = read_again.unwrap_or(project_context);
    let packages = packages::scan(&None, packages, prod, None)?;

    // The JavaScript before the records: a clean that is killed must not lose
    // the names of the files that are still there, and a build makes a missing
    // file again.
    let timing_clean_mjs = Instant::now();
    let root_config = project_context.get_root_config();
    let suffixes = root_config
        .get_package_specs()
        .iter()
        .map(|spec| root_config.get_suffix(spec))
        .collect::<Vec<String>>()
        .join(", ");
    // The step names the suffixes, or the generated files in general when
    // there are none to name (rewatch-ocaml's `Clean.run`).
    let suffix_for_print = if suffixes.is_empty() {
        "generated".to_string()
    } else {
        suffixes
    };

    if !plain_output && show_progress {
        print!(
            "{} {}Cleaning {} files...",
            style("[1/2]").bold().dim(),
            SWEEP,
            suffix_for_print
        );
        let _ = std::io::stdout().flush();
    }

    let root = BuildRoot::of(root_config, SourceMapCommand::Build);
    packages
        .par_iter()
        .for_each(|(_, package)| remove_earlier_outputs(package, &root));
    clean_source_files(&packages, root_config);
    let timing_clean_mjs_elapsed = timing_clean_mjs.elapsed();

    if !plain_output && show_progress {
        println!(
            "{}{} {}Cleaned {} files in {:.2}s",
            LINE_CLEAR,
            style("[1/2]").bold().dim(),
            SWEEP,
            suffix_for_print,
            timing_clean_mjs_elapsed.as_secs_f64()
        );
        let _ = std::io::stdout().flush();
    }

    let timing_clean_compiler_assets = Instant::now();
    if !plain_output && show_progress {
        print!(
            "{} {}Cleaning compiler assets...",
            style("[2/2]").bold().dim(),
            SWEEP
        );
        let _ = std::io::stdout().flush();
    };

    for (_, package) in &packages {
        clean_package(show_progress, plain_output, package)
    }

    let timing_clean_compiler_assets_elapsed = timing_clean_compiler_assets.elapsed();

    if !plain_output && show_progress {
        println!(
            "{}{} {}Cleaned compiler assets in {:.2}s",
            LINE_CLEAR,
            style("[2/2]").bold().dim(),
            SWEEP,
            timing_clean_compiler_assets_elapsed.as_secs_f64()
        );
        let _ = std::io::stdout().flush();
    }

    Ok(())
}

fn clean_package(show_progress: bool, plain_output: bool, package: &Package) {
    if show_progress {
        if plain_output {
            println!("Cleaning {}", package.name)
        } else {
            print!(
                "{}{} {}Cleaning {}...",
                LINE_CLEAR,
                style("[2/2]").bold().dim(),
                SWEEP,
                package.name
            );
        }
        let _ = std::io::stdout().flush();
    }

    clean_artifacts(package, false);
}

/// Remove every artifact of `package`: empty its artifact directory but for
/// the lock files (a clean runs while it holds the build lock, and a watcher
/// holds the watch lock) and, with `keep_record`, the build record, and remove
/// the artifact directories of earlier versions. Mirrors
/// rewatch-ocaml/build_artifacts.ml `clean`.
pub fn clean_artifacts(package: &Package, keep_record: bool) {
    let artifact_dir = package.get_build_path();
    let record = keep_record.then(|| build::state_db::path(package));
    if let Ok(entries) = std::fs::read_dir(&artifact_dir) {
        for entry in entries.flatten() {
            let name = entry.file_name();
            if name.to_str().is_some_and(crate::lock::is_lock_file) {
                continue;
            }
            let path = entry.path();
            if record.as_ref() == Some(&path) {
                continue;
            }
            match entry.file_type() {
                Ok(file_type) if file_type.is_dir() => {
                    let _ = std::fs::remove_dir_all(path);
                }
                _ => {
                    let _ = std::fs::remove_file(path);
                }
            }
        }
    }
    for legacy in package.legacy_build_paths() {
        let _ = std::fs::remove_dir_all(legacy);
    }
}
