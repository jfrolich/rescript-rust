use super::build_types::*;
use super::namespaces;
use super::packages;
use crate::config;
use crate::config::Config;
use crate::helpers;
use crate::helpers::StrippedVerbatimPath;
use crate::helpers::emojis::*;
use crate::project_context::{MonoRepoContext, ProjectContext};
use ahash::{AHashMap, AHashSet};
use anyhow::{Context, Result, anyhow};
use log::debug;
use rayon::prelude::*;
use rescript_compiler::gentype::module_resolver::{
    Dependency as GentypeDependency, DependencyModule, ListDependencies,
};
use std::collections::BTreeMap;
use std::collections::hash_map::Entry;
use std::error;
use std::fmt;
use std::fs::{self};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::SystemTime;
use tracing::{info_span, instrument};

#[derive(Debug, Clone)]
pub struct SourceFileMeta {
    pub modified: SystemTime,
    pub is_type_dev: bool,
}

#[derive(Debug, Clone)]
pub enum Namespace {
    Namespace(String),
    NamespaceWithEntry { namespace: String, entry: String },
    NoNamespace,
}

impl Namespace {
    pub fn to_suffix(&self) -> Option<String> {
        match self {
            Namespace::Namespace(namespace) => Some(namespace.to_string()),
            Namespace::NamespaceWithEntry { namespace, entry: _ } => Some("@".to_string() + namespace),
            Namespace::NoNamespace => None,
        }
    }
}

#[derive(Debug, Clone)]
struct Dependency {
    name: String,
    config: config::Config,
    path: PathBuf,
    dependencies: Vec<Dependency>,
    is_local_dep: bool,
}

type DirectoryEntries = AHashMap<PathBuf, AHashSet<std::ffi::OsString>>;
type SourceWalk = (
    AHashMap<PathBuf, SourceFileMeta>,
    Vec<PathBuf>,
    DirectoryEntries,
);

#[derive(Debug, Clone)]
pub struct Package {
    /// Verified against the executable snapshot for this build only.
    pub prebuilt: bool,
    pub check_only: bool,
    /// The key of the package in the map of packages: the name it is installed
    /// under. A folder installed under several is one package, with one of them.
    pub name: String,
    /// The name the JavaScript imports the package by: that of its
    /// configuration, or the installed name of an npm alias.
    pub import_name: String,
    pub config: config::Config,
    pub source_folders: AHashSet<config::PackageSource>,
    // these are the relative file paths (relative to the package root)
    pub source_files: Option<Arc<AHashMap<PathBuf, SourceFileMeta>>>,
    pub namespace: Namespace,
    pub modules: Option<AHashSet<String>>,
    // canonicalized dir of the package
    pub path: PathBuf,
    pub dirs: Option<AHashSet<PathBuf>>,
    /// Every directory reachable from `source_folders` (honoring
    /// `subdirs: true`), relative to the package root — including ones that
    /// hold only `.ts` shim files and therefore are absent from `dirs`.
    /// Populated during package discovery only when gentype is enabled.
    pub gentype_dirs: Option<Vec<PathBuf>>,
    /// Directory entries observed during source discovery. Missing directories
    /// remain unknown, including unusual configured output paths outside sources.
    pub gentype_outputs: Option<DirectoryEntries>,
    pub is_local_dep: bool,
    pub is_root: bool,
}

/// A package's artifact directory: every build artifact, flat (the
/// compiler's file name of a module names its files), and the build and
/// watch locks.
pub fn get_build_path(canonical_path: &Path) -> PathBuf {
    canonical_path.join("lib").join("rescript")
}

/// Where ReScript 12 and earlier, and earlier versions of this build system,
/// kept a package's artifacts: nested like the sources in `lib/bs`, and copied
/// flat into `lib/ocaml`. A build that finds one cleans the package, which
/// removes them (as rewatch-ocaml's `Build_artifacts.legacy_artifact_dirs`).
pub fn legacy_build_paths(canonical_path: &Path) -> [PathBuf; 2] {
    let lib = canonical_path.join("lib");
    [lib.join("bs"), lib.join("ocaml")]
}

fn get_js_path(canonical_path: &Path) -> PathBuf {
    canonical_path.join("lib").join("js")
}

fn get_esmodule_path(canonical_path: &Path) -> PathBuf {
    canonical_path.join("lib").join("es6")
}

impl Package {
    /// Whether a completed source-directory listing proves this path absent.
    /// Unknown directories preserve the compiler's ordinary filesystem check.
    pub fn gentype_output_absent(&self, path: &Path) -> bool {
        let (Some(parent), Some(name)) = (path.parent(), path.file_name()) else {
            return false;
        };
        self.gentype_outputs.as_ref()
            .and_then(|dirs| dirs.get(parent))
            .is_some_and(|entries| !entries.contains(name))
    }

    /// The package's flat artifact directory, `lib/rescript`.
    pub fn get_build_path(&self) -> PathBuf {
        get_build_path(&self.path)
    }

    /// The artifact directories of earlier versions (see [`legacy_build_paths`]).
    pub fn legacy_build_paths(&self) -> [PathBuf; 2] {
        legacy_build_paths(&self.path)
    }

    fn get_js_path(&self) -> PathBuf {
        get_js_path(&self.path)
    }

    fn get_esmodule_path(&self) -> PathBuf {
        get_esmodule_path(&self.path)
    }
}

impl PartialEq for Package {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name
    }
}
impl Eq for Package {}

/// Whether `--filter` keeps the source file at `path`: the expression is
/// matched with the name of the file, not with the folders it is in
/// (`rewatch-ocaml/source_filter.ml:59`). The scan and the watcher both ask
/// this, so that the watcher builds for the files the build has.
pub fn matches_filter(filter: &Option<regex::Regex>, path: &Path) -> bool {
    match (filter, path.file_name()) {
        (Some(filter), Some(name)) => filter.is_match(&name.to_string_lossy()),
        (Some(_), None) => false,
        (None, _) => true,
    }
}

/// The source files of a source folder (see [`read_folders_and_dirs`]).
#[cfg(test)]
fn read_folders(
    filter: &Option<regex::Regex>,
    package_dir: &Path,
    path: &Path,
    recurse: bool,
    is_type_dev: bool,
) -> Result<AHashMap<PathBuf, SourceFileMeta>> {
    read_folders_and_dirs(filter, package_dir, path, recurse, is_type_dev, false).map(|(map, _, _)| map)
}

/// The source files under `path` with their metadata, and the folders the
/// walk visited without going through a symlink, in the order
/// [`collect_gentype_source_dirs`] lists them (the folder, then each
/// subfolder's list in directory-entry order), so GenType need not walk the
/// tree again.
fn read_folders_and_dirs(
    filter: &Option<regex::Regex>,
    package_dir: &Path,
    path: &Path,
    recurse: bool,
    is_type_dev: bool,
    record_entries: bool,
) -> Result<SourceWalk> {
    // Normalize once per source directory, before forming any unit path:
    // O(directory components), one buffer, no filesystem canonicalization.
    let path_buf: PathBuf = path.components()
        .filter(|component| *component != std::path::Component::CurDir)
        .collect();
    let path = path_buf.as_path();
    let mut map: AHashMap<PathBuf, SourceFileMeta> = AHashMap::new();
    let mut dirs = vec![path.to_path_buf()];
    let mut outputs = AHashMap::new();
    let mut entries = AHashSet::new();
    fs::metadata(package_dir.join(path))?;
    // Each subfolder, and whether it is reached through a symlink.
    let mut subdirs: Vec<(PathBuf, bool)> = Vec::new();

    for entry in fs::read_dir(package_dir.join(&path_buf))? {
        let entry = entry?;
        let entry_path_buf = entry.path();
        // The listing already says what an entry is; only symlinks need a
        // `stat` (which follows them) to know whether they lead to a folder.
        let file_type = entry.file_type()?;
        let followed = if file_type.is_symlink() {
            Some(fs::metadata(&entry_path_buf)?)
        } else {
            None
        };
        let is_dir = followed
            .as_ref()
            .map_or(file_type.is_dir(), |metadata| metadata.file_type().is_dir());
        let Some(name) = entry_path_buf
            .file_name()
            .and_then(|name| name.to_str())
            .map(str::to_owned)
        else {
            log::warn!(
                "Skipping source entry with a non-UTF-8 name: {}",
                entry_path_buf.display()
            );
            continue;
        };

        if record_entries {
            entries.insert(entry.file_name());
        }
        let path_ext = entry_path_buf.extension().and_then(|x| x.to_str());
        if is_dir && recurse {
            subdirs.push((path_buf.join(&name), followed.is_some()));
        }

        match path_ext {
            Some(extension)
                if helpers::is_source_file(extension)
                    && matches_filter(filter, &entry_path_buf) =>
            {
                let modified = match &followed {
                    Some(metadata) => metadata.modified()?,
                    None => fs::metadata(&entry_path_buf)?.modified()?,
                };
                let mut path = path.to_owned();
                path.push(&name);
                map.insert(
                    path,
                    SourceFileMeta {
                        modified,
                        is_type_dev,
                    },
                );
            }
            Some(extension) if helpers::is_source_file(extension) => {
                log::info!("Filtered: {name:?}")
            }
            _ => (),
        }
    }

    if record_entries {
        outputs.insert(package_dir.join(path), entries);
    }

    // Large source trees dominate package discovery; walk sibling folders in
    // parallel.
    let nested: Vec<Result<SourceWalk>> = subdirs
        .par_iter()
        .map(|(subdir, _)| read_folders_and_dirs(filter, package_dir, subdir, recurse, is_type_dev, record_entries))
        .collect();
    for (folder, (_, through_symlink)) in nested.into_iter().zip(&subdirs) {
        let (folder, folder_dirs, folder_outputs) = folder?;
        outputs.extend(folder_outputs);
        map.extend(folder);
        if !through_symlink {
            dirs.extend(folder_dirs);
        }
    }

    Ok((map, dirs, outputs))
}

/// Whether a scan of `folder`, relative to the package, would find other source
/// files than the last scan did: another set of paths, or another modification
/// time. A folder that is gone has none. A watcher asks this about the folders
/// it got an event for: most are output folders or empty, and need no build.
///
/// `recurse` says whether the scan enters subfolders. Cost: O(entries below
/// `folder` + source files of the package).
pub fn sources_differ_from_scan(
    package: &Package,
    filter: &Option<regex::Regex>,
    folder: &Path,
    recurse: bool,
) -> bool {
    let Some(scanned) = &package.source_files else {
        return true;
    };
    let folder: PathBuf = folder
        .components()
        .filter(|component| *component != std::path::Component::CurDir)
        .collect();
    let recorded = scanned
        .keys()
        .filter(|path| {
            if recurse {
                path.starts_with(&folder)
            } else {
                path.parent() == Some(&folder)
            }
        })
        .count();
    match read_folders_and_dirs(filter, &package.path, &folder, recurse, false, false) {
        Ok((found, _, _)) => {
            found.len() != recorded
                || found.iter().any(|(path, file)| {
                    scanned
                        .get(path)
                        .is_none_or(|scanned| scanned.modified != file.modified)
                })
        }
        Err(_) => recorded > 0,
    }
}

/// Given a projects' root folder and a `config::Source`, this recursively creates all the
/// sources in a flat list. In the process, it removes the children, as they are being resolved
/// because of the recursiveness. So you get a flat list of files back, retaining the type_ and
/// whether it needs to recurse into all structures
fn get_source_dirs(source: config::Source, sub_path: Option<PathBuf>) -> AHashSet<config::PackageSource> {
    let mut source_folders: AHashSet<config::PackageSource> = AHashSet::new();

    let source_folder = source.to_qualified_without_children(sub_path.to_owned());
    source_folders.insert(source_folder.to_owned());

    let (subdirs, full_recursive) = match source.to_owned() {
        config::Source::Shorthand(_)
        | config::Source::Qualified(config::PackageSource { subdirs: None, .. }) => (None, false),
        config::Source::Qualified(config::PackageSource {
            subdirs: Some(config::Subdirs::Recurse(recurse)),
            ..
        }) => (None, recurse),
        config::Source::Qualified(config::PackageSource {
            subdirs: Some(config::Subdirs::Qualified(subdirs)),
            ..
        }) => (Some(subdirs), false),
    };

    if !full_recursive {
        let sub_path = Path::new(&source_folder.dir).to_path_buf();
        subdirs
            .unwrap_or(vec![])
            .par_iter()
            .map(|subsource| {
                get_source_dirs(
                    subsource
                        .set_type(source.get_type())
                        .set_feature(source.get_feature()),
                    Some(sub_path.to_owned()),
                )
            })
            .collect::<Vec<AHashSet<config::PackageSource>>>()
            .into_iter()
            .for_each(|subdir| source_folders.extend(subdir))
    }

    source_folders
}

pub fn read_config(package_dir: &Path) -> Result<Config> {
    let rescript_json_path = package_dir.join("rescript.json");
    let bsconfig_json_path = package_dir.join("bsconfig.json");

    if rescript_json_path.exists() {
        Config::new(&rescript_json_path)
    } else {
        Config::new(&bsconfig_json_path)
    }
}

pub fn read_dependency(
    package_name: &str,
    package_config: &Config,
    project_context: &ProjectContext,
) -> Result<PathBuf> {
    let path = helpers::try_package_path(package_config, project_context, package_name)?;

    let canonical_path = match path
        .canonicalize()
        .map(StrippedVerbatimPath::to_stripped_verbatim_path)
    {
        Ok(canonical_path) => Ok(canonical_path),
        Err(e) => Err(anyhow!(
            "Failed canonicalizing the package \"{}\" path \"{}\" (are node_modules up-to-date?)...\nMore details: {}",
            package_name,
            path.to_string_lossy(),
            e
        )),
    }?;

    Ok(canonical_path)
}

/// Retain dependency context for CLI exit codes and recovery watches after config errors.
#[derive(Debug)]
pub struct DependencyError {
    pub package_path: Option<PathBuf>,
    package_name: String,
    root_path: PathBuf,
}

impl fmt::Display for DependencyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.package_path {
            // rewatch-ocaml's `Project_context.require_dependency_directory`.
            None => write!(
                f,
                "Could not resolve dependency {} of the package at '{}'. Is it installed?",
                self.package_name,
                self.root_path.display()
            ),
            Some(_) => write!(
                f,
                "Could not build package tree for '{}' at path '{}'. Error",
                self.package_name,
                self.root_path.display()
            ),
        }
    }
}

impl error::Error for DependencyError {}

/// A source folder that a configuration names could not be read.
#[derive(Debug)]
pub struct SourceFolderError {
    missing: bool,
    dir: PathBuf,
    package_name: String,
    package_dir: PathBuf,
}

impl SourceFolderError {
    /// The path of the folder when there was nothing at it.
    pub fn missing_folder(&self) -> Option<PathBuf> {
        self.missing.then(|| self.package_dir.join(&self.dir))
    }
}

impl fmt::Display for SourceFolderError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "Could not read source folder {:?} specified by package {} at {:?}",
            self.dir, self.package_name, self.package_dir
        )
    }
}

/// What reading the package tree does with a dependency it cannot use: one
/// that is not installed, or has no or an invalid configuration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnusableDependencies {
    /// Fail: a build needs every dependency.
    Fail,
    /// Report and skip it: such a dependency holds nothing a build wrote, so
    /// `rescript clean` still cleans the other packages.
    Skip,
}

/// Given a config, recursively finds all dependencies.
/// 1. It starts with registering dependencies and
///    prevents the operation for the ones which are already
///    registered for the parent packages. Especially relevant for peerDependencies.
/// 2. In parallel performs IO to read the dependencies config and
///    recursively continues operation for their dependencies as well.
/// 3. Detects and warns about duplicate packages (same name, different paths).
fn read_dependencies(
    registered_dependencies_set: &mut AHashSet<String>,
    project_context: &ProjectContext,
    package_config: &Config,
    is_local_dep: bool,
    prod: bool,
    unusable: UnusableDependencies,
) -> Result<Vec<Dependency>> {
    let mut dependencies: Vec<String> = package_config.get_dependency_names();

    // Concatenate dev dependencies if is_local_dep is true and not in prod mode
    if is_local_dep && !prod {
        dependencies.extend(package_config.get_dev_dependency_names());
    }

    dependencies
        .iter()
        .filter_map(|package_name| {
            if registered_dependencies_set.contains(package_name) {
                // Package already registered - check for duplicate (different path)
                // Re-resolve from current package and from root to compare paths
                if let Ok(current_path) = read_dependency(package_name, package_config, project_context)
                    && let Ok(chosen_path) =
                        read_dependency(package_name, &project_context.current_config, project_context)
                    && current_path != chosen_path
                {
                    // Different paths - this is a duplicate
                    let root_path = project_context.get_root_path();
                    let chosen_relative = chosen_path.strip_prefix(root_path).unwrap_or(&chosen_path);
                    let duplicate_relative = current_path.strip_prefix(root_path).unwrap_or(&current_path);
                    let current_package_path = package_config
                        .path
                        .parent()
                        .map(|p| p.to_path_buf())
                        .unwrap_or_else(|| PathBuf::from("."));
                    let parent_relative = current_package_path
                        .strip_prefix(root_path)
                        .unwrap_or(&current_package_path);

                    eprintln!(
                        "warning: duplicated package: {} ./{} (chosen) vs ./{} in ./{}",
                        package_name,
                        chosen_relative.to_string_lossy(),
                        duplicate_relative.to_string_lossy(),
                        parent_relative.to_string_lossy()
                    );
                }
                None
            } else {
                registered_dependencies_set.insert(package_name.to_owned());
                Some(package_name.to_owned())
            }
        })
        .collect::<Vec<String>>()
        // Read all config files in parallel instead of blocking
        .par_iter()
        .map(|package_name| -> Result<Option<Dependency>> {
            let dependency_error = |package_path| DependencyError {
                package_path,
                package_name: package_name.clone(),
                root_path: project_context.get_root_path().to_path_buf(),
            };
            // The error names the dependency and where it is required; the
            // lookup's own failure adds nothing to it.
            let canonical_path = match read_dependency(package_name, package_config, project_context) {
                Ok(path) => Ok(path),
                Err(_) => Err(anyhow::Error::new(dependency_error(None))),
            };
            let resolved = canonical_path.and_then(|canonical_path| {
                read_config(&canonical_path)
                    .with_context(|| dependency_error(Some(canonical_path.clone())))
                    .map(|config| (canonical_path, config))
            });
            let (canonical_path, config) = match (resolved, unusable) {
                (Ok(resolved), _) => resolved,
                (Err(error), UnusableDependencies::Fail) => return Err(error),
                (Err(error), UnusableDependencies::Skip) => {
                    eprintln!("Skipping a dependency: {error:#}");
                    return Ok(None);
                }
            };

            let is_local_dep = is_local_dependency(project_context, &canonical_path);

            let dependencies = read_dependencies(
                &mut registered_dependencies_set.to_owned(),
                project_context,
                &config,
                is_local_dep,
                prod,
                unusable,
            )
            .with_context(|| format!("Could not read dependencies of '{package_name}'"))?;

            Ok(Some(Dependency {
                name: package_name.to_owned(),
                config,
                path: canonical_path,
                dependencies,
                is_local_dep,
            }))
        })
        .collect::<Result<Vec<_>>>()
        .map(|dependencies| dependencies.into_iter().flatten().collect())
}

/// Whether the build owns the dependency at `canonical_path`: compiles its dev
/// sources, reports its warnings, cleans and watches it.
fn is_local_dependency(project_context: &ProjectContext, canonical_path: &Path) -> bool {
    match &project_context.monorepo_context {
        // A build started in a project with no parent workspace owns every
        // package below the project outside node_modules, such as packages
        // nested in it and linked from a node_modules above it
        // (rewatch-ocaml/project_context.ml, `dependency_is_local_canonical`).
        // Dependency paths are canonical, so the root is compared canonical.
        None | Some(MonoRepoContext::MonorepoRoot { .. }) => {
            let root = project_context.get_root_path();
            let root = root
                .canonicalize()
                .map(StrippedVerbatimPath::to_stripped_verbatim_path)
                .unwrap_or_else(|_| root.to_path_buf());
            helpers::is_local_package(&root, canonical_path)
        }
        // A build started in a workspace member owns only that member: the
        // other workspace packages resolve through the workspace, but owning
        // them would include their dev sources, clean their outputs and
        // watch them (rewatch-ocaml/project_context.ml,
        // `dependency_is_local_canonical`).
        Some(MonoRepoContext::MonorepoPackage { .. }) => false,
    }
}

fn flatten_dependencies(dependencies: Vec<Dependency>) -> Vec<Dependency> {
    let mut flattened: Vec<Dependency> = Vec::new();
    for mut dep in dependencies {
        let children = std::mem::take(&mut dep.dependencies);
        flattened.push(dep);
        flattened.extend(flatten_dependencies(children));
    }
    flattened
}

fn read_package_name(package_dir: &Path) -> Result<String> {
    let read_name = |file_name: &str| -> Result<Option<String>> {
        let path = package_dir.join(file_name);
        if !Path::exists(&path) {
            return Ok(None);
        }

        let contents =
            fs::read_to_string(&path).map_err(|e| anyhow!("Could not read {}: {}", file_name, e))?;
        let json: serde_json::Value =
            serde_json::from_str(&contents).map_err(|e| anyhow!("Could not parse {}: {}", file_name, e))?;

        Ok(json["name"].as_str().map(|name| name.to_string()))
    };

    if let Some(name) = read_name("package.json")? {
        return Ok(name);
    }

    if let Some(name) = read_name("rescript.json")? {
        return Ok(name);
    }

    if let Some(name) = read_name("bsconfig.json")? {
        return Ok(name);
    }

    Err(anyhow!(
        "No name field found in package.json or rescript.json in {}",
        package_dir.to_string_lossy()
    ))
}

/// Looks up the best-effort issue tracker URL for a package by reading its
/// package.json, preferring `bugs.url`, then deriving from `repository`.
/// Returns None if no tracker could be inferred.
pub fn read_issue_tracker_url(package_dir: &Path) -> Option<String> {
    let contents = fs::read_to_string(package_dir.join("package.json")).ok()?;
    let json: serde_json::Value = serde_json::from_str(&contents).ok()?;

    let extract_url = |v: &serde_json::Value| -> Option<String> {
        match v {
            serde_json::Value::String(s) => Some(s.to_owned()),
            serde_json::Value::Object(o) => o.get("url").and_then(|u| u.as_str()).map(String::from),
            _ => None,
        }
    };

    if let Some(bugs_url) = json.get("bugs").and_then(extract_url) {
        return Some(bugs_url);
    }

    json.get("repository")
        .and_then(extract_url)
        .map(|repo| issues_url_from_repository(&repo))
}

fn issues_url_from_repository(repo: &str) -> String {
    let cleaned = repo.trim_start_matches("git+").trim_end_matches(".git");

    // npm shorthand (no scheme, no user@): treat as github-style "owner/repo"
    if !cleaned.contains("://") && !cleaned.contains('@') {
        let path = cleaned.trim_start_matches("github:");
        return format!("https://github.com/{path}/issues");
    }

    format!("{cleaned}/issues")
}

/// The package in `package_path`. `installed_name` is the name its dependents have
/// it under, `None` for the root. For an npm alias (`"pc-old": "npm:pc@1"`)
/// that is not the name in its package.json; it is the one an import finds
/// the package by. The namespace stays that of its own name.
fn make_package(
    config: config::Config,
    package_path: &Path,
    installed_name: Option<&str>,
    is_local_dep: bool,
) -> Result<Package> {
    let is_root = installed_name.is_none();
    let source_folders = match config.sources.to_owned() {
        Some(config::OneOrMore::Single(source)) => get_source_dirs(source, None),
        Some(config::OneOrMore::Multiple(sources)) => {
            let mut source_folders: AHashSet<config::PackageSource> = AHashSet::new();
            sources
                .iter()
                .map(|source| get_source_dirs(source.to_owned(), None))
                .collect::<Vec<AHashSet<config::PackageSource>>>()
                .into_iter()
                .for_each(|source| source_folders.extend(source));
            source_folders
        }
        None => {
            if !is_root {
                let package_path_str = package_path.to_string_lossy();
                eprintln!(
                    "warning: package '{}' has not defined any sources, but is not the root package. This is likely a mistake. It is located: {}",
                    config.name, package_path_str
                );
            }

            AHashSet::new()
        }
    };

    let package_name = read_package_name(package_path)?;
    if package_name != config.name {
        log::warn!(
            "\nPackage name mismatch for {}:\n\
The package.json name is \"{}\", while the rescript.json name is \"{}\"\n\
This inconsistency will cause issues with package resolution.\n",
            package_path.to_string_lossy(),
            package_name,
            config.name,
        );
    }
    let (name, import_name) = match installed_name {
        Some(installed) if installed != package_name => (installed.to_owned(), installed.to_owned()),
        _ => (package_name, config.name.clone()),
    };

    Ok(Package {
        prebuilt: false,
        check_only: false,
        name,
        import_name,
        source_folders,
        source_files: None,
        namespace: config.get_namespace(),
        config,
        modules: None,
        // we canonicalize the path name so it's always the same
        path: package_path
            .canonicalize()
            .map(StrippedVerbatimPath::to_stripped_verbatim_path)
            .expect("Could not canonicalize"),
        dirs: None,
        gentype_dirs: None,
        gentype_outputs: None,
        is_local_dep,
        is_root,
    })
}

fn read_packages(
    project_context: &ProjectContext,
    prod: bool,
    unusable: UnusableDependencies,
) -> Result<AHashMap<String, Package>> {
    // Store all packages and completely deduplicate them
    let mut map: AHashMap<String, Package> = AHashMap::new();

    let current_package = {
        let config = &project_context.current_config;
        let folder = config
            .path
            .parent()
            .ok_or_else(|| anyhow!("Could not the read parent folder or a rescript.json file"))?;
        make_package(config.to_owned(), folder, None, true)?
    };

    map.insert(current_package.name.to_string(), current_package);

    let mut registered_dependencies_set: AHashSet<String> = AHashSet::new();
    let dependencies = flatten_dependencies(read_dependencies(
        &mut registered_dependencies_set,
        project_context,
        &project_context.current_config,
        /* is local dep */ true,
        prod,
        unusable,
    )?);

    for d in dependencies.iter() {
        if !map.contains_key(&d.name) {
            let package = make_package(d.config.to_owned(), &d.path, Some(&d.name), d.is_local_dep)?;
            map.insert(d.name.to_string(), package);
        }
    }
    name_shared_folders(&mut map);

    Ok(map)
}

/// Leaves one package of a folder that is installed under several names: its
/// modules are of one package, and one worker writes its build record. It
/// is the root, or the first by name that is not an alias, or the first.
/// Dependencies on the other names become dependencies on it. O(packages),
/// a sort of them, and their dependencies when a folder has several names.
fn name_shared_folders(packages: &mut AHashMap<String, Package>) {
    let mut chosen: AHashMap<&Path, (bool, bool, &String)> = AHashMap::new();
    for (name, package) in by_name(packages) {
        let candidate = (!package.is_root, *name != package.config.name, name);
        let first = chosen.entry(&package.path).or_insert(candidate);
        *first = candidate.min(*first);
    }
    if chosen.len() == packages.len() {
        return;
    }
    let renamed: AHashMap<String, String> = packages
        .iter()
        .map(|(name, package)| (name, chosen[package.path.as_path()].2))
        .filter(|(name, chosen)| name != chosen)
        .map(|(name, chosen)| (name.clone(), chosen.clone()))
        .collect();
    packages.retain(|name, _| !renamed.contains_key(name));
    for package in packages.values_mut() {
        let config = &mut package.config;
        for dependency in (config.dependencies.iter_mut())
            .chain(config.dev_dependencies.iter_mut())
            .flatten()
        {
            if let Some(name) = renamed.get(dependency.name()) {
                dependency.set_name(name);
            }
        }
    }
}

/// `get_source_files` is essentially a wrapper around `read_structure`, which read a
/// list of files in a folder to a hashmap of `string` / `fs::Metadata` (file metadata). Reason for
/// this wrapper is the recursiveness of the `config.json` subfolders. Some sources in config
/// can be specified as being fully recursive (`{ subdirs: true }`). This wrapper pulls out that
/// data from the config and pushes it forwards. Another thing is the 'type_', some files / folders
/// can be marked with the type 'dev'. Which means that they may not be around in the distributed
/// NPM package. The file reader allows for this, just warns when this happens.
/// TODO -> Check whether we actually need the `fs::Metadata`
fn get_source_files(
    package_name: &String,
    package_dir: &Path,
    filter: &Option<regex::Regex>,
    source: &config::PackageSource,
    build_dev_deps: bool,
    record_entries: bool,
) -> Result<(AHashMap<PathBuf, SourceFileMeta>, Option<Vec<PathBuf>>, DirectoryEntries)> {
    let recurse = match source {
        config::PackageSource {
            subdirs: Some(config::Subdirs::Recurse(subdirs)),
            ..
        } => *subdirs,
        _ => false,
    };

    let path_dir = Path::new(&source.dir);
    let is_type_dev = source.is_type_dev();

    if !build_dev_deps && is_type_dev {
        return Ok((AHashMap::new(), None, AHashMap::new()));
    }

    let (map, dirs, outputs) = read_folders_and_dirs(
        filter,
        package_dir,
        path_dir,
        recurse,
        is_type_dev,
        record_entries,
    )
    .with_context(|| SourceFolderError {
        missing: !package_dir.join(path_dir).exists(),
        dir: path_dir.to_path_buf(),
        package_name: package_name.clone(),
        package_dir: package_dir.to_path_buf(),
    })?;

    Ok((map, Some(dirs), outputs))
}

/// This takes the tree of packages, and finds all the source files for each, adding them to the
/// respective packages.
fn extend_with_children(
    filter: &Option<regex::Regex>,
    mut build: AHashMap<String, Package>,
    prod: bool,
) -> Result<AHashMap<String, Package>> {
    // In the order of the names: the first folder that cannot be read is the
    // error.
    let mut packages: Vec<_> = build.iter_mut().collect();
    packages.sort_unstable_by_key(|(name, _)| *name);
    for (_key, package) in packages {
        let _span = info_span!("build.load_package_sources", package = %package.name).entered();
        let mut map: AHashMap<PathBuf, SourceFileMeta> = AHashMap::new();
        let mut sources: Vec<config::PackageSource> = package.source_folders.iter().cloned().collect();
        // A file two folders list is what the later says: the inner folder.
        sources.sort_by(|a, b| (&a.dir, a.is_type_dev()).cmp(&(&b.dir, b.is_type_dev())));
        let source_maps = sources
            .par_iter()
            .map(|source| {
                get_source_files(
                    &package.name,
                    Path::new(&package.path),
                    filter,
                    source,
                    package.is_local_dep && !prod,
                    package.config.gentype_config.is_some(),
                )
            })
            .collect::<Result<Vec<_>>>()?;
        let mut walked_dirs = Vec::with_capacity(source_maps.len());
        let mut outputs = AHashMap::new();
        for (source, (source_map, dirs, source_outputs)) in sources.into_iter().zip(source_maps) {
            outputs.extend(source_outputs);
            map.extend(source_map);
            walked_dirs.push((source, dirs));
        }

        let mut modules = AHashSet::from_iter(
            map.keys()
                .map(|key| helpers::file_path_to_module_name(key, &package.namespace)),
        );
        match package.namespace.to_owned() {
            Namespace::Namespace(namespace) => {
                let _ = modules.insert(namespace);
            }
            Namespace::NamespaceWithEntry { namespace, entry: _ } => {
                let _ = modules.insert("@".to_string() + &namespace);
            }
            Namespace::NoNamespace => (),
        }
        package.modules = Some(modules);
        let mut dirs = AHashSet::new();
        map.keys().for_each(|path| {
            let dir = std::path::Path::new(&path).parent().unwrap();
            dirs.insert(dir.to_owned());
        });
        package.dirs = Some(dirs);
        if package.config.gentype_config.is_some() {
            package.gentype_dirs = Some(collect_gentype_source_dirs(package, Some(&walked_dirs)));
        }
        package.gentype_outputs = package.config.gentype_config.as_ref().map(|_| outputs);
        package.source_files = Some(Arc::new(map));
    }
    Ok(build)
}

/// What GenType asks of the build to import from a package with `config`: the
/// compiled modules of each of its `dependencies`, with their directories. A
/// package keeps the source files the walk above found for it, so listing them
/// reads no directory.
///
/// Cost: one clone of a name and a reference a dependency; a module costs
/// nothing before GenType resolves an import.
pub fn list_gentype_dependencies(config: &Config, packages: &AHashMap<String, Package>) -> ListDependencies {
    let dependencies: Vec<_> = config
        .dependencies
        .iter()
        .flatten()
        .filter_map(|dependency| {
            let package = packages.get(dependency.name())?;
            let source_files = package.source_files.clone()?;
            Some((
                dependency.name().to_string(),
                package.namespace.clone(),
                package.path.clone(),
                source_files,
            ))
        })
        .collect();
    Box::new(move || {
        dependencies
            .iter()
            .map(|(package, namespace, root, source_files)| {
                gentype_dependency(package, namespace, root, source_files)
            })
            .collect()
    })
}

/// OCaml has the directory from the name an `.ast` records for its source, in
/// which `.` and `..` are resolved, and leaves out one outside the package.
fn gentype_dependency(
    package: &str,
    namespace: &Namespace,
    root: &Path,
    source_files: &AHashMap<PathBuf, SourceFileMeta>,
) -> GentypeDependency {
    let mut modules: Vec<DependencyModule> = source_files
        .keys()
        .filter(|path| {
            path.extension()
                .and_then(|extension| extension.to_str())
                .is_some_and(helpers::is_implementation_file)
        })
        .filter_map(|path| {
            let source = helpers::ocaml_absname(&root.join(path));
            Some(DependencyModule {
                compiled_name: helpers::file_path_to_compiler_asset_basename(path, namespace),
                dir: source
                    .strip_prefix(root)
                    .ok()?
                    .parent()?
                    .to_string_lossy()
                    .into_owned(),
            })
        })
        // The namespace has no source, and belongs to the root of the package.
        .chain(namespace.to_suffix().map(|compiled_name| DependencyModule {
            compiled_name,
            dir: String::new(),
        }))
        .collect();
    modules.sort_by(|a, b| a.compiled_name.cmp(&b.compiled_name));
    GentypeDependency {
        package: package.to_string(),
        modules,
    }
}

/// Walks a package's declared source folders and returns every directory
/// reachable under them (honoring `subdirs: true`), relative to the package
/// root. Gentype needs every such directory — including ones containing only
/// `.ts` shims — to resolve cross-file imports, so `package.dirs` (which
/// tracks only dirs with `.res` source files) isn't enough.
///
/// `walked` pairs each source folder with the folders the source walk listed
/// for it (see [`read_folders_and_dirs`]), `None` for one it did not walk;
/// without it, every source folder is walked here.
fn collect_gentype_source_dirs(
    package: &Package,
    walked: Option<&[(config::PackageSource, Option<Vec<PathBuf>>)]>,
) -> Vec<PathBuf> {
    let mut out: Vec<PathBuf> = Vec::new();
    let root = &package.path;

    fn walk_recursive(root: &Path, rel: &Path, out: &mut Vec<PathBuf>) {
        let abs = if rel.as_os_str().is_empty() {
            root.to_path_buf()
        } else {
            root.join(rel)
        };
        let Ok(meta) = std::fs::metadata(&abs) else {
            return;
        };
        if !meta.is_dir() {
            return;
        }
        out.push(rel.to_path_buf());
        out.extend(walk_children(root, rel, &abs));
    }

    // Subdirectories are walked in parallel; results are concatenated in
    // directory-entry order, so the output is identical to a serial walk.
    fn walk_children(root: &Path, rel: &Path, abs: &Path) -> Vec<PathBuf> {
        let Ok(entries) = std::fs::read_dir(abs) else {
            return Vec::new();
        };
        let child_dirs: Vec<PathBuf> = entries
            .flatten()
            .filter(|entry| {
                // `file_type` comes from the directory entry itself, so this
                // avoids an lstat per file. Like `DirEntry::metadata`, it does
                // not follow symlinks.
                entry.file_type().is_ok_and(|file_type| file_type.is_dir())
            })
            .map(|entry| rel.join(entry.file_name()))
            .collect();
        child_dirs
            .par_iter()
            .map(|child| {
                let mut out = Vec::new();
                walk_recursive(root, child, &mut out);
                out
            })
            .collect::<Vec<_>>()
            .into_iter()
            .flatten()
            .collect()
    }

    let sources: Vec<(&config::PackageSource, Option<&Vec<PathBuf>>)> = match walked {
        Some(walked) => walked
            .iter()
            .map(|(source, dirs)| (source, dirs.as_ref()))
            .collect(),
        None => package
            .source_folders
            .iter()
            .map(|source| (source, None))
            .collect(),
    };
    for (source, dirs) in sources {
        let rel = PathBuf::from(&source.dir);
        // The source walk read the same folders, except that it follows
        // symlinked folders, which it leaves out of this list; it only lists
        // subfolders for `subdirs: true`.
        if let Some(dirs) = dirs {
            out.extend(dirs.iter().cloned());
            continue;
        }
        match &source.subdirs {
            Some(config::Subdirs::Recurse(true)) => walk_recursive(root, &rel, &mut out),
            _ => {
                if root.join(&rel).is_dir() {
                    out.push(rel);
                }
            }
        }
    }
    out
}

/// Computes the active feature set for every package. Rules:
///
/// - The root package's active set comes from the `--features` CLI flag. When the flag is
///   absent, all features declared in the root config are active (default = all).
/// - For every other package, we scan every consumer (any package that lists this one in its
///   `dependencies` or `dev-dependencies`). A shorthand entry (or an object entry without a
///   `features` field) means the consumer wants all features of the dep. An entry with a
///   `features` list means the consumer wants exactly those. When any consumer requests "all"
///   or no consumer requests anything, the dep builds with all of its declared features.
///   Otherwise we take the union of specific feature requests and pass it through the dep's
///   own `features` map for transitive expansion.
///
/// `dev-dependencies` only contribute when that edge is actually traversed by
/// `read_dependencies` — i.e. when the consumer is a local dep and we're not in `--prod`. This
/// keeps dev-only feature requests (e.g. a shorthand `dev-dependencies` entry that would flip
/// everything to "all features") from leaking into production builds.
fn compute_active_features(
    packages: &AHashMap<String, Package>,
    cli_features: Option<&Vec<String>>,
    prod: bool,
) -> Result<AHashMap<String, AHashSet<String>>> {
    let mut result: AHashMap<String, AHashSet<String>> = AHashMap::new();

    for (package_name, package) in by_name(packages) {
        let request = if package.is_root {
            match cli_features {
                None => FeatureRequest::All,
                Some(list) => FeatureRequest::Only(list.iter().cloned().collect()),
            }
        } else {
            let mut request = FeatureRequest::NoConsumer;
            for consumer in packages.values() {
                // `dependencies` always contribute.
                if let Some(deps) = consumer.config.dependencies.as_ref() {
                    for dep in deps {
                        if dep.name() == package_name {
                            request.add(dep.features());
                        }
                    }
                }
                // `dev-dependencies` only contribute when that edge is actually traversed:
                // local consumer, not `--prod`. Matches `read_dependencies`.
                if consumer.is_local_dep
                    && !prod
                    && let Some(dev_deps) = consumer.config.dev_dependencies.as_ref()
                {
                    for dep in dev_deps {
                        if dep.name() == package_name {
                            request.add(dep.features());
                        }
                    }
                }
            }
            request
        };

        let closure = match request {
            // Defensive: if no consumer edge was found at all, keep all
            // features. An empty `Only` set is a *valid* request
            // (`"features": []` means "untagged only").
            FeatureRequest::NoConsumer | FeatureRequest::All => package.config.collect_declared_features(),
            FeatureRequest::Only(requested) => {
                config::resolve_active_features(&requested, package.config.features.as_ref())
                    .map_err(|e| anyhow!("Invalid features for package '{}': {}", package_name, e))?
            }
        };

        result.insert(package_name.clone(), closure);
    }

    Ok(result)
}

/// The features a package's consumers request, merged over every consumer
/// entry.
enum FeatureRequest {
    /// No consumer entry names the package.
    NoConsumer,
    /// Only these features (and what they imply).
    Only(AHashSet<String>),
    /// Every declared feature: some entry did not list features.
    All,
}

impl FeatureRequest {
    fn add(&mut self, features: Option<&Vec<String>>) {
        match (&mut *self, features) {
            (FeatureRequest::All, _) => {}
            (_, None) => *self = FeatureRequest::All,
            (FeatureRequest::Only(requested), Some(list)) => requested.extend(list.iter().cloned()),
            (FeatureRequest::NoConsumer, Some(list)) => {
                *self = FeatureRequest::Only(list.iter().cloned().collect())
            }
        }
    }
}

/// The packages of a project with their source files: [`read`], then [`scan`].
/// A build takes the locks of the packages between the two.
#[instrument(name = "packages.make", skip_all)]
pub fn make(
    filter: &Option<regex::Regex>,
    project_context: &ProjectContext,
    show_progress: bool,
    prod: bool,
    cli_features: Option<&Vec<String>>,
) -> Result<AHashMap<String, Package>> {
    let packages = read(
        project_context,
        show_progress,
        prod,
        UnusableDependencies::Fail,
    )?;
    scan(filter, packages, prod, cli_features)
}

/// The packages as their configurations describe them, each folder once. No
/// source folder is read. Cost: O(packages and their dependencies).
pub fn read(
    project_context: &ProjectContext,
    show_progress: bool,
    prod: bool,
    unusable: UnusableDependencies,
) -> Result<AHashMap<String, Package>> {
    read_packages(project_context, prod, unusable).inspect_err(|_| {
        if show_progress {
            println!(
                "{} {} Error building package tree.",
                console::style("[1/2]").bold().dim(),
                CROSS
            );
        }
    })
}

/// The real path and the name of every package. Cost: O(packages), sorted.
pub fn folders(packages: &AHashMap<String, Package>) -> BTreeMap<PathBuf, String> {
    packages
        .values()
        .map(|package| (package.path.clone(), package.name.clone()))
        .collect()
}

/// Add the source files of the active features to the packages [`read`] gave.
/// Cost: O(files in the source folders).
pub fn scan(
    filter: &Option<regex::Regex>,
    mut packages: AHashMap<String, Package>,
    prod: bool,
    cli_features: Option<&Vec<String>>,
) -> Result<AHashMap<String, Package>> {
    let active_features = compute_active_features(&packages, cli_features, prod)?;

    // Drop source directories whose feature tag is not in the package's active set.
    // Untagged source dirs remain; they're included regardless of the feature selection.
    for (package_name, package) in packages.iter_mut() {
        if let Some(active) = active_features.get(package_name) {
            package
                .source_folders
                .retain(|source| source.is_feature_enabled(active));
        }
    }

    extend_with_children(filter, packages, prod)
}

#[instrument(name = "packages.parse_packages", skip_all)]
pub fn parse_packages(build_state: &mut BuildState) -> Result<()> {
    // Nothing below reads `build_state.packages`, so take the map out instead
    // of cloning every package, and put it back afterwards.
    let packages = std::mem::take(&mut build_state.packages);
    let result = parse_packages_inner(build_state, &packages);
    build_state.packages = packages;
    result
}

fn create_dir(path: &Path) -> Result<()> {
    helpers::create_path(path).map_err(|e| anyhow!("Could not create {}: {e}", path.display()))
}

/// The packages in the order of their names: what a build reports, or
/// chooses, must not follow the order of the hash map.
fn by_name(packages: &AHashMap<String, Package>) -> Vec<(&String, &Package)> {
    let mut packages: Vec<_> = packages.iter().collect();
    packages.sort_unstable_by_key(|(name, _)| *name);
    packages
}

/// The files that name one module twice, found while the packages are parsed:
/// each entry is a module name and a file that has it.
#[derive(Default)]
struct DuplicateModules(Vec<(String, PathBuf)>);

impl DuplicateModules {
    /// `existing` has the name `module_name` that `file` has too: a duplicate,
    /// unless it is that file, as two entries of `sources` can lead to. O(1).
    fn add(
        &mut self,
        packages: &AHashMap<String, Package>,
        module_name: &str,
        existing: &Module,
        file: PathBuf,
    ) {
        let package = &packages[&existing.package_name];
        let existing = match &existing.source_type {
            SourceType::SourceFile(source_file) => package.path.join(&source_file.implementation.path),
            SourceType::MlMap(_) => namespace_file(package),
        };
        if existing != file {
            self.0.push((module_name.to_string(), existing));
            self.0.push((module_name.to_string(), file));
        }
    }

    /// The first module by name with its first two files by path, whatever
    /// order they were found in. `root` is the directory paths are shown from.
    fn error(mut self, root: &Path) -> Option<anyhow::Error> {
        self.0.sort();
        self.0.dedup();
        let [(module_name, first), (_, second)] = self.0.get(..2)? else {
            return None;
        };
        // Package paths are canonical.
        let root = root
            .canonicalize()
            .map(StrippedVerbatimPath::to_stripped_verbatim_path)
            .unwrap_or_else(|_| root.to_path_buf());
        let display = |path: &Path| path.strip_prefix(&root).unwrap_or(path).display().to_string();
        let is_source = |path: &Path| {
            path.extension()
                .and_then(|extension| extension.to_str())
                .is_some_and(helpers::is_source_file)
        };
        let advice = if is_source(first) && is_source(second) {
            "Rename one of these files."
        } else {
            "A namespace is a module too: change it, or rename the file."
        };
        Some(anyhow!(
            "Duplicate module name: {module_name}. Found in {} and {}. {advice}",
            display(first),
            display(second),
        ))
    }
}

/// The configuration that gives a package its namespace.
fn namespace_file(package: &Package) -> PathBuf {
    match package.config.path.file_name() {
        Some(name) => package.path.join(name),
        None => package.path.clone(),
    }
}

/// Fill the modules of `build_state` from the sources of `packages`. A module
/// name belongs to one file of one package, or to one namespace: any other
/// file with it is an error.
fn parse_packages_inner(build_state: &mut BuildState, packages: &AHashMap<String, Package>) -> Result<()> {
    let package_specs = build_state.get_root_config().get_package_specs();
    let mut duplicates = DuplicateModules::default();
    for (package_name, package) in by_name(packages) {
        debug!("Parsing package: {package_name}");
        if let Some(package_modules) = &package.modules {
            build_state.module_names.extend(package_modules.iter().cloned())
        }
        if !build_state.check_only {
            create_dir(&package.get_build_path())?;
        }

        for spec in package_specs.iter() {
            if !build_state.check_only && !spec.in_source {
                // we don't want to calculate this if we don't have out of source specs
                // we do this twice, but we almost never have multiple package specs
                // so this optimization is less important
                let relative_dirs: AHashSet<PathBuf> = match &package.source_files {
                    Some(source_files) => source_files
                        .keys()
                        .map(|source_file| {
                            Path::new(source_file)
                                .parent()
                                .expect("parent dir not found")
                                .to_owned()
                        })
                        .collect(),
                    _ => AHashSet::new(),
                };
                let output_root = if spec.is_common_js() {
                    package.get_js_path()
                } else {
                    package.get_esmodule_path()
                };
                create_dir(&output_root)?;
                for path_buf in relative_dirs.iter() {
                    create_dir(&output_root.join(path_buf))?;
                }
            }
        }

        if let Some(namespace) = package.namespace.to_suffix() {
            // generate the mlmap "AST" file for modules that have a namespace configured
            let source_files = match &package.source_files {
                Some(source_files) => source_files.keys().collect::<Vec<&PathBuf>>(),
                None => unreachable!(),
            };
            let entry = match &package.namespace {
                packages::Namespace::NamespaceWithEntry { entry, namespace: _ } => Some(entry),
                _ => None,
            };

            let depending_modules = source_files
                .iter()
                .map(|path| helpers::file_path_to_module_name(path, &packages::Namespace::NoNamespace))
                .filter(|module_name| {
                    if let Some(entry) = entry {
                        module_name != entry
                    } else {
                        true
                    }
                })
                .filter(|module_name| helpers::is_non_exotic_module_name(module_name))
                .collect::<AHashSet<String>>();

            // Only the file-backed reference build reads the map; in-process
            // builds register the namespace from the package (see
            // `compile::namespace_aliases`), so a check-only build, which
            // writes nothing, only names it.
            let mlmap = if build_state.check_only {
                namespaces::mlmap_path(package, &namespace)
            } else {
                namespaces::gen_mlmap(package, &namespace, &depending_modules)?
            };

            // mlmap will be compiled in the AST generation step
            // compile_mlmap(&package, namespace, &project_root);
            let deps = source_files
                .iter()
                .filter(|path| {
                    helpers::is_non_exotic_module_name(&helpers::file_path_to_module_name(
                        path,
                        &packages::Namespace::NoNamespace,
                    ))
                })
                .map(|path| helpers::file_path_to_module_name(path, &package.namespace))
                .filter(|module_name| {
                    if let Some(entry) = entry {
                        module_name != entry
                    } else {
                        true
                    }
                })
                .collect::<AHashSet<String>>();

            let module_name = helpers::file_path_to_module_name(&mlmap, &packages::Namespace::NoNamespace);
            if let Some(existing) = build_state.modules.get(&module_name) {
                duplicates.add(packages, &module_name, existing, namespace_file(package));
            } else {
                build_state.insert_module(
                    &module_name,
                    Module {
                        deps_dirty: false,
                        source_type: SourceType::MlMap(MlMap { parse_dirty: false }),
                        deps,
                        dependents: AHashSet::new(),
                        package_name: package.name.to_owned(),
                        compile_dirty: false,
                        // Not sure if this is correct
                        is_type_dev: false,
                    },
                );
            }
        }

        debug!("Building source file-tree for package: {}", package.name);
        if let Some(source_files) = &package.source_files {
            // The implementations first, so that a name that is taken is never
            // that of the file's own interface.
            let mut interfaces = Vec::new();
            // Reported after the loop, in the order of the paths.
            let mut mismatched_interfaces = Vec::new();
            let mut skipped_interfaces = Vec::new();
            for (file, metadata) in source_files.iter() {
                let extension = file.extension().unwrap().to_str().unwrap();
                if helpers::is_implementation_file(extension) {
                    let module_name = helpers::file_path_to_module_name(file, &package.namespace);
                    match build_state.modules.entry(module_name) {
                        Entry::Occupied(entry) => {
                            let file = package.path.join(file);
                            duplicates.add(packages, entry.key(), entry.get(), file);
                        }
                        Entry::Vacant(entry) => {
                            entry.insert(Module {
                                deps_dirty: true,
                                source_type: SourceType::SourceFile(SourceFile {
                                    gentype_annotations: [None; 2],
                                    implementation: Implementation {
                                        path: file.to_owned(),
                                        parse_state: ParseState::Pending,
                                        compile_state: CompileState::Pending,
                                        last_modified: metadata.modified,
                                        parse_dirty: true,
                                        compile_warnings: None,
                                    },
                                    interface: None,
                                }),
                                deps: AHashSet::new(),
                                dependents: AHashSet::new(),
                                package_name: package.name.to_owned(),
                                compile_dirty: true,
                                is_type_dev: metadata.is_type_dev,
                            });
                        }
                    }
                } else {
                    interfaces.push((file, metadata));
                }
            }
            for (file, metadata) in interfaces {
                let module_name = helpers::file_path_to_module_name(file, &package.namespace);
                let implementation_filename = match file.extension().and_then(|ext| ext.to_str()) {
                    Some("resi") => file.with_extension("res"),
                    _ => file.to_owned(),
                };
                if !source_files.contains_key(&implementation_filename) {
                    let implementation = source_files
                        .keys()
                        .filter(|path| {
                            let extension = path.extension().and_then(|ext| ext.to_str());
                            matches!(extension, Some(ext) if helpers::is_implementation_file(ext))
                                && helpers::file_path_to_module_name(path, &package.namespace) == module_name
                        })
                        .min();
                    match implementation {
                        Some(implementation) => mismatched_interfaces.push((implementation, file)),
                        None => skipped_interfaces.push(file),
                    }
                    continue;
                }
                // Not on another file's module: that file and the
                // implementation are duplicates.
                if let Some(module) = build_state.modules.get_mut(&module_name)
                    && module.package_name == package.name
                    && let SourceType::SourceFile(source_file) = &mut module.source_type
                    && source_file.implementation.path == implementation_filename
                {
                    source_file.interface = Some(Interface {
                        path: file.to_owned(),
                        parse_state: ParseState::Pending,
                        compile_state: CompileState::Pending,
                        last_modified: metadata.modified,
                        parse_dirty: true,
                        compile_warnings: None,
                    });
                }
            }
            skipped_interfaces.sort();
            for file in skipped_interfaces {
                eprintln!(
                    "warning: no implementation file found for interface file (skipping): {}",
                    file.to_string_lossy()
                );
            }
            if let Some((implementation, interface)) = mismatched_interfaces.into_iter().min() {
                return Err(anyhow!(
                    "Implementation and interface have different path names or different cases: `{}` vs `{}`",
                    implementation.to_string_lossy(),
                    interface.to_string_lossy()
                ));
            }
        }
    }

    duplicates
        .error(build_state.project_context.get_root_path())
        .map_or(Ok(()), Err)
}

/// The first of `dependencies` that does not allow `package`. A list of
/// allowed dependents names a package by its own name or by the one it is
/// installed under, which an npm alias makes another.
fn get_unallowed_dependents(
    packages: &AHashMap<String, Package>,
    package: &Package,
    dependencies: &Vec<String>,
) -> Option<String> {
    for deps_package_name in dependencies {
        if let Some(deps_package) = packages.get(deps_package_name) {
            let deps_allowed_dependents = deps_package.config.allowed_dependents.to_owned();
            if let Some(allowed_dependents) = deps_allowed_dependents
                && !allowed_dependents.contains(&package.name)
                && !allowed_dependents.contains(&package.config.name)
            {
                return Some(deps_package_name.to_string());
            }
        }
    }
    None
}
#[derive(Debug, Clone)]
struct UnallowedDependency {
    deps: Vec<String>,
    dev_deps: Vec<String>,
}

pub fn validate_packages_dependencies(packages: &AHashMap<String, Package>) -> bool {
    let mut detected_unallowed_dependencies: BTreeMap<String, UnallowedDependency> = BTreeMap::new();

    for (package_name, package) in packages {
        let dependencies = &package.config.get_dependency_names();
        let dev_dependencies = &package.config.get_dev_dependency_names();

        [
            ("dependencies", dependencies),
            ("dev-dependencies", dev_dependencies),
        ]
        .iter()
        .for_each(|(dependency_type, dependencies)| {
            if let Some(unallowed_dependency_name) =
                get_unallowed_dependents(packages, package, dependencies)
            {
                let empty_unallowed_deps = UnallowedDependency {
                    deps: vec![],
                    dev_deps: vec![],
                };

                let unallowed_dependency = detected_unallowed_dependencies.entry(String::from(package_name));
                let value = unallowed_dependency.or_insert_with(|| empty_unallowed_deps);
                match *dependency_type {
                    "dependencies" => value.deps.push(unallowed_dependency_name),
                    "dev-dependencies" => value.dev_deps.push(unallowed_dependency_name),
                    _ => (),
                }
            }
        });
    }
    for (package_name, unallowed_deps) in detected_unallowed_dependencies.iter() {
        log::error!(
            "\n{}: {} has the following unallowed dependencies:",
            console::style("Error").red(),
            console::style(package_name).bold()
        );

        [
            ("dependencies", unallowed_deps.deps.to_owned()),
            ("dev-dependencies", unallowed_deps.dev_deps.to_owned()),
        ]
        .iter()
        .for_each(|(deps_type, map)| {
            if !map.is_empty() {
                log::info!(
                    "{} dependencies: {}",
                    console::style(deps_type).bold().dim(),
                    console::style(map.join(" \n -")).bold().dim()
                );
            }
        });
    }
    let has_any_unallowed_dependent = !detected_unallowed_dependencies.is_empty();

    if has_any_unallowed_dependent {
        log::error!("{}", unallowed_dependents_hint())
    }
    !has_any_unallowed_dependent
}

/// The hint printed after the list of unallowed dependencies, naming the
/// package setting and the file that holds it.
fn unallowed_dependents_hint() -> String {
    format!(
        "\nUpdate the {} value in the {} of the unallowed dependencies to solve the issue!",
        console::style("allowed-dependents").bold().dim(),
        console::style("rescript.json").bold().dim()
    )
}

#[cfg(test)]
mod test {
    use crate::config;
    use crate::project_context::{MonoRepoContext, ProjectContext};

    use super::{
        Namespace, Package, SourceFileMeta, gentype_dependency, get_source_files, read_issue_tracker_url,
        read_package_name,
    };
    use ahash::{AHashMap, AHashSet};
    use std::fs;
    use std::path::PathBuf;
    use std::sync::RwLock;
    use tempfile::TempDir;

    /// Names as the compiler gives its files, directories as an `.ast` records them.
    #[test]
    fn gentype_is_given_the_compiled_modules_of_a_dependency() {
        let list = |namespace: Namespace, paths: &[&str]| -> Vec<(String, String)> {
            let meta = SourceFileMeta {
                modified: std::time::SystemTime::UNIX_EPOCH,
                is_type_dev: false,
            };
            let files = paths
                .iter()
                .map(|path| (PathBuf::from(path), meta.clone()))
                .collect();
            let root = std::path::Path::new(if cfg!(windows) { "C:\\dep" } else { "/dep" });
            let dependency = gentype_dependency("@my/dep", &namespace, root, &files);
            assert_eq!(dependency.package, "@my/dep");
            let pair = |m: super::DependencyModule| (m.compiled_name, m.dir.replace('\\', "/"));
            dependency.modules.into_iter().map(pair).collect()
        };
        let expected = |modules: &[(&str, &str)]| -> Vec<(String, String)> {
            modules
                .iter()
                .map(|(name, dir)| (name.to_string(), dir.to_string()))
                .collect()
        };
        assert_eq!(
            list(
                Namespace::NoNamespace,
                &["src/a/B.res", "src/a/B.resi", "src/Lone.resi", "low.res"]
            ),
            expected(&[("B", "src/a"), ("low", "")])
        );
        assert_eq!(
            list(
                Namespace::NoNamespace,
                &["./src/A.res", "x/../lib/B.res", "../other/C.res"]
            ),
            expected(&[("A", "src"), ("B", "lib")])
        );
        assert_eq!(
            list(Namespace::Namespace("Ns".to_string()), &["src/B.res"]),
            expected(&[("B-Ns", "src"), ("Ns", "")])
        );
        let entered = Namespace::NamespaceWithEntry {
            namespace: "Ns".to_string(),
            entry: "Main".to_string(),
        };
        assert_eq!(
            list(entered, &["src/Main.res", "src/B.res"]),
            expected(&[("@Ns", ""), ("B-@Ns", "src"), ("Main", "src")])
        );
    }

    struct CreatePackageArgs {
        name: String,
        bs_deps: Vec<String>,
        build_dev_deps: Vec<String>,
        allowed_dependents: Option<Vec<String>>,
    }

    fn create_package(args: CreatePackageArgs) -> Package {
        Package {
            prebuilt: false,
            check_only: false,
            import_name: args.name.clone(),
            name: args.name.clone(),
            config: config::tests::create_config(config::tests::CreateConfigArgs {
                name: args.name,
                bs_deps: args.bs_deps,
                build_dev_deps: args.build_dev_deps,
                allowed_dependents: args.allowed_dependents,
                path: PathBuf::from("./something/rescript.json"),
            }),
            source_folders: AHashSet::new(),
            source_files: None,
            namespace: Namespace::Namespace(String::from("Package1")),
            modules: None,
            path: PathBuf::from("./something"),
            dirs: None,
            gentype_dirs: None,
            gentype_outputs: None,
            is_root: false,
            is_local_dep: false,
        }
    }
    #[test]
    fn source_scan_errors_instead_of_returning_a_partial_graph() {
        let temp_dir = TempDir::new().unwrap();
        let source = config::PackageSource {
            dir: "missing".to_string(),
            subdirs: Some(config::Subdirs::Recurse(true)),
            type_: None,
            feature: None,
        };

        let error = get_source_files(&"package".to_string(), temp_dir.path(), &None, &source, true, false)
            .expect_err("missing source directory must abort package discovery");

        assert!(error.to_string().contains("Could not read source folder"));
    }

    #[test]
    fn should_return_false_with_invalid_parents_as_bs_dependencies() {
        let mut packages: AHashMap<String, Package> = AHashMap::new();
        packages.insert(
            String::from("Package1"),
            create_package(CreatePackageArgs {
                name: String::from("Package1"),
                bs_deps: vec![String::from("Package2")],
                build_dev_deps: vec![],
                allowed_dependents: None,
            }),
        );
        packages.insert(
            String::from("Package2"),
            create_package(CreatePackageArgs {
                name: String::from("Package2"),
                bs_deps: vec![],
                build_dev_deps: vec![],
                allowed_dependents: Some(vec![String::from("Package3")]),
            }),
        );

        let is_valid = super::validate_packages_dependencies(&packages);
        assert!(!is_valid)
    }

    #[test]
    fn unallowed_dependents_hint_names_the_setting_and_its_file() {
        let hint = console::strip_ansi_codes(&super::unallowed_dependents_hint()).into_owned();
        assert_eq!(
            hint,
            "\nUpdate the allowed-dependents value in the rescript.json of the unallowed dependencies to solve the issue!"
        );
    }

    #[test]
    fn should_return_false_with_invalid_parents_as_dev_dependencies() {
        let mut packages: AHashMap<String, Package> = AHashMap::new();
        packages.insert(
            String::from("Package1"),
            create_package(CreatePackageArgs {
                name: String::from("Package1"),
                bs_deps: vec![],
                build_dev_deps: vec![String::from("Package2")],
                allowed_dependents: None,
            }),
        );
        packages.insert(
            String::from("Package2"),
            create_package(CreatePackageArgs {
                name: String::from("Package2"),
                bs_deps: vec![],
                build_dev_deps: vec![],
                allowed_dependents: Some(vec![String::from("Package3")]),
            }),
        );

        let is_valid = super::validate_packages_dependencies(&packages);
        assert!(!is_valid)
    }

    #[test]
    fn should_return_true_with_no_invalid_parent() {
        let mut packages: AHashMap<String, Package> = AHashMap::new();
        packages.insert(
            String::from("Package1"),
            create_package(CreatePackageArgs {
                name: String::from("Package1"),
                bs_deps: vec![String::from("Package2")],
                build_dev_deps: vec![],
                allowed_dependents: None,
            }),
        );
        packages.insert(
            String::from("Package2"),
            create_package(CreatePackageArgs {
                name: String::from("Package2"),
                bs_deps: vec![],
                build_dev_deps: vec![],
                allowed_dependents: Some(vec![String::from("Package1")]),
            }),
        );

        let is_valid = super::validate_packages_dependencies(&packages);
        assert!(is_valid)
    }

    #[test]
    fn should_report_missing_name_when_package_and_rescript_json_lack_it() {
        let temp_dir = TempDir::new().expect("temp dir should be created");
        let package_dir = temp_dir.path();

        fs::write(package_dir.join("package.json"), "{\n  \"private\": true\n}\n")
            .expect("package.json should be written");
        fs::write(
            package_dir.join("rescript.json"),
            "{\n  \"suffix\": \".mjs\"\n}\n",
        )
        .expect("rescript.json should be written");

        let error = read_package_name(package_dir).expect_err("missing names should fail");

        assert_eq!(
            error.to_string(),
            format!(
                "No name field found in package.json or rescript.json in {}",
                package_dir.to_string_lossy()
            )
        );
    }

    fn write_pkg_json(dir: &std::path::Path, body: &str) {
        fs::write(dir.join("package.json"), body).expect("package.json should be written");
    }

    #[test]
    fn issue_tracker_url_prefers_bugs_url_string() {
        let temp_dir = TempDir::new().unwrap();
        write_pkg_json(
            temp_dir.path(),
            r#"{"name":"x","bugs":"https://example.com/issues"}"#,
        );
        assert_eq!(
            read_issue_tracker_url(temp_dir.path()),
            Some("https://example.com/issues".to_string())
        );
    }

    #[test]
    fn issue_tracker_url_prefers_bugs_object_url() {
        let temp_dir = TempDir::new().unwrap();
        write_pkg_json(
            temp_dir.path(),
            r#"{"name":"x","bugs":{"url":"https://example.com/report"}}"#,
        );
        assert_eq!(
            read_issue_tracker_url(temp_dir.path()),
            Some("https://example.com/report".to_string())
        );
    }

    #[test]
    fn issue_tracker_url_derives_from_repository_git_url() {
        let temp_dir = TempDir::new().unwrap();
        write_pkg_json(
            temp_dir.path(),
            r#"{"name":"x","repository":"git+https://github.com/owner/repo.git"}"#,
        );
        assert_eq!(
            read_issue_tracker_url(temp_dir.path()),
            Some("https://github.com/owner/repo/issues".to_string())
        );
    }

    #[test]
    fn issue_tracker_url_derives_from_repository_object() {
        let temp_dir = TempDir::new().unwrap();
        write_pkg_json(
            temp_dir.path(),
            r#"{"name":"x","repository":{"type":"git","url":"https://github.com/owner/repo.git"}}"#,
        );
        assert_eq!(
            read_issue_tracker_url(temp_dir.path()),
            Some("https://github.com/owner/repo/issues".to_string())
        );
    }

    #[test]
    fn issue_tracker_url_handles_shorthand() {
        let temp_dir = TempDir::new().unwrap();
        write_pkg_json(temp_dir.path(), r#"{"name":"x","repository":"owner/repo"}"#);
        assert_eq!(
            read_issue_tracker_url(temp_dir.path()),
            Some("https://github.com/owner/repo/issues".to_string())
        );
    }

    #[test]
    fn issue_tracker_url_returns_none_without_hints() {
        let temp_dir = TempDir::new().unwrap();
        write_pkg_json(temp_dir.path(), r#"{"name":"x"}"#);
        assert_eq!(read_issue_tracker_url(temp_dir.path()), None);
    }

    #[test]
    fn monorepo_root_marks_transitive_workspace_dependencies_as_local() {
        let temp_dir = TempDir::new().unwrap();
        // Dependency paths are canonical (on macOS the temp dir is a symlink).
        let root = &temp_dir.path().canonicalize().unwrap();

        let mut local_dependencies = AHashSet::new();
        local_dependencies.insert("direct".to_string());

        let project_context = ProjectContext {
            current_config: config::tests::create_config(config::tests::CreateConfigArgs {
                name: "root".to_string(),
                bs_deps: vec!["direct".to_string()],
                build_dev_deps: vec![],
                allowed_dependents: None,
                path: root.join("rescript.json"),
            }),
            monorepo_context: Some(MonoRepoContext::MonorepoRoot {
                local_dependencies,
                local_dev_dependencies: AHashSet::new(),
            }),
            node_modules_exist_cache: RwLock::new(AHashMap::new()),
            packages_cache: RwLock::new(AHashMap::new()),
        };

        assert!(super::is_local_dependency(
            &project_context,
            &root.join("packages/direct")
        ));
        assert!(super::is_local_dependency(
            &project_context,
            &root.join("packages/transitive")
        ));
        assert!(!super::is_local_dependency(
            &project_context,
            &root.join("node_modules/external")
        ));
    }

    /// A project with no parent workspace owns the packages nested in it, also
    /// when they are linked from a node_modules above it.
    #[test]
    fn single_project_marks_nested_packages_as_local() {
        let temp_dir = TempDir::new().unwrap();
        let root = temp_dir.path().canonicalize().unwrap();
        let project = root.join("webapp");
        fs::create_dir_all(&project).unwrap();
        let project_context = ProjectContext::with_empty_caches(
            config::tests::create_config(config::tests::CreateConfigArgs {
                name: "webapp".to_string(),
                bs_deps: vec![],
                build_dev_deps: vec![],
                allowed_dependents: None,
                path: project.join("rescript.json"),
            }),
            None,
        );

        assert!(super::is_local_dependency(
            &project_context,
            &project.join("packages/nested")
        ));
        assert!(!super::is_local_dependency(
            &project_context,
            &project.join("node_modules/external")
        ));
        assert!(!super::is_local_dependency(
            &project_context,
            &root.join("sibling")
        ));
    }

    fn root_package_with_features(
        features_map: Option<std::collections::HashMap<String, Vec<String>>>,
        tagged_sources: Vec<(&str, Option<&str>)>,
    ) -> super::Package {
        let sources: Vec<config::Source> = tagged_sources
            .into_iter()
            .map(|(dir, feature)| {
                config::Source::Qualified(config::PackageSource {
                    dir: dir.to_string(),
                    subdirs: None,
                    type_: None,
                    feature: feature.map(|s| s.to_string()),
                })
            })
            .collect();
        let mut config = config::tests::create_config(config::tests::CreateConfigArgs {
            name: "root".to_string(),
            bs_deps: vec![],
            build_dev_deps: vec![],
            allowed_dependents: None,
            path: PathBuf::from("./rescript.json"),
        });
        config.sources = Some(config::OneOrMore::Multiple(sources));
        config.features = features_map;
        super::Package {
            prebuilt: false,
            check_only: false,
            import_name: "root".to_string(),
            name: "root".to_string(),
            config,
            source_folders: AHashSet::new(),
            source_files: None,
            namespace: super::Namespace::NoNamespace,
            modules: None,
            path: PathBuf::from("."),
            dirs: None,
            gentype_dirs: None,
            gentype_outputs: None,
            is_local_dep: true,
            is_root: true,
        }
    }

    #[test]
    fn compute_active_features_returns_all_when_cli_absent() {
        let mut packages: AHashMap<String, super::Package> = AHashMap::new();
        let mut features_map = std::collections::HashMap::new();
        features_map.insert("full".to_string(), vec!["native".to_string()]);
        packages.insert(
            "root".to_string(),
            root_package_with_features(
                Some(features_map),
                vec![("src", None), ("src-native", Some("native"))],
            ),
        );

        let active = super::compute_active_features(&packages, None, false).unwrap();
        let root = active.get("root").unwrap();
        assert!(root.contains("native"));
        assert!(root.contains("full"));
    }

    #[test]
    fn compute_active_features_honours_cli_restriction_and_expands_transitive() {
        let mut packages: AHashMap<String, super::Package> = AHashMap::new();
        let mut features_map = std::collections::HashMap::new();
        features_map.insert(
            "full".to_string(),
            vec!["native".to_string(), "experimental".to_string()],
        );
        packages.insert(
            "root".to_string(),
            root_package_with_features(
                Some(features_map),
                vec![
                    ("src", None),
                    ("src-native", Some("native")),
                    ("src-experimental", Some("experimental")),
                ],
            ),
        );

        let cli = vec!["full".to_string()];
        let active = super::compute_active_features(&packages, Some(&cli), false).unwrap();
        let root = active.get("root").unwrap();
        assert!(root.contains("full"));
        assert!(root.contains("native"));
        assert!(root.contains("experimental"));
    }

    #[test]
    fn compute_active_features_dep_uses_consumer_restriction() {
        // Root consumes a dep with a restricted feature set.
        let mut packages: AHashMap<String, super::Package> = AHashMap::new();

        let mut root_config = config::tests::create_config(config::tests::CreateConfigArgs {
            name: "root".to_string(),
            bs_deps: vec![],
            build_dev_deps: vec![],
            allowed_dependents: None,
            path: PathBuf::from("./rescript.json"),
        });
        root_config.sources = Some(config::OneOrMore::Single(config::Source::Shorthand(
            "src".to_string(),
        )));
        root_config.dependencies = Some(vec![config::Dependency::Qualified(config::QualifiedDependency {
            name: "dep".to_string(),
            features: Some(vec!["native".to_string()]),
        })]);
        packages.insert(
            "root".to_string(),
            super::Package {
                prebuilt: false,
                check_only: false,
                import_name: "root".to_string(),
                name: "root".to_string(),
                config: root_config,
                source_folders: AHashSet::new(),
                source_files: None,
                namespace: super::Namespace::NoNamespace,
                modules: None,
                path: PathBuf::from("."),
                dirs: None,
                gentype_dirs: None,
                gentype_outputs: None,
                is_local_dep: true,
                is_root: true,
            },
        );

        packages.insert(
            "dep".to_string(),
            root_package_with_features(None, vec![("src", None), ("src-native", Some("native"))]),
        );
        // Flip the dep's is_root flag to false since root_package_with_features sets it to true.
        packages.get_mut("dep").unwrap().is_root = false;

        let active = super::compute_active_features(&packages, None, false).unwrap();
        let dep_active = active.get("dep").unwrap();
        assert!(dep_active.contains("native"));
    }

    #[test]
    fn compute_active_features_prod_ignores_dev_dependency_feature_requests() {
        // Regression: a dep that appears in both `dependencies` (restricted to `native`) and
        // `dev-dependencies` (shorthand = all features). In `--prod` the dev edge isn't
        // traversed by `read_dependencies`, so its broader feature request must not flip the
        // dep's active set to "all features". Only the non-dev restriction applies.
        let mut packages: AHashMap<String, super::Package> = AHashMap::new();

        let mut root_config = config::tests::create_config(config::tests::CreateConfigArgs {
            name: "root".to_string(),
            bs_deps: vec![],
            build_dev_deps: vec![],
            allowed_dependents: None,
            path: PathBuf::from("./rescript.json"),
        });
        root_config.sources = Some(config::OneOrMore::Single(config::Source::Shorthand(
            "src".to_string(),
        )));
        root_config.dependencies = Some(vec![config::Dependency::Qualified(config::QualifiedDependency {
            name: "dep".to_string(),
            features: Some(vec!["native".to_string()]),
        })]);
        root_config.dev_dependencies = Some(vec![config::Dependency::Shorthand("dep".to_string())]);
        packages.insert(
            "root".to_string(),
            super::Package {
                prebuilt: false,
                check_only: false,
                import_name: "root".to_string(),
                name: "root".to_string(),
                config: root_config,
                source_folders: AHashSet::new(),
                source_files: None,
                namespace: super::Namespace::NoNamespace,
                modules: None,
                path: PathBuf::from("."),
                dirs: None,
                gentype_dirs: None,
                gentype_outputs: None,
                is_local_dep: true,
                is_root: true,
            },
        );

        packages.insert(
            "dep".to_string(),
            root_package_with_features(
                None,
                vec![
                    ("src", None),
                    ("src-native", Some("native")),
                    ("src-experimental", Some("experimental")),
                ],
            ),
        );
        packages.get_mut("dep").unwrap().is_root = false;

        // Non-prod: dev edge IS traversed → all features active.
        let active = super::compute_active_features(&packages, None, /* prod */ false).unwrap();
        let dep_active = active.get("dep").unwrap();
        assert!(dep_active.contains("native"));
        assert!(
            dep_active.contains("experimental"),
            "non-prod should honour dev-dependency shorthand = all features"
        );

        // Prod: dev edge is NOT traversed → only the `dependencies` restriction applies.
        let active_prod = super::compute_active_features(&packages, None, /* prod */ true).unwrap();
        let dep_active_prod = active_prod.get("dep").unwrap();
        assert!(dep_active_prod.contains("native"));
        assert!(
            !dep_active_prod.contains("experimental"),
            "prod must not inherit the dev-dependency shorthand's all-features request"
        );
    }

    #[test]
    fn compute_active_features_honours_explicit_empty_features_list() {
        // Regression: `{"name": "dep", "features": []}` must be honoured as "no features, only
        // untagged dirs". Previously the fallback for "no consumer edges" fired when `requested`
        // was empty, forcing all features on even though the consumer explicitly asked for none.
        let mut packages: AHashMap<String, super::Package> = AHashMap::new();

        let mut root_config = config::tests::create_config(config::tests::CreateConfigArgs {
            name: "root".to_string(),
            bs_deps: vec![],
            build_dev_deps: vec![],
            allowed_dependents: None,
            path: PathBuf::from("./rescript.json"),
        });
        root_config.sources = Some(config::OneOrMore::Single(config::Source::Shorthand(
            "src".to_string(),
        )));
        root_config.dependencies = Some(vec![config::Dependency::Qualified(config::QualifiedDependency {
            name: "dep".to_string(),
            features: Some(vec![]),
        })]);
        packages.insert(
            "root".to_string(),
            super::Package {
                prebuilt: false,
                check_only: false,
                import_name: "root".to_string(),
                name: "root".to_string(),
                config: root_config,
                source_folders: AHashSet::new(),
                source_files: None,
                namespace: super::Namespace::NoNamespace,
                modules: None,
                path: PathBuf::from("."),
                dirs: None,
                gentype_dirs: None,
                gentype_outputs: None,
                is_local_dep: true,
                is_root: true,
            },
        );

        packages.insert(
            "dep".to_string(),
            root_package_with_features(
                None,
                vec![
                    ("src", None),
                    ("src-native", Some("native")),
                    ("src-experimental", Some("experimental")),
                ],
            ),
        );
        packages.get_mut("dep").unwrap().is_root = false;

        let active = super::compute_active_features(&packages, None, false).unwrap();
        let dep_active = active.get("dep").unwrap();
        assert!(
            dep_active.is_empty(),
            "an explicit empty features list should activate no feature-tagged dirs, got {dep_active:?}"
        );
    }

    #[test]
    fn runtime_unit_paths_match_source_discovery() {
        let root = tempfile::tempdir().unwrap();
        std::fs::write(root.path().join("Example.res"), "let x = 1\n").unwrap();
        let runtime = super::super::compile::runtime_source_paths(root.path()).unwrap();
        for directory in [".", "./.", ""] {
            let sources = super::read_folders(&None, root.path(), std::path::Path::new(directory), false, false).unwrap();
            assert_eq!(sources.len(), 1);
            let project_path = root.path().join(sources.keys().next().unwrap());
            assert_eq!(project_path.to_str(), runtime[0].1.to_str());
            assert!(!project_path.to_str().unwrap().contains("/./"));
        }
    }

    #[cfg(unix)]
    #[test]
    fn read_folders_finds_sources_in_nested_and_symlinked_folders() {
        let root = tempfile::tempdir().expect("tempdir");
        let pkg = root.path();
        let write = |rel: &str| {
            let file = pkg.join(rel);
            std::fs::create_dir_all(file.parent().unwrap()).unwrap();
            std::fs::write(file, "let x = 1\n").unwrap();
        };
        write("src/A.res");
        write("src/A.resi");
        write("src/notes.md");
        write("src/deep/er/B.res");
        write("src/deep/er/B.bs.js");
        write("elsewhere/C.res");
        std::os::unix::fs::symlink(pkg.join("elsewhere"), pkg.join("src/linked")).unwrap();
        std::os::unix::fs::symlink(pkg.join("elsewhere/C.res"), pkg.join("src/D.res")).unwrap();

        let found =
            super::read_folders(&None, pkg, std::path::Path::new("src"), true, false).expect("read_folders");
        let mut paths: Vec<String> = found.keys().map(|path| path.display().to_string()).collect();
        paths.sort();
        assert_eq!(
            paths,
            vec![
                "src/A.res",
                "src/A.resi",
                "src/D.res",
                "src/deep/er/B.res",
                "src/linked/C.res",
            ]
        );

        let shallow =
            super::read_folders(&None, pkg, std::path::Path::new("src"), false, false).expect("read_folders");
        assert_eq!(shallow.len(), 3);

        // The folders the walk lists for GenType are those its own walk finds.
        let source = |subdirs| config::PackageSource {
            dir: "src".to_string(),
            subdirs: Some(config::Subdirs::Recurse(subdirs)),
            type_: None,
            feature: None,
        };
        for subdirs in [true, false] {
            let (_, walked, _) =
                super::read_folders_and_dirs(&None, pkg, std::path::Path::new("src"), subdirs, false, false)
                    .expect("read_folders");
            let mut package = create_package(CreatePackageArgs {
                name: "p".to_string(),
                bs_deps: vec![],
                build_dev_deps: vec![],
                allowed_dependents: None,
            });
            package.path = pkg.to_path_buf();
            package.source_folders = AHashSet::from_iter([source(subdirs)]);
            let expected = super::collect_gentype_source_dirs(&package, None);
            assert!(expected.len() > 1 || !subdirs);
            assert_eq!(
                super::collect_gentype_source_dirs(&package, Some(&[(source(subdirs), Some(walked))])),
                expected,
            );
        }
    }

    #[test]
    fn gentype_inventory_knows_only_listed_directories() {
        let temp = tempfile::tempdir().unwrap();
        let src = temp.path().join("src");
        std::fs::create_dir(&src).unwrap();
        std::fs::write(src.join("Plain.res"), "type t = int").unwrap();
        std::fs::write(src.join("Plain.custom.ts"), "manual").unwrap();
        let (_, _, entries) = super::read_folders_and_dirs(
            &None,
            temp.path(),
            std::path::Path::new("src"),
            false,
            false,
            true,
        )
        .unwrap();
        let mut package = create_package(CreatePackageArgs {
            name: "inventory".to_string(),
            bs_deps: vec![],
            build_dev_deps: vec![],
            allowed_dependents: None,
        });
        package.gentype_outputs = Some(entries);
        assert!(package.gentype_output_absent(&src.join("Plain.gen.tsx")));
        assert!(!package.gentype_output_absent(&src.join("Plain.custom.ts")));
        assert!(!package.gentype_output_absent(&src.join("other/Plain.gen.tsx")));
        package.gentype_outputs = None;
        assert!(!package.gentype_output_absent(&src.join("Plain.gen.tsx")));
    }
}
