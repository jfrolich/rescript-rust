use crate::build::packages;
use crate::config::Config;
use crate::helpers;
use crate::project_context::ProjectContext;
use anyhow::anyhow;
use std::fs;
use std::path::{Component, Path, PathBuf};

use std::time::{Duration, SystemTime, UNIX_EPOCH};

pub type StdErr = String;

pub mod deserialize;

pub mod emojis {
    use console::Emoji;
    pub static COMMAND: Emoji<'_, '_> = Emoji("🏃 ", "[run] ");
    pub static SWEEP: Emoji<'_, '_> = Emoji("🧹 ", "[clean] ");
    pub static PARSE: Emoji<'_, '_> = Emoji("🧱 ", "[parse] ");
    pub static SWORDS: Emoji<'_, '_> = Emoji("🤺 ", "[build] ");
    pub static CHECKMARK: Emoji<'_, '_> = Emoji("✅ ", "[ok] ");
    pub static WARNING: Emoji<'_, '_> = Emoji("⚠️ ", "[warn] ");
    pub static CROSS: Emoji<'_, '_> = Emoji("❌ ", "[error] ");
    pub static LINE_CLEAR: &str = "\x1b[2K\r";
}

// Cached check: does the given directory contain a node_modules subfolder?
fn has_node_modules_cached(project_context: &ProjectContext, dir: &Path) -> bool {
    match project_context.node_modules_exist_cache.read() {
        Ok(cache) => {
            if let Some(exists) = cache.get(dir) {
                return *exists;
            }
        }
        Err(poisoned) => {
            log::warn!("node_modules_exist_cache read lock poisoned; recovering");
            let cache = poisoned.into_inner();
            if let Some(exists) = cache.get(dir) {
                return *exists;
            }
        }
    }
    let exists = dir.join("node_modules").exists();
    match project_context.node_modules_exist_cache.write() {
        Ok(mut cache) => {
            cache.insert(dir.to_path_buf(), exists);
        }
        Err(poisoned) => {
            log::warn!("node_modules_exist_cache write lock poisoned; recovering");
            let mut cache = poisoned.into_inner();
            cache.insert(dir.to_path_buf(), exists);
        }
    }
    exists
}

/// This trait is used to strip the verbatim prefix from a Windows path.
/// On non-Windows systems, it simply returns the original path.
/// This is needed until the rescript compiler can handle such paths.
pub trait StrippedVerbatimPath {
    fn to_stripped_verbatim_path(self) -> PathBuf;
}

impl StrippedVerbatimPath for PathBuf {
    fn to_stripped_verbatim_path(self) -> PathBuf {
        if cfg!(not(target_os = "windows")) {
            return self;
        }

        let mut stripped = PathBuf::new();
        for component in self.components() {
            match component {
                Component::Prefix(prefix_component) => {
                    if prefix_component.kind().is_verbatim() {
                        stripped.push(
                            prefix_component
                                .as_os_str()
                                .to_string_lossy()
                                .strip_prefix("\\\\?\\")
                                .unwrap(),
                        );
                    } else {
                        stripped.push(prefix_component.as_os_str());
                    }
                }
                Component::RootDir => {
                    stripped.push(Component::RootDir);
                }
                Component::CurDir => {
                    stripped.push(Component::CurDir);
                }
                Component::ParentDir => {
                    stripped.push(Component::ParentDir);
                }
                Component::Normal(os_str) => {
                    stripped.push(Component::Normal(os_str));
                }
            }
        }
        stripped
    }
}

trait LexicalAbsolute {
    fn to_lexical_absolute(&self) -> std::io::Result<PathBuf>;
}

impl LexicalAbsolute for Path {
    fn to_lexical_absolute(&self) -> std::io::Result<PathBuf> {
        let mut absolute = if self.is_absolute() {
            PathBuf::new()
        } else {
            std::env::current_dir()?
        };
        for component in self.components() {
            match component {
                Component::CurDir => {}
                Component::ParentDir => {
                    absolute.pop();
                }
                component => absolute.push(component.as_os_str()),
            }
        }
        Ok(absolute)
    }
}

fn package_path(root: &Path, package_name: &str) -> PathBuf {
    root.join("node_modules").join(package_name)
}

// Tap-style helper: cache and return the value (single clone for cache insert)
fn cache_package_tap(
    project_context: &ProjectContext,
    key: &(PathBuf, String),
    value: PathBuf,
) -> anyhow::Result<PathBuf> {
    match project_context.packages_cache.write() {
        Ok(mut cache) => {
            cache.insert(key.clone(), value.clone());
        }
        Err(poisoned) => {
            log::warn!("packages_cache write lock poisoned; recovering");
            let mut cache = poisoned.into_inner();
            cache.insert(key.clone(), value.clone());
        }
    }
    Ok(value)
}

/// Tries to find a path for input package_name.
/// The node_modules folder may be found at different levels in the case of a monorepo.
/// This helper tries a variety of paths.
pub fn try_package_path(
    package_config: &Config,
    project_context: &ProjectContext,
    package_name: &str,
) -> anyhow::Result<PathBuf> {
    // try cached result first, keyed by (package_dir, package_name)
    let pkg_name = package_name.to_string();
    let package_dir = package_config
        .path
        .parent()
        .ok_or_else(|| {
            anyhow!(
                "Expected {} to have a parent folder",
                package_config.path.to_string_lossy()
            )
        })?
        .to_path_buf();

    let cache_key = (package_dir.clone(), pkg_name.clone());
    match project_context.packages_cache.read() {
        Ok(cache) => {
            if let Some(cached) = cache.get(&cache_key) {
                return Ok(cached.clone());
            }
        }
        Err(poisoned) => {
            log::warn!("packages_cache read lock poisoned; recovering");
            let cache = poisoned.into_inner();
            if let Some(cached) = cache.get(&cache_key) {
                return Ok(cached.clone());
            }
        }
    }

    // package folder + node_modules + package_name
    // This can happen in the following scenario:
    // The ProjectContext has a MonoRepoContext::MonorepoRoot.
    // We are reading a dependency from the root package.
    // And that local dependency has a hoisted dependency.
    // Example, we need to find package_name `foo` in the following scenario:
    // root/packages/a/node_modules/foo
    let path_from_current_package = helpers::package_path(&package_dir, package_name);

    // current folder + node_modules + package_name
    let path_from_current_config = project_context
        .current_config
        .path
        .parent()
        .ok_or_else(|| {
            anyhow!(
                "Expected {} to have a parent folder",
                project_context.current_config.path.to_string_lossy()
            )
        })
        .map(|parent_path| package_path(parent_path, package_name))?;

    // root folder + node_modules + package_name
    let path_from_root = package_path(project_context.get_root_path(), package_name);
    if path_from_current_package.exists() {
        cache_package_tap(project_context, &cache_key, path_from_current_package)
    } else if path_from_current_config.exists() {
        cache_package_tap(project_context, &cache_key, path_from_current_config)
    } else if path_from_root.exists() {
        cache_package_tap(project_context, &cache_key, path_from_root)
    } else {
        // As a last resort, when we're in a Single project context, traverse upwards
        // starting from the parent of the package root (package_config.path.parent().parent())
        // and probe each ancestor's node_modules for the dependency. This covers hoisted
        // workspace setups when building a package standalone.
        if project_context.monorepo_context.is_none() {
            match package_config.path.parent().and_then(|p| p.parent()) {
                Some(start_dir) => {
                    return find_dep_in_upward_node_modules(project_context, start_dir, package_name)
                        .and_then(|p| cache_package_tap(project_context, &cache_key, p));
                }
                None => {
                    log::debug!(
                        "try_package_path: cannot compute start directory for upward traversal from '{}'",
                        package_config.path.to_string_lossy()
                    );
                }
            }
        }

        Err(anyhow!(
            "The package \"{package_name}\" is not found (are node_modules up-to-date?)..."
        ))
    }
}

fn find_dep_in_upward_node_modules(
    project_context: &ProjectContext,
    start_dir: &Path,
    package_name: &str,
) -> anyhow::Result<PathBuf> {
    log::debug!(
        "try_package_path: falling back to upward traversal for '{}' starting at '{}'",
        package_name,
        start_dir.to_string_lossy()
    );

    let mut current = Some(start_dir);
    while let Some(dir) = current {
        if has_node_modules_cached(project_context, dir) {
            let candidate = package_path(dir, package_name);
            log::debug!("try_package_path: checking '{}'", candidate.to_string_lossy());
            if candidate.exists() {
                log::debug!(
                    "try_package_path: found '{}' at '{}' via upward traversal",
                    package_name,
                    candidate.to_string_lossy()
                );
                return Ok(candidate);
            }
        }
        current = dir.parent();
    }
    log::debug!(
        "try_package_path: no '{}' found during upward traversal from '{}'",
        package_name,
        start_dir.to_string_lossy()
    );
    Err(anyhow!(
        "try_package_path: upward traversal did not find '{}' starting at '{}'",
        package_name,
        start_dir.to_string_lossy()
    ))
}

/// `Ext_path.absolute_path` (compiler/ext/ext_path.ml:91-104): `bsc -absname`
/// names a source by its path with `.` and `..` components resolved
/// lexically. In-process builds name sources the same way.
pub fn ocaml_absname(path: &Path) -> PathBuf {
    use std::path::Component;
    let mut out = PathBuf::new();
    for component in path.components() {
        match component {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

pub fn get_abs_path(path: &Path) -> PathBuf {
    let abs_path_buf = PathBuf::from(path);

    abs_path_buf
        .to_lexical_absolute()
        .expect("Could not canonicalize")
}

pub fn get_basename(path: &Path) -> String {
    path.file_stem()
        .expect("Could not get basename")
        .to_str()
        .expect("Could not get basename 2")
        .to_string()
}

/// Capitalizes the first character in s if it is an ASCII letter, like the compiler's
/// `Ext_filename.module_name`.
fn capitalize(s: &str) -> String {
    let mut s = s.to_string();
    if let Some(first) = s.get_mut(0..1) {
        first.make_ascii_uppercase();
    }
    s
}

fn add_suffix(base: &str, namespace: &packages::Namespace) -> String {
    match namespace {
        packages::Namespace::NamespaceWithEntry { namespace: _, entry } if entry == base => base.to_string(),
        packages::Namespace::Namespace(_)
        | packages::Namespace::NamespaceWithEntry {
            namespace: _,
            entry: _,
        } => base.to_string() + "-" + &namespace.to_suffix().unwrap(),
        packages::Namespace::NoNamespace => base.to_string(),
    }
}

// this doesn't capitalize the module name! if the rescript name of the file is "foo.res" the
// compiler assets are foo-Namespace.cmt and foo-Namespace.cmj, but the module name is Foo
pub fn file_path_to_compiler_asset_basename(path: &Path, namespace: &packages::Namespace) -> String {
    let base = get_basename(path);
    add_suffix(&base, namespace)
}

pub fn file_path_to_module_name(path: &Path, namespace: &packages::Namespace) -> String {
    capitalize(&file_path_to_compiler_asset_basename(path, namespace))
}

pub fn has_ascii_alphanumeric(str: &str) -> bool {
    str.chars().any(|chr| chr.is_ascii_alphanumeric())
}

pub fn create_path(path: &Path) -> std::io::Result<()> {
    fs::DirBuilder::new().recursive(true).create(path)
}

fn path_to_ast_extension(path: &Path) -> &str {
    let extension = path.extension().unwrap().to_str().unwrap();
    if extension.ends_with("i") { ".iast" } else { ".ast" }
}

/// The AST of `source_file` in its package's flat artifact directory:
/// `src/nested/A.res` and its interface parse to `A.ast` and `A.iast`
/// (rewatch-ocaml's `Source.ast_path`).
pub fn get_ast_path(source_file: &Path) -> PathBuf {
    let basename = file_path_to_compiler_asset_basename(source_file, &packages::Namespace::NoNamespace);
    let extension = path_to_ast_extension(source_file);
    PathBuf::from(format!("{basename}{extension}"))
}

/// A deliberate fault of this probe.
pub fn wrong(n: u32) -> bool {
    std::env::var("RB_WRONG").is_ok_and(|value| value == n.to_string())
}

/// How long the clock of a file system may stand still. Linux takes file times
/// from a clock that moves every 1 to 10 ms, Windows from one of up to 15.6 ms.
const CLOCK_TICK: Duration = Duration::from_millis(16);
/// The same for a file system that keeps whole seconds; FAT keeps every second
/// one.
const COARSE_CLOCK_TICK: Duration = Duration::from_secs(2);

/// What a file's modification time says about writes after it is read.
#[derive(Debug, PartialEq, Eq)]
enum ClockGap {
    /// The clock has moved on: a later write gives the file another time.
    Passed,
    /// It will have after this long.
    Wait(Duration),
    /// It has not, and waiting would take seconds.
    Unknown,
}

fn clock_gap(modified: SystemTime, now: SystemTime) -> ClockGap {
    // A time ahead of the clock is not one a write gives now.
    let Ok(age) = now.duration_since(modified) else {
        return ClockGap::Passed;
    };
    let whole_seconds = modified
        .duration_since(UNIX_EPOCH)
        .is_ok_and(|since| since.subsec_nanos() == 0);
    if whole_seconds {
        if age < COARSE_CLOCK_TICK {
            ClockGap::Unknown
        } else {
            ClockGap::Passed
        }
    } else {
        CLOCK_TICK
            .checked_sub(age)
            .filter(|rest| !rest.is_zero())
            .map_or(ClockGap::Passed, ClockGap::Wait)
    }
}

/// The time to record for a file whose modification time is `modified` and
/// that is read after this call: every write after the read gives the file
/// another time. For a file written just now this waits for the clock, at most
/// [`CLOCK_TICK`]. `None` when the file system keeps whole seconds and the
/// file was written in the current ones: nothing recorded may then say that the
/// file is as it was read. Git treats such entries of its index the same way.
/// No integration test sees the wait: a save within a tick of the one before,
/// with the read between them, cannot be timed from outside.
/// Cost: O(1), one look at the clock.
pub fn time_before_read(modified: SystemTime) -> Option<SystemTime> {
    match clock_gap(modified, SystemTime::now()) {
        ClockGap::Passed => Some(modified),
        ClockGap::Wait(rest) => {
            if wrong(27) {
                return Some(modified);
            }
            std::thread::sleep(rest);
            Some(modified)
        }
        ClockGap::Unknown => None,
    }
}

/// Whether a file of this modification time was last written well before
/// `time`. Cost: O(1).
pub fn written_before(modified: SystemTime, time: SystemTime) -> bool {
    modified < time && clock_gap(modified, time) == ClockGap::Passed
}

pub fn get_system_time() -> u128 {
    let start = SystemTime::now();
    let since_the_epoch = start.duration_since(UNIX_EPOCH).expect("Time went backwards");
    since_the_epoch.as_millis()
}

pub fn is_interface_file(extension: &str) -> bool {
    extension == "resi"
}

pub fn is_implementation_file(extension: &str) -> bool {
    extension == "res"
}

pub fn is_source_file(extension: &str) -> bool {
    is_interface_file(extension) || is_implementation_file(extension)
}

pub fn is_non_exotic_module_name(module_name: &str) -> bool {
    let mut chars = module_name.chars();
    chars.next().is_some_and(|c| c.is_ascii_uppercase())
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

pub fn format_namespaced_module_name(module_name: &str) -> String {
    // from ModuleName-Namespace to Namespace.ModuleName
    // also format ModuleName-@Namespace to Namespace.ModuleName
    let mut split = module_name.split('-');
    let module_name = split.next().unwrap();
    let namespace = split.next();
    let namespace = namespace.map(|ns| ns.trim_start_matches('@'));
    match namespace {
        None => module_name.to_string(),
        Some(ns) => ns.to_string() + "." + module_name,
    }
}

pub fn compute_file_hash(path: &Path) -> Option<blake3::Hash> {
    match fs::read(path) {
        Ok(str) => Some(blake3::hash(&str)),
        Err(_) => None,
    }
}

fn has_rescript_config(path: &Path) -> bool {
    path.join("rescript.json").exists() || path.join("bsconfig.json").exists()
}

// Traverse up the directory tree, starting at `path_buf`, until we find a directory with a
// rescript.json or bsconfig.json, and return that directory. If there is none, return None.
pub fn get_nearest_config(path_buf: &Path) -> Option<PathBuf> {
    let mut current_dir = path_buf.to_owned();
    loop {
        if has_rescript_config(&current_dir) {
            return Some(current_dir);
        }
        match current_dir.parent() {
            None => return None,
            Some(parent) => current_dir = parent.to_path_buf(),
        }
    }
}

pub fn read_file(path: &Path) -> Result<String, std::io::Error> {
    fs::read_to_string(path)
}

pub fn get_source_file_from_rescript_file(path: &Path, suffix: &str) -> PathBuf {
    path.with_extension(
        // suffix.to_string includes the ., so we need to remove it
        &suffix[1..],
    )
}

pub fn is_local_package(workspace_path: &Path, canonical_package_path: &Path) -> bool {
    canonical_package_path.starts_with(workspace_path)
        && !canonical_package_path
            .components()
            .any(|c| c.as_os_str() == "node_modules")
}

#[cfg(test)]
mod test {
    use super::file_path_to_module_name;
    use crate::build::packages::Namespace;
    use std::path::Path;

    #[test]
    fn module_name_capitalizes_only_ascii() {
        let module_name = |path| file_path_to_module_name(Path::new(path), &Namespace::NoNamespace);
        assert_eq!(module_name("src/foo.res"), "Foo");
        assert_eq!(module_name("src/Foo.resi"), "Foo");
        assert_eq!(module_name("src/foo.test.res"), "Foo.test");
        assert_eq!(module_name("src/_app.res"), "_app");
        assert_eq!(module_name("src/éclair.res"), "éclair");
        assert_eq!(module_name("src/ßeta.res"), "ßeta");
        assert_eq!(module_name("src/中文.res"), "中文");
    }

    #[test]
    fn module_name_with_namespace() {
        let namespace = Namespace::Namespace("MyNs".to_string());
        assert_eq!(
            file_path_to_module_name(Path::new("src/foo.test.res"), &namespace),
            "Foo.test-MyNs"
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A time says that a file is as it was read only once a write would give
    /// it another one.
    #[test]
    fn a_time_is_recorded_when_the_clock_has_passed_it() {
        let at = |millis| UNIX_EPOCH + Duration::from_millis(millis);
        let fine = at(1_700_000_000_123);
        let after = |millis| fine + Duration::from_millis(millis);
        assert_eq!(clock_gap(fine, fine), ClockGap::Wait(CLOCK_TICK));
        assert_eq!(
            clock_gap(fine, after(6)),
            ClockGap::Wait(Duration::from_millis(10))
        );
        assert_eq!(clock_gap(fine, after(16)), ClockGap::Passed);
        // A file system that keeps whole seconds.
        let whole = at(1_700_000_000_000);
        assert_eq!(clock_gap(whole, at(1_700_000_001_999)), ClockGap::Unknown);
        assert_eq!(clock_gap(whole, at(1_700_000_002_000)), ClockGap::Passed);
        // Ahead of the clock, as `touch` can make it.
        assert_eq!(clock_gap(after(1), fine), ClockGap::Passed);

        assert!(written_before(fine, after(16)));
        assert!(!written_before(fine, after(15)) && !written_before(fine, fine));
        assert!(!written_before(after(1), fine));

        // Waiting is over when the time is given, so a write from then on has
        // another time.
        let now = SystemTime::now();
        if let Some(recorded) = time_before_read(now) {
            assert_eq!(recorded, now);
            assert!(written_before(now, SystemTime::now()));
        }
    }

    #[test]
    fn asts_are_flat_in_the_artifact_directory() {
        assert_eq!(
            get_ast_path(Path::new("src/nested/A.res")),
            PathBuf::from("A.ast")
        );
        assert_eq!(
            get_ast_path(Path::new("src/nested/A.resi")),
            PathBuf::from("A.iast")
        );
        assert_eq!(get_ast_path(Path::new("A.res")), PathBuf::from("A.ast"));
    }
}
