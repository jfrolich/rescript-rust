use crate::build;
use crate::build::build_types::{BuildCommandState, SourceType};
use crate::cmd;
use crate::config::{self, SourceMapCommand};
use crate::helpers;
use crate::helpers::StrippedVerbatimPath;
use crate::lock::{self, AtLimit, BuildLock, LockKind};
use anyhow::{Context, Result};
use console::Term;
use notify::event::{CreateKind, ModifyKind, RemoveKind};
use notify::{Config, Event, EventKind, RecommendedWatcher, RecursiveMode, Watcher};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc::{Receiver, RecvTimeoutError, TryRecvError};
use std::time::{Duration, Instant};

#[derive(Debug, Clone, PartialEq, Eq, Copy)]
enum CompileType {
    Incremental,
    Full,
    None,
}

fn compile_type_for_source_event(kind: EventKind, initialization_failed: bool) -> CompileType {
    match kind {
        EventKind::Remove(_)
        | EventKind::Any
        | EventKind::Create(_)
        | EventKind::Modify(ModifyKind::Name(_)) => CompileType::Full,
        EventKind::Modify(ModifyKind::Data(_) | ModifyKind::Any) => {
            if initialization_failed {
                CompileType::Full
            } else {
                CompileType::Incremental
            }
        }
        EventKind::Access(_)
        | EventKind::Other
        | EventKind::Modify(ModifyKind::Metadata(_) | ModifyKind::Other) => CompileType::None,
    }
}

/// The contents of the source files the watcher rebuilt for, as each content
/// event found them. A platform can report one write more than once (macOS
/// FSEvents may repeat it after the drain window); an event that finds a
/// file exactly as the previous one did, same modification time and same
/// bytes, needs no build, and rebuilding would report its errors again.
#[derive(Default)]
struct ReportedContents(ahash::AHashMap<PathBuf, (std::time::SystemTime, blake3::Hash)>);

impl ReportedContents {
    /// Whether `path` is as the previous content event for it found it;
    /// records it as it is now otherwise. A file that cannot be read is
    /// never a repeat, so the build reports the problem.
    fn repeated(&mut self, path: &Path) -> bool {
        let current = std::fs::metadata(path)
            .and_then(|metadata| metadata.modified())
            .and_then(|modified| Ok((modified, blake3::hash(&std::fs::read(path)?))));
        match current {
            Ok(current) => self.0.insert(path.to_path_buf(), current) == Some(current),
            Err(_) => {
                self.0.remove(path);
                false
            }
        }
    }
}

/// Whether a source event found the file as the build last read it: with
/// the modification time the build state holds for it. macOS FSEvents can
/// deliver the event of a write made before the watcher started after its
/// first build, which compiled that write. Only a time with sub-second
/// digits proves it: a file system that keeps whole seconds gives an edit
/// in the same second the same time.
fn read_by_build(modified: std::time::SystemTime, known: std::time::SystemTime) -> bool {
    modified == known
        && modified
            .duration_since(std::time::UNIX_EPOCH)
            .is_ok_and(|since| since.subsec_nanos() != 0)
}

type WatchPaths = Vec<(PathBuf, RecursiveMode)>;

fn is_rescript_file(path_buf: &Path) -> bool {
    let extension = path_buf.extension().and_then(|ext| ext.to_str());

    if let Some(extension) = extension {
        helpers::is_implementation_file(extension) || helpers::is_interface_file(extension)
    } else {
        false
    }
}

fn is_in_build_path(path_buf: &Path) -> bool {
    let mut prev_component: Option<&std::ffi::OsStr> = None;
    for component in path_buf.components() {
        let comp_os = component.as_os_str();
        if let Some(prev) = prev_component
            && prev == "lib"
            && (comp_os == "rescript" || comp_os == "bs" || comp_os == "ocaml")
        {
            return true;
        }
        prev_component = Some(comp_os);
    }
    false
}

/// What the kind of an event says about its path being a folder.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FolderEvent {
    /// It is not about a folder that was made, removed or renamed.
    No,
    Yes,
    /// Only the path can tell: a rename says "folder" on no platform, and
    /// Windows says it for no event at all.
    AskPath,
}

/// Cost: O(1). An event of written or created contents ends here.
fn folder_event(kind: EventKind) -> FolderEvent {
    match kind {
        EventKind::Create(CreateKind::Folder) | EventKind::Remove(RemoveKind::Folder) => {
            FolderEvent::Yes
        }
        EventKind::Create(CreateKind::Any | CreateKind::Other)
        | EventKind::Remove(RemoveKind::Any | RemoveKind::Other)
        | EventKind::Modify(ModifyKind::Name(_)) => FolderEvent::AskPath,
        // inotify also reports the removal of a watched folder as that of a
        // file, besides the event from the folder it is in, which is watched
        // (see `folders_above`).
        _ => FolderEvent::No,
    }
}

/// A source folder of a watched package.
struct WatchedSourceFolder {
    package: String,
    /// The folder relative to the package.
    dir: PathBuf,
    recursive: bool,
    /// The paths events can name it by: as it is watched, and without
    /// symlinks, as FSEvents reports it.
    spellings: Vec<PathBuf>,
}

/// A folder to compare with the last scan, ordered so that a folder comes
/// before those inside it.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct FolderToCheck {
    package: String,
    /// Relative to the package.
    dir: PathBuf,
    recursive: bool,
}

/// The source folders of the watched packages, as the last scan had them.
struct SourceFolders {
    folders: Vec<WatchedSourceFolder>,
    /// The folders that are watched only for the folders in them (see
    /// [`folders_above`]): a file in one of them is no source.
    above: ahash::AHashSet<PathBuf>,
}

impl SourceFolders {
    /// Cost: O(source folders and folders above them), one `realpath` each.
    /// Built for the first event of a folder or a source after a full build.
    fn of(build_state: &BuildCommandState, prod: bool) -> Self {
        let mut folders = Vec::new();
        for (name, package) in build_state.build_state.packages.iter() {
            if !is_watched(package) {
                continue;
            }
            let dev_sources = package.is_local_dep && !prod;
            for source in &package.source_folders {
                if source.is_type_dev() && !dev_sources {
                    continue;
                }
                let watched = package.path.join(&source.dir);
                let real = real_location(&watched);
                let mut spellings = vec![watched];
                if real != spellings[0] {
                    spellings.push(real);
                }
                folders.push(WatchedSourceFolder {
                    package: name.clone(),
                    // As the scan spells it: without `.`.
                    dir: Path::new(&source.dir)
                        .components()
                        .filter(|part| *part != std::path::Component::CurDir)
                        .collect(),
                    recursive: watch_mode(source) == RecursiveMode::Recursive,
                    spellings,
                });
            }
        }
        let mut above = ahash::AHashSet::new();
        for folder in watched_folders_above(build_state) {
            above.insert(real_location(&folder));
            above.insert(folder);
        }
        above.retain(|above| {
            !folders.iter().any(|folder| {
                folder
                    .spellings
                    .iter()
                    .any(|source| above == source || folder.recursive && above.starts_with(source))
            })
        });
        SourceFolders { folders, above }
    }

    /// Whether `file` is in a folder that is watched only for the folders in
    /// it. Cost: O(1), and nothing when there is no such folder, as when every
    /// source folder is directly in its package.
    fn is_above_sources(&self, file: &Path) -> bool {
        !self.above.is_empty()
            && file
                .parent()
                .is_some_and(|folder| self.above.contains(folder))
    }

    /// The folders whose sources an event for the folder `path` can have
    /// changed: `path` itself below a recursive source folder, and every
    /// source folder that is `path` or in it. A folder in a source folder that
    /// is not recursive holds no sources. Cost: O(source folders).
    fn affected_by(&self, path: &Path) -> Vec<FolderToCheck> {
        let mut affected = Vec::new();
        for folder in &self.folders {
            let dir = folder.spellings.iter().find_map(|source| {
                if source.starts_with(path) {
                    return Some(folder.dir.clone());
                }
                let below = path.strip_prefix(source).ok()?;
                let installed = below
                    .components()
                    .any(|part| part.as_os_str() == "node_modules");
                (folder.recursive && !installed).then(|| folder.dir.join(below))
            });
            if let Some(dir) = dir {
                affected.push(FolderToCheck {
                    package: folder.package.clone(),
                    dir,
                    recursive: folder.recursive,
                });
            }
        }
        affected
    }

    /// The folders to compare with the last scan after an event of `path`,
    /// none when `path` is not a folder. Cost: one lookup of the path on disk,
    /// and one pass over the folders with sources when it is gone.
    fn to_check(
        &self,
        build_state: &BuildCommandState,
        kind: FolderEvent,
        path: &Path,
    ) -> Vec<FolderToCheck> {
        if kind == FolderEvent::No || is_in_build_path(path) {
            return Vec::new();
        }
        // Two packages can name one folder differently, and an event has only
        // one of the names. The one without `..` is known for each.
        let real;
        let path = if path
            .components()
            .any(|part| part == std::path::Component::ParentDir)
        {
            real = real_location(path);
            &real
        } else {
            path
        };
        let mut affected = self.affected_by(path);
        if kind == FolderEvent::AskPath && !path.is_dir() {
            // A path that is gone was a folder when it, or a folder in it, had
            // sources or is a source folder. Any other needs no build.
            affected.retain(|folder| {
                self.folders
                    .iter()
                    .any(|source| source.package == folder.package && source.dir == folder.dir)
                    || build_state
                        .get_package(&folder.package)
                        .and_then(|package| package.dirs.as_ref())
                        .is_some_and(|dirs| dirs.iter().any(|dir| dir.starts_with(&folder.dir)))
            });
        }
        affected
    }
}

/// `path` with the symlinks of what exists of it resolved.
fn real_location(path: &Path) -> PathBuf {
    path.ancestors()
        .find_map(|existing| {
            let real =
                StrippedVerbatimPath::to_stripped_verbatim_path(existing.canonicalize().ok()?);
            Some(match path.strip_prefix(existing) {
                Ok(rest) if !rest.as_os_str().is_empty() => real.join(rest),
                _ => real,
            })
        })
        .unwrap_or_else(|| path.to_path_buf())
}

/// Whether the last scan no longer describes the sources in `folders`.
/// Cost: one walk of each folder that is in none of the others.
fn sources_changed(
    build_state: &BuildCommandState,
    filter: &Option<regex::Regex>,
    mut folders: Vec<FolderToCheck>,
) -> bool {
    folders.sort_unstable();
    let mut walked: Option<FolderToCheck> = None;
    for folder in folders {
        if walked.as_ref().is_some_and(|walked| {
            walked.package == folder.package
                && (walked.dir == folder.dir && (walked.recursive || !folder.recursive)
                    || walked.recursive && folder.dir.starts_with(&walked.dir))
        }) {
            continue;
        }
        let changed = build_state
            .get_package(&folder.package)
            .is_none_or(|package| {
                build::packages::sources_differ_from_scan(
                    package,
                    filter,
                    &folder.dir,
                    folder.recursive,
                )
            });
        if changed {
            log::debug!(
                "the sources in {:?} of {} changed",
                folder.dir,
                folder.package
            );
            return true;
        }
        walked = Some(folder);
    }
    false
}

/// Record a build and let its lock go. Then run the after-build command, which
/// may build this project or one that shares a package with it: it would wait
/// for a lock this process holds.
fn record_and_run_after_build(
    lock: BuildLock,
    build_state: &mut BuildCommandState,
    succeeded: bool,
    after_build: &Option<String>,
) {
    build::record_and_release(lock, build_state);
    if succeeded
        && let Some(command) = after_build
        && let Err(error) = cmd::run(command.clone())
    {
        log::error!("After-build command failed: {error:#}");
    }
}

/// Say why a build did not get its locks. The watcher tries again every turn,
/// so the same words as `last` are not said again. Nothing is said when it was
/// told to stop.
fn report_lock_error(error: impl Into<anyhow::Error>, last: &mut Option<String>) {
    let error = error.into();
    if matches!(error.downcast_ref(), Some(lock::Error::Stopped)) {
        return;
    }
    let text = format!("Could not start ReScript build: {error:#}");
    if last.as_ref() != Some(&text) {
        eprintln!("{text}");
        *last = Some(text);
    }
}

/// Whether watch.lock is there: removing it asks the watcher to quit.
fn has_watch_lock(path: &Path) -> bool {
    crate::lock::lock_dir(path)
        .join(LockKind::Watch.file_name())
        .exists()
}

fn report_successful_watch_compile(
    timing_total: Instant,
    show_progress: bool,
    plain_output: bool,
    finished_message: &str,
    compilation_kind: Option<&str>,
    outcome: build::CompilationOutcome,
) {
    let timing_total_elapsed = timing_total.elapsed();
    if show_progress {
        if plain_output {
            println!("{finished_message}")
        } else {
            println!(
                "\n{}\n",
                build::format_finished_compilation_message(
                    compilation_kind,
                    outcome,
                    Some(timing_total_elapsed)
                )
            );
        }
    }
}

/// Whether the watcher watches the package: installed packages are left out.
fn is_watched(package: &build::packages::Package) -> bool {
    package.is_local_dep || package.name == "@rescript/belt"
}

fn watch_mode(source: &config::PackageSource) -> RecursiveMode {
    match &source.subdirs {
        Some(config::Subdirs::Recurse(true)) => RecursiveMode::Recursive,
        _ => RecursiveMode::NonRecursive,
    }
}

/// The folders between a package and one of its source folders: `a` and `a/b`
/// for `a/b/src`. Each is watched as long as it is there, not recursively, for
/// nothing else reports that the source folder, or a folder on the way to it,
/// is moved away, or comes back after the source folder's own watch went with
/// it. When several are gone they come back one by one: the event of the first
/// has the next one watched (see [`watch_before_scan`]).
///
/// The package itself is watched for its configuration. Folders of installed
/// packages are left out. Cost: O(depth of the source folder).
fn folders_above(
    package: &build::packages::Package,
    source: &config::PackageSource,
) -> Vec<PathBuf> {
    let dir: PathBuf = Path::new(&source.dir)
        .components()
        .filter(|part| *part != std::path::Component::CurDir)
        .collect();
    dir.ancestors()
        .skip(1)
        .filter(|above| {
            !above.as_os_str().is_empty()
                && above
                    .components()
                    .all(|part| part.as_os_str() != "node_modules")
        })
        .map(|above| package.path.join(above))
        .collect()
}

/// The [`folders_above`] of every watched package. Some come more than once.
fn watched_folders_above(build_state: &BuildCommandState) -> impl Iterator<Item = PathBuf> + '_ {
    build_state
        .build_state
        .packages
        .values()
        .filter(|package| is_watched(package))
        .flat_map(|package| {
            package
                .source_folders
                .iter()
                .flat_map(move |source| folders_above(package, source))
        })
}

/// Warn about each source folder of a watched package that is not there.
fn warn_missing_source_folders(build_state: &BuildCommandState) {
    // In the order of the names.
    let mut packages: Vec<_> = build_state.build_state.packages.iter().collect();
    packages.sort_unstable_by_key(|(name, _)| *name);
    for (_, package) in packages {
        if !is_watched(package) {
            continue;
        }
        for source in &package.source_folders {
            if !package.path.join(&source.dir).exists() {
                eprintln!(
                    "warning: source folder {:?} of package {} ({}) does not exist or is not a folder",
                    source.dir,
                    package.name,
                    package.path.display()
                );
            }
        }
    }
}

/// Computes the list of paths to watch based on the build state, leaving out
/// source folders that are not there.
/// Returns tuples of (path, recursive_mode) for each watch target.
fn compute_watch_paths(build_state: &BuildCommandState, root: &Path) -> Vec<(PathBuf, RecursiveMode)> {
    // Use a HashMap to deduplicate paths, giving precedence to Recursive mode
    // when the same path appears with different modes (e.g. package root watched
    // NonRecursively for rescript.json changes, but also as a source folder with
    // Recursive mode).
    let mut watch_paths: std::collections::HashMap<PathBuf, RecursiveMode> = std::collections::HashMap::new();

    let mut insert = |path: PathBuf, mode: RecursiveMode| {
        watch_paths
            .entry(path)
            .and_modify(|existing| {
                if mode == RecursiveMode::Recursive {
                    *existing = RecursiveMode::Recursive;
                }
            })
            .or_insert(mode);
    };

    for package in build_state.build_state.packages.values() {
        if !is_watched(package) {
            continue;
        }

        // Watch the package root non-recursively to detect rescript.json changes.
        // We watch the directory rather than the file directly because many editors
        // use atomic writes (delete + recreate or write to temp + rename) which would
        // cause a direct file watch to be lost after the first edit.
        insert(package.path.clone(), RecursiveMode::NonRecursive);

        // Watch each source folder
        for source in &package.source_folders {
            let dir = package.path.join(&source.dir);
            if dir.exists() {
                insert(dir, watch_mode(source));
            }
        }
    }

    insert(build_state.compiler_info.runtime_path.clone(), RecursiveMode::NonRecursive);

    // Watch the artifact directory for the watcher lockfile (watch.lock lives
    // in lib/rescript/).
    let lock_dir = crate::lock::lock_dir(root);
    if lock_dir.exists() {
        insert(lock_dir, RecursiveMode::NonRecursive);
    }

    let mut watch_paths: WatchPaths = watch_paths.into_iter().collect();
    watch_folders_above(build_state, &mut watch_paths);
    watch_paths
}

/// Add the [`folders_above`] that are there and not watched yet.
///
/// One that is must not be registered again. inotify has one watch for a
/// folder, and the last registration decides whether it is recursive and by
/// which spelling its events name it (notify 5.2.0, inotify.rs:470-516). So a
/// folder in a recursive source folder would lose the watches of its new
/// folders, and the root, when it is `..` of a package, the events of its
/// configuration.
///
/// Cost: nothing when every source folder is directly in its package, else one
/// `realpath` per watch and folder above, and a pass over the watches for each.
fn watch_folders_above(build_state: &BuildCommandState, watch_paths: &mut WatchPaths) {
    let mut above: Vec<PathBuf> = watched_folders_above(build_state)
        .filter(|above| above.is_dir())
        .collect();
    if above.is_empty() {
        return;
    }
    above.sort_unstable();
    let mut watched: Vec<(PathBuf, RecursiveMode)> = watch_paths
        .iter()
        .flat_map(|(path, mode)| [(path.clone(), *mode), (real_location(path), *mode)])
        .collect();
    for folder in above {
        let real = real_location(&folder);
        let is_watched = watched.iter().any(|(path, mode)| {
            *path == real
                || *mode == RecursiveMode::Recursive
                    && (real.starts_with(path) || folder.starts_with(path))
        });
        if !is_watched {
            watched.push((real, RecursiveMode::NonRecursive));
            watch_paths.push((folder, RecursiveMode::NonRecursive));
        }
    }
}

/// Identity of a watched directory, used to notice when it was replaced at the same path.
type DirIdentity = (u64, u64);

#[cfg(unix)]
fn dir_identity(path: &Path) -> Option<DirIdentity> {
    use std::os::unix::fs::MetadataExt;
    path.metadata()
        .ok()
        .map(|metadata| (metadata.dev(), metadata.ino()))
}

// Stable file identities are not available on other platforms, so their watches are always
// re-registered on full rebuilds.
#[cfg(not(unix))]
fn dir_identity(_path: &Path) -> Option<DirIdentity> {
    None
}

/// A watch that was registered successfully.
struct RegisteredWatch {
    path: PathBuf,
    mode: RecursiveMode,
    /// The identity of the directory when the watch was registered. Watches can be tied to the
    /// directory rather than its path (inotify drops the watch when the directory is deleted), so
    /// a watch is only still valid while the path refers to the same directory.
    identity: Option<DirIdentity>,
}

impl RegisteredWatch {
    fn is_still_valid_for(&self, path: &Path, mode: RecursiveMode) -> bool {
        self.path == path
            && self.mode == mode
            && self.identity.is_some()
            && self.identity == dir_identity(path)
    }
}

/// Registers the watch paths with the given watcher and returns the ones that were registered
/// successfully. Failed paths are left out so that the next full rebuild retries them.
fn register_watches(
    watcher: &mut RecommendedWatcher,
    watch_paths: &[(PathBuf, RecursiveMode)],
) -> Vec<RegisteredWatch> {
    let mut registered = Vec::with_capacity(watch_paths.len());
    // Register non-recursive paths first. notify's inotify backend keeps one
    // recursive flag per directory, set by the last registration that reaches
    // it, and only watches a folder created later if its parent's flag is
    // recursive. A non-recursive path inside a recursive one (an overlapping
    // source folder) must not clear the flag that the recursive one set.
    let mut ordered: Vec<&(PathBuf, RecursiveMode)> = watch_paths.iter().collect();
    ordered.sort_by_key(|(_, mode)| *mode == RecursiveMode::Recursive);
    for (path, mode) in ordered {
        let mode_str = if *mode == RecursiveMode::Recursive {
            "recursive"
        } else {
            "non-recursive"
        };
        log::debug!("  watching ({mode_str}): {}", path.display());
        // Read the identity before registering: if the directory is replaced in between, the
        // recorded identity is stale and the next full rebuild registers the watch again.
        let identity = dir_identity(path);
        match watcher.watch(path, *mode) {
            Ok(()) => registered.push(RegisteredWatch {
                path: path.clone(),
                mode: *mode,
                identity,
            }),
            Err(e) => log::error!("Could not watch {}: {}", path.display(), e),
        }
    }
    registered
}

/// Whether `update_watches` registers only the new paths, leaving unchanged watches alone, rather
/// than registering every path again (see `update_watches` for why this differs per platform).
const REGISTER_ONLY_NEW_WATCHES: bool = cfg!(target_os = "macos");

/// Brings the registered watches from `current` to `next`, which happens on every full rebuild:
/// after a `rescript.json` change, but also when a source file is added, removed or renamed.
///
/// Stale watches are unwatched first: those whose path is no longer in `next`, and those whose
/// directory was replaced since it was registered. What happens to the other watches depends on
/// how the platform's watcher backend (from the `notify` crate) treats overlapping watches:
///
/// - **macOS (FSEvents):** every `watch`/`unwatch` call restarts the event stream, and events that
///   happen during the restart are lost. Each registered path is watched independently, so
///   unwatching one path never affects another. Only the new paths are registered, so a full
///   rebuild that keeps the same paths doesn't restart the stream at all.
///
/// - **Linux (inotify) and other platforms:** notify keeps one watch per directory, shared by
///   every registered path that reaches it: overlapping source folders, other spellings of a
///   folder (`..`, symlinks) and directory symlinks inside a recursive folder. Unwatching a stale
///   path can therefore also drop a watch that is still needed (#8825). So every path in `next` is
///   registered again after the unwatches. Registering a directory that is already watched only
///   updates its existing watch, so watches that weren't dropped keep reporting events without a
///   gap, and those that were dropped are restored.
///
///   Windows takes this path too. It has no stable directory identity, so every watch counts as
///   stale there and is unwatched and registered again on each full rebuild.
///
/// Returns the watches that are registered afterwards, which excludes paths that failed to register.
fn update_watches(
    watcher: &mut RecommendedWatcher,
    current: Vec<RegisteredWatch>,
    next: &[(PathBuf, RecursiveMode)],
) -> Vec<RegisteredWatch> {
    let (mut kept, stale): (Vec<_>, Vec<_>) = current.into_iter().partition(|watch| {
        next.iter()
            .any(|(path, mode)| watch.is_still_valid_for(path, *mode))
    });
    for watch in stale {
        let _ = watcher.unwatch(&watch.path);
    }
    if !REGISTER_ONLY_NEW_WATCHES {
        return register_watches(watcher, next);
    }
    let added: WatchPaths = next
        .iter()
        .filter(|(path, mode)| {
            !kept
                .iter()
                .any(|watch| watch.path == *path && watch.mode == *mode)
        })
        .cloned()
        .collect();
    kept.extend(register_watches(watcher, &added));
    kept
}

/// Watch every folder that is there now, before the scan a folder event asks
/// for. Returns whether other watches were needed than there were.
///
/// The order matters. notify's inotify backend reports a new folder first and
/// watches it after (notify 5.2.0, inotify.rs:297-330 and 446-448), and never
/// reports what was in it by then. So a file written at once is reported by
/// nobody, and only a scan finds it, which must not run before the watch is
/// there, or a file written between the two is lost. So: the event of the
/// folder, the watch of the folder, the scan, and later files have events.
///
/// `Watcher::watch` is answered by the thread that sent the event, after the
/// watches it still had to add, so its answer is what the scan waits for. For
/// a source folder that was replaced, the call itself makes the watch.
///
/// A folder can be made after this looked for it and before the folder it is
/// in was watched, as when several levels of folders are made at once. So after
/// new watches it looks again, until it finds the folders it registered.
///
/// Cost: that of a full rebuild's [`update_watches`], once more for each time
/// folders came or went meanwhile.
fn watch_before_scan(
    watcher: &mut RecommendedWatcher,
    current: &mut Vec<RegisteredWatch>,
    build_state: &BuildCommandState,
    root: &Path,
) -> bool {
    let mut watched: Option<WatchPaths> = None;
    let mut others_needed = false;
    loop {
        let mut next = compute_watch_paths(build_state, root);
        next.sort_unstable_by(|(a, _), (b, _)| a.cmp(b));
        if watched.as_ref() == Some(&next) {
            return others_needed;
        }
        let as_they_were = next.len() == current.len()
            && next.iter().all(|(path, mode)| {
                current
                    .iter()
                    .any(|watch| watch.is_still_valid_for(path, *mode))
            });
        *current = update_watches(watcher, std::mem::take(current), &next);
        if as_they_were {
            return others_needed;
        }
        others_needed = true;
        watched = Some(next);
    }
}

fn watch_paths_after_initialization_error(current: &[RegisteredWatch], error: &anyhow::Error) -> WatchPaths {
    let mut next: WatchPaths = current
        .iter()
        .map(|watch| (watch.path.clone(), watch.mode))
        .collect();
    if let Some(error) = error.downcast_ref::<build::packages::DependencyError>()
        && let Some(package_path) = &error.package_path
        && !next.iter().any(|(path, _)| path == package_path)
    {
        next.push((package_path.clone(), RecursiveMode::NonRecursive));
    }
    next
}

fn carry_forward_compile_state(previous: &BuildCommandState, next: &mut BuildCommandState) {
    for (module_name, next_module) in next.build_state.modules.iter_mut() {
        let Some(previous_module) = previous.build_state.modules.get(module_name) else {
            continue;
        };
        if previous_module.package_name != next_module.package_name {
            continue;
        }

        if let (SourceType::SourceFile(previous_source), SourceType::SourceFile(next_source)) =
            (&previous_module.source_type, &mut next_module.source_type)
        {
            if previous_source.implementation.path == next_source.implementation.path {
                // A changed CMI can leave a dependent blocked behind a failed
                // implementation. Asset timestamps alone cannot recover this
                // dirtiness when a full watcher rebuild recreates the state.
                if previous_module.compile_dirty {
                    next_module.compile_dirty = true;
                }
                next_source.implementation.compile_warnings =
                    previous_source.implementation.compile_warnings.clone();

                if next_source.implementation.compile_warnings.is_some() {
                    next_source.implementation.compile_state =
                        previous_source.implementation.compile_state.clone();
                }
            }

            if let (Some(previous_interface), Some(next_interface)) =
                (&previous_source.interface, &mut next_source.interface)
                && previous_interface.path == next_interface.path
            {
                next_interface.compile_warnings = previous_interface.compile_warnings.clone();

                if next_interface.compile_warnings.is_some() {
                    next_interface.compile_state = previous_interface.compile_state.clone();
                }
            }
        }
    }
}

fn should_clear_screen(clear_screen: bool, show_progress: bool, plain_output: bool) -> bool {
    clear_screen && show_progress && !plain_output
}

fn clear_terminal_screen() {
    let _ = Term::stdout().clear_screen();
}

fn print_rebuild_header(compile_type: CompileType) {
    match compile_type {
        CompileType::Incremental => println!("Change detected. Rebuilding..."),
        CompileType::Full => println!("Change detected. Full rebuild..."),
        CompileType::None => (),
    }
}

fn print_build_failed_footer() {
    println!("\nBuild failed. Watching for changes...");
}

// Every build was recorded when it finished (`build::record_and_release`),
// so exiting has nothing left to write.
fn exit_watch(show_progress: bool, message: &str) {
    if show_progress {
        println!("{message}");
    }
}

// Removing lib/rescript/watch.lock asks the watcher to quit.
fn exit_after_lockfile_removed(show_progress: bool) {
    exit_watch(show_progress, "\nExiting... (lockfile removed)");
}

struct WatchArgs<'a> {
    watcher: &'a mut RecommendedWatcher,
    current_watches: Vec<RegisteredWatch>,
    initial_build_state: BuildCommandState,
    inputs: Receiver<WatchInput>,
    stop_status: Arc<AtomicUsize>,
    path: &'a Path,
    show_progress: bool,
    filter: &'a Option<regex::Regex>,
    after_build: Option<String>,
    plain_output: bool,
    clear_screen: bool,
    prod: bool,
    features: Option<Vec<String>>,
}

/// What wakes the watch loop: a file event or an editor tooling request.
enum WatchInput {
    File(notify::Result<Event>),
    Tooling(crate::tooling_server::ToolingRequest),
}

impl From<crate::tooling_server::ToolingRequest> for WatchInput {
    fn from(request: crate::tooling_server::ToolingRequest) -> Self {
        WatchInput::Tooling(request)
    }
}

/// How long the watch loop waits for input before it checks the stop
/// signals again.
const IDLE_WAIT: Duration = Duration::from_millis(50);
/// A save can arrive as several events (an editor's temporary file and
/// rename, a formatter's second write): after a file event, the loop
/// collects events until none has arrived for `SETTLE_QUIET`, for at most
/// `SETTLE_LIMIT` (a checkout's stream of events is built in batches).
const SETTLE_QUIET: Duration = Duration::from_millis(10);
const SETTLE_LIMIT: Duration = Duration::from_millis(50);

/// Wait for the loop's next input. File events come back with the events
/// that followed them within the settle window; tooling requests that
/// arrive meanwhile go to `deferred`, to be answered after the build.
fn next_file_events(
    inputs: &Receiver<WatchInput>,
    deferred: &mut Vec<crate::tooling_server::ToolingRequest>,
) -> Vec<notify::Result<Event>> {
    match inputs.recv_timeout(IDLE_WAIT) {
        Ok(WatchInput::File(event)) => {
            let mut events = vec![event];
            settle(inputs, &mut events, deferred);
            events
        }
        Ok(WatchInput::Tooling(request)) => {
            deferred.push(request);
            Vec::new()
        }
        Err(RecvTimeoutError::Timeout) => Vec::new(),
        // The watcher and the tooling server keep their senders for the
        // whole watch; do not spin should both have gone.
        Err(RecvTimeoutError::Disconnected) => {
            std::thread::sleep(IDLE_WAIT);
            Vec::new()
        }
    }
}

/// Collect the file events that follow a first one (see `SETTLE_QUIET`).
///
/// The window is polled, not slept: a timed wait on macOS sleeps about 5 ms
/// past a 10 ms timeout, and a core that stays busy through the window is
/// clocked up when the build starts on it. On Tella a one-module edit
/// finished 13 ms sooner this way (median of 18, 121 to 108 ms); the poll
/// costs one core for the 10 ms.
fn settle(
    inputs: &Receiver<WatchInput>,
    events: &mut Vec<notify::Result<Event>>,
    deferred: &mut Vec<crate::tooling_server::ToolingRequest>,
) {
    let limit = Instant::now() + SETTLE_LIMIT;
    let mut quiet_until = Instant::now() + SETTLE_QUIET;
    while Instant::now() < quiet_until.min(limit) {
        match inputs.try_recv() {
            Ok(WatchInput::File(event)) => {
                events.push(event);
                quiet_until = Instant::now() + SETTLE_QUIET;
            }
            Ok(WatchInput::Tooling(request)) => deferred.push(request),
            Err(TryRecvError::Empty) => std::hint::spin_loop(),
            Err(TryRecvError::Disconnected) => break,
        }
    }
}

/// Which file of a module a source path is.
enum SourceRole {
    Implementation,
    Interface,
}

/// The modules' source files by absolute path, for marking the module a
/// content edit changed without searching every module for it.
struct SourceIndex(ahash::AHashMap<PathBuf, (String, SourceRole)>);

impl SourceIndex {
    fn of(build_state: &BuildCommandState) -> Self {
        let mut paths = ahash::AHashMap::with_capacity(build_state.modules.len());
        for (module_name, module) in build_state.modules.iter() {
            let SourceType::SourceFile(source_file) = &module.source_type else {
                continue;
            };
            let package = build_state
                .get_package(&module.package_name)
                .expect("Package not found");
            paths.insert(
                package.path.join(&source_file.implementation.path),
                (module_name.clone(), SourceRole::Implementation),
            );
            if let Some(interface) = &source_file.interface {
                paths.insert(
                    package.path.join(&interface.path),
                    (module_name.clone(), SourceRole::Interface),
                );
            }
        }
        SourceIndex(paths)
    }
}

/// What the module registry holds between builds. Each build leaves it
/// empty (`build::record_and_release`), and the next build starts from the
/// build record; editor tooling fills it from the record when it is first
/// asked, and the next build empties it again.
#[derive(Clone, Copy, PartialEq, Eq)]
enum IdleRegistry {
    Empty,
    Tooling,
}

/// Answer one editor tooling request from the current build state.
fn serve_tooling_request(
    build_state: &mut BuildCommandState,
    registry: &mut IdleRegistry,
    crate::tooling_server::ToolingRequest { request, reply }: crate::tooling_server::ToolingRequest,
) {
    use crate::tooling_server::{Reply, Request};
    let Request::Run { cwd, args } = request;
    if *registry == IdleRegistry::Empty {
        if let Err(err) = build::prepare_tooling_registry(build_state) {
            let _ = reply.send(Reply::Error(format!("{err:#}")));
            return;
        }
        *registry = IdleRegistry::Tooling;
    }
    let answer = match crate::build::tooling::run_command(build_state, cwd, args) {
        Ok(output) => Reply::Output(output),
        Err(err) => Reply::Error(format!("{err:#}")),
    };
    let _ = reply.send(answer);
}

/// Empty the registry editor tooling filled, before a build: a build starts
/// from the build record with an empty registry.
fn release_tooling_registry(build_state: &mut BuildCommandState, registry: &mut IdleRegistry) {
    if *registry == IdleRegistry::Tooling {
        build::release_tooling_registry(build_state);
        *registry = IdleRegistry::Empty;
    }
}

fn watch_loop(
    WatchArgs {
        watcher,
        mut current_watches,
        initial_build_state,
        inputs,
        stop_status,
        path,
        show_progress,
        filter,
        after_build,
        plain_output,
        clear_screen,
        prod,
        features,
    }: WatchArgs<'_>,
) -> Result<i32> {
    let mut build_state = initial_build_state;
    let snapshot_sources = build::snapshot::WatchSources::new(&build_state);
    let mut needs_compile_type = CompileType::None;
    let mut initialization_failed = false;
    // Why the last try to build got no locks, until one gets them.
    let mut lock_error: Option<String> = None;
    // The source folder that the last initialization missed.
    let mut missing_folder: Option<PathBuf> = None;
    let mut reported_contents = ReportedContents::default();
    let mut registry = IdleRegistry::Empty;
    let mut tooling_requests = Vec::new();
    // Built on the first content edit, dropped when a full build replaces
    // the build state.
    let mut source_index: Option<SourceIndex> = None;
    // The same for the first event that may be about a folder.
    let mut source_folders: Option<SourceFolders> = None;
    loop {
        for request in tooling_requests.drain(..) {
            serve_tooling_request(&mut build_state, &mut registry, request);
        }
        if let Some(status) = stop_requested(&stop_status) {
            exit_watch(show_progress, "\nExiting...");
            break Ok(status);
        }
        let mut events: Vec<Event> = vec![];
        for result in next_file_events(&inputs, &mut tooling_requests) {
            match result {
                Ok(event) => events.push(event),
                Err(error) => log::debug!("file watcher error: {error}"),
            }
        }

        let mut folders_to_check: Vec<FolderToCheck> = Vec::new();
        for event in events {
            // If watch.lock is removed, we can quit the watcher.
            if event
                .paths
                .iter()
                .any(|path| path.ends_with(LockKind::Watch.file_name()))
                && let EventKind::Remove(_) = event.kind
            {
                exit_after_lockfile_removed(show_progress);
                return Ok(0);
            }

            // Detect config-file changes and trigger a full rebuild.
            // Legacy bsconfig.json is accepted for backward compatibility.
            if event.paths.iter().any(|p| {
                p.file_name()
                    .map(|name| name == "rescript.json" || name == "bsconfig.json")
                    .unwrap_or(false)
            }) && matches!(
                event.kind,
                EventKind::Modify(_) | EventKind::Create(_) | EventKind::Remove(_)
            ) {
                log::debug!("config file changed -> full compile");
                tracing::debug!(
                    reason = "config file changed",
                    event_kind = ?event.kind,
                    paths = ?event.paths,
                    "watcher.full_compile_triggered"
                );
                needs_compile_type = CompileType::Full;
                continue;
            }

            let folder_event = folder_event(event.kind);
            if folder_event != FolderEvent::No {
                let source_folders =
                    source_folders.get_or_insert_with(|| SourceFolders::of(&build_state, prod));
                for path in event.paths.iter().filter(|path| !is_rescript_file(path)) {
                    let to_check = source_folders.to_check(&build_state, folder_event, path);
                    // The tests wait for this line before their next step.
                    log::debug!(
                        "folder event {path:?}, source folders to check: {}",
                        to_check.len()
                    );
                    folders_to_check.extend(to_check);
                }
            }

            let paths = event
                .paths
                .iter()
                .filter(|path| is_rescript_file(path))
                .filter(|path| !is_in_build_path(path))
                .filter(|path| build::packages::matches_filter(filter, path));
            for path in paths {
                if source_folders
                    .get_or_insert_with(|| SourceFolders::of(&build_state, prod))
                    .is_above_sources(path)
                {
                    continue;
                }
                if !matches!(event.kind, notify::EventKind::Access(_))
                    && snapshot_sources.changed(path, &mut build_state)
                {
                    needs_compile_type = CompileType::Full;
                    continue;
                }
                let path_buf = path.to_path_buf();
                let source_compile_type = compile_type_for_source_event(event.kind, initialization_failed);
                log::debug!(
                    "received {:?} for {path:?} -> {source_compile_type:?} (pending: {needs_compile_type:?})",
                    event.kind
                );

                match (needs_compile_type, source_compile_type) {
                    (
                        CompileType::Incremental | CompileType::None,
                        // Structural changes and edits after failed initialization need a full scan.
                        CompileType::Full,
                    ) => {
                        // if we are going to do a full compile, we don't need to bother marking
                        // files dirty because we do a full scan anyway
                        needs_compile_type = CompileType::Full;
                    }

                    (
                        CompileType::None | CompileType::Incremental,
                        // Content edits can compile incrementally while initialization is valid.
                        CompileType::Incremental,
                    ) => {
                        // if we are going to compile incrementally, we need to mark the exact files
                        // dirty
                        if let Ok(canonicalized_path_buf) = path_buf
                            .canonicalize()
                            .map(StrippedVerbatimPath::to_stripped_verbatim_path)
                        {
                            if reported_contents.repeated(&canonicalized_path_buf) {
                                log::debug!("{path:?} is unchanged since its previous event");
                                continue;
                            }
                            let index = source_index.get_or_insert_with(|| SourceIndex::of(&build_state));
                            if let Some((module_name, role)) = index.0.get(&canonicalized_path_buf)
                                && let Some(module) = build_state.build_state.modules.get_mut(module_name)
                                && let SourceType::SourceFile(source_file) = &mut module.source_type
                            {
                                let file = match role {
                                    SourceRole::Implementation => Some((
                                        &mut source_file.implementation.last_modified,
                                        &mut source_file.implementation.parse_dirty,
                                    )),
                                    SourceRole::Interface => {
                                        source_file.interface.as_mut().map(|interface| {
                                            (&mut interface.last_modified, &mut interface.parse_dirty)
                                        })
                                    }
                                };
                                if let Some((last_modified, parse_dirty)) = file {
                                    let modified =
                                        canonicalized_path_buf.metadata().and_then(|x| x.modified()).ok();
                                    if modified.is_some_and(|modified| read_by_build(modified, *last_modified)) {
                                        log::debug!("{path:?} is as the build read it");
                                        continue;
                                    }
                                    if let Some(modified) = modified {
                                        *last_modified = modified;
                                    }
                                    *parse_dirty = true;
                                }
                            }
                            needs_compile_type = CompileType::Incremental;
                        }
                    }

                    (
                        CompileType::None | CompileType::Incremental,
                        // these are not relevant events for compilation
                        CompileType::None,
                    ) => (),
                    // if we already need a full compile, we don't need to check for other events
                    (CompileType::Full, _) => (),
                }
            }
        }

        if !folders_to_check.is_empty() {
            // First the watches, then the scan, also when a full build scans
            // everything (see `watch_before_scan`). Other watches than before
            // can have cost events (see `update_watches`), and after a failed
            // initialization there is no scan to compare with.
            let rewatched = watch_before_scan(watcher, &mut current_watches, &build_state, path);
            if needs_compile_type != CompileType::Full
                && (rewatched
                    || initialization_failed
                    || sources_changed(&build_state, filter, folders_to_check))
            {
                log::debug!("source folders changed -> full compile");
                needs_compile_type = CompileType::Full;
            }
        }

        // The watches are those of the last build that worked, which may not
        // reach it. Without events this runs every `IDLE_WAIT`.
        if let Some(folder) = missing_folder.as_ref().filter(|folder| folder.exists()) {
            log::debug!("the missing source folder {folder:?} is there -> full compile");
            needs_compile_type = CompileType::Full;
        }

        if needs_compile_type == CompileType::None {
            continue;
        }
        // One hold for the whole build, until it is recorded. Without the locks
        // the changes stay pending, and the next turn tries again. A full build
        // takes those of the packages itself, when it has read which there are.
        let stopped = || stop_requested(&stop_status).is_some() || !has_watch_lock(path);
        let locked = BuildLock::wait(path, &stopped, AtLimit::GoOn).and_then(|mut lock| {
            if needs_compile_type == CompileType::Incremental {
                lock.take_packages(build::packages::folders(&build_state.packages))?;
            }
            Ok(lock)
        });
        let mut lock = match locked {
            Ok(lock) => lock,
            Err(error) => {
                if !has_watch_lock(path) {
                    exit_after_lockfile_removed(show_progress);
                    return Ok(0);
                }
                report_lock_error(error, &mut lock_error);
                continue;
            }
        };
        // The records and the outputs are then not those of the last build here:
        // read everything again.
        if needs_compile_type == CompileType::Incremental
            && build::incremental::recorded_elsewhere(&build_state)
        {
            log::debug!("another build recorded some of the packages -> full compile");
            needs_compile_type = CompileType::Full;
        }
        log::debug!("doing {needs_compile_type:?}");

        match needs_compile_type {
            CompileType::Incremental => {
                if should_clear_screen(clear_screen, show_progress, plain_output) {
                    clear_terminal_screen();
                    print_rebuild_header(CompileType::Incremental);
                }

                release_tooling_registry(&mut build_state, &mut registry);
                let timing_total = Instant::now();
                let result = build::incremental_build(
                    Some(&lock),
                    &mut build_state,
                    false,
                    false,
                    show_progress,
                    true,
                    plain_output,
                );

                let succeeded = result.is_ok();
                match result {
                    Ok(result) => {
                        report_successful_watch_compile(
                            timing_total,
                            show_progress,
                            plain_output,
                            "Finished incremental compilation",
                            Some("incremental"),
                            result,
                        );
                    }
                    Err(_) => {
                        if should_clear_screen(clear_screen, show_progress, plain_output) {
                            print_build_failed_footer();
                        }
                    }
                }

                record_and_run_after_build(lock, &mut build_state, succeeded, &after_build);
                needs_compile_type = CompileType::None;
                lock_error = None;
            }
            CompileType::Full => {
                if should_clear_screen(clear_screen, show_progress, plain_output) {
                    clear_terminal_screen();
                    print_rebuild_header(CompileType::Full);
                }

                release_tooling_registry(&mut build_state, &mut registry);
                let timing_total = Instant::now();
                let rebuild = (|| -> anyhow::Result<Result<build::CompilationOutcome, String>> {
                    // Reinitialization compares the sources and outputs on disk with the
                    // recorded build (every build was recorded when it finished) to remove
                    // what deleted sources and configuration changes left behind.
                    let mut next_build_state = build::initialize_build(
                        &mut lock,
                        false,
                        filter,
                        show_progress,
                        path,
                        plain_output,
                        build_state.get_warn_error_override(),
                        prod,
                        features.clone(),
                        SourceMapCommand::Watch,
                    )
                    .context("Could not initialize build")?;
                    // Match notify's canonical event paths (notably /var versus
                    // /private/var on macOS), without filesystem work per event.
                    next_build_state.build_state.compiler_info.runtime_path =
                        next_build_state.compiler_info.runtime_path.canonicalize()?;
                    next_build_state.revoked_snapshots = build_state.revoked_snapshots;
                    initialization_failed = false;
                    missing_folder = None;

                    // Full rebuilds can be triggered by editor atomic saves that surface as rename events.
                    // Preserve warning state for unchanged modules so their warnings are re-emitted after the
                    // fresh build state replaces the previous one.
                    carry_forward_compile_state(&build_state, &mut next_build_state);
                    build_state = next_build_state;

                    // Re-register watches based on the new build state
                    warn_missing_source_folders(&build_state);
                    let next_watch_paths = compute_watch_paths(&build_state, path);
                    current_watches = update_watches(
                        watcher,
                        std::mem::take(&mut current_watches),
                        &next_watch_paths,
                    );

                    let result = build::incremental_build(
                        Some(&lock),
                        &mut build_state,
                        false,
                        false,
                        show_progress,
                        false,
                        plain_output,
                    );
                    Ok(result.map_err(|e| e.to_string()))
                })();
                let succeeded = matches!(rebuild, Ok(Ok(_)));
                match rebuild {
                    Ok(Ok(result)) => {
                        report_successful_watch_compile(
                            timing_total,
                            show_progress,
                            plain_output,
                            "Finished compilation",
                            None,
                            result,
                        );
                    }
                    Ok(Err(error)) => {
                        log::error!("{error}");
                        if should_clear_screen(clear_screen, show_progress, plain_output) {
                            print_build_failed_footer();
                        }
                    }
                    Err(error) if error.is::<lock::Error>() => {
                        report_lock_error(error, &mut lock_error);
                        continue;
                    }
                    Err(error) => {
                        // Keep source edits on the full initialization path until the current
                        // configuration can be loaded. Never compile against the stale state.
                        initialization_failed = true;
                        missing_folder = error
                            .downcast_ref::<build::packages::SourceFolderError>()
                            .and_then(build::packages::SourceFolderError::missing_folder);
                        let recovery_watch_paths =
                            watch_paths_after_initialization_error(&current_watches, &error);
                        current_watches = update_watches(
                            watcher,
                            std::mem::take(&mut current_watches),
                            &recovery_watch_paths,
                        );
                        eprintln!("{error:#}");
                        if should_clear_screen(clear_screen, show_progress, plain_output) {
                            print_build_failed_footer();
                        }
                    }
                }
                if !initialization_failed {
                    record_and_run_after_build(lock, &mut build_state, succeeded, &after_build);
                }
                needs_compile_type = CompileType::None;
                lock_error = None;
                source_index = None;
                source_folders = None;

                // The removal event of watch.lock can be lost while watches are re-registered
                // (some backends restart their event stream), so check the file itself.
                if !has_watch_lock(path) {
                    exit_after_lockfile_removed(show_progress);
                    return Ok(0);
                }
            }
            CompileType::None => {}
        }
    }
}

/// The signals that stop a watcher. It exits with 128 plus the number of the
/// signal, as `rescript watch --help` says (rewatch-ocaml's
/// `Termination_signals`).
fn stop_signals() -> Vec<i32> {
    use signal_hook::consts::{SIGINT, SIGTERM};
    #[cfg(unix)]
    let signals = vec![SIGINT, SIGTERM, signal_hook::consts::SIGHUP];
    #[cfg(not(unix))]
    let signals = vec![SIGINT, SIGTERM];
    signals
}

/// Register the stop signals: each sets the returned flag, which the watch
/// loop polls, to its exit status, 128 plus its number (when signals arrive
/// together, the last one's).
fn register_stop_signals() -> Result<Arc<AtomicUsize>> {
    let stop_status = Arc::new(AtomicUsize::new(0));
    for signal in stop_signals() {
        signal_hook::flag::register_usize(signal, Arc::clone(&stop_status), 128 + signal as usize)
            .with_context(|| format!("Could not register a handler for signal {signal}"))?;
    }
    Ok(stop_status)
}

/// The exit status a stop signal requested, if one arrived.
fn stop_requested(stop_status: &AtomicUsize) -> Option<i32> {
    match stop_status.load(Ordering::SeqCst) {
        0 => None,
        status => Some(status as i32),
    }
}

#[allow(clippy::too_many_arguments)]
pub fn start(
    filter: &Option<regex::Regex>,
    show_progress: bool,
    folder: &str,
    after_build: Option<String>,
    plain_output: bool,
    warn_error: Option<String>,
    clear_screen: bool,
    prod: bool,
    features: Option<Vec<String>>,
) -> Result<i32> {
    let (input_sender, inputs) = std::sync::mpsc::channel();
    let file_events = input_sender.clone();
    let mut watcher = RecommendedWatcher::new(
        move |event| {
            let _ = file_events.send(WatchInput::File(event));
        },
        Config::default(),
    )
    .expect("Could not create watcher");

    let path = Path::new(folder);

    let stop_status = register_stop_signals()?;

    // In-process builds write no typed artifacts: editor tooling asks the
    // watcher, which compiles them on demand.
    let tooling_server = match crate::tooling_server::start(path, input_sender) {
        Ok(server) => Some(server),
        Err(err) => {
            log::warn!("Could not start the editor tooling server: {err}");
            None
        }
    };

    // One hold until the build is recorded: initialization removes what earlier
    // builds left.
    let stopped = || stop_requested(&stop_status).is_some();
    let initialized = BuildLock::wait(path, &stopped, AtLimit::GiveUp)
        .map_err(build::could_not_start)
        .and_then(|mut lock| {
            let build_state = build::initialize_build(
                &mut lock,
                false,
                filter,
                show_progress,
                path,
                plain_output,
                warn_error.clone(),
                prod,
                features.clone(),
                SourceMapCommand::Watch,
            )
            .context("Could not initialize build")?;
            Ok((lock, build_state))
        });
    let (lock, mut build_state) = match (initialized, stop_requested(&stop_status)) {
        (Err(error), Some(status))
            if matches!(error.downcast_ref(), Some(lock::Error::Stopped)) =>
        {
            exit_watch(show_progress, "\nExiting...");
            return Ok(status);
        }
        (initialized, _) => initialized?,
    };

    // Runtime overrides can name a symlink; normalize once before both
    // watch registration and constructing the source-directory index.
    build_state.build_state.compiler_info.runtime_path =
        build_state.compiler_info.runtime_path.canonicalize()?;

    // Compute and register targeted watches based on source folders.
    warn_missing_source_folders(&build_state);
    let current_watches = register_watches(&mut watcher, &compute_watch_paths(&build_state, path));

    let timing_total = Instant::now();
    let initial_compile_result = build::incremental_build(
        Some(&lock),
        &mut build_state,
        false,
        true,
        show_progress,
        false,
        plain_output,
    )
    .ok()
    .map(|result| (timing_total, result));
    if let Some(status) = stop_requested(&stop_status) {
        build::record_and_release(lock, &mut build_state);
        exit_watch(show_progress, "\nExiting...");
        return Ok(status);
    }

    // The initial build has published the interfaces typed artifacts are
    // compiled against: announce the tooling server.
    if let Some(server) = &tooling_server
        && let Err(err) = server.publish()
    {
        log::warn!("Could not publish the editor tooling server: {err}");
    }

    // Report the build first, then record it and drop what it kept in memory,
    // as after every later build.
    let succeeded = initial_compile_result.is_some();
    if let Some((timing_total, result)) = initial_compile_result {
        report_successful_watch_compile(
            timing_total,
            show_progress,
            plain_output,
            "Finished initial compilation",
            Some("initial"),
            result,
        );
    }
    record_and_run_after_build(lock, &mut build_state, succeeded, &after_build);
    watch_loop(WatchArgs {
        watcher: &mut watcher,
        current_watches,
        initial_build_state: build_state,
        inputs,
        stop_status,
        path,
        show_progress,
        filter,
        after_build,
        plain_output,
        clear_screen,
        prod,
        features,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::build::build_types::{
        CompileState, CompilerInfo, Implementation, Interface, Module, ParseState, SourceFile, SourceType,
    };
    use crate::build::packages::{Namespace, Package};
    use crate::config;
    use crate::project_context::ProjectContext;
    use ahash::{AHashMap, AHashSet};
    use std::path::PathBuf;
    use std::time::SystemTime;

    fn test_project_context(root: &str) -> ProjectContext {
        let root_path = PathBuf::from(root);
        let config = config::tests::create_config(config::tests::CreateConfigArgs {
            name: "test-root".to_string(),
            bs_deps: vec![],
            build_dev_deps: vec![],
            allowed_dependents: None,
            path: root_path.clone(),
        });

        ProjectContext::with_empty_caches(config, None)
    }

    fn test_package(name: &str, path: &str) -> Package {
        let package_path = PathBuf::from(path);
        Package {
            prebuilt: false,
            check_only: false,
            import_name: name.to_string(),
            name: name.to_string(),
            config: config::tests::create_config(config::tests::CreateConfigArgs {
                name: name.to_string(),
                bs_deps: vec![],
                build_dev_deps: vec![],
                allowed_dependents: None,
                path: package_path.clone(),
            }),
            source_folders: AHashSet::new(),
            source_files: None,
            namespace: Namespace::NoNamespace,
            modules: None,
            path: package_path,
            dirs: None,
            gentype_dirs: None,
            gentype_outputs: None,
            is_local_dep: true,
            is_root: true,
        }
    }

    /// The package at `root`, scanned as a build scans it.
    fn scanned_build_state(root: &Path) -> BuildCommandState {
        let context = ProjectContext::new(root).unwrap();
        let packages = build::packages::make(&None, &context, false, false, None).unwrap();
        let compiler = CompilerInfo {
            bsc_path: root.join("bsc"),
            bsc_hash: blake3::hash(b"test-bsc"),
            runtime_path: root.to_path_buf(),
        };
        BuildCommandState::new(
            root.to_path_buf(),
            context,
            packages,
            compiler,
            None,
            None,
            SourceMapCommand::Watch,
        )
    }

    #[test]
    fn only_folder_events_that_change_the_sources_ask_for_a_scan() {
        let temp = tempfile::TempDir::new().unwrap();
        let root = temp.path().canonicalize().unwrap();
        for folder in ["src/used/deep", "src/listed", "flat", "elsewhere"] {
            std::fs::create_dir_all(root.join(folder)).unwrap();
        }
        for file in [
            "src/used/deep/A.res",
            "src/listed/B.res",
            "flat/C.res",
            "elsewhere/D.res",
        ] {
            std::fs::write(root.join(file), "let x = 1\n").unwrap();
        }
        // `src/listed` is inside `src`, and `flat` is not recursive.
        std::fs::write(
            root.join("rescript.json"),
            r#"{"name":"folders","sources":[{"dir":"./src","subdirs":true},"src/listed","flat"]}"#,
        )
        .unwrap();
        let state = scanned_build_state(&root);
        let folders = SourceFolders::of(&state, false);
        let changed = |kind, path: &str| {
            let checks = folders.to_check(&state, folder_event(kind), &root.join(path));
            sources_changed(&state, &None, checks)
        };
        let made = EventKind::Create(CreateKind::Folder);
        let removed = EventKind::Remove(RemoveKind::Folder);
        let renamed = EventKind::Modify(ModifyKind::Name(notify::event::RenameMode::Any));

        // Everything is as it was scanned: an event that arrives late.
        for path in ["src", "src/used", "src/used/deep", "src/listed", "flat"] {
            assert!(!changed(made, path) && !changed(renamed, path), "{path}");
        }

        // Without sources: an empty folder, and one of generated files.
        std::fs::create_dir_all(root.join("src/out/js")).unwrap();
        std::fs::write(root.join("src/out/js/A.mjs"), "").unwrap();
        assert!(!changed(made, "src/out"));
        // Nothing below a source folder that is not recursive is a source,
        // nor is a folder of installed packages or outside every source folder.
        for folder in ["flat/below", "src/node_modules/x"] {
            std::fs::create_dir_all(root.join(folder)).unwrap();
            std::fs::write(root.join(folder).join("E.res"), "let x = 1\n").unwrap();
            assert!(
                !changed(made, folder) && !changed(renamed, folder),
                "{folder}"
            );
        }
        assert!(!changed(made, "src/node_modules"));
        assert!(!changed(renamed, "elsewhere"));
        std::fs::remove_file(root.join("src/node_modules/x/E.res")).unwrap();

        // Filled before anyone watched it.
        std::fs::create_dir_all(root.join("src/new/deep")).unwrap();
        std::fs::write(root.join("src/new/deep/N.res"), "let x = 1\n").unwrap();
        assert!(changed(made, "src/new") && changed(made, "src/new/deep"));
        std::fs::remove_file(root.join("src/new/deep/N.res")).unwrap();

        // Of several folders each is compared, and the filter is that of the scan.
        std::fs::create_dir_all(root.join("src/a-empty")).unwrap();
        std::fs::create_dir_all(root.join("src/b-filled")).unwrap();
        std::fs::write(root.join("src/b-filled/F.res"), "let x = 1\n").unwrap();
        let both = || {
            ["src/a-empty", "src/b-filled"]
                .iter()
                .flat_map(|path| folders.to_check(&state, folder_event(made), &root.join(path)))
                .collect::<Vec<_>>()
        };
        assert_eq!(both().len(), 2);
        assert!(sources_changed(&state, &None, both()));
        let only_a = Some(regex::Regex::new("^A").unwrap());
        assert!(!sources_changed(&state, &only_a, both()));
        std::fs::remove_file(root.join("src/b-filled/F.res")).unwrap();

        // Another folder at the same path, with files of the same names.
        let used = root.join("src/used/deep/A.res");
        let scanned = used.metadata().unwrap().modified().unwrap();
        let set_modified = |time| {
            let file = std::fs::File::options().write(true).open(&used).unwrap();
            file.set_modified(time).unwrap();
        };
        set_modified(scanned + std::time::Duration::from_secs(1));
        assert!(changed(renamed, "src/used"));
        set_modified(scanned);
        assert!(!changed(renamed, "src/used"));

        // Moved away: the path cannot say that it was a folder.
        std::fs::rename(root.join("src/used"), root.join("elsewhere/used")).unwrap();
        assert!(changed(renamed, "src/used") && changed(removed, "src/used"));
        assert!(!changed(renamed, "src/never-there"));
        std::fs::rename(root.join("src/listed"), root.join("elsewhere/listed")).unwrap();
        assert!(changed(removed, "src/listed"));

        std::fs::rename(root.join("flat"), root.join("elsewhere/flat")).unwrap();
        assert!(changed(removed, "flat") && changed(renamed, "flat"));
    }

    /// The outputs of our own builds, and dev sources with `--prod`, are no
    /// sources of a watched build.
    #[test]
    fn folders_that_are_not_scanned_ask_for_no_build() {
        let temp = tempfile::TempDir::new().unwrap();
        let root = temp.path().canonicalize().unwrap();
        for folder in ["lib/bs/old", "own/dev"] {
            std::fs::create_dir_all(root.join(folder)).unwrap();
            std::fs::write(root.join(folder).join("A.res"), "let x = 1\n").unwrap();
        }
        let made = folder_event(EventKind::Create(CreateKind::Folder));
        let checks = |config: &str, prod, path: &str| {
            std::fs::write(root.join("rescript.json"), config).unwrap();
            let state = scanned_build_state(&root);
            SourceFolders::of(&state, prod)
                .to_check(&state, made, &root.join(path))
                .len()
        };
        let whole = r#"{"name":"p","sources":{"dir":".","subdirs":true}}"#;
        assert_eq!(checks(whole, false, "lib/bs"), 0);
        assert_eq!(checks(whole, false, "own"), 1);
        let dev = r#"{"name":"p","sources":{"dir":"own","subdirs":true,"type":"dev"}}"#;
        assert_eq!(checks(dev, true, "own/dev"), 0);
        assert_eq!(checks(dev, false, "own/dev"), 1);
    }

    /// The folders on the way to a source folder are watched, not recursively,
    /// as far as they are there, and a file in one of them is no source.
    #[test]
    fn folders_above_a_source_folder_are_watched_for_their_folders() {
        let temp = tempfile::TempDir::new().unwrap();
        let root = temp.path().canonicalize().unwrap();
        std::fs::create_dir_all(root.join("a/b/src/deep")).unwrap();
        std::fs::create_dir_all(root.join("lib2/x/src")).unwrap();
        std::fs::write(
            root.join("rescript.json"),
            r#"{"name":"above","sources":["./a/b/src",{"dir":"lib2","subdirs":true},"lib2/x/src"]}"#,
        )
        .unwrap();
        let state = scanned_build_state(&root);
        let mode_of = |path: &str| {
            compute_watch_paths(&state, &root)
                .into_iter()
                .find(|(watched, _)| *watched == root.join(path))
                .map(|(_, mode)| mode)
        };
        for flat in ["a", "a/b", "a/b/src"] {
            assert_eq!(mode_of(flat), Some(RecursiveMode::NonRecursive), "{flat}");
        }
        // A second registration would take the recursion of `lib2` from `lib2/x`.
        assert_eq!(mode_of("lib2"), Some(RecursiveMode::Recursive));
        assert_eq!(mode_of("lib2/x"), None);

        let folders = SourceFolders::of(&state, false);
        assert!(folders.is_above_sources(&root.join("a/A.res")));
        assert!(folders.is_above_sources(&root.join("a/b/A.res")));
        assert!(!folders.is_above_sources(&root.join("a/b/src/A.res")));
        // Also a source folder itself.
        assert!(!folders.is_above_sources(&root.join("lib2/A.res")));
        assert!(!folders.is_above_sources(&root.join("lib2/x/A.res")));

        // Each folder on the way, gone or back, is about the source folder.
        let renamed = EventKind::Modify(ModifyKind::Name(notify::event::RenameMode::Any));
        std::fs::rename(root.join("a/b"), root.join("b")).unwrap();
        for path in ["a", "a/b", "a/b/src"] {
            let checks = folders.to_check(&state, folder_event(renamed), &root.join(path));
            assert_eq!(checks.len(), 1, "{path}");
        }
        assert_eq!(mode_of("a"), Some(RecursiveMode::NonRecursive));
        assert_eq!((mode_of("a/b"), mode_of("a/b/src")), (None, None));
        assert!(
            folders
                .to_check(&state, folder_event(renamed), &root.join("a/other"))
                .is_empty()
        );
    }

    #[test]
    fn events_of_file_contents_are_not_about_folders() {
        use notify::event::{AccessKind, DataChange, MetadataKind};
        for kind in [
            EventKind::Create(CreateKind::File),
            EventKind::Modify(ModifyKind::Data(DataChange::Any)),
            EventKind::Modify(ModifyKind::Any),
            EventKind::Modify(ModifyKind::Metadata(MetadataKind::Any)),
            EventKind::Access(AccessKind::Any),
        ] {
            assert_eq!(folder_event(kind), FolderEvent::No, "{kind:?}");
        }
    }

    fn test_build_state(module_name: &str, module: Module) -> BuildCommandState {
        let root = "/tmp/rewatch-warning-carry-forward";
        let package = test_package("test-package", root);
        let mut packages = AHashMap::new();
        packages.insert(package.name.clone(), package);

        let compiler = CompilerInfo {
            bsc_path: PathBuf::from("/tmp/bsc"),
            bsc_hash: blake3::hash(b"test-bsc"),
            runtime_path: PathBuf::from("/tmp/runtime"),
        };

        let mut build_state = BuildCommandState::new(
            PathBuf::from(root),
            test_project_context(root),
            packages,
            compiler,
            None,
            None,
            SourceMapCommand::Watch,
        );
        build_state.insert_module(module_name, module);
        build_state
    }

    fn test_module(
        implementation_path: &str,
        implementation_warning: Option<&str>,
        interface_path: Option<&str>,
        interface_warning: Option<&str>,
    ) -> Module {
        let implementation_compile_state = if implementation_warning.is_some() {
            CompileState::Warning
        } else {
            CompileState::Success
        };
        let interface_compile_state = if interface_warning.is_some() {
            CompileState::Warning
        } else {
            CompileState::Success
        };

        Module {
            source_type: SourceType::SourceFile(SourceFile {
                gentype_annotations: [None; 2],
                implementation: Implementation {
                    path: PathBuf::from(implementation_path),
                    parse_state: ParseState::Success,
                    compile_state: implementation_compile_state,
                    last_modified: SystemTime::UNIX_EPOCH,
                    parse_dirty: false,
                    compile_warnings: implementation_warning.map(str::to_string),
                },
                interface: interface_path.map(|interface_path| Interface {
                    path: PathBuf::from(interface_path),
                    parse_state: ParseState::Success,
                    compile_state: interface_compile_state,
                    last_modified: SystemTime::UNIX_EPOCH,
                    parse_dirty: false,
                    compile_warnings: interface_warning.map(str::to_string),
                }),
            }),
            deps: AHashSet::new(),
            dependents: AHashSet::new(),
            package_name: "test-package".to_string(),
            compile_dirty: false,
            deps_dirty: false,
            is_type_dev: false,
        }
    }

    #[test]
    fn an_event_finding_the_time_the_build_read_is_not_an_edit() {
        let read = std::time::UNIX_EPOCH + Duration::new(1_700_000_000, 123_456_789);
        assert!(read_by_build(read, read));
        assert!(!read_by_build(read + Duration::from_nanos(1), read));
        // Whole seconds may hide an edit made in the same second.
        let whole = std::time::UNIX_EPOCH + Duration::from_secs(1_700_000_000);
        assert!(!read_by_build(whole, whole));
    }

    #[test]
    fn repeated_content_events_are_recognized() {
        let temp = tempfile::TempDir::new().unwrap();
        let file = temp.path().join("A.res");
        std::fs::write(&file, "let a = 1\n").unwrap();
        let mut reported = ReportedContents::default();
        assert!(!reported.repeated(&file), "a file's first event is a change");
        assert!(reported.repeated(&file), "the same write reported again");
        std::fs::write(&file, "let a = 2\n").unwrap();
        assert!(!reported.repeated(&file), "new contents");
        // Same bytes with another modification time: a save to rebuild.
        let file_handle = std::fs::File::options().write(true).open(&file).unwrap();
        file_handle
            .set_modified(std::time::SystemTime::UNIX_EPOCH + Duration::from_secs(1))
            .unwrap();
        assert!(!reported.repeated(&file), "touched");
        std::fs::remove_file(&file).unwrap();
        assert!(!reported.repeated(&file), "an unreadable file is never a repeat");
        std::fs::write(&file, "let a = 2\n").unwrap();
        assert!(!reported.repeated(&file), "recreated");
    }

    #[test]
    fn artifact_directories_are_build_paths() {
        for path in [
            "/project/lib/rescript/A.res",
            "/project/lib/bs/src/A.res",
            "/project/lib/ocaml/A.res",
        ] {
            assert!(is_in_build_path(Path::new(path)), "{path} is in a build path");
        }
        for path in [
            "/project/src/A.res",
            "/project/lib/es6/src/A.res",
            "/project/rescript/A.res",
        ] {
            assert!(!is_in_build_path(Path::new(path)), "{path} is a source path");
        }
    }

    #[test]
    fn source_edits_retry_failed_initialization() {
        for kind in [
            EventKind::Modify(ModifyKind::Data(notify::event::DataChange::Content)),
            EventKind::Modify(ModifyKind::Any),
        ] {
            assert_eq!(
                compile_type_for_source_event(kind, false),
                CompileType::Incremental
            );
            assert_eq!(compile_type_for_source_event(kind, true), CompileType::Full);
        }

        let metadata = EventKind::Modify(ModifyKind::Metadata(notify::event::MetadataKind::Any));
        assert_eq!(compile_type_for_source_event(metadata, true), CompileType::None);
    }

    #[test]
    fn watches_new_dependency_after_config_read_fails() {
        let temp = tempfile::TempDir::new().unwrap();
        let root = temp.path().canonicalize().unwrap().to_stripped_verbatim_path();
        let dependency = root.join("node_modules/parent/node_modules/new-dependency");
        std::fs::create_dir_all(&dependency).unwrap();
        std::fs::write(
            root.join("rescript.json"),
            r#"{"name":"root","dependencies":["parent"]}"#,
        )
        .unwrap();
        std::fs::write(
            root.join("node_modules/parent/rescript.json"),
            r#"{"name":"parent","dependencies":["new-dependency"]}"#,
        )
        .unwrap();
        std::fs::write(dependency.join("rescript.json"), r#"{"name":"#).unwrap();

        let context = ProjectContext::new(&root).unwrap();
        let error = build::packages::make(&None, &context, false, false, None)
            .unwrap_err()
            .context("Could not initialize build");
        assert!(format!("{error:#}").contains("Failed to parse rescript.json"));

        let mut current = vec![RegisteredWatch {
            path: root.clone(),
            mode: RecursiveMode::NonRecursive,
            identity: dir_identity(&root),
        }];
        let paths = watch_paths_after_initialization_error(&current, &error);
        assert_eq!(paths.len(), 2);
        assert!(paths.contains(&(root, RecursiveMode::NonRecursive)));
        assert!(paths.contains(&(dependency.clone(), RecursiveMode::NonRecursive)));

        // A config error in an already watched source directory must retain its recursive mode.
        current.push(RegisteredWatch {
            path: dependency.clone(),
            mode: RecursiveMode::Recursive,
            identity: dir_identity(&dependency),
        });
        let paths = watch_paths_after_initialization_error(&current, &error);
        assert_eq!(paths.len(), 2);
        assert!(paths.contains(&(dependency.clone(), RecursiveMode::Recursive)));

        std::fs::write(dependency.join("rescript.json"), r#"{"name":"new-dependency"}"#).unwrap();
        let recovered = build::packages::make(&None, &context, false, false, None).unwrap();
        assert!(recovered.contains_key("new-dependency"));
    }

    #[test]
    fn clears_screen_only_for_interactive_rebuilds() {
        assert!(should_clear_screen(true, true, false));
        assert!(!should_clear_screen(true, true, true));
        assert!(!should_clear_screen(true, false, false));
        assert!(!should_clear_screen(false, true, false));
    }

    #[test]
    fn carries_forward_implementation_warnings_for_matching_module_paths() {
        let previous = test_build_state(
            "ModuleA",
            test_module("src/ModuleA.res", Some("warning: impl"), None, None),
        );
        let mut next = test_build_state("ModuleA", test_module("src/ModuleA.res", None, None, None));

        carry_forward_compile_state(&previous, &mut next);

        let module = next.get_module("ModuleA").expect("module should exist");
        let SourceType::SourceFile(source_file) = &module.source_type else {
            panic!("expected source file module");
        };

        assert_eq!(
            source_file.implementation.compile_warnings.as_deref(),
            Some("warning: impl")
        );
        assert_eq!(source_file.implementation.compile_state, CompileState::Warning);
    }

    #[test]
    fn does_not_carry_forward_warnings_when_module_paths_change() {
        let previous = test_build_state(
            "ModuleA",
            test_module("src/ModuleA.res", Some("warning: impl"), None, None),
        );
        let mut next = test_build_state("ModuleA", test_module("src/ModuleARenamed.res", None, None, None));

        carry_forward_compile_state(&previous, &mut next);

        let module = next.get_module("ModuleA").expect("module should exist");
        let SourceType::SourceFile(source_file) = &module.source_type else {
            panic!("expected source file module");
        };

        assert_eq!(source_file.implementation.compile_warnings, None);
        assert_eq!(source_file.implementation.compile_state, CompileState::Success);
    }

    #[test]
    fn carries_forward_interface_warnings_for_matching_interface_paths() {
        let previous = test_build_state(
            "ModuleA",
            test_module(
                "src/ModuleA.res",
                None,
                Some("src/ModuleA.resi"),
                Some("warning: interface"),
            ),
        );
        let mut next = test_build_state(
            "ModuleA",
            test_module("src/ModuleA.res", None, Some("src/ModuleA.resi"), None),
        );

        carry_forward_compile_state(&previous, &mut next);

        let module = next.get_module("ModuleA").expect("module should exist");
        let SourceType::SourceFile(source_file) = &module.source_type else {
            panic!("expected source file module");
        };
        let interface = source_file.interface.as_ref().expect("interface should exist");

        assert_eq!(interface.compile_warnings.as_deref(), Some("warning: interface"));
        assert_eq!(interface.compile_state, CompileState::Warning);
    }

    #[test]
    fn carries_forward_blocked_dirtiness_only_for_matching_sources() {
        let mut previous = test_build_state("ModuleA", test_module("src/ModuleA.res", None, None, None));
        previous
            .build_state
            .modules
            .get_mut("ModuleA")
            .unwrap()
            .compile_dirty = true;

        let mut same_source = test_build_state("ModuleA", test_module("src/ModuleA.res", None, None, None));
        carry_forward_compile_state(&previous, &mut same_source);
        assert!(same_source.get_module("ModuleA").unwrap().compile_dirty);

        let mut different_source =
            test_build_state("ModuleA", test_module("src/Other.res", None, None, None));
        carry_forward_compile_state(&previous, &mut different_source);
        assert!(!different_source.get_module("ModuleA").unwrap().compile_dirty);
    }

    #[cfg(unix)]
    #[test]
    fn registered_watch_is_invalid_after_directory_is_replaced() {
        let temp_dir = tempfile::TempDir::new().expect("temp dir should be created");
        let dir = temp_dir.path().join("src");
        std::fs::create_dir(&dir).expect("dir should be created");

        let watch = RegisteredWatch {
            path: dir.clone(),
            mode: RecursiveMode::Recursive,
            identity: dir_identity(&dir),
        };
        assert!(watch.is_still_valid_for(&dir, RecursiveMode::Recursive));
        assert!(!watch.is_still_valid_for(&dir, RecursiveMode::NonRecursive));

        // Move the old directory away instead of deleting it, so that its inode stays in use and
        // cannot be reused for the new directory.
        std::fs::rename(&dir, temp_dir.path().join("src-old")).expect("dir should be renamed");
        std::fs::create_dir(&dir).expect("dir should be recreated");
        assert!(!watch.is_still_valid_for(&dir, RecursiveMode::Recursive));
    }
}
