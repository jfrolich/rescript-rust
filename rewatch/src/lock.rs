use fs2::FileExt;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::fs::{File, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process;
use std::time::{Duration, Instant, SystemTime};

/* Locking uses an fs2 advisory exclusive lock on a separate `.<kind>.lock.guard` file, which
 * is never deleted. The `<kind>.lock` file next to it only records the PID of the holder: it is
 * informational, and the watcher removes it on shutdown as a signal. Because the kernel releases
 * the advisory lock when the holding process exits, stale markers never block a new process. */

pub enum Error {
    Locked(u32),
    /// Another project builds a package both use.
    PackageLocked {
        package: String,
        pid: u32,
    },
    /// The build that holds the lock waits for the js-post-build command this
    /// build was started from: both would wait for ever.
    HeldAbove {
        package: Option<String>,
        pid: u32,
    },
    /// The process may not open one more file.
    TooManyFiles {
        package: String,
        packages: usize,
    },
    WritingLockfile(std::io::Error),
    ProjectFolderMissing(std::path::PathBuf),
    /// The caller of [`BuildLock::wait`] no longer wants the lock.
    Stopped,
}

impl std::error::Error for Error {}

impl std::fmt::Debug for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        std::fmt::Display::fmt(self, f)
    }
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        let msg = match self {
            Error::Locked(pid) => {
                format!("A ReScript build is already running. The process ID (PID) is {pid}")
            }
            Error::PackageLocked { package, pid } => format!(
                "Another ReScript build is building package '{package}'. The process ID (PID) is {pid}"
            ),
            Error::HeldAbove { package, pid } => {
                let what = match package {
                    Some(package) => format!("package '{package}'"),
                    None => "this project".to_string(),
                };
                format!(
                    "Process {pid} is building {what} and waits for its js-post-build command, which started this build. \
                     A js-post-build command cannot build a project that uses a package being built. \
                     Start this build with --after-build instead, which runs when the other build is done."
                )
            }
            Error::TooManyFiles { package, packages } => format!(
                "Could not lock package '{package}': this process has reached its limit of open files{}. \
                 A build holds one file open for each of its {packages} packages. Raise the limit, for example with `ulimit -n {}`.",
                file_limit().map_or_else(String::new, |limit| format!(", {limit}")),
                files_for(*packages)
            ),
            Error::WritingLockfile(e) => format!("Could not write lockfile: \n {e}"),
            // Most often a mistyped command, which reads as a folder.
            Error::ProjectFolderMissing(path) => format!(
                "Project folder '{}' does not exist. Run 'rescript --help' for the available commands.",
                path.to_string_lossy()
            ),
            Error::Stopped => "Stopped while waiting for another build".to_string(),
        };
        write!(f, "{msg}")
    }
}

/// A lock this process holds until the guard is dropped: the kernel's lock
/// belongs to the open file. The PID marker alone keeps nobody out.
#[must_use = "dropping the guard releases the lock"]
pub struct LockGuard {
    pub pid: u32,
    location: PathBuf,
    /// Whether the PID marker is a file of its own, removed with the lock.
    own_marker: bool,
    _file: File,
}

impl LockGuard {
    /// Say that this process still makes progress, though it holds the lock for
    /// long. A failure only lets others give up earlier.
    fn renew(&self) {
        let _ = fs::write(&self.location, self.pid.to_string());
    }
}

impl Drop for LockGuard {
    /// Remove the PID marker; the file, dropped after this, releases the lock.
    fn drop(&mut self) {
        if self.own_marker && holder(&self.location) == Some(self.pid) {
            let _ = fs::remove_file(&self.location);
        }
    }
}

#[derive(Clone, Copy)]
pub enum LockKind {
    Watch,
    Build,
    /// Of one package, for a build of any project that uses it.
    Package,
}

impl LockKind {
    pub fn file_name(&self) -> &'static str {
        match self {
            LockKind::Watch => "watch.lock",
            LockKind::Build => "build.lock",
            LockKind::Package => "package.lock",
        }
    }
}

impl LockKind {
    /// Whether the process id stands in a file of its own. Not for a package: a
    /// build takes the lock of each, and making and removing a file costs more
    /// than all else about a lock. Its id stays in the guard after the release,
    /// which nobody reads while the lock is free. Windows lets nobody read a
    /// locked file, so there every lock has the file.
    fn has_own_marker(&self) -> bool {
        cfg!(windows) || !matches!(self, LockKind::Package)
    }
}

/// Where a project's locks live: its artifact directory, `lib/rescript`
/// (as rewatch-ocaml's `Build_lock`).
pub fn lock_dir(project_folder: &Path) -> std::path::PathBuf {
    crate::build::packages::get_build_path(project_folder)
}

/// Whether `name` in an artifact directory belongs to a lock, which a clean
/// keeps: a lock's PID marker, its guard, or another build system's takeover
/// marker and candidates (rewatch-ocaml's `Build_artifacts.is_lock_file`).
pub fn is_lock_file(name: &str) -> bool {
    [LockKind::Build, LockKind::Watch, LockKind::Package]
        .iter()
        .any(|kind| {
            let lock = kind.file_name();
            name == lock
                || name.strip_suffix(".takeover") == Some(lock)
                || name
                    .strip_prefix('.')
                    .and_then(|name| name.strip_suffix(".guard"))
                    == Some(lock)
        })
        || name.starts_with(".build-lock-")
        || name.starts_with(".watch-lock-")
}

/// The open files a build of so many packages may need: a lock for each, and
/// what it reads and writes meanwhile, a few files for each thread.
fn files_for(packages: usize) -> usize {
    packages + 512
}

/// The number of files this process may have open, `None` without a limit.
#[cfg(unix)]
fn file_limit() -> Option<u64> {
    rustix::process::getrlimit(rustix::process::Resource::Nofile).current
}

#[cfg(not(unix))]
fn file_limit() -> Option<u64> {
    None
}

/// Raise the number of files this process may open to what a build of so many
/// packages needs, as far as the system allows. macOS starts with 256. A limit
/// that is high enough stays: the commands a build runs inherit it.
/// Cost: O(1), at most two system calls.
#[cfg(unix)]
fn allow_files_for(packages: usize) {
    use rustix::process::{Resource, getrlimit, setrlimit};
    let mut limit = getrlimit(Resource::Nofile);
    let needed = files_for(packages) as u64;
    let allowed = limit.maximum.map_or(needed, |maximum| maximum.min(needed));
    if limit.current.is_some_and(|current| current < allowed) {
        limit.current = Some(allowed);
        if let Err(error) = setrlimit(Resource::Nofile, limit) {
            log::debug!("Could not raise the limit of open files to {allowed}: {error}");
        }
    }
}

#[cfg(not(unix))]
fn allow_files_for(_packages: usize) {}

/// Whether `error` says that the process, or the system, has too many files open.
#[cfg(unix)]
fn is_out_of_files(error: &std::io::Error) -> bool {
    matches!(error.raw_os_error(), Some(libc::EMFILE | libc::ENFILE))
}

#[cfg(not(unix))]
fn is_out_of_files(_error: &std::io::Error) -> bool {
    false
}

/// The environment variable in which a js-post-build command gets the process
/// ids of the builds that wait for it, separated by commas: the build that runs
/// it, and those that wait for that one.
pub const WAITING_BUILDS: &str = "RESCRIPT_WAITING_BUILDS";

/// The builds that wait for this process.
fn builds_above() -> Vec<u32> {
    let pids = std::env::var(WAITING_BUILDS).unwrap_or_default();
    pids.split(',').filter_map(|pid| pid.parse().ok()).collect()
}

/// The value of [`WAITING_BUILDS`] for a js-post-build command of this process.
pub fn waiting_builds() -> String {
    let mut pids = builds_above();
    pids.push(process::id());
    pids.iter()
        .map(u32::to_string)
        .collect::<Vec<_>>()
        .join(",")
}

/// How long a build waits behind one that does not move.
const LIMIT: Duration = Duration::from_secs(60);

/// The process the PID marker at `location` names.
fn holder(location: &Path) -> Option<u32> {
    fs::read_to_string(location).ok()?.trim().parse().ok()
}

/// What the PID marker of a lock says: the process, and when it wrote that.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Marker {
    pid: u32,
    written: Option<SystemTime>,
}

impl Marker {
    fn read(location: &Path) -> Option<Self> {
        Some(Marker {
            pid: holder(location)?,
            written: fs::metadata(location).and_then(|file| file.modified()).ok(),
        })
    }
}

/// The longest a wait sleeps before it asks for the lock again. It starts at a
/// millisecond: a build that has nothing to compile takes only a few.
const LONGEST_PAUSE: Duration = Duration::from_millis(16);

/// How often a build that waits for a package writes the marker of its project's
/// lock again (see [`Wait`]).
const RENEWAL: Duration = Duration::from_secs(1);

/// How long a wait has seen one and the same marker. The limit is there for a
/// holder that hangs, so it starts again when another build has the lock, and
/// when the holder writes its marker again: it waits for a package itself.
struct Wait {
    marker: Option<Marker>,
    since: Instant,
    /// Whether a wait that goes on has said that the limit is over.
    reported: bool,
}

impl Wait {
    fn new(marker: Option<Marker>, since: Instant) -> Self {
        Wait {
            marker,
            since,
            reported: false,
        }
    }

    fn holder(&self) -> Option<u32> {
        self.marker.map(|marker| marker.pid)
    }

    /// Whether the holder has kept the lock for the whole `limit` at `now`. The
    /// marker is missing for a moment when a holder releases the lock.
    fn is_over(&mut self, marker: Option<Marker>, now: Instant, limit: Duration) -> bool {
        if marker.is_some() && marker != self.marker {
            *self = Wait::new(marker, now);
        }
        now.duration_since(self.since) >= limit
    }
}

/// What a wait does when one build has held the lock for the whole limit.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum AtLimit {
    GiveUp,
    /// Say so once and go on, as a watcher that is running does.
    GoOn,
}

/// When a build stops waiting for a lock.
struct Patience<'a> {
    /// The builds that wait for this process. It never waits for one of them. A
    /// process id counts only when it holds the lock asked for, so a program
    /// that a command left running can build whatever is free.
    above: Vec<u32>,
    stopped: &'a dyn Fn() -> bool,
    limit: Duration,
    at_limit: AtLimit,
}

/// The files of a lock, open and not locked.
struct LockFile {
    guard: File,
    /// The file with the process id of the holder.
    location: PathBuf,
    own_marker: bool,
}

enum Attempt {
    Taken(LockGuard),
    /// Another process holds the lock.
    Held(LockFile),
}

impl LockFile {
    /// Cost: one file system call, more in a folder without artifacts.
    fn open(kind: LockKind, folder: &Path) -> std::io::Result<Self> {
        let lib_dir = lock_dir(folder);
        // Keep the advisory-lock inode separate from the PID marker. Watch shutdown
        // removes the marker as a signal, so locking that removable file would let a
        // second process create and lock a different inode while the first still ran.
        let path = lib_dir.join(format!(".{}.guard", kind.file_name()));
        let open = || {
            OpenOptions::new()
                .read(true)
                .write(true)
                .create(true)
                .truncate(false)
                .open(&path)
        };
        let guard = match open() {
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                fs::create_dir_all(&lib_dir)?;
                open()?
            }
            opened => opened?,
        };
        let own_marker = kind.has_own_marker();
        Ok(LockFile {
            guard,
            location: if own_marker {
                lib_dir.join(kind.file_name())
            } else {
                path
            },
            own_marker,
        })
    }

    /// Take the lock if it is free. Cost: two file system calls.
    fn try_take(self) -> std::io::Result<Attempt> {
        match self.guard.try_lock_exclusive() {
            Ok(()) => {}
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => return Ok(Attempt::Held(self)),
            Err(e) => return Err(e),
        }
        // The exclusive lock itself is kernel state on the open file;
        // the PID is informational, so it is not synced.
        let pid = process::id();
        if self.own_marker {
            fs::write(&self.location, pid.to_string())?;
        } else {
            // One write over the id of the last holder, which is never longer.
            (&self.guard).write_all(format!("{pid:<10}").as_bytes())?;
        }
        Ok(Attempt::Taken(LockGuard {
            pid,
            location: self.location,
            own_marker: self.own_marker,
            _file: self.guard,
        }))
    }

    /// Wait for the lock another process holds. `package` is the name of the
    /// package whose lock it is, for the messages. `queued` is called every
    /// [`RENEWAL`] until the limit is over.
    fn wait(
        mut self,
        package: Option<&str>,
        patience: &Patience,
        queued: impl Fn(),
    ) -> Result<LockGuard, Error> {
        let mut wait: Option<Wait> = None;
        let mut renewed = Instant::now();
        let mut pause = Duration::from_millis(1);
        loop {
            let marker = Marker::read(&self.location);
            let holder = marker.map(|marker| marker.pid);
            if (patience.stopped)() {
                return Err(Error::Stopped);
            }
            if let Some(pid) = holder.filter(|pid| patience.above.contains(pid)) {
                return Err(Error::HeldAbove {
                    package: package.map(str::to_string),
                    pid,
                });
            }
            let now = Instant::now();
            let wait = wait.get_or_insert_with(|| {
                let what = match package {
                    Some(package) => format!("the build of package '{package}' by another project"),
                    None => "other build".to_string(),
                };
                let who = holder.map_or_else(String::new, |pid| format!(" (process ID {pid})"));
                println!("Waiting for {what} to finish...{who}");
                Wait::new(marker, now)
            });
            if !wait.is_over(marker, now, patience.limit) {
                if now.duration_since(renewed) >= RENEWAL {
                    queued();
                    renewed = now;
                }
            } else if !wait.reported {
                let error = locked(package, wait.holder());
                if patience.at_limit == AtLimit::GiveUp {
                    return Err(error);
                }
                eprintln!(
                    "{error}. Still waiting after {} seconds",
                    patience.limit.as_secs()
                );
                wait.reported = true;
            }
            std::thread::sleep(pause);
            pause = (2 * pause).min(LONGEST_PAUSE);
            match self.try_take().map_err(Error::WritingLockfile)? {
                Attempt::Taken(guard) => return Ok(guard),
                Attempt::Held(file) => self = file,
            }
        }
    }
}

fn locked(package: Option<&str>, pid: Option<u32>) -> Error {
    let pid = pid.unwrap_or(0);
    match package {
        Some(package) => Error::PackageLocked {
            package: package.to_string(),
            pid,
        },
        None => Error::Locked(pid),
    }
}

/// The watch lock of the project in `folder`; nobody waits for that one.
fn get_watch_lock(folder: &str) -> Result<LockGuard, Error> {
    let folder = Path::new(folder);
    if !folder.exists() {
        return Err(Error::ProjectFolderMissing(folder.to_path_buf()));
    }
    let attempt = LockFile::open(LockKind::Watch, folder).and_then(LockFile::try_take);
    match attempt.map_err(Error::WritingLockfile)? {
        Attempt::Taken(guard) => Ok(guard),
        Attempt::Held(file) => Err(locked(None, holder(&file.location))),
    }
}

/// Report `error` and exit; `locked` words the error for a lock another
/// process holds.
fn exit_with(error: Error, locked: impl FnOnce(u32) -> String) -> ! {
    match error {
        Error::Locked(pid) => eprintln!("{}", locked(pid)),
        Error::ProjectFolderMissing(_) => eprintln!("{error}"),
        _ => eprintln!("Could not start ReScript build: {error}"),
    }
    std::process::exit(1);
}

pub fn get_watch_lock_or_exit(folder: &str) -> LockGuard {
    match get_watch_lock(folder) {
        Err(error) => exit_with(error, |pid| {
            format!("Could not start ReScript build: {}", Error::Locked(pid))
        }),
        Ok(guard) => guard,
    }
}

/// The watch lock of `folder` for `rescript clean`, which a watcher holds
/// while it runs: a watcher of the project would keep reading the artifacts
/// the clean removes (rewatch-ocaml's `Clean.run`).
pub fn get_clean_lock_or_exit(folder: &str) -> LockGuard {
    match get_watch_lock(folder) {
        Err(error) => exit_with(error, |pid| {
            format!(
                "Could not clean while rescript watch or another clean is running. The process ID (PID) is {pid}"
            )
        }),
        Ok(guard) => guard,
    }
}

/// The locks of a build: that of its project, and one of every package it reads
/// and writes, which builds of other projects may use too. Whoever starts a
/// build or a clean takes them, in one place, and holds them from before the
/// first look at the records, sources and outputs until the last record is
/// written. The functions below take them as a parameter: taking them again
/// would wait for this very process.
///
/// Every process takes its project's lock first. While it waits for that of a
/// package it holds that of no other, so no two wait for each other, and a build
/// that waits holds up nobody but builds of its own project. Nothing waits for a
/// lock inside work of the thread pool, which could be waiting for that work.
#[must_use = "dropping the locks lets another build start"]
pub struct BuildLock<'a> {
    // Dropped in this order: the project's lock last.
    packages: Vec<LockGuard>,
    /// The packages asked for: real path and name. One in a folder that cannot
    /// be written has no guard.
    taken: BTreeMap<PathBuf, String>,
    patience: Patience<'a>,
    root: LockGuard,
}

impl BuildLock<'static> {
    /// The lock of the project in `folder`, without its packages.
    pub fn take(folder: &Path) -> Result<Self, Error> {
        BuildLock::wait(folder, &|| false, AtLimit::GiveUp)
    }
}

impl<'a> BuildLock<'a> {
    /// [`BuildLock::take`], giving up with [`Error::Stopped`] when `stopped`
    /// answers yes while another build holds a lock.
    pub fn wait(
        folder: &Path,
        stopped: &'a dyn Fn() -> bool,
        at_limit: AtLimit,
    ) -> Result<Self, Error> {
        Self::wait_at_most(LIMIT, folder, stopped, at_limit)
    }

    fn wait_at_most(
        limit: Duration,
        folder: &Path,
        stopped: &'a dyn Fn() -> bool,
        at_limit: AtLimit,
    ) -> Result<Self, Error> {
        if !folder.exists() {
            return Err(Error::ProjectFolderMissing(folder.to_path_buf()));
        }
        let patience = Patience {
            above: if crate::helpers::wrong(60) { Vec::new() } else { builds_above() },
            stopped,
            limit,
            at_limit,
        };
        let attempt = LockFile::open(LockKind::Build, folder).and_then(LockFile::try_take);
        let root = match attempt.map_err(Error::WritingLockfile)? {
            Attempt::Taken(guard) => guard,
            Attempt::Held(file) => file.wait(None, &patience, || ())?,
        };
        Ok(BuildLock {
            packages: Vec::new(),
            taken: BTreeMap::new(),
            patience,
            root,
        })
    }

    /// Hold the locks of exactly these packages, named by real path, and say
    /// whether that had to wait for another build. Locks held before are
    /// released first. When another build holds one, all are released, it waits
    /// for that one, and then tries the others again. A package whose folder
    /// cannot be written has no lock: a build that must write there fails on
    /// that, and one that only reads must not. While it waits it renews the
    /// marker of the project's lock, for builds that wait for that.
    /// Cost: O(packages), and again after each wait; nothing when they are held
    /// already.
    pub fn take_packages(&mut self, packages: BTreeMap<PathBuf, String>) -> Result<bool, Error> {
        if self.taken.keys().eq(packages.keys()) {
            return Ok(false);
        }
        self.packages.clear();
        self.taken.clear();
        allow_files_for(packages.len());
        let mut waited = false;
        let mut without_lock: BTreeSet<&Path> = BTreeSet::new();
        let mut held: BTreeMap<&Path, LockGuard> = BTreeMap::new();
        'all: loop {
            for (folder, name) in &packages {
                if held.contains_key(folder.as_path()) || without_lock.contains(folder.as_path()) {
                    continue;
                }
                if crate::helpers::wrong(50) {
                    without_lock.insert(folder);
                    continue;
                }
                match LockFile::open(LockKind::Package, folder).and_then(LockFile::try_take) {
                    Ok(Attempt::Taken(guard)) => {
                        held.insert(folder, guard);
                    }
                    Ok(Attempt::Held(file)) => {
                        if !crate::helpers::wrong(59) {
                            held.clear();
                        }
                        waited = !crate::helpers::wrong(62);
                        held.insert(
                            folder,
                            file.wait(Some(name), &self.patience, || self.root.renew())?,
                        );
                        continue 'all;
                    }
                    Err(error) if is_out_of_files(&error) => {
                        return Err(Error::TooManyFiles {
                            package: name.clone(),
                            packages: packages.len(),
                        });
                    }
                    Err(error) => {
                        use std::io::ErrorKind::{PermissionDenied, ReadOnlyFilesystem};
                        if !matches!(error.kind(), PermissionDenied | ReadOnlyFilesystem) {
                            log::warn!(
                                "Could not lock package {name}: {error}. Do not build another project that uses it now."
                            );
                        }
                        without_lock.insert(folder);
                    }
                }
            }
            break;
        }
        self.packages = held.into_values().collect();
        self.taken = packages;
        Ok(waited)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::sync::Arc;
    use std::thread;
    use std::time::Duration;
    use tempfile::TempDir;

    #[test]
    fn returns_error_when_project_folder_missing() {
        let temp_dir = TempDir::new().expect("temp dir should be created");
        let missing_folder = temp_dir.path().join("missing_project");

        match get_watch_lock(missing_folder.to_str().unwrap()) {
            Err(Error::ProjectFolderMissing(path)) => {
                assert_eq!(path, missing_folder);
            }
            _ => panic!("expected ProjectFolderMissing error"),
        }

        assert!(
            !missing_folder.exists(),
            "missing project folder should not be created"
        );
    }

    #[test]
    fn lock_files_are_recognized() {
        for name in [
            "build.lock",
            "watch.lock",
            ".build.lock.guard",
            ".watch.lock.guard",
            "package.lock",
            ".package.lock.guard",
            "watch.lock.takeover",
            ".build-lock-1234.tmp",
            ".watch-lock-1234.tmp",
        ] {
            assert!(is_lock_file(name), "{name} belongs to a lock");
        }
        for name in [
            ".compiler.log",
            "rescript.sqlite",
            "A.cmi",
            "build.lock.guard",
            "lock",
        ] {
            assert!(!is_lock_file(name), "{name} is no lock file");
        }
    }

    #[test]
    fn creates_lock_when_project_folder_exists() {
        let temp_dir = TempDir::new().expect("temp dir should be created");
        let project_folder = temp_dir.path().join("project");
        fs::create_dir(&project_folder).expect("project folder should be created");

        let _lock =
            get_watch_lock(project_folder.to_str().unwrap()).expect("expected lock to be acquired");

        assert!(
            project_folder.join("lib").join("rescript").exists(),
            "lib/rescript directory should be created"
        );
        assert!(
            project_folder
                .join("lib")
                .join("rescript")
                .join(LockKind::Watch.file_name())
                .exists(),
            "lockfile should be created"
        );
    }

    #[test]
    fn ignores_marker_without_held_guard() {
        let temp_dir = TempDir::new().expect("temp dir should be created");
        let project_folder = temp_dir.path().join("project");
        let lib_dir = lock_dir(&project_folder);
        fs::create_dir_all(&lib_dir).expect("lib directory should be created");
        fs::write(lib_dir.join(LockKind::Watch.file_name()), "1").expect("lockfile should be written");

        match get_watch_lock(project_folder.to_str().unwrap()) {
            Ok(_) => {}
            _ => panic!("expected a PID marker without a held guard to be ignored"),
        }
    }

    #[test]
    fn returns_locked_for_active_watch_lock() {
        let temp_dir = TempDir::new().expect("temp dir should be created");
        let project_folder = temp_dir.path().join("project");
        let lib_dir = lock_dir(&project_folder);
        let current_pid = process::id();

        fs::create_dir_all(&lib_dir).expect("lib directory should be created");
        let first = get_watch_lock(project_folder.to_str().unwrap());
        assert!(matches!(first, Ok(_)));

        match get_watch_lock(project_folder.to_str().unwrap()) {
            Err(Error::Locked(locked_pid)) => assert_eq!(locked_pid, current_pid),
            _ => panic!("expected watch lock to block a second active watcher"),
        }
    }

    #[test]
    fn waits_for_active_build_lock_to_be_removed() {
        let temp_dir = TempDir::new().expect("temp dir should be created");
        let project_folder = temp_dir.path().join("project");
        let lib_dir = lock_dir(&project_folder);
        let build_lock_path = lib_dir.join(LockKind::Build.file_name());
        let current_pid = process::id();

        fs::create_dir_all(&lib_dir).expect("lib directory should be created");
        fs::write(&build_lock_path, current_pid.to_string()).expect("lockfile should be written");
        let active_guard = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(lib_dir.join(".build.lock.guard"))
            .expect("guard file should open");
        active_guard
            .lock_exclusive()
            .expect("active build should hold the advisory lock");

        let remover = thread::spawn(move || {
            thread::sleep(Duration::from_millis(250));
            drop(active_guard);
        });

        let lock =
            BuildLock::take(&project_folder).expect("the build lock should wait for its holder");
        assert_eq!(lock.root.pid, current_pid);

        remover.join().expect("lockfile remover thread should complete");

        assert_eq!(
            fs::read_to_string(build_lock_path).expect("build lock should be rewritten"),
            current_pid.to_string()
        );
    }

    #[test]
    fn concurrent_watch_lock_has_one_winner() {
        let temp_dir = TempDir::new().expect("temp dir should be created");
        let project_folder = temp_dir.path().join("project");
        fs::create_dir(&project_folder).expect("project folder should be created");
        let folder = project_folder.to_string_lossy().into_owned();
        let barrier = Arc::new(std::sync::Barrier::new(3));

        let contenders = (0..2)
            .map(|_| {
                let folder = folder.clone();
                let barrier = barrier.clone();
                thread::spawn(move || {
                    barrier.wait();
                    get_watch_lock(&folder)
                })
            })
            .collect::<Vec<_>>();
        barrier.wait();

        // Join every contender before inspecting the results: a winner's guard
        // must stay alive until the other thread has finished, or a contender
        // that runs late could acquire the lock after the winner released it.
        let results = contenders
            .into_iter()
            .map(|contender| contender.join().unwrap())
            .collect::<Vec<_>>();
        let acquired = results
            .iter()
            .filter(|result| matches!(result, Ok(_)))
            .count();
        assert_eq!(acquired, 1);
    }

    /// Another process that opens the guard file is refused for as long as the
    /// build runs: the marker alone would let it in.
    #[test]
    fn a_build_lock_refuses_a_second_holder_until_it_is_dropped() {
        let project = TempDir::new().unwrap();
        let lib_dir = lock_dir(project.path());
        let lock = BuildLock::take(project.path()).unwrap();
        let second = File::open(lib_dir.join(".build.lock.guard")).unwrap();
        assert!(second.try_lock_exclusive().is_err());
        assert!(matches!(
            BuildLock::wait(project.path(), &|| true, AtLimit::GiveUp),
            Err(Error::Stopped)
        ));

        drop(lock);
        assert!(!lib_dir.join("build.lock").exists());
        second.try_lock_exclusive().unwrap();
    }

    #[test]
    fn a_dropped_guard_leaves_the_marker_of_another_process() {
        let project = TempDir::new().unwrap();
        let marker = lock_dir(project.path()).join("build.lock");
        let lock = BuildLock::take(project.path()).unwrap();
        let other = process::id().wrapping_add(1).to_string();
        fs::write(&marker, &other).unwrap();
        drop(lock);
        assert_eq!(fs::read_to_string(&marker).unwrap(), other);
    }

    #[test]
    fn the_limit_of_a_wait_starts_again_with_another_holder() {
        let start = Instant::now();
        let at = |seconds| start + Duration::from_secs(seconds);
        let marker = |pid, written| {
            let written = Some(SystemTime::UNIX_EPOCH + Duration::from_secs(written));
            Some(Marker { pid, written })
        };
        let mut wait = Wait::new(marker(1, 0), start);
        assert!(!wait.is_over(marker(1, 0), at(LIMIT.as_secs() - 1), LIMIT));
        assert!(!wait.is_over(marker(2, 0), at(LIMIT.as_secs()), LIMIT));
        // No marker for a moment, then the same holder.
        assert!(!wait.is_over(None, at(LIMIT.as_secs() + 1), LIMIT));
        assert!(!wait.is_over(marker(2, 0), at(2 * LIMIT.as_secs() - 1), LIMIT));
        // The same holder, which waits for a package itself.
        assert!(!wait.is_over(marker(2, 9), at(2 * LIMIT.as_secs()), LIMIT));
        assert!(!wait.is_over(marker(2, 9), at(3 * LIMIT.as_secs() - 1), LIMIT));
        assert!(wait.is_over(marker(2, 9), at(3 * LIMIT.as_secs()), LIMIT));
    }

    /// x builds a package; the first build of a waits for it, longer than the
    /// second build of a would wait for a build that hangs.
    #[test]
    fn a_build_behind_one_that_waits_outlasts_the_limit() {
        let dirs: Vec<TempDir> = (0..3).map(|_| TempDir::new().unwrap()).collect();
        let (x, a) = (dirs[0].path(), dirs[1].path());
        let shared = BTreeMap::from([package(dirs[2].path(), "shared")]);
        let mut holder = BuildLock::take(x).unwrap();
        holder.take_packages(shared.clone()).unwrap();
        let limit = 3 * RENEWAL;
        let go_on = || false;
        let (taken, has_taken) = std::sync::mpsc::channel();
        thread::scope(|scope| {
            let first = scope.spawn(move || {
                let mut first = BuildLock::take(a).unwrap();
                taken.send(()).unwrap();
                first.take_packages(shared).unwrap();
            });
            has_taken.recv().unwrap();
            let started = Instant::now();
            let second = scope.spawn(move || {
                let second = BuildLock::wait_at_most(limit, a, &go_on, AtLimit::GiveUp);
                (second.map(drop), started.elapsed())
            });
            thread::sleep(2 * limit);
            // Behind a build that does not move, the limit counts.
            let behind = BuildLock::wait_at_most(limit, x, &go_on, AtLimit::GiveUp);
            assert!(matches!(behind.map(drop), Err(Error::Locked(_))));
            assert!(started.elapsed() >= 3 * limit);
            drop(holder);
            first.join().unwrap();
            let (second, waited) = second.join().unwrap();
            assert!(second.is_ok(), "{second:?}");
            assert!(waited >= 3 * limit);
        });
    }

    /// A build in the queue for a package renews the marker of its project, as
    /// long as the build it waits for is not over the limit itself.
    #[test]
    fn a_build_that_waits_for_a_package_renews_the_marker_of_its_project() {
        let dirs: Vec<TempDir> = (0..3).map(|_| TempDir::new().unwrap()).collect();
        let shared = BTreeMap::from([package(dirs[2].path(), "shared")]);
        let mut holder = BuildLock::take(dirs[0].path()).unwrap();
        holder.take_packages(shared.clone()).unwrap();

        let marker = lock_dir(dirs[1].path()).join("build.lock");
        let written = std::cell::RefCell::new(BTreeSet::new());
        let started = Instant::now();
        let stopped = || {
            let marker = Marker::read(&marker).unwrap();
            assert_eq!(marker.pid, process::id());
            written.borrow_mut().insert(marker.written.unwrap());
            written.borrow().len() == 3 || started.elapsed() > 10 * RENEWAL
        };
        let mut queued = BuildLock::wait(dirs[1].path(), &stopped, AtLimit::GiveUp).unwrap();
        assert!(matches!(queued.take_packages(shared), Err(Error::Stopped)));
        assert_eq!(written.borrow().len(), 3);
    }

    fn package(folder: &Path, name: &str) -> (PathBuf, String) {
        (folder.to_path_buf(), name.to_string())
    }

    #[test]
    fn the_locks_of_packages_keep_another_project_out() {
        let dirs: Vec<TempDir> = (0..4).map(|_| TempDir::new().unwrap()).collect();
        let [a, b, shared, other] = [0, 1, 2, 3].map(|index| dirs[index].path());
        let mut first = BuildLock::take(a).unwrap();
        // The root is a package too: its two locks are different files.
        let packages = BTreeMap::from([package(a, "a"), package(shared, "shared")]);
        assert!(!first.take_packages(packages.clone()).unwrap());
        assert!(!first.take_packages(packages).unwrap());
        assert_eq!(first.packages.len(), 2);

        let mut second = BuildLock::wait(b, &|| true, AtLimit::GiveUp).unwrap();
        assert!(matches!(
            second.take_packages(BTreeMap::from([package(shared, "shared")])),
            Err(Error::Stopped)
        ));

        // Another set lets the ones before go.
        assert!(
            !first
                .take_packages(BTreeMap::from([package(other, "other")]))
                .unwrap()
        );
        assert!(
            !second
                .take_packages(BTreeMap::from([package(shared, "shared")]))
                .unwrap()
        );
        drop(second);
        assert!(!lock_dir(shared).join("package.lock").exists());
        assert!(lock_dir(shared).join(".package.lock.guard").exists());
    }

    /// The process that waits for this one is refused only where it holds a lock.
    #[test]
    fn a_build_does_not_wait_for_one_that_waits_for_it() {
        let dirs: Vec<TempDir> = (0..4).map(|_| TempDir::new().unwrap()).collect();
        let [held, free] = [0, 1].map(|index| dirs[index].path());
        let pid = process::id();
        let other = pid.wrapping_add(1);
        let packages = |folder| BTreeMap::from([package(folder, "package")]);
        let mut holder = BuildLock::take(dirs[2].path()).unwrap();
        holder.take_packages(packages(held)).unwrap();

        let mut below = BuildLock::wait(dirs[3].path(), &|| false, AtLimit::GiveUp).unwrap();
        below.patience.above = vec![other, pid];
        let error = below.take_packages(packages(held)).unwrap_err();
        assert!(
            matches!(&error, Error::HeldAbove { package: Some(package), pid: holder }
            if package == "package" && *holder == pid)
        );
        below.take_packages(packages(free)).unwrap();
        drop(below);
        // Another build above, not the holder: this one waits.
        let mut below = BuildLock::wait(dirs[3].path(), &|| true, AtLimit::GiveUp).unwrap();
        below.patience.above = vec![other];
        assert!(matches!(
            below.take_packages(packages(held)),
            Err(Error::Stopped)
        ));
    }

    /// A build that waits for one package lets others use the rest.
    #[test]
    fn a_build_that_waits_holds_no_package() {
        let dirs: Vec<TempDir> = (0..5).map(|_| TempDir::new().unwrap()).collect();
        let mut shared = [package(dirs[3].path(), "x"), package(dirs[4].path(), "y")];
        shared.sort();
        let [first, last] = shared;
        let mut holder = BuildLock::take(dirs[0].path()).unwrap();
        holder
            .take_packages(BTreeMap::from([last.clone()]))
            .unwrap();
        // Asked in every turn of the wait: is the first package free then?
        let waits = std::cell::Cell::new(false);
        let stopped = || {
            let attempt = LockFile::open(LockKind::Package, &first.0).and_then(LockFile::try_take);
            waits.set(matches!(attempt.unwrap(), Attempt::Taken(_)));
            true
        };
        let mut waiting = BuildLock::wait(dirs[1].path(), &stopped, AtLimit::GiveUp).unwrap();
        let both = BTreeMap::from([first.clone(), last]);
        assert!(matches!(waiting.take_packages(both), Err(Error::Stopped)));
        assert!(waits.get());
    }

    /// Projects that name the same packages in another order do not wait for
    /// each other for ever.
    #[test]
    fn builds_with_the_same_packages_take_turns() {
        let dirs: Vec<TempDir> = (0..5).map(|_| TempDir::new().unwrap()).collect();
        let building = std::sync::atomic::AtomicUsize::new(0);
        thread::scope(|scope| {
            for root in 0..3 {
                let (dirs, building) = (&dirs, &building);
                scope.spawn(move || {
                    for turn in 0..5 {
                        let mut shared =
                            [package(dirs[3].path(), "x"), package(dirs[4].path(), "y")];
                        if (root + turn) % 2 == 0 {
                            shared.reverse();
                        }
                        let mut lock = BuildLock::take(dirs[root].path()).unwrap();
                        lock.take_packages(BTreeMap::from(shared)).unwrap();
                        assert_eq!(
                            building.fetch_add(1, std::sync::atomic::Ordering::SeqCst),
                            0
                        );
                        thread::sleep(Duration::from_millis(1));
                        building.fetch_sub(1, std::sync::atomic::Ordering::SeqCst);
                    }
                });
            }
        });
    }

    #[cfg(unix)]
    #[test]
    fn a_package_that_cannot_be_written_has_no_lock() {
        use std::os::unix::fs::PermissionsExt;
        let root = TempDir::new().unwrap();
        let read_only = TempDir::new().unwrap();
        let mode =
            |mode| fs::set_permissions(read_only.path(), fs::Permissions::from_mode(mode)).unwrap();
        mode(0o555);
        let writable = fs::create_dir(read_only.path().join("probe")).is_ok();
        let mut lock = BuildLock::take(root.path()).unwrap();
        let waited = lock.take_packages(BTreeMap::from([package(read_only.path(), "package")]));
        mode(0o755);
        assert!(!waited.unwrap());
        // The superuser can write everywhere.
        assert_eq!(lock.packages.len(), usize::from(writable));
    }
}
