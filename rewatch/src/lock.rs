use fs2::FileExt;
use std::fs;
use std::fs::{File, OpenOptions};
use std::io::{Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::process;
use std::time::{Duration, Instant};

/* Locking uses an fs2 advisory exclusive lock on a separate `.<kind>.lock.guard` file, which
 * is never deleted. The `<kind>.lock` file next to it only records the PID of the holder: it is
 * informational, and the watcher removes it on shutdown as a signal. Because the kernel releases
 * the advisory lock when the holding process exits, stale markers never block a new process. */

pub enum Error {
    Locked(u32),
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
    _file: File,
}

impl Drop for LockGuard {
    /// Remove the PID marker; the file, dropped after this, releases the lock.
    fn drop(&mut self) {
        if holder(&self.location) == Some(self.pid) {
            let _ = fs::remove_file(&self.location);
        }
    }
}

#[derive(Clone, Copy)]
pub enum LockKind {
    Watch,
    Build,
}

impl LockKind {
    pub fn file_name(&self) -> &'static str {
        match self {
            LockKind::Watch => "watch.lock",
            LockKind::Build => "build.lock",
        }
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
    [LockKind::Build, LockKind::Watch].iter().any(|kind| {
        let lock = kind.file_name();
        name == lock
            || name.strip_suffix(".takeover") == Some(lock)
            || name
                .strip_prefix('.')
                .and_then(|name| name.strip_suffix(".guard"))
                == Some(lock)
    }) || name.starts_with(".build-lock-")
        || name.starts_with(".watch-lock-")
}

const TIMEOUT_SECONDS: u64 = 60;

/// The process the PID marker at `location` names.
fn holder(location: &Path) -> Option<u32> {
    fs::read_to_string(location).ok()?.trim().parse().ok()
}

/// How long a wait has seen one and the same holder. Builds that queue for a
/// lock each start the limit again: it is there for a holder that hangs.
struct Wait {
    holder: Option<u32>,
    since: Instant,
}

impl Wait {
    /// Whether `holder` has kept the lock for the whole limit at `now`. The
    /// marker is missing for a moment when a holder releases the lock.
    fn is_over(&mut self, holder: Option<u32>, now: Instant) -> bool {
        if holder.is_some() && holder != self.holder {
            *self = Wait { holder, since: now };
        }
        now.duration_since(self.since) >= Duration::from_secs(TIMEOUT_SECONDS)
    }
}

fn get(kind: LockKind, folder: &str) -> Result<LockGuard, Error> {
    get_unless(kind, Path::new(folder), &|| false)
}

/// Take the lock, waiting for another holder unless `stopped` answers yes or
/// the lock is a watcher's.
fn get_unless(
    kind: LockKind,
    project_folder: &Path,
    stopped: &dyn Fn() -> bool,
) -> Result<LockGuard, Error> {
    if !project_folder.exists() {
        return Err(Error::ProjectFolderMissing(project_folder.to_path_buf()));
    }

    let lib_dir = lock_dir(project_folder);
    let location = lib_dir.join(kind.file_name());
    let pid = process::id();

    if let Err(e) = fs::create_dir_all(&lib_dir) {
        return Err(Error::WritingLockfile(e));
    }

    // Keep the advisory-lock inode separate from the PID marker. Watch shutdown
    // removes the marker as a signal, so locking that removable file would let a
    // second process create and lock a different inode while the first still ran.
    let guard_path = lib_dir.join(format!(".{}.guard", kind.file_name()));
    let mut guard_file = match OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(&guard_path)
    {
        Ok(file) => file,
        Err(e) => return Err(Error::WritingLockfile(e)),
    };

    let mut wait: Option<Wait> = None;
    loop {
        match guard_file.try_lock_exclusive() {
            Ok(()) => {
                // The exclusive lock itself is kernel state on the open file;
                // the PID written here is informational, so it is not synced
                // (on macOS `sync_data` is a full-device flush).
                if let Err(e) = guard_file.set_len(0).and_then(|()| {
                    guard_file.seek(SeekFrom::Start(0))?;
                    guard_file.write_all(pid.to_string().as_bytes())
                }) {
                    return Err(Error::WritingLockfile(e));
                }
                if let Err(e) = fs::write(&location, pid.to_string()) {
                    return Err(Error::WritingLockfile(e));
                }
                return Ok(LockGuard {
                    pid,
                    location,
                    _file: guard_file,
                });
            }
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                let holder = holder(&location);
                if matches!(kind, LockKind::Watch) {
                    return Err(Error::Locked(holder.unwrap_or(0)));
                }
                if stopped() {
                    return Err(Error::Stopped);
                }
                let now = Instant::now();
                let wait = wait.get_or_insert_with(|| {
                    match holder {
                        Some(pid) => {
                            println!("Waiting for other build to finish... (process ID {pid})")
                        }
                        None => println!("Waiting for other build to finish..."),
                    }
                    Wait { holder, since: now }
                });
                if wait.is_over(holder, now) {
                    return Err(Error::Locked(wait.holder.unwrap_or(0)));
                }
                std::thread::sleep(Duration::from_millis(50));
            }
            Err(e) => return Err(Error::WritingLockfile(e)),
        }
    }
}

/// Report `error` and exit; `locked` words the error for a lock another
/// process holds.
fn exit_with(error: Error, locked: impl FnOnce(u32) -> String) -> ! {
    match error {
        Error::Locked(pid) => eprintln!("{}", locked(pid)),
        Error::ProjectFolderMissing(_) => eprintln!("{error}"),
        Error::WritingLockfile(_) | Error::Stopped => {
            eprintln!("Could not start ReScript build: {error}")
        }
    }
    std::process::exit(1);
}

pub fn get_lock_or_exit(kind: LockKind, folder: &str) -> LockGuard {
    match get(kind, folder) {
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
    match get(LockKind::Watch, folder) {
        Err(error) => exit_with(error, |pid| {
            format!(
                "Could not clean while rescript watch or another clean is running. The process ID (PID) is {pid}"
            )
        }),
        Ok(guard) => guard,
    }
}

/// The build lock of a project. Whoever starts a build or a clean takes it, in
/// one place, and holds it from before the first look at the records and
/// outputs until the last record is written. The functions below take it as a
/// parameter: taking it again would wait for this very process.
#[must_use = "dropping the lock lets another build start"]
pub struct BuildLock {
    _root: LockGuard,
}

impl BuildLock {
    pub fn take(folder: &Path) -> Result<BuildLock, Error> {
        Self::wait(folder, &|| false)
    }

    /// [`BuildLock::take`], giving up with [`Error::Stopped`] when `stopped`
    /// answers yes while another build holds the lock.
    pub fn wait(folder: &Path, stopped: &dyn Fn() -> bool) -> Result<BuildLock, Error> {
        get_unless(LockKind::Build, folder, stopped).map(|root| BuildLock { _root: root })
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

        match get(
            LockKind::Watch,
            missing_folder.to_str().expect("path should be valid"),
        ) {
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

        match get(
            LockKind::Watch,
            project_folder.to_str().expect("path should be valid"),
        ) {
            Ok(_) => {}
            _ => panic!("expected lock to be acquired"),
        }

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

        match get(
            LockKind::Watch,
            project_folder.to_str().expect("path should be valid"),
        ) {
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
        let first = get(
            LockKind::Watch,
            project_folder.to_str().expect("path should be valid"),
        );
        assert!(matches!(first, Ok(_)));

        match get(
            LockKind::Watch,
            project_folder.to_str().expect("path should be valid"),
        ) {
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

        match get(
            LockKind::Build,
            project_folder.to_str().expect("path should be valid"),
        ) {
            Ok(guard) => assert_eq!(guard.pid, current_pid),
            _ => panic!("expected build lock to wait for removal and then be acquired"),
        }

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
                    get(LockKind::Watch, &folder)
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
            BuildLock::wait(project.path(), &|| true),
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
        let mut wait = Wait {
            holder: Some(1),
            since: start,
        };
        assert!(!wait.is_over(Some(1), at(TIMEOUT_SECONDS - 1)));
        assert!(!wait.is_over(Some(2), at(TIMEOUT_SECONDS)));
        // No marker for a moment, then the same holder.
        assert!(!wait.is_over(None, at(TIMEOUT_SECONDS + 1)));
        assert!(!wait.is_over(Some(2), at(2 * TIMEOUT_SECONDS - 1)));
        assert!(wait.is_over(Some(2), at(2 * TIMEOUT_SECONDS)));
    }
}
