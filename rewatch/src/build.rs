pub mod build_types;
pub mod clean;
pub mod compile;
pub mod compiler_info;
pub mod deps;
pub mod snapshot;
pub mod incremental;
pub mod logs;
pub mod namespaces;
pub mod packages;
pub mod parse;
pub mod plan;
pub mod pools;
pub mod qos;
pub mod roots;
pub mod state_db;
pub mod tooling;
pub mod unfinished;

use self::parse::parser_args;
use crate::build::compile::mark_modules_with_deleted_deps_dirty;
use crate::build::compiler_info::CompilerCheckResult;
use crate::config::SourceMapCommand;
use crate::helpers::emojis::*;
use crate::helpers::{self};
use crate::lock::BuildLock;
use crate::project_context::ProjectContext;
use anyhow::{Context, Result, anyhow};
use build_types::*;
use console::style;
use indicatif::{ProgressBar, ProgressStyle};
use log::log_enabled;
use rayon::prelude::*;
use serde::Serialize;
use std::fmt;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};
use tracing::{info_span, instrument};

fn is_dirty(module: &Module) -> bool {
    match module.source_type {
        SourceType::SourceFile(SourceFile {
            implementation: Implementation {
                parse_dirty: true, ..
            },
            ..
        }) => true,
        SourceType::SourceFile(SourceFile {
            interface: Some(Interface {
                parse_dirty: true, ..
            }),
            ..
        }) => true,
        SourceType::SourceFile(_) => false,
        SourceType::MlMap(MlMap {
            parse_dirty: dirty, ..
        }) => dirty,
    }
}

/// Mark every module for parsing and compilation. Namespace maps are not
/// reparsed: they are not source files, and a build that has to compile every
/// module does not otherwise report them as parsed.
fn mark_modules_dirty(build_state: &mut BuildCommandState) {
    for module in build_state.modules.values_mut() {
        module.compile_dirty = true;
        match &mut module.source_type {
            SourceType::SourceFile(source_file) => {
                source_file.implementation.parse_dirty = true;
                if let Some(interface) = &mut source_file.interface {
                    interface.parse_dirty = true;
                }
            }
            SourceType::MlMap(_) => {}
        }
    }
}

#[derive(Serialize, Debug, Clone)]
struct CompilerArgs {
    pub compiler_args: Vec<String>,
    pub parser_args: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompilationOutcome {
    Clean,
    Warnings,
}

fn has_output(output: &str) -> bool {
    helpers::has_ascii_alphanumeric(output)
}

fn has_config_warnings(build_state: &BuildCommandState) -> bool {
    build_state.packages.iter().any(|(_, package)| {
        package.is_local_dep
            && (!package.config.get_unsupported_fields().is_empty()
                || !package.config.get_unknown_fields().is_empty())
    })
}

/// "1 module", "2 modules" (rewatch-ocaml's `Output.count_of`).
pub fn count_of(count: u64, noun: &str) -> String {
    format!("{count} {noun}{}", if count == 1 { "" } else { "s" })
}

/// Compiler diagnostics as printed: the compiler colors them (and
/// `.compiler.log` keeps the colors for editors), so they lose the colors
/// when stderr shows none, such as when it is redirected or `NO_COLOR` is set
/// (rewatch-ocaml's `Output.compiler_output`).
pub fn compiler_output(text: &str) -> std::borrow::Cow<'_, str> {
    if console::colors_enabled_stderr() {
        std::borrow::Cow::Borrowed(text)
    } else {
        console::strip_ansi_codes(text)
    }
}

/// " in 1.23s", or nothing when `duration` is `None` (under --no-timing;
/// rewatch-ocaml's `Output.duration`).
pub fn duration_suffix(duration: Option<Duration>) -> String {
    match duration {
        Some(duration) => format!(" in {:.2}s", duration.as_secs_f64()),
        None => String::new(),
    }
}

/// `elapsed`, unless --no-timing leaves the durations out.
fn timed(no_timing: bool, elapsed: Duration) -> Option<Duration> {
    if no_timing { None } else { Some(elapsed) }
}

pub fn format_finished_compilation_message(
    compilation_kind: Option<&str>,
    outcome: CompilationOutcome,
    duration: Option<Duration>,
) -> String {
    let compilation_kind = compilation_kind
        .map(|kind| format!("{kind} "))
        .unwrap_or_default();
    let (status, warning_suffix) = match outcome {
        CompilationOutcome::Clean => (CHECKMARK, ""),
        CompilationOutcome::Warnings => (WARNING, " with warnings"),
    };

    format!(
        "{LINE_CLEAR}{status}Finished {compilation_kind}compilation{warning_suffix}{}",
        duration_suffix(duration)
    )
}

#[instrument(name = "rewatch.compiler_args", skip_all, fields(file_path = %rescript_file_path.display()))]
pub fn get_compiler_args(rescript_file_path: &Path) -> Result<String> {
    let filename = &helpers::get_abs_path(rescript_file_path);
    let current_package = helpers::get_abs_path(
        &helpers::get_nearest_config(rescript_file_path).context("Couldn't find package root")?,
    );
    let project_context = ProjectContext::new(&current_package)?;

    let is_type_dev = match filename.strip_prefix(&current_package) {
        Err(_) => false,
        Ok(relative_path) => project_context
            .current_config
            .find_is_type_dev_for_path(relative_path),
    };

    // make PathBuf from package root and get the relative path for filename
    let relative_filename = filename.strip_prefix(&current_package).with_context(|| {
        format!(
            "{} is not inside package {}",
            filename.display(),
            current_package.display()
        )
    })?;

    let file_path = current_package.join(filename);
    let contents = helpers::read_file(&file_path).context("Error reading file")?;

    let (ast_path, parser_args) = parser_args(
        &project_context,
        &project_context.current_config,
        relative_filename,
        &contents,
        /* is_local_dep */ true,
        /* warn_error_override */ None,
    )?;
    let is_interface = filename.to_string_lossy().ends_with('i');
    let has_interface = if is_interface {
        true
    } else {
        let mut interface_filename = filename.to_string_lossy().to_string();
        interface_filename.push('i');
        PathBuf::from(&interface_filename).exists()
    };
    let compiler_args = compile::compiler_args(
        &project_context.current_config,
        &current_package,
        &ast_path,
        relative_filename,
        is_interface,
        has_interface,
        &project_context,
        &None,
        is_type_dev,
        true,
        None, // No warn_error_override for compiler-args command
        SourceMapCommand::Build,
        &[], // Source dirs not available outside full build; gentype falls back to defaults.
    )?;

    let result = serde_json::to_string_pretty(&CompilerArgs {
        compiler_args,
        parser_args,
    })?;

    Ok(result)
}

/// The content hash of the executable at `path`. Hashing the whole binary
/// (tens of megabytes) on every build is a noticeable part of a small
/// rebuild, so the hash is kept in a file in the temporary directory with the
/// executable's size, modification and change times and inode, and reused
/// while those are the same (replacing or rewriting the binary changes them).
/// `remember` says whether to write that file when the hash is computed: a
/// check writes no file, but reads the one a build left. Within a process
/// the hash is computed at most once (a tooling command checks the project
/// several times).
fn executable_hash(path: &Path, remember: bool) -> Option<blake3::Hash> {
    static HASHES: std::sync::Mutex<Vec<(PathBuf, blake3::Hash)>> = std::sync::Mutex::new(Vec::new());
    if let Some((_, hash)) = HASHES.lock().unwrap().iter().find(|(known, _)| known == path) {
        return Some(*hash);
    }
    let hash = executable_hash_uncached(path, remember)?;
    HASHES.lock().unwrap().push((path.to_path_buf(), hash));
    Some(hash)
}

fn executable_hash_uncached(path: &Path, remember: bool) -> Option<blake3::Hash> {
    let metadata = std::fs::metadata(path).ok()?;
    let mut stamp = format!(
        "{}\n{}\n{}",
        path.display(),
        metadata.len(),
        metadata
            .modified()
            .ok()
            .map(state_db::nanos_from_time)
            .unwrap_or(0)
    );
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        stamp.push_str(&format!(
            "\n{}\n{}.{}",
            metadata.ino(),
            metadata.ctime(),
            metadata.ctime_nsec()
        ));
    }
    let cache = std::env::temp_dir().join(format!(
        "rescript-exe-{}.hash",
        &blake3::hash(path.as_os_str().as_encoded_bytes()).to_hex()[..16]
    ));
    if let Ok(cached) = std::fs::read_to_string(&cache)
        && let Some((cached_stamp, hash)) = cached.rsplit_once('\n')
        && cached_stamp == stamp
        && let Ok(hash) = blake3::Hash::from_hex(hash)
    {
        return Some(hash);
    }
    let hash = helpers::compute_file_hash(path)?;
    if !remember {
        return Some(hash);
    }
    let tmp = cache.with_extension(format!("tmp{}", std::process::id()));
    if std::fs::write(&tmp, format!("{stamp}\n{}", hash.to_hex())).is_ok() {
        let _ = std::fs::rename(&tmp, &cache);
    }
    Some(hash)
}

// Printer selection changes generated text, including the runtime cache. Keep
// the legacy identity byte-for-byte unchanged, but never reuse oxc outputs when
// switching back to legacy (or vice versa).
fn printer_compiler_hash(hash: blake3::Hash, printer: Option<&str>) -> blake3::Hash {
    if printer == Some("oxc") {
        let mut hasher = blake3::Hasher::new();
        hasher.update(hash.as_bytes());
        hasher.update(b"RESCRIPT_JS_PRINTER=oxc");
        hasher.finalize()
    } else {
        hash
    }
}

/// The identity under `RESCRIPT_CHECKER=both`, which compares the units it compiles: over the
/// record of another build it would find nothing to compile. `old` and `new` share one
/// identity, since a unit may change from one checker to the other between two builds.
fn checker_compiler_hash(hash: blake3::Hash, checker: Option<&str>) -> blake3::Hash {
    if checker == Some("both") {
        let mut hasher = blake3::Hasher::new();
        hasher.update(hash.as_bytes());
        hasher.update(b"RESCRIPT_CHECKER=both");
        hasher.finalize()
    } else {
        hash
    }
}

#[cfg(test)]
mod compiler_identity_tests {
    use super::{checker_compiler_hash, printer_compiler_hash};

    #[test]
    fn only_the_comparison_of_the_checkers_is_distinct() {
        let hash = blake3::hash(b"compiler");
        for value in [None, Some("old"), Some("new")] {
            assert_eq!(checker_compiler_hash(hash, value), hash);
        }
        assert_ne!(checker_compiler_hash(hash, Some("both")), hash);
    }

    #[test]
    fn legacy_identity_is_unchanged_and_oxc_is_distinct() {
        let hash = blake3::hash(b"compiler");
        for value in [None, Some("legacy"), Some("unknown")] {
            assert_eq!(printer_compiler_hash(hash, value), hash);
        }
        assert_ne!(printer_compiler_hash(hash, Some("oxc")), hash);
    }
}

pub fn get_compiler_info(project_context: &ProjectContext) -> Result<CompilerInfo> {
    get_compiler_info_with_mode(project_context, false)
}

fn get_compiler_info_with_mode(
    project_context: &ProjectContext,
    check_only: bool,
) -> Result<CompilerInfo> {
    // Builds compile with the compiler linked into this executable, so its
    // identity invalidates previous builds.
    let bsc_path = std::env::current_exe()
        .and_then(|path| path.canonicalize())
        .context("Could not resolve the rescript executable")?;
    let bsc_hash = executable_hash(&bsc_path, /* remember */ !check_only).ok_or(anyhow!(
        "Failed to compute bsc hash for {}",
        bsc_path.to_string_lossy()
    ))?;
    let bsc_hash = printer_compiler_hash(
        bsc_hash,
        std::env::var("RESCRIPT_JS_PRINTER").ok().as_deref(),
    );
    let bsc_hash = checker_compiler_hash(bsc_hash, std::env::var("RESCRIPT_CHECKER").ok().as_deref());
    let runtime_path = compile::get_runtime_path(&project_context.current_config, project_context)?;
    Ok(CompilerInfo {
        bsc_path,
        bsc_hash,
        runtime_path,
    })
}

#[allow(clippy::too_many_arguments)]
#[instrument(name = "build.initialize", skip_all)]
pub fn initialize_build(
    lock: &mut BuildLock,
    no_timing: bool,
    filter: &Option<regex::Regex>,
    show_progress: bool,
    path: &Path,
    plain_output: bool,
    warn_error: Option<String>,
    prod: bool,
    features: Option<Vec<String>>,
    source_map_command: SourceMapCommand,
) -> Result<BuildCommandState> {
    initialize_build_with_mode(
        Some(lock),
        no_timing,
        filter,
        show_progress,
        path,
        plain_output,
        warn_error,
        prod,
        features,
        source_map_command,
    )
}

/// How often a build that waited for a package starts again because the
/// project then has other packages.
const PACKAGES_CHANGED_LIMIT: usize = 3;

/// The packages of the project at `path`, read by `read`, with their locks
/// taken when there is a `lock`. After waiting for another build the
/// configurations are read again, for they can be other ones by then; the new
/// context comes back too. Cost: that of `read`, once more after a wait.
pub(crate) fn read_and_lock_packages(
    lock: Option<&mut BuildLock>,
    path: &Path,
    project_context: &ProjectContext,
    read: impl Fn(&ProjectContext) -> Result<ahash::AHashMap<String, packages::Package>>,
) -> Result<(
    Option<ProjectContext>,
    ahash::AHashMap<String, packages::Package>,
)> {
    let mut packages = read(project_context)?;
    let mut read_again = None;
    let Some(lock) = lock else {
        return Ok((read_again, packages));
    };
    for _ in 0..=PACKAGES_CHANGED_LIMIT {
        // It does not wait for packages it holds already.
        if !lock.take_packages(packages::folders(&packages))? {
            return Ok((read_again, packages));
        }
        let context = ProjectContext::new(path)?;
        packages = read(&context)?;
        read_again = Some(context);
    }
    Err(anyhow!(
        "The dependencies of the project kept changing while this build waited for other builds"
    ))
}

/// Without a lock the build only checks: it writes and removes nothing.
#[allow(clippy::too_many_arguments)]
fn initialize_build_with_mode(
    lock: Option<&mut BuildLock>,
    no_timing: bool,
    filter: &Option<regex::Regex>,
    show_progress: bool,
    path: &Path,
    plain_output: bool,
    warn_error: Option<String>,
    prod: bool,
    features: Option<Vec<String>>,
    source_map_command: SourceMapCommand,
) -> Result<BuildCommandState> {
    let check_only = lock.is_none();
    let _span = info_span!(
        "build.initialize",
        working_dir = %path.display(),
        prod
    )
    .entered();
    let mut project_context = ProjectContext::new(path)?;
    let timing_clean_start = Instant::now();
    // Hashing the compiler binary is independent of package discovery, so
    // overlap the two.
    let (compiler, packages) = std::thread::scope(|scope| {
        let compiler = scope.spawn(|| get_compiler_info_with_mode(&project_context, check_only));
        let packages = read_and_lock_packages(lock, path, &project_context, |context| {
            packages::read(
                context,
                show_progress,
                prod,
                packages::UnusableDependencies::Fail,
            )
        })
        .and_then(|(context, packages)| {
            let packages = packages::scan(filter, packages, prod, features.as_ref())?;
            Ok((context, packages))
        });
        let compiler = compiler
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
        (compiler, packages)
    });
    let mut compiler = compiler?;
    let (read_again, mut packages) = packages?;
    if let Some(context) = read_again {
        compiler = get_compiler_info_with_mode(&context, check_only)?;
        project_context = context;
    }
    for package in packages.values_mut() {
        package.check_only = check_only;
    }
    phase_mark("init:packages-make");

    if !check_only {
        packages
            .par_iter()
            .for_each(|(_, package)| state_db::recover(package));
    }
    let metas = compiler_info::read_metas(&packages);
    // A build cleans the packages another compiler or configuration built.
    // A check writes nothing, so it leaves them and reads no record of theirs.
    let (compiler_check, unreadable_records) = if check_only {
        let mismatched = compiler_info::mismatched_packages(&packages, &compiler, &metas)
            .into_iter()
            .map(|package| package.name.clone())
            .collect();
        (None, mismatched)
    } else {
        let check = compiler_info::verify_compiler_info_with(
            &packages,
            &compiler,
            &metas,
        );
        (Some(check), ahash::AHashSet::new())
    };

    if !packages::validate_packages_dependencies(&packages) {
        return Err(anyhow!("Failed to validate package dependencies"));
    }

    let mut build_state = BuildCommandState::new(
        path.to_path_buf(),
        project_context,
        packages,
        compiler,
        warn_error,
        features,
        source_map_command,
    );
    phase_mark("init:validate");
    build_state.check_only = check_only;
    packages::parse_packages(&mut build_state)?;
    phase_mark("init:parse-packages");

    let cleaned = if check_only {
        // The previous build's record tells which modules are unchanged;
        // their stored interfaces stand in for checking them again.
        clean::read_previous_in_process_build(
            &mut build_state,
            clean::PreviousOutputs::Keep,
            &unreadable_records,
        );
        0
    } else {
        clean::cleanup_previous_in_process_build(&mut build_state)
    };
    phase_mark("init:read-compile-state");
    phase_mark("init:cleanup-previous");
    let timing_clean_total = timing_clean_start.elapsed();

    if show_progress {
        if plain_output {
            if let Some(CompilerCheckResult::CleanedPackagesDueToCompiler) = compiler_check {
                // Snapshot-friendly output (no progress prefixes or emojis)
                println!("Cleaned previous build due to compiler update");
            }
            println!("Cleaned {}", count_of(cleaned as u64, "stale module"))
        } else {
            if let Some(CompilerCheckResult::CleanedPackagesDueToCompiler) = compiler_check {
                println!(
                    "{}{} {}Cleaned previous build due to compiler update",
                    LINE_CLEAR,
                    style("[1/3]").bold().dim(),
                    SWEEP
                );
            }
            println!(
                "{}{} {}Cleaned {}{}",
                LINE_CLEAR,
                style("[1/3]").bold().dim(),
                SWEEP,
                count_of(cleaned as u64, "stale module"),
                duration_suffix(timed(no_timing, timing_clean_total))
            );
        }
    }

    Ok(build_state)
}

fn format_step(current: usize, total: usize) -> console::StyledObject<String> {
    style(format!("[{current}/{total}]")).bold().dim()
}

#[derive(Debug, Clone)]
pub enum IncrementalBuildErrorKind {
    SourceFileParseError,
    CompileError(Option<String>),
    /// See [`RecordedMeanwhile`].
    RecordedMeanwhile,
}

/// A check read the records while another build wrote them, so what it found
/// can come from two halves of two builds. It has reported nothing.
#[derive(Debug)]
pub(crate) struct RecordedMeanwhile;

impl fmt::Display for RecordedMeanwhile {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "Another build ran during the check")
    }
}

impl std::error::Error for RecordedMeanwhile {}

/// How often a check starts again because another build ran meanwhile.
const CHECK_AGAIN_LIMIT: usize = 3;

/// Run `check`, which takes no lock and so can meet another build, until no
/// other build wrote a record it read; after the last time its result counts as
/// it is. `check` gets whether to stop in that case
/// (`BuildCommandState::stop_when_recorded`).
pub(crate) fn settled_check<T>(mut check: impl FnMut(bool) -> Result<T>) -> Result<T> {
    for _ in 0..CHECK_AGAIN_LIMIT {
        match check(true) {
            Err(error) if error.is::<RecordedMeanwhile>() => log::debug!("{error}: checking again"),
            result => return result,
        }
    }
    log::debug!("Other builds keep running during the check");
    check(false)
}

#[derive(Debug, Clone)]
pub struct IncrementalBuildError {
    pub plain_output: bool,
    pub kind: IncrementalBuildErrorKind,
}

impl fmt::Display for IncrementalBuildError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        // A terminal gets the cross; redirected output no escape sequences.
        let cross = if self.plain_output {
            String::new()
        } else {
            CROSS.to_string()
        };
        match &self.kind {
            IncrementalBuildErrorKind::SourceFileParseError => {
                write!(f, "{cross}Build failed: could not parse the source files above.")
            }
            IncrementalBuildErrorKind::CompileError(Some(e)) => write!(f, "{cross}Build failed: {e}"),
            IncrementalBuildErrorKind::RecordedMeanwhile => write!(f, "{RecordedMeanwhile}"),
            IncrementalBuildErrorKind::CompileError(None) => {
                write!(f, "{cross}Build failed: see the errors above.")
            }
        }
    }
}

impl IncrementalBuildError {
    /// The error for [`settled_check`], or `other` of any other error.
    pub(crate) fn or_recorded_meanwhile(
        self,
        other: impl FnOnce(Self) -> anyhow::Error,
    ) -> anyhow::Error {
        match self.kind {
            IncrementalBuildErrorKind::RecordedMeanwhile => RecordedMeanwhile.into(),
            _ => other(self),
        }
    }
}

/// The error of a check that has to start again (see [`settled_check`]).
fn check_settled(
    build_state: &BuildCommandState,
    plain_output: bool,
) -> Result<(), IncrementalBuildError> {
    if !crate::helpers::wrong(65) && build_state.stop_when_recorded && incremental::recorded_elsewhere(build_state) {
        return Err(IncrementalBuildError {
            kind: IncrementalBuildErrorKind::RecordedMeanwhile,
            plain_output,
        });
    }
    Ok(())
}

/// Record the build just made, then drop what it keeps in memory, so that
/// the next build starts as a one-shot `rescript build` does: from the
/// record, loading only the stored interfaces its compiles read. A watcher
/// runs this after every build, so between builds it keeps the module graph
/// and the record, not every compiled interface and type graph (on a
/// 3,700-module project, about 300 MB instead of 1 GB and more).
///
/// `lock` is the one the build ran under: were it let go in between, another
/// build could write a record this one does not know of. It is released here,
/// before anything that needs no lock.
pub fn record_and_release(lock: BuildLock, build_state: &mut BuildCommandState) {
    clean::write_in_process_record(build_state);
    release_compile_state(build_state);
    clean::read_previous_in_process_build(
        build_state,
        clean::PreviousOutputs::Keep,
        &ahash::AHashSet::new(),
    );
    drop(lock);
    release_process_caches();
}

/// Drop the compiled state of the last build, written down or not: the
/// module registry and what the build recorded about its compiles.
pub fn release_compile_state(build_state: &mut BuildCommandState) {
    *build_state.module_registry.get_mut().unwrap() =
        rescript_compiler::cmi::persistent_env::ModuleRegistry::new();
    build_state.stored_asts.get_mut().unwrap().clear();
    build_state.in_memory_interfaces.get_mut().unwrap().clear();
    build_state.published_item_digests.get_mut().unwrap().clear();
    build_state.prepared_interfaces.get_mut().unwrap().clear();
    build_state.in_memory_deps.get_mut().unwrap().clear();
    build_state.loaded_units.get_mut().unwrap().clear();
    build_state.unit_reads.get_mut().unwrap().clear();
    build_state.verified_imports.get_mut().unwrap().clear();
    build_state.recorded_cores.get_mut().unwrap().clear();
    build_state.parse_warnings.get_mut().unwrap().clear();
    build_state.clear_gentype_contexts();
    build_state.compiled_modules.clear();
    build_state.invalidated_modules.clear();
    build_state.loaded_modules.clear();
    build_state.written_modules.clear();
    build_state.incremental_plan = false;
    build_state.module_inputs = None;
}

/// Fill the registry a watcher left empty after its build (see
/// [`record_and_release`]) for editor tooling, which type-checks a module
/// against the interfaces of the others: the runtime's and Belt's, and
/// every module's stored interface in the build record, decoded on first
/// lookup. Empty it with [`release_tooling_registry`] before the next build.
pub fn prepare_tooling_registry(build_state: &mut BuildCommandState) -> Result<()> {
    snapshot::prepare_belt(build_state)?;
    let modules: ahash::AHashSet<String> = build_state.modules.keys().cloned().collect();
    incremental::load_stored_for_tooling(build_state, &modules);
    compile::prepare_registry_for_tooling(build_state)
}

/// Empty the registry [`prepare_tooling_registry`] filled, keeping the
/// build record the next build starts from.
pub fn release_tooling_registry(build_state: &mut BuildCommandState) {
    release_compile_state(build_state);
    release_process_caches();
}

/// Drop what the compiler keeps for later compilations outside a build's
/// state: the shared type world, genType's declarations, and what every
/// worker thread pools, then return the freed memory to the system.
fn release_process_caches() {
    rescript_compiler::types::thread_store::release_shared_world();
    rescript_compiler::gentype::main::clear_in_process_type_declarations();
    pools::on_every_worker(rescript_compiler::types::thread_store::release_worker_caches);
    // A thread's frees of memory another thread allocated wait in the
    // owner's heap until the owner collects, and idle workers do not: so
    // collect on every worker, after every worker has freed its part.
    pools::on_every_worker(|| {
        // SAFETY: `mi_collect` frees and purges the calling thread's empty
        // allocator pages; it takes no pointer and touches no live block.
        unsafe { libmimalloc_sys::mi_collect(true) };
    });
}

/// Print a wall-clock phase marker when RESCRIPT_BUILD_PHASES is set.
pub fn phase_mark(label: &str) {
    if std::env::var_os("RESCRIPT_BUILD_PHASES").is_some() {
        let now = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_secs_f64() * 1000.0)
            .unwrap_or(0.0);
        eprintln!("[build-phase] {label} epoch_ms={now:.3}");
    }
}

/// Compile what changed. `lock` is the one `build_state` was initialized
/// under, or a later one of a watcher; a check has none.
#[instrument(name = "build.incremental", skip_all, fields(module_count = build_state.modules.len()))]
pub fn incremental_build(
    lock: Option<&BuildLock>,
    build_state: &mut BuildCommandState,
    no_timing: bool,
    initial_build: bool,
    show_progress: bool,
    only_incremental: bool,
    plain_output: bool,
) -> Result<CompilationOutcome, IncrementalBuildError> {
    debug_assert_eq!(lock.is_none(), build_state.check_only);
    let phase_timing_enabled = rescript_compiler::timing::enabled();
    if phase_timing_enabled {
        rescript_compiler::timing::reset();
    }
    let compiler_counters_enabled = rescript_compiler::perf_counters::enabled();
    if compiler_counters_enabled {
        rescript_compiler::perf_counters::reset();
    }
    logs::initialize(&build_state.packages);
    // The directory listings of source discovery let genType skip probing
    // for an output file of each module it compiles. They describe the
    // files of the first build only: a later build in the process (watch
    // mode) probes the few modules it compiles instead of listing every
    // directory again. A post-build command can create another module's
    // output after discovery, so with one even the first build probes.
    if !matches!(build_state.build_run, BuildRun::NotStarted)
        || build_state
            .packages
            .values()
            .any(|package| package.config.js_post_build.is_some())
    {
        for package in build_state.build_state.packages.values_mut() {
            package.gentype_outputs = None;
        }
    }
    build_state.build_run = BuildRun::Running {
        started_at: std::time::SystemTime::now(),
    };
    build_state.invalidated_modules.clear();

    // A fresh in-process build has nothing compiled in memory, so every
    // module compiles (in-process builds keep no artifacts on disk).
    let fresh_in_process = build_state.module_registry.lock().unwrap().is_empty();
    snapshot::prepare_belt(build_state).map_err(|err| IncrementalBuildError {
        kind: IncrementalBuildErrorKind::CompileError(Some(err.to_string())), plain_output,
    })?;
    // A fresh in-process build compiles only what changed since the JavaScript
    // was written (see `incremental`). It still parses every module: the
    // dependency graph comes from the parse.
    let incremental =
        fresh_in_process && !build_state.diagnostic_locations && incremental::applies(build_state);
    if incremental
        && build_state.build_state.source_map_command == SourceMapCommand::Build
        && build_state.located_modules.is_empty()
        && incremental::everything_up_to_date(build_state)
    {
        for module in build_state.build_state.modules.values_mut() {
            module.compile_dirty = false;
        }
        let parse_warnings = incremental::restore_parse_warnings(build_state);
        // Nothing compiles; this reports the restored warnings.
        let compile_warnings = compile::compile(build_state, false, || (), |_| ())
            .map(|(_, warnings, _)| warnings)
            .unwrap_or_default();
        if !crate::helpers::wrong(71) {
            check_settled(build_state, plain_output)?;
        }
        logs::finalize(&build_state.packages);
        if show_progress {
            if plain_output {
                println!("Compiled {}", count_of(0, "module"))
            } else {
                println!(
                    "{}{} {}Compiled 0 modules, everything is up to date",
                    LINE_CLEAR,
                    format_step(2, 3),
                    SWORDS,
                );
            }
        }
        let has_parse_warnings = has_output(&parse_warnings);
        if has_parse_warnings && build_state.print_warnings {
            eprintln!("{}", compiler_output(&parse_warnings));
        }
        let has_compile_warnings = has_output(&compile_warnings);
        if has_compile_warnings && build_state.print_warnings {
            eprintln!("{}", compiler_output(&compile_warnings));
        }
        if initial_build && build_state.print_warnings {
            log_config_warnings(build_state);
        }
        build_state.build_run.succeed();
        print_compiler_reports(phase_timing_enabled, compiler_counters_enabled);
        return Ok(
            if has_parse_warnings
                || has_compile_warnings
                || (initial_build && has_config_warnings(build_state))
            {
                CompilationOutcome::Warnings
            } else {
                CompilationOutcome::Clean
            },
        );
    }
    if incremental {
        incremental::seed_recorded_deps(build_state);
    } else if fresh_in_process {
        mark_modules_dirty(build_state);
    }

    snapshot::suppress_prebuilt_parses(build_state);
    incremental::await_source_clocks(build_state);
    let num_dirty_modules = build_state.modules.values().filter(|m| is_dirty(m)).count() as u64;
    let pb = if !plain_output && show_progress {
        ProgressBar::new(num_dirty_modules)
    } else {
        ProgressBar::hidden()
    };
    let mut current_step = if only_incremental { 1 } else { 2 };
    let total_steps = if only_incremental { 2 } else { 3 };
    pb.set_style(
        ProgressStyle::with_template(&format!(
            "{} {}Parsing... {{spinner}} {{pos}}/{{len}} {{msg}}",
            format_step(current_step, total_steps),
            PARSE
        ))
        .unwrap(),
    );

    phase_mark("parse-start");
    let timing_parse_start = Instant::now();
    let timing_ast = Instant::now();
    let result_asts = if fresh_in_process
        && build_state.build_state.project_context.current_config.name != "@rescript/runtime"
    {
        // The runtime pre-compilation only needs the registry and the runtime
        // sources, so run it while the project sources are parsed. `compile`
        // later finds the runtime already registered and skips it.
        compile::prepare_registry_for_runtime_precompile(build_state);
        let registry = std::mem::take(&mut build_state.module_registry);
        let runtime_root = build_state.build_state.compiler_info.runtime_path.clone();
        let runtime_store = compile::RuntimeStore::of_build(build_state);
        let check_only = build_state.check_only;
        let dump = build_state.dump.is_some();
        let snapshot_revoked = build_state.revoked_snapshots[0];
        let (result_asts, precompile_result) = std::thread::scope(|scope| {
            let handle = compile::spawn_runtime_precompile(scope, || {
                let result = compile::pre_compile_runtime_modules_with_mode(
                    &registry,
                    &runtime_root,
                    runtime_store.as_ref(),
                    check_only,
                    dump,
                    snapshot_revoked,
                );
                phase_mark("runtime-precompile-done");
                result
            });
            let result_asts = if incremental {
                incremental::parse_and_plan(build_state, || pb.inc(1))
            } else {
                parse::generate_asts(build_state, || pb.inc(1), parse::ParseWarningLog::Append)
            };
            phase_mark("parse-asts-done");
            let precompile_result = handle.and_then(compile::join_runtime_precompile);
            (result_asts, precompile_result)
        });
        build_state.module_registry = registry;
        phase_mark("runtime-precompile-joined");
        if let Err(err) = precompile_result
            && result_asts.is_ok()
        {
            logs::finalize(&build_state.packages);
            pb.finish();
            print_compiler_reports(phase_timing_enabled, compiler_counters_enabled);
            return Err(IncrementalBuildError {
                kind: IncrementalBuildErrorKind::CompileError(Some(err.to_string())),
                plain_output,
            });
        }
        result_asts
    } else {
        parse::generate_asts(build_state, || pb.inc(1), parse::ParseWarningLog::Append)
    };
    let timing_ast_elapsed = timing_ast.elapsed();

    let result_asts = result_asts.and_then(|mut warnings| {
        // Incremental planning already computed the closure before choosing
        // its second parse round. Other builds (including watch updates)
        // plan it here, once their changed sources have been parsed.
        if !incremental {
            let deleted = build_state.deleted_modules.clone();
            deps::get_deps(build_state, &deleted);
            deps::plan_gentype(build_state);
            if incremental::mark_missing_gentype_declarations(build_state) {
                warnings.push_str(&parse::generate_asts(
                    build_state,
                    || pb.inc(1),
                    parse::ParseWarningLog::Append,
                )?);
            }
        }
        Ok(warnings)
    });
    let parse_warnings = match result_asts {
        Ok(warnings) => {
            pb.finish();
            warnings
        }
        Err(err) => {
            let _error_span = info_span!("build.parse_error").entered();
            build_state.build_run.stop_at_parse();
            logs::finalize(&build_state.packages);

            if !plain_output && show_progress {
                eprintln!(
                    "{}{} {}Error parsing source files{}",
                    LINE_CLEAR,
                    format_step(current_step, total_steps),
                    CROSS,
                    duration_suffix(timed(no_timing, timing_ast_elapsed))
                );
                pb.finish();
            }

            eprintln!("{}", compiler_output(&err.to_string()));
            print_compiler_reports(phase_timing_enabled, compiler_counters_enabled);

            return Err(IncrementalBuildError {
                kind: IncrementalBuildErrorKind::SourceFileParseError,
                plain_output,
            });
        }
    };
    phase_mark("parse-end");
    let deleted_modules = build_state.deleted_modules.clone();
    deps::get_deps(build_state, &deleted_modules);
    phase_mark("deps-end");
    let timing_parse_total = timing_parse_start.elapsed();
    // An incremental build parses in two rounds; report what it parsed.
    let num_dirty_modules = if incremental {
        build_state
            .stored_asts
            .lock()
            .unwrap()
            .keys()
            .filter(|key| key.ends_with(":impl"))
            .count() as u64
    } else {
        num_dirty_modules
    };

    if show_progress {
        if plain_output {
            println!("Parsed {}", count_of(num_dirty_modules, "source file"))
        } else {
            println!(
                "{}{} {}Parsed {}{}",
                LINE_CLEAR,
                format_step(current_step, total_steps),
                PARSE,
                count_of(num_dirty_modules, "source file"),
                duration_suffix(timed(no_timing, timing_parse_total))
            );
        }
    }
    let has_parse_warnings = has_output(&parse_warnings);

    mark_modules_with_deleted_deps_dirty(&mut build_state.build_state);
    current_step += 1;

    //print all the compile_dirty modules
    if log_enabled!(log::Level::Trace) {
        for (module_name, module) in build_state.modules.iter() {
            if module.compile_dirty {
                log::trace!("compile dirty: {module_name}");
            }
        }
    };

    let start_compiling = Instant::now();
    let pb = if !plain_output && show_progress {
        ProgressBar::new(build_state.modules.len().try_into().unwrap())
    } else {
        ProgressBar::hidden()
    };
    pb.set_style(
        ProgressStyle::with_template(&format!(
            "{} {}Compiling... {{spinner}} {{pos}}/{{len}} {{msg}}",
            format_step(current_step, total_steps),
            SWORDS
        ))
        .unwrap(),
    );

    let compile_result = compile::compile(
        build_state,
        show_progress,
        || pb.inc(1),
        |size| pb.set_length(size),
    );
    rescript_compiler::gentype::main::verify_skipped_declarations()
        .expect("genType dependency-closure audit failed");
    // Workers request the retry while compiling. Consume the request even when
    // `compile` fails afterwards, so it cannot start a retry in a later build.
    let retry_with_locations = build_state
        .diagnostic_retry
        .swap(false, std::sync::atomic::Ordering::Relaxed);
    if !crate::helpers::wrong(72) {
        check_settled(build_state, plain_output)?;
    }
    // `RESCRIPT_DERIVED_PATH=check`: every unit that differs, in a fixed
    // order, whether or not the compile phase went through.
    let mut differences = std::mem::take(&mut *build_state.derived_differences.lock().unwrap());
    differences.sort();
    let compile_result = compile_result.map(|(mut errors, warnings, compiled)| {
        for difference in &differences {
            errors.push_str(difference);
        }
        (errors, warnings, compiled)
    });
    if compile_result.is_err() {
        for difference in &differences {
            eprint!("{difference}");
        }
    }
    let (compile_errors, compile_warnings, num_compiled_modules) = compile_result.map_err(|e| {
        let _error_span = info_span!("build.compile_error").entered();
        print_compiler_reports(phase_timing_enabled, compiler_counters_enabled);

        IncrementalBuildError {
            kind: IncrementalBuildErrorKind::CompileError(Some(e.to_string())),
            plain_output,
        }
    })?;

    if retry_with_locations {
        pb.finish_and_clear();
        // No first-pass diagnostic escapes. Discard the speculative registry
        // and recompile its dependencies too: inclusion/type errors can quote
        // a declaration in another module, not just the failing source file.
        build_state.diagnostic_locations = true;
        *build_state.module_registry.lock().unwrap() =
            rescript_compiler::cmi::persistent_env::ModuleRegistry::new();
        build_state.stored_asts.lock().unwrap().clear();
        build_state.in_memory_interfaces.lock().unwrap().clear();
        build_state.published_item_digests.lock().unwrap().clear();
        build_state.prepared_interfaces.lock().unwrap().clear();
        build_state.loaded_units.lock().unwrap().clear();
        build_state.unit_reads.lock().unwrap().clear();
        build_state.verified_imports.lock().unwrap().clear();
        build_state.incremental_plan = false;
        build_state.previous_in_process = None;
        // Nothing of the records is used below.
        build_state.stop_when_recorded = false;
        build_state.loaded_modules.clear();
        build_state.compiled_modules.clear();
        mark_modules_dirty(build_state);
        let result = incremental_build(
            lock,
            build_state,
            no_timing,
            initial_build,
            show_progress,
            only_incremental,
            plain_output,
        );
        build_state.diagnostic_locations = false;
        return result;
    }

    if has_parse_warnings && (build_state.print_warnings || !compile_errors.is_empty()) {
        eprintln!("{}", compiler_output(&parse_warnings));
    }
    let compile_duration = start_compiling.elapsed();
    phase_mark("compile-end");

    logs::finalize(&build_state.packages);
    pb.finish();
    if !compile_errors.is_empty() {
        let _error_span = info_span!("build.compile_error").entered();
        if show_progress {
            if plain_output {
                eprintln!("Compiled {}", count_of(num_compiled_modules as u64, "module"))
            } else {
                eprintln!(
                    "{}{} {}Compiled {}{}",
                    LINE_CLEAR,
                    format_step(current_step, total_steps),
                    CROSS,
                    count_of(num_compiled_modules as u64, "module"),
                    duration_suffix(timed(no_timing, compile_duration))
                );
            }
        }
        if has_output(&compile_warnings) {
            let _warning_span = info_span!("build.compile_warning").entered();
            eprintln!("{}", compiler_output(&compile_warnings));
        }
        if initial_build {
            log_config_warnings(build_state);
        }
        if has_output(&compile_errors) {
            eprintln!("{}", compiler_output(&compile_errors));
        }

        print_compiler_reports(phase_timing_enabled, compiler_counters_enabled);
        Err(IncrementalBuildError {
            kind: IncrementalBuildErrorKind::CompileError(None),
            plain_output,
        })
    } else {
        let has_compile_warnings = has_output(&compile_warnings);
        let has_config_warning_output = initial_build && has_config_warnings(build_state);
        let outcome = if has_parse_warnings || has_compile_warnings || has_config_warning_output {
            CompilationOutcome::Warnings
        } else {
            CompilationOutcome::Clean
        };

        if show_progress {
            if plain_output {
                println!("Compiled {}", count_of(num_compiled_modules as u64, "module"))
            } else {
                println!(
                    "{}{} {}Compiled {}{}",
                    LINE_CLEAR,
                    format_step(current_step, total_steps),
                    SWORDS,
                    count_of(num_compiled_modules as u64, "module"),
                    duration_suffix(timed(no_timing, compile_duration))
                );
            }
        }

        if has_compile_warnings && build_state.print_warnings {
            eprintln!("{}", compiler_output(&compile_warnings));
        }
        if initial_build && build_state.print_warnings {
            log_config_warnings(build_state);
        }

        print_compiler_reports(phase_timing_enabled, compiler_counters_enabled);
        build_state.build_run.succeed();
        Ok(outcome)
    }
}

fn print_compiler_reports(phase_timing_enabled: bool, compiler_counters_enabled: bool) {
    if phase_timing_enabled {
        rescript_compiler::timing::print_report();
    }
    if compiler_counters_enabled {
        rescript_compiler::perf_counters::print_report();
    }
}

/// Print the configuration diagnostics, sorted and one blank line apart
/// (rewatch-ocaml's `Build_report.prepare`).
fn log_config_warnings(build_state: &BuildCommandState) {
    let mut diagnostics = Vec::new();
    let mut packages: Vec<_> = build_state.packages.values().collect();
    packages.sort_by(|a, b| a.name.cmp(&b.name));
    packages.iter().for_each(|package| {
        let deprecations = package.config.get_deprecations();
        if !deprecations.is_empty() {
            // External consumers can't fix deprecations themselves, so we
            // point them at the package's issue tracker when we can find one.
            let issue_tracker_url = if package.is_local_dep {
                None
            } else {
                crate::build::packages::read_issue_tracker_url(&package.path)
            };
            diagnostics.push(deprecations_diagnostic(
                &package.name,
                deprecations,
                issue_tracker_url.as_deref(),
            ));
        }

        if package.is_local_dep {
            package.config.get_unsupported_fields().iter().for_each(|field| {
                diagnostics.push(unsupported_config_field_diagnostic(&package.name, field))
            });

            package
                .config
                .get_unknown_fields()
                .iter()
                .for_each(|field| diagnostics.push(unknown_config_field_diagnostic(&package.name, field)));
        }
    });
    if diagnostics.is_empty() {
        return;
    }
    diagnostics.sort();
    diagnostics.dedup();
    let diagnostics = diagnostics
        .iter()
        .map(|diagnostic| style(diagnostic.trim()).yellow().for_stderr().to_string())
        .collect::<Vec<_>>()
        .join("\n\n");
    eprintln!("{diagnostics}");
}

fn deprecations_diagnostic(
    package_name: &str,
    deprecations: &[crate::config::DeprecationWarning],
    issue_tracker_url: Option<&str>,
) -> String {
    let mut message = format!(
        "Package '{package_name}' uses deprecated config (support will be removed in a future version):"
    );
    for deprecation in deprecations {
        let line = match deprecation {
            crate::config::DeprecationWarning::BsconfigJson => {
                "  - filename 'bsconfig.json' — rename to 'rescript.json'"
            }
            crate::config::DeprecationWarning::BsDependencies => {
                "  - field 'bs-dependencies' — use 'dependencies' instead"
            }
            crate::config::DeprecationWarning::BsDevDependencies => {
                "  - field 'bs-dev-dependencies' — use 'dev-dependencies' instead"
            }
            crate::config::DeprecationWarning::BscFlags => {
                "  - field 'bsc-flags' — use 'compiler-flags' instead"
            }
            crate::config::DeprecationWarning::CjsModule => {
                "  - module 'cjs' in package-specs — use 'commonjs' instead"
            }
            crate::config::DeprecationWarning::Es6Module => {
                "  - module 'es6' in package-specs — use 'esmodule' instead"
            }
        };
        message.push('\n');
        message.push_str(line);
    }
    if let Some(url) = issue_tracker_url {
        message.push_str(&format!("\nPlease report this to the package maintainer: {url}"));
    }
    message
}

fn unsupported_config_field_diagnostic(package_name: &str, field_name: &str) -> String {
    format!(
        "The field '{field_name}' found in the package config of '{package_name}' is not supported by the ReScript build system."
    )
}

fn unknown_config_field_diagnostic(package_name: &str, field_name: &str) -> String {
    format!(
        "Unknown field '{field_name}' found in the package config of '{package_name}'. This option will be ignored."
    )
}

/// The error of a build that did not get its lock.
pub fn could_not_start(error: crate::lock::Error) -> anyhow::Error {
    match error {
        crate::lock::Error::ProjectFolderMissing(_) | crate::lock::Error::Stopped => error.into(),
        error => anyhow!("Could not start ReScript build: {error}"),
    }
}

#[allow(clippy::too_many_arguments)]
#[instrument(name = "rewatch.build", skip_all, fields(working_dir = %path.display()))]
pub fn build(
    filter: &Option<regex::Regex>,
    path: &Path,
    show_progress: bool,
    no_timing: bool,
    plain_output: bool,
    warn_error: Option<String>,
    prod: bool,
    features: Option<Vec<String>>,
    dump: Option<DumpRequest>,
    check_only: bool,
) -> Result<BuildCommandState> {
    let _span = info_span!(
        "rewatch.build",
        working_dir = %path.display(),
        prod
    )
    .entered();
    let timing_total = Instant::now();
    phase_mark("build-start");
    let run = |mut lock: Option<&mut BuildLock>, stop_when_recorded: bool| {
        let mut build_state = initialize_build_with_mode(
            lock.as_deref_mut(),
            no_timing,
            filter,
            show_progress,
            path,
            plain_output,
            warn_error.clone(),
            prod,
            features.clone(),
            crate::config::SourceMapCommand::Build,
        )
        .with_context(|| "Could not initialize build")?;
        build_state.dump = dump.clone();
        build_state.stop_when_recorded = stop_when_recorded;

        match incremental_build(
            lock.as_deref(),
            &mut build_state,
            no_timing,
            true,
            show_progress,
            false,
            plain_output,
        ) {
            Ok(result) => {
                if show_progress {
                    if plain_output {
                        // As watch mode ends its builds.
                        println!("Finished compilation");
                    } else {
                        let timing_total_elapsed = timing_total.elapsed();
                        println!(
                            "\n{}",
                            format_finished_compilation_message(
                                None,
                                result,
                                timed(no_timing, timing_total_elapsed),
                            )
                        );
                    }
                }
                if !check_only {
                    clean::cleanup_after_build(&build_state);
                }
                phase_mark("cleanup-end");
                Ok(build_state)
            }
            Err(e) => {
                if !check_only {
                    clean::cleanup_after_build(&build_state);
                }
                Err(e.or_recorded_meanwhile(|e| anyhow!("{e}")))
            }
        }
    };
    if check_only {
        settled_check(|stop_when_recorded| run(None, stop_when_recorded))
    } else {
        let mut lock = BuildLock::take(path).map_err(could_not_start)?;
        run(Some(&mut lock), false)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fs2::FileExt;
    use std::fs;
    use std::fs::OpenOptions;
    use std::process;
    use std::sync::mpsc;
    use std::thread;
    use tempfile::TempDir;

    #[test]
    fn a_check_starts_again_while_other_builds_run() {
        let checks = |met: usize| {
            let mut stops = Vec::new();
            let result = settled_check(|stop| {
                stops.push(stop);
                if stop && stops.len() <= met {
                    return Err(RecordedMeanwhile.into());
                }
                Ok(stops.len())
            });
            (result.unwrap(), stops)
        };
        assert_eq!(checks(0), (1, vec![true]));
        assert_eq!(checks(2), (3, vec![true; 3]));
        assert_eq!(checks(10), (4, vec![true, true, true, false]));
        // Another error is the result.
        let mut count = 0;
        let error = settled_check(|_| -> Result<()> {
            count += 1;
            Err(anyhow!("a type error"))
        });
        assert_eq!(
            (error.unwrap_err().to_string().as_str(), count),
            ("a type error", 1)
        );
    }

    /// The other half of [`a_check_starts_again_while_other_builds_run`]: a check
    /// sees that a build wrote a record after it read them. It compiles nothing:
    /// a process has one shared type world, which other tests here compile with.
    #[test]
    fn a_check_stops_when_another_build_records_meanwhile() {
        let project = TempDir::new().unwrap();
        fs::create_dir_all(project.path().join("node_modules/@rescript/runtime")).unwrap();
        fs::write(
            project.path().join("rescript.json"),
            r#"{"name": "check", "sources": []}"#,
        )
        .unwrap();
        let mut state = initialize_build_with_mode(
            None,
            true,
            &None,
            false,
            project.path(),
            true,
            None,
            false,
            None,
            SourceMapCommand::Build,
        )
        .unwrap();
        let stops = |state: &BuildCommandState| {
            matches!(
                check_settled(state, true).map_err(|error| error.kind),
                Err(IncrementalBuildErrorKind::RecordedMeanwhile)
            )
        };
        state.stop_when_recorded = true;
        assert!(!stops(&state));
        let record = state_db::PackageState {
            meta: [("key".to_string(), state_db::new_record_id())].into(),
            ..Default::default()
        };
        assert!(state_db::write_record(
            &state.packages["check"],
            None,
            &record
        ));
        assert!(stops(&state));
        state.stop_when_recorded = false;
        assert!(!stops(&state));
    }

    #[test]
    fn build_waits_for_lock_before_initializing() {
        let temp_dir = TempDir::new().expect("temp dir should be created");
        let project_folder = temp_dir.path().to_path_buf();
        let lib_dir = crate::lock::lock_dir(&project_folder);
        let build_lock_path = lib_dir.join("build.lock");
        fs::create_dir_all(&lib_dir).expect("lib directory should be created");
        fs::write(&build_lock_path, process::id().to_string()).expect("lockfile should be written");
        let active_guard = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(lib_dir.join(".build.lock.guard"))
            .expect("guard file should open");
        active_guard
            .lock_exclusive()
            .expect("active build should hold advisory lock");

        let (sender, receiver) = mpsc::channel();
        let build_project_folder = project_folder.clone();
        let build_thread = thread::spawn(move || {
            // This temp project has no config, so initialization would fail immediately
            // if `build` did not wait for the lock first.
            let result = build(
                &None,
                &build_project_folder,
                false,
                true,
                true,
                None,
                false,
                None,
                None,
                false,
            );
            sender.send(result.is_err()).expect("result should be sent");
        });

        assert!(
            receiver.recv_timeout(Duration::from_millis(250)).is_err(),
            "build should wait for build.lock before running initialization"
        );

        drop(active_guard);
        fs::remove_file(&build_lock_path).expect("lockfile should be removed");
        assert!(
            receiver
                .recv_timeout(Duration::from_secs(5))
                .expect("build should finish after lock is removed")
        );
        build_thread.join().expect("build thread should complete");
    }

    #[test]
    fn formats_successful_completion_message() {
        assert_eq!(
            format_finished_compilation_message(
                None,
                CompilationOutcome::Clean,
                Some(Duration::from_millis(1500)),
            ),
            format!("{LINE_CLEAR}{}Finished compilation in 1.50s", CHECKMARK)
        );
    }

    #[test]
    fn formats_warning_completion_message() {
        assert_eq!(
            format_finished_compilation_message(
                Some("incremental"),
                CompilationOutcome::Warnings,
                Some(Duration::from_millis(1500)),
            ),
            format!(
                "{LINE_CLEAR}{}Finished incremental compilation with warnings in 1.50s",
                WARNING
            )
        );
    }

    #[test]
    fn leaves_the_duration_out_under_no_timing() {
        assert_eq!(
            format_finished_compilation_message(
                None,
                CompilationOutcome::Clean,
                timed(true, Duration::from_millis(1500))
            ),
            format!("{LINE_CLEAR}{}Finished compilation", CHECKMARK)
        );
        assert_eq!(
            duration_suffix(timed(false, Duration::from_millis(1500))),
            " in 1.50s"
        );
    }
}
