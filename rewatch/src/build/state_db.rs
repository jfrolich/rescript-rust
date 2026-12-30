//! Per-package build state, in `lib/rescript/rescript.sqlite`.
//!
//! The only things a build keeps on disk besides its JavaScript and the
//! editor's `.compiler.log`:
//!
//! - the compiler identity and configuration hash the package was built with
//!   (see [`super::compiler_info`]): a mismatch cleans the package;
//! - the in-process build record read by [`super::incremental`]: when the
//!   last build started and whether it succeeded, every module's source
//!   paths and the modification time each had when it was read, and
//!   the warnings to report again for modules that are not recompiled;
//! - in the root package's database, the runtime's interfaces as the last
//!   build compiled them (see [`read_runtime_interfaces`]).
//!
//! The database lives in the package's artifact directory, so cleaning a
//! package removes its record with everything else. Any error reading it is treated
//! as "no previous build", which only costs a full rebuild; the writes are
//! not synced to disk for the same reason.

use super::packages::Package;
use super::roots::{Root, Roots};
use ahash::AHashMap;
use rayon::prelude::*;
use rusqlite::{Connection, OpenFlags, OptionalExtension, params};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

pub const DB_FILE: &str = "rescript.sqlite";

/// Bump when the schema changes; an older database is then discarded.
// 19: the database moved from lib/bs to lib/rescript, whose build records
// name no lib/bs or lib/ocaml artifacts.
// 20: PortableRawSignature carries its own file names.
// 21: interface fingerprints and item digests hash the type graph with its
// sharing (`cmi/graph_hash.rs`), no longer the tree it unfolds to: digests
// stored by the earlier algorithm must not be compared with new ones.
// 22: parsed genType flags and declaration-cache availability survive restart.
// 23: an exported record has its tag with its arities, and the tag of a record
// that omits fields has their positions. The compiler's hash did not keep an
// older record out when the first build of a package failed: that one was
// stored without the hash.
// 24: the tag of a record that omits fields has all labels of its type.
// 25: a read of an inline record in a function to inline has the constructor.
// 26: every type node of a stored interface is generic. A lower level made the
// uses of a value of another unit one node.
// 27: the other files that a module's warnings give places in.
// 28: and those that its source map gives positions in.
// 29: a stored interface says whether the facts of the JS backend are known.
// 30: no time at which a module's JavaScript was confirmed, and the time each
// file had that a module's warnings and source map give places in.
const SCHEMA_VERSION: i64 = 30;

const SCHEMA: &str = "
CREATE TABLE meta (key TEXT PRIMARY KEY, value TEXT NOT NULL) WITHOUT ROWID;
CREATE TABLE roots (config TEXT PRIMARY KEY, hash TEXT NOT NULL, layouts TEXT NOT NULL, sources TEXT NOT NULL, texts TEXT);
CREATE TABLE sources (path TEXT PRIMARY KEY, module TEXT NOT NULL) WITHOUT ROWID;
CREATE TABLE modules (
    module TEXT PRIMARY KEY,
    implementation_warnings TEXT,
    interface_warnings TEXT,
    pointed_files TEXT,
    interface_digest INTEGER,
    imports TEXT
) WITHOUT ROWID;
CREATE TABLE parse_warnings (source TEXT PRIMARY KEY, text TEXT NOT NULL) WITHOUT ROWID;
CREATE TABLE deps (source TEXT PRIMARY KEY, mtime INTEGER NOT NULL, deps TEXT NOT NULL, gentype_annotations INTEGER NOT NULL, gentype_declarations INTEGER NOT NULL) WITHOUT ROWID;
CREATE TABLE reads (module TEXT PRIMARY KEY, data TEXT NOT NULL);
CREATE TABLE items (module TEXT PRIMARY KEY, data TEXT NOT NULL);
CREATE TABLE interfaces (module TEXT PRIMARY KEY, hash INTEGER NOT NULL, data BLOB NOT NULL);
CREATE TABLE interface_extras (module TEXT PRIMARY KEY, data BLOB NOT NULL) WITHOUT ROWID;
CREATE TABLE runtime_interfaces (module TEXT PRIMARY KEY, data BLOB NOT NULL) WITHOUT ROWID;
";

pub fn path(package: &Package) -> PathBuf {
    package.get_build_path().join(DB_FILE)
}

/// A module's row: its compile warnings, and what that compile read and published.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct ModuleRow {
    pub implementation_warnings: Option<String>,
    pub interface_warnings: Option<String>,
    /// The other files that these warnings and the module's source maps give places
    /// in, one a line after its modification time (see
    /// `build_types::PointedFile`). `None` for nearly every module of a project
    /// without maps.
    pub pointed_files: Option<String>,
    /// The digest of what other modules can read of this one (see
    /// `ModuleRegistry::interface_digest`).
    pub interface_digest: Option<u64>,
    /// The project modules whose interface the compile read, with the
    /// digest each had then. `None` when unknown.
    pub imports: Option<Imports>,
}

/// A module's recorded imports (see [`ModuleRow::imports`]). Read from the
/// record as text and decoded on first use: most builds look at the imports
/// of few modules, and a large package records ~100k of them.
#[derive(Debug, Clone)]
pub struct Imports {
    text: Option<std::sync::Arc<str>>,
    list: std::sync::OnceLock<Vec<(String, u64)>>,
}

impl Imports {
    pub fn new(list: Vec<(String, u64)>) -> Self {
        Self {
            text: None,
            list: std::sync::OnceLock::from(list),
        }
    }

    fn from_text(text: String) -> Self {
        Self {
            text: Some(text.into()),
            list: std::sync::OnceLock::new(),
        }
    }

    /// Each imported unit with the digest it had.
    pub fn list(&self) -> &[(String, u64)] {
        self.list.get_or_init(|| {
            let text = self.text.as_deref().unwrap_or_default();
            // The record writes this text; a row that does not decode reads
            // as no imports.
            decode_imports(text).unwrap_or_default()
        })
    }

    fn encode(&self) -> String {
        match (&self.text, self.list.get()) {
            (Some(text), None) => text.to_string(),
            _ => self
                .list()
                .iter()
                .map(|(module, digest)| format!("{module}={digest:x}"))
                .collect::<Vec<_>>()
                .join("\n"),
        }
    }
}

impl PartialEq for Imports {
    fn eq(&self, other: &Self) -> bool {
        match (&self.text, &other.text) {
            (Some(a), Some(b)) if self.list.get().is_none() && other.list.get().is_none() => a == b,
            _ => self.list() == other.list(),
        }
    }
}

impl Eq for Imports {}

fn decode_imports(text: &str) -> Option<Vec<(String, u64)>> {
    text.split('\n')
        .filter(|line| !line.is_empty())
        .map(|line| {
            let (module, digest) = line.rsplit_once('=')?;
            Some((module.to_string(), u64::from_str_radix(digest, 16).ok()?))
        })
        .collect()
}

/// Everything recorded for one package.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct PackageState {
    pub meta: BTreeMap<String, String>,
    /// The roots that built the package, always all of them.
    pub roots: Roots,
    /// Source path (relative to the package) to module name.
    pub sources: BTreeMap<PathBuf, String>,
    pub modules: BTreeMap<String, ModuleRow>,
    /// Parse warnings by source file (`Module:impl` / `Module:intf`).
    pub parse_warnings: BTreeMap<String, String>,
    /// The raw module references of each source file (`Module:impl` /
    /// `Module:intf`), with the file's modification time when it was parsed.
    pub deps: BTreeMap<String, SourceDeps>,
    /// Rows to set in the `reads` and `items` tables (see [`UnitReads`] and
    /// [`ItemDigests`]). These are only written, never read with the rest
    /// of the record: a build looks up the few it needs with
    /// [`read_reads`] and [`read_items`].
    pub reads_updates: BTreeMap<String, UnitReads>,
    pub items_updates: BTreeMap<String, ItemDigests>,
    /// The content hash of every module's stored interface (read with the
    /// record; the interfaces themselves with [`read_interfaces`]).
    pub stored_interfaces: BTreeMap<String, u64>,
    /// Stored interfaces to set: module to the content hash and the encoded
    /// interface's extras (`None` for none) and core
    /// (`rescript_compiler::cmi::stored_module::encode_parts`).
    pub interface_updates: BTreeMap<String, StoredInterface>,
    /// Whether `sources`, `modules` and `deps` hold only the rows to set:
    /// every recorded row missing from them is kept (see
    /// `incremental::current_record`).
    pub partial: bool,
}

impl PackageState {
    /// The id the record had when it was read (see [`record_id`]).
    pub fn record_id(&self) -> Option<&str> {
        self.meta.get(META_RECORD_ID).map(String::as_str)
    }

    /// Which text the recorded compile of each module was of: the module after
    /// a digest of the paths and times of its sources and of whether it
    /// compiled. A module that moved keeps its time, and those that import it
    /// name its new path. Whether its interface changed is not kept, so all that
    /// import it count as compiled elsewhere too (see
    /// `incremental::compiled_elsewhere`).
    /// Cost: O(modules and sources of the package).
    pub fn texts(&self) -> impl Iterator<Item = (&String, String)> {
        let mut paths: AHashMap<&String, Vec<&Path>> = AHashMap::new();
        for (path, module) in &self.sources {
            paths.entry(module).or_default().push(path);
        }
        self.modules.iter().map(move |(module, row)| {
            let mut hasher = blake3::Hasher::new();
            for kind in ["impl", "intf"] {
                let source = self.deps.get(&format!("{module}:{kind}"));
                hasher.update(&source.map_or(-1, |source| source.mtime).to_le_bytes());
            }
            for path in paths.get(module).into_iter().flatten() {
                hasher.update(path.to_string_lossy().as_bytes());
                hasher.update(b"\n");
            }
            hasher.update(&[u8::from(row.interface_digest.is_some())]);
            let digest = hasher.finalize().to_hex();
            (module, format!("{} {module}", &digest[..16]))
        })
    }

    /// Whether this is what a clean leaves (see
    /// `compiler_info::verify_compiler_info_with`): the roots, and no build.
    pub fn is_cleaned(&self) -> bool {
        self.sources.is_empty()
            && self
                .meta
                .keys()
                .all(|key| key == META_GENTYPE || key == META_RECORD_ID)
    }
}

/// A stored interface to write: its content hash, encoded extras (`None` for
/// none) and encoded core.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StoredInterface {
    pub hash: u64,
    pub extras: Option<Vec<u8>>,
    pub core: Vec<u8>,
}

impl StoredInterface {
    /// The interface encoded as `extras` (`None` for none) and `core`, with
    /// its content hash.
    pub fn new(extras: Option<Vec<u8>>, core: Vec<u8>) -> Self {
        let mut hasher = blake3::Hasher::new();
        hasher.update(&core);
        if let Some(extras) = &extras {
            hasher.update(extras);
        }
        let hash = hasher.finalize();
        let hash = u64::from_le_bytes(hash.as_bytes()[..8].try_into().expect("8 bytes"));
        Self { hash, extras, core }
    }
}

/// What a module's compile read of each unit: the digest of the items read
/// when it was compiled, and their keys.
pub type UnitReads = BTreeMap<String, (u64, Vec<String>)>;

/// A module's item digests, by item key.
pub type ItemDigests = BTreeMap<String, u64>;

fn encode_reads(reads: &UnitReads) -> String {
    reads
        .iter()
        .map(|(unit, (digest, keys))| format!("{unit}\t{digest:x}\t{}", keys.join(",")))
        .collect::<Vec<_>>()
        .join("\n")
}

fn decode_reads(text: &str) -> Option<UnitReads> {
    text.split('\n')
        .filter(|line| !line.is_empty())
        .map(|line| {
            let mut parts = line.splitn(3, '\t');
            let unit = parts.next()?.to_string();
            let digest = u64::from_str_radix(parts.next()?, 16).ok()?;
            let keys = parts
                .next()?
                .split(',')
                .filter(|key| !key.is_empty())
                .map(str::to_string)
                .collect();
            Some((unit, (digest, keys)))
        })
        .collect()
}

fn encode_items(items: &ItemDigests) -> String {
    items
        .iter()
        .map(|(key, digest)| format!("{key}\t{digest:x}"))
        .collect::<Vec<_>>()
        .join("\n")
}

fn decode_items(text: &str) -> Option<ItemDigests> {
    text.split('\n')
        .filter(|line| !line.is_empty())
        .map(|line| {
            let (key, digest) = line.split_once('\t')?;
            Some((key.to_string(), u64::from_str_radix(digest, 16).ok()?))
        })
        .collect()
}

/// The `data` column of `table` for each of `modules` that has a row, in
/// `modules` order.
fn read_data_rows<T, C>(package: &Package, table: &str, modules: &[&str]) -> C
where
    T: rusqlite::types::FromSql,
    C: FromIterator<(String, T)>,
{
    let Some(conn) = open_existing(&path(package)) else {
        return std::iter::empty().collect();
    };
    let Ok(mut stmt) = conn.prepare(&format!("SELECT data FROM {table} WHERE module = ?1")) else {
        return std::iter::empty().collect();
    };
    modules
        .iter()
        .filter_map(|module| {
            let data: T = stmt.query_row(params![module], |row| row.get(0)).ok()?;
            Some((module.to_string(), data))
        })
        .collect()
}

/// The recorded reads of the given modules of the package.
pub fn read_reads(package: &Package, modules: &[&str]) -> BTreeMap<String, UnitReads> {
    read_data_rows::<String, BTreeMap<_, _>>(package, "reads", modules)
        .into_iter()
        .filter_map(|(module, data)| Some((module, decode_reads(&data)?)))
        .collect()
}

/// The encoded extras of the given modules' stored interfaces, for those
/// that have any.
pub fn read_interface_extras(package: &Package, modules: &[&str]) -> AHashMap<String, Vec<u8>> {
    // One scan of the table is cheaper than a lookup per module when most
    // rows are wanted, as for a build loading a large dependency closure.
    let Some(conn) = open_existing(&path(package)) else {
        return AHashMap::new();
    };
    let wanted: ahash::AHashSet<&str> = modules.iter().copied().collect();
    let Ok(mut stmt) = conn.prepare("SELECT module, data FROM interface_extras") else {
        return AHashMap::new();
    };
    let Ok(mut rows) = stmt.query([]) else {
        return AHashMap::new();
    };
    let mut found = AHashMap::new();
    while let Ok(Some(row)) = rows.next() {
        let Ok(module) = row.get_ref(0).and_then(|value| Ok(value.as_str()?.to_string())) else {
            continue;
        };
        if wanted.contains(module.as_str())
            && let Ok(data) = row.get::<_, Vec<u8>>(1)
        {
            found.insert(module, data);
        }
    }
    found
}

/// Reads the cores of a package's stored interfaces one at a time, on
/// demand, from one connection opened on first use: a build reads only the
/// ones its compiles look up (see `ModuleRegistry::register_stored_parts`).
pub struct InterfaceCores {
    path: PathBuf,
    conn: std::sync::Mutex<Option<Connection>>,
}

impl InterfaceCores {
    pub fn new(package: &Package) -> Self {
        Self {
            path: path(package),
            conn: std::sync::Mutex::new(None),
        }
    }

    /// The core of `module`'s stored interface, `None` when there is none.
    pub fn read(&self, module: &str) -> Option<Vec<u8>> {
        let mut conn = self.conn.lock().unwrap();
        if conn.is_none() {
            *conn = Some(open_existing(&self.path)?);
        }
        let conn = conn.as_ref()?;
        let mut stmt = conn
            .prepare_cached("SELECT data FROM interfaces WHERE module = ?1")
            .ok()?;
        stmt.query_row(params![module], |row| row.get(0)).ok()
    }
}

/// The recorded item digests of the given modules of the package.
pub fn read_items(package: &Package, modules: &[&str]) -> BTreeMap<String, ItemDigests> {
    read_data_rows::<String, BTreeMap<_, _>>(package, "items", modules)
        .into_iter()
        .filter_map(|(module, data)| Some((module, decode_items(&data)?)))
        .collect()
}

/// A source file's module references, valid while its modification time is
/// unchanged.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct SourceDeps {
    pub mtime: i64,
    pub deps: Vec<String>,
    pub gentype_annotations: bool,
    pub gentype_declarations: bool,
}

pub const META_BUILD_STARTED_AT: &str = "build_started_at";
pub const META_BUILD_OK: &str = "build_ok";
/// The extension of the files genType writes, empty without genType (see
/// `roots::Roots::gentype`).
const META_GENTYPE: &str = "gentype_extension";
/// The identity of the record: a new random one whenever a build writes the
/// record, so an unchanged id says that no other build wrote it since it was
/// read. A start time cannot say that: two builds can start in one clock tick,
/// or with the clock set back.
pub const META_RECORD_ID: &str = "record_id";

/// The modules last compiled by a build that does not own the package (see
/// `packages::Package::is_local_dep`), one per line.
pub const META_COMPILED_UNOWNED: &str = "compiled_unowned";

/// An id no other record has: 128 bits. It stays in the build state, which is
/// not published, and enters only the digest of the ids in the root package's
/// record (`incremental::seal_records`), no digest of an interface or output.
/// Cost: O(1).
pub fn new_record_id() -> String {
    use std::hash::BuildHasher;
    // A thread's first `RandomState` has 128 bits from the system's random
    // source as its keys, and each later one other keys counted up from those.
    let half = || {
        std::collections::hash_map::RandomState::new()
            .hash_one((SystemTime::now(), std::process::id()))
    };
    format!("{:016x}{:016x}", half(), half())
}

/// The id of the package's record, `None` when there is no readable one.
/// Cost: O(1), one row read.
pub fn record_id(package: &Package) -> Option<String> {
    let conn = open_existing(&path(package))?;
    conn.query_row(
        "SELECT value FROM meta WHERE key = ?1",
        params![META_RECORD_ID],
        |row| row.get(0),
    )
    .optional()
    .ok()?
}

/// Run SQLite's process-wide initialization once, before any connection is
/// opened. Opening the per-package databases from several worker threads at
/// once could otherwise race inside `sqlite3_initialize` and crash (a null
/// mutex in `sqlite3_mutex_alloc`).
fn ensure_sqlite_initialized() {
    static INIT: std::sync::Once = std::sync::Once::new();
    INIT.call_once(|| {
        let _ = Connection::open_in_memory();
    });
}

fn open_existing(path: &Path) -> Option<Connection> {
    ensure_sqlite_initialized();
    let conn = Connection::open_with_flags(
        path,
        OpenFlags::SQLITE_OPEN_READ_ONLY | OpenFlags::SQLITE_OPEN_NO_MUTEX,
    )
    .ok()?;
    let version: i64 = conn.query_row("PRAGMA user_version", [], |row| row.get(0)).ok()?;
    (version == SCHEMA_VERSION).then_some(conn)
}

/// Take back what a build that was killed had written of its record. SQLite
/// keeps the pages from before in a journal beside the database, and a reader
/// that cannot write can neither use the journal nor read the database: the
/// package would have no record, and the outputs only it names would stay for
/// ever. The caller holds the package's lock, so no build is writing the
/// journal. Cost: one file system call when there is no journal.
pub fn recover(package: &Package) {
    let db = path(package);
    let mut journal = db.clone().into_os_string();
    journal.push("-journal");
    let journal = PathBuf::from(journal);
    if crate::helpers::wrong(54) || !journal.exists() {
        return;
    }
    if !db.exists() {
        // Of a database that was removed: SQLite would apply it to the next.
        let _ = std::fs::remove_file(&journal);
        return;
    }
    ensure_sqlite_initialized();
    // The first read rolls the journal back.
    let rolled_back = Connection::open_with_flags(
        &db,
        OpenFlags::SQLITE_OPEN_READ_WRITE | OpenFlags::SQLITE_OPEN_NO_MUTEX,
    )
    .and_then(|conn| conn.query_row("PRAGMA user_version", [], |row| row.get::<_, i64>(0)));
    log::debug!(
        "A build was killed while it recorded {}: {rolled_back:?}",
        package.name
    );
}

#[cfg(test)]
fn open_for_write(package: &Package) -> rusqlite::Result<Connection> {
    open_path_for_write(&path(package))
}

fn open_path_for_write(path: &Path) -> rusqlite::Result<Connection> {
    ensure_sqlite_initialized();
    if let Some(parent) = path.parent() {
        let _ = std::fs::create_dir_all(parent);
    }
    let mut conn = Connection::open(path)?;
    let version: i64 = conn.query_row("PRAGMA user_version", [], |row| row.get(0))?;
    if version != SCHEMA_VERSION {
        drop(conn);
        let _ = std::fs::remove_file(path);
        conn = Connection::open(path)?;
        // Larger pages: rows hold encoded interfaces of several KB, and a
        // build writes tens of MB, which 4 KB pages split into many more
        // pages and writes. Takes effect only before the first table.
        conn.pragma_update(None, "page_size", 16384)?;
        // One transaction: each statement on its own would create and
        // delete the rollback journal, once per table.
        conn.execute_batch(&format!(
            "BEGIN;\n{SCHEMA}\nPRAGMA user_version = {SCHEMA_VERSION};\nCOMMIT;"
        ))?;
    }
    // A lost write only costs a rebuild, so don't wait for the disk.
    conn.pragma_update(None, "synchronous", "OFF")?;
    // A record write is one transaction of up to tens of MB; with SQLite's
    // default 2 MB page cache, dirty pages spill to the file mid-transaction
    // and are written again on commit.
    conn.pragma_update(None, "cache_size", -262_144)?;
    Ok(conn)
}

/// The package's metadata (compiler identity and build record), `None` when
/// there is no readable database.
pub fn read_meta(package: &Package) -> Option<BTreeMap<String, String>> {
    let conn = open_existing(&path(package))?;
    read_meta_from(&conn).ok()
}

fn read_meta_from(conn: &Connection) -> rusqlite::Result<BTreeMap<String, String>> {
    let mut stmt = conn.prepare("SELECT key, value FROM meta")?;
    let rows = stmt.query_map([], |row| Ok((row.get(0)?, row.get(1)?)))?;
    rows.collect()
}

/// The recorded roots of the package, none when there is no readable database.
pub fn read_roots(package: &Package) -> Roots {
    open_existing(&path(package))
        .and_then(|conn| read_roots_from(&conn, &read_meta_from(&conn).ok()?).ok())
        .unwrap_or_default()
}

fn read_roots_from(conn: &Connection, meta: &BTreeMap<String, String>) -> rusqlite::Result<Roots> {
    let mut stmt = conn.prepare("SELECT config, hash, layouts, sources, texts FROM roots")?;
    let rows = stmt.query_map([], |row| {
        Ok((
            row.get(0)?,
            Root {
                hash: row.get(1)?,
                layouts: row.get(2)?,
                sources: row.get(3)?,
                texts: row.get(4)?,
            },
        ))
    })?;
    Ok(Roots {
        rows: rows.collect::<rusqlite::Result<_>>()?,
        gentype: meta
            .get(META_GENTYPE)
            .filter(|value| !value.is_empty())
            .cloned(),
    })
}

/// Everything recorded for the package, `None` when there is no readable
/// database.
pub fn read(package: &Package) -> Option<PackageState> {
    let db = path(package);
    let conn = open_existing(&db)?;
    let db = db.as_path();
    // The large tables are read on their own connections in parallel: a big
    // package's record is thousands of rows in each.
    let ((meta_sources_warnings, modules), (deps, stored_interfaces)) = rayon::join(
        || {
            rayon::join(
                move || -> rusqlite::Result<_> {
                    let meta = read_meta_from(&conn)?;
                    let roots = read_roots_from(&conn, &meta)?;
                    Ok((
                        (meta, roots),
                        read_sources(&conn)?,
                        read_parse_warnings(&conn)?,
                    ))
                },
                || on_own_connection(db, read_modules),
            )
        },
        || {
            rayon::join(
                || on_own_connection(db, read_deps),
                || on_own_connection(db, read_stored_interface_hashes),
            )
        },
    );
    let ((meta, roots), sources, parse_warnings) = meta_sources_warnings.ok()?;
    Some(PackageState {
        meta,
        roots,
        sources,
        modules: modules.ok()?,
        parse_warnings,
        deps: deps.ok()?,
        stored_interfaces: stored_interfaces.ok()?,
        ..PackageState::default()
    })
}

fn on_own_connection<T>(
    db: &Path,
    read: impl FnOnce(&Connection) -> rusqlite::Result<T>,
) -> rusqlite::Result<T> {
    let conn = open_existing(db).ok_or(rusqlite::Error::InvalidQuery)?;
    read(&conn)
}

fn read_sources(conn: &Connection) -> rusqlite::Result<BTreeMap<PathBuf, String>> {
    let mut sources = BTreeMap::new();
    let mut stmt = conn.prepare("SELECT path, module FROM sources")?;
    for row in stmt.query_map([], |row| Ok((row.get::<_, String>(0)?, row.get::<_, String>(1)?)))? {
        let (path, module) = row?;
        sources.insert(PathBuf::from(path), module);
    }
    Ok(sources)
}

fn read_modules(conn: &Connection) -> rusqlite::Result<BTreeMap<String, ModuleRow>> {
    let mut modules = BTreeMap::new();
    let mut stmt = conn.prepare(
        "SELECT module, implementation_warnings, interface_warnings,
                interface_digest, imports, pointed_files FROM modules",
    )?;
    for row in stmt.query_map([], |row| {
        Ok((
            row.get::<_, String>(0)?,
            ModuleRow {
                implementation_warnings: row.get(1)?,
                interface_warnings: row.get(2)?,
                interface_digest: row.get::<_, Option<i64>>(3)?.map(|digest| digest as u64),
                imports: row.get::<_, Option<String>>(4)?.map(Imports::from_text),
                pointed_files: row.get(5)?,
            },
        ))
    })? {
        let (module, row) = row?;
        modules.insert(module, row);
    }
    Ok(modules)
}

fn read_parse_warnings(conn: &Connection) -> rusqlite::Result<BTreeMap<String, String>> {
    let mut parse_warnings = BTreeMap::new();
    let mut stmt = conn.prepare("SELECT source, text FROM parse_warnings")?;
    for row in stmt.query_map([], |row| Ok((row.get::<_, String>(0)?, row.get::<_, String>(1)?)))? {
        let (source, text) = row?;
        parse_warnings.insert(source, text);
    }
    Ok(parse_warnings)
}

fn read_deps(conn: &Connection) -> rusqlite::Result<BTreeMap<String, SourceDeps>> {
    let mut deps = BTreeMap::new();
    let mut stmt = conn.prepare(
        "SELECT source, mtime, deps, gentype_annotations, gentype_declarations FROM deps",
    )?;
    for row in stmt.query_map([], |row| {
        Ok((
            row.get::<_, String>(0)?,
            row.get::<_, i64>(1)?,
            row.get::<_, String>(2)?,
            row.get::<_, bool>(3)?,
            row.get::<_, bool>(4)?,
        ))
    })? {
        let (source, mtime, text, gentype_annotations, gentype_declarations) = row?;
        let deps_list = text
            .split('\n')
            .filter(|dep| !dep.is_empty())
            .map(str::to_string)
            .collect();
        deps.insert(
            source,
            SourceDeps {
                mtime,
                deps: deps_list,
                gentype_annotations,
                gentype_declarations,
            },
        );
    }
    Ok(deps)
}

fn read_stored_interface_hashes(conn: &Connection) -> rusqlite::Result<BTreeMap<String, u64>> {
    let mut stored_interfaces = BTreeMap::new();
    let mut stmt = conn.prepare("SELECT module, hash FROM interfaces")?;
    for row in stmt.query_map([], |row| Ok((row.get::<_, String>(0)?, row.get::<_, i64>(1)?)))? {
        let (module, digest) = row?;
        stored_interfaces.insert(module, digest as u64);
    }
    Ok(stored_interfaces)
}

/// The metadata key of the runtime interfaces' key (see
/// [`read_runtime_interfaces`]).
const META_RUNTIME_KEY: &str = "runtime_key";

/// The runtime's interfaces stored in the database at `db` (the root
/// package's), by module, when they were stored under `key`: a digest of the
/// runtime's sources and of the compiler, so they stand in for compiling the
/// runtime. `None` when there are none for `key`.
pub fn read_runtime_interfaces(db: &Path, key: &str) -> Option<Vec<(String, Vec<u8>)>> {
    let conn = open_existing(db)?;
    let stored: String = conn
        .query_row(
            "SELECT value FROM meta WHERE key = ?1",
            params![META_RUNTIME_KEY],
            |row| row.get(0),
        )
        .ok()?;
    if stored != key {
        return None;
    }
    let mut stmt = conn.prepare("SELECT module, data FROM runtime_interfaces").ok()?;
    let rows = stmt
        .query_map([], |row| Ok((row.get(0)?, row.get(1)?)))
        .ok()?
        .collect::<rusqlite::Result<Vec<_>>>()
        .ok()?;
    (!rows.is_empty()).then_some(rows)
}

/// Replace the runtime interfaces stored in the database at `db` with
/// `interfaces`, under `key` (see [`read_runtime_interfaces`]). A failure
/// only costs compiling the runtime again, so it is not reported.
pub fn write_runtime_interfaces(db: &Path, key: &str, interfaces: &[(String, Vec<u8>)]) {
    let write = || -> rusqlite::Result<()> {
        let mut conn = open_path_for_write(db)?;
        conn.busy_timeout(Duration::from_secs(1))?;
        let tx = conn.transaction()?;
        tx.execute("DELETE FROM runtime_interfaces", [])?;
        {
            let mut insert = tx.prepare("INSERT INTO runtime_interfaces (module, data) VALUES (?1, ?2)")?;
            for (module, data) in interfaces {
                insert.execute(params![module, data])?;
            }
        }
        tx.execute(
            "INSERT OR REPLACE INTO meta (key, value) VALUES (?1, ?2)",
            params![META_RUNTIME_KEY, key],
        )?;
        tx.commit()
    };
    if let Err(err) = write() {
        log::debug!(
            "Could not store the runtime interfaces in {}: {err}",
            db.display()
        );
    }
}

/// Set the given metadata keys; a build writes them with its record.
#[cfg(test)]
pub fn write_meta(package: &Package, entries: &[(&str, String)]) {
    let conn = open_for_write(package).expect("database should open");
    for (key, value) in entries {
        conn.execute("INSERT OR REPLACE INTO meta (key, value) VALUES (?1, ?2)", params![key, value])
            .expect("metadata should be written");
    }
}

/// Whether [`write_record`] has anything to write: `new` differs from
/// `previous`, the record it replaces. Cost: O(rows of the record), or O(rows
/// that changed) for a partial one.
pub fn differs(previous: &PackageState, new: &PackageState) -> bool {
    let partial = new.partial;
    let rows_unchanged = if partial {
        new.sources.is_empty() && new.modules.is_empty() && new.deps.is_empty()
    } else {
        previous.sources == new.sources
            && previous.modules == new.modules
            && previous.deps == new.deps
    };
    // A partial record of a build that changed nothing keeps the recorded
    // build start, so a no-op build writes nothing.
    !(rows_unchanged
        && previous.roots == new.roots
        && previous.parse_warnings == new.parse_warnings
        && new.reads_updates.is_empty()
        && new.items_updates.is_empty()
        && new.interface_updates.is_empty()
        && new.meta.iter().all(|(key, value)| {
            previous.meta.get(key) == Some(value) || (partial && key == META_BUILD_STARTED_AT)
        }))
}

/// Replace the package's build record with `new`, writing only the rows that
/// differ from `previous` (what was read at the start of the build). Without
/// one, as in the retry with source locations, it is compared with what is
/// stored: the rows of a source that is gone must not stay. Metadata keys not in
/// `new` are kept. The caller holds the package's lock since it read `previous`,
/// so the stored record is still that one. Returns whether the record is now
/// `new`: writing fails on a full disk.
#[must_use = "a record that was not written says nothing of this build"]
pub fn write_record(
    package: &Package,
    previous: Option<&PackageState>,
    new: &PackageState,
) -> bool {
    let stored;
    let previous = match previous {
        Some(previous) => previous,
        None => {
            stored = read(package).unwrap_or_default();
            &stored
        }
    };
    if !differs(previous, new) {
        return true;
    }
    let written = write_rows(&path(package), previous, new);
    if let Err(err) = &written {
        log::error!(
            "Could not record the build state of {}: {err}",
            package.name
        );
        // A half-known record is worse than none.
        let _ = std::fs::remove_file(path(package));
    }
    written.is_ok()
}

/// Put `new` in the place of the package's whole database, in one step: a build
/// killed at any moment leaves the old record or the new one. Returns whether it
/// did; the old record stays when it did not. The caller holds the package's lock.
pub fn replace_record(package: &Package, new: &PackageState) -> bool {
    let db = path(package);
    let next = db.with_extension("next");
    // Of a build that was killed here.
    let _ = std::fs::remove_file(&next);
    let replaced = write_rows(&next, &PackageState::default(), new)
        .map_err(anyhow::Error::from)
        .and_then(|()| Ok(std::fs::rename(&next, &db)?));
    if let Err(err) = &replaced {
        log::debug!("Could not replace the record of {}: {err}", package.name);
    }
    replaced.is_ok()
}

/// Write the rows of `new` that differ from `previous`, which is what the
/// database at `db` holds, in one transaction. Cost: O(rows of the record), or
/// O(rows that changed) for a partial one.
fn write_rows(db: &Path, previous: &PackageState, new: &PackageState) -> rusqlite::Result<()> {
    let partial = new.partial;
    // Encode the rows to set up front, in parallel: the transaction below
    // runs on one thread, and a large package sets ~100k rows.
    let reads: Vec<(&String, String)> = new
        .reads_updates
        .par_iter()
        .map(|(module, reads)| (module, encode_reads(reads)))
        .collect();
    let items: Vec<(&String, String)> = new
        .items_updates
        .par_iter()
        .map(|(module, items)| (module, encode_items(items)))
        .collect();
    let module_rows = changed_rows(&previous.modules, &new.modules, |row| {
        row.imports.as_ref().map(Imports::encode)
    });
    let deps_rows = changed_rows(&previous.deps, &new.deps, |row| row.deps.join("\n"));
    let mut conn = open_path_for_write(db)?;
    let tx = conn.transaction()?;
    {
        let mut set_meta =
            tx.prepare("INSERT OR REPLACE INTO meta (key, value) VALUES (?1, ?2)")?;
        for (key, value) in &new.meta {
            if previous.meta.get(key) != Some(value) {
                set_meta.execute(params![key, value])?;
            }
        }

        if previous.roots.gentype != new.roots.gentype {
            set_meta.execute(params![
                META_GENTYPE,
                new.roots.gentype.as_deref().unwrap_or_default()
            ])?;
        }
        if !new.meta.contains_key(META_RECORD_ID) {
            set_meta.execute(params![META_RECORD_ID, new_record_id()])?;
        }

        let mut delete_root = tx.prepare("DELETE FROM roots WHERE config = ?1")?;
        let mut set_root = tx.prepare(
            "INSERT OR REPLACE INTO roots (config, hash, layouts, sources, texts) VALUES (?1, ?2, ?3, ?4, ?5)",
        )?;
        sync_rows(
            &previous.roots.rows,
            &new.roots.rows,
            false,
            |config| delete_root.execute(params![config]).map(drop),
            |config, root| {
                set_root
                    .execute(params![
                        config,
                        root.hash,
                        root.layouts,
                        root.sources,
                        root.texts
                    ])
                    .map(drop)
            },
        )?;

        let mut delete_source = tx.prepare("DELETE FROM sources WHERE path = ?1")?;
        let mut set_source =
            tx.prepare("INSERT OR REPLACE INTO sources (path, module) VALUES (?1, ?2)")?;
        sync_rows(
            &previous.sources,
            &new.sources,
            partial,
            |path| {
                delete_source
                    .execute(params![path.to_string_lossy()])
                    .map(drop)
            },
            |path, module| {
                set_source
                    .execute(params![path.to_string_lossy(), module])
                    .map(drop)
            },
        )?;

        let mut set_reads =
            tx.prepare("INSERT OR REPLACE INTO reads (module, data) VALUES (?1, ?2)")?;
        for (module, reads) in &reads {
            set_reads.execute(params![module, reads])?;
        }
        let mut set_items =
            tx.prepare("INSERT OR REPLACE INTO items (module, data) VALUES (?1, ?2)")?;
        for (module, items) in &items {
            set_items.execute(params![module, items])?;
        }
        let mut set_interface = tx.prepare(
            "INSERT OR REPLACE INTO interfaces (module, hash, data) VALUES (?1, ?2, ?3)",
        )?;
        let mut set_extras =
            tx.prepare("INSERT OR REPLACE INTO interface_extras (module, data) VALUES (?1, ?2)")?;
        let mut delete_extras = tx.prepare("DELETE FROM interface_extras WHERE module = ?1")?;
        for (module, interface) in &new.interface_updates {
            set_interface.execute(params![module, interface.hash as i64, interface.core])?;
            match &interface.extras {
                Some(extras) => set_extras.execute(params![module, extras])?,
                None => delete_extras.execute(params![module])?,
            };
        }
        let mut delete_interface = tx.prepare("DELETE FROM interfaces WHERE module = ?1")?;
        let mut delete_reads = tx.prepare("DELETE FROM reads WHERE module = ?1")?;
        let mut delete_items = tx.prepare("DELETE FROM items WHERE module = ?1")?;
        let mut delete_module = tx.prepare("DELETE FROM modules WHERE module = ?1")?;
        let mut set_module = tx.prepare(
            "INSERT OR REPLACE INTO modules
             (module, implementation_warnings, interface_warnings,
              interface_digest, imports, pointed_files)
             VALUES (?1, ?2, ?3, ?4, ?5, ?6)",
        )?;
        sync_encoded_rows(
            &previous.modules,
            &new.modules,
            &module_rows,
            partial,
            |module| {
                delete_interface.execute(params![module])?;
                delete_extras.execute(params![module])?;
                delete_reads.execute(params![module])?;
                delete_items.execute(params![module])?;
                delete_module.execute(params![module]).map(drop)
            },
            |module, row, imports| {
                set_module
                    .execute(params![
                        module,
                        row.implementation_warnings,
                        row.interface_warnings,
                        row.interface_digest.map(|digest| digest as i64),
                        imports,
                        row.pointed_files
                    ])
                    .map(drop)
            },
        )?;

        let mut delete_warning = tx.prepare("DELETE FROM parse_warnings WHERE source = ?1")?;
        let mut set_warning =
            tx.prepare("INSERT OR REPLACE INTO parse_warnings (source, text) VALUES (?1, ?2)")?;
        sync_rows(
            &previous.parse_warnings,
            &new.parse_warnings,
            false,
            |source| delete_warning.execute(params![source]).map(drop),
            |source, text| set_warning.execute(params![source, text]).map(drop),
        )?;

        let mut delete_deps = tx.prepare("DELETE FROM deps WHERE source = ?1")?;
        let mut set_deps =
            tx.prepare("INSERT OR REPLACE INTO deps (source, mtime, deps, gentype_annotations, gentype_declarations) VALUES (?1, ?2, ?3, ?4, ?5)")?;
        sync_encoded_rows(
            &previous.deps,
            &new.deps,
            &deps_rows,
            partial,
            |source| delete_deps.execute(params![source]).map(drop),
            |source, row, deps| {
                set_deps
                    .execute(params![
                        source,
                        row.mtime,
                        deps,
                        row.gentype_annotations,
                        row.gentype_declarations
                    ])
                    .map(drop)
            },
        )?;
    }
    tx.commit()
}

/// The rows of `new` that differ from `previous`, in key order, each with
/// `encode` of it.
fn changed_rows<'a, K, V, E>(
    previous: &BTreeMap<K, V>,
    new: &'a BTreeMap<K, V>,
    encode: impl Fn(&V) -> E + Sync,
) -> Vec<(&'a K, &'a V, E)>
where
    K: Ord + Sync,
    V: PartialEq + Sync,
    E: Send,
{
    new.par_iter()
        .filter(|(key, value)| previous.get(*key) != Some(*value))
        .map(|(key, value)| (key, value, encode(value)))
        .collect()
}

/// [`sync_rows`] with the rows to set already found and encoded by
/// [`changed_rows`].
fn sync_encoded_rows<K: Ord, V, E>(
    previous: &BTreeMap<K, V>,
    new: &BTreeMap<K, V>,
    changed: &[(&K, &V, E)],
    partial: bool,
    mut delete: impl FnMut(&K) -> rusqlite::Result<()>,
    mut set: impl FnMut(&K, &V, &E) -> rusqlite::Result<()>,
) -> rusqlite::Result<()> {
    for key in previous.keys() {
        if !partial && !new.contains_key(key) {
            delete(key)?;
        }
    }
    for (key, value, encoded) in changed {
        set(key, value, encoded)?;
    }
    Ok(())
}

/// Delete the rows of `previous` missing from `new` and set the rows of
/// `new` that differ.
fn sync_rows<K: Ord, V: PartialEq>(
    previous: &BTreeMap<K, V>,
    new: &BTreeMap<K, V>,
    partial: bool,
    mut delete: impl FnMut(&K) -> rusqlite::Result<()>,
    mut set: impl FnMut(&K, &V) -> rusqlite::Result<()>,
) -> rusqlite::Result<()> {
    for key in previous.keys() {
        if !partial && !new.contains_key(key) {
            delete(key)?;
        }
    }
    for (key, value) in new {
        if previous.get(key) != Some(value) {
            set(key, value)?;
        }
    }
    Ok(())
}

pub fn nanos_from_time(time: SystemTime) -> i64 {
    time.duration_since(UNIX_EPOCH)
        .map(|since| since.as_nanos().min(i64::MAX as u128) as i64)
        .unwrap_or(0)
}

pub fn time_from_nanos(nanos: i64) -> Option<SystemTime> {
    u64::try_from(nanos)
        .ok()
        .and_then(|nanos| UNIX_EPOCH.checked_add(Duration::from_nanos(nanos)))
}

/// Recorded time metadata, e.g. [`META_BUILD_STARTED_AT`].
pub fn meta_time(meta: &BTreeMap<String, String>, key: &str) -> Option<SystemTime> {
    meta.get(key)?.parse().ok().and_then(time_from_nanos)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::build::packages::Namespace;
    use crate::config;
    use ahash::AHashSet;
    use tempfile::TempDir;

    fn test_package(root: &Path) -> Package {
        let config_path = root.join("rescript.json");
        std::fs::write(&config_path, r#"{"name":"pkg"}"#).unwrap();
        Package {
            prebuilt: false,
            check_only: false,
            import_name: "pkg".to_string(),
            name: "pkg".to_string(),
            config: config::tests::create_config(config::tests::CreateConfigArgs {
                name: "pkg".to_string(),
                bs_deps: vec![],
                build_dev_deps: vec![],
                allowed_dependents: None,
                path: config_path,
            }),
            source_folders: AHashSet::new(),
            source_files: None,
            namespace: Namespace::NoNamespace,
            modules: None,
            path: root.to_path_buf(),
            dirs: None,
            gentype_dirs: None,
            gentype_outputs: None,
            is_local_dep: true,
            is_root: true,
        }
    }

    fn state(js: u64, warning: Option<&str>) -> PackageState {
        let mut state = PackageState::default();
        state.meta.insert(META_BUILD_OK.to_string(), "1".to_string());
        state.sources.insert(PathBuf::from("src/A.res"), "A".to_string());
        state.sources.insert(PathBuf::from("src/A.resi"), "A".to_string());
        state.modules.insert(
            "A".to_string(),
            ModuleRow {
                implementation_warnings: warning.map(str::to_string),
                interface_warnings: None,
                pointed_files: warning.map(|_| "1 /src/B.res\n2 /src/C.res".to_string()),
                interface_digest: Some(u64::MAX - js),
                imports: Some(Imports::new(vec![
                    ("B".to_string(), js),
                    ("C".to_string(), u64::MAX),
                ])),
            },
        );
        state
    }

    fn read_without_id(package: &Package) -> Option<PackageState> {
        let mut state = read(package)?;
        assert!(state.meta.remove(META_RECORD_ID).is_some());
        Some(state)
    }

    /// Another text is another time or path of either source, and a module that
    /// did not compile is not of the same text as one that did.
    #[test]
    fn the_text_of_a_module_is_its_sources_and_whether_it_compiled() {
        let built = || {
            let mut state = state(1, None);
            for (key, mtime) in [("A:impl", 1), ("A:intf", 2)] {
                state.deps.entry(key.to_string()).or_default().mtime = mtime;
            }
            state
        };
        let text =
            |state: &PackageState| state.texts().find(|(module, _)| *module == "A").unwrap().1;
        let before = text(&built());
        assert_eq!(text(&built()), before);
        let changes: [fn(&mut PackageState); 4] = [
            |state| state.deps.get_mut("A:impl").unwrap().mtime = 3,
            |state| state.deps.get_mut("A:intf").unwrap().mtime = 3,
            |state| {
                let module = state.sources.remove(Path::new("src/A.res")).unwrap();
                state
                    .sources
                    .insert(PathBuf::from("src/moved/A.res"), module);
            },
            |state| state.modules.get_mut("A").unwrap().interface_digest = None,
        ];
        for (index, change) in changes.into_iter().enumerate() {
            let mut state = built();
            change(&mut state);
            assert_ne!(text(&state), before, "change {index}");
        }
    }

    /// The old record stays readable until the new one is complete.
    #[test]
    fn a_replaced_record_holds_only_the_new_rows() {
        let dir = TempDir::new().unwrap();
        let package = test_package(dir.path());
        assert!(write_record(&package, None, &state(1, Some("warning"))));
        let next = path(&package).with_extension("next");
        std::fs::create_dir(&next).unwrap();
        assert!(!replace_record(&package, &PackageState::default()));
        assert!(!read(&package).unwrap().is_cleaned());
        std::fs::remove_dir(&next).unwrap();
        assert!(replace_record(&package, &PackageState::default()));
        assert!(read(&package).unwrap().is_cleaned());
        assert!(!next.exists());
    }

    #[test]
    fn a_record_that_cannot_be_written_says_so() {
        let dir = TempDir::new().unwrap();
        let package = test_package(dir.path());
        // A folder at its place: it can be neither opened nor removed as a file.
        std::fs::create_dir_all(path(&package)).unwrap();
        assert!(!write_record(&package, None, &state(1, None)));
    }

    #[test]
    fn every_write_gives_the_record_another_id() {
        let dir = TempDir::new().unwrap();
        let package = test_package(dir.path());
        assert_eq!(record_id(&package), None);
        assert!(write_record(&package, None, &state(1, None)));
        let first = read(&package).unwrap();
        assert_eq!(record_id(&package).as_deref(), first.record_id());
        // Nothing to write.
        assert!(write_record(&package, Some(&first), &state(1, None)));
        assert_eq!(record_id(&package).as_deref(), first.record_id());
        assert!(write_record(&package, Some(&first), &state(2, None)));
        assert_ne!(record_id(&package).as_deref(), first.record_id());
    }

    /// The files a killed build leaves: the database half written and the journal
    /// with the pages from before.
    #[test]
    fn the_record_of_a_killed_build_is_the_one_from_before() {
        let dir = TempDir::new().unwrap();
        let writing = test_package(dir.path());
        assert!(write_record(&writing, None, &state(1, Some("warning"))));
        let before = read(&writing).unwrap();

        let conn = Connection::open(path(&writing)).unwrap();
        // Few pages in memory: the others go to the file before the commit.
        conn.pragma_update(None, "synchronous", "OFF").unwrap();
        conn.pragma_update(None, "cache_size", 2).unwrap();
        conn.execute_batch("BEGIN; DELETE FROM meta; DELETE FROM modules;")
            .unwrap();
        for module in 0..64 {
            conn.execute(
                "INSERT INTO runtime_interfaces (module, data) VALUES (?1, zeroblob(40000))",
                params![module.to_string()],
            )
            .unwrap();
        }
        let killed_dir = TempDir::new().unwrap();
        let killed = test_package(killed_dir.path());
        std::fs::create_dir_all(path(&killed).parent().unwrap()).unwrap();
        let journal = |package: &Package| path(package).with_extension("sqlite-journal");
        std::fs::copy(path(&writing), path(&killed)).unwrap();
        std::fs::copy(journal(&writing), journal(&killed)).unwrap();
        assert_eq!(read(&killed), None);

        recover(&killed);
        assert_eq!(read(&killed), Some(before));
        assert!(!journal(&killed).exists());

        // The journal of a database that is gone says nothing about the next.
        std::fs::copy(journal(&writing), journal(&killed)).unwrap();
        std::fs::remove_file(path(&killed)).unwrap();
        recover(&killed);
        assert!(!journal(&killed).exists());
    }

    #[test]
    fn obsolete_schema_is_rebuilt() {
        let dir = TempDir::new().unwrap();
        let package = test_package(dir.path());
        assert!(write_record(&package, None, &state(1, None)));
        let conn = Connection::open(path(&package)).unwrap();
        conn.pragma_update(None, "user_version", SCHEMA_VERSION - 1)
            .unwrap();
        drop(conn);
        assert!(read(&package).is_none());
        assert!(read_meta(&package).is_none());
        let conn = open_for_write(&package).unwrap();
        let version: i64 = conn
            .query_row("PRAGMA user_version", [], |row| row.get(0))
            .unwrap();
        assert_eq!(version, SCHEMA_VERSION);
        drop(conn);
        let rebuilt = read(&package).expect("fresh schema is readable");
        assert!(rebuilt.meta.is_empty());
        assert!(rebuilt.modules.is_empty());
        assert!(rebuilt.stored_interfaces.is_empty());
    }

    #[test]
    fn a_missing_database_reads_as_no_record() {
        let dir = TempDir::new().unwrap();
        let package = test_package(dir.path());
        assert!(read(&package).is_none());
        assert!(read_meta(&package).is_none());
    }

    #[test]
    fn records_round_trip_and_update_by_difference() {
        let dir = TempDir::new().unwrap();
        let package = test_package(dir.path());
        let first = state(1_700_000_000_123_456_789, Some("warning"));
        assert!(write_record(&package, None, &first));
        assert_eq!(read_without_id(&package).as_ref(), Some(&first));

        let mut second = state(1_700_000_001_000_000_000, None);
        second.sources.remove(Path::new("src/A.resi"));
        second
            .parse_warnings
            .insert("A:impl".to_string(), "parse warning".to_string());
        second.deps.insert(
            "A:impl".to_string(),
            SourceDeps {
                mtime: 42,
                deps: vec!["B".to_string(), "C.D".to_string()],
                gentype_annotations: true,
                gentype_declarations: false,
            },
        );
        assert!(write_record(&package, read(&package).as_ref(), &second));
        assert_eq!(read_without_id(&package).as_ref(), Some(&second));
    }

    #[test]
    fn reads_and_items_are_looked_up_by_module() {
        let dir = TempDir::new().unwrap();
        let package = test_package(dir.path());
        let mut new = state(1, None);
        new.reads_updates.insert(
            "A".to_string(),
            [
                ("B".to_string(), (7, vec!["@".to_string(), "v:x".to_string()])),
                ("C".to_string(), (u64::MAX, vec!["*".to_string()])),
            ]
            .into_iter()
            .collect(),
        );
        new.items_updates.insert(
            "A".to_string(),
            [("@".to_string(), 1), ("t:t".to_string(), u64::MAX)]
                .into_iter()
                .collect(),
        );
        assert!(write_record(&package, None, &new));
        assert_eq!(read_reads(&package, &["A", "Z"]), new.reads_updates);
        assert_eq!(read_items(&package, &["A"]), new.items_updates);

        // Removing the module removes its rows.
        let mut empty = PackageState::default();
        empty.meta.insert(META_BUILD_OK.to_string(), "1".to_string());
        assert!(write_record(&package, read(&package).as_ref(), &empty));
        assert!(read_reads(&package, &["A"]).is_empty());
        assert!(read_items(&package, &["A"]).is_empty());
    }

    #[test]
    fn meta_writes_keep_other_keys() {
        let dir = TempDir::new().unwrap();
        let package = test_package(dir.path());
        assert!(write_record(&package, None, &state(5, None)));
        write_meta(&package, &[("bsc_hash", "abc".to_string())]);
        let meta = read_meta(&package).unwrap();
        assert_eq!(meta.get("bsc_hash").map(String::as_str), Some("abc"));
        assert_eq!(meta.get(META_BUILD_OK).map(String::as_str), Some("1"));
    }
}
