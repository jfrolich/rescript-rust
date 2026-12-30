//! Compact source-location handles for raw Lambda, Lambda and JS IR.
//!
//! OCaml stores a full `Location.t` in `lfunction.loc`, `ap_info.ap_loc`,
//! `Lprim.loc` (compiler/ml/lambda.mli:374-379, compiler/core/lam.mli) and
//! `J.expression.loc`/`J.statement.loc`, read by source maps
//! (compiler/core/lam_compile.ml:436, 1829) and backend diagnostics
//! (`Location.raise_errorf ~loc`). Rust keeps a 4-byte [`LamLoc`] handle in
//! those nodes and the coordinates in one per-compilation [`LamLocTable`]
//! that is owned explicitly by whoever owns the IR (the raw converter, the
//! pre-JS result, the JS backend, or an exported lambda collection).
//!
//! A location-free compilation uses an opaque table: every handle is
//! [`LamLoc::NONE`] and the table has no coordinate rows. Consumers that need
//! real coordinates ([`LamLocTable::get`] returns `None`) must request the
//! existing location-enabled retry instead of reporting a zero range.

use std::collections::HashMap;
use std::num::NonZeroU32;
use std::sync::Arc;

use ahash::{AHashMap, AHashSet};

use crate::intern::StrIdx;
use crate::lambda::lam_tag_info::{LabelList, TagInfo};
use crate::lambda::{Constant, Lambda, Primitive};
use crate::location::Location;

/// A location handle; resolve it through the [`LamLocTable`] that owns the
/// IR it appears in. `Option<LamLoc>` is four bytes as well.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
pub struct LamLoc {
    raw: NonZeroU32,
}

impl LamLoc {
    /// `Location.none`: no source position. Valid in every table.
    pub const NONE: LamLoc = LamLoc {
        raw: NonZeroU32::MIN,
    };

    /// Whether this is [`LamLoc::NONE`].
    #[inline]
    pub fn is_none(self) -> bool {
        self == Self::NONE
    }

    #[inline]
    fn row(self) -> Option<usize> {
        (self.raw.get() as usize).checked_sub(2)
    }

    #[inline]
    fn from_row(row: usize) -> Self {
        let raw = u32::try_from(row + 2).expect("Lambda location table overflow");
        LamLoc {
            raw: NonZeroU32::new(raw).expect("row handles are at least two"),
        }
    }

    /// The number of the handle, for a node of another tree to hold; `None`
    /// for [`LamLoc::NONE`].
    #[inline]
    pub(crate) fn number(self) -> Option<NonZeroU32> {
        (!self.is_none()).then_some(self.raw)
    }

    /// The handle [`LamLoc::number`] gave `number` for.
    #[inline]
    pub(crate) fn from_number(number: NonZeroU32) -> Self {
        LamLoc { raw: number }
    }

    /// A distinct handle for unit tests that only check handle propagation.
    #[cfg(test)]
    pub fn for_test(n: u32) -> Self {
        Self::from_row(n as usize)
    }
}

impl Default for LamLoc {
    fn default() -> Self {
        Self::NONE
    }
}

/// File names of imported rows live above this index so they never collide
/// with the recipient arena's own `StrIdx` values.
const IMPORTED_FILE_BASE: u32 = 0xC000_0000;

/// A pattern of a top-level `let` that OCaml lets through (compiler/ml/translmod.ml:361) and
/// stops on later (compiler/core/lam_coercion.ml:206) if its match does not go away.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ToplevelMatch {
    /// The place of the pattern.
    pub(crate) place: LamLoc,
    /// It can fail to match, and has an alias. Else it has an or-pattern.
    pub(crate) can_fail: bool,
}

/// Per-compilation location side table for Lambda and JS IR handles.
#[derive(Clone, Debug, Default)]
pub struct LamLocTable {
    located: bool,
    rows: Vec<Location>,
    index: AHashMap<Location, LamLoc>,
    /// Source file names of the arena that produced the rows.
    file_names: Arc<HashMap<StrIdx, String>>,
    /// File names of rows rebased from another table, at
    /// `IMPORTED_FILE_BASE + i`.
    imported_files: Vec<String>,
    imported_file_index: AHashMap<String, StrIdx>,
    /// See [`LamLocTable::toplevel_matches`].
    toplevel_matches: Vec<ToplevelMatch>,
}

impl LamLocTable {
    /// A table for a location-free compilation: it never stores coordinates
    /// and every handle it hands out is [`LamLoc::NONE`].
    pub fn opaque() -> Self {
        Self::default()
    }

    /// A table that stores full locations (diagnostic/tooling mode).
    pub fn located(file_names: Arc<HashMap<StrIdx, String>>) -> Self {
        Self {
            located: true,
            file_names,
            ..Self::default()
        }
    }

    /// Whether this table resolves handles to source coordinates.
    pub fn is_located(&self) -> bool {
        self.located
    }

    /// Number of coordinate rows (zero for an opaque table).
    pub fn len(&self) -> usize {
        self.rows.len()
    }

    /// Whether the table has no coordinate rows.
    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    /// Install the producing arena's source file names (located tables).
    pub fn set_file_names(&mut self, file_names: Arc<HashMap<StrIdx, String>>) {
        if self.located {
            self.file_names = file_names;
        }
    }

    /// Sets [`LamLocTable::toplevel_matches`].
    pub(crate) fn set_toplevel_matches(&mut self, matches: Vec<ToplevelMatch>) {
        self.toplevel_matches = matches;
    }

    /// The patterns of the unit's top-level `let`s, in source order, whose match can stand
    /// around the rest of the unit. Empty for nearly every unit.
    pub(crate) fn toplevel_matches(&self) -> &[ToplevelMatch] {
        &self.toplevel_matches
    }

    /// Store `loc`, sharing the handle with an equal location already stored.
    pub fn intern(&mut self, loc: Location) -> LamLoc {
        if !self.located || loc == Location::none() {
            return LamLoc::NONE;
        }
        if let Some(&handle) = self.index.get(&loc) {
            return handle;
        }
        let handle = LamLoc::from_row(self.rows.len());
        self.rows.push(loc);
        self.index.insert(loc, handle);
        handle
    }

    /// The location of `handle`, or `None` when this table does not store
    /// coordinates (the caller must fall back to a located compilation).
    pub fn get(&self, handle: LamLoc) -> Option<Location> {
        if !self.located {
            return None;
        }
        Some(match handle.row() {
            None => Location::none(),
            Some(row) => self.rows[row],
        })
    }

    /// The source file name of a location resolved through this table.
    pub fn file_name(&self, idx: StrIdx) -> Option<&str> {
        if idx.0 >= IMPORTED_FILE_BASE {
            return self
                .imported_files
                .get((idx.0 - IMPORTED_FILE_BASE) as usize)
                .map(String::as_str);
        }
        self.file_names.get(&idx).map(String::as_str)
    }

    /// The files other than `own` that stored locations are in, each once, in the
    /// order they were stored: other units' externals and functions inlined from
    /// them. Cost: O(rows), and O(such files) for each row in one of them.
    pub fn other_files(&self, own: Option<&str>) -> Vec<String> {
        let mut seen: Vec<StrIdx> = Vec::new();
        let mut files: Vec<String> = Vec::new();
        for row in &self.rows {
            let file = row.loc_start.file_name;
            if row.loc_ghost || seen.contains(&file) {
                continue;
            }
            seen.push(file);
            if let Some(name) = self.file_name(file)
                && !matches!(name, "" | "_none_")
                && Some(name) != own
                && !files.iter().any(|known| known == name)
            {
                files.push(name.to_string());
            }
        }
        files
    }

    fn import_file(&mut self, src: &LamLocTable, idx: StrIdx) -> StrIdx {
        if idx == StrIdx::default() {
            return idx;
        }
        let Some(name) = src.file_name(idx) else {
            return StrIdx::default();
        };
        if let Some(&local) = self.imported_file_index.get(name) {
            return local;
        }
        let local = StrIdx(IMPORTED_FILE_BASE + self.imported_files.len() as u32);
        self.imported_files.push(name.to_string());
        self.imported_file_index.insert(name.to_string(), local);
        local
    }

    /// Rebase one handle of `src` into this table.
    pub fn import(&mut self, src: &LamLocTable, handle: LamLoc) -> LamLoc {
        let Some(mut loc) = src.get(handle) else {
            return LamLoc::NONE;
        };
        if !self.located || handle.is_none() {
            return LamLoc::NONE;
        }
        loc.loc_start.file_name = self.import_file(src, loc.loc_start.file_name);
        loc.loc_end.file_name = self.import_file(src, loc.loc_end.file_name);
        self.intern(loc)
    }

    /// Rebase every handle in `lam` (owned by `src`) into this table, so an
    /// imported lambda keeps its source locations after inlining.
    pub fn import_lambda(&mut self, src: &LamLocTable, lam: &mut Lambda) {
        if src.rows.is_empty() {
            // Every handle of a row-less table is `NONE`, valid everywhere.
            return;
        }
        for_each_loc_mut(lam, &mut |loc| *loc = self.import(src, *loc));
    }

    /// A compact table holding only the rows `lams` reference, with their
    /// handles rewritten into it: an exported lambda collection keeps its
    /// source locations without retaining the whole module's table.
    pub fn export_lambdas<'l>(&self, lams: impl IntoIterator<Item = &'l mut Lambda>) -> Self {
        if self.rows.is_empty() {
            return Self {
                located: self.located,
                ..Self::default()
            };
        }
        let mut out = Self::located(Arc::new(HashMap::new()));
        for lam in lams {
            for_each_loc_mut(lam, &mut |loc| *loc = out.import(self, *loc));
        }
        out
    }
}

/// The closed-lambda `.cmj` exports of one module (`persistent_closed_lambda`,
/// compiler/core/js_cmj_format.ml:112-121) with the table their location
/// handles resolve in. Read access derefs to the export map; inline through
/// [`CmjExportLambdas::import`] so the recipient owns the locations it keeps.
#[derive(Clone, Debug, Default)]
pub struct CmjExportLambdas {
    lambdas: AHashMap<String, Lambda>,
    locs: LamLocTable,
}

impl CmjExportLambdas {
    /// Pair exported lambdas with the table their handles resolve in.
    pub fn new(lambdas: AHashMap<String, Lambda>, locs: LamLocTable) -> Self {
        Self { lambdas, locs }
    }

    /// Exports whose handles are all [`LamLoc::NONE`] (decoded `.cmj`
    /// lambdas, location-free compilations).
    pub fn without_locations(lambdas: AHashMap<String, Lambda>) -> Self {
        Self::new(lambdas, LamLocTable::opaque())
    }

    /// Compact `lambdas` (whose handles resolve in `locs`) into an export
    /// collection that owns only the rows they reference.
    pub fn export(mut lambdas: AHashMap<String, Lambda>, locs: &LamLocTable) -> Self {
        let mut names: Vec<&String> = lambdas.keys().collect();
        names.sort();
        let names: Vec<String> = names.into_iter().cloned().collect();
        let mut ordered: Vec<(String, Lambda)> = names
            .into_iter()
            .map(|name| {
                let lam = lambdas.remove(&name).expect("export name");
                (name, lam)
            })
            .collect();
        let table = locs.export_lambdas(ordered.iter_mut().map(|(_, lam)| lam));
        Self::new(ordered.into_iter().collect(), table)
    }

    /// Rebase filename-table entries once when decoding an owned snapshot core.
    /// O(filename bytes), independent of the number of exported Lambda nodes.
    pub fn rebase_stored_paths(&mut self, from: &std::path::Path, to: &std::path::Path) {
        for name in Arc::make_mut(&mut self.locs.file_names).values_mut() {
            crate::cmi::stored_module::rebase_filename(name, from, to);
        }
        for name in &mut self.locs.imported_files {
            crate::cmi::stored_module::rebase_filename(name, from, to);
        }
        let old_index = std::mem::take(&mut self.locs.imported_file_index);
        self.locs.imported_file_index.reserve(old_index.len());
        for (mut name, index) in old_index {
            crate::cmi::stored_module::rebase_filename(&mut name, from, to);
            self.locs.imported_file_index.insert(name, index);
        }
    }

    /// The table the exported handles resolve in.
    pub fn locs(&self) -> &LamLocTable {
        &self.locs
    }

    /// The export lambdas and the location table they resolve in.
    pub fn into_parts(self) -> (AHashMap<String, Lambda>, LamLocTable) {
        (self.lambdas, self.locs)
    }

    /// The body of export `name` to inline in another module: none for a body
    /// that assigns a variable, which is called. OCaml inlines it, and then
    /// replaces a name for the variable by the variable, or its reads by its
    /// first value (`lam_pass_lets_dce.ml`, `lam_pass_collect.ml`), and moves
    /// its reads over calls (`lam_compile.ml:480-487`): inside one module only
    /// SROA, which runs after those passes, makes assignments. The question is
    /// put here and not when a body is stored, since a `.cmj` can hold one.
    /// Cost: one map lookup and at most one step per node of the body. A body
    /// that is inlined is copied, which takes as many; one that is refused is
    /// walked at each call, up to its first assignment.
    pub fn to_inline(&self, name: &str) -> Option<&Lambda> {
        self.lambdas
            .get(name)
            .filter(|lam| !crate::lambda::lambda_traverse::has_assignment(lam))
    }

    /// A copy of [`Self::to_inline`]'s body with its handles rebased into `into`.
    /// Cost: that of `to_inline`, and one step per node to copy and rebase it.
    pub fn import(&self, name: &str, into: &mut LamLocTable) -> Option<Lambda> {
        let mut lam = self.to_inline(name)?.clone();
        into.import_lambda(&self.locs, &mut lam);
        Some(lam)
    }
}

impl std::ops::Deref for CmjExportLambdas {
    type Target = AHashMap<String, Lambda>;

    fn deref(&self) -> &Self::Target {
        &self.lambdas
    }
}

impl FromIterator<(String, Lambda)> for CmjExportLambdas {
    fn from_iter<I: IntoIterator<Item = (String, Lambda)>>(iter: I) -> Self {
        Self::without_locations(iter.into_iter().collect())
    }
}

/// Persistent form of a [`LamLocTable`] (stored closed-lambda metadata keeps
/// its locations). Entries are in a canonical order so equal tables encode
/// identically.
#[derive(serde::Serialize, serde::Deserialize)]
struct StoredLamLocTable {
    located: bool,
    rows: Vec<Location>,
    file_names: Vec<(StrIdx, String)>,
    imported_files: Vec<String>,
}

impl serde::Serialize for LamLocTable {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut file_names: Vec<(StrIdx, String)> = self
            .file_names
            .iter()
            .map(|(idx, name)| (*idx, name.clone()))
            .collect();
        file_names.sort_unstable_by_key(|(idx, _)| idx.0);
        StoredLamLocTable {
            located: self.located,
            rows: self.rows.clone(),
            file_names,
            imported_files: self.imported_files.clone(),
        }
        .serialize(serializer)
    }
}

impl<'de> serde::Deserialize<'de> for LamLocTable {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let stored = StoredLamLocTable::deserialize(deserializer)?;
        let index = stored
            .rows
            .iter()
            .enumerate()
            .map(|(row, loc)| (*loc, LamLoc::from_row(row)))
            .collect();
        let imported_file_index = stored
            .imported_files
            .iter()
            .enumerate()
            .map(|(i, name)| (name.clone(), StrIdx(IMPORTED_FILE_BASE + i as u32)))
            .collect();
        Ok(Self {
            located: stored.located,
            rows: stored.rows,
            index,
            file_names: Arc::new(stored.file_names.into_iter().collect()),
            imported_files: stored.imported_files,
            imported_file_index,
            toplevel_matches: Vec::new(),
        })
    }
}

impl serde::Serialize for CmjExportLambdas {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeStruct;
        let mut entries: Vec<(&String, &Lambda)> = self.lambdas.iter().collect();
        entries.sort_unstable_by(|a, b| a.0.cmp(b.0));
        let mut out = serializer.serialize_struct("CmjExportLambdas", 2)?;
        out.serialize_field("lambdas", &entries)?;
        out.serialize_field("locs", &self.locs)?;
        out.end()
    }
}

impl<'de> serde::Deserialize<'de> for CmjExportLambdas {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(serde::Deserialize)]
        struct Stored {
            lambdas: Vec<(String, Lambda)>,
            locs: LamLocTable,
        }
        let mut stored = Stored::deserialize(deserializer)?;
        let mut lists = AHashSet::default();
        for (_, lam) in &mut stored.lambdas {
            share_label_lists(lam, &mut lists);
        }
        Ok(Self::new(stored.lambdas.into_iter().collect(), stored.locs))
    }
}

/// Visit every location handle stored in `lam`. One step per node.
pub fn for_each_loc_mut(lam: &mut Lambda, f: &mut impl FnMut(&mut LamLoc)) {
    match lam {
        Lambda::Lapply(ap) => f(&mut ap.ap_info.loc),
        Lambda::Lfunction(func) => f(&mut func.loc),
        Lambda::Lprim(prim) => f(&mut prim.loc),
        _ => {}
    }
    for_each_child_mut(lam, &mut |child| for_each_loc_mut(child, f));
}

/// Make the equal label lists in the records `lam` builds one list, that of
/// `lists`: one that was read from a file is one per block. One step per node
/// of `lam` and of its constants, and one step per label of each list.
fn share_label_lists(lam: &mut Lambda, lists: &mut AHashSet<Arc<LabelList>>) {
    match lam {
        Lambda::Lconst(constant) => share_label_lists_of_constant(constant, lists),
        Lambda::Lprim(prim) => {
            if let Primitive::Pmakeblock(tag, _) = &mut prim.primitive {
                share_label_list(tag, lists);
            }
        }
        _ => {}
    }
    for_each_child_mut(lam, &mut |child| share_label_lists(child, lists));
}

/// [`share_label_lists`] for a constant.
fn share_label_lists_of_constant(constant: &mut Constant, lists: &mut AHashSet<Arc<LabelList>>) {
    match constant {
        Constant::Some(inner) => share_label_lists_of_constant(inner, lists),
        Constant::Block { tag_info, elements } => {
            share_label_list(tag_info, lists);
            for element in elements {
                share_label_lists_of_constant(element, lists);
            }
        }
        _ => {}
    }
}

/// [`share_label_lists`] for the tag of a block. O(1) but for a record that
/// omits fields.
fn share_label_list(tag: &mut TagInfo, lists: &mut AHashSet<Arc<LabelList>>) {
    let TagInfo::Record(record) = tag else { return };
    let Some(sparse) = &mut record.sparse else { return };
    match lists.get(&sparse.labels) {
        Some(list) => sparse.labels = list.clone(),
        None => {
            lists.insert(sparse.labels.clone());
        }
    }
}

/// Visit the terms directly below `lam`, in the order they are written.
fn for_each_child_mut(lam: &mut Lambda, f: &mut impl FnMut(&mut Lambda)) {
    match lam {
        Lambda::Lvar(_)
        | Lambda::LglobalModule(_)
        | Lambda::Lconst(_)
        | Lambda::Lbreak
        | Lambda::Lcontinue => {}
        Lambda::Lapply(ap) => {
            f(&mut ap.ap_func);
            for arg in &mut ap.ap_args {
                f(arg);
            }
        }
        Lambda::Lfunction(func) => {
            f(&mut func.body);
        }
        Lambda::Llet(_, _, arg, body) => {
            f(arg);
            f(body);
        }
        Lambda::Lletrec(decl, body) => {
            for (_, e) in decl {
                f(e);
            }
            f(body);
        }
        Lambda::Lprim(prim) => {
            for arg in &mut prim.args {
                f(arg);
            }
        }
        Lambda::Lswitch(arg, sw) => {
            f(arg);
            for (_, e) in &mut sw.sw_consts {
                f(e);
            }
            for (_, e) in &mut sw.sw_blocks {
                f(e);
            }
            if let Some(e) = &mut sw.sw_failaction {
                f(e);
            }
        }
        Lambda::LstringSwitch(arg, cases, default) => {
            f(arg);
            for (_, e) in cases {
                f(e);
            }
            if let Some(e) = default {
                f(e);
            }
        }
        Lambda::LstaticRaise(_, args) => {
            for e in args {
                f(e);
            }
        }
        Lambda::LstaticCatch(e1, _, e2)
        | Lambda::LtryWith(e1, _, e2)
        | Lambda::LtryFinally(e1, e2)
        | Lambda::Lsequence(e1, e2)
        | Lambda::Lwhile(e1, e2)
        | Lambda::LforOf(_, e1, e2)
        | Lambda::LforAwaitOf(_, e1, e2) => {
            f(e1);
            f(e2);
        }
        Lambda::LifThenElse(e1, e2, e3) | Lambda::Lfor(_, e1, e2, _, e3) => {
            f(e1);
            f(e2);
            f(e3);
        }
        Lambda::Lassign(_, e) => f(e),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::location::Position;

    fn loc(file: u32, line: i32) -> Location {
        Location::from_positions(
            Position::new(StrIdx(file), line, 0, 4),
            Position::new(StrIdx(file), line, 0, 9),
        )
    }

    /// A body that assigns is not offered to another module, also when only a
    /// function inside it assigns.
    #[test]
    fn a_body_with_an_assignment_is_not_inlined() {
        use crate::ident::Ident;
        let x = Ident::create_local("x");
        let assign = Lambda::Lassign(x, Box::new(Lambda::var(x)));
        let function = |body: Lambda| Lambda::function_(0, vec![], body, Default::default(), LamLoc::NONE);
        let lambdas: CmjExportLambdas = [
            ("direct", function(assign.clone())),
            ("closure", function(function(assign))),
            ("reads", function(function(Lambda::var(x)))),
        ]
        .map(|(name, lam)| (name.to_string(), lam))
        .into_iter()
        .collect();
        let mut into = LamLocTable::default();
        for name in ["direct", "closure", "unknown"] {
            assert!(lambdas.to_inline(name).is_none(), "{name}");
            assert!(lambdas.import(name, &mut into).is_none(), "{name}");
        }
        assert!(lambdas.to_inline("reads").is_some());
        assert!(lambdas.import("reads", &mut into).is_some());
    }

    #[test]
    fn handles_are_four_bytes() {
        assert_eq!(std::mem::size_of::<LamLoc>(), 4);
        assert_eq!(std::mem::size_of::<Option<LamLoc>>(), 4);
    }

    #[test]
    fn opaque_tables_store_no_coordinates() {
        let mut table = LamLocTable::opaque();
        assert_eq!(table.intern(loc(3, 7)), LamLoc::NONE);
        assert!(table.is_empty());
        assert_eq!(table.get(LamLoc::NONE), None);
    }

    #[test]
    fn located_tables_dedup_and_resolve() {
        let mut table = LamLocTable::located(Arc::new(HashMap::new()));
        let a = table.intern(loc(3, 7));
        assert_eq!(table.intern(loc(3, 7)), a);
        let b = table.intern(loc(3, 8));
        assert_ne!(a, b);
        assert_eq!(table.intern(Location::none()), LamLoc::NONE);
        assert_eq!(table.len(), 2);
        assert_eq!(table.get(a), Some(loc(3, 7)));
        assert_eq!(table.get(LamLoc::NONE), Some(Location::none()));
    }

    #[test]
    fn snapshot_rebases_both_filename_tables_at_ten_thousand_entries() {
        let names = (1..=10_000).map(|i| (StrIdx(i), format!("producer/src/M{i}.res"))).collect();
        let original = LamLocTable::located(Arc::new(names));
        let mut imported = LamLocTable::located(Arc::new(HashMap::new()));
        for i in 1..=10_000 { imported.import_file(&original, StrIdx(i)); }
        let mut exports = CmjExportLambdas::new(Default::default(), imported);
        exports.rebase_stored_paths(std::path::Path::new("producer"), std::path::Path::new("installed"));
        assert_eq!(exports.locs.imported_files.len(), 10_000);
        for (name, &index) in &exports.locs.imported_file_index {
            assert!(name.starts_with("installed/src/"));
            assert_eq!(exports.locs.file_name(index), Some(name.as_str()));
        }
        let mut exports = CmjExportLambdas::new(Default::default(), original);
        exports.rebase_stored_paths(std::path::Path::new("producer"), std::path::Path::new("installed"));
        for i in 1..=10_000 {
            assert_eq!(exports.locs.file_name(StrIdx(i)).unwrap(), format!("installed/src/M{i}.res"));
        }
    }

    #[test]
    fn imports_rebase_rows_and_file_names() {
        let mut exporter =
            LamLocTable::located(Arc::new(HashMap::from([(StrIdx(3), "A.res".to_string())])));
        let mut lam = Lambda::prim(
            crate::lambda::Primitive::Praise,
            vec![Lambda::var(crate::ident::Ident::create_local("x"))],
            exporter.intern(loc(3, 7)),
        );
        // Exporting compacts the table; the exporter's own table can go away.
        let exported = exporter.export_lambdas([&mut lam]);
        drop(exporter);
        assert_eq!(exported.len(), 1);

        let mut recipient =
            LamLocTable::located(Arc::new(HashMap::from([(StrIdx(3), "B.res".to_string())])));
        let own = recipient.intern(loc(3, 1));
        recipient.import_lambda(&exported, &mut lam);
        let Lambda::Lprim(info) = &lam else {
            panic!("expected a primitive");
        };
        assert_ne!(info.loc, own);
        let resolved = recipient.get(info.loc).expect("located");
        assert_eq!(resolved.loc_start.line, 7);
        assert_eq!(recipient.file_name(resolved.file_name_idx()), Some("A.res"));
        assert_eq!(recipient.file_name(StrIdx(3)), Some("B.res"));

        // A location-free recipient keeps no rows.
        let mut opaque = LamLocTable::opaque();
        let mut copy = lam.clone();
        opaque.import_lambda(&recipient, &mut copy);
        assert!(opaque.is_empty());
    }
}
