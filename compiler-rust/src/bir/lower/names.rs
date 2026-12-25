//! The naming log (THREE_TREES section 2 and 11.4, "T5 part B as
//! redesigned" and "T5 part B as built"): what the lowering records so that
//! printed names are
//! assigned once, when the unit's root exists, without reading an
//! expression. The rule is the header of `emit/naming.rs` (legacy
//! `JsPrinter`, compiler/ext/ext_pp_scope.ml: add_ident, merge, sub_scope);
//! that pass stays the oracle (`emit::naming::compare_with_pass`).
//!
//! Three things are recorded, each where the lowering already is:
//!
//! - per function literal one `ScopeRow`: the header it prints with and the
//!   row of the function around it. Written by `open` and `close`;
//! - per variable its home: the row of the function whose scope was the
//!   innermost open one when the variable's binder was written (`Log::bind`,
//!   from `Bir::bind`), or the row that closed with it as a parameter;
//! - per reference, in its site, the row of the innermost open scope where
//!   it was built (`scope::Site::row`). A released reference has no site.
//!
//! The free lists are computed once, when the lists of the unit are final
//! (`settle`; THREE_TREES 11.4, "T4g: the splice"): each live site climbs
//! from its row to the home of its variable, and the variable is free in
//! the rows it passes.
//!
//! A naming event is not stored. `Declare`, `Binder` and the cached bound of
//! a range loop are read from the statement when `replay` reaches it;
//! `Enter`, `Params` and `Leave` are a scope row. So a statement that is
//! moved, copied into another list or dropped needs no bookkeeping: the
//! replay reads the lists that exist at the end.
//!
//! The lowering calls `open`, `close` and `adopt`, and `replay` when the
//! unit is complete; check mode compares the names with the pass. The
//! names are not printed yet.
use super::globals::Globals;
use super::js::{Found, Js, JsxHead, Pools};
use super::js_stmt::{Below, JsStmt};
use super::seal::Sealed;
use super::splice::{self, Plan};
use super::walk::Stacks;
use crate::bir::{Bir, FuncId, ImportId, NodeId, VarId};
use crate::emit::row::{Kind, flag};
use crate::emit::{Printed, Subject, Tables};
use crate::name::Name;

/// A row of `Log::rows`. Row 0 is the program.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ScopeId(pub(crate) u32);
impl ScopeId {
    pub(crate) const PROGRAM: Self = Self(0);
    /// No scope: the home of a variable without a binder.
    pub(crate) const NONE: Self = Self(u32::MAX);
}

/// One entry of a free list: a variable, or an imported module (the pass
/// counts a module reference as a use, and a function inherits the names of
/// the module's base like those of a variable's).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct FreeRef(u32);
impl FreeRef {
    const IMPORT: u32 = 1 << 31;
    /// Constant.
    pub(crate) fn var(var: VarId) -> Self {
        assert!(var.0 < Self::IMPORT, "variable capacity");
        Self(var.0)
    }
    /// Constant.
    pub(crate) fn import(import: ImportId) -> Self {
        assert!(import.0 < Self::IMPORT, "import capacity");
        Self(import.0 | Self::IMPORT)
    }
    /// Constant.
    pub(crate) fn as_var(self) -> Option<VarId> {
        (self.0 & Self::IMPORT == 0).then_some(VarId(self.0))
    }
    /// Constant.
    pub(crate) fn as_import(self) -> Option<ImportId> {
        (self.0 & Self::IMPORT != 0).then_some(ImportId(self.0 & !Self::IMPORT))
    }
}

/// One function literal: the header it prints with, its free list as a run
/// of `Log::free` and the function around it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ScopeRow {
    /// The header of the `JFun` (after a unit parameter was dropped and
    /// after the tail-call rewrite replaced the parameters). The node is
    /// `JsStmt::literal` of it; none when the literal was released.
    pub(crate) function: FuncId,
    /// Where the row's entries start in `Log::free`; they end where those
    /// of the next row start. Written by `settle`.
    pub(crate) free_start: u32,
    /// The row of the function around the literal.
    pub(crate) parent: u32,
    /// `CLOSED`, `FIRST_READ`, `MERGED`; from `SOURCE_SHIFT` on the row the
    /// function was copied from plus one, zero for none.
    pub(crate) flags: u32,
}
impl ScopeRow {
    /// `close` has written the row.
    pub(crate) const CLOSED: u32 = 1;
    /// The function reads its first parameter. Written by `settle` for every
    /// function, because a function becomes a method after its close; the
    /// first parameter of a method is named only when it is read
    /// (naming.rs `analyze_fun`, `method_this`).
    pub(crate) const FIRST_READ: u32 = 2;
    /// The function was spliced: its statements stand in the function of
    /// `parent`, and what is bound in it is bound there.
    pub(crate) const MERGED: u32 = 4;
    const SOURCE_SHIFT: u32 = 4;
    /// `Site::row` of a reference that goes where the replay opens its list:
    /// it is read in no function.
    pub(crate) const GONE: u32 = u32::MAX;
}

/// An entry that is free in some row: its rows are
/// `Log::free_rows[start..end]`. 12 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Entry {
    entry: FreeRef,
    start: u32,
    end: u32,
}

/// The log of one unit. Lives on the arena's `Scope` beside the counts.
#[derive(Default)]
pub(crate) struct Log {
    /// Row 0 is the program; a function's row is pushed by `open`.
    pub(crate) rows: Vec<ScopeRow>,
    /// The free lists of the rows, back to back in the order of the rows.
    /// Written by `settle`.
    pub(crate) free: Vec<FreeRef>,
    /// The row of each function header plus one, zero for none. Dense by
    /// FuncId, grown by `close` and `copied`.
    of_function: Vec<u32>,
    /// The row that binds each variable, `ScopeId::NONE` without a binder.
    /// Dense by VarId.
    homes: Vec<u32>,
    /// The rows of the open scopes, innermost last. The program is never
    /// on it.
    open: Vec<u32>,
    /// The entries `settle` found free somewhere, and the rows of each.
    entries: Vec<Entry>,
    free_rows: Vec<u32>,
    /// Per row the last entry `settle` put in it.
    seen: Vec<u32>,
    /// The unit preserves JSX (`-bs-jsx-preserve`): the printer writes an
    /// element as `<tag ...>` and does not print its runtime callee, nor
    /// the tag of an empty fragment. Such an operand is not a reference
    /// (`unprinted`). Set once, before the first scope opens.
    pub(crate) jsx_preserve: bool,
    /// The converted name of a JSX tag, reused (`jsx::printed_form`).
    spelling: String,
    /// Nodes `adopt` read: what the one walk over an expression costs.
    pub(crate) adopted_nodes: usize,
    /// Sites read, rows passed and comparisons of the sort in `settle`,
    /// nodes of copies that hold a function literal, nodes adopted.
    pub(crate) steps: usize,
}

impl Log {
    /// A log for a unit of `variables` variables with the program row and
    /// no open function, with room for `capacity` variables and for the
    /// rows of `functions` function literals (the source's count; the
    /// lowering's own functions and copies grow the rows). Cost: one
    /// home per variable; three allocations (the homes, the rows, the
    /// rows by header), whatever the unit's size.
    pub(crate) fn with_capacity(variables: usize, capacity: usize, functions: usize) -> Self {
        assert!(variables <= capacity);
        let program = ScopeRow { function: FuncId(u32::MAX), free_start: 0, parent: ScopeId::NONE.0, flags: 0 };
        let mut rows = Vec::with_capacity(functions + 1);
        rows.push(program);
        let mut homes = Vec::with_capacity(capacity);
        homes.resize(variables, ScopeId::NONE.0);
        Self { rows, homes, of_function: Vec::with_capacity(functions), ..Self::default() }
    }

    /// A variable was created (`Bir::new_var_id`, beside `Scope::push`):
    /// its home is `ScopeId::NONE`. Cost: one push (within the capacity of
    /// `with_capacity` for the variables the lowering counted); no step.
    pub(crate) fn variable(&mut self) {
        self.homes.push(ScopeId::NONE.0);
    }

    /// The binder of `var` was written (`Bir::bind`, for every binder but a
    /// function's parameters: a declaration, a rest field, a loop variable,
    /// a catch variable): its home is the innermost open scope, the program
    /// when none is open. A variable bound again (a copy made while another
    /// scope is open rebinds nothing: a copy has variables of its own) keeps
    /// the last write.
    ///
    /// Cost: one write; no step.
    pub(crate) fn bind(&mut self, var: VarId) {
        self.homes[var.index()] = self.innermost();
    }

    /// The row of the innermost open scope, the program's when none is.
    /// Cost: O(1).
    pub(crate) fn innermost(&self) -> u32 {
        self.open.last().copied().unwrap_or(ScopeId::PROGRAM.0)
    }

    /// The literal with header `function`, copied from one with a closed
    /// row, is entered by `Bir::scope_copy`: its row, whose parent is the
    /// innermost open scope, becomes the innermost, so what is bound and
    /// what is referenced below it is recorded in it. Cost: one push of a
    /// row and one of a scope; one step.
    pub(crate) fn enter_copy(&mut self, function: FuncId) {
        let row = ScopeId(index(self.rows.len()));
        self.rows.push(ScopeRow { function, free_start: 0, parent: self.innermost(), flags: ScopeRow::CLOSED });
        self.set_scope(function, row);
        self.open.push(row.0);
        self.steps += 1;
    }

    /// The function `copy` was copied from `source`, or from what that one
    /// was copied from. Nothing for a function without a row. Cost: O(1).
    pub(crate) fn set_source(&mut self, copy: FuncId, source: FuncId) {
        let (Some(copy), Some(source)) = (self.scope(copy), self.scope(source)) else { return };
        let source = self.source(source.0) + 1;
        assert!(source < 1 << (32 - ScopeRow::SOURCE_SHIFT), "scope row capacity");
        self.rows[copy.0 as usize].flags |= source << ScopeRow::SOURCE_SHIFT;
    }

    /// The row the function of `row` was copied from, itself when it is no
    /// copy. Cost: O(1).
    pub(crate) fn source(&self, row: u32) -> u32 {
        (self.rows[row as usize].flags >> ScopeRow::SOURCE_SHIFT).checked_sub(1).unwrap_or(row)
    }

    /// The literal `enter_copy` entered last is done. Cost: O(1).
    pub(crate) fn leave_copy(&mut self) {
        self.open.pop().expect("a copied literal is open");
    }

    /// Record `scope` as the row of `function`. Amortized O(1).
    fn set_scope(&mut self, function: FuncId, scope: ScopeId) {
        if self.of_function.len() <= function.index() {
            self.of_function.resize(function.index() + 1, 0);
        }
        self.of_function[function.index()] = scope.0 + 1;
    }

    /// The row of the function with header `function`. Cost: O(1), one
    /// read of `of_function`.
    pub(crate) fn scope(&self, function: FuncId) -> Option<ScopeId> {
        match self.of_function.get(function.index()) {
            Some(&row) if row != 0 => Some(ScopeId(row - 1)),
            _ => None,
        }
    }

    /// The home of `var`. Cost: O(1), one read of `homes`.
    pub(crate) fn home(&self, var: VarId) -> ScopeId {
        ScopeId(self.homes[var.index()])
    }

    /// `resolve` of a home `settle` has read; the program for a variable
    /// nothing binds. Cost: O(1): that call left the path at one step.
    fn standing(&self, mut home: u32) -> usize {
        while let Some(row) = self.rows.get(home as usize) {
            if row.flags & ScopeRow::MERGED == 0 {
                return home as usize;
            }
            home = row.parent;
        }
        ScopeId::PROGRAM.0 as usize
    }

    /// Give `var` the home `home`. O(1).
    pub(crate) fn set_home(&mut self, var: VarId, home: ScopeId) {
        self.homes[var.index()] = home.0;
    }

    /// The function of `row` is spliced into that of `into`. O(1).
    pub(crate) fn merge(&mut self, row: ScopeId, into: ScopeId) {
        let row = &mut self.rows[row.0 as usize];
        (row.parent, row.flags) = (into.0, row.flags | ScopeRow::MERGED);
    }

    /// Whether the function of `row` is still there; the program is. O(1).
    pub(crate) fn is_live<B: JsStmt>(&self, js: &B, bir: &Bir, row: ScopeId) -> bool {
        row == ScopeId::PROGRAM || js.literal(bir, self.rows[row.0 as usize].function).is_some()
    }

    /// The row of the function the statements of `row` stand in. Shortens
    /// the path over the spliced functions, so all calls together cost one
    /// step per row besides O(1) each.
    pub(crate) fn resolve(&mut self, row: u32) -> u32 {
        let merged = |log: &Self, at: u32| log.rows.get(at as usize).is_some_and(|row| row.flags & ScopeRow::MERGED != 0);
        let mut last = row;
        while merged(self, last) {
            self.steps += 1;
            last = self.rows[last as usize].parent;
        }
        let mut at = row;
        while at != last {
            at = std::mem::replace(&mut self.rows[at as usize].parent, last);
        }
        last
    }

    /// The free list of a closed scope: sorted by `Ident`'s order (stamp,
    /// then name; an import by its module identifier), one entry per
    /// identifier.
    /// Cost: O(1): a slice of `free` between the row's bounds; nothing is
    /// copied.
    pub(crate) fn free(&self, scope: ScopeId) -> &[FreeRef] {
        let start = self.rows[scope.0 as usize].free_start as usize;
        let end = self.rows.get(scope.0 as usize + 1).map_or(self.free.len(), |row| row.free_start as usize);
        &self.free[start..end]
    }

    /// `settle` on the log taken out of `bir`. Cost: one step per site and
    /// per free entry, stated at `settle`.
    fn settle<B: Js>(&mut self, js: &B, bir: &Bir, idents: &[crate::ident::Ident]) {
        let scope = bir.js_scope.as_ref().expect("lowering scope");
        // A unit without a function has no free list.
        if self.rows.len() == 1 {
            return;
        }
        // One entry per variable and per import at most; the rows of the
        // entries get the same room, an estimate a unit whose functions
        // capture more outgrows.
        let bound = scope.site_heads.len() + scope.import_heads.len();
        self.entries.clear();
        self.entries.reserve_exact(bound);
        self.free_rows.clear();
        self.free_rows.reserve(bound);
        self.seen.clear();
        self.seen.resize(self.rows.len(), u32::MAX);
        for row in &mut self.rows {
            row.flags &= !ScopeRow::FIRST_READ;
        }
        for var in 0..scope.site_heads.len() {
            let entry = FreeRef::var(VarId(index(var)));
            self.climb(js, bir, entry, scope.site_heads[var], self.homes[var]);
        }
        for (import, &head) in scope.import_heads.iter().enumerate() {
            self.climb(js, bir, FreeRef::import(ImportId(index(import))), head, ScopeId::PROGRAM.0);
        }
        let mut entries = std::mem::take(&mut self.entries);
        let mut comparisons = 0;
        entries.sort_unstable_by(|a, b| {
            comparisons += 1;
            ident_order(bir, idents, a.entry, b.entry)
        });
        self.steps += comparisons;
        // The rows of each entry in `Ident`'s order, so each list is
        // sorted as it is filled. Two entries of one identifier are one:
        // two imports of one module identifier (a module the source reads
        // and the runtime module of that name), a module and the JavaScript
        // global of its name, two variables the lowering made for one
        // JavaScript name, or a variable and its copy. The pass keeps a set
        // of identifiers, and an entry of stamp zero reserves its spelling
        // whichever of them it is (`Tables::reserve`). First the length of each list,
        // then where it starts, then the entries.
        self.seen.fill(u32::MAX);
        for row in &mut self.rows {
            row.free_start = 0;
        }
        let mut last = None;
        let mut group = 0;
        for (at, &Entry { entry, start, end }) in entries.iter().enumerate() {
            let ident = ident_of(bir, idents, entry);
            if at == 0 || ident.is_none() || ident != last {
                group = index(at);
            }
            last = ident;
            for place in start..end {
                let row = self.free_rows[place as usize];
                if self.seen[row as usize] == group {
                    self.free_rows[place as usize] = u32::MAX;
                    continue;
                }
                self.seen[row as usize] = group;
                self.rows[row as usize].free_start += 1;
            }
        }
        let mut start = 0;
        for (row, next) in self.rows.iter_mut().zip(&mut self.seen) {
            let len = std::mem::replace(&mut row.free_start, start);
            *next = start;
            start += len;
        }
        self.free.clear();
        self.free.resize(start as usize, FreeRef(u32::MAX));
        for &Entry { entry, start, end } in &entries {
            for &row in &self.free_rows[start as usize..end as usize] {
                if row != u32::MAX {
                    let next = &mut self.seen[row as usize];
                    self.free[*next as usize] = entry;
                    *next += 1;
                }
            }
        }
        self.entries = entries;
    }

    /// The rows `entry` is free in: from the row of each live site of the
    /// chain `head` out to `home`, stopping at a row the entry was already
    /// put in. Cost: one step per site and one per row the entry is put in,
    /// and `unprinted` per live site in a unit that preserves JSX.
    fn climb<B: Js>(&mut self, js: &B, bir: &Bir, entry: FreeRef, mut head: u32, home: u32) {
        if head == 0 {
            return;
        }
        let bound = home;
        let home = self.resolve(home);
        let sites = &bir.js_scope.as_ref().expect("lowering scope").sites;
        let start = index(self.free_rows.len());
        let mut read = false;
        while head != 0 {
            self.steps += 1;
            let site = sites[head as usize - 1];
            head = site.next;
            if site.node == NodeId(u32::MAX) || site.row == ScopeRow::GONE || (self.jsx_preserve && self.unprinted(js, bir, site.node.0)) {
                continue;
            }
            read = true;
            let mut row = self.resolve(site.row);
            while row != home && row != ScopeId::PROGRAM.0 && self.seen[row as usize] != entry.0 {
                self.steps += 1;
                self.seen[row as usize] = entry.0;
                self.free_rows.push(row);
                row = self.resolve(self.rows[row as usize].parent);
            }
        }
        let end = index(self.free_rows.len());
        if end != start {
            self.entries.push(Entry { entry, start, end });
        }
        if read
            && let Some(var) = entry.as_var()
            && let Some(row) = self.rows.get_mut(bound as usize)
            && row.flags & ScopeRow::CLOSED != 0
            && !bir.function(row.function).params.is_empty()
            && bir.function_parameter(row.function, 0) == var
        {
            row.flags |= ScopeRow::FIRST_READ;
        }
    }

    /// Whether the printer omits the reference with the id `reference` in
    /// a unit that preserves JSX: it is the runtime callee of a JSX node
    /// printed as an element or a fragment, or the tag of one printed as a
    /// fragment (the reference itself or the object of a chain of members,
    /// `State::jsx_callee`). The pass does not count such an operand as a
    /// use (naming.rs `children`, `ExprKind::Jsx`). The id is a key: the
    /// climb reads owners and kinds (`Js::owner`, `Js::kind_of`), the top
    /// of it which operand of the element it is and the element's
    /// information (`Js::jsx_head`), and `jsx::printed_form` reads the
    /// element's form from the pools. No node is found from an id. Cost:
    /// one step per member above the reference, and, when the chain is the
    /// callee or the tag of a JSX node, one step per property key of the
    /// element (pinned by
    /// `a_jsx_tag_chain_of_ten_thousand_members_costs_two_steps_a_member`).
    fn unprinted<B: Js>(&mut self, js: &B, bir: &Bir, reference: u32) -> bool {
        let mut top = reference;
        let (head, info) = loop {
            let Some(owner) = js.owner(bir, top) else { return false };
            match js.kind_of(bir, owner) {
                Kind::Dot => {
                    self.steps += 1;
                    top = owner;
                }
                Kind::Jsx => match js.jsx_head(bir, top) {
                    Some(found) => break found,
                    None => return false,
                },
                _ => return false,
            }
        };
        match super::jsx::printed_form(bir, info, &mut self.steps) {
            super::jsx::PrintedForm::Runtime => false,
            super::jsx::PrintedForm::Element => head == JsxHead::Callee,
            super::jsx::PrintedForm::Fragment => true,
        }
    }

}

/// `Ident`'s order of two free entries (`Ident::cmp`: stamp, then name,
/// then flags; a variable by the identifier of its origin, an import by its
/// module identifier), then the entries' own order, so that equal entries
/// are adjacent. It is the order the pass sorts a free list by (naming.rs
/// `sorted`), read from the same identifiers: a variable's `order` is not
/// its stamp for a hidden identifier (stamp -1) or for a variable the
/// lowering made for a JavaScript name (stamp 0). Cost: two `ident_of`
/// and one `Ident` comparison: O(1) unless the stamps are equal and the
/// names are two different interned names, which `Name::cmp` compares by
/// their bytes, linear in the shorter name.
fn ident_order(bir: &Bir, idents: &[crate::ident::Ident], a: FreeRef, b: FreeRef) -> std::cmp::Ordering {
    if a == b {
        return std::cmp::Ordering::Equal;
    }
    // A variable without an identifier is never reserved
    // (`Replay::subject`); it sorts before the others.
    ident_of(bir, idents, a).cmp(&ident_of(bir, idents, b)).then(a.cmp(&b))
}

/// The entry of the module list that a reference to `import` prints as
/// (`Scope::printed_import`). Cost: O(1).
fn printed_import(bir: &Bir, import: ImportId) -> ImportId {
    bir.js_scope.as_ref().and_then(|scope| scope.printed_import.get(import.index()).copied()).unwrap_or(import)
}

/// The identifier a free entry prints as: a variable's through its origin,
/// an import's module identifier. Cost: O(1): a read of `j_origin` and
/// `idents`, or of the module; the `Ident` is copied, its name is interned.
fn ident_of(bir: &Bir, idents: &[crate::ident::Ident], entry: FreeRef) -> Option<crate::ident::Ident> {
    match (entry.as_var(), entry.as_import()) {
        (Some(var), _) => idents.get(bir.vars.j_origin[var.index()].index()).copied(),
        (None, Some(import)) => Some(bir.pools.j_modules[import.index()].id),
        (None, None) => unreachable!("a free entry is a variable or an import"),
    }
}

/// A `u32` index. Cost: O(1).
fn index(len: usize) -> u32 {
    u32::try_from(len).expect("naming log capacity")
}

/// A function's scope opens: call it where the lowering starts the body of
/// a function literal (`State::enter`, `View::Fun`), and where it starts
/// building a function of its own (`call.rs`, `ffi_args.rs`, `import.rs`),
/// before the first node of the body is built. Pushes the scope's row, whose
/// parent is the innermost open one, and its entry on the open stack. Cost:
/// two pushes; no step.
pub(crate) fn open(bir: &mut Bir) -> ScopeId {
    let log = &mut bir.js_scope.as_mut().expect("lowering scope").names;
    let row = index(log.rows.len());
    let parent = log.innermost();
    log.rows.push(ScopeRow { function: FuncId(u32::MAX), free_start: 0, parent, flags: 0 });
    log.open.push(row);
    ScopeId(row)
}

/// The innermost open scope closes: call it once the `JFun` with header
/// `function` is built (after `loop_function_body` and after the header
/// without the unit parameter was allocated), so that the function's
/// parameters are the printed ones: they get this row as their home. Cost:
/// one write per parameter and two for the row; `of_function` may grow.
pub(crate) fn close<B: JsStmt>(js: &B, bir: &mut Pools, function: FuncId) -> ScopeId {
    assert!(js.literal(bir, function).is_some(), "close after the function literal is built");
    let mut scope = bir.js_scope.take().expect("lowering scope");
    let log = &mut scope.names;
    let row = log.open.pop().expect("a function scope is open");
    for i in 0..bir.function(function).params.len() {
        log.homes[bir.function_parameter(function, i).index()] = row;
    }
    let info = &mut log.rows[row as usize];
    (info.function, info.flags) = (function, ScopeRow::CLOSED);
    log.set_scope(function, ScopeId(row));
    bir.js_scope = Some(scope);
    ScopeId(row)
}

/// The free lists of the unit, when its lists are final and before
/// `replay`: which variables and imports each function reads from outside
/// (naming.rs `analyze_expr`, `ExprKind::Fun`), sorted by `Ident`'s order,
/// one entry per identifier, and whether it reads its first parameter
/// (`ScopeRow::FIRST_READ`).
///
/// Each live site climbs from the row it was recorded in to the home of its
/// variable, and stops at a row the variable was already put in. Cost: one
/// step per site, one per row an entry is put in (a free entry, repeated
/// only for two variables of one identifier), O(E log E) `ident_order`
/// comparisons, one step each, for the E entries that are free somewhere;
/// one read per variable, per import and per row. No node is read but the
/// owners of `Log::unprinted`. Nothing is allocated once the tables have
/// held a unit of this size. A second call gives the same lists.
pub(crate) fn settle<B: Js>(js: &B, bir: &mut Pools, idents: &[crate::ident::Ident]) {
    let mut log = std::mem::take(&mut bir.js_scope.as_mut().expect("lowering scope").names);
    log.settle(js, bir, idents);
    bir.js_scope.as_mut().expect("lowering scope").names = log;
}

/// An expression that was built before the innermost open scope opened
/// moves into that scope's function: call it once per such expression,
/// between `open` and `close` (the dispatch
/// function of an external's argument, `external_dispatch`: the argument).
/// Its references and function literals were recorded in the scope around,
/// so each gets the innermost scope as its row or its parent (THREE_TREES
/// 11.4, "T5 part B as redesigned", G10).
///
/// Cost: one step per node of `e` and below it outside function literals
/// (`Js::references`; a literal is not entered); `adopted_nodes` grows by
/// the nodes read. Nothing is allocated once the implementation's work
/// stack has its capacity. Asserts that a function scope is open, and that
/// every literal has a closed row.
pub(crate) fn adopt<B: Js>(js: &mut B, bir: &mut Pools, e: &B::E) {
    let mut scope = bir.js_scope.take().expect("lowering scope");
    let row = *scope.names.open.last().expect("adopt inside an open function scope");
    let read = js.references(bir, e, |_, bir, found| match found {
        Found::Var { id, .. } | Found::Module { id, .. } => scope.sites[bir.site_of(id) as usize].row = row,
        Found::Function(header) => {
            let literal = scope.names.scope(header).expect("an adopted function literal is closed");
            let literal = &mut scope.names.rows[literal.0 as usize];
            assert!(literal.flags & ScopeRow::CLOSED != 0, "an adopted function literal is closed");
            literal.parent = row;
        }
    });
    scope.names.steps += read as usize;
    scope.names.adopted_nodes += read as usize;
    bir.js_scope = Some(scope);
}

/// Whether JSX can name the tag `tag` of an element about to be built, in
/// a unit that preserves JSX (`jsx::jsx_tag`); false in any other unit,
/// which never reads it. The answer goes into the element's header
/// (`JsxHeader::tag_named`), where `Log::unprinted` reads the element's
/// printed form from. Cost: O(1) in a unit that does not preserve JSX;
/// otherwise one step per member of the tag's chain, added to the log's
/// steps, and the bytes of the names; nothing is allocated once the log's
/// spelling buffer has its capacity.
pub(crate) fn jsx_tag_named<B: Js>(js: &B, bir: &mut Pools, idents: &[crate::ident::Ident], tag: &B::E) -> bool {
    let Some(scope) = &mut bir.js_scope else { return false };
    if !scope.names.jsx_preserve {
        return false;
    }
    let mut spelling = std::mem::take(&mut scope.names.spelling);
    let mut steps = 0;
    let named = super::jsx::jsx_tag(js, bir, idents, B::of(tag), &mut spelling, &mut steps);
    let log = &mut bir.js_scope.as_mut().expect("lowering scope").names;
    log.spelling = spelling;
    log.steps += steps;
    named
}

/// Whether the printer eta-reduces the function literal of `header` over
/// the body `body` (`emit::walk::eta_target`): not a method, not `async`,
/// no directive, and the body is one `return callee(arguments)` with a
/// variable or module member as callee and exactly the parameters as
/// arguments, in order. Read where the replay opens the body, so after the
/// splice: the literal's node is never read. Cost:
/// one step per parameter; the body is not read beyond its one statement.
fn eta_shape<B: JsStmt>(js: &B, bir: &Pools, header: FuncId, body: B::L) -> bool {
    use crate::js_ir::CallKind;
    let attributes = bir.function_attributes(header);
    if bir.function(header).flags & crate::bir::FuncHeader::METHOD != 0 || attributes.async_ || attributes.directive.is_some() {
        return false;
    }
    if js.len(bir, body) != 1 || js.kind_at(bir, body, 0) != Kind::Return {
        return false;
    }
    js.with_stmt_at(bir, body, 0, |statement| {
        let Some(value) = js.value_of(bir, statement) else { return false };
        if js.kind(bir, value) != Kind::Call {
            return false;
        }
        let callee = js.operand(bir, value, 0);
        let callee = match js.kind(bir, callee) {
            Kind::Var => js.var_of(bir, callee),
            Kind::Qualified => None,
            _ => return false,
        };
        let params = bir.function(header).params.len();
        if js.arity(bir, value) as usize != params + 1 {
            return false;
        }
        for i in 0..params {
            let param = bir.function_parameter(header, i);
            if js.var_of(bir, js.operand(bir, value, i as u32 + 1)) != Some(param) || callee == Some(param) {
                return false;
            }
        }
        let Some(info) = js.info_of(bir, value) else { return false };
        let crate::bir::JsPayload::Call(info) = bir.javascript(info) else { return false };
        matches!(info.kind, CallKind::MlCall | CallKind::BuiltinRuntime)
    })
}

/// What the program scope names besides its statements, in the pass's order
/// (`Names::collect`): the imported modules that are neither dynamic nor
/// unresolved, then the reservations of export coercion, then the
/// statements, then the exports. `raw` holds the spellings the pass skips
/// when it picks a suffix (`Names::raw`: the name of every variable that is
/// a JavaScript name, `js_ir::arena::is_raw_js_name`, and occurs).
pub(crate) struct Program<'a> {
    pub(crate) imports: &'a [ImportId],
    pub(crate) reservations: &'a [Subject],
    pub(crate) exports: &'a [VarId],
    pub(crate) raw: &'a [Name],
    /// The variables whose declarations the shake took out of the program's
    /// list (`shake::Shake::removed`).
    pub(crate) removed: &'a [VarId],
}

/// One open list of the replay's walk.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Frame<L> {
    /// The list, taken out of its statement or literal.
    list: L,
    /// The next statement of the list to take.
    at: u32,
    /// The scope row to leave when the frame is done, or `ScopeId::NONE`.
    leave: u32,
    /// Where the frame's statements start in `Scratch::staged`.
    staged: u32,
    /// The splice changed the list (`splice::open_list`).
    changed: bool,
}

/// A statement taken out of its list whose function literals and lists
/// are being walked: the literals first (`literals` of them from `first`
/// in `Scratch::literals`), then its `bodies` lists.
struct Held<S> {
    statement: S,
    kind: Kind,
    /// Literals and bodies opened so far.
    next: u32,
    first: u32,
    literals: u32,
    bodies: u32,
}

/// `Frame::leave` of the body of a function literal the names do not enter
/// (`Replay::unnamed_literal`): nothing below it is named.
const QUIET: u32 = u32::MAX - 1;

/// In `Scratch::literals`: the header of a function literal the names do
/// not enter, in place of a row.
const UNNAMED: u32 = 1 << 31;

/// Storage the replay reuses between units.
pub(crate) struct Scratch<B: JsStmt> {
    frames: Vec<Frame<B::L>>,
    /// The statements whose lists are open, innermost last.
    held: Vec<Held<B::S>>,
    /// The statements taken from the open lists, waiting for their list to
    /// be rebuilt (`JsStmt::list`).
    pub(super) staged: Vec<B::S>,
    /// The function literals of the held statements, in the order the
    /// descent found them (`JsStmt::below`: operand order): the row of a
    /// literal the names enter, the header with `UNNAMED` of any other.
    literals: Vec<u32>,
    /// The reservation of the function being entered.
    reservation: Vec<Subject>,
    /// The spelling of a cached bound's base, reused.
    spelling: String,
}
impl<B: JsStmt> Default for Scratch<B> {
    /// Empty vectors. Cost: O(1), no allocation.
    fn default() -> Self {
        Self {
            frames: Vec::new(),
            held: Vec::new(),
            staged: Vec::new(),
            literals: Vec::new(),
            reservation: Vec::new(),
            spelling: String::new(),
        }
    }
}

/// The replay's storage, kept in the lowering's state beside its other
/// pools: the naming tables, the walk's scratch, and the program's import
/// and reservation lists. A second replay with the same storage allocates
/// nothing.
pub(crate) struct Storage<B: JsStmt> {
    pub(crate) tables: Tables,
    pub(crate) scratch: Scratch<B>,
    /// The stacks of the walks before the replay (`walk::run`).
    pub(crate) walk: Stacks<B>,
    /// The splice of the unit, and what the seal did.
    pub(crate) plan: Plan<B>,
    pub(crate) sealed: Sealed,
    /// The record rests of the unit.
    pub(crate) rest: super::rest::Storage,
    /// The statements of the top level that nothing needs.
    pub(crate) shake: super::shake::Shake<B>,
    /// The imports the program names, in the order of the module list.
    pub(crate) imports: Vec<ImportId>,
    /// The reservations of export coercion as subjects, pushed where the
    /// coercion makes them (`export.rs`, `State::reserve_name`): one list
    /// instead of a list of variables and a list built from it.
    pub(crate) reservations: Vec<Subject>,
}
impl<B: JsStmt> Default for Storage<B> {
    /// Empty tables and vectors. Cost: O(1), no allocation.
    fn default() -> Self {
        Self { tables: Tables::default(), scratch: Scratch::default(), walk: Stacks::default(), plan: Plan::default(), sealed: Sealed::default(), rest: Default::default(), shake: Default::default(), imports: Vec::new(), reservations: Vec::new() }
    }
}
impl<B: JsStmt> Storage<B> {
    /// Size the storage for the unit in `bir`, once, before `replay`: every
    /// vector whose length the unit bounds gets that length, so a fresh
    /// storage costs a number of allocations that does not grow with the
    /// unit (LOWERING_ALLOCATION_SCALING.md lists them). The bounds: one
    /// staged statement per node, one literal per row, a reservation no
    /// longer than the longest free list and its binder, one statement the
    /// seal has pending per node (a statement a rule makes holds a node
    /// that was there), one list entry per
    /// import (the reservations of export coercion are pushed where the
    /// coercion makes them, `State::reserve_name`); for the tables
    /// (`Tables::size`) one group and one visible name per slot, and one
    /// saved row per entry of an environment on the stack or name first
    /// assigned in a scope (at most the free entries of the unit, one
    /// binder per row and one name per slot). Cost: one step per row (the
    /// longest free list); no step per node, variable or entry.
    pub(crate) fn reserve(&mut self, bir: &Bir) {
        // The staging stack was sized for the seal (`reserve_seal`).
        let log = &bir.js_scope.as_ref().expect("lowering scope").names;
        let (rows, imports) = (log.rows.len(), bir.pools.j_modules.len());
        let longest = (0..rows).map(|row| log.free(ScopeId(row as u32)).len()).max().unwrap_or(0);
        let scratch = &mut self.scratch;
        scratch.literals.reserve_exact((rows - 1).saturating_sub(scratch.literals.len()));
        scratch.reservation.reserve_exact((longest + 1).saturating_sub(scratch.reservation.len()));
        self.imports.reserve_exact(imports.saturating_sub(self.imports.len()));
        let slots = bir.vars.len() + imports;
        self.tables.size(slots, log.free.len() + rows + slots, rows);
    }

    /// Size the storage of the seal, before `splice::seal`: one staged and one
    /// pending statement per node, one literal per row. Cost: O(1).
    pub(crate) fn reserve_seal(&mut self, bir: &Bir) {
        let rows = bir.js_scope.as_ref().expect("lowering scope").names.rows.len();
        let (staged, walk) = (&mut self.scratch.staged, &mut self.walk);
        staged.reserve_exact(bir.nodes.len().saturating_sub(staged.len()));
        walk.pending.reserve_exact(bir.nodes.len().saturating_sub(walk.pending.len()));
        walk.literals.reserve_exact((rows - 1).saturating_sub(walk.literals.len()));
    }

    /// What the seal did in the last unit. Cost: O(1), a copy of 88
    /// bytes.
    pub(crate) fn sealed(&self) -> Sealed {
        self.sealed
    }
}

/// What one replay did.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::Serialize)]
pub(crate) struct Replayed {
    /// Statements read, one step each.
    pub(crate) statements: usize,
    /// Scope rows read, one step each.
    pub(crate) scopes: usize,
    /// Free entries and binders reserved, one step each.
    pub(crate) reserved: usize,
    /// Nodes the descent read to find the function literals of the
    /// statements (`JsStmt::below`), one step each: on rows every
    /// expression node of a statement outside function literals, in a
    /// unit that has a function; on an implementation that keeps
    /// `HAS_FUN` only the nodes on the way to a literal.
    pub(crate) descended: usize,
    /// Statements taken out of a list and staged for its rebuild: what
    /// "moves equal statements" counts.
    pub(crate) moves: usize,
    /// Variables with a live reference, a stamp and no name at the end,
    /// bound in a function that is printed: a use the pass would have named.
    pub(crate) unnamed_references: usize,
}
impl std::ops::AddAssign for Replayed {
    /// The walks of one unit together. Cost: O(1).
    fn add_assign(&mut self, other: Self) {
        self.statements += other.statements;
        self.scopes += other.scopes;
        self.reserved += other.reserved;
        self.descended += other.descended;
        self.moves += other.moves;
        self.unnamed_references += other.unnamed_references;
    }
}
impl Replayed {
    /// All steps. Cost: O(1), three additions.
    pub(crate) fn steps(&self) -> usize {
        self.statements + self.scopes + self.reserved + self.descended
    }
}

/// Assign the printed names of the unit whose root block is `root`
/// (`State::finish`, after `settle`; the log is the arena's).
///
/// The program, in the pass's order: the imports (`Tables::add_module`),
/// the reservations, the statements of `root`, the exports. The walk keeps
/// one frame per open list: each statement of a list is taken out
/// (`JsStmt::take_at`), read, and staged; when the list is done its
/// statements are made a list again (`JsStmt::list`) and put back where
/// the list was taken from (`JsStmt::set_body`, or the literal's body). A
/// statement, by its kind (naming.rs `stmt`): the binders it names (a
/// declaration's variable; a loop variable; `Tables::synthetic` for the
/// cached bound of a range loop whose bound is neither a number nor a
/// reference), then its function literals in print order (the order
/// `JsStmt::below` finds them in, which is the pass's), then its lists in
/// print order
/// (`JsStmt::bodies`), the catch variable of a `try` between its body and
/// its handler. A function literal (naming.rs `function`): the reservation
/// is its free list with the binder of its declaration merged in, in
/// `Ident`'s order; for `ETA` the binder is named before the reservation;
/// `Tables::reserve` each, the binder named, `Tables::enter`; unless `ETA`,
/// the parameters (not the first one of a method without `FIRST_READ`) and
/// the body's list; `Tables::leave`.
///
/// The function literals of a statement are found by one descent of its
/// own expressions (`JsStmt::below` with `HAS_FUN`), asked only in a unit
/// whose log has a function's row; the walk reads no node: a literal is
/// given by its header, its row is the log's by that header, and its
/// body is taken and put back by it (`JsStmt::literal_body`,
/// `set_literal_body`). A literal the walk does not reach (below an
/// omitted declaration, or released) is not read at all. Cost: one step
/// and one move per statement of the final lists, one per literal
/// reached, one per reserved entry, one per node the descent reads
/// (`Replayed::descended`), plus the cost of each `Tables` call. Then
/// one load per variable of the unit (its use count, for
/// `unnamed_references`), and one read per row and per parameter of a row
/// with `ETA`. Nothing is allocated once
/// `scratch`, `tables` and `printed` have held a unit of this size.
///
/// The descent ends early: before the walk the closed rows a header
/// names are counted, one read a row, and once the walk has found that
/// many literals no later statement can hold one (a header has one
/// literal: `Bir::bind` and `Builder::function` assert it), so the rest
/// of the unit is not descended.
pub(crate) fn replay<B: JsStmt>(
    js: &mut B,
    bir: &mut Pools,
    root: &mut B::S,
    idents: &[crate::ident::Ident],
    program: &Program<'_>,
    (tables, scratch, plan): (&mut Tables, &mut Scratch<B>, &mut Plan<B>),
    printed: &mut Printed,
) -> Replayed {
    let mut log = std::mem::take(&mut bir.js_scope.as_mut().expect("lowering scope").names);
    // The homes stay: a parameter the splice declares is bound again.
    bir.js_scope.as_mut().expect("lowering scope").names.homes = std::mem::take(&mut log.homes);
    let variables = bir.vars.len();
    let imports = bir.pools.j_modules.len();
    tables.begin(variables + imports, program.raw);
    printed.names.clear();
    printed.names.resize(variables, None);
    printed.modules.clear();
    printed.modules.resize(imports, None);
    printed.finishes.clear();
    // A unit without a function has only the program's row: no statement
    // is descended for a literal.
    let mut want = if log.rows.len() > 1 { flag::HAS_FUN } else { 0 };
    // The literals the descent can find: the closed rows a header names.
    // When the last is found the descent has nothing left to look for. A row
    // whose literal was released is not one of them. One read a row.
    let mut unfound = 0;
    for (row, info) in log.rows.iter().enumerate().skip(1) {
        if info.flags & (ScopeRow::CLOSED | ScopeRow::MERGED) == ScopeRow::CLOSED
            && log.scope(info.function) == Some(ScopeId(row as u32))
            && js.literal(bir, info.function).is_some()
        {
            unfound += 1;
        }
    }
    if unfound == 0 {
        want = 0;
    }
    if want != 0 {
        js.reserve_below(bir);
    }
    // `settle` is done with its marks, which have an entry per row in a unit
    // with a function.
    let mut entered = std::mem::take(&mut log.seen);
    entered.fill(0);
    let mut replay = Replay {
        js: &mut *js,
        bir: &mut *bir,
        idents,
        log: &log,
        entered: &mut entered,
        globals: &mut Globals::default(),
        deciding: false,
        tables,
        scratch,
        plan,
        printed,
        want,
        unfound,
        quiet: 0,
        eta_parameters: 0,
        done: Replayed::default(),
    };
    for &import in program.imports {
        replay.name_import(import);
    }
    for &subject in program.reservations {
        replay.tables.reserve(subject);
        if subject.stamp != 0 && (subject.slot as usize) < variables {
            replay.printed.names[subject.slot as usize] = Some(replay.tables.add(subject));
        }
    }
    replay.statements(root, program.removed);
    for &var in program.exports {
        replay.name(var);
    }
    // A use names nothing here: a variable that is referenced and has no
    // name is one the pass would have named at the use, unless it is a
    // parameter of a function the printer eta-reduces, or bound in a function
    // that is not printed: no side names these.
    let mut unnamed = 0;
    {
        let scope = replay.bir.js_scope.as_ref().expect("lowering scope");
        for var in 0..variables {
            let referenced = scope.uses.get(var).is_some_and(|uses| uses.remaining > 0);
            if referenced
                && replay.printed.names[var].is_none()
                && replay.subject(VarId(var as u32)).is_some_and(|s| s.stamp != 0)
                && replay.has_entered(scope.names.homes[var])
            {
                unnamed += 1;
            }
        }
    }
    // The parameters of the functions the printer eta-reduces have no name.
    unnamed -= replay.eta_parameters;
    replay.done.unnamed_references = unnamed;
    let done = replay.done;
    log.seen = entered;
    let scope = bir.js_scope.as_mut().expect("lowering scope");
    log.homes = std::mem::take(&mut scope.names.homes);
    scope.names = log;
    done
}

/// The external-shadow decision (THREE_TREES 11.4, "T6r", decisions 10
/// and 28 to 31) of the unit whose root block is `root`, in which a binding
/// can print with a referenced global's name (`Globals::active`; no other unit
/// is walked): `State::finish` calls it after the shake and before `settle`.
/// A reference that is qualified reads `global_this`, a variable made for it,
/// so that it reserves that name and not its own, as in OCaml, where the pass
/// runs before the names are given (js_pass_external_shadow.ml).
///
/// It is the legacy pass's walk
/// (`js_pass_external_shadow.rs`, `Scope`), made with the walk of the replay
/// (`Replay`, which names nothing here): the bindings that cover the
/// place the walk is at are counted per name, entered where their scope
/// opens and left where it closes. A list: its declarations and those of
/// the blocks spliced into it (`Globals::enter_list`), before its first
/// statement. A function literal: its parameters, with its body's list.
/// A loop: its variable, for the whole statement. A handler: its catch
/// variable. A `switch`: the declarations of every case, for all its
/// cases and not for its scrutinee. The descent is then asked for the
/// references to globals too, and each is decided where it is found
/// (`Globals::qualifies`). Every function literal is walked, also
/// one the names do not enter (`Replay::unnamed_literal`). Cost: one step and
/// one move per statement, one step per statement read where a list is
/// entered, one per binding entered and left, one per node the descent reads
/// and one per reference that is qualified. What the splice still has to do is
/// done here, and the replay finds nothing left of it.
pub(crate) fn qualify<B: JsStmt>(
    js: &mut B,
    bir: &mut Pools,
    root: &mut B::S,
    (idents, removed, global_this): (&[crate::ident::Ident], &[VarId], VarId),
    (tables, scratch, plan): (&mut Tables, &mut Scratch<B>, &mut Plan<B>),
) -> Replayed {
    let mut globals = std::mem::take(&mut bir.js_scope.as_mut().expect("lowering scope").globals);
    js.reserve_below(bir);
    let mut walk = Replay {
        js,
        bir: &mut *bir,
        idents,
        log: &Log::default(),
        entered: &mut Vec::new(),
        globals: &mut globals,
        deciding: true,
        tables,
        scratch,
        plan,
        printed: &mut Printed::default(),
        want: flag::HAS_FUN | flag::HAS_GLOBAL,
        unfound: 0,
        // Nothing is named.
        quiet: 1,
        eta_parameters: 0,
        done: Replayed::default(),
    };
    walk.statements(root, removed);
    let done = walk.done;
    let scope = bir.js_scope.as_mut().expect("lowering scope");
    globals.move_sites(scope, global_this);
    scope.globals = globals;
    done
}

/// How the printer writes a declaration (`emit::walk::Declaration`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Declaration {
    Omit,
    Effect,
    Binding,
}

/// The state of one `replay`.
struct Replay<'a, 'b, B: JsStmt> {
    js: &'b mut B,
    bir: &'b mut Pools,
    idents: &'a [crate::ident::Ident],
    log: &'a Log,
    /// Per row of the log 1 once the names entered its function: never that of
    /// a function in a declaration that is not printed.
    entered: &'b mut Vec<u32>,
    /// The tables of the external-shadow decision, taken out of the scope.
    globals: &'b mut Globals,
    /// This walk takes the external-shadow decision (`qualify`) and names
    /// nothing.
    deciding: bool,
    tables: &'b mut Tables,
    scratch: &'b mut Scratch<B>,
    /// The splice, whose statements are put in the lists as they open.
    plan: &'b mut Plan<B>,
    printed: &'b mut Printed,
    /// What the descent of a statement is asked for: `flag::HAS_FUN` while
    /// a literal with a closed row is still to be found, that and
    /// `flag::HAS_GLOBAL` where the walk decides, nothing otherwise.
    want: u16,
    /// The closed rows whose literal the descent has not found yet, where the
    /// walk names.
    unfound: u32,
    /// The open `QUIET` frames: not zero below a literal the names do not
    /// enter.
    quiet: u32,
    /// Parameters with a live reference of the functions the printer
    /// eta-reduces.
    eta_parameters: usize,
    done: Replayed,
}

impl<B: JsStmt> Replay<'_, '_, B> {
    /// Whether the names entered the function that `home` stands in. Cost:
    /// O(1).
    fn has_entered(&self, home: u32) -> bool {
        let row = self.log.standing(home);
        row == ScopeId::PROGRAM.0 as usize || self.entered.get(row).is_none_or(|entered| *entered == 1)
    }

    /// The statements of the block `root` and everything below them, one
    /// frame per open list. Cost: one step and one move per statement of
    /// the lists, one `list` and one `set_body` (or literal write) per list,
    /// plus `statement` per statement; nothing is allocated once the
    /// scratch vectors have their capacity.
    ///
    /// The shake opened the list of `root` and wrote the statuses of its
    /// declarations. What it `removed` covers the references to globals like a
    /// declaration that is there.
    fn statements(&mut self, root: &mut B::S, removed: &[VarId]) {
        self.scratch.frames.clear();
        self.scratch.held.clear();
        self.scratch.staged.clear();
        self.scratch.literals.clear();
        let list = self.js.body(self.bir, root, 0);
        self.open(list, false, ScopeId::NONE.0);
        if self.deciding {
            for &var in removed {
                self.globals.enter(var);
            }
            self.globals.enter_list(&mut *self.js, self.bir, self.plan, list);
        }
        while let Some(&frame) = self.scratch.frames.last() {
            let len = self.js.len(self.bir, frame.list);
            if frame.at < len {
                self.scratch.frames.last_mut().expect("the frame read").at += 1;
                let statement = self.js.take_at(self.bir, frame.list, frame.at);
                self.done.statements += 1;
                self.statement(statement);
                continue;
            }
            self.scratch.frames.pop();
            if self.deciding {
                self.globals.close();
            }
            if frame.leave == QUIET {
                self.quiet -= 1;
            } else if frame.leave != ScopeId::NONE.0 {
                self.tables.leave();
            }
            let start = frame.staged as usize;
            let len = index(self.scratch.staged.len() - start);
            self.done.moves += len as usize;
            let Replay { js, bir, scratch, .. } = &mut *self;
            let rebuilt = js.list(bir, len, scratch.staged.drain(start..));
            if self.scratch.frames.is_empty() {
                self.js.set_body(self.bir, root, 0, rebuilt);
                return;
            }
            self.give(rebuilt, frame.changed);
        }
    }

    /// Open the frame of `list`; in an active unit the bindings entered
    /// from here on are the list's, left when the frame is done. Cost:
    /// O(1), one push, two in an active unit.
    fn open(&mut self, list: B::L, changed: bool, leave: u32) {
        self.scratch.frames.push(Frame { list, at: 0, leave, staged: index(self.scratch.staged.len()), changed });
        if self.deciding {
            self.globals.open();
        }
    }

    /// The header of the literal an entry of `Scratch::literals` stands
    /// for. Cost: O(1).
    fn header(&self, entry: u32) -> FuncId {
        if entry & UNNAMED != 0 { FuncId(entry & !UNNAMED) } else { self.log.rows[entry as usize].function }
    }

    /// The list a frame rebuilt, given back to the statement it was taken
    /// from: a literal's body or one of its lists. Then the statement's
    /// next literal or list is opened (`advance`). Cost: O(1), one write,
    /// then `advance`.
    fn give(&mut self, rebuilt: B::L, changed: bool) {
        let held = self.scratch.held.last_mut().expect("a frame's statement");
        let slot = held.next - 1;
        if slot < held.literals {
            let entry = self.scratch.literals[(held.first + slot) as usize];
            let header = self.header(entry);
            if changed {
                self.js.set_literal_body_adopting(self.bir, header, rebuilt);
            } else {
                self.js.set_literal_body(self.bir, header, rebuilt);
            }
        } else if changed {
            self.js.set_body_adopting(self.bir, &mut held.statement, slot - held.literals, rebuilt);
        } else {
            self.js.set_body(self.bir, &mut held.statement, slot - held.literals, rebuilt);
        }
        self.advance();
    }

    /// Open the next literal or list of the innermost held statement; when
    /// it has none left, it is staged. Cost: `literal` per literal and one
    /// `body` per list.
    fn advance(&mut self) {
        loop {
            let held = self.scratch.held.last_mut().expect("a held statement");
            if held.next < held.literals {
                let entry = self.scratch.literals[(held.first + held.next) as usize];
                held.next += 1;
                if entry & UNNAMED != 0 {
                    self.unnamed_literal(FuncId(entry & !UNNAMED));
                    return;
                }
                if self.literal(entry) {
                    return;
                }
                continue;
            }
            let body = held.next - held.literals;
            if body < held.bodies {
                held.next += 1;
                let kind = held.kind;
                let catch = if kind == Kind::Try && body == 1 { self.js.binder(self.bir, &held.statement) } else { None };
                if let Some(var) = catch
                    && self.quiet == 0
                {
                    self.name(var);
                }
                if self.deciding && kind == Kind::Switch && body == 0 {
                    self.enter_cases();
                }
                let held = self.scratch.held.last_mut().expect("a held statement");
                let list = self.js.body(self.bir, &mut held.statement, body);
                let (list, changed) = splice::open_list(&mut *self.js, &mut *self.bir, self.plan, list);
                self.open(list, changed, ScopeId::NONE.0);
                if self.deciding {
                    // A catch variable covers its handler. The
                    // declarations of a list cover it; those of a block
                    // statement were entered with the list it stands in,
                    // and those of a case with the whole `switch`.
                    if let Some(var) = catch {
                        self.globals.enter(var);
                    }
                    if !matches!(kind, Kind::Block | Kind::Switch) {
                        self.globals.enter_list(&mut *self.js, self.bir, self.plan, list);
                    }
                }
                return;
            }
            let Held { statement, first, .. } = self.scratch.held.pop().expect("a held statement");
            if self.deciding {
                self.globals.close();
            }
            self.scratch.literals.truncate(first as usize);
            self.scratch.staged.push(statement);
            return;
        }
    }

    /// Reach `statement`, taken out of its list: write its status when it is
    /// a declaration (`project::status`) below the top level, name its
    /// binders, then
    /// find its function literals (`JsStmt::below`) and open them and its
    /// lists, or stage it when it has none. A literal is kept by the row
    /// its header has in the log, when that row is closed: a literal
    /// without one is not walked. Cost: one `Tables::add` per binder,
    /// `finish` for a range loop, one step per node the descent reads
    /// and one per literal found, one push.
    fn statement(&mut self, mut statement: B::S) {
        let kind = self.js.stmt_kind(self.bir, &statement);
        if matches!(kind, Kind::Declare | Kind::Rest) && self.scratch.frames.len() > 1 {
            let status = super::project::status(&*self.js, self.bir, &statement);
            self.js.set_status(self.bir, &mut statement, status);
        }
        // Not printed: nothing in it is named. Its functions are walked all the
        // same: their lists get what the splice and the projections put in
        // them, so that the tree declares what it reads, their declarations a
        // status, and the references to globals are decided. The legacy pass
        // rewrites these, and one that is left keeps its name from every
        // variable of the unit.
        let omitted = kind == Kind::Declare && self.declaration(&statement) == Declaration::Omit;
        // Below a literal the names do not enter nothing is named either.
        let quiet = omitted || self.quiet != 0;
        match kind {
            _ if quiet => {}
            Kind::Declare => match self.declaration(&statement) {
                Declaration::Omit => unreachable!("an omitted declaration names nothing"),
                // Printed as its value: no binder; its literals are read.
                Declaration::Effect => {}
                // A function literal as the value names the binder with its
                // reservation (`literal`).
                Declaration::Binding => {
                    if !self.closed_literal(&statement) {
                        let var = self.js.binder(self.bir, &statement).expect("a declaration binds");
                        self.name(var);
                    }
                }
            },
            // A dead rest is the function that makes it, whose names are its
            // own.
            Kind::Rest if self.declaration(&statement) == Declaration::Effect => {}
            // The fields before the variable (naming.rs `stmt`,
            // `walk::rest_declaration`).
            Kind::Rest => {
                let info = self.js.rest_info(self.bir, &statement);
                let &crate::bir::JsPayload::Rest(fields) = self.bir.javascript(info) else { unreachable!("the information of a rest is its fields") };
                for at in 0..fields.len as usize {
                    if let Some(var) = self.bir.rest_fields(fields)[at].binding {
                        self.name(var);
                    }
                }
                let var = self.js.binder(self.bir, &statement).expect("a declaration binds");
                self.name(var);
            }
            Kind::ForRange => {
                let var = self.js.binder(self.bir, &statement).expect("a range loop binds");
                self.name(var);
                self.finish(&statement);
            }
            Kind::ForRangeExisting => self.finish(&statement),
            Kind::ForOf | Kind::ForAwaitOf => {
                let var = self.js.binder(self.bir, &statement).expect("a loop binds");
                self.name(var);
            }
            _ => {}
        }
        let deciding = self.deciding;
        // A loop's variable covers the whole statement, its own
        // expressions included.
        let cover = self.globals.mark();
        if deciding
            && matches!(kind, Kind::ForRange | Kind::ForOf | Kind::ForAwaitOf)
            && let Some(var) = self.js.binder(self.bir, &statement)
        {
            self.globals.enter(var);
        }
        let first = self.scratch.literals.len();
        let (log, found, globals) = (self.log, &mut self.scratch.literals, &mut *self.globals);
        let (mut named, mut closed) = (0, 0);
        let read = self.js.below(self.bir, &mut statement, self.want, |below| match below {
            Below::Function(header) => {
                let row = log.scope(header).filter(|scope| log.rows[scope.0 as usize].flags & ScopeRow::CLOSED != 0);
                closed += u32::from(row.is_some());
                match row {
                    Some(scope) if !quiet => {
                        found.push(scope.0);
                        named += 1;
                    }
                    // Not named, and walked all the same. Outside a quiet
                    // walk every literal has a closed row (THREE_TREES
                    // 11.4, "T6r", corrections after the review of the
                    // thirteenth turn, item 3).
                    _ => {
                        debug_assert!(quiet, "a function literal without a closed row outside a quiet walk");
                        found.push(UNNAMED | header.0);
                    }
                }
                false
            }
            Below::Global(var, site) => globals.qualifies(var, site),
        });
        let literals = index(self.scratch.literals.len() - first);
        self.done.descended += read as usize;
        self.done.scopes += named as usize;
        if deciding {
            // What the decision costs here: the descent is asked for the
            // references to globals in every statement.
            self.globals.steps += read as usize;
        }
        if closed != 0 && !deciding {
            // A header has one literal, so a row is found once and the
            // count cannot pass zero.
            self.unfound = self.unfound.checked_sub(closed).expect("a function literal found twice");
            if self.unfound == 0 {
                self.want = 0;
            }
        }
        let bodies = self.js.bodies(self.bir, &statement);
        if literals == 0 && bodies == 0 {
            if deciding {
                self.globals.leave(cover);
            }
            self.scratch.staged.push(statement);
            return;
        }
        if deciding {
            // The statement's bindings start at `cover`: `open` would
            // start them after the loop variable.
            self.globals.open_at(cover);
        }
        self.scratch.held.push(Held { statement, kind, next: 0, first: index(first), literals, bodies });
        self.advance();
    }

    /// How the printer writes the declaration `statement`
    /// (`walk::prints_declaration`, from the status the declaration
    /// carries): not at all when it is dead and pure, as its value alone
    /// when it is dead and has an effect, else with its binder. The replay
    /// wrote the status when it reached the declaration (`project::status`).
    /// Cost: O(1), one
    /// read of the node's status bits.
    fn declaration(&self, statement: &B::S) -> Declaration {
        use crate::js_ir::op::UsedStats;
        let has_value = self.js.stmt_kind(self.bir, statement) == Kind::Rest || self.js.value_of(self.bir, statement).is_some();
        let status = u16::from(self.js.status(self.bir, statement));
        if status == UsedStats::DeadPure as u16 || (status == UsedStats::DeadNonPure as u16 && !has_value) {
            Declaration::Omit
        } else if status == UsedStats::DeadNonPure as u16 {
            Declaration::Effect
        } else {
            Declaration::Binding
        }
    }

    /// Whether the value of the declaration `statement` is a function
    /// literal with a closed row. Cost: O(1), the value's header, one
    /// `Log::scope` read and one flag test.
    fn closed_literal(&self, statement: &B::S) -> bool {
        let Some(value) = self.js.value_of(self.bir, statement) else { return false };
        let Some(header) = self.js.function_of(self.bir, value) else { return false };
        self.log.scope(header).is_some_and(|scope| self.log.rows[scope.0 as usize].flags & ScopeRow::CLOSED != 0)
    }

    /// The cached bound of a range loop, when the bound is neither a
    /// number nor a reference (`walk::finish_binding`). Cost: one read of
    /// the bound's kind; when cached, the bytes of the name, one interning
    /// and one `Tables::synthetic`.
    fn finish(&mut self, statement: &B::S) {
        let Some((Some(var), bound)) = self.js.range_of(self.bir, statement) else { return };
        if matches!(bound, Kind::Number | Kind::Var | Kind::Qualified) {
            return;
        }
        let Some(subject) = self.subject(var) else { return };
        let base = crate::js_ir::printer::finish_name(subject.name.as_str(), &mut self.scratch.spelling);
        let name = self.tables.synthetic(base);
        self.printed.finishes.push(name);
    }

    /// The function literal of `row`, standing in the innermost held
    /// statement: its reservation, its scope, its parameters and the frame
    /// of its body (`JsStmt::literal_body`, by the row's header). Returns
    /// whether a frame was opened: not for a literal the printer
    /// eta-reduces, whose scope is entered and left at once. Cost:
    /// `reserve` per entry of the free list (and the binder), one
    /// `Tables::add` per parameter and for the binder, `Tables::enter`, one
    /// push.
    fn literal(&mut self, row: u32) -> bool {
        if let Some(entered) = self.entered.get_mut(row as usize) {
            *entered = 1;
        }
        let info = self.log.rows[row as usize];
        let header = info.function;
        let held = self.scratch.held.last().expect("a held statement");
        let statement = &held.statement;
        let binder = (held.kind == Kind::Declare
            && self.js.value_of(self.bir, statement).and_then(|value| self.js.function_of(self.bir, value)) == Some(header)
            && self.declaration(statement) == Declaration::Binding)
            .then(|| self.js.binder(self.bir, statement).expect("a declaration binds"));
        let list = self.js.literal_body(self.bir, header);
        let (list, changed) = splice::open_list(&mut *self.js, &mut *self.bir, self.plan, list);
        let eta = eta_shape(&*self.js, self.bir, header, list);
        if eta && let Some(binder) = binder {
            self.name(binder);
        }
        self.scratch.reservation.clear();
        let mut pending = binder.map(FreeRef::var);
        let log = self.log;
        for &entry in log.free(ScopeId(row)) {
            if let Some(own) = pending {
                match ident_order(self.bir, self.idents, own, entry) {
                    std::cmp::Ordering::Less => {
                        self.reserve(own);
                        pending = None;
                    }
                    std::cmp::Ordering::Equal => pending = None,
                    std::cmp::Ordering::Greater => {}
                }
            }
            self.reserve(entry);
        }
        if let Some(own) = pending {
            self.reserve(own);
        }
        if let Some(binder) = binder {
            self.name(binder);
        }
        self.tables.enter(&self.scratch.reservation);
        if eta {
            self.tables.leave();
            let scope = self.bir.js_scope.as_ref().expect("lowering scope");
            for i in 0..self.bir.function(header).params.len() {
                let param = self.bir.function_parameter(header, i);
                let referenced = scope.uses.get(param.index()).is_some_and(|uses| uses.remaining > 0);
                self.eta_parameters += usize::from(referenced && self.subject(param).is_some_and(|s| s.stamp != 0));
            }
            if changed {
                self.js.set_literal_body_adopting(self.bir, header, list);
            } else {
                self.js.set_literal_body(self.bir, header, list);
            }
            return false;
        }
        let function = self.bir.function(info.function);
        let method = function.flags & crate::bir::FuncHeader::METHOD != 0;
        for i in 0..function.params.len() {
            if i == 0 && method && info.flags & ScopeRow::FIRST_READ == 0 {
                continue;
            }
            self.name(self.bir.function_parameter(info.function, i));
        }
        self.open(list, changed, row);
        true
    }

    /// The body of a function literal the names do not enter: one in a
    /// declaration that is not printed, one the printer eta-reduces, one
    /// without a closed row, one below any of these. A `QUIET` frame, under
    /// which nothing is named. Cost: O(1), and `enter_function` in an active
    /// unit.
    fn unnamed_literal(&mut self, header: FuncId) {
        let list = self.js.literal_body(self.bir, header);
        let (list, changed) = splice::open_list(&mut *self.js, &mut *self.bir, self.plan, list);
        self.open(list, changed, QUIET);
        self.quiet += 1;
        if self.deciding {
            self.enter_function(header, list);
        }
    }

    /// The bindings of the function literal `header` whose body `list`
    /// was just opened: its parameters and the declarations of the body.
    /// Cost: one `Globals::enter` per parameter and `Globals::enter_list`.
    fn enter_function(&mut self, header: FuncId, list: B::L) {
        for i in 0..self.bir.function(header).params.len() {
            let param = self.bir.function_parameter(header, i);
            self.globals.enter(param);
        }
        self.globals.enter_list(&mut *self.js, self.bir, self.plan, list);
    }

    /// The declarations of every case of the held `switch`, entered
    /// before its first case is walked: a declaration in one case covers
    /// all of them and not the scrutinee (the legacy pass,
    /// `add_switch_declarations`). They belong to the statement and are
    /// left when it is staged. The list of each case is taken and put
    /// back to be read. Cost: one `body` and one `set_body` per case, and
    /// `Globals::enter_list` of each.
    fn enter_cases(&mut self) {
        let cases = self.scratch.held.last().expect("a held switch").bodies;
        for case in 0..cases {
            let held = self.scratch.held.last_mut().expect("a held switch");
            let list = self.js.body(self.bir, &mut held.statement, case);
            let (list, changed) = splice::open_list(&mut *self.js, &mut *self.bir, self.plan, list);
            self.globals.enter_list(&mut *self.js, self.bir, self.plan, list);
            let held = self.scratch.held.last_mut().expect("a held switch");
            if changed {
                self.js.set_body_adopting(self.bir, &mut held.statement, case, list);
            } else {
                self.js.set_body(self.bir, &mut held.statement, case, list);
            }
        }
    }

    /// Reserve one entry of a literal's reservation and keep it for
    /// `Tables::enter`. One step.
    fn reserve(&mut self, entry: FreeRef) {
        let subject = match (entry.as_var(), entry.as_import()) {
            (Some(var), _) => self.subject(var),
            (None, Some(import)) => Some(self.import_subject(import)),
            (None, None) => unreachable!("a free entry is a variable or an import"),
        };
        let Some(subject) = subject else { return };
        self.done.reserved += 1;
        self.tables.reserve(subject);
        self.scratch.reservation.push(subject);
        if subject.stamp == 0 {
            return;
        }
        match (entry.as_var(), entry.as_import()) {
            (Some(var), _) => self.printed.names[var.index()] = Some(self.tables.add(subject)),
            (None, Some(import)) => self.printed.modules[import.index()] = Some(self.tables.add_module(subject)),
            (None, None) => {}
        }
    }

    /// Name the binder `var` in the current scope. Cost: one `Tables::add`.
    fn name(&mut self, var: VarId) {
        if let Some(subject) = self.subject(var) {
            self.printed.names[var.index()] = Some(self.tables.add(subject));
        }
    }

    /// Name an imported module in the program. Cost: one
    /// `Tables::add_module`.
    fn name_import(&mut self, import: ImportId) {
        let subject = self.import_subject(import);
        self.printed.modules[import.index()] = Some(self.tables.add_module(subject));
    }

    /// The identifier `var` prints as: its origin's. None for a variable
    /// without an identifier. Cost: O(1), a read of `j_origin` and the
    /// identifier.
    fn subject(&self, var: VarId) -> Option<Subject> {
        let origin = self.bir.vars.j_origin[var.index()];
        let ident = self.idents.get(origin.index())?;
        Some(Subject { slot: origin.0, stamp: ident.stamp(), name: ident.name_atom() })
    }

    /// The identifier of an imported module; its slot follows the
    /// variables'. Cost: O(1), a read of the module's identifier.
    fn import_subject(&self, import: ImportId) -> Subject {
        let import = printed_import(self.bir, import);
        let id = &self.bir.pools.j_modules[import.index()].id;
        Subject { slot: index(self.bir.vars.len() + import.index()), stamp: id.stamp(), name: id.name_atom() }
    }
}

/// The free lists of the live rows, copies included (the pass keeps one
/// list per function literal, a copy included), as identifiers, for the
/// comparison with the pass (`emit::naming::compare_with_pass`). Check mode
/// only. Cost: one step per row and per entry; allocates the result.
pub(crate) fn free_lists<B: JsStmt>(js: &B, bir: &Bir, idents: &[crate::ident::Ident]) -> crate::emit::FreeLists {
    let log = &bir.js_scope.as_ref().expect("lowering scope").names;
    let mut lists = crate::emit::FreeLists::default();
    for (row, info) in log.rows.iter().enumerate().skip(1) {
        if info.flags & ScopeRow::CLOSED == 0 {
            continue;
        }
        if js.literal(bir, info.function).is_none() {
            continue;
        }
        for &entry in log.free(ScopeId(row as u32)) {
            match (entry.as_var(), entry.as_import()) {
                (Some(var), _) => {
                    if let Some(&ident) = idents.get(bir.vars.j_origin[var.index()].index()) {
                        lists.idents.push(ident);
                    }
                }
                (None, Some(import)) => lists.idents.push(bir.pools.j_modules[import.index()].id),
                (None, None) => unreachable!("a free entry is a variable or an import"),
            }
        }
        lists.ends.push(index(lists.idents.len()));
    }
    lists
}

#[cfg(test)]
mod tests {
    use super::*;

    impl Log {
        /// Room for a repeat of what the log holds, for the tests that
        /// lower the same input twice and count the second run's
        /// allocations (`Scope::reserve_repeat`).
        pub(crate) fn reserve_repeat(&mut self) {
            self.rows.reserve(self.rows.len());
            self.free.reserve(self.free.len());
            self.of_function.reserve(self.of_function.len());
            self.homes.reserve(self.homes.len());
        }
    }

    #[test]
    fn row_sizes() {
        assert_eq!(std::mem::size_of::<ScopeId>(), 4);
        assert_eq!(std::mem::size_of::<FreeRef>(), 4);
        assert_eq!(std::mem::size_of::<ScopeRow>(), 16);
        assert_eq!(std::mem::size_of::<Entry>(), 12);
        assert_eq!(std::mem::size_of::<Frame<crate::bir::ListId>>(), 20);
        assert_eq!(std::mem::size_of::<Program<'_>>(), 80);
        assert_eq!(std::mem::size_of::<Replayed>(), 48);
        assert_eq!(std::mem::size_of::<Held<NodeId>>(), 24);
        assert_eq!(std::mem::size_of::<Declaration>(), 1);
        assert_eq!(std::mem::size_of::<super::super::jsx::PrintedForm>(), 1);
    }

    #[test]
    fn a_free_entry_is_a_variable_or_an_import() {
        let (var, import) = (FreeRef::var(VarId(7)), FreeRef::import(ImportId(7)));
        assert_eq!((var.as_var(), var.as_import()), (Some(VarId(7)), None));
        assert_eq!((import.as_var(), import.as_import()), (None, Some(ImportId(7))));
        // Variables sort before imports; the free list is sorted by
        // identifier, not by this order.
        assert!(var < import);
    }

    #[test]
    fn default_storage_is_empty() {
        let log = Log::default();
        assert!(log.rows.is_empty() && log.free.is_empty() && log.of_function.is_empty());
        assert!(log.homes.is_empty() && log.seen.is_empty());
        assert!(log.open.is_empty() && log.entries.is_empty() && log.free_rows.is_empty());
        assert_eq!((log.steps, log.adopted_nodes), (0, 0));
        let scratch: Scratch<Rows> = Scratch::default();
        assert!(scratch.literals.is_empty() && scratch.staged.is_empty() && scratch.frames.is_empty() && scratch.reservation.is_empty());
        let program = Program { imports: &[], reservations: &[], exports: &[], raw: &[], removed: &[] };
        assert_eq!(program.imports.len() + program.reservations.len() + program.exports.len() + program.raw.len(), 0);
        assert_eq!(Replayed::default().steps(), 0);
    }

    #[test]
    fn a_new_log_has_the_program_row_and_no_home() {
        let mut log = Log::with_capacity(2, 3, 0);
        assert_eq!(log.rows.len(), 1);
        assert_eq!((log.home(VarId(0)), log.home(VarId(1))), (ScopeId::NONE, ScopeId::NONE));
        // A variable created later, bound while no function is open.
        log.variable();
        log.bind(VarId(2));
        assert_eq!(log.home(VarId(2)), ScopeId::PROGRAM);
        assert_eq!(log.steps, 0);
    }

    use crate::bir::j::rows::Rows;
    use crate::bir::lower::scope::Scope;
    use crate::bir::{VarSpan, View};
    use crate::ident::{Ident, IdentFlags};
    use crate::lambda::LamLoc;
    use crate::lambda::lam_compat::LetKind;

    /// The free lists, then the replay, as `State::finish` runs them.
    fn replay(
        js: &mut Rows,
        bir: &mut Pools,
        root: &mut crate::bir::j::rows_stmt::S,
        idents: &[Ident],
        program: &Program<'_>,
        storage: (&mut Tables, &mut Scratch<Rows>),
        printed: &mut Printed,
    ) -> Replayed {
        settle(js, bir, idents);
        // Nothing is dead or spliced in a default plan.
        super::replay(js, bir, root, idents, program, (storage.0, storage.1, &mut Plan::default()), printed)
    }

    /// The seal and the splice of the unit `root`, but for what the replay
    /// puts in the lists.
    fn splice(b: &mut Bir, root: NodeId) -> (Plan<Rows>, Sealed) {
        let (mut js, mut plan, mut sealed) = (Rows::default(), Plan::default(), Sealed::default());
        let (mut stacks, mut staged) = (Stacks::default(), Vec::new());
        super::splice::seal(&mut js, b, &mut Rows::stmt_from_node(root), &mut plan, &mut sealed, (&mut stacks, &mut staged));
        plan.decide(b);
        super::splice::substitute(&mut js, b, &mut plan, (&mut stacks, &mut staged));
        (plan, sealed)
    }

    /// A lowering arena under construction and its identifier table. The
    /// arena's hooks feed the log (`Log::variable`, `bind`, `copied`; the
    /// sites); a test calls `open` and `close` as the lowering does.
    struct Unit {
        b: Bir,
        idents: Vec<Ident>,
    }
    impl Unit {
        fn new() -> Self {
            let mut b = Bir::default();
            b.begin_bulk();
            b.js_scope = Some(Scope::new(0));
            // Four imported modules, `M0` to `M3`: a free entry is read
            // through its identifier.
            for name in ["M0", "M1", "M2", "M3"] {
                b.pools.j_modules.push(crate::js_ir::ModuleId {
                    id: Ident::create_persistent(name),
                    kind: crate::js_ir::Kind::Ml,
                    dynamic_import: false,
                });
            }
            Self { b, idents: Vec::new() }
        }
        /// A variable with order and stamp `index + 1`.
        fn local(&mut self, name: &str) -> VarId {
            let stamp = self.idents.len() as u32 + 1;
            self.idents.push(Ident::new(name, stamp as i32, IdentFlags::NONE));
            self.b.new_var_id(Name::new(name), stamp)
        }
        /// `[vars]`: an expression that reads its operands and is no call.
        fn read(&mut self, vars: &[VarId]) -> NodeId {
            let values: Vec<NodeId> = vars.iter().map(|&var| self.b.new_node(View::Var { var }, 0)).collect();
            self.b.new_node(View::JArray { values: &values }, 0)
        }
        /// `let var = value`, used, as the lowering writes a declaration:
        /// one use is counted that is no reference in the unit, so that the
        /// replay does not find it dead.
        fn declare(&mut self, var: VarId, value: NodeId) -> NodeId {
            self.b.js_scope.as_mut().unwrap().uses[var.index()].remaining += 1;
            crate::bir::j::declare(&mut self.b, LetKind::Strict, var, value)
        }
        fn ret(&mut self, value: NodeId) -> NodeId {
            self.b.new_node(View::SReturn { value }, 0)
        }
        fn effect(&mut self, value: NodeId) -> NodeId {
            self.b.new_node(View::SExp { value }, 0)
        }
        fn block(&mut self, statements: &[NodeId]) -> NodeId {
            self.b.new_node(View::SBlock { statements }, 0)
        }
        /// The header of a function whose parameters are the `len`
        /// variables from `first`.
        fn header(&mut self, first: Option<VarId>, len: u32) -> FuncId {
            let params = VarSpan { start: first.map_or(0, |var| var.0), len };
            self.b.function_header(params, Default::default(), LamLoc::NONE)
        }
        /// The literal over `statements`, closed.
        fn function(&mut self, header: FuncId, statements: &[NodeId]) -> (NodeId, ScopeId) {
            let body = self.block(statements);
            let function = self.b.new_node(View::JFun { body, header }, 0);
            (function, close(&Rows::default(), &mut self.b, header))
        }
        fn log(&self) -> &Log {
            &self.b.js_scope.as_ref().unwrap().names
        }
        fn free(&mut self, scope: ScopeId) -> Vec<FreeRef> {
            settle(&Rows::default(), &mut self.b, &self.idents);
            self.log().free(scope).to_vec()
        }
        fn flags(&mut self, scope: ScopeId) -> u32 {
            settle(&Rows::default(), &mut self.b, &self.idents);
            self.log().rows[scope.0 as usize].flags
        }
        /// The names of the unit whose top-level statements are
        /// `statements`, with `raw` as the program's raw JavaScript names,
        /// by variable; and what the replay did.
        fn names(&mut self, statements: &[NodeId], raw: &[&str]) -> (Vec<Option<String>>, Replayed) {
            let root = self.block(statements);
            let raw: Vec<Name> = raw.iter().map(|name| Name::new(name)).collect();
            let program = Program { imports: &[], reservations: &[], exports: &[], raw: &raw, removed: &[] };
            let mut printed = Printed::default();
            let replayed = replay(&mut Rows::default(), &mut self.b, &mut Rows::stmt_from_node(root), &self.idents, &program, (&mut Tables::default(), &mut Scratch::default()), &mut printed);
            (printed.names.iter().map(|name| name.map(|name| name.to_string())).collect(), replayed)
        }

        /// The unit whose top-level statements are `statements`, replayed
        /// and compared with the naming pass on the same tree
        /// (`emit::naming::compare_with_pass` on the exported program, its
        /// module list `imports`, its reservations and exports those of
        /// `reservations` and `exports`): every name, every cached bound
        /// and every free list agree, and no reference is left unnamed. Returns the names by variable and the
        /// cached bounds.
        fn agrees(mut self, statements: &[NodeId], imports: &[ImportId], reservations: &[VarId], exports: &[VarId]) -> (Vec<Option<String>>, Vec<String>) {
            use crate::js_ir::ModulePathResolver;
            let root = self.block(statements);
            self.b.finish_bulk(root);
            let subjects: Vec<Subject> = reservations
                .iter()
                .map(|&var| {
                    let ident = self.idents[var.index()];
                    Subject { slot: var.0, stamp: ident.stamp(), name: ident.name_atom() }
                })
                .collect();
            let program = Program { imports, reservations: &subjects, exports, raw: &[], removed: &[] };
            let mut printed = Printed::default();
            // The statuses of the top level are written by the shake, which
            // removes nothing here.
            let mut shake = super::super::shake::Shake::default();
            shake.keep = true;
            super::super::shake::shake(&mut Rows::default(), &mut self.b, &mut Rows::stmt_from_node(root), &mut Plan::default(), &mut shake);
            let replayed = replay(&mut Rows::default(), &mut self.b, &mut Rows::stmt_from_node(root), &self.idents, &program, (&mut Tables::default(), &mut Scratch::default()), &mut printed);
            let idents: Vec<Ident> = (0..self.b.vars.len()).map(|var| self.idents[self.b.vars.j_origin[var].index()]).collect();
            let modules: Vec<Ident> = self.b.pools.j_modules.iter().map(|module| module.id).collect();
            let free = free_lists(&Rows::default(), &self.b, &self.idents);
            let module_list: Vec<_> = imports.iter().map(|import| self.b.pools.j_modules[import.index()].clone()).collect();
            let export_idents = exports.iter().map(|var| self.idents[var.index()]).collect();
            let reservation_idents = reservations.iter().map(|var| self.idents[var.index()]).collect();
            let mut resolver = ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
            for module in &modules {
                resolver.set_module_path_override(module.name(), format!("./{}.js", module.name()));
            }
            let imported = crate::bir::bridge_j::Imported::from_lowering(self.b, root, self.idents);
            let exported = crate::bir::bridge_j::export_lowered(&imported).expect("the tree exports").program;
            let mut js = crate::lambda::lam_compile::LambdaCompiler::bir_coerced_program(exported.program.arena, exported.program.block, export_idents, reservation_idents);
            js.modules = module_list;
            println!("{}", crate::js_ir::print_deps_program_with_directives_and_options(&js, None, &[], false, false, false));
            let stats = crate::emit::compare_with_pass(&printed, &idents, &modules, &free, &js, &resolver, false).expect("the pass supports the unit");
            assert_eq!((stats.name_differences, stats.finish_differences, stats.free_differences), (0, 0, 0), "{stats:?} {printed:?}");
            assert_eq!(replayed.unnamed_references, 0, "{replayed:?}");
            assert_eq!(stats.names_replayed, stats.names_pass, "{stats:?} {printed:?}");
            (
                printed.names.iter().map(|name| name.map(|name| name.to_string())).collect(),
                printed.finishes.iter().map(|name| name.to_string()).collect(),
            )
        }
        /// `f()`: an expression with an effect.
        fn call(&mut self, f: VarId) -> NodeId {
            let callee = self.b.new_node(View::Var { var: f }, 0);
            let info = self.b.js_info(crate::bir::JsPayload::Call(Default::default()));
            self.b.new_node(View::JCall { callee, args: &[], info }, 0)
        }
        fn seq(&mut self, first: NodeId, second: NodeId) -> NodeId {
            self.b.new_node(View::JSeq { first, second }, 0)
        }
        fn cond(&mut self, condition: NodeId, then_: NodeId, else_: NodeId) -> NodeId {
            self.b.new_node(View::JCond { condition, then_, else_ }, 0)
        }
        fn var(&mut self, var: VarId) -> NodeId {
            self.b.new_node(View::Var { var }, 0)
        }
        /// `{ statements }`: a block statement that stands in a list.
        fn braces(&mut self, statements: &[NodeId]) -> NodeId {
            self.b.new_node(View::SBlock { statements }, 1)
        }
        /// `[values]` as a block literal (a tuple).
        fn tuple(&mut self, values: &[NodeId]) -> NodeId {
            let info = self.b.js_info(crate::bir::JsPayload::Block(crate::lambda::lam_tag_info::TagInfo::Tuple));
            self.b.new_node(View::JBlockLit { values, info }, crate::js_ir::op::MutableFlag::Immutable as u16)
        }
        /// The unit whose top-level statements are `statements`, as
        /// JavaScript, twice: flattened by the pass of the backend in use
        /// (the tree exported as built, then `apply_js_flatten_pass`) and
        /// sealed by its walk (`seal::run`), then replayed.
        /// The two texts are equal, and the sealed tree validates. Returns
        /// the text, what the seal did and what the replay did.
        fn sealed(mut self, statements: &[NodeId]) -> (String, Sealed, Replayed) {
            use crate::bir::bridge_j::{Imported, export_js};
            let root = self.block(statements);
            self.b.finish_bulk(root);
            // The text, and the text after the passes that follow the
            // flatten pass (`bir_passes_oracle`, what both sides of the
            // gate run).
            let print = |imported: &Imported, flatten: bool| {
                let mut js = export_js(imported).expect("the tree exports");
                if flatten {
                    js = crate::lambda::js_pass_flatten_and_mark_dead::apply_js_flatten_pass(js);
                    js = crate::lambda::js_pass_tailcall_inline::apply_js_tailcall_inline_pass(js, &Default::default(), &Default::default());
                    js = crate::lambda::js_pass_flatten_and_mark_dead::apply_js_flatten_and_mark_dead_pass(js, &Default::default(), false);
                }
                let text = crate::js_ir::print_deps_program_with_directives_and_options(&js, None, &[], false, false, false);
                let js = crate::lambda::lam_compile::LambdaCompiler::new().bir_passes_oracle(js);
                (text, crate::js_ir::print_deps_program_with_directives_and_options(&js, None, &[], false, false, false))
            };
            let imported = Imported::from_lowering(self.b, root, self.idents);
            let expected = print(&imported, true);
            let Imported { arena: mut b, idents, .. } = imported;
            let program = Program { imports: &[], reservations: &[], exports: &[], raw: &[], removed: &[] };
            let mut idents = idents;
            let (mut plan, sealed) = splice(&mut b, root);
            let mut next_order = idents.len() as u32 + 1;
            crate::bir::lower::project::project(&mut Rows::default(), &mut b, &mut plan, crate::bir::lower::rest::Fresh { idents: &mut idents, next_order: &mut next_order });
            settle(&Rows::default(), &mut b, &idents);
            let replayed = super::replay(&mut Rows::default(), &mut b, &mut Rows::stmt_from_node(root), &idents, &program, (&mut Tables::default(), &mut Scratch::default(), &mut plan), &mut Printed::default());
            b.validate(Some(root)).expect("the sealed tree is whole");
            let actual = print(&Imported::from_lowering(b, root, idents), false);
            assert_eq!(actual.0, expected.0, "the seal against the flatten pass");
            assert_eq!(actual.1, expected.1, "the seal against the flatten pass, after the passes that follow it");
            (actual.0, sealed, replayed)
        }
        /// The unit whose top-level statements are `statements`, replayed
        /// with nothing exported or printed (a tree too deep for the
        /// recursive export and flatten pass of the backend in use): the
        /// sealed tree validates. Returns the statements of the root list
        /// after the walk, what the seal did and what the replay did.
        fn sealed_deep(mut self, statements: &[NodeId]) -> (usize, Sealed, Replayed) {
            let root = self.block(statements);
            self.b.finish_bulk(root);
            let program = Program { imports: &[], reservations: &[], exports: &[], raw: &[], removed: &[] };
            let (mut plan, sealed) = splice(&mut self.b, root);
            settle(&Rows::default(), &mut self.b, &self.idents);
            let replayed = super::replay(&mut Rows::default(), &mut self.b, &mut Rows::stmt_from_node(root), &self.idents, &program, (&mut Tables::default(), &mut Scratch::default(), &mut plan), &mut Printed::default());
            self.b.validate(Some(root)).expect("the sealed tree is whole");
            let View::SBlock { statements } = self.b.view(root) else { panic!("the root list") };
            (statements.len(), sealed, replayed)
        }
        /// `let var = [reads]`.
        fn declare_read(&mut self, var: VarId, reads: &[VarId]) -> NodeId {
            let value = self.read(reads);
            self.declare(var, value)
        }
    }
    fn name(names: &[Option<String>], var: VarId) -> Option<&str> {
        names[var.index()].as_deref()
    }

    #[test]
    fn the_replay_names_a_range_loop_variable_and_its_cached_bound_as_the_pass_does() {
        // `let n = []; for (let i = 0, i_finish = [n]; ...) { let i = [i] }
        // let i_finish = []`: the loop variable is named before the body's
        // statements, the bound is cached under `i_finish` (neither a
        // number nor a reference), and both are names of the program, so
        // the later declarations take suffixes.
        let mut u = Unit::new();
        let (n, i, inner, later) = (u.local("n"), u.local("i"), u.local("i"), u.local("i_finish"));
        let declare_n = u.declare_read(n, &[]);
        let init = crate::bir::j::plain::int(&mut u.b, 0);
        let end = u.read(&[n]);
        let declare_inner = u.declare_read(inner, &[i]);
        let body = u.block(&[declare_inner]);
        let range = u.b.new_node(View::SForRange { var: i, parts: &[init, end, body], label: None }, 0);
        let declare_later = u.declare_read(later, &[]);
        let (names, finishes) = u.agrees(&[declare_n, range, declare_later], &[], &[], &[n, later]);
        assert_eq!((name(&names, i), name(&names, inner), name(&names, later)), (Some("i"), Some("i$1"), Some("i_finish$1")));
        assert_eq!(finishes, ["i_finish"]);
    }

    /// `let xs = []; for (let x of [xs]) { let x = [x] } let x = []` as a
    /// `for…of` (`awaited` false) or a `for await…of`, compared with the
    /// pass: the loop variable is named before the body's statements.
    fn names_of_an_of_loop(awaited: bool) -> [Option<String>; 3] {
        let mut u = Unit::new();
        let (xs, x, inner, later) = (u.local("xs"), u.local("x"), u.local("x"), u.local("x"));
        let declare_xs = u.declare_read(xs, &[]);
        let iterable = u.read(&[xs]);
        let declare_inner = u.declare_read(inner, &[x]);
        let body = u.block(&[declare_inner]);
        let parts = [iterable, body];
        let view = if awaited {
            View::SForAwaitOf { var: x, parts: &parts, label: None }
        } else {
            View::SForOf { var: x, parts: &parts, label: None }
        };
        let of = u.b.new_node(view, 0);
        let declare_later = u.declare_read(later, &[]);
        let (names, finishes) = u.agrees(&[declare_xs, of, declare_later], &[], &[], &[xs, later]);
        assert!(finishes.is_empty());
        [x, inner, later].map(|var| names[var.index()].clone())
    }

    #[test]
    fn the_replay_names_a_for_of_loop_variable_as_the_pass_does() {
        let names = names_of_an_of_loop(false);
        assert_eq!(names.each_ref().map(|name| name.as_deref()), [Some("x"), Some("x$1"), Some("x$2")]);
    }

    #[test]
    fn the_replay_names_a_for_await_of_loop_variable_as_the_pass_does() {
        let names = names_of_an_of_loop(true);
        assert_eq!(names.each_ref().map(|name| name.as_deref()), [Some("x"), Some("x$1"), Some("x$2")]);
    }

    #[test]
    fn the_replay_names_the_cached_bound_of_a_range_loop_over_an_existing_variable() {
        // `let i = []; let n = []; for (i_finish = [n]; i <= i_finish; ++i) {}`
        // (`SForRangeExisting`): the loop names no variable, and its bound
        // is cached under the existing variable's base. A bound that is a
        // reference is not cached.
        for cached in [true, false] {
            let mut u = Unit::new();
            let (i, n, later) = (u.local("i"), u.local("n"), u.local("i_finish"));
            let declare_i = u.declare_read(i, &[]);
            let declare_n = u.declare_read(n, &[]);
            let variable = u.b.new_node(View::Var { var: i }, 0);
            let end = if cached { u.read(&[n]) } else { u.b.new_node(View::Var { var: n }, 0) };
            let body = u.block(&[]);
            let range = u.b.new_node(View::SForRangeExisting { variable, parts: &[end, body], label: None }, 0);
            let declare_later = u.declare_read(later, &[]);
            let (names, finishes) = u.agrees(&[declare_i, declare_n, range, declare_later], &[], &[], &[i]);
            assert_eq!(name(&names, later), Some(if cached { "i_finish$1" } else { "i_finish" }));
            assert_eq!(finishes.len(), usize::from(cached));
        }
    }

    #[test]
    fn the_replay_names_a_catch_variable_between_the_body_and_the_handler() {
        // `try { let e = [] } catch (e) { let e = [e] } finally { let e = [] }`:
        // a `try` opens no scope, so the three declarations and the catch
        // variable are names of the program, in print order.
        let mut u = Unit::new();
        let (first, caught, second, third) = (u.local("e"), u.local("e"), u.local("e"), u.local("e"));
        let declare_first = u.declare_read(first, &[]);
        let body = u.block(&[declare_first]);
        let declare_second = u.declare_read(second, &[caught]);
        let handler = u.block(&[declare_second]);
        let declare_third = u.declare_read(third, &[]);
        let finally = u.block(&[declare_third]);
        let attempt = u.b.new_node(View::STry { parts: &[body, handler, finally], exception: Some(caught) }, 0);
        let (names, _) = u.agrees(&[attempt], &[], &[], &[]);
        assert_eq!(
            (name(&names, first), name(&names, caught), name(&names, second), name(&names, third)),
            (Some("e"), Some("e$1"), Some("e$2"), Some("e$3"))
        );
    }

    #[test]
    fn the_replay_names_the_binder_of_an_eta_function_before_its_reservation() {
        // `let g = []; let f = p => g(p)` prints `let f = g`: the binder is
        // named, then the environment is reserved, and the parameter gets
        // no name (naming.rs `function`, `FunctionForm::Eta`).
        let mut u = Unit::new();
        let (g, f, p) = (u.local("g"), u.local("f"), u.local("p"));
        let declare_g = u.declare_read(g, &[]);
        let header = u.header(Some(p), 1);
        open(&mut u.b);
        let callee = u.b.new_node(View::Var { var: g }, 0);
        let argument = u.b.new_node(View::Var { var: p }, 0);
        let info = u.b.js_info(crate::bir::JsPayload::Call(crate::js_ir::CallInfo {
            kind: crate::js_ir::CallKind::MlCall,
            ..Default::default()
        }));
        let call = u.b.new_node(View::JCall { callee, args: &[argument], info }, 0);
        let result = u.ret(call);
        let (function, _) = u.function(header, &[result]);
        let declare_f = u.declare(f, function);
        let (names, _) = u.agrees(&[declare_g, declare_f], &[], &[], &[f]);
        assert_eq!((name(&names, g), name(&names, f), name(&names, p)), (Some("g"), Some("f"), None));
    }

    #[test]
    fn the_replay_names_the_imports_the_reservations_and_the_exports_of_the_program() {
        // The program's order (`Names::collect`): the imported modules, the
        // reservations of export coercion, the statements, the exports. A
        // local `M1` declared in the program takes a suffix after the
        // import; the reserved export `x` has its name before the
        // statement that declares another `x`; an export without a
        // declaration in the list is named last.
        let mut u = Unit::new();
        let (shadow, reserved, other, exported) = (u.local("M1"), u.local("x"), u.local("x"), u.local("late"));
        let module = u.b.new_node(View::JQualified { module: ImportId(1), member: None }, 0);
        let declare_shadow = u.declare(shadow, module);
        let declare_other = u.declare_read(other, &[]);
        let declare_reserved = u.declare_read(reserved, &[other, exported]);
        let (names, _) = u.agrees(&[declare_shadow, declare_other, declare_reserved], &[ImportId(1)], &[reserved], &[reserved, exported]);
        assert_eq!(
            (name(&names, shadow), name(&names, reserved), name(&names, other), name(&names, exported)),
            (Some("M1$1"), Some("x"), Some("x$1"), Some("late"))
        );
    }

    #[test]
    fn the_replay_names_nothing_of_a_declaration_the_printer_omits() {
        // `let dead = () => { let v = [] }` with the status dead and pure
        // is not printed: neither its binder nor anything in its function
        // is named. As `let dead = [f(), () => ..]` it is dead and impure and
        // prints as its value: the function is entered, its binder is not named. The
        // declaration after it is `v` in the first case (the function was
        // not entered, and its `v` would not leak anyway) and both sides
        // agree on every name.
        use crate::js_ir::op::UsedStats;
        for status in [UsedStats::DeadPure, UsedStats::DeadNonPure] {
            let mut u = Unit::new();
            let (dead, inner, later, f) = (u.local("dead"), u.local("v"), u.local("v"), u.local("f"));
            let declare_f = u.declare_read(f, &[]);
            let header = u.header(None, 0);
            open(&mut u.b);
            let declare_inner = u.declare_read(inner, &[]);
            let (function, _) = u.function(header, &[declare_inner]);
            let value = if status == UsedStats::DeadPure {
                function
            } else {
                let call = u.call(f);
                u.b.new_node(View::JArray { values: &[call, function] }, 0)
            };
            let declare_dead = u.b.new_node(View::SDecl { var: dead, value: Some(value) }, LetKind::Strict as u16);
            let declare_later = u.declare_read(later, &[]);
            let (names, _) = u.agrees(&[declare_f, declare_dead, declare_later], &[], &[], &[]);
            assert_eq!(name(&names, dead), None);
            assert_eq!(name(&names, inner), (status == UsedStats::DeadNonPure).then_some("v"));
            assert_eq!(name(&names, later), Some("v"));
        }
    }

    #[test]
    fn the_replay_reads_both_lists_of_an_if_in_print_order() {
        // `let c = []; if ([c]) { let v = [] } else { let v = [] }`: an `if`
        // opens no scope; the second `v` takes a suffix.
        let mut u = Unit::new();
        let (c, yes, no) = (u.local("c"), u.local("v"), u.local("v"));
        let declare_c = u.declare_read(c, &[]);
        let condition = u.read(&[c]);
        let declare_yes = u.declare_read(yes, &[]);
        let then_ = u.block(&[declare_yes]);
        let declare_no = u.declare_read(no, &[]);
        let else_ = u.block(&[declare_no]);
        let branch = u.b.new_node(View::SIf { condition, then_, else_: Some(else_) }, 0);
        let (names, _) = u.agrees(&[declare_c, branch], &[], &[], &[]);
        assert_eq!((name(&names, yes), name(&names, no)), (Some("v"), Some("v$1")));
    }

    #[test]
    fn the_replay_reads_the_body_of_a_while_and_the_actions_of_a_switch() {
        // `let c = []; while ([c]) { let v = [] } switch (c) { default: let v = [] }`:
        // the bodies are lists of the program's scope.
        let mut u = Unit::new();
        let (c, looped, chosen) = (u.local("c"), u.local("v"), u.local("v"));
        let declare_c = u.declare_read(c, &[]);
        let condition = u.read(&[c]);
        let declare_looped = u.declare_read(looped, &[]);
        let body = u.block(&[declare_looped]);
        let loop_ = u.b.new_node(View::SWhile { condition, body, label: None }, 0);
        let scrutinee = u.b.new_node(View::Var { var: c }, 0);
        let declare_chosen = u.declare_read(chosen, &[]);
        let default = u.block(&[declare_chosen]);
        let header = u.b.switch_header(crate::bir::SwitchInput {
            keys: Vec::new(),
            clauses: Vec::new(),
            constants: 0,
            consts_full: false,
            blocks_full: false,
            has_default: true,
            dispatch: crate::lambda::SwitchDispatch::Direct,
        });
        let switch = u.b.new_node(View::SSwitch { scrutinee, actions: &[default], header }, 0);
        let (names, _) = u.agrees(&[declare_c, loop_, switch], &[], &[], &[]);
        assert_eq!((name(&names, looped), name(&names, chosen)), (Some("v"), Some("v$1")));
    }

    /// `let f = p => { let v = [p]; let g = () => { let v' = [captured]; return [v'] }; return [g] }`
    /// (`emit::naming`, `nested`): the unit, its top-level statement, `f`'s
    /// and `g`'s rows, and `v`, `v'`.
    fn nested(capture_outer_local: bool) -> (Unit, NodeId, [ScopeId; 2], [VarId; 2]) {
        let mut u = Unit::new();
        let (f, p, v, g, inner) = (u.local("f"), u.local("p"), u.local("v"), u.local("g"), u.local("v"));
        let outer_header = u.header(Some(p), 1);
        open(&mut u.b);
        let value = u.read(&[p]);
        let declare_v = u.declare(v, value);
        let inner_header = u.header(None, 0);
        open(&mut u.b);
        let captured = u.read(&[if capture_outer_local { v } else { p }]);
        let declare_inner = u.declare(inner, captured);
        let result = u.read(&[inner]);
        let result = u.ret(result);
        let (g_value, g_scope) = u.function(inner_header, &[declare_inner, result]);
        let declare_g = u.declare(g, g_value);
        let result = u.read(&[g]);
        let result = u.ret(result);
        let (f_value, f_scope) = u.function(outer_header, &[declare_v, declare_g, result]);
        let declare_f = u.declare(f, f_value);
        (u, declare_f, [f_scope, g_scope], [v, inner])
    }

    #[test]
    fn a_function_nested_in_a_function_captures_a_local_of_the_outer_one() {
        // Gap 1 (a). The sites of `g` are read at `g`'s close, whatever the
        // enclosing function saw before.
        let (mut u, _, [f, g], [v, inner]) = nested(true);
        assert_eq!(u.free(g), [FreeRef::var(v)]);
        assert_eq!(u.free(f), []);
        assert_eq!((u.log().home(v), u.log().home(inner)), (f, g));
        let (mut u, _, [f, g], _) = nested(false);
        // `p` is a parameter of `f`: free in `g`, bound in `f`.
        assert_eq!(u.free(g), [FreeRef::var(VarId(1))]);
        assert_eq!(u.free(f), []);
    }

    #[test]
    fn a_function_that_returns_no_call_is_closed_and_not_eta() {
        let (mut u, _, [f, g], _) = nested(true);
        for scope in [f, g] {
            assert_eq!(u.flags(scope) & ScopeRow::CLOSED, ScopeRow::CLOSED);
            let header = u.log().rows[scope.0 as usize].function;
            let mut rows = Rows::default();
            let body = rows.literal_body(&mut u.b, header);
            assert!(!eta_shape(&rows, &u.b, header, body));
            rows.set_literal_body(&mut u.b, header, body);
        }
    }

    #[test]
    fn the_free_lists_of_a_unit_are_listed_by_row() {
        // `f` (nothing free), then `g` (`v`).
        let (mut u, _, _, [v, _]) = nested(true);
        settle(&Rows::default(), &mut u.b, &u.idents);
        let lists = free_lists(&Rows::default(), &u.b, &u.idents);
        assert_eq!(lists.idents, [u.idents[v.index()]]);
        assert_eq!(lists.ends, [0, 1]);
    }

    #[test]
    fn a_function_nested_in_a_function_inherits_the_names_of_the_outer_local_it_captures() {
        let (mut u, statement, _, [v, inner]) = nested(true);
        let (names, replayed) = u.names(&[statement], &[]);
        assert_eq!((name(&names, v), name(&names, inner)), (Some("v"), Some("v$1")));
        assert_eq!(replayed.unnamed_references, 0);
        let (mut u, statement, _, [v, inner]) = nested(false);
        let (names, _) = u.names(&[statement], &[]);
        assert_eq!((name(&names, v), name(&names, inner)), (Some("v"), Some("v")));
    }

    /// `let f = () => { let g = () => [g]; return [g] }; let g' = 1`: the
    /// unit, its two statements, the rows of `f` and `g`, and `g`, `g'`.
    fn recursive() -> (Unit, [NodeId; 2], [ScopeId; 2], [VarId; 2]) {
        let mut u = Unit::new();
        let (f, g, top) = (u.local("f"), u.local("g"), u.local("g"));
        let outer_header = u.header(None, 0);
        open(&mut u.b);
        let inner_header = u.header(None, 0);
        open(&mut u.b);
        let itself = u.read(&[g]);
        let itself = u.ret(itself);
        let (g_value, g_scope) = u.function(inner_header, &[itself]);
        let declare_g = u.declare(g, g_value);
        let result = u.read(&[g]);
        let result = u.ret(result);
        let (f_value, f_scope) = u.function(outer_header, &[declare_g, result]);
        let declare_f = u.declare(f, f_value);
        let one = u.b.new_node(View::JNull, 0);
        let declare_top = u.declare(top, one);
        (u, [declare_f, declare_top], [f_scope, g_scope], [g, top])
    }

    #[test]
    fn a_recursive_inner_function_is_free_in_itself_and_bound_where_it_is_declared() {
        // Gap 1 (b): the home of `g` is written when its declaration is,
        // after `g`'s own scope closed, and belongs to `f` alone.
        let (mut u, _, [f, g_scope], [g, top]) = recursive();
        assert_eq!(u.free(g_scope), [FreeRef::var(g)]);
        assert_eq!(u.free(f), []);
        assert_eq!((u.log().home(g), u.log().home(top)), (f, ScopeId::PROGRAM));
    }

    #[test]
    fn a_recursive_inner_function_reserves_nothing_in_the_program() {
        let (mut u, statements, _, [g, top]) = recursive();
        let (names, _) = u.names(&statements, &[]);
        assert_eq!((name(&names, g), name(&names, top)), (Some("g"), Some("g")));
    }

    #[test]
    fn a_reference_released_before_the_close_is_not_free() {
        // Section 2: a capture the constructors fold away. `x` is read in
        // the function and the read is released before the close; `y` is
        // read twice and one read is released.
        let mut u = Unit::new();
        let (x, y) = (u.local("x"), u.local("y"));
        let header = u.header(None, 0);
        open(&mut u.b);
        let folded = u.read(&[x, y]);
        u.b.release(folded);
        let kept = u.read(&[y]);
        let kept = u.ret(kept);
        let (_, scope) = u.function(header, &[kept]);
        assert_eq!(u.free(scope), [FreeRef::var(y)]);
    }

    #[test]
    fn a_function_literal_released_before_the_enclosing_close_gives_nothing() {
        // A closure in a statement the lowering drops: it closed with `x`
        // and a module free, and its literal is released before the
        // function around it closes. A second closure stays and gives `y`.
        let mut u = Unit::new();
        let (x, y) = (u.local("x"), u.local("y"));
        let outer = u.header(None, 0);
        open(&mut u.b);
        let dropped = u.header(None, 0);
        open(&mut u.b);
        let module = u.b.new_node(View::JQualified { module: ImportId(1), member: None }, 0);
        let read = u.read(&[x]);
        let both = u.b.new_node(View::JArray { values: &[module, read] }, 0);
        let result = u.ret(both);
        let (gone, dropped_scope) = u.function(dropped, &[result]);
        assert_eq!(u.free(dropped_scope), [FreeRef::import(ImportId(1)), FreeRef::var(x)]);
        let kept = u.header(None, 0);
        open(&mut u.b);
        let read = u.read(&[y]);
        let result = u.ret(read);
        let (stays, _) = u.function(kept, &[result]);
        u.b.release(gone);
        let result = u.ret(stays);
        let (_, outer_scope) = u.function(outer, &[result]);
        assert_eq!(u.free(outer_scope), [FreeRef::var(y)]);
    }

    #[test]
    fn the_this_of_a_method_is_recorded_as_read_only_when_the_body_reads_it() {
        // Gap 3.
        for used in [false, true] {
            let mut u = Unit::new();
            let (this, x) = (u.local("o"), u.local("x"));
            let header = u.b.method_header(VarSpan { start: this.0, len: 2 }, Default::default(), LamLoc::NONE);
            open(&mut u.b);
            let result = u.read(&[if used { this } else { x }]);
            let result = u.ret(result);
            let (_, scope) = u.function(header, &[result]);
            assert_eq!(u.flags(scope) & ScopeRow::FIRST_READ != 0, used);
            assert_eq!(u.free(scope), []);
        }
    }

    #[test]
    fn the_this_of_a_method_is_named_only_when_the_body_reads_it() {
        for used in [false, true] {
            let mut u = Unit::new();
            let (m, this, x) = (u.local("m"), u.local("o"), u.local("x"));
            let header = u.b.method_header(VarSpan { start: this.0, len: 2 }, Default::default(), LamLoc::NONE);
            open(&mut u.b);
            let result = u.read(&[if used { this } else { x }]);
            let result = u.ret(result);
            let (value, _) = u.function(header, &[result]);
            let declare = u.declare(m, value);
            let (names, _) = u.names(&[declare], &[]);
            assert_eq!(name(&names, this), used.then_some("o"));
            assert_eq!(name(&names, x), Some("x"));
        }
    }

    #[test]
    fn a_header_replaced_after_the_body_is_the_header_of_the_row() {
        // Gap 2 (`one_unit_arg`, `finish_expression`): the body is built
        // under the header with the unit parameter, the literal with a new
        // header without parameters.
        let mut u = Unit::new();
        let unit = u.local("param");
        let first = u.header(Some(unit), 1);
        open(&mut u.b);
        let null = u.b.new_node(View::JNull, 0);
        let result = u.ret(null);
        let replacement = u.header(None, 0);
        let (_, scope) = u.function(replacement, &[result]);
        assert_eq!(u.log().rows[scope.0 as usize].function, replacement);
        assert_eq!((u.log().scope(replacement), u.log().scope(first)), (Some(scope), None));
        // The dropped parameter is bound nowhere and gets no name.
        assert_eq!(u.log().home(unit), ScopeId::NONE);
    }

    #[test]
    fn the_aliases_of_a_tail_call_loop_are_bound_in_their_function() {
        // Gap 2 (`loop_function_body`): after the body was lowered the
        // header's parameter becomes the copy `_x`, and `let x = _x` is
        // written in front of the body. Both belong to the function: the
        // declaration by its binder, the copy as a parameter at the close.
        let mut u = Unit::new();
        let x = u.local("x");
        open(&mut u.b);
        let result = u.read(&[x]);
        let result = u.ret(result);
        let copy = u.local("_x");
        let header = u.header(Some(copy), 1);
        let alias = u.b.new_node(View::Var { var: copy }, 0);
        let alias = u.declare(x, alias);
        let (_, scope) = u.function(header, &[alias, result]);
        assert_eq!((u.log().home(x), u.log().home(copy)), (scope, scope));
        assert_eq!(u.free(scope), []);
    }

    #[test]
    fn a_statement_is_named_where_it_stands_at_the_end() {
        // Gap 2 and section 2's second hard example: two declarations of
        // one base, built first then second. Names follow the final list,
        // not the order of construction; a statement in no list names
        // nothing.
        let build = || {
            let mut u = Unit::new();
            let (first, second) = (u.local("x"), u.local("x"));
            let (a, b) = (u.b.new_node(View::JNull, 0), u.b.new_node(View::JNull, 0));
            let statements = [u.declare(first, a), u.declare(second, b)];
            (u, statements, [first, second])
        };
        let (mut u, [one, two], [first, second]) = build();
        let (names, replayed) = u.names(&[one, two], &[]);
        assert_eq!((name(&names, first), name(&names, second)), (Some("x"), Some("x$1")));
        assert_eq!(replayed.statements, 2);
        let (mut u, [one, two], [first, second]) = build();
        let (names, _) = u.names(&[two, one], &[]);
        assert_eq!((name(&names, first), name(&names, second)), (Some("x$1"), Some("x")));
        let (mut u, [one, two], [first, second]) = build();
        u.b.release(one);
        let (names, replayed) = u.names(&[two], &[]);
        assert_eq!((name(&names, first), name(&names, second)), (None, Some("x")));
        assert_eq!(replayed.statements, 1);
    }

    #[test]
    fn a_local_takes_the_name_of_an_outer_variable_the_function_does_not_capture() {
        // Section 2, first hard example:
        // `let y = null; let k = a => { let y' = [a]; return [y'] };
        //  let k2 = a => { let y'' = [a, y]; return [y''] }`.
        let mut u = Unit::new();
        let (y, k, a, y1, k2, a2, y2) = (u.local("y"), u.local("k"), u.local("a"), u.local("y"), u.local("k2"), u.local("a"), u.local("y"));
        let null = u.b.new_node(View::JNull, 0);
        let declare_y = u.declare(y, null);
        let mut statements = vec![declare_y];
        for (binder, param, local, captures) in [(k, a, y1, false), (k2, a2, y2, true)] {
            let header = u.header(Some(param), 1);
            open(&mut u.b);
            let value = if captures { u.read(&[param, y]) } else { u.read(&[param]) };
            let declare = u.declare(local, value);
            let result = u.read(&[local]);
            let result = u.ret(result);
            let (value, _) = u.function(header, &[declare, result]);
            statements.push(u.declare(binder, value));
        }
        let (names, _) = u.names(&statements, &[]);
        assert_eq!((name(&names, y), name(&names, y1), name(&names, y2)), (Some("y"), Some("y"), Some("y$1")));
        assert_eq!((name(&names, a), name(&names, a2)), (Some("a"), Some("a")));
    }

    /// `[() => [left], () => [right]]; let a = null; let a' = null`, where
    /// the literals capture the two `a`s declared after them; with
    /// `reversed` the literal built (and closed) first is printed second.
    /// Returns the names of the variables the literal printed first and
    /// the one printed second capture.
    fn two_literals(swapped: bool, reversed: bool) -> [Option<String>; 2] {
        let mut u = Unit::new();
        let (first, second) = (u.local("a"), u.local("a"));
        let (left, right) = if swapped { (first, second) } else { (second, first) };
        let mut literals = Vec::new();
        for captured in [left, right] {
            let header = u.header(None, 0);
            open(&mut u.b);
            let body = u.read(&[captured]);
            let body = u.ret(body);
            literals.push((u.function(header, &[body]).0, captured));
        }
        if reversed {
            literals.reverse();
        }
        let both = u.b.new_node(View::JArray { values: &[literals[0].0, literals[1].0] }, 0);
        let effect = u.effect(both);
        let (a, b) = (u.b.new_node(View::JNull, 0), u.b.new_node(View::JNull, 0));
        let statements = [effect, u.declare(first, a), u.declare(second, b)];
        let (names, replayed) = u.names(&statements, &[]);
        assert_eq!(replayed.unnamed_references, 0);
        [names[literals[0].1.index()].clone(), names[literals[1].1.index()].clone()]
    }

    #[test]
    fn two_function_literals_of_one_statement_are_replayed_in_print_order() {
        // The literal printed first names its variable `a` (the pass:
        // `emit::naming`,
        // `two_function_literals_of_one_statement_name_what_they_capture_in_print_order`),
        // whichever variable it captures and whichever literal closed
        // first: the descent gives the literals of a statement in operand
        // order, so the order in which the lowering closed them decides
        // nothing.
        for swapped in [false, true] {
            for reversed in [false, true] {
                assert_eq!(two_literals(swapped, reversed), [Some("a".to_string()), Some("a$1".to_string())], "{swapped} {reversed}");
            }
        }
    }

    #[test]
    fn two_variables_first_named_by_one_reservation_are_named_in_order() {
        // Section 2, third hard example: `let f = () => [v', v]; let v =
        // null; let v' = null`. The reservation of `f` names both, in
        // `Ident`'s order, whatever the order of the reads.
        let mut u = Unit::new();
        let (v, later, f) = (u.local("v"), u.local("v"), u.local("f"));
        let header = u.header(None, 0);
        open(&mut u.b);
        let body = u.read(&[later, v]);
        let body = u.ret(body);
        let (value, scope) = u.function(header, &[body]);
        assert_eq!(u.free(scope), [FreeRef::var(v), FreeRef::var(later)]);
        let (a, b) = (u.b.new_node(View::JNull, 0), u.b.new_node(View::JNull, 0));
        let statements = [u.declare(f, value), u.declare(v, a), u.declare(later, b)];
        let (names, _) = u.names(&statements, &[]);
        assert_eq!((name(&names, v), name(&names, later), name(&names, f)), (Some("v"), Some("v$1"), Some("f")));
    }

    #[test]
    fn a_suffix_skips_a_raw_javascript_name_of_the_program() {
        // Gap 3.
        let mut u = Unit::new();
        let (first, second) = (u.local("x"), u.local("x"));
        let (a, b) = (u.b.new_node(View::JNull, 0), u.b.new_node(View::JNull, 0));
        let statements = [u.declare(first, a), u.declare(second, b)];
        let (names, _) = u.names(&statements, &["x$1"]);
        assert_eq!((name(&names, first), name(&names, second)), (Some("x"), Some("x$2")));
    }

    #[test]
    fn a_copied_function_gets_a_row_with_the_free_list_of_its_source() {
        // (c): `copy_j` copies a closed literal. The copy's header is new;
        // its row has the entries of the source's, whose row stays.
        let mut u = Unit::new();
        let x = u.local("x");
        let header = u.header(None, 0);
        open(&mut u.b);
        let body = u.read(&[x]);
        let body = u.ret(body);
        let (function, scope) = u.function(header, &[body]);
        let rows = u.log().rows.len();
        assert_eq!(u.free(scope), [FreeRef::var(x)]);
        let copy = crate::bir::j::logic::copy_j(&mut u.b, function);
        let View::JFun { header: copied, .. } = u.b.view(copy) else { unreachable!() };
        assert_ne!(copied, header);
        let copy_scope = u.log().scope(copied).expect("the copy has a row");
        assert_eq!(u.log().rows.len(), rows + 1);
        assert_eq!(u.free(copy_scope), [FreeRef::var(x)]);
        assert_eq!(u.free(scope), [FreeRef::var(x)]);
        // The program is around both.
        assert_eq!([scope, copy_scope].map(|scope| u.log().rows[scope.0 as usize].parent), [0, 0]);
    }

    #[test]
    fn a_function_copied_into_an_open_scope_keeps_its_parameters_out_of_the_free_list() {
        // The copy's reference to an outer variable is free in the copy
        // and in the open scope; its (fresh) parameter is at home in the
        // copy and free in neither.
        let mut u = Unit::new();
        let x = u.local("x");
        let p = u.local("p");
        let inner = u.header(Some(p), 1);
        open(&mut u.b);
        let body = u.read(&[p, x]);
        let body = u.ret(body);
        let (function, inner_scope) = u.function(inner, &[body]);
        assert_eq!(u.free(inner_scope), [FreeRef::var(x)]);
        let outer = u.header(None, 0);
        open(&mut u.b);
        let copy = crate::bir::j::logic::copy_j(&mut u.b, function);
        let View::JFun { header: copied, .. } = u.b.view(copy) else { unreachable!() };
        let parameter = u.b.function_parameter(copied, 0);
        assert_ne!(parameter, p);
        let result = u.ret(copy);
        let (_, outer_scope) = u.function(outer, &[result]);
        let copy_scope = u.log().scope(copied).expect("the copy has a row");
        assert_eq!(u.log().home(parameter), copy_scope);
        assert_eq!(u.log().rows[copy_scope.0 as usize].parent, outer_scope.0);
        assert_eq!(u.free(copy_scope), [FreeRef::var(x)]);
        assert_eq!(u.free(outer_scope), [FreeRef::var(x)]);
    }

    #[test]
    fn an_imported_module_is_free_in_every_function_around_its_reference() {
        // The pass counts a module reference as a use (naming.rs
        // `analyze_expr`, `Qualified`). A `JQualified` has a site, as a
        // `Var` has (`Bir::allocate`).
        let mut u = Unit::new();
        let outer = u.header(None, 0);
        open(&mut u.b);
        let inner = u.header(None, 0);
        open(&mut u.b);
        let first = u.b.new_node(View::JQualified { module: ImportId(3), member: None }, 0);
        let second = u.b.new_node(View::JQualified { module: ImportId(3), member: None }, 0);
        let pair = u.b.new_node(View::JArray { values: &[first, second] }, 0);
        let result = u.ret(pair);
        let (value, inner_scope) = u.function(inner, &[result]);
        let result = u.ret(value);
        let (_, outer_scope) = u.function(outer, &[result]);
        assert_eq!(u.free(inner_scope), [FreeRef::import(ImportId(3))]);
        assert_eq!(u.free(outer_scope), [FreeRef::import(ImportId(3))]);
    }

    #[test]
    fn a_module_reference_released_before_the_close_is_not_free() {
        // `(l, r) => Primitive_int.compare(l, r) == 0` prints `l === r`:
        // the constructors release the module reference before the
        // function closes, and the pass, on the finished tree, has no
        // module in the free list. Import 1 is read twice and one read is
        // released; import 0 is read once and released.
        let mut u = Unit::new();
        let header = u.header(None, 0);
        open(&mut u.b);
        let gone = u.b.new_node(View::JQualified { module: ImportId(0), member: None }, 0);
        let half = u.b.new_node(View::JQualified { module: ImportId(1), member: None }, 0);
        let folded = u.b.new_node(View::JArray { values: &[gone, half] }, 0);
        u.b.release(folded);
        let kept = u.b.new_node(View::JQualified { module: ImportId(1), member: None }, 0);
        let kept = u.ret(kept);
        let (_, scope) = u.function(header, &[kept]);
        assert_eq!(u.free(scope), [FreeRef::import(ImportId(1))]);
    }

    #[test]
    fn a_module_reference_that_replaces_a_node_keeps_its_site() {
        // `Bir::replace` moves the reference's content into another slot:
        // the site follows, so the close still reads it and a later
        // release still clears it.
        let mut u = Unit::new();
        let header = u.header(None, 0);
        open(&mut u.b);
        let null = u.b.new_node(View::JNull, 0);
        let result = u.ret(null);
        let module = u.b.new_node(View::JQualified { module: ImportId(2), member: None }, 0);
        u.b.replace(null, module);
        let (_, scope) = u.function(header, &[result]);
        assert_eq!(u.free(scope), [FreeRef::import(ImportId(2))]);
    }

    /// The steps of the log for one function with `references` reads of one
    /// imported module.
    fn steps_of_module_references(references: usize) -> usize {
        let mut u = Unit::new();
        let header = u.header(None, 0);
        open(&mut u.b);
        let values: Vec<NodeId> = (0..references)
            .map(|_| u.b.new_node(View::JQualified { module: ImportId(0), member: None }, 0))
            .collect();
        let body = u.b.new_node(View::JArray { values: &values }, 0);
        let body = u.ret(body);
        let (_, scope) = u.function(header, &[body]);
        assert_eq!(u.free(scope), [FreeRef::import(ImportId(0))]);
        u.log().steps
    }

    #[test]
    fn ten_thousand_module_references_cost_one_step_each() {
        // One step per site at the close, as for a variable; nothing where
        // the reference is built or released.
        let (small, large) = (steps_of_module_references(1_000), steps_of_module_references(10_000));
        assert_eq!(large - small, 9_000);
        assert_eq!(steps_of_module_references(10_000), steps_of_references(10_000));
    }

    /// The steps of the log for one function, in a unit that preserves JSX,
    /// that returns `<M1.a.a...a className={x} id={x} />`: a JSX element
    /// whose runtime callee is module `M0` and whose tag is a chain of
    /// `members` members over module `M1`, with two property keys. The
    /// printer writes it as an element: the callee is not printed, the tag
    /// is.
    fn steps_of_a_jsx_tag_chain(members: usize) -> usize {
        let mut u = Unit::new();
        u.b.js_scope.as_mut().unwrap().names.jsx_preserve = true;
        let x = u.local("x");
        let header = u.header(None, 0);
        open(&mut u.b);
        let callee = u.b.new_node(View::JQualified { module: ImportId(0), member: None }, 0);
        let mut tag = u.b.new_node(View::JQualified { module: ImportId(1), member: None }, 0);
        let property = u.b.intern_text("a");
        for _ in 0..members {
            tag = u.b.new_node(View::JDot { object: tag, property, position: crate::js_ir::arena::FieldPos::NONE }, 0);
        }
        let keys = [crate::bir::PropertyKey::Literal(u.b.intern_text("className")), crate::bir::PropertyKey::Literal(u.b.intern_text("id"))];
        let start = index(u.b.pools.property_keys.len());
        u.b.pools.property_keys.extend_from_slice(&keys);
        let props = crate::bir::PropertySpan { start, len: 2 };
        // Where the lowering builds the element it reads whether JSX can
        // name the tag (one step a member) and writes it into the header.
        let tag_named = jsx_tag_named(&Rows::default(), &mut u.b, &u.idents, &Rows::from_node(tag));
        assert!(tag_named);
        let info = u.b.js_info(crate::bir::JsPayload::Jsx(crate::bir::JsxHeader { props, tag_named, ..Default::default() }));
        let values = [callee, tag, u.b.new_node(View::Var { var: x }, 0), u.b.new_node(View::Var { var: x }, 0)];
        let element = u.b.new_node(View::JJsx { values: &values, info }, 0);
        let body = u.ret(element);
        let (_, scope) = u.function(header, &[body]);
        assert_eq!(u.free(scope), [FreeRef::import(ImportId(1)), FreeRef::var(x)]);
        u.log().steps
    }

    #[test]
    fn a_jsx_tag_chain_of_ten_thousand_members_costs_two_steps_a_member() {
        // The tag's chain is read once, down, where the element is built
        // (`jsx_tag_named`: one step a member). `unprinted` is the second
        // place a reference's surroundings are read (beside `adopt`): by
        // key from the tag's module reference up its members to the JSX
        // node (one step a member), then `jsx::printed_form` reads the
        // element's keys from the pools (one step a key). It runs once for
        // the callee's site and once for the tag's: two steps a member,
        // two a key.
        let (small, large) = (steps_of_a_jsx_tag_chain(1_000), steps_of_a_jsx_tag_chain(10_000));
        assert_eq!(large - small, 2 * 9_000);
        println!("jsx tag chain steps: 1,000 members {small}, 10,000 members {large}");
        assert!(small <= 2 * 1_000 + 2 * 2 + 16, "{small}");
    }

    /// The steps of the log for one function in which `references` reads of
    /// one imported module are built and then released before the close.
    /// Asserts that each reference pushed one site and that each release
    /// cleared its site, and that the close joins nothing.
    fn steps_of_released_module_references(references: usize) -> usize {
        let mut u = Unit::new();
        let header = u.header(None, 0);
        open(&mut u.b);
        let before = u.b.js_scope.as_ref().unwrap().sites.len();
        let values: Vec<NodeId> = (0..references)
            .map(|_| u.b.new_node(View::JQualified { module: ImportId(0), member: None }, 0))
            .collect();
        let sites = &u.b.js_scope.as_ref().unwrap().sites[before..];
        assert_eq!(sites.len(), references);
        assert!(sites.iter().zip(&values).all(|(site, &node)| site.node == node));
        let gone = u.b.new_node(View::JArray { values: &values }, 0);
        u.b.release(gone);
        let sites = &u.b.js_scope.as_ref().unwrap().sites[before..];
        assert_eq!(sites.len(), references);
        assert!(sites.iter().all(|site| site.node == NodeId(u32::MAX)));
        let null = u.b.new_node(View::JNull, 0);
        let body = u.ret(null);
        let (_, scope) = u.function(header, &[body]);
        assert_eq!(u.free(scope), []);
        u.log().steps
    }

    #[test]
    fn ten_thousand_module_references_built_and_released_cost_one_step_each_at_the_close() {
        // A reference built pushes one site; its release writes that site
        // (cleared above, and no step); the close reads every site of its
        // range once, a cleared one included, and joins nothing: one step
        // a reference, as for references that stay
        // (`ten_thousand_module_references_cost_one_step_each`).
        let (small, large) = (steps_of_released_module_references(1_000), steps_of_released_module_references(10_000));
        println!("released module references, steps: 1,000 {small}, 10,000 {large}");
        assert_eq!(large - small, 9_000);
    }

    /// The steps of the log for one function with `references` reads of one
    /// outer variable.
    fn steps_of_references(references: usize) -> usize {
        let mut u = Unit::new();
        let x = u.local("x");
        let header = u.header(None, 0);
        open(&mut u.b);
        let reads = vec![x; references];
        let body = u.read(&reads);
        let body = u.ret(body);
        let (_, scope) = u.function(header, &[body]);
        assert_eq!(u.free(scope), [FreeRef::var(x)]);
        u.log().steps
    }

    #[test]
    fn ten_thousand_references_cost_one_step_each_at_the_close() {
        // No work where a reference is built; one step per site at the
        // close of the scope it was built in.
        let (small, large) = (steps_of_references(10_000), steps_of_references(20_000));
        assert_eq!(large - small, 10_000);
        assert!(small <= 10_000 + 8, "{small}");
    }

    /// The steps of the log for `depth` functions nested in one another,
    /// each reading `direct` times a local of its own, the innermost also
    /// the outermost variable `x`.
    fn steps_of_nesting(depth: usize, direct: usize) -> usize {
        let mut u = Unit::new();
        let x = u.local("x");
        let mut locals = Vec::new();
        let mut headers = Vec::new();
        for _ in 0..depth {
            headers.push(u.header(None, 0));
            open(&mut u.b);
            locals.push(u.local("v"));
        }
        let mut inner: Option<NodeId> = None;
        let (mut scopes, mut first) = (Vec::with_capacity(depth), 0);
        for level in (0..depth).rev() {
            let null = u.b.new_node(View::JNull, 0);
            let mut statements = vec![u.declare(locals[level], null)];
            let reads = vec![locals[level]; direct];
            let value = u.read(&reads);
            statements.push(u.effect(value));
            let value = match inner { Some(function) => function, None => u.read(&[x]) };
            statements.push(u.ret(value));
            let (function, scope) = u.function(headers[level], &statements);
            scopes.push(scope);
            inner = Some(function);
        }
        for scope in [scopes[0], scopes[depth / 2], scopes[depth - 1]] {
            // `free` settles again: only the first run is counted.
            let steps = u.log().steps;
            assert_eq!(u.free(scope), [FreeRef::var(x)]);
            if steps == 0 {
                first = u.log().steps;
            }
        }
        first
    }

    #[test]
    fn ten_thousand_nested_functions_read_each_site_once() {
        // One step per site, wherever it stands, and one per row `x` is
        // free in: the cost per function does not depend on the depth.
        let (small, large) = (steps_of_nesting(5_000, 1), steps_of_nesting(10_000, 1));
        assert!(large <= 2 * small + 8, "{small} -> {large}");
        assert!(large <= 10_000 * 8, "{large}");
        let more_sites = steps_of_nesting(10_000, 3);
        assert_eq!(more_sites - large, 2 * 10_000);
    }

    /// `let f = param => { return param' => [[param], param'] }`, where
    /// `[param]` was built before the inner scope opened (as the
    /// argument of an external's dispatch function): the unit, its
    /// statement, the rows of `f` and the inner function, `param` and `param'`.
    fn moved_argument() -> (Unit, NodeId, [ScopeId; 2], [VarId; 2]) {
        let mut u = Unit::new();
        let (f, outer_param) = (u.local("f"), u.local("param"));
        let outer = u.header(Some(outer_param), 1);
        open(&mut u.b);
        let moved = u.read(&[outer_param]);
        open(&mut u.b);
        let fresh = u.local("param");
        let inner = u.header(Some(fresh), 1);
        adopt(&mut Rows::default(), &mut u.b, &Rows::from_node(moved));
        let own = u.b.new_node(View::Var { var: fresh }, 0);
        let call = u.b.new_node(View::JArray { values: &[moved, own] }, 0);
        let result = u.ret(call);
        let (literal, inner_scope) = u.function(inner, &[result]);
        let result = u.ret(literal);
        let (f_value, outer_scope) = u.function(outer, &[result]);
        let declare_f = u.declare(f, f_value);
        (u, declare_f, [outer_scope, inner_scope], [outer_param, fresh])
    }

    #[test]
    fn an_expression_built_before_the_scope_opened_is_adopted() {
        // G10: the sites of `[param]` are before the scope's range; without
        // `adopt` the inner function's free list is empty.
        let (mut u, _, [outer, inner], [outer_param, fresh]) = moved_argument();
        assert_eq!(u.free(inner), [FreeRef::var(outer_param)]);
        assert_eq!(u.free(outer), []);
        assert_eq!((u.log().home(outer_param), u.log().home(fresh)), (outer, inner));
        // The array and the reference.
        assert_eq!(u.log().adopted_nodes, 2);
    }

    #[test]
    fn the_fresh_parameter_of_a_partial_application_does_not_take_the_name_of_an_adopted_local() {
        // `emit::naming`,
        // `a_function_inherits_the_names_of_what_an_expression_moved_into_it_reads`.
        let (mut u, statement, _, [outer_param, fresh]) = moved_argument();
        let (names, replayed) = u.names(&[statement], &[]);
        assert_eq!((name(&names, outer_param), name(&names, fresh)), (Some("param"), Some("param$1")));
        assert_eq!(replayed.unnamed_references, 0);
    }

    /// `let f = () => { let v = null; return param => [() => { let v' = [v];
    /// return [v'] }, param] }`, where the inner literal was closed before
    /// the expansion's scope opened: the unit, its statement, the rows of
    /// `f`, the literal and the expansion, `v` and `v'`; and the steps and
    /// nodes of the one `adopt`.
    fn adopted_literal() -> (Unit, NodeId, [ScopeId; 3], [VarId; 2], [usize; 2]) {
        let mut u = Unit::new();
        let (f, v, inner_v) = (u.local("f"), u.local("v"), u.local("v"));
        let outer = u.header(None, 0);
        open(&mut u.b);
        let null = u.b.new_node(View::JNull, 0);
        let declare_v = u.declare(v, null);
        let literal_header = u.header(None, 0);
        open(&mut u.b);
        let captured = u.read(&[v]);
        let declare_inner = u.declare(inner_v, captured);
        let result = u.read(&[inner_v]);
        let result = u.ret(result);
        let (literal, literal_scope) = u.function(literal_header, &[declare_inner, result]);
        open(&mut u.b);
        let fresh = u.local("param");
        let inner = u.header(Some(fresh), 1);
        let before = (u.log().steps, u.log().adopted_nodes);
        adopt(&mut Rows::default(), &mut u.b, &Rows::from_node(literal));
        let cost = [u.log().steps - before.0, u.log().adopted_nodes - before.1];
        let own = u.b.new_node(View::Var { var: fresh }, 0);
        let call = u.b.new_node(View::JArray { values: &[literal, own] }, 0);
        let result = u.ret(call);
        let (expansion, inner_scope) = u.function(inner, &[result]);
        let result = u.ret(expansion);
        let (f_value, outer_scope) = u.function(outer, &[declare_v, result]);
        let declare_f = u.declare(f, f_value);
        (u, declare_f, [outer_scope, literal_scope, inner_scope], [v, inner_v], cost)
    }

    #[test]
    fn an_adopted_function_literal_moves_into_the_scope_and_is_not_entered() {
        let (mut u, _, [outer, literal, inner], [v, _], cost) = adopted_literal();
        assert_eq!(u.free(literal), [FreeRef::var(v)]);
        assert_eq!(u.free(inner), [FreeRef::var(v)]);
        assert_eq!(u.free(outer), []);
        // The literal; its body is not read.
        assert_eq!(cost, [1, 1]);
    }

    #[test]
    fn a_function_literal_inside_an_adopted_expression_is_replayed_where_it_stands() {
        // The literal stands in the expansion's `return`: its scope is
        // entered inside the expansion's and inherits the names of `v`.
        let (mut u, statement, _, [v, inner_v], _) = adopted_literal();
        let (names, replayed) = u.names(&[statement], &[]);
        assert_eq!((name(&names, v), name(&names, inner_v)), (Some("v"), Some("v$1")));
        assert_eq!(replayed.unnamed_references, 0);
    }

    #[test]
    fn the_scrutinee_of_a_dispatch_function_is_adopted() {
        // `external_dispatch`: `(() => { switch (p) {} })()` inside
        // `p => ...`; the scrutinee was lowered before the function.
        let mut u = Unit::new();
        let p = u.local("p");
        let outer = u.header(Some(p), 1);
        open(&mut u.b);
        let arg = u.b.new_node(View::Var { var: p }, 0);
        open(&mut u.b);
        adopt(&mut Rows::default(), &mut u.b, &Rows::from_node(arg));
        let header = u.b.switch_header(crate::bir::SwitchInput {
            keys: Vec::new(),
            clauses: Vec::new(),
            constants: 0,
            consts_full: false,
            blocks_full: false,
            has_default: false,
            dispatch: crate::lambda::SwitchDispatch::Direct,
        });
        let switch = u.b.new_node(View::SSwitch { scrutinee: arg, actions: &[], header }, 1);
        let dispatch = u.header(None, 0);
        let (function, inner_scope) = u.function(dispatch, &[switch]);
        let result = u.ret(function);
        let (_, outer_scope) = u.function(outer, &[result]);
        assert_eq!(u.free(inner_scope), [FreeRef::var(p)]);
        assert_eq!(u.free(outer_scope), []);
        assert_eq!(u.log().adopted_nodes, 1);
    }

    #[test]
    fn a_module_reference_in_an_adopted_expression_is_free_in_the_function() {
        let mut u = Unit::new();
        let outer = u.header(None, 0);
        open(&mut u.b);
        let module = u.b.new_node(View::JQualified { module: ImportId(0), member: None }, 0);
        open(&mut u.b);
        adopt(&mut Rows::default(), &mut u.b, &Rows::from_node(module));
        let result = u.ret(module);
        let inner = u.header(None, 0);
        let (function, inner_scope) = u.function(inner, &[result]);
        let result = u.ret(function);
        let (_, outer_scope) = u.function(outer, &[result]);
        assert_eq!(u.free(inner_scope), [FreeRef::import(ImportId(0))]);
        assert_eq!(u.free(outer_scope), [FreeRef::import(ImportId(0))]);
    }

    /// The steps and nodes of adopting `[x, x, ...]` with `references`
    /// reads; with `in_literal` the reads are the body of a closed function
    /// literal and the literal is adopted.
    fn cost_of_adopting(references: usize, in_literal: bool) -> [usize; 2] {
        let mut u = Unit::new();
        let x = u.local("x");
        let outer = u.header(None, 0);
        open(&mut u.b);
        let reads = vec![x; references];
        let moved = if in_literal {
            let header = u.header(None, 0);
            open(&mut u.b);
            let body = u.read(&reads);
            let body = u.ret(body);
            u.function(header, &[body]).0
        } else {
            u.read(&reads)
        };
        open(&mut u.b);
        let before = (u.log().steps, u.log().adopted_nodes);
        adopt(&mut Rows::default(), &mut u.b, &Rows::from_node(moved));
        let cost = [u.log().steps - before.0, u.log().adopted_nodes - before.1];
        let result = u.ret(moved);
        let inner = u.header(None, 0);
        let (function, scope) = u.function(inner, &[result]);
        assert_eq!(u.free(scope), [FreeRef::var(x)]);
        let result = u.ret(function);
        u.function(outer, &[result]);
        cost
    }

    #[test]
    fn ten_thousand_adopted_nodes_cost_one_step_each_and_a_literal_its_free_entries() {
        let (small, large) = (cost_of_adopting(10_000, false), cost_of_adopting(20_000, false));
        assert_eq!(large[0] - small[0], 10_000);
        // The array and its operands.
        assert_eq!((small[1], large[1]), (10_001, 20_001));
        // A closed literal costs the same whatever its body holds.
        assert_eq!(cost_of_adopting(10, true), cost_of_adopting(10_000, true));
        assert_eq!(cost_of_adopting(10_000, true)[1], 1);
    }

    /// A unit of `count` declarations `let k = () => { let v = [v0]; return
    /// [v] }` after `let v0 = null`: every function captures the outer `v`,
    /// so every local is `v$1`. Returns the unit and its statements.
    fn functions(count: usize) -> (Unit, Vec<NodeId>) {
        let mut u = Unit::new();
        let outer = u.local("v");
        let null = u.b.new_node(View::JNull, 0);
        let mut statements = vec![u.declare(outer, null)];
        for _ in 0..count {
            let (binder, local) = (u.local("k"), u.local("v"));
            let header = u.header(None, 0);
            open(&mut u.b);
            let value = u.read(&[outer]);
            let declare = u.declare(local, value);
            let result = u.read(&[local]);
            let result = u.ret(result);
            let (value, _) = u.function(header, &[declare, result]);
            statements.push(u.declare(binder, value));
        }
        (u, statements)
    }

    #[test]
    fn the_replay_is_linear_in_statements_and_rows() {
        let run = |count: usize| {
            let (mut u, statements) = functions(count);
            let (names, replayed) = u.names(&statements, &[]);
            assert_eq!(name(&names, VarId(2)), Some("v$1"));
            replayed
        };
        let (small, large) = (run(1_000), run(10_000));
        // Per function: its declaration and the two statements of its body;
        // one row; the free variable and the binder reserved.
        assert_eq!(large.statements - small.statements, 3 * 9_000);
        assert_eq!(large.scopes - small.scopes, 9_000);
        assert_eq!(large.reserved - small.reserved, 2 * 9_000);
        // The descent for the literals reads, on rows, each expression
        // node of the statements once: the literal of a declaration, and
        // the array and the reference of each statement of its body.
        assert_eq!(large.descended - small.descended, 5 * 9_000);
        // The steps are the four counts: eleven a function, and a
        // constant at both sizes. The first declaration adds two (the
        // statement and its value); the body of the last function takes
        // four away, the array and the reference of each of its two
        // statements: the unit's last literal is found at its
        // declaration, and nothing after it is descended. So the steps
        // are two short of eleven a function, and those at 10,000 are
        // ten times those at 1,000 and nine times that more.
        assert_eq!(large.steps(), large.statements + large.scopes + large.reserved + large.descended);
        let short = 11 * 1_000 - small.steps();
        assert_eq!(short, 2);
        assert_eq!(large.steps(), 10 * small.steps() + 9 * short);
    }

    #[test]
    fn a_warm_replay_of_a_unit_with_functions_allocates_nothing() {
        // Gap 3: entering a function and assigning a suffixed name in an
        // inherited group allocate nothing once the tables are warm.
        let (mut u, statements) = functions(10_000);
        let root = u.block(&statements);
        let program = Program { imports: &[], reservations: &[], exports: &[], raw: &[], removed: &[] };
        let (mut tables, mut scratch, mut printed) = (Tables::default(), Scratch::default(), Printed::default());
        let mut rows = Rows::default();
        let lists = u.b.lists.storage_shape().0;
        let first = replay(&mut rows, &mut u.b, &mut Rows::stmt_from_node(root), &u.idents, &program, (&mut tables, &mut scratch), &mut printed);
        // A replay writes each list again into the pool, which keeps the
        // old ones: room for what the first one wrote.
        let growth = u.b.lists.storage_shape().0 - lists;
        u.b.lists.reserve_test_growth(growth);
        let allocations = allocation_counter::measure(|| {
            let second = replay(&mut rows, &mut u.b, &mut Rows::stmt_from_node(root), &u.idents, &program, (&mut tables, &mut scratch), &mut printed);
            assert_eq!(second, first);
        });
        assert_eq!(allocations.count_total, 0, "{allocations:?}");
        assert_eq!(printed.names[2].map(|name| name.to_string()).as_deref(), Some("v$1"));
    }

    #[test]
    fn ten_thousand_literals_on_one_spine_are_found_in_one_read_a_node() {
        // `[f1, [f2, [f3, ...]]]` in one statement: literal `k` is `k`
        // arrays below its statement. The spine has two nodes a literal
        // (the literal and its array) and the `null` that ends it; the
        // descent of the statement reads each once. It finds every
        // literal of the unit there, so no body's `return` is descended
        // after it.
        let run = |count: usize| {
            let mut u = Unit::new();
            let mut literals = Vec::new();
            for _ in 0..count {
                let header = u.header(None, 0);
                open(&mut u.b);
                let null = u.b.new_node(View::JNull, 0);
                let body = u.ret(null);
                literals.push(u.function(header, &[body]).0);
            }
            let mut spine = u.b.new_node(View::JNull, 0);
            for literal in literals.into_iter().rev() {
                spine = u.b.new_node(View::JArray { values: &[literal, spine] }, 0);
            }
            let statement = u.effect(spine);
            u.names(&[statement], &[]).1
        };
        let (small, large) = (run(1_000), run(10_000));
        // Two nodes a literal and the `null`, each read once: a replay
        // that descended the statement twice would read 40,002.
        assert_eq!((small.descended, large.descended), (2 * 1_000 + 1, 2 * 10_000 + 1));
        // The rest of the replay: the statement and each body's `return`,
        // one row a literal, nothing reserved.
        assert_eq!((large.statements, large.scopes, large.reserved), (10_001, 10_000, 0));
    }

    #[test]
    fn ten_thousand_nested_lists_move_each_statement_once() {
        // `if (v) { v; if (v) { v; ... } }`, `depth` conditionals deep,
        // each list a statement and the next conditional: the walk keeps
        // one frame an open list and one held statement a level, takes
        // each statement out of its list once and stages it once, whatever
        // the depth (no recursion: a recursive walk would not return from
        // 10,000 levels). The lists are those of conditionals, which stay
        // lists: a block statement in a list is spliced into it by the
        // seal (`the_seal_splices_ten_thousand_nested_blocks_into_one_list`).
        let guarded = |u: &mut Unit, v: VarId, inner: Option<NodeId>| {
            let value = u.read(&[v]);
            let effect = u.effect(value);
            let then_ = match inner {
                Some(inner) => u.block(&[effect, inner]),
                None => u.block(&[effect]),
            };
            let condition = u.var(v);
            u.b.new_node(View::SIf { condition, then_, else_: None }, 0)
        };
        let run = |depth: usize| {
            let mut u = Unit::new();
            let v = u.local("v");
            let mut nested: Option<NodeId> = None;
            for _ in 0..depth {
                nested = Some(guarded(&mut u, v, nested));
            }
            let null = u.b.new_node(View::JNull, 0);
            let statements = [u.declare(v, null), nested.expect("a conditional")];
            let (names, replayed) = u.names(&statements, &[]);
            assert_eq!(name(&names, v), Some("v"));
            replayed
        };
        let (small, large) = (run(1_000), run(10_000));
        // A level: its statement and its conditional. One move a
        // statement.
        assert_eq!(large.statements - small.statements, 2 * 9_000);
        assert_eq!((small.moves, large.moves), (small.statements, large.statements));
        // Every statement is in one list, and no list is walked twice: the
        // steps of the walk grow with the statements and nothing else.
        assert_eq!((large.scopes, large.reserved), (small.scopes, small.reserved));
        // A warm walk as deep allocates nothing.
        let mut u = Unit::new();
        let v = u.local("v");
        let value = u.read(&[v]);
        let mut nested = u.effect(value);
        for _ in 0..10_000 {
            nested = guarded(&mut u, v, Some(nested));
        }
        let root = u.block(&[nested]);
        let program = Program { imports: &[], reservations: &[], exports: &[], raw: &[], removed: &[] };
        let (mut tables, mut scratch, mut printed) = (Tables::default(), Scratch::default(), Printed::default());
        let mut rows = Rows::default();
        let first = replay(&mut rows, &mut u.b, &mut Rows::stmt_from_node(root), &u.idents, &program, (&mut tables, &mut scratch), &mut printed);
        let allocations = allocation_counter::measure(|| {
            let second = replay(&mut rows, &mut u.b, &mut Rows::stmt_from_node(root), &u.idents, &program, (&mut tables, &mut scratch), &mut printed);
            assert_eq!(second, first);
        });
        assert_eq!(allocations.count_total, 0, "{allocations:?}");
        // The effects (the innermost among them) and the conditionals.
        assert_eq!((first.moves, first.statements), (20_001, 20_001));
    }

    // ---- The seal (THREE_TREES 11.4, "T6u: the seal") ----

    /// The statements of a printed unit: the text without the three empty
    /// lines before it and the comment that ends it.
    fn statements_of(text: &str) -> &str {
        let text = &text[..text.rfind("/*").expect("a printed unit")];
        text.strip_prefix("\n\n\n").unwrap_or(text)
    }

    /// One form sealed (`Unit::sealed`: the text is the flatten pass's):
    /// the statements printed, and what the seal did.
    fn seal_of(build: impl FnOnce(&mut Unit) -> Vec<NodeId>) -> (String, Sealed) {
        let mut u = Unit::new();
        let statements = build(&mut u);
        let (text, sealed, replayed) = u.sealed(&statements);
        assert_eq!(replayed.moves, replayed.statements);
        assert_eq!(sealed.seal_dropped_literals, 0);
        (statements_of(&text).to_string(), sealed)
    }

    /// What the seal did, in the order `(offered, [F1, F2, F3, F4, F5, F6,
    /// F7 and F8], dropped, groups)`; no form but the one that says so
    /// drops a function literal.
    fn did(sealed: Sealed) -> (usize, [usize; 7], usize, usize) {
        let s = sealed;
        (s.seal_offered, [s.seal_f1, s.seal_f2, s.seal_f3, s.seal_f4, s.seal_f5, s.seal_f6, s.seal_f78], s.seal_dropped, s.seal_groups)
    }

    fn one(b: &mut Bir) -> NodeId {
        crate::bir::j::plain::int(b, 1)
    }

    #[test]
    fn f1_a_sequence_used_for_its_effect_is_its_parts_in_the_list() {
        // `(f(), g()), h();`: each part a statement of the list the
        // sequence stood in, the nested sequence opened in its turn. Five
        // statements offered: the sequence, its two parts, the two parts
        // of the first.
        let (text, sealed) = seal_of(|u| {
            let (f, g, h) = (u.local("f"), u.local("g"), u.local("h"));
            let (a, b, c) = (u.call(f), u.call(g), u.call(h));
            let inner = u.seq(a, b);
            let chain = u.seq(inner, c);
            vec![u.effect(chain)]
        });
        assert_eq!(text, "f();\n\ng();\n\nh();\n\n");
        assert_eq!(did(sealed), (5, [2, 0, 0, 0, 0, 0, 0], 0, 0));
        // `f(), 1;`: a part with no effect is an empty block in the list
        // (the pass's `S::exp`), which prints as the empty line after
        // `f();`. It is not dropped: the pass maps the parts of F1 once.
        let (text, sealed) = seal_of(|u| {
            let f = u.local("f");
            let a = u.call(f);
            let one = one(&mut u.b);
            let chain = u.seq(a, one);
            vec![u.effect(chain)]
        });
        assert_eq!(text, "f();\n\n\n");
        assert_eq!(did(sealed), (3, [1, 0, 0, 0, 0, 0, 0], 0, 0));
        // `[f(), g()], h();`: a part that a rule makes several statements
        // of is ONE statement of the list, a block that keeps its braces
        // (the pass splices one level): the group frame. Its statements are
        // printed as those around it (js_dump.ml:1262).
        let (text, sealed) = seal_of(|u| {
            let (f, g, h) = (u.local("f"), u.local("g"), u.local("h"));
            let (a, b, c) = (u.call(f), u.call(g), u.call(h));
            let literal = u.tuple(&[a, b]);
            let chain = u.seq(literal, c);
            vec![u.effect(chain)]
        });
        assert_eq!(text, "f();\n\ng();\n\nh();\n\n");
        assert_eq!(did(sealed), (5, [1, 1, 0, 0, 0, 0, 0], 0, 1));
    }

    #[test]
    fn f2_a_block_literal_used_for_its_effect_is_its_elements() {
        // `[f(), 1, g()];`: an element a statement, the one with no effect
        // an empty block.
        let (text, sealed) = seal_of(|u| {
            let (f, g) = (u.local("f"), u.local("g"));
            let (a, b) = (u.call(f), u.call(g));
            let one = one(&mut u.b);
            let literal = u.tuple(&[a, one, b]);
            vec![u.effect(literal)]
        });
        assert_eq!(text, "f();\n\n\ng();\n\n");
        assert_eq!(did(sealed), (4, [0, 1, 0, 0, 0, 0, 0], 0, 0));
        // `[1];`: nothing is left of the statement.
        let (text, sealed) = seal_of(|u| {
            let one = one(&mut u.b);
            let literal = u.tuple(&[one]);
            vec![u.effect(literal)]
        });
        assert_eq!(text, "");
        assert_eq!(did(sealed), (1, [0, 1, 0, 0, 0, 0, 0], 1, 0));
    }

    #[test]
    fn f3_a_conditional_used_for_its_effect_is_an_if_of_the_branches_with_an_effect() {
        // `test ? yes : no;` by which of the three has an effect.
        let shape = |yes: bool, no: bool, test: bool| {
            let (text, sealed) = seal_of(|u| {
                let (f, g, h, c, x) = (u.local("f"), u.local("g"), u.local("h"), u.local("c"), u.local("x"));
                let condition = if test { u.call(h) } else { u.var(c) };
                let then_ = if yes { u.call(f) } else { u.var(x) };
                let else_ = if no { u.call(g) } else { u.var(x) };
                let value = u.cond(condition, then_, else_);
                vec![u.effect(value)]
            });
            (text, did(sealed))
        };
        let f3 = [0, 0, 1, 0, 0, 0, 0];
        // Both branches: the `if`, then each branch offered in its list.
        assert_eq!(shape(true, true, false), ("if (c) {\n  f();\n} else {\n  g();\n}\n\n".to_string(), (3, f3, 0, 0)));
        assert_eq!(shape(true, false, false), ("if (c) {\n  f();\n}\n\n".to_string(), (2, f3, 0, 0)));
        // Only the second: the test negated.
        assert_eq!(shape(false, true, false), ("if (!c) {\n  g();\n}\n\n".to_string(), (2, f3, 0, 0)));
        // Neither, and a test with an effect: the test is the statement.
        assert_eq!(shape(false, false, true), ("h();\n\n".to_string(), (1, f3, 0, 0)));
        // None of the three: nothing is left.
        assert_eq!(shape(false, false, false), (String::new(), (1, f3, 1, 0)));
    }

    #[test]
    fn f4_an_assignment_of_a_sequence_is_its_head_then_the_assignment() {
        // `x = (f(), g());`. No unit of either corpus has the form (the
        // lowering writes the head before the assignment where it builds
        // one), eleven lowering tests do.
        let (text, sealed) = seal_of(|u| {
            let (f, g, x) = (u.local("f"), u.local("g"), u.local("x"));
            let (a, b) = (u.call(f), u.call(g));
            let value = u.seq(a, b);
            let target = u.var(x);
            let assignment = u.b.new_node(View::JBin { left: target, right: value }, crate::js_ir::BinOp::Eq as u16);
            vec![u.effect(assignment)]
        });
        assert_eq!(text, "f();\n\nx = g();\n\n");
        assert_eq!(did(sealed), (3, [0, 0, 0, 1, 0, 0, 0], 0, 0));
    }

    #[test]
    fn f5_a_returned_conditional_is_an_if_of_returns() {
        // `return c ? (d ? f() : g()) : h();`: the `return` of a branch is
        // offered where the walk reaches the `if`'s list, so the nested
        // conditional is opened too.
        let (text, sealed) = seal_of(|u| {
            let (f, g, h, c, d) = (u.local("f"), u.local("g"), u.local("h"), u.local("c"), u.local("d"));
            let (a, b, e) = (u.call(f), u.call(g), u.call(h));
            let (outer, inner) = (u.var(c), u.var(d));
            let nested = u.cond(inner, a, b);
            let value = u.cond(outer, nested, e);
            vec![u.ret(value)]
        });
        assert_eq!(text, "if (c) {\n  if (d) {\n    return f();\n  } else {\n    return g();\n  }\n} else {\n  return h();\n}\n\n");
        assert_eq!(did(sealed), (5, [0, 0, 0, 0, 2, 0, 0], 0, 0));
    }

    #[test]
    fn f6_a_returned_sequence_is_its_heads_then_the_return() {
        // `return ((f(), 1), g()), h();`: the heads are mapped twice by
        // the pass, so the head with no effect is dropped, not kept as an
        // empty block as F1 alone keeps it.
        let (text, sealed) = seal_of(|u| {
            let (f, g, h) = (u.local("f"), u.local("g"), u.local("h"));
            let (a, b, c) = (u.call(f), u.call(g), u.call(h));
            let one = one(&mut u.b);
            let heads = u.seq(a, one);
            let heads = u.seq(heads, b);
            let value = u.seq(heads, c);
            vec![u.ret(value)]
        });
        assert_eq!(text, "f();\n\ng();\n\nreturn h();\n\n");
        assert_eq!(did(sealed), (6, [2, 0, 0, 0, 0, 1, 0], 1, 0));
    }

    #[test]
    fn f7_and_f8_a_block_in_a_list_is_its_statements_in_the_list() {
        // `{ f(); } { {} { g(); h(); } }`: a block of one statement (F7,
        // which no lowering test and no unit of either corpus builds: the
        // lowering makes a block statement only of more than one), an
        // empty block and blocks of several (F8), nested.
        let (text, sealed) = seal_of(|u| {
            let (f, g, h) = (u.local("f"), u.local("g"), u.local("h"));
            let (a, b, c) = (u.call(f), u.call(g), u.call(h));
            let (a, b, c) = (u.effect(a), u.effect(b), u.effect(c));
            let one = u.braces(&[a]);
            let empty = u.braces(&[]);
            let inner = u.braces(&[b, c]);
            let outer = u.braces(&[empty, inner]);
            vec![one, outer]
        });
        assert_eq!(text, "f();\n\ng();\n\nh();\n\n");
        assert_eq!(did(sealed), (7, [0, 0, 0, 0, 0, 0, 4], 0, 0));
    }

    #[test]
    fn the_heads_of_a_returned_sequence_are_sealed_with_their_tests_entered() {
        // `((() => { f(), g() })()) ? f() : g()`, alone and as the head of
        // a returned sequence. Alone, the pass does not map the test of
        // the `if` it writes: the literal's body keeps its sequence. As a
        // head of F6 the result is mapped a second time, which enters the
        // test: the body is two statements (`Mode::Entered`).
        let form = |returned: bool| {
            seal_of(|u| {
                let (f, g, h) = (u.local("f"), u.local("g"), u.local("h"));
                let header = u.header(None, 0);
                open(&mut u.b);
                let (a, b) = (u.call(f), u.call(g));
                let both = u.seq(a, b);
                let body = u.effect(both);
                let (literal, _) = u.function(header, &[body]);
                let info = u.b.js_info(crate::bir::JsPayload::Call(Default::default()));
                let test = u.b.new_node(View::JCall { callee: literal, args: &[], info }, 0);
                let (yes, no) = (u.call(f), u.call(g));
                let value = u.cond(test, yes, no);
                if returned {
                    let last = u.call(h);
                    let value = u.seq(value, last);
                    vec![u.ret(value)]
                } else {
                    vec![u.effect(value)]
                }
            })
        };
        let (text, sealed) = form(false);
        assert_eq!(text, "if ((() => (f(), g()))()) {\n  f();\n} else {\n  g();\n}\n\n");
        assert_eq!(did(sealed), (4, [0, 0, 1, 0, 0, 0, 0], 0, 0));
        let (text, sealed) = form(true);
        assert_eq!(text, "if ((() => {\n    f();\n    g();\n  })()) {\n  f();\n} else {\n  g();\n}\n\nreturn h();\n\n");
        assert_eq!(did(sealed), (8, [1, 0, 1, 0, 0, 1, 0], 0, 0));
    }

    #[test]
    fn a_function_literal_in_a_branch_the_seal_drops_is_not_entered() {
        // `function F() { c ? (() => [y]) : f(); }`: F3 keeps the branch
        // with an effect and drops the literal. The flatten pass drops it
        // too, and the text is the pass's. The free list of `F` had `y`
        // while the literal was there; the lists are settled after the
        // seal, so `F` reserves `c` and `f` only.
        let mut u = Unit::new();
        let (y, c, f, big) = (u.local("y"), u.local("c"), u.local("f"), u.local("F"));
        let (dy, dc, df) = (u.declare_read(y, &[]), u.declare_read(c, &[]), u.declare_read(f, &[]));
        let outer = u.header(None, 0);
        open(&mut u.b);
        let inner = u.header(None, 0);
        open(&mut u.b);
        let read = u.read(&[y]);
        let result = u.ret(read);
        let (literal, _) = u.function(inner, &[result]);
        let (test, call) = (u.var(c), u.call(f));
        let value = u.cond(test, literal, call);
        let statement = u.effect(value);
        let (function, scope) = u.function(outer, &[statement]);
        assert_eq!(u.free(scope).len(), 3);
        let declare = u.declare(big, function);
        // `F` and `y` are read after it, or both would be dead.
        let read = u.read(&[big, y]);
        let read = u.effect(read);
        let (text, sealed, replayed) = u.sealed(&[dy, dc, df, declare, read]);
        assert!(text.contains("function F() {\n  if (!c) {\n    f();\n  }\n}\n"), "{text}");
        assert_eq!(did(sealed), (7, [0, 0, 1, 0, 0, 0, 0], 0, 0));
        // The counter check mode reports for the form.
        assert_eq!(sealed.seal_dropped_literals, 1);
        // One row read (that of `F`), its two free entries and its
        // binder reserved; the row of the dropped literal is never read,
        // and no reference is left unnamed.
        assert_eq!((replayed.scopes, replayed.reserved, replayed.unnamed_references), (1, 3, 0));
    }

    #[test]
    fn the_seal_offers_each_statement_once_at_any_width_and_depth() {
        // `(((f(), f()), f()), ...);`, `count` calls in one statement: F1
        // opens a sequence once and offers each part once, so `2 * count -
        // 1` statements are offered (the sequences and the calls) and the
        // work stack is never deeper than the chain. A body that offered a
        // statement twice would read twice the number.
        let chain = |count: usize| {
            let (listed, sealed, replayed) = {
                let mut u = Unit::new();
                let f = u.local("f");
                let mut value = u.call(f);
                for _ in 1..count {
                    let next = u.call(f);
                    value = u.seq(value, next);
                }
                let statement = u.effect(value);
                u.sealed_deep(&[statement])
            };
            assert_eq!((listed, replayed.statements, replayed.moves), (count, count, count));
            (sealed.seal_offered, sealed.seal_f1, replayed.steps())
        };
        let (small, large) = (chain(1_000), chain(10_000));
        assert_eq!((small.0, small.1), (2 * 1_000 - 1, 1_000 - 1));
        assert_eq!((large.0, large.1), (2 * 10_000 - 1, 10_000 - 1));
        assert!(small.2 >= 1_000 && large.2 <= 11 * small.2, "{small:?} {large:?}");
        assert!(small.0 >= 1_000 && large.0 <= 11 * small.0, "{small:?} {large:?}");
    }

    #[test]
    fn the_seal_splices_ten_thousand_nested_blocks_into_one_list() {
        // `{ f(); { f(); { ... } } }`, `depth` blocks deep: every
        // statement ends in the one list, each block is opened once (F8)
        // and each statement offered once; no recursion.
        let nested = |depth: usize| {
            let mut u = Unit::new();
            let f = u.local("f");
            let call = u.call(f);
            let mut block = u.effect(call);
            for _ in 0..depth {
                let call = u.call(f);
                let effect = u.effect(call);
                block = u.braces(&[effect, block]);
            }
            let (listed, sealed, replayed) = u.sealed_deep(&[block]);
            assert_eq!((listed, replayed.statements, replayed.moves), (depth + 1, depth + 1, depth + 1));
            (sealed.seal_offered, sealed.seal_f78, replayed.steps())
        };
        let (small, large) = (nested(1_000), nested(10_000));
        assert_eq!((small.0, small.1), (2 * 1_000 + 1, 1_000));
        assert_eq!((large.0, large.1), (2 * 10_000 + 1, 10_000));
        assert!(small.2 >= 1_000 && large.2 <= 11 * small.2, "{small:?} {large:?}");
    }
    /// The branch of `c ? branch : h()` in four statements: 0 used for its
    /// effect, 1 as the head of a returned sequence (`Mode::Entered`,
    /// where the pass splices too), 2 returned, 3 returned after a head.
    #[test]
    fn a_branch_a_rule_rewrites_prints_as_the_pass_prints_it() {
        // The lists of the `if` F3 and F5 write. The pass puts what a
        // rule makes of a branch into the list as ONE block statement
        // (`j.stmt_list(&ifso)`, `j.stmt_list(&[c])`); the seal seals the
        // list like any other, so the parts are statements of the list
        // itself. The printer writes a block in a list without braces,
        // and no pass after the flatten pass reads the difference: each
        // shape of a branch, in each of four statements, prints the same
        // on both sides, as sealed and after the passes that follow
        // (`Unit::sealed`, both judges). THREE_TREES 11.4, "T6u: the
        // seal", decision 20.
        type Build = fn(&mut Unit, [VarId; 7]) -> NodeId;
        let branches: [(&str, Build, [&str; 4]); 9] = [
            ("seq", |u, v| { let (a, b) = (u.call(v[0]), u.call(v[1])); u.seq(a, b) },
                ["if (c) {\n  f();\n  g();\n} else {\n  h();\n}\n\n", "if (c) {\n  f();\n  g();\n} else {\n  h();\n}\n\nreturn k();\n\n", "if (c) {\n  f();\n  return g();\n} else {\n  return h();\n}\n\n", "k();\n\nif (c) {\n  f();\n  return g();\n} else {\n  return h();\n}\n\n"]),
            ("seq trivial", |u, v| { let a = u.call(v[0]); let one = one(&mut u.b); u.seq(a, one) },
                ["if (c) {\n  f();\n} else {\n  h();\n}\n\n", "if (c) {\n  f();\n} else {\n  h();\n}\n\nreturn k();\n\n", "if (c) {\n  f();\n  return 1;\n} else {\n  return h();\n}\n\n", "k();\n\nif (c) {\n  f();\n  return 1;\n} else {\n  return h();\n}\n\n"]),
            ("seq trivial mid", |u, v| { let (a, b) = (u.call(v[0]), u.call(v[1])); let one = one(&mut u.b); let s = u.seq(a, one); u.seq(s, b) },
                ["if (c) {\n  f();\n  g();\n} else {\n  h();\n}\n\n", "if (c) {\n  f();\n  g();\n} else {\n  h();\n}\n\nreturn k();\n\n", "if (c) {\n  f();\n  return g();\n} else {\n  return h();\n}\n\n", "k();\n\nif (c) {\n  f();\n  return g();\n} else {\n  return h();\n}\n\n"]),
            ("lit trivial first", |u, v| { let a = u.call(v[0]); let one = one(&mut u.b); u.tuple(&[one, a]) },
                ["if (c) {\n  f();\n} else {\n  h();\n}\n\n", "if (c) {\n  f();\n} else {\n  h();\n}\n\nreturn k();\n\n", "if (c) {\n  return [\n    1,\n    f()\n  ];\n} else {\n  return h();\n}\n\n", "k();\n\nif (c) {\n  return [\n    1,\n    f()\n  ];\n} else {\n  return h();\n}\n\n"]),
            ("lit two", |u, v| { let (a, b) = (u.call(v[0]), u.call(v[1])); u.tuple(&[a, b]) },
                ["if (c) {\n  f();\n  g();\n} else {\n  h();\n}\n\n", "if (c) {\n  f();\n  g();\n} else {\n  h();\n}\n\nreturn k();\n\n", "if (c) {\n  return [\n    f(),\n    g()\n  ];\n} else {\n  return h();\n}\n\n", "k();\n\nif (c) {\n  return [\n    f(),\n    g()\n  ];\n} else {\n  return h();\n}\n\n"]),
            ("assign seq", |u, v| { let (a, b) = (u.call(v[0]), u.call(v[1])); let value = u.seq(a, b); let target = u.var(v[5]); u.b.new_node(View::JBin { left: target, right: value }, crate::js_ir::BinOp::Eq as u16) },
                ["if (c) {\n  f();\n  x = g();\n} else {\n  h();\n}\n\n", "if (c) {\n  f();\n  x = g();\n} else {\n  h();\n}\n\nreturn k();\n\n", "if (c) {\n  return x = (f(), g());\n} else {\n  return h();\n}\n\n", "k();\n\nif (c) {\n  return x = (f(), g());\n} else {\n  return h();\n}\n\n"]),
            ("cond", |u, v| { let (a, b, d) = (u.call(v[0]), u.call(v[1]), u.var(v[4])); u.cond(d, a, b) },
                ["if (c) {\n  if (d) {\n    f();\n  } else {\n    g();\n  }\n} else {\n  h();\n}\n\n", "if (c) {\n  if (d) {\n    f();\n  } else {\n    g();\n  }\n} else {\n  h();\n}\n\nreturn k();\n\n", "if (c) {\n  if (d) {\n    return f();\n  } else {\n    return g();\n  }\n} else {\n  return h();\n}\n\n", "k();\n\nif (c) {\n  if (d) {\n    return f();\n  } else {\n    return g();\n  }\n} else {\n  return h();\n}\n\n"]),
            ("seq of lit", |u, v| { let (a, b, c) = (u.call(v[0]), u.call(v[1]), u.call(v[6])); let l = u.tuple(&[a, b]); u.seq(l, c) },
                ["if (c) {\n  f();\n  g();\n  k();\n} else {\n  h();\n}\n\n", "if (c) {\n  f();\n  g();\n  k();\n} else {\n  h();\n}\n\nreturn k();\n\n", "if (c) {\n  f();\n  g();\n  return k();\n} else {\n  return h();\n}\n\n", "k();\n\nif (c) {\n  f();\n  g();\n  return k();\n} else {\n  return h();\n}\n\n"]),
            ("seq of cond", |u, v| { let (a, b, c, d) = (u.call(v[0]), u.call(v[1]), u.call(v[6]), u.var(v[4])); let k = u.cond(d, a, b); u.seq(k, c) },
                ["if (c) {\n  if (d) {\n    f();\n  } else {\n    g();\n  }\n  k();\n} else {\n  h();\n}\n\n", "if (c) {\n  if (d) {\n    f();\n  } else {\n    g();\n  }\n  k();\n} else {\n  h();\n}\n\nreturn k();\n\n", "if (c) {\n  if (d) {\n    f();\n  } else {\n    g();\n  }\n  return k();\n} else {\n  return h();\n}\n\n", "k();\n\nif (c) {\n  if (d) {\n    f();\n  } else {\n    g();\n  }\n  return k();\n} else {\n  return h();\n}\n\n"]),
        ];
        for (name, build, expected) in branches {
            for (form, expected) in expected.into_iter().enumerate() {
                let (text, _) = seal_of(|u| {
                    let v = [u.local("f"), u.local("g"), u.local("h"), u.local("c"), u.local("d"), u.local("x"), u.local("k")];
                    let branch = build(u, v);
                    let (test, other) = (u.var(v[3]), u.call(v[2]));
                    let value = u.cond(test, branch, other);
                    match form {
                        0 => vec![u.effect(value)],
                        1 => {
                            let last = u.call(v[6]);
                            let value = u.seq(value, last);
                            vec![u.ret(value)]
                        }
                        2 => vec![u.ret(value)],
                        _ => {
                            let first = u.call(v[6]);
                            let value = u.seq(first, value);
                            vec![u.ret(value)]
                        }
                    }
                });
                assert_eq!(text, expected, "{name}, statement {form}");
            }
        }
    }
    /// The statement a rule writes for a located conditional has the
    /// conditional's location: the `if` of F3 and of F5, and the test
    /// that is left alone when neither branch of an F3 has an effect.
    #[test]
    fn the_statement_written_for_a_located_conditional_has_its_location() {
        use crate::bir::NodeFlags;
        use crate::bir::lower::js::Js;
        let mut locations = crate::lambda::LamLocTable::located(Default::default());
        let loc = locations.intern(crate::location::Location::new(Default::default(), 4, 12));
        for (form, kind) in [(0, crate::bir::Op::SIf), (1, crate::bir::Op::SIf), (2, crate::bir::Op::SExp)] {
            for located in [true, false] {
                let mut u = Unit::new();
                let (f, g, c, x) = (u.local("f"), u.local("g"), u.local("c"), u.local("x"));
                let (yes, no, test) = match form {
                    2 => (u.var(x), u.var(x), u.call(c)),
                    _ => (u.call(f), u.call(g), u.var(c)),
                };
                let value = u.cond(test, yes, no);
                if located {
                    let mut value = Rows::from_node(value);
                    Rows::default().locate(&mut u.b, &mut value, loc);
                }
                let statement = if form == 1 { u.ret(value) } else { u.effect(value) };
                let root = u.block(&[statement]);
                u.b.finish_bulk(root);
                splice(&mut u.b, root);
                u.b.validate(Some(root)).expect("the sealed tree is whole");
                let View::SBlock { statements } = u.b.view(root) else { panic!("the root list") };
                let written = statements[0];
                assert_eq!(u.b.node(written).op(), kind);
                assert_eq!(u.b.node(written).flags().contains(NodeFlags::JS_LOC_PRESENT), located);
                assert_eq!(u.b.cold(written).map(|cold| cold.loc), located.then_some(loc));
            }
        }
    }
}
