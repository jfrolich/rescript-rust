//! T4a (THREE_TREES 11.4, "T4a as built"): the unit's exports. The last
//! value of the top level is read for the export block where the lowering
//! completes it, and the exports are coerced on top-level rows:
//! O:209 extract_toplevel_exports and C:1099
//! coerce_toplevel_exports_with_name_reservations with the tail-move helpers
//! of the legacy shake module (S). OCaml references name the file under
//! `compiler/core` without its prefix: `coercion.ml` and `compile_main.ml`.
//!
//! Since T6x-e the export values, the fold's own declarations and the final
//! list are handles of the interface, and no function of the fold finds a
//! node from its id (THREE_TREES 11.4, "T6x-e and T6x-f: the fold reads
//! where its rows are"). A row says where its statement is (`Row::place`:
//! a place on the statement stack, an index in its block, or in `inserted`
//! or `tail`) and every read of it goes from there by reference
//! (`State::with_row`); a removed row is given up by whoever holds it and
//! released at once (decision 13). An expression the fold names is a
//! position (`At`: the initialiser of a row, or the export value in
//! hand). The uses of a moved variable are replaced by a walk of each
//! later row that holds one (`JsStmt::substitute`, decision 6). An id is
//! a key only: `row_of` is a table by id, filled from the ids of the
//! rows' statements and climbed with `Js::owner` from a site, and the
//! binder of a variable no row declares is given to `JsStmt::alias_at`.
use super::*;
use super::js::Pools;
use crate::emit::row::{self, flag};
use crate::lambda::TagInfo;
use crate::name::Name;

/// One top-level statement, in output order. Its index is stable for the
/// whole fold. It says where its statement is, and every read of the
/// statement goes from there by reference (`State::with_row`).
#[derive(Clone, Copy, Debug)]
pub(super) struct Row {
    /// Where the statement is: a row of the top level, its place on the
    /// statement stack (`StatementStack::placed_refs`); a `NESTED` row, its
    /// index among the statements of its block (`Row::parent`); an
    /// `INSERTED` row, its index in `Tables::inserted`; a `TAIL` row, its
    /// index in `Tables::tail`. In `coerced_list`, once a statement was
    /// taken out of a block that is dissolved: its index in
    /// `Tables::blocks`.
    place: u32,
    /// The flags below, and above `Row::PARENT` the row of the block of a
    /// `NESTED` row.
    bits: u32,
}
impl Row {
    /// The bits of `Row::bits` above the flags: the row of the block a
    /// `NESTED` row stands in.
    const PARENT: u32 = 9;
    /// A declaration (`SDecl`, `SRest`).
    const DECL: u32 = 1;
    /// The declaration has an initialiser.
    const VALUE: u32 = 2;
    /// The initialiser is a function literal.
    const FUNCTION: u32 = 4;
    /// The statement stands inside a top-level block statement.
    const NESTED: u32 = 8;
    /// A top-level block statement; its statements are the rows after it.
    const BLOCK: u32 = 16;
    /// The declaration moved to the export tail.
    const REMOVED: u32 = 32;
    /// A rebound export was inserted before this row.
    const ANCHOR: u32 = 64;
    /// A rebound export inserted before an `ANCHOR` row; it is written there.
    const INSERTED: u32 = 128;
    /// A declaration after the top level: a rebound export, or an export a
    /// finished top level left undeclared. No statement while the fold runs.
    const TAIL: u32 = 256;
    fn has(self, bits: u32) -> bool {
        self.bits & bits == bits
    }
    /// The row of the block a `NESTED` row stands in. O(1).
    fn parent(self) -> u32 {
        self.bits >> Row::PARENT
    }
}

/// S:249 TailMoveInitializerKind.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Qualified,
    Function,
    Literal,
    Other,
}

/// Where an expression the fold names is: the initialiser of a row (the
/// value of its statement, `JsStmt::value_of`, read at the row's place), or
/// the export value being coerced, which the caller holds (`At::VALUE`).
/// A position, not a node: it is read through `State::with_row` or the
/// caller's handle. 4 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct At(u32);
impl At {
    /// The export value in hand.
    const VALUE: At = At(u32::MAX);
    /// The initialiser of `row`. O(1).
    fn row(row: u32) -> At {
        debug_assert!(row != u32::MAX);
        At(row)
    }
    /// The row whose initialiser this is; `None` for the export value.
    /// O(1).
    fn of_row(self) -> Option<u32> {
        (self != At::VALUE).then_some(self.0)
    }
}

/// What a declaration row binds its variable to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Binds {
    /// `let x;`.
    Nothing,
    /// `let x = value`: the initialiser is `At::row` of the row.
    Value,
    /// A rest of a record (`SRest`): no initialiser the fold reads.
    Rest,
}

/// The initialiser of a declaration row, classified once where it is read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Init {
    Absent,
    Literal(At),
    Qualified(At),
    /// A reference to a variable (its origin) and where it is.
    Var(VarId, At),
    Fun,
    Other(At),
}

/// S:282 the expression a moved alias is replaced by. Every use is a copy.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Replacement {
    /// A reference to a variable.
    Var(VarId),
    /// A copy of an existing expression: a literal, a module member, or a
    /// chain of static field reads over one.
    Node(At),
    /// A module member without the source metadata of the node it is read from.
    Member(At),
}

/// What one pass over the sites of a variable found, relative to a row.
#[derive(Clone, Copy, Default)]
struct Mentions(u8);
impl Mentions {
    /// A reference in an earlier row.
    const PRIOR: u8 = 1;
    /// A reference in a later row.
    const LATER: u8 = 2;
    /// A reference in a later declaration's initialiser, outside functions.
    const LATER_INITIALISER: u8 = 4;
    /// A reference in a later declaration of a function literal.
    const LATER_FUNCTION: u8 = 8;
    /// A reference in a later row that is not a callee or a `new` target.
    const LATER_UNSAFE: u8 = 16;
    /// A reference in the row itself.
    const OWN: u8 = 32;
    fn has(self, bit: u8) -> bool {
        self.0 & bit != 0
    }
}

/// The tables of the fold. They keep their capacity between units of a test
/// that reuses them; a lowering owns one. `E` and `S` are the expression
/// and the statement handles of the interface.
pub(super) struct Tables<E, S> {
    /// The values of the exports, detached, in export order: the tables own
    /// them from `extract_exports` until `coerce_exports` consumes each.
    values: Vec<E>,
    rows: Vec<Row>,
    /// The first declaration row of each variable plus one. Dense by VarId.
    decl: Vec<u32>,
    /// The export index of each variable plus one. Dense by VarId.
    position: Vec<u32>,
    /// Alias chains: the variables on the chain being walked.
    seen: Vec<bool>,
    trail: Vec<VarId>,
    /// The row and the function bit of an ancestor a site walk has passed:
    /// zero unknown, one in no row, else `(row + 1) << 1 | under a function`.
    /// Dense by node; sized when the first site is read.
    row_of: Vec<u32>,
    path: Vec<NodeId>,
    /// The declaration rows that carry each export's name: first row plus
    /// one by export, next row plus one by row.
    name_head: Vec<u32>,
    name_tail: Vec<u32>,
    name_next: Vec<u32>,
    /// A name is a process-wide interned string, not a handle of the unit.
    names: ahash::AHashMap<Name, u32>,
    /// Rebound exports inserted before a row, by ascending row: the tables
    /// own each declaration until `coerced_list` moves it into the list.
    inserted: Vec<(u32, S)>,
    /// The declarations of the export tail (`Row::TAIL`), in row order,
    /// owned as `inserted` are.
    tail: Vec<S>,
    /// What `coerced_list` stages: each statement it takes out of a block
    /// it dissolves, until the list takes it (the entry is then `None`),
    /// and what it releases once the list is made (the dissolved blocks,
    /// the stand-in of a removed row that was held). Empty between calls.
    blocks: Vec<Option<S>>,
    /// The variable each export selects, in export order.
    pub(super) selected: Vec<VarId>,
    /// The fold is running: the declarations after the top level are not
    /// in the block yet (C:1238).
    folding: bool,
    /// The block was flattened: a moved alias did it (S:160 substitute_after).
    flattened: bool,
    /// The last row plus one with the bit, among the statements of the
    /// flattened block.
    last_function: u32,
    last_plain: u32,
    /// The last row plus one with a top-level effect; `u32::MAX` unread.
    last_effect: u32,
    /// The references to the variable of the last collecting `mentions`
    /// pass that stand in a later row, as the rows that hold one, each
    /// once, in the order the pass met them: what `substitute_after`
    /// walks.
    later: Vec<u32>,
    /// The number of those references each row holds. Dense by row, zero
    /// for a row that is not in `later`; sized by the first collecting
    /// pass that finds one.
    later_uses: Vec<u32>,
    /// Rows, exports, alias-chain links, sites and ancestors visited.
    pub(super) steps: usize,
    /// Sites read from a variable's chain, released ones included.
    pub(super) site_visits: usize,
    #[cfg(test)]
    arms: Vec<Arm>,
    #[cfg(test)]
    resolved: Vec<Resolved>,
}

/// Written out because a derived `Default` would ask the handles for one.
impl<E, S> Default for Tables<E, S> {
    /// Empty tables. Cost: O(1), no allocation.
    fn default() -> Self {
        Tables {
            values: Vec::new(),
            rows: Vec::new(),
            decl: Vec::new(),
            position: Vec::new(),
            seen: Vec::new(),
            trail: Vec::new(),
            row_of: Vec::new(),
            path: Vec::new(),
            name_head: Vec::new(),
            name_tail: Vec::new(),
            name_next: Vec::new(),
            names: Default::default(),
            inserted: Vec::new(),
            tail: Vec::new(),
            blocks: Vec::new(),
            selected: Vec::new(),
            folding: false,
            flattened: false,
            last_function: 0,
            last_plain: 0,
            last_effect: 0,
            later: Vec::new(),
            later_uses: Vec::new(),
            steps: 0,
            site_visits: 0,
            #[cfg(test)]
            arms: Vec::new(),
            #[cfg(test)]
            resolved: Vec::new(),
        }
    }
}

/// The exports of a unit as the lowering hands them over.
#[derive(Default)]
pub(crate) struct Coerced {
    /// The exported identifiers after coercion, in export order.
    pub exports: Vec<Ident>,
    /// The original export identifiers whose name a selected local shadows.
    pub reservations: Vec<Ident>,
    /// The arm of the fold and the arm of the resolution each export took.
    #[cfg(test)]
    pub arms: Vec<(Arm, Resolved)>,
    /// The rows of the top level when the fold ended: block statements,
    /// statements inside one, block statements inside one, and whether the
    /// fold flattened the block (one or zero).
    #[cfg(test)]
    pub blocks: [usize; 4],
    /// `Tables::steps` and `Tables::site_visits` when the unit was complete.
    #[cfg(test)]
    pub steps: usize,
    #[cfg(test)]
    pub site_visits: usize,
}

/// The arm of C:1099 an export took, recorded for the rule tests.
#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Arm {
    MovedAlias,
    DeclaredExport,
    DeclaredTarget,
    Undefined,
    MovedReused,
    KeptReused,
    Reused,
    Inserted,
    Rebound,
}

/// The arm of O:30 an export took, recorded for the rule tests.
#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Resolved {
    KeptFunction,
    SelfAlias,
    ReusableDeclared,
    /// The alias chain; true when it left the selected variable.
    Chain(bool),
}

impl<B: super::js_stmt::JsStmt> State<'_, B> {
    /// O:209 extract_toplevel_exports and the finished case of
    /// compile_main.ml:390-395. Reads the unit's last value: an export
    /// block gives the export identifiers and leaves its values, detached, in
    /// `Tables::values` in export order; the heads of a comma that ends in
    /// an export block become effect statements; any other value is one
    /// effect and the unit has no export block (`None`). Cost: one step per
    /// comma on the right spine of the value, one per comma operand of a
    /// head, one per export. One allocation: the identifiers are copied out
    /// of the block's payload, which is the shape's and is shared with every
    /// other block of that shape and with the source (`Bir::block_info`).
    pub(super) fn extract_exports(
        &mut self,
        value: Option<B::E>,
        finished: Finished,
    ) -> Option<Vec<Ident>> {
        let mut value = value?;
        if self.js.kind(&self.arena, B::of(&value)) == row::Kind::Undefined {
            self.js.release(&mut self.arena, value);
            return None;
        }
        let block = {
            let mut end = B::of(&value);
            while self.js.kind(&self.arena, end) == row::Kind::Seq {
                end = self.js.operand(&self.arena, end, 1);
            }
            match self.js.kind(&self.arena, end) {
                row::Kind::BlockLit => self
                    .js
                    .info_of(&self.arena, end)
                    .filter(|&info| matches!(self.arena.block_tag(info), TagInfo::ModuleExport(_))),
                _ => None,
            }
        };
        let Some(info) = block else {
            self.push_effect(value);
            return None;
        };
        while self.js.kind(&self.arena, B::of(&value)) == row::Kind::Seq {
            self.js.unpack_rev(&mut self.arena, value);
            let first = self.js.pop();
            value = self.js.pop();
            self.push_effect(first);
        }
        let mut values = std::mem::take(&mut self.coercion.values);
        values.clear();
        let count = self.js.unpack_rev(&mut self.arena, value);
        // A finished unit exports `undefined` for every value: each field
        // is released and its `undefined` made, field by field.
        for _ in 0..count {
            let field = self.js.pop();
            if finished == Finished::True {
                self.js.release(&mut self.arena, field);
                values.push(self.js.undefined(&mut self.arena, false));
            } else {
                values.push(field);
            }
        }
        let TagInfo::ModuleExport(exports) = self.arena.block_tag(info) else { unreachable!("checked above") };
        let exports = exports.clone();
        debug_assert_eq!(
            exports.len(),
            values.len(),
            "module export idents and payloads must stay aligned"
        );
        self.coercion.values = values;
        Some(exports)
    }

    /// O:339 push_effect_expression onto the top-level run (J-M14,
    /// `JsStmt::effect`): each statement is pushed as the rule gives it.
    /// Cost: the rule's, one visit per comma operand of `value`; no
    /// allocation once the stack has its capacity.
    fn push_effect(&mut self, value: B::E) {
        let statements = &mut self.statements;
        self.js.effect(&mut self.arena, value, |s| statements.push(s));
    }

    /// The variables of the export block `exports`, as the importer recorded
    /// them (`bridge::Imported::export_vars`). Cost: one step per export for
    /// each export block of the unit with as many exports; a unit has one.
    fn export_variables(&mut self, exports: &[Ident], into: &mut Vec<VarId>) {
        let recorded = std::mem::take(&mut self.export_vars);
        let mut at = 0;
        while at < recorded.len() {
            let len = recorded[at] as usize;
            let block = &recorded[at + 1..at + 1 + len];
            if len == exports.len()
                && block
                    .iter()
                    .zip(exports)
                    .all(|(&var, export)| self.idents[var as usize] == *export)
            {
                into.extend(block.iter().map(|&var| VarId(var)));
                self.export_vars = recorded;
                return;
            }
            at += 1 + len;
        }
        unreachable!("the importer records the variables of every export block")
    }

    /// The identity the legacy identifiers have: a variable the lowering
    /// copied stands for its origin. One read.
    fn origin(&self, var: VarId) -> VarId {
        self.arena.vars.j_origin[var.index()]
    }

    /// Write the rows of the top-level run `run` and the tables dense by
    /// variable and by export. Cost: one step per statement of the run and
    /// per statement directly inside a top-level block, and one name lookup
    /// per declaration with an initialiser. No statement body is read.
    fn build_rows(&mut self, run: Span, exports: &[VarId]) {
        let mut t = std::mem::take(&mut self.coercion);
        let variables = self.arena.vars.len();
        t.rows.clear();
        t.decl.clear();
        t.decl.resize(variables, 0);
        t.position.clear();
        t.position.resize(variables, 0);
        t.seen.clear();
        t.seen.resize(variables, false);
        t.row_of.clear();
        t.inserted.clear();
        t.tail.clear();
        t.selected.clear();
        #[cfg(test)]
        {
            t.arms.clear();
            t.resolved.clear();
        }
        t.folding = true;
        t.flattened = false;
        t.last_function = 0;
        t.last_plain = 0;
        t.last_effect = u32::MAX;
        t.names.clear();
        t.name_head.clear();
        t.name_head.resize(exports.len(), 0);
        t.name_tail.clear();
        t.name_tail.resize(exports.len(), 0);
        t.name_next.clear();
        for (index, &var) in exports.iter().enumerate() {
            t.steps += 1;
            t.position[var.index()] = index as u32 + 1;
            t.names.entry(self.arena.vars.name(var)).or_insert(index as u32);
        }
        for (place, statement) in self.statements.placed_refs(run) {
            Self::add_row(&self.js, &self.arena, &mut t, statement, place, None);
        }
        t.name_next.resize(t.rows.len(), 0);
        self.coercion = t;
    }

    /// The row of `build_rows` for the statement `s` at `place`, then, for a
    /// block statement, the rows of its statements in order (each read
    /// where it is, `JsStmt::with_block_stmt`), recursively: the rows in
    /// pre-order, as trunk's work stack gave them. One step per row; no
    /// allocation once the tables have their capacity.
    fn add_row(js: &B, a: &Pools, t: &mut Tables<B::E, B::S>, s: &B::S, place: u32, parent: Option<u32>) {
        t.steps += 1;
        let row = t.rows.len() as u32;
        let mut bits = match parent {
            Some(parent) => {
                assert!(parent < 1 << (32 - Row::PARENT), "a block row beyond the parent bits");
                Row::NESTED | parent << Row::PARENT
            }
            None => 0,
        };
        match js.stmt_kind(a, s) {
            row::Kind::Block => {
                bits |= Row::BLOCK;
                t.rows.push(Row { place, bits });
                for index in 0..js.block_len(a, s) {
                    js.with_block_stmt(a, s, index, |inner| Self::add_row(js, a, t, inner, index, Some(row)));
                }
                return;
            }
            row::Kind::Declare => {
                bits |= Row::DECL;
                let var = js.declared(a, s).expect("a declaration binds");
                let value = js.value_of(a, s);
                if let Some(value) = value {
                    bits |= Row::VALUE;
                    if js.kind(a, value) == row::Kind::Fun {
                        bits |= Row::FUNCTION;
                        t.last_function = row + 1;
                    }
                }
                let origin = a.vars.j_origin[var.index()];
                if t.decl[origin.index()] == 0 {
                    t.decl[origin.index()] = row + 1;
                }
                if value.is_some() {
                    if let Some(&export) = t.names.get(&a.vars.name(origin)) {
                        t.name_next.resize(row as usize + 1, 0);
                        let tail = &mut t.name_tail[export as usize];
                        if *tail == 0 {
                            t.name_head[export as usize] = row + 1;
                        } else {
                            t.name_next[*tail as usize - 1] = row + 1;
                        }
                        *tail = row + 1;
                    }
                }
            }
            row::Kind::Rest => {
                bits |= Row::DECL | Row::VALUE;
                let var = js.declared(a, s).expect("a rest binds");
                let origin = a.vars.j_origin[var.index()];
                if t.decl[origin.index()] == 0 {
                    t.decl[origin.index()] = row + 1;
                }
            }
            _ => {}
        }
        if bits & (Row::DECL | Row::BLOCK) == 0 {
            t.last_plain = row + 1;
        }
        t.rows.push(Row { place, bits });
    }

    /// The statement of `row`, read where it is (`Row::place`): `read` is
    /// given it by reference and what it returns is returned. O(1) for a
    /// row of the top level, of `inserted` or of `tail`; for a nested row
    /// one `JsStmt::with_block_stmt` per block between it and the top
    /// level. Counts no step; allocates nothing.
    fn with_row<R>(&self, row: u32, read: impl FnOnce(&B::S) -> R) -> R {
        let mut read = Some(read);
        let mut result = None;
        self.with_row_dyn(row, &mut |s| result = Some((read.take().expect("read once"))(s)));
        result.expect("the row's statement was read")
    }

    /// `with_row` behind a reference to a closure, so that the descent
    /// through the blocks of a nested row is one function. Cost: that of
    /// `with_row`.
    fn with_row_dyn(&self, row: u32, read: &mut dyn FnMut(&B::S)) {
        let Row { place, bits } = self.coercion.rows[row as usize];
        if bits & Row::INSERTED != 0 {
            read(&self.coercion.inserted[place as usize].1)
        } else if bits & Row::TAIL != 0 {
            read(&self.coercion.tail[place as usize])
        } else if bits & Row::NESTED != 0 {
            let parent = self.coercion.rows[row as usize].parent();
            self.with_row_dyn(parent, &mut |block| {
                self.js.with_block_stmt(&self.arena, block, place, |s| read(s))
            })
        } else {
            read(self.statements.at_place(place))
        }
    }

    /// The statement of `row` lent to `edit` with the implementation and
    /// the pools, as `JsStmt::lend_block_stmt` lends a statement of a
    /// block. Cost: that of `with_row`, and what `edit` costs.
    fn with_row_mut<R>(&mut self, row: u32, edit: impl FnOnce(&mut B, &mut Pools, &mut B::S) -> R) -> R {
        let mut edit = Some(edit);
        let mut result = None;
        Self::lend_row(
            &mut self.coercion,
            &mut self.statements,
            &mut self.js,
            &mut self.arena,
            row,
            &mut |js, a, s| result = Some((edit.take().expect("edit once"))(js, a, s)),
        );
        result.expect("the row's statement was lent")
    }

    /// `with_row_mut` on the parts of the state it borrows, so that a
    /// caller may hold a table it moved out of the tables beside it, and
    /// behind a reference to a closure, so that the descent through the
    /// blocks of a nested row is one function. Cost: that of
    /// `with_row_mut`.
    fn lend_row(
        t: &mut Tables<B::E, B::S>,
        stack: &mut StatementStack<B>,
        js: &mut B,
        a: &mut Pools,
        row: u32,
        edit: &mut dyn FnMut(&mut B, &mut Pools, &mut B::S),
    ) {
        let Row { place, bits } = t.rows[row as usize];
        if bits & Row::INSERTED != 0 {
            edit(js, a, &mut t.inserted[place as usize].1)
        } else if bits & Row::TAIL != 0 {
            edit(js, a, &mut t.tail[place as usize])
        } else if bits & Row::NESTED != 0 {
            let parent = t.rows[row as usize].parent();
            Self::lend_row(t, stack, js, a, parent, &mut |js, a, block| {
                js.lend_block_stmt(a, block, place, |js, a, s| edit(js, a, s))
            })
        } else {
            edit(js, a, stack.at_place_mut(place))
        }
    }

    /// The id of the statement of `row`, read where it is: a key, compared
    /// with an id `Js::owner` gives and stored in `Tables::row_of`. Cost:
    /// that of `with_row`.
    fn row_key(&self, row: u32) -> NodeId {
        self.with_row(row, |s| NodeId(self.js.stmt_id(&self.arena, s)))
    }

    /// Whether `row` is a statement of the block the legacy helper reads:
    /// the flattened list (`flat`), or the block as it is. One read.
    fn visible(&self, row: u32, flat: bool) -> bool {
        let bits = self.coercion.rows[row as usize].bits;
        if bits & Row::REMOVED != 0 || (bits & Row::TAIL != 0 && self.coercion.folding) {
            return false;
        }
        if flat || self.coercion.flattened {
            bits & Row::BLOCK == 0
        } else {
            bits & Row::NESTED == 0
        }
    }

    /// S:271 find_declaration: the row that declares `var`. One read.
    fn declaration(&self, var: VarId, flat: bool) -> Option<u32> {
        let row = self.coercion.decl[var.index()].checked_sub(1)?;
        self.visible(row, flat).then_some(row)
    }

    /// The variable, what it is bound to and the kind of a declaration
    /// row. Cost: O(1), a fixed number of reads of the statement where it
    /// is (`with_row`).
    fn declared_by(&self, row: u32) -> (VarId, Binds, LetKind) {
        self.with_row(row, |handle| {
            let kind = match self.js.stmt_aux(&self.arena, handle) & 3 {
                0 => LetKind::Strict,
                1 => LetKind::Alias,
                2 => LetKind::StrictOpt,
                _ => LetKind::Variable,
            };
            let var = self.js.declared(&self.arena, handle).expect("a declaration row");
            match self.js.stmt_kind(&self.arena, handle) {
                row::Kind::Declare => {
                    let binds = match self.js.value_of(&self.arena, handle) {
                        Some(_) => Binds::Value,
                        None => Binds::Nothing,
                    };
                    (self.origin(var), binds, kind)
                }
                row::Kind::Rest => (self.origin(var), Binds::Rest, kind),
                _ => unreachable!("a declaration row"),
            }
        })
    }

    /// S:36 is_literal, of a node of kind `kind`. Cost: O(1), no read.
    fn is_literal(kind: row::Kind) -> bool {
        matches!(
            kind,
            row::Kind::Number | row::Kind::Str | row::Kind::Bool | row::Kind::Undefined | row::Kind::Null
        )
    }

    /// Classify an expression as an initialiser. Cost: O(1), the kind and
    /// the variable of a reference, read where the expression is
    /// (`kind_and_var`).
    fn classify(&self, at: At, value: Option<&B::E>) -> Init {
        match self.kind_and_var(at, value) {
            (row::Kind::Var, var) => Init::Var(self.origin(var.expect("a reference")), at),
            (row::Kind::Qualified, _) => Init::Qualified(at),
            (row::Kind::Fun, _) => Init::Fun,
            (kind, _) if Self::is_literal(kind) => Init::Literal(at),
            _ => Init::Other(at),
        }
    }

    /// The kind of the expression at `at`, and its variable when it is a
    /// reference: read in the row's statement (`with_row`, `value_of`) or
    /// in the export value `value`. Cost: O(1), plus one block per level
    /// for a nested row. Panics on `At::VALUE` without the value.
    fn kind_and_var(&self, at: At, value: Option<&B::E>) -> (row::Kind, Option<VarId>) {
        match at.of_row() {
            Some(row) => self.with_row(row, |s| {
                self.read_kind_and_var(self.js.value_of(&self.arena, s).expect("an initialiser"))
            }),
            None => self.read_kind_and_var(B::of(value.expect("the export value in hand"))),
        }
    }

    /// `kind_and_var` of a reference in hand. O(1): the kind, and the
    /// variable of a reference only.
    fn read_kind_and_var(&self, r: B::Ref<'_>) -> (row::Kind, Option<VarId>) {
        let kind = self.js.kind(&self.arena, r);
        (kind, if kind == row::Kind::Var { self.js.var_of(&self.arena, r) } else { None })
    }

    /// The variable of the expression at `at` when it is a reference, read
    /// where it is. Cost: as `kind_and_var`.
    fn var_at(&self, at: At, value: Option<&B::E>) -> Option<VarId> {
        match at.of_row() {
            Some(row) => self.with_row(row, |s| {
                self.js.var_of(&self.arena, self.js.value_of(&self.arena, s).expect("an initialiser"))
            }),
            None => self.js.var_of(&self.arena, B::of(value.expect("the export value in hand"))),
        }
    }

    /// The module and member of the expression at `at` when it is a module
    /// reference, read where it is. Cost: as `kind_and_var`.
    fn qualified_at(&self, at: At, value: Option<&B::E>) -> Option<(crate::bir::ImportId, Option<crate::bir::StrId>)> {
        match at.of_row() {
            Some(row) => self.with_row(row, |s| {
                self.js.qualified_of(&self.arena, self.js.value_of(&self.arena, s).expect("an initialiser"))
            }),
            None => self.js.qualified_of(&self.arena, B::of(value.expect("the export value in hand"))),
        }
    }

    /// The initialiser of a declaration row. Cost: O(1), two reads of the
    /// row's statement where it is (`with_row`), plus one block per level
    /// for a nested row.
    fn initialiser(&self, row: u32) -> Init {
        match self.declared_by(row) {
            (_, Binds::Nothing, _) => Init::Absent,
            (_, Binds::Rest, _) => Init::Other(At::row(row)),
            (_, Binds::Value, _) => self.classify(At::row(row), None),
        }
    }

    /// Enter `var` on the alias chain being walked; false when it is on it.
    fn enter_chain(&mut self, var: VarId) -> bool {
        self.coercion.steps += 1;
        if std::mem::replace(&mut self.coercion.seen[var.index()], true) {
            return false;
        }
        self.coercion.trail.push(var);
        true
    }

    /// Forget the chain. One step per variable entered.
    fn leave_chain(&mut self) {
        while let Some(var) = self.coercion.trail.pop() {
            self.coercion.seen[var.index()] = false;
        }
    }

    /// S:364 resolve_tail_move_initializer_kind. One step per declaration on
    /// the alias chain of `start`.
    fn chain_kind(&mut self, start: VarId, flat: bool) -> Option<Kind> {
        let mut current = start;
        let kind = loop {
            if !self.enter_chain(current) {
                break None;
            }
            let Some(row) = self.declaration(current, flat) else {
                break None;
            };
            match self.initialiser(row) {
                Init::Fun => break Some(Kind::Function),
                Init::Qualified(_) => break Some(Kind::Qualified),
                Init::Literal(_) => break Some(Kind::Literal),
                Init::Var(next, _) => current = next,
                Init::Absent | Init::Other(_) => break None,
            }
        };
        self.leave_chain();
        kind
    }

    /// S:256 same_name_export_initializer_kind. Cost: that of `chain_kind`.
    fn initialiser_kind(&mut self, init: Init, flat: bool) -> Kind {
        match init {
            Init::Literal(_) => Kind::Literal,
            Init::Qualified(_) => Kind::Qualified,
            Init::Var(target, _) => self.chain_kind(target, flat).unwrap_or(Kind::Other),
            Init::Absent | Init::Fun | Init::Other(_) => Kind::Other,
        }
    }

    /// S:339 tail_move_materialized_root_ident. One step per declaration on
    /// the same-name alias chain.
    fn materialized_root(&mut self, init: Init, flat: bool) -> Option<VarId> {
        let Init::Var(mut current, _) = init else {
            return None;
        };
        let root = loop {
            if !self.enter_chain(current) {
                break None;
            }
            let Some(row) = self.declaration(current, flat) else {
                break None;
            };
            match self.initialiser(row) {
                Init::Absent => break Some(current),
                Init::Var(next, _)
                    if self.arena.vars.name(next) == self.arena.vars.name(current) =>
                {
                    current = next
                }
                _ => break Some(current),
            }
        };
        self.leave_chain();
        root
    }

    /// S:282 resolve_tail_move_replacement_expression. `start` is the
    /// expression the walk starts from: an existing expression (a row's
    /// initialiser, or the export value `value`), or a reference to a
    /// variable the legacy code builds for the walk. One step per
    /// declaration on the same-name alias chain.
    fn replacement(
        &mut self,
        start: Result<At, VarId>,
        rebound: VarId,
        prefer_materialized_root: bool,
        flat: bool,
        value: Option<&B::E>,
    ) -> Replacement {
        let unresolved = match start {
            Ok(at) => Replacement::Node(at),
            Err(var) => Replacement::Var(var),
        };
        let mut current = match start {
            Ok(at) => match self.var_at(at, value) {
                Some(var) => self.origin(var),
                None => return unresolved,
            },
            Err(var) => var,
        };
        let resolved = loop {
            if !self.enter_chain(current) {
                break unresolved;
            }
            let Some(row) = self.declaration(current, flat) else {
                break Replacement::Var(current);
            };
            let (_, _, kind) = self.declared_by(row);
            let init = self.initialiser(row);
            // lam_pass_lets_dce.ml:21-23 substitutes Strict, Alias and
            // StrictOpt only: stop at a Variable binding.
            if init == Init::Absent || kind == LetKind::Variable {
                break Replacement::Var(current);
            }
            match init {
                Init::Qualified(at) => {
                    break if current == rebound {
                        Replacement::Member(at)
                    } else {
                        Replacement::Var(current)
                    };
                }
                Init::Var(next, _)
                    if self.arena.vars.name(next) == self.arena.vars.name(current) =>
                {
                    current = next
                }
                Init::Literal(at) => {
                    break if prefer_materialized_root && current != rebound {
                        Replacement::Var(current)
                    } else {
                        Replacement::Node(at)
                    };
                }
                _ => break Replacement::Var(current),
            }
        };
        self.leave_chain();
        resolved
    }

    /// The module member a replacement reads, if it is one. Cost: O(1), one
    /// read.
    fn member_of(&self, replacement: Replacement, value: Option<&B::E>) -> Option<(crate::bir::ImportId, Option<crate::bir::StrId>)> {
        let (Replacement::Node(at) | Replacement::Member(at)) = replacement else {
            return None;
        };
        self.qualified_at(at, value)
    }

    /// S:428 ml_module_field_tail_move_replacement and S:414 its same-name
    /// form. Cost: O(1), two reads where the replacement is (`member_of`).
    fn is_ml_member(&self, replacement: Replacement, name: Option<Name>, value: Option<&B::E>) -> bool {
        self.member_of(replacement, value).is_some_and(|(module, member)| {
            self.arena.pools.j_modules[module.index()].kind == crate::js_ir::op::Kind::Ml
                && name.is_none_or(|name| {
                    member.is_some_and(|member| self.arena.text(member) == name.as_str())
                })
        })
    }

    /// The kind of a replacement as an initialiser (S:256 on the replacement).
    /// Cost: that of `chain_kind` for a variable, O(1) otherwise.
    fn replacement_kind(&mut self, replacement: Replacement, flat: bool, value: Option<&B::E>) -> Kind {
        match replacement {
            Replacement::Var(var) => self.chain_kind(var, flat).unwrap_or(Kind::Other),
            Replacement::Member(_) => Kind::Qualified,
            Replacement::Node(at) => {
                let init = self.classify(at, value);
                self.initialiser_kind(init, flat)
            }
        }
    }

    /// O:112 collect_declared_idents, for one variable: a declaration at the
    /// top level, or below it through `if` and block statements only. Reads
    /// the tables as they were when the fold began: a moved declaration
    /// stays declared. Cost: one step per statement between the declaration
    /// and the top level; no step for a top-level declaration.
    fn declared(&mut self, var: VarId) -> bool {
        if self.coercion.decl[var.index()] != 0 {
            return true;
        }
        let Some(binder) = self.arena.vars.binder(var) else {
            return false;
        };
        let mut node = binder.0;
        if !matches!(self.js.kind_of(&self.arena, node), row::Kind::Declare | row::Kind::Rest) {
            return false;
        }
        while let Some(parent) = self.js.owner(&self.arena, node) {
            self.coercion.steps += 1;
            if !matches!(self.js.kind_of(&self.arena, parent), row::Kind::If | row::Kind::Block) {
                return false;
            }
            node = parent;
        }
        true
    }

    /// E:15 js_expr_no_side_effects and S:1053 js_statement_no_side_effects
    /// as S:641 statement_has_toplevel_effect reads them. A declaration row
    /// is one read: a `let` with a value that is not strictly pure, and a
    /// rest declaration, have an effect. Any other row is one step and
    /// `JsStmt::effect_free`, whose steps (`Js::steps`) are its own: on rows
    /// one per node it reads until the first effect, O(1) where the
    /// implementation keeps the fact with the statement.
    fn has_toplevel_effect(&mut self, row: u32) -> bool {
        let bits = self.coercion.rows[row as usize].bits;
        if bits & Row::DECL != 0 {
            return self.with_row(row, |handle| match self.js.stmt_kind(&self.arena, handle) {
                row::Kind::Declare => self
                    .js
                    .value_of(&self.arena, handle)
                    .is_some_and(|value| !self.js.has(&self.arena, value, flag::STRICT)),
                _ => true,
            });
        }
        self.coercion.steps += 1;
        !self.with_row_mut(row, |js, a, handle| js.effect_free(a, handle, |_, _| false))
    }

    /// The last row plus one with a top-level effect, read once per unit
    /// from the last row backwards: one step per row after it. It does not
    /// change during the fold: a moved declaration and a replacement are
    /// strictly pure.
    fn last_effect(&mut self) -> u32 {
        if self.coercion.last_effect == u32::MAX {
            let mut row = self.coercion.rows.len() as u32;
            self.coercion.last_effect = 0;
            while row > 0 {
                row -= 1;
                self.coercion.steps += 1;
                let bits = self.coercion.rows[row as usize].bits;
                if bits & (Row::BLOCK | Row::REMOVED | Row::INSERTED | Row::TAIL) == 0
                    && self.has_toplevel_effect(row)
                {
                    self.coercion.last_effect = row + 1;
                    break;
                }
            }
        }
        self.coercion.last_effect
    }

    /// The row a node is in and whether a function literal lies between, as
    /// `(row + 1) << 1 | function`, or one when the node is in no row (an
    /// export value). Each node above a queried reference is entered once
    /// per unit: the walk stops at the first ancestor another walk reached.
    /// Cost: the first call of a unit sizes the table by `Js::id_bound` and
    /// takes one step per row; then one step, one `owner` and one `kind_of`
    /// per ancestor entered. No allocation once `Tables::path` and the table
    /// have their capacity.
    fn row_of(&mut self, node: NodeId) -> u32 {
        if self.coercion.row_of.is_empty() {
            self.coercion.row_of.resize(self.js.id_bound(&self.arena) as usize, 0);
            for index in 0..self.coercion.rows.len() {
                self.coercion.steps += 1;
                if self.coercion.rows[index].bits & (Row::REMOVED | Row::INSERTED | Row::TAIL) == 0 {
                    let key = self.row_key(index as u32);
                    self.coercion.row_of[key.index()] = (index as u32 + 1) << 1;
                }
            }
        }
        let t = &mut self.coercion;
        let mut path = std::mem::take(&mut t.path);
        path.clear();
        let mut at = node;
        let mut known = loop {
            if at.index() < t.row_of.len() && t.row_of[at.index()] != 0 {
                break t.row_of[at.index()];
            }
            t.steps += 1;
            path.push(at);
            match self.js.owner(&self.arena, at.0) {
                Some(parent) => at = NodeId(parent),
                None => break 1,
            }
        };
        while let Some(at) = path.pop() {
            if known != 1 && self.js.kind_of(&self.arena, at.0) == row::Kind::Fun {
                known |= 1;
            }
            // The reference itself is not remembered: a replacement frees
            // its slot.
            if at != node && at.index() < t.row_of.len() {
                t.row_of[at.index()] = known;
            }
        }
        t.path = path;
        known
    }

    /// One pass over the sites of `var` for every question the fold asks
    /// about its references relative to the row `index` (S:728
    /// statement_mentions_ident_anywhere, S:632
    /// later_toplevel_initializer_mentions_ident, S:626
    /// later_toplevel_function_mentions_ident, S:394
    /// tail_move_uses_are_safe_to_inline, S:469
    /// replacement_resolves_to_recursive_function). With `collect`, the
    /// references in later rows are kept for `substitute_after`, so that a
    /// reference is read from its chain once. Cost: one step per site of
    /// the variable (one per `Var` node ever built for it, released ones
    /// included), plus `row_of`. No allocation once `later` has its capacity.
    fn mentions(&mut self, var: VarId, index: u32, collect: bool) -> Mentions {
        let mut found = Mentions::default();
        if collect {
            let t = &mut self.coercion;
            for row in t.later.drain(..) {
                t.later_uses[row as usize] = 0;
            }
        }
        let Some(scope) = &self.arena.js_scope else {
            unreachable!("the lowering arena records sites")
        };
        let mut at = scope.site_heads[var.index()];
        while at != 0 {
            self.coercion.steps += 1;
            self.coercion.site_visits += 1;
            let site = self.arena.js_scope.as_ref().expect("sites").sites[at as usize - 1];
            at = site.next;
            if site.node == NodeId(u32::MAX) {
                continue;
            }
            let Some(parent) = self.js.owner(&self.arena, site.node.0) else {
                continue;
            };
            let place = self.row_of(NodeId(parent));
            if place == 1 {
                continue;
            }
            let (row, function) = ((place >> 1) - 1, place & 1 != 0);
            if collect && row > index {
                let t = &mut self.coercion;
                if t.later_uses.len() < t.rows.len() {
                    t.later_uses.resize(t.rows.len(), 0);
                }
                if t.later_uses[row as usize] == 0 {
                    t.later.push(row);
                }
                t.later_uses[row as usize] += 1;
            }
            let bits = self.coercion.rows[row as usize].bits;
            if row < index {
                found.0 |= Mentions::PRIOR;
            } else if row == index {
                found.0 |= Mentions::OWN;
            } else {
                found.0 |= Mentions::LATER;
                if bits & Row::FUNCTION != 0 {
                    found.0 |= Mentions::LATER_FUNCTION;
                }
                if bits & Row::VALUE != 0 && !function {
                    found.0 |= Mentions::LATER_INITIALISER;
                }
                if !self.js.is_callee(&self.arena, site.node.0) {
                    found.0 |= Mentions::LATER_UNSAFE;
                }
            }
        }
        found
    }

    /// S:469 replacement_resolves_to_recursive_function: the replacement is
    /// a variable declared as a function literal that refers to itself.
    /// Cost: that of `mentions` for that variable.
    fn is_recursive_function(&mut self, replacement: Replacement) -> bool {
        let Replacement::Var(var) = replacement else {
            return false;
        };
        let Some(row) = self.declaration(var, true) else {
            return false;
        };
        self.coercion.rows[row as usize].has(Row::FUNCTION)
            && self.mentions(var, row, false).has(Mentions::OWN)
    }

    /// S:435 later_toplevel_effect_allows_tail_move, from the facts one
    /// `mentions` pass found. Constant after `last_effect`.
    fn later_effect_allows(
        &mut self,
        index: u32,
        target: Mentions,
        kind: Kind,
        qualified_safe: bool,
        recursive: bool,
    ) -> bool {
        if self.last_effect() <= index + 1 {
            return true;
        }
        if kind == Kind::Literal {
            return true;
        }
        if !target.has(Mentions::LATER) {
            return kind == Kind::Function && recursive;
        }
        match kind {
            Kind::Function => !target.has(Mentions::LATER_UNSAFE),
            Kind::Qualified => qualified_safe,
            Kind::Literal | Kind::Other => false,
        }
    }

    /// A fresh copy of a replacement. A variable and a module member are one
    /// node (`var`, or `copy_leaf`); a literal or a chain of static field
    /// reads over one is `Js::copy_members`: one node per read and the
    /// leaf, each with the cold data of the original. One step per node;
    /// no allocation once the implementation's work stack has the chain's
    /// depth.
    fn copy_replacement(&mut self, replacement: Replacement, value: Option<&B::E>) -> B::E {
        match replacement {
            Replacement::Var(var) => {
                let copy = self.js.var(&mut self.arena, var);
                self.built(NodeId(self.js.id(&self.arena, B::of(&copy))));
                copy
            }
            Replacement::Member(at) => {
                let row = at.of_row().expect("a member is a row's initialiser");
                let mut copy = self.copy_row_value(row, false);
                self.js.assume_strict(&mut self.arena, &mut copy);
                copy
            }
            Replacement::Node(at) => match at.of_row() {
                Some(row) => self.copy_row_value(row, true),
                None => {
                    let row_of = &mut self.coercion.row_of;
                    let value = B::of(value.expect("the export value in hand"));
                    self.js.copy_members(&mut self.arena, value, |id| Self::forget(row_of, id))
                }
            },
        }
    }

    /// A copy of the initialiser of `row`, read where the row is: the chain
    /// of member reads with its cold data (`Js::copy_members`) when `cold`,
    /// else the node alone (`Js::copy_leaf`). `row_of` forgets each node
    /// made (`forget`). Cost: one step per node made, and the descent of
    /// `with_row_mut` for a nested row.
    fn copy_row_value(&mut self, row: u32, cold: bool) -> B::E {
        // Moved out for the length of the lend and back: no allocation.
        let mut row_of = std::mem::take(&mut self.coercion.row_of);
        let copy = self.with_row_mut(row, |js, a, s| {
            // The reference borrows the statement, not the pools.
            let value = js.value_of(a, s).expect("an initialiser");
            if cold {
                js.copy_members(a, value, |id| Self::forget(&mut row_of, id))
            } else {
                let copy = js.copy_leaf(a, value);
                Self::forget(&mut row_of, js.id(a, B::of(&copy)));
                copy
            }
        });
        self.coercion.row_of = row_of;
        copy
    }

    /// S:160 substitute_after: remove the declaration row `index`, whose
    /// variable is `var`, and replace every reference to it that the
    /// collecting `mentions` pass found in a later row by a copy of the
    /// replacement. Returns the first copy, which no use takes: the value
    /// of the declaration of the export tail. The other copies are made
    /// from it, because the replacement itself may be the initialiser of a
    /// row of the stack, which cannot be read while a later row of the
    /// stack is lent. Cost: one step and one `JsStmt::substitute` per later
    /// row that holds a reference (one visit per node of the row's
    /// statement up to its last reference: decision 6), and one copy per
    /// reference; no site is read again. The block is flattened from here
    /// on.
    fn substitute_after(&mut self, index: u32, var: VarId, replacement: Replacement, value: &B::E) -> B::E {
        let first = self.copy_replacement(replacement, Some(value));
        let mut later = std::mem::take(&mut self.coercion.later);
        let mut row_of = std::mem::take(&mut self.coercion.row_of);
        for row in later.drain(..) {
            self.coercion.steps += 1;
            let uses = std::mem::take(&mut self.coercion.later_uses[row as usize]);
            let replaced = self.with_row_mut(row, |js, a, s| {
                js.substitute(a, s, var, uses, |js, a| match replacement {
                    Replacement::Var(var) => {
                        let copy = js.var(a, var);
                        Self::forget(&mut row_of, js.id(a, B::of(&copy)));
                        copy
                    }
                    Replacement::Member(_) => {
                        let mut copy = js.copy_leaf(a, B::of(&first));
                        js.assume_strict(a, &mut copy);
                        Self::forget(&mut row_of, js.id(a, B::of(&copy)));
                        copy
                    }
                    Replacement::Node(_) => js.copy_members(a, B::of(&first), |id| Self::forget(&mut row_of, id)),
                })
            });
            // The references of the row are the sites `mentions` counted:
            // a difference is a reference left in the program (a variable
            // that is assigned is not moved, `JsStmt::substitute`).
            debug_assert_eq!(replaced, uses, "the uses of a moved variable in row {row}");
        }
        self.coercion.row_of = row_of;
        self.coercion.later = later;
        self.coercion.flattened = true;
        let row = &mut self.coercion.rows[index as usize];
        row.bits |= Row::REMOVED;
        first
    }

    /// Release the statement of a removed row, at once: its holder gives
    /// it up and it is released through the interface, so that nothing
    /// that reads after the removal sees its variable bound or its
    /// references live (decision 13). A row in a slot of the stack leaves
    /// the slot dead; a row inside a block leaves a hole at its index, so
    /// the indexes of the later rows of the block stay right; a held row is
    /// exchanged for an empty block, which `coerced_list` releases
    /// (`StatementStack::take_placed`). Cost: the read of its key
    /// (`row_key`), one write, one step for a statement taken out of a
    /// block, two for the stand-in of a held one, and one step per node
    /// released.
    fn release_row(&mut self, index: u32) {
        let row = self.coercion.rows[index as usize];
        // The key is read before the handle moves.
        let key = self.row_key(index);
        if !self.coercion.row_of.is_empty() {
            self.coercion.row_of[key.index()] = 0;
        }
        let statement = if row.bits & Row::NESTED != 0 {
            self.with_row_mut(row.parent(), |js, a, block| js.take_block_stmt(a, block, row.place))
        } else {
            debug_assert!(row.bits & (Row::INSERTED | Row::TAIL) == 0, "a removed row of the fold's own");
            let (js, a) = (&mut self.js, &mut self.arena);
            self.statements.take_placed(row.place, || {
                let empty = js.list(a, 0, std::iter::empty());
                js.block_of(a, empty)
            })
        };
        self.js.release_stmt(&mut self.arena, statement);
    }

    /// B:1420 define, for the export `export`: `let var = value`, as a row
    /// of kind `place` (`INSERTED` or `TAIL`) that carries the export's
    /// name. When the variable is declared already, the declaration binds a
    /// copy that prints as the variable. The row keeps the statement's id;
    /// the statement is given to the caller, which keeps it in `inserted`
    /// or `tail`. Cost: O(1); it allocates only when a table grows.
    fn define(&mut self, export: u32, place: u32, var: VarId, value: Option<B::E>, kind: LetKind) -> B::S {
        let var = if self.arena.vars.binder(var).is_some() {
            let copy = self.arena.new_var_id(self.arena.vars.name(var), self.arena.vars.order(var));
            let origin = self.origin(var);
            self.arena.vars.j_origin[copy.index()] = origin;
            self.idents.push(self.idents[origin.index()]);
            self.sync_tables();
            copy
        } else {
            var
        };
        // Read before the statement takes the value.
        let function = value.as_ref().is_some_and(|value| self.js.kind(&self.arena, B::of(value)) == row::Kind::Fun);
        let has_value = value.is_some();
        let declaration = self.js.declare(&mut self.arena, kind, var, value);
        self.built(NodeId(self.js.stmt_id(&self.arena, &declaration)));
        // The declaration is a row of the final block: C:801 and O:30 read it.
        let row = self.coercion.rows.len() as u32;
        let mut bits = Row::DECL | place;
        if has_value {
            bits |= Row::VALUE;
            if function {
                bits |= Row::FUNCTION;
            }
        }
        // The caller keeps the declaration in `inserted` or `tail`, at the
        // end of either.
        let place = if place == Row::INSERTED { self.coercion.inserted.len() } else { self.coercion.tail.len() };
        self.coercion.rows.push(Row { place: place as u32, bits });
        self.coercion.name_next.push(0);
        let origin = self.origin(var);
        if self.coercion.decl[origin.index()] == 0 {
            self.coercion.decl[origin.index()] = row + 1;
        }
        if has_value {
            let tail = &mut self.coercion.name_tail[export as usize];
            if *tail == 0 {
                self.coercion.name_head[export as usize] = row + 1;
            } else {
                self.coercion.name_next[*tail as usize - 1] = row + 1;
            }
            *tail = row + 1;
        }
        declaration
    }

    /// Give a variable the fold created its entries in the dense tables.
    fn sync_tables(&mut self) {
        let variables = self.arena.vars.len();
        self.coercion.decl.resize(variables, 0);
        self.coercion.position.resize(variables, 0);
        self.coercion.seen.resize(variables, false);
    }

    /// A node the fold built may take the slot of a released one: forget
    /// what `row_of` remembered for the slot. One write.
    fn built(&mut self, node: NodeId) -> NodeId {
        Self::forget(&mut self.coercion.row_of, node.0);
        node
    }

    /// What `built` writes, on the table alone, for a copy that reports the
    /// ids of the nodes it makes. One write.
    fn forget(row_of: &mut [u32], id: u32) {
        if let Some(entry) = row_of.get_mut(id as usize) {
            *entry = 0;
        }
    }

    /// coercion.ml:140-156 `Ident.rename`: a fresh variable with the name of
    /// `var`. Constant; the interned name is copied, not looked up.
    fn renamed(&mut self, var: VarId) -> VarId {
        let order = self.next_order;
        self.next_order = order.checked_add(1).expect("identifier order capacity");
        let name = self.arena.vars.name(var);
        let fresh = self.arena.new_var_id(name, order);
        self.idents
            .push(Ident::new(name, order as i32, crate::ident::IdentFlags::NONE));
        fresh
    }

    /// The identifier a variable prints as. One read.
    fn ident(&self, var: VarId) -> Ident {
        self.idents[self.origin(var).index()]
    }

    /// S:47 move_same_name_export_alias_to_export_tail. Returns the
    /// replacement and the kind of the moved declaration. Cost: the alias
    /// chains of the value, one `mentions` pass for the target, one for the
    /// materialised root, one for the replacement when it is a function,
    /// and `substitute_after` when the alias moves.
    fn move_alias_to_tail(&mut self, export: VarId, value: &B::E) -> Option<(B::E, LetKind)> {
        let var = self.js.var_of(&self.arena, B::of(value))?;
        let target = self.origin(var);
        if self.arena.vars.name(target) != self.arena.vars.name(export) {
            return None;
        }
        let index = self.declaration(target, true)?;
        let (_, binds, property) = self.declared_by(index);
        if binds == Binds::Nothing {
            return None;
        }
        let init = self.initialiser(index);
        let kind = self.initialiser_kind(init, true);
        if property == LetKind::Variable || kind == Kind::Other {
            return None;
        }
        // S:112-121: a binding that resolves to a literal stays in source
        // order, whatever its kind of `let`.
        if kind == Kind::Literal {
            return None;
        }
        let uses = self.mentions(target, index, true);
        let later_initialiser = uses.has(Mentions::LATER_INITIALISER);
        let prefer_materialized_root = match self.materialized_root(init, true) {
            Some(root) if root != target => {
                later_initialiser || self.mentions(root, index, false).has(Mentions::LATER)
            }
            _ => false,
        };
        let replacement = self.replacement(Ok(At::row(index)), target, prefer_materialized_root, true, Some(value));
        let qualified = kind == Kind::Qualified;
        let qualified_safe = self.is_ml_member(replacement, Some(self.arena.vars.name(target)), Some(value))
            || !uses.has(Mentions::LATER_UNSAFE);
        let recursive = self.is_recursive_function(replacement);
        let blocked = uses.has(Mentions::LATER_FUNCTION)
            || (qualified && self.coercion.last_function > index + 1)
            || replacement == Replacement::Var(target)
            || matches!(replacement, Replacement::Node(at)
                if self.var_at(at, Some(value)).is_some_and(|var| self.origin(var) == target))
            || uses.has(Mentions::PRIOR)
            || (qualified && !qualified_safe)
            || later_initialiser
            || !self.later_effect_allows(index, uses, kind, qualified_safe, recursive);
        if blocked {
            return None;
        }
        Some((self.substitute_after(index, target, replacement, value), property))
    }

    /// S:582 direct_reused_same_name_export_alias_binding: the first
    /// declaration carrying the export's name whose initialiser is the
    /// export's value. One step per declaration of that name.
    fn reused_binding(&mut self, export: u32, value: &B::E) -> Option<u32> {
        let mut at = self.coercion.name_head[export as usize];
        while at != 0 {
            self.coercion.steps += 1;
            let row = at - 1;
            at = self.coercion.name_next[row as usize];
            if !self.visible(row, true) {
                continue;
            }
            if self.declared_by(row).1 != Binds::Nothing && self.same_reusable_value(row, At::VALUE, Some(value)) {
                return Some(row);
            }
        }
        None
    }

    /// O:308 same_reusable_export_value, of the initialiser of `left` and
    /// the expression at `right` (another row's initialiser, or the export
    /// value `value`). Both are read where they are: the references are
    /// taken inside the innermost read, where one lifetime serves both, and
    /// the steps are counted in a local, so that the walk borrows nothing
    /// mutably. A rest row has no initialiser here: one step, and unequal.
    /// One step per static read of
    /// the shorter chain.
    fn same_reusable_value(&mut self, left: u32, right: At, value: Option<&B::E>) -> bool {
        let mut steps = 0;
        let same = match right.of_row() {
            Some(right) => self.with_row(left, |ls| {
                self.with_row(right, |rs| {
                    let (l, r) = (self.js.value_of(&self.arena, ls), self.js.value_of(&self.arena, rs));
                    self.same_values(l, r, &mut steps)
                })
            }),
            None => {
                let value = value.expect("the export value in hand");
                self.with_row(left, |ls| {
                    let (l, r) = (self.js.value_of(&self.arena, ls), Some(B::of(value)));
                    self.same_values(l, r, &mut steps)
                })
            }
        };
        self.coercion.steps += steps;
        same
    }

    /// The walk of `same_reusable_value` over two references in hand. Cost:
    /// one step per pair read, added to `steps`, at most one per static
    /// read of the shorter chain and one more.
    fn same_values<'a>(&'a self, mut left: Option<B::Ref<'a>>, mut right: Option<B::Ref<'a>>, steps: &mut usize) -> bool {
        loop {
            *steps += 1;
            let (Some(l), Some(r)) = (left, right) else {
                return false;
            };
            match (self.js.kind(&self.arena, l), self.js.kind(&self.arena, r)) {
                (row::Kind::Var, row::Kind::Var) => {
                    let (lv, rv) = (self.js.var_of(&self.arena, l), self.js.var_of(&self.arena, r));
                    return self.ident(lv.expect("a reference")) == self.ident(rv.expect("a reference"));
                }
                (row::Kind::Qualified, row::Kind::Qualified) => {
                    let (lm, lf) = self.js.qualified_of(&self.arena, l).expect("a module reference");
                    let (rm, rf) = self.js.qualified_of(&self.arena, r).expect("a module reference");
                    return self.arena.pools.j_modules[lm.index()]
                        == self.arena.pools.j_modules[rm.index()]
                        && lf.map(|f| self.arena.text(f)) == rf.map(|f| self.arena.text(f));
                }
                (row::Kind::Dot, row::Kind::Dot)
                    if self.js.aux(&self.arena, l) == 0 && self.js.aux(&self.arena, r) == 0 =>
                {
                    let (lp, lpos) = self.js.member_of(&self.arena, l).expect("a member read");
                    let (rp, rpos) = self.js.member_of(&self.arena, r).expect("a member read");
                    if self.arena.text(lp) != self.arena.text(rp) || lpos != rpos {
                        return false;
                    }
                    left = Some(self.js.operand(&self.arena, l, 0));
                    right = Some(self.js.operand(&self.arena, r, 0));
                }
                _ => return false,
            }
        }
    }

    /// C:172 reusable_export_value_candidate. One step per static read.
    fn reusable_candidate(&self, value: &B::E) -> bool {
        let mut value = B::of(value);
        loop {
            match self.js.kind(&self.arena, value) {
                row::Kind::Var | row::Kind::Qualified => return true,
                row::Kind::Dot if self.js.aux(&self.arena, value) == 0 => {
                    value = self.js.operand(&self.arena, value, 0);
                }
                _ => return false,
            }
        }
    }

    /// S:183 move_reused_same_name_export_binding_to_export_tail. Cost: the
    /// declarations of the export's name, the alias chains of the value,
    /// one `mentions` pass for the reused variable and `substitute_after`
    /// when the binding moves.
    fn move_reused_to_tail(&mut self, export: u32, value: &B::E) -> Option<(B::E, LetKind)> {
        let index = self.reused_binding(export, value)?;
        let (reused, _, property) = self.declared_by(index);
        let replacement = self.replacement(Ok(At::VALUE), reused, false, true, Some(value));
        let kind = self.replacement_kind(replacement, true, Some(value));
        let uses = self.mentions(reused, index, true);
        let qualified_safe = self.is_ml_member(replacement, Some(self.arena.vars.name(reused)), Some(value))
            || !uses.has(Mentions::LATER_UNSAFE);
        let recursive = self.is_recursive_function(replacement);
        let blocked = property == LetKind::Variable
            || (kind == Kind::Literal
                && (property != LetKind::Alias || self.coercion.last_function <= index + 1))
            || kind == Kind::Other
            || uses.has(Mentions::PRIOR)
            || (kind == Kind::Qualified && !qualified_safe)
            || uses.has(Mentions::LATER_INITIALISER)
            || !self.later_effect_allows(index, uses, kind, qualified_safe, recursive);
        if blocked {
            return None;
        }
        Some((self.substitute_after(index, reused, replacement, value), property))
    }

    /// O:63 count_materialized_same_name_binding_roots. One step per
    /// declaration carrying the export's name.
    fn materialized_roots(&mut self, export: u32) -> usize {
        let mut count = 0;
        let mut at = self.coercion.name_head[export as usize];
        while at != 0 {
            self.coercion.steps += 1;
            let row = at - 1;
            at = self.coercion.name_next[row as usize];
            if !self.visible(row, true) {
                continue;
            }
            let (var, _, _) = self.declared_by(row);
            let alias = matches!(self.initialiser(row), Init::Var(target, _)
                if self.arena.vars.name(target) == self.arena.vars.name(var));
            count += usize::from(!alias);
        }
        count
    }

    /// O:52 keeps_declared_same_name_function_export_alias. Cost: the alias
    /// chain of the export and the declarations of its name.
    fn keeps_function_alias(&mut self, export: u32, var: VarId) -> bool {
        let Some(row) = self.declaration(var, false) else {
            return false;
        };
        self.coercion.rows[row as usize].has(Row::VALUE)
            && self.chain_kind(var, false) == Some(Kind::Function)
            && self.materialized_roots(export) > 1
    }

    /// O:84 resolve_declared_same_name_self_alias_target. Cost: the
    /// same-name alias chain of the export.
    fn self_alias_target(&mut self, var: VarId) -> Option<VarId> {
        match self.replacement(Err(var), var, false, false, None) {
            Replacement::Var(target) => {
                (target != var && self.declaration(target, false).is_some()).then_some(target)
            }
            _ => None,
        }
    }

    /// O:248 can_reuse_existing_undefined_export_binding: every statement
    /// after the export's declaration is a declaration with a strictly pure
    /// initialiser that is no function. Constant after `last_effect`.
    fn can_reuse_undefined(&mut self, var: VarId) -> bool {
        let Some(row) = self.declaration(var, true) else {
            return false;
        };
        self.coercion.last_plain <= row + 1
            && self.coercion.last_function <= row + 1
            && self.last_effect() <= row + 1
    }

    /// O:266 insert_rebound_export_before_equivalent_later_binding: when
    /// the statements that declare a later export with this literal are
    /// exactly the end of the block, the export is declared before them.
    /// Constant unless the block ends in such a declaration; then one step
    /// per row of that end and one per later export. The value is moved
    /// into the declaration when it is inserted, else given back.
    fn insert_before_equivalent(&mut self, export: u32, var: VarId, value: B::E, exports: &[VarId]) -> Result<(), B::E> {
        if !Self::is_literal(self.js.kind(&self.arena, B::of(&value))) {
            return Err(value);
        }
        let mut start = None;
        let mut row = self.coercion.rows.len() as u32;
        while row > 0 {
            row -= 1;
            self.coercion.steps += 1;
            if self.coercion.rows[row as usize].bits & (Row::INSERTED | Row::TAIL) != 0 {
                continue;
            }
            if !self.visible(row, false) {
                if self.coercion.rows[row as usize].bits & Row::REMOVED != 0 {
                    continue;
                }
                // A statement inside a block: the block is no declaration.
                break;
            }
            if !self.equivalent_later(row, export, &value) {
                break;
            }
            start = Some(row);
            if self.coercion.rows[row as usize].bits & Row::ANCHOR != 0 {
                break;
            }
        }
        let Some(start) = start else {
            return Err(value);
        };
        // The first such declaration must be the one the end starts at.
        for &later in &exports[export as usize + 1..] {
            self.coercion.steps += 1;
            if let Some(row) = self.declaration(later, false) {
                if row < start && self.equivalent_later(row, export, &value) {
                    return Err(value);
                }
            }
        }
        let stmt = self.define(export, Row::INSERTED, var, Some(value), LetKind::Strict);
        self.coercion.rows[start as usize].bits |= Row::ANCHOR;
        self.coercion.inserted.push((start, stmt));
        Ok(())
    }

    /// The predicate of O:266: a declaration of a later export whose
    /// initialiser equals the literal (B:237 ocaml_eq_expression); one without
    /// an initialiser is `undefined` (`JsStmt::declare`). Cost:
    /// O(1) to reach the initialiser, then `Js::equal`: one step per pair of
    /// nodes it inspects, bounded by the smaller tree.
    fn equivalent_later(&self, row: u32, export: u32, value: &B::E) -> bool {
        if !self.coercion.rows[row as usize].has(Row::DECL) {
            return false;
        }
        let (var, binds, _) = self.declared_by(row);
        if self.coercion.position[var.index()] <= export + 1 {
            return false;
        }
        match binds {
            Binds::Value => self.with_row(row, |s| {
                let initialiser = self.js.value_of(&self.arena, s).expect("an initialiser");
                self.js.equal(&self.arena, initialiser, B::of(value), &mut 0)
            }),
            Binds::Nothing => self.js.kind(&self.arena, B::of(value)) == row::Kind::Undefined,
            Binds::Rest => false,
        }
    }

    /// C:1099 coerce_toplevel_exports_with_name_reservations on the rows of
    /// the top-level run `run`: one export at a time, the arms in the legacy
    /// order. Cost: one step per row, per export, per declaration carrying
    /// an export's name, per site of a variable an arm asks about and per
    /// ancestor `row_of` enters; every variable is asked about by at most
    /// one export, because the arms read variables carrying the export's
    /// name. Linear in rows plus references plus the nodes between a
    /// visited reference and its statement: at most 3 steps per row, 8 per
    /// export without an alias chain, and 3 per reference of a moved alias
    /// directly under its statement's expression (the tests at 10,000
    /// assert these), plus one per further link of an alias chain and per
    /// further ancestor.
    pub(super) fn coerce_exports(&mut self, run: Span, idents: Vec<Ident>, finished: Finished) -> Coerced {
        let mut exports = Vec::with_capacity(idents.len());
        self.export_variables(&idents, &mut exports);
        self.build_rows(run, &exports);
        let block_ended = finished == Finished::True;
        let mut selected = std::mem::take(&mut self.coercion.selected);
        let mut reservations = Vec::new();
        self.names.reservations.clear();
        // Each value is moved out once, in export order, and every arm
        // consumes it: released, or the initialiser of a declaration.
        let mut values = std::mem::take(&mut self.coercion.values);
        // The loop pairs each export with its value: one missing would end
        // it early without a word.
        assert_eq!(values.len(), exports.len(), "an export without its value");
        for (index, value) in (0..exports.len() as u32).zip(values.drain(..)) {
            self.coercion.steps += 1;
            let export = exports[index as usize];
            let ident = idents[index as usize];
            // Read before the arms add rows: the rows are the block's.
            let value_var = self.js.var_of(&self.arena, B::of(&value)).map(|var| self.origin(var));
            let exact_self_export = value_var == Some(export);
            // coercion.ml:99-111: an export of its own identifier
            // changes the export list only.
            if !exact_self_export {
                if let Some((late, property)) = self.move_alias_to_tail(export, &value) {
                    let target = value_var.expect("a moved alias is a variable");
                    let row = self.declaration_row_removed(target);
                    self.release_row(row);
                    self.js.release(&mut self.arena, value);
                    let stmt = self.define(index, Row::TAIL, export, Some(late), property);
                    self.coercion.tail.push(stmt);
                    selected.push(export);
                    #[cfg(test)]
                    self.coercion.arms.push(Arm::MovedAlias);
                    continue;
                }
            }
            if let Some(target) = value_var {
                if self.arena.vars.name(target) == self.arena.vars.name(export) {
                    if self.declared(export) {
                        let chosen = if self.keeps_function_alias(index, export) {
                            export
                        } else {
                            self.self_alias_target(export).unwrap_or(export)
                        };
                        if chosen != export {
                            reservations.push(ident);
                            self.reserve_name(export, ident);
                        }
                        selected.push(chosen);
                        self.js.release(&mut self.arena, value);
                        #[cfg(test)]
                        self.coercion.arms.push(Arm::DeclaredExport);
                        continue;
                    }
                    if self.declared(target) {
                        let flat = false;
                        let chosen = match self.replacement(Err(target), target, false, flat, None) {
                            Replacement::Var(resolved) => resolved,
                            _ => target,
                        };
                        if chosen != export {
                            reservations.push(ident);
                            self.reserve_name(export, ident);
                        }
                        selected.push(chosen);
                        self.js.release(&mut self.arena, value);
                        #[cfg(test)]
                        self.coercion.arms.push(Arm::DeclaredTarget);
                        continue;
                    }
                }
            }
            if self.js.kind(&self.arena, B::of(&value)) == row::Kind::Undefined
                && ((self.declared(export) && self.can_reuse_undefined(export)) || block_ended)
            {
                selected.push(export);
                self.js.release(&mut self.arena, value);
                #[cfg(test)]
                self.coercion.arms.push(Arm::Undefined);
                continue;
            }
            if self.reusable_candidate(&value) {
                if let Some((late, property)) = self.move_reused_to_tail(index, &value) {
                    let row = self.reused_row_removed(index);
                    self.release_row(row);
                    self.js.release(&mut self.arena, value);
                    let stmt = self.define(index, Row::TAIL, export, Some(late), property);
                    self.coercion.tail.push(stmt);
                    selected.push(export);
                    #[cfg(test)]
                    self.coercion.arms.push(Arm::MovedReused);
                    continue;
                }
                if let Some(row) = self.reused_binding(index, &value) {
                    let (reused, _, property) = self.declared_by(row);
                    // S:599 keeps_declared_same_name_reusable_export_binding.
                    if reused == export && property != LetKind::Variable {
                        selected.push(export);
                        self.js.release(&mut self.arena, value);
                        #[cfg(test)]
                        self.coercion.arms.push(Arm::KeptReused);
                        continue;
                    }
                }
                // O:295 reusable_same_name_export_binding.
                if let Some(reused) = self.reusable_binding(index, export, At::VALUE, Some(&value)) {
                    selected.push(reused);
                    self.js.release(&mut self.arena, value);
                    #[cfg(test)]
                    self.coercion.arms.push(Arm::Reused);
                    continue;
                }
            }
            let value = match self.insert_before_equivalent(index, export, value, &exports) {
                Ok(()) => {
                    selected.push(export);
                    #[cfg(test)]
                    self.coercion.arms.push(Arm::Inserted);
                    continue;
                }
                Err(value) => value,
            };
            // coercion.ml:140-156: `Ident.rename` of the export.
            let rebound = self.renamed(export);
            self.sync_tables();
            reservations.push(ident);
            self.reserve_name(export, ident);
            let property = if value_var.is_some() {
                LetKind::Alias
            } else {
                LetKind::Strict
            };
            selected.push(rebound);
            let stmt = self.define(index, Row::TAIL, rebound, Some(value), property);
            self.coercion.tail.push(stmt);
            #[cfg(test)]
            self.coercion.arms.push(Arm::Rebound);
        }
        self.coercion.values = values;
        self.coercion.selected = selected;
        let exports = self.resolve_exports(finished);
        Coerced {
            exports,
            reservations,
            #[cfg(test)]
            arms: self
                .coercion
                .arms
                .iter()
                .copied()
                .zip(self.coercion.resolved.iter().copied())
                .collect(),
            #[cfg(test)]
            blocks: {
                let count = |bits: u32| self.coercion.rows.iter().filter(|row| row.has(bits)).count();
                [
                    count(Row::BLOCK),
                    count(Row::NESTED),
                    count(Row::BLOCK | Row::NESTED),
                    usize::from(self.coercion.flattened),
                ]
            },
            #[cfg(test)]
            steps: 0,
            #[cfg(test)]
            site_visits: 0,
        }
    }

    /// Record the reservation `ident` of the export variable `export` for
    /// the naming log's replay, as the subject the naming tables take
    /// (`State::replay_names`). Cost: one push on `reservations`; it
    /// allocates when the pool grows.
    fn reserve_name(&mut self, export: VarId, ident: Ident) {
        self.names.reservations.push(crate::emit::Subject {
            slot: self.arena.vars.j_origin[export.index()].0,
            stamp: ident.stamp(),
            name: ident.name_atom(),
        });
    }

    /// compile_main.ml `declare_undeclared_exports` (C:801) and O:30
    /// resolve_export_aliases, on the rows of the final block: the
    /// declarations after the top level are statements now. A finished top
    /// level gets `let export;` for every export no top-level statement
    /// declares. Each export then resolves in the order of O:42-47: a kept
    /// function alias, the self-alias target, a reusable same-name binding,
    /// the alias chain. Cost: one step per export, per declaration carrying
    /// its name and per declaration on its alias chains.
    fn resolve_exports(&mut self, finished: Finished) -> Vec<Ident> {
        self.coercion.folding = false;
        let mut selected = std::mem::take(&mut self.coercion.selected);
        if finished == Finished::True {
            // The set of declared identifiers is read before any is added:
            // an export selected twice is declared twice (C:806-818).
            let mut undeclared = std::mem::take(&mut self.coercion.trail);
            debug_assert!(undeclared.is_empty());
            for (index, &var) in selected.iter().enumerate() {
                self.coercion.steps += 1;
                if self.declaration(var, false).is_none() {
                    undeclared.push(VarId(index as u32));
                }
            }
            for index in undeclared.drain(..) {
                let var = selected[index.0 as usize];
                let stmt = self.define(index.0, Row::TAIL, var, None, LetKind::Strict);
                self.coercion.tail.push(stmt);
            }
            self.coercion.trail = undeclared;
        }
        let mut exports = Vec::with_capacity(selected.len());
        for (index, selection) in selected.iter_mut().enumerate() {
            let (index, var) = (index as u32, *selection);
            self.coercion.steps += 1;
            #[cfg(test)]
            let arm;
            let resolved = if self.keeps_function_alias(index, var) {
                #[cfg(test)]
                {
                    arm = Resolved::KeptFunction;
                }
                var
            } else if let Some(target) = self.self_alias_target(var) {
                #[cfg(test)]
                {
                    arm = Resolved::SelfAlias;
                }
                target
            } else if let Some(reused) = self.reusable_declared(index, var) {
                #[cfg(test)]
                {
                    arm = Resolved::ReusableDeclared;
                }
                reused
            } else {
                let end = self.alias_chain(var);
                #[cfg(test)]
                {
                    arm = Resolved::Chain(end != var);
                }
                end
            };
            #[cfg(test)]
            self.coercion.resolved.push(arm);
            exports.push(self.ident(resolved));
            // The selection is read no more: it becomes the variable of
            // each entry of `Coerced::exports`, which the naming log's
            // replay names last (`State::replay_names`).
            *selection = resolved;
            // The top-level statuses read the export set through the origin.
            let origin = self.origin(resolved);
            let scope = self.arena.js_scope.as_mut().expect("lowering scope");
            scope.facts[origin.index()].state |= super::scope::VarFacts::EXPORTED;
        }
        self.coercion.selected = selected;
        exports
    }

    /// O:101 reusable_declared_same_name_export_alias: another declaration
    /// of the export's name with the export's own initialiser. One step per
    /// declaration of that name.
    fn reusable_declared(&mut self, export: u32, var: VarId) -> Option<VarId> {
        let row = self.declaration(var, true)?;
        if self.declared_by(row).1 != Binds::Value {
            return None;
        }
        self.reusable_binding(export, var, At::row(row), None)
    }

    /// O:150 collect_export_aliases, for one variable: the variable its
    /// declaration aliases, when the declaration is in the final block.
    /// Cost: that of `declared_now`.
    fn alias_of(&mut self, var: VarId) -> Option<VarId> {
        if !self.declared_now(var) {
            return None;
        }
        let target = match self.declaration(var, true) {
            Some(row) => self.with_row(row, |handle| {
                if self.js.stmt_kind(&self.arena, handle) != row::Kind::Declare {
                    return None;
                }
                let value = self.js.value_of(&self.arena, handle)?;
                self.js.var_of(&self.arena, value)
            }),
            // A variable no row declares (below an `if` of the top level):
            // its binder is a key, and the implementation keeps the alias
            // of each declaration (`JsStmt::alias_at`, decision 7).
            None => self.js.alias_at(&self.arena, self.arena.vars.binder(var)?.0),
        };
        target.map(|var| self.origin(var))
    }

    /// O:112 collect_declared_idents on the final block, for one variable.
    /// Cost: one step per statement between the declaration and the top
    /// level; none for a top-level declaration.
    fn declared_now(&mut self, var: VarId) -> bool {
        if self.declaration(var, true).is_some() {
            return true;
        }
        if self.coercion.decl[var.index()] != 0 {
            // Its top-level declaration moved to the export tail.
            return false;
        }
        self.declared(var)
    }

    /// O:172 resolve_export_alias: follow same-name aliases through declared
    /// variables. One step per declaration on the chain.
    fn alias_chain(&mut self, export: VarId) -> VarId {
        let mut current = export;
        while let Some(target) = self.alias_of(current) {
            if self.arena.vars.name(target) != self.arena.vars.name(export)
                || !self.declared_now(target)
                || !self.enter_chain(current)
            {
                break;
            }
            current = target;
        }
        self.leave_chain();
        current
    }

    /// The row `substitute_after` just removed for `target`.
    fn declaration_row_removed(&self, target: VarId) -> u32 {
        let row = self.coercion.decl[target.index()] - 1;
        debug_assert!(self.coercion.rows[row as usize].has(Row::REMOVED));
        row
    }

    /// The row `substitute_after` just removed among the declarations that
    /// carry the export's name: the only removed one, since names of
    /// exports are distinct. One step per declaration of that name.
    fn reused_row_removed(&mut self, export: u32) -> u32 {
        let mut at = self.coercion.name_head[export as usize];
        loop {
            self.coercion.steps += 1;
            let row = at - 1;
            if self.coercion.rows[row as usize].has(Row::REMOVED) {
                return row;
            }
            at = self.coercion.name_next[row as usize];
        }
    }

    /// O:295 reusable_same_name_export_binding: the first declaration that
    /// carries the export's name, is not the export and is no `Variable`,
    /// with the export's value as initialiser. One step per declaration of
    /// that name.
    fn reusable_binding(&mut self, export: u32, var: VarId, initialiser: At, value: Option<&B::E>) -> Option<VarId> {
        let mut at = self.coercion.name_head[export as usize];
        while at != 0 {
            self.coercion.steps += 1;
            let row = at - 1;
            at = self.coercion.name_next[row as usize];
            if !self.visible(row, true) {
                continue;
            }
            let (reused, binds, property) = self.declared_by(row);
            if reused != var
                && property != LetKind::Variable
                && binds != Binds::Nothing
                && self.same_reusable_value(row, initialiser, value)
            {
                return Some(reused);
            }
        }
        None
    }

    /// The statements of the coerced top level, written over the run `run`
    /// of the stack as one list: the rows that remain, each rebound export
    /// inserted before its row, then the rebound exports of the tail. A
    /// flattened block loses its block statements. A first pass over the
    /// rows counts the list and, in a flattened block, takes each
    /// statement of a dissolved block out of its block by its index
    /// (`JsStmt::take_block_stmt`, one step each on the interface) into
    /// `blocks`: the list is written from an iterator, which cannot borrow
    /// the implementation to take a statement out while it runs (decision
    /// 14). The second pass moves each statement into the list: the top
    /// level's out of the run, in order, a dissolved block's out of
    /// `blocks`, the fold's declarations out of `inserted` and `tail`.
    /// Cost: both passes walk the rows, and the tables count one step per
    /// row, once; the second also walks the slots of the run; the list
    /// counts one step and one per statement on the interface; each
    /// dissolved block and each stand-in is released, one step per node
    /// released. `blocks` allocates once in a unit that dissolves a block
    /// (it is reserved for every row, 8 bytes each on rows); a unit that
    /// dissolves none allocates nothing here once the tables have their
    /// capacity.
    pub(super) fn coerced_list(&mut self, run: Span) -> B::L {
        let flattened = self.coercion.flattened;
        let mut len = self.coercion.inserted.len();
        let mut blocks = std::mem::take(&mut self.coercion.blocks);
        debug_assert!(blocks.is_empty());
        if flattened {
            blocks.reserve(self.coercion.rows.len());
        }
        for index in 0..self.coercion.rows.len() {
            self.coercion.steps += 1;
            let row = self.coercion.rows[index];
            let Row { place, bits } = row;
            if bits & (Row::REMOVED | Row::INSERTED) != 0 {
                continue;
            }
            if bits & Row::TAIL != 0 {
                len += 1;
                continue;
            }
            if flattened {
                // Each statement of a dissolved block is taken out of its
                // block by its index and waits in `blocks`, where its
                // row's place points from here on. Its block is on the
                // stack, or, a block inside a block, in `blocks` already.
                if bits & Row::NESTED != 0 {
                    let parent = self.coercion.rows[row.parent() as usize];
                    let block = if parent.bits & Row::NESTED != 0 {
                        blocks[parent.place as usize].as_mut().expect("a dissolved block")
                    } else {
                        self.statements.at_place_mut(parent.place)
                    };
                    let statement = self.js.take_block_stmt(&mut self.arena, block, place);
                    self.coercion.rows[index].place = blocks.len() as u32;
                    blocks.push(Some(statement));
                }
                if bits & Row::BLOCK != 0 {
                    continue;
                }
            } else if bits & Row::NESTED != 0 {
                continue;
            }
            len += 1;
        }
        let mut inserted = std::mem::take(&mut self.coercion.inserted);
        let mut tail = std::mem::take(&mut self.coercion.tail);
        let list = {
            let rows = &self.coercion.rows;
            let blocks = &mut blocks;
            let mut inserted = inserted.drain(..).peekable();
            let mut tail = tail.drain(..);
            let mut top = self.statements.take_run(run);
            let mut index = 0;
            let statements = std::iter::from_fn(|| loop {
                if let Some((_, statement)) = inserted.next_if(|&(at, _)| at as usize == index) {
                    return Some(statement);
                }
                let Row { place, bits } = *rows.get(index)?;
                index += 1;
                if bits & Row::INSERTED != 0 {
                    continue;
                }
                if bits & Row::TAIL != 0 {
                    return tail.next();
                }
                if bits & Row::NESTED != 0 {
                    if flattened && bits & (Row::REMOVED | Row::BLOCK) == 0 {
                        return Some(blocks[place as usize].take().expect("a statement of a dissolved block"));
                    }
                    continue;
                }
                // The rows of the top level are the run's statements, in
                // order. A removed one left its slot when it was removed;
                // a held one left a stand-in, which is released below with
                // the blocks that were dissolved.
                if bits & Row::REMOVED != 0 && place & StatementStack::<B>::HELD == 0 {
                    continue;
                }
                let own = top.next().expect("a statement of the top-level run");
                if bits & Row::REMOVED != 0 || (flattened && bits & Row::BLOCK != 0) {
                    blocks.push(Some(own));
                    continue;
                }
                return Some(own);
            });
            self.js.list(&mut self.arena, len as u32, statements)
        };
        // The blocks whose statements were taken out above, and the
        // stand-ins.
        for block in blocks.drain(..).flatten() {
            self.js.release_stmt(&mut self.arena, block);
        }
        self.coercion.blocks = blocks;
        self.coercion.inserted = inserted;
        self.coercion.tail = tail;
        self.statements.copied += len;
        self.statements.kill(run);
        list
    }
}

#[cfg(test)]
mod tests {
    use super::{Arm, Resolved};
    use crate::ident::{Ident, IdentFlags};
    use crate::lambda::arena::{Lam, LamArena};
    use crate::lambda::lam_compat::LetKind;
    use crate::lambda::lam_compile::LambdaCompiler;
    use crate::lambda::lam_constant::Constant as C;
    use crate::lambda::lam_primitive::{Mutable, Primitive as P};
    use crate::lambda::{ApInfo, ApplyStatus, LamLoc, TagInfo};

    fn id(name: &str, stamp: i32) -> Ident {
        Ident::new(name, stamp, IdentFlags::NONE)
    }
    fn exports(a: &mut LamArena, ids: &[Ident], values: &[Lam]) -> Lam {
        a.prim_raw(
            P::Pmakeblock(TagInfo::ModuleExport(ids.to_vec()), Mutable::Immutable),
            values,
            LamLoc::NONE,
        )
    }
    fn call(a: &mut LamArena, name: &str, stamp: i32) -> Lam {
        let callee = a.var(id(name, stamp));
        let unit = a.const_(C::JsUndefined { is_unit: true });
        a.apply_raw(
            callee,
            &[unit],
            ApInfo {
                status: ApplyStatus::InferFull,
                loc: LamLoc::NONE,
            },
        )
    }
    /// The oracle form: the same Lambda through the legacy pipeline and
    /// through the new lowering, both printed texts compared by the gate.
    /// Returns the legacy text after the passes.
    fn gate(a: LamArena, root: Lam) -> String {
        let mut compiler = LambdaCompiler::new();
        let (deps, check) =
            compiler.compile_deps_program_with_lower_check::<true>(a, root, Default::default());
        let check = check.unwrap();
        assert!(matches!(
            check,
            crate::bir::shadow::LowerCheck::Supported(_)
        ));
        crate::bir::shadow::check_lower(check, "Export.res", false).unwrap();
        crate::js_ir::print_deps_program_with_directives_and_options(
            &deps,
            None,
            &[],
            false,
            false,
            false,
        )
    }

    /// The rule form (BACKEND_LOWERING 8.3): the same Lambda, not simplified,
    /// through the legacy lowering with the legacy export code and through
    /// the new lowering without it. Both printed texts (before and after the
    /// JS passes) must be equal. Returns the arms the exports took and the
    /// text before the passes.
    fn rule(a: LamArena, root: Lam) -> (Vec<(Arm, Resolved)>, String) {
        let print = |deps: &crate::js_ir::arena::JsDepsProgram| {
            crate::js_ir::print_deps_program_with_directives_and_options(
                deps,
                None,
                &[],
                false,
                false,
                false,
            )
        };
        let input = crate::bir::bridge::import_for_lowering(&a, root).0.unwrap();
        let lowered = super::super::lower(input, None, false).unwrap();
        lowered
            .program
            .arena
            .validate(Some(lowered.program.root))
            .unwrap();
        let crate::bir::bridge_j::Exported { program: exported, qualified } = crate::bir::bridge_j::export_lowered(&lowered.program).unwrap();
        let mut new = LambdaCompiler::bir_coerced_program(
            exported.program.arena,
            exported.program.block,
            lowered.coerced.exports.clone(),
            lowered.coerced.reservations.clone(),
        );
        let mut a = a;
        let mut compiler = LambdaCompiler::new();
        let before = compiler.bir_export_oracle(&mut a, root);
        crate::bir::bridge_j::qualify(&mut new, &qualified);
        new.modules = lowered.modules.iter().map(|import| lowered.program.arena.pools.j_modules[import.index()].clone()).collect();
        new.side_effect = crate::lambda::lam_compile::required_module_side_effect_reason(None, &new.modules);
        // `text`, what the tests read, is the program before its unused
        // statements are removed; the comparison is of what is printed.
        let before = crate::lambda::js_pass_flatten_and_mark_dead::apply_js_flatten_pass(before);
        let before = crate::lambda::js_pass_tailcall_inline::apply_js_tailcall_inline_pass(before, &Default::default());
        let before = crate::lambda::js_pass_record_rest::apply_js_record_rest_pass(before);
        let before = crate::lambda::js_pass_flatten_and_mark_dead::apply_js_flatten_and_mark_dead_pass(before, &Default::default(), false);
        let text = print(&before);
        assert_eq!(print(&new), print(&compiler.bir_passes_oracle(before)));
        (lowered.coerced.arms, text)
    }
    fn function(a: &mut LamArena, stamp: i32) -> Lam {
        let param = id("arg", stamp);
        let body = a.var(param);
        a.function_(1, &[param], body, Default::default(), LamLoc::NONE)
    }
    fn member(a: &mut LamArena, module: &str, name: &str) -> Lam {
        let module = a.global_module(Ident::create_persistent(module));
        a.prim_raw(
            P::Pfield(0, crate::lambda::FieldDbgInfo::Module { name: name.into() }),
            &[module],
            LamLoc::NONE,
        )
    }
    fn call_with(a: &mut LamArena, name: &str, stamp: i32, arg: Lam) -> Lam {
        let callee = a.var(id(name, stamp));
        a.apply_raw(
            callee,
            &[arg],
            ApInfo {
                status: ApplyStatus::InferFull,
                loc: LamLoc::NONE,
            },
        )
    }

    #[test]
    fn a_plain_export_keeps_its_declaration() {
        let mut a = LamArena::new();
        let x = id("x", 10);
        let value = call(&mut a, "ext", 1);
        let read = a.var(x);
        let block = exports(&mut a, &[x], &[read]);
        let root = a.let_(LetKind::Strict, x, value, block);
        let (arms, text) = rule(a, root);
        assert_eq!(arms, [(Arm::DeclaredExport, Resolved::Chain(false))]);
        assert!(text.contains("let x = ext();"), "{text}");
    }

    #[test]
    fn an_export_used_internally_keeps_its_declaration() {
        let mut a = LamArena::new();
        let x = id("x", 10);
        let value = call(&mut a, "ext", 1);
        let read = a.var(x);
        let used = call_with(&mut a, "use", 2, read);
        let read = a.var(x);
        let block = exports(&mut a, &[x], &[read]);
        let tail = a.seq_raw(used, block);
        let root = a.let_(LetKind::Strict, x, value, tail);
        let (arms, text) = rule(a, root);
        assert_eq!(arms, [(Arm::DeclaredExport, Resolved::Chain(false))]);
        assert!(text.contains("use(x);"), "{text}");
    }

    #[test]
    fn an_export_of_a_same_name_local_is_renamed_to_it() {
        // `let x = ext()` under another stamp than the export `x`.
        let mut a = LamArena::new();
        let (local, export) = (id("x", 10), id("x", 20));
        let value = call(&mut a, "ext", 1);
        let read = a.var(local);
        let block = exports(&mut a, &[export], &[read]);
        let root = a.let_(LetKind::Strict, local, value, block);
        let (arms, _) = rule(a, root);
        assert_eq!(arms, [(Arm::DeclaredTarget, Resolved::Chain(false))]);
    }

    #[test]
    fn an_export_of_another_value_is_rebound() {
        for variable in [false, true] {
            let mut a = LamArena::new();
            let y = id("y", 10);
            let value = if variable {
                a.var(y)
            } else {
                call(&mut a, "ext", 1)
            };
            let block = exports(&mut a, &[id("x", 20)], &[value]);
            let root = if variable {
                let bound = call(&mut a, "ext", 1);
                a.let_(LetKind::Strict, y, bound, block)
            } else {
                block
            };
            let (arms, text) = rule(a, root);
            assert_eq!(arms, [(Arm::Rebound, Resolved::Chain(false))]);
            assert!(
                text.contains(if variable { "let x$1 = y;" } else { "let x$1 = ext();" }),
                "{text}"
            );
        }
    }

    #[test]
    fn an_export_of_a_literal_is_rebound() {
        let mut a = LamArena::new();
        let value = a.const_(C::Int { i: 42, comment: None });
        let root = exports(&mut a, &[id("answer", 10)], &[value]);
        let (arms, text) = rule(a, root);
        assert_eq!(arms, [(Arm::Rebound, Resolved::Chain(false))]);
        assert!(text.contains("let answer$1 = 42;"), "{text}");
    }

    /// `let f = function; let x = f; export x` where the export `x` has
    /// another stamp: the alias moves to the export tail and the references
    /// after it read `f`.
    fn alias_of_function(a: &mut LamArena, later: impl FnOnce(&mut LamArena, Ident) -> Option<Lam>) -> Lam {
        let (f, local, export) = (id("f", 5), id("x", 10), id("x", 20));
        let read = a.var(local);
        let block = exports(a, &[export], &[read]);
        let tail = match later(a, local) {
            Some(effect) => a.seq_raw(effect, block),
            None => block,
        };
        let alias = a.var(f);
        let inner = a.let_(LetKind::Alias, local, alias, tail);
        let function = function(a, 6);
        a.let_(LetKind::Strict, f, function, inner)
    }

    #[test]
    fn a_same_name_alias_moves_to_the_export_tail() {
        let mut a = LamArena::new();
        let root = alias_of_function(&mut a, |_, _| None);
        let (arms, text) = rule(a, root);
        assert_eq!(arms, [(Arm::MovedAlias, Resolved::Chain(false))]);
        assert!(text.contains("let x = f;"), "{text}");
    }

    #[test]
    fn a_moved_alias_is_replaced_where_it_is_called() {
        let mut a = LamArena::new();
        let root = alias_of_function(&mut a, |a, local| {
            let callee = a.var(local);
            let unit = a.const_(C::JsUndefined { is_unit: true });
            Some(a.apply_raw(
                callee,
                &[unit],
                ApInfo {
                    status: ApplyStatus::InferFull,
                    loc: LamLoc::NONE,
                },
            ))
        });
        let (arms, text) = rule(a, root);
        assert_eq!(arms, [(Arm::MovedAlias, Resolved::Chain(false))]);
        assert!(text.contains("f();"), "{text}");
        assert!(!text.contains("x();"), "{text}");
    }

    #[test]
    fn an_alias_used_as_an_argument_before_an_effect_stays() {
        let mut a = LamArena::new();
        let root = alias_of_function(&mut a, |a, local| {
            let read = a.var(local);
            Some(call_with(a, "use", 2, read))
        });
        let (arms, text) = rule(a, root);
        assert_eq!(arms, [(Arm::DeclaredTarget, Resolved::Chain(false))]);
        assert!(text.contains("let x$1 = f;") && text.contains("use(x$1);"), "{text}");
    }

    #[test]
    fn an_alias_used_before_its_declaration_row_or_in_a_later_function_stays() {
        // A later function literal that mentions the alias captures it.
        let mut a = LamArena::new();
        let root = alias_of_function(&mut a, |a, local| {
            let g = id("g", 30);
            let read = a.var(local);
            let param = id("arg", 31);
            let function = a.function_(1, &[param], read, Default::default(), LamLoc::NONE);
            let unit = a.const_(C::JsUndefined { is_unit: true });
            let bound = a.let_(LetKind::Strict, g, function, unit);
            Some(bound)
        });
        let (arms, _) = rule(a, root);
        assert_eq!(arms[0].0, Arm::DeclaredTarget);
    }

    #[test]
    fn an_alias_of_a_module_member_moves_unless_a_function_follows() {
        for followed in [false, true] {
            let mut a = LamArena::new();
            let (local, export) = (id("x", 10), id("x", 20));
            let read = a.var(local);
            let block = exports(&mut a, &[export], &[read]);
            let tail = if followed {
                let function = function(&mut a, 6);
                a.let_(LetKind::Strict, id("g", 30), function, block)
            } else {
                block
            };
            let value = member(&mut a, "Other", "x");
            let root = a.let_(LetKind::Alias, local, value, tail);
            let (arms, _) = rule(a, root);
            assert_eq!(
                arms[0].0,
                if followed { Arm::DeclaredTarget } else { Arm::MovedAlias }
            );
        }
    }

    /// An untagged dispatch over the variable `y` with two block cases:
    /// an array, which raises, and an object, which runs `body`. The
    /// lowering makes of it a guard and `body` in one block statement.
    fn guarded(a: &mut LamArena, body: Lam) -> Lam {
        use crate::lambda::{SwitchDispatch, SwitchKey};
        use crate::types::{
            ShapeAllocation, VariantBlock, VariantBlockType, VariantConstructorCase as Case, VariantInstance,
            VariantLiteralTag as Literal, VariantMatchingFacts, VariantTag,
        };
        let kinds = [
            VariantBlockType::Instance(VariantInstance::Array(ShapeAllocation::TUPLE_ARRAY)),
            VariantBlockType::Object,
        ];
        let blocks: Vec<_> = kinds
            .iter()
            .enumerate()
            .map(|(i, kind)| {
                SwitchKey::Constructor(Case::Block(VariantBlock::Untagged {
                    tag: VariantTag {
                        name: crate::name::Name::new(&format!("B{i}")),
                        literal: Literal::String(format!("B{i}")),
                    },
                    block_type: kind.clone(),
                }))
            })
            .collect();
        let info = a.add_switch(
            true,
            [],
            true,
            blocks,
            false,
            SwitchDispatch::Variant(VariantMatchingFacts {
                tag_name: None,
                literal_tags: vec![],
                block_types: kinds.to_vec(),
            }),
        );
        let exception = a.const_(C::Int { i: 0, comment: None });
        let raise = a.prim_raw(P::Praise, &[exception], LamLoc::NONE);
        let actions = a.add_list(&[raise, body]);
        let scrutinee = a.var(id("y", 3));
        a.switch_raw(scrutinee, actions, info)
    }

    /// A unit whose top level holds block statements: `let f = function`,
    /// an alias `let x = f` when `alias` (else the export is `f` itself),
    /// then `depth` untagged dispatches inside one another, each with a
    /// call before it inside the block of the one around it, the innermost
    /// around a call of the exported variable; `tail` calls of `h` after
    /// them; the export block.
    fn unit_with_blocks(a: &mut LamArena, alias: bool, depth: usize, tail: usize) -> Lam {
        let (f, local, export) = (id("f", 5), id("x", 10), id("x", 20));
        let used = if alias { local } else { f };
        let read = a.var(used);
        let mut rest = exports(a, &[if alias { export } else { f }], &[read]);
        for _ in 0..tail {
            let effect = call(a, "h", 8);
            rest = a.seq_raw(effect, rest);
        }
        let callee = a.var(used);
        let unit = a.const_(C::JsUndefined { is_unit: true });
        let mut body = a.apply_raw(callee, &[unit], ApInfo { status: ApplyStatus::InferFull, loc: LamLoc::NONE });
        for level in 0..depth {
            body = guarded(a, body);
            if level + 1 < depth {
                let effect = call(a, "g", 7);
                body = a.seq_raw(effect, body);
            }
        }
        let rest = a.seq_raw(body, rest);
        let inner = if alias {
            let value = a.var(f);
            a.let_(LetKind::Alias, local, value, rest)
        } else {
            rest
        };
        let function = function(a, 6);
        a.let_(LetKind::Strict, f, function, inner)
    }

    /// The fold's rows for the unit `root`: block statements, statements
    /// inside one, block statements inside one, and whether the block was
    /// flattened; and the arms.
    fn block_rows(a: &LamArena, root: Lam) -> ([usize; 4], Vec<(Arm, Resolved)>) {
        let input = crate::bir::bridge::import_for_lowering(a, root).0.unwrap();
        let lowered = super::super::lower(input, None, false).unwrap();
        lowered.program.arena.validate(Some(lowered.program.root)).unwrap();
        (lowered.coerced.blocks, lowered.coerced.arms)
    }

    /// THREE_TREES 11.4, "T6x-e and T6x-f: the fold reads where its rows
    /// are": a unit with a block statement at its top level. The source
    /// program is an untagged variant matched at the top level with an arm
    /// that raises (`switch y { | A(_) => throw(E) | B(_) => f() }`): the
    /// guard and the other arm are two statements of one block. The fold
    /// reads the rows inside it and moves nothing: the block stays, and
    /// both texts are the legacy ones.
    #[test]
    fn a_block_of_the_top_level_is_read_and_kept_when_nothing_moves() {
        let mut a = LamArena::new();
        let root = unit_with_blocks(&mut a, false, 1, 1);
        let (blocks, arms) = block_rows(&a, root);
        assert_eq!(blocks, [1, 2, 0, 0]);
        assert_eq!(arms.len(), 1);
        let (_, text) = rule(a, root);
        assert!(text.contains("throw 0;") && text.contains("f();") && text.contains("h();"), "{text}");
    }

    /// The same unit with the export an alias that moves to the tail: the
    /// use inside the block is replaced where it is, and the block is
    /// dissolved into the top level.
    #[test]
    fn a_moved_alias_used_inside_a_block_dissolves_the_block() {
        let mut a = LamArena::new();
        let root = unit_with_blocks(&mut a, true, 1, 1);
        let (blocks, arms) = block_rows(&a, root);
        assert_eq!(blocks, [1, 2, 0, 1]);
        assert_eq!(arms, [(Arm::MovedAlias, Resolved::Chain(false))]);
        let (_, text) = rule(a, root);
        assert!(text.contains("f();") && !text.contains("x();"), "{text}");
        assert!(text.contains("let x = f;"), "{text}");
    }

    /// A block inside a block: both are dissolved, and the use two blocks
    /// down is replaced.
    #[test]
    fn a_block_inside_a_block_is_dissolved_with_it() {
        for depth in [2, 3] {
            let mut a = LamArena::new();
            let root = unit_with_blocks(&mut a, true, depth, 1);
            let (blocks, arms) = block_rows(&a, root);
            // Each block holds its guard and what follows; each inner one
            // also follows a call.
            assert_eq!(blocks, [depth, 2 + 3 * (depth - 1), depth - 1, 1]);
            assert_eq!(arms, [(Arm::MovedAlias, Resolved::Chain(false))]);
            let (_, text) = rule(a, root);
            assert_eq!(text.matches("throw 0;").count(), depth, "{text}");
            assert_eq!(text.matches("g();").count(), depth - 1, "{text}");
            assert!(text.contains("f();") && !text.contains("x();"), "{text}");
        }
    }

    /// The final list of a unit that dissolves a block, at 1,000 and at
    /// 10,000 rows: the rows walked, the statements moved and the steps of
    /// the interface each grow by one a row, and the heap allocations do
    /// not grow with the rows.
    #[test]
    fn the_final_list_of_a_unit_that_dissolves_a_block_moves_each_statement_once() {
        use super::super::js::Js;
        use super::super::js_stmt::JsStmt;
        use super::*;
        let measure = |rows: usize| {
            let mut a = LamArena::new();
            let root = unit_with_blocks(&mut a, true, 2, rows);
            let input = crate::bir::bridge::import_for_lowering(&a, root).0.unwrap().into_imported();
            let root = input.root;
            let mut state = State::new(input);
            let probed = state.probe(Cx::value(), root).unwrap();
            let out = state.realize(Cx::value(), probed);
            let finished = out.finished;
            let exports = state.extract_exports(out.value, finished).unwrap();
            let run = state.statements.since(Span { start: out.stmts.start, len: 0 });
            let coerced = state.coerce_exports(run, exports, finished);
            assert_eq!(coerced.blocks, [2, 5, 1, 1]);
            let before = (state.coercion.steps, state.statements.copied, state.js.steps());
            let mut list = None;
            let allocations = allocation_counter::measure(|| list = Some(state.coerced_list(run)));
            let list = list.expect("the final list");
            // The function, the statements of the two blocks without the
            // blocks, the tail's calls and the moved alias.
            assert_eq!(state.js.len(&state.arena, list) as usize, rows + 6);
            (
                state.coercion.steps - before.0,
                state.statements.copied - before.1,
                state.js.steps() - before.2,
                allocations.count_total,
            )
        };
        let (one, ten) = (measure(1_000), measure(10_000));
        assert_eq!(ten.0 - one.0, 9_000, "rows walked");
        assert_eq!(ten.1 - one.1, 9_000, "statements moved");
        assert_eq!(ten.2 - one.2, 9_000, "steps of the interface");
        assert_eq!(ten.3, one.3, "heap allocations");
        println!("the final list of a unit that dissolves two blocks: {} heap allocations", one.3);
    }

    #[test]
    fn an_export_shadowing_a_javascript_global() {
        let mut a = LamArena::new();
        let export = id("parseInt", 10);
        let global = a.var(Ident::create_persistent("parseInt"));
        let read = a.var(export);
        let block = exports(&mut a, &[export], &[read]);
        let root = a.let_(LetKind::Alias, export, global, block);
        let (arms, text) = rule(a, root);
        assert_eq!(arms, [(Arm::DeclaredExport, Resolved::Chain(false))]);
        assert!(text.contains("parseInt"), "{text}");
    }

    #[test]
    fn an_undefined_export_reuses_its_declaration() {
        let mut a = LamArena::new();
        let x = id("x", 10);
        let value = a.const_(C::JsUndefined { is_unit: false });
        let block = exports(&mut a, &[x], &[value]);
        let bound = a.const_(C::JsNull);
        let root = a.let_(LetKind::Strict, x, bound, block);
        let (arms, _) = rule(a, root);
        assert_eq!(arms, [(Arm::Undefined, Resolved::Chain(false))]);
    }

    #[test]
    fn an_export_of_a_member_reuses_a_same_name_binding() {
        // `let x = Other.f`, read by a later initialiser, so it cannot move.
        for own in [false, true] {
            let mut a = LamArena::new();
            let (local, export) = (id("x", 10), id("x", 20));
            let value = member(&mut a, "Other", "f");
            let block = exports(&mut a, &[if own { local } else { export }], &[value]);
            let read = a.var(local);
            let tail = a.let_(LetKind::Strict, id("y", 30), read, block);
            let bound = member(&mut a, "Other", "f");
            let root = a.let_(LetKind::Strict, local, bound, tail);
            let (arms, _) = rule(a, root);
            assert_eq!(arms[0].0, if own { Arm::KeptReused } else { Arm::Reused });
        }
    }

    #[test]
    fn an_export_of_a_member_moves_the_reused_binding() {
        let mut a = LamArena::new();
        let (local, export) = (id("x", 10), id("x", 20));
        let value = member(&mut a, "Other", "f");
        let block = exports(&mut a, &[export], &[value]);
        let bound = member(&mut a, "Other", "f");
        let root = a.let_(LetKind::Strict, local, bound, block);
        let (arms, _) = rule(a, root);
        assert_eq!(arms[0].0, Arm::MovedReused);
    }

    /// THREE_TREES 11.4, "T6x-e and T6x-f: the fold reads where its rows
    /// are", decision 13: the reused binding that moves is the export's
    /// OWN variable (`let x = Other.f` with `x` exported as `Other.f`:
    /// `move_reused_to_tail` with `reused == export`). The declaration of
    /// the export tail then binds that variable itself: the removed
    /// declaration was unbound before `define` reads the binder, so no
    /// copy of the variable is made. `uses` later uses of the variable are
    /// replaced by the member, each in a statement of its own.
    fn own_reused_binding(uses: usize) -> (super::super::Lowered, Vec<(Arm, Resolved)>, String) {
        let mut a = LamArena::new();
        let x = id("x", 10);
        let value = member(&mut a, "Other", "f");
        let mut rest = exports(&mut a, &[x], &[value]);
        for _ in 0..uses {
            let callee = a.var(x);
            let unit = a.const_(C::JsUndefined { is_unit: true });
            let effect = a.apply_raw(callee, &[unit], ApInfo { status: ApplyStatus::InferFull, loc: LamLoc::NONE });
            rest = a.seq_raw(effect, rest);
        }
        let bound = member(&mut a, "Other", "f");
        let root = a.let_(LetKind::Strict, x, bound, rest);
        let input = crate::bir::bridge::import_for_lowering(&a, root).0.unwrap();
        let lowered = super::super::lower(input, None, false).unwrap();
        lowered.program.arena.validate(Some(lowered.program.root)).unwrap();
        let (arms, text) = rule(a, root);
        (lowered, arms, text)
    }

    #[test]
    fn a_reused_binding_of_the_exports_own_variable_moves_and_is_bound_again() {
        for uses in [0, 1, 3] {
            let (lowered, arms, text) = own_reused_binding(uses);
            assert_eq!(arms, [(Arm::MovedReused, Resolved::Chain(false))], "{uses} uses");
            // One declaration, after every use, and every use reads the member.
            assert_eq!(text.matches("let x = ").count(), 1, "{text}");
            assert_eq!(text.matches("Other.f()").count(), uses, "{text}");
            assert!(!text.contains("x()"), "{text}");
            // The tail declaration binds the export's variable itself: the
            // fold made no variable, and the one variable of the unit that
            // is named `x` is bound by a declaration of the final block.
            let vars = &lowered.program.arena.vars;
            let named: Vec<_> = (0..vars.len() as u32)
                .map(crate::bir::VarId)
                .filter(|&var| vars.name(var).as_str() == "x")
                .collect();
            assert_eq!(named.len(), 1, "{uses} uses: a copy of the export's variable was declared");
            let binder = vars.binder(named[0]).expect("the export's variable is bound");
            assert!(lowered.program.arena.parents[binder.index()].is_some(), "bound by a statement of the block");
        }
    }

    /// THREE_TREES 11.4, "T6x-e and T6x-f: the fold reads where its rows
    /// are", decision 13: the reused binding that moves stands
    /// inside a block of the top level (a `let` in the arm of an untagged
    /// match). It is taken out of its block and released, and the block
    /// is dissolved around the place it left.
    #[test]
    fn a_removed_row_inside_a_block_is_taken_out_of_the_block() {
        let mut a = LamArena::new();
        let (local, export) = (id("x", 10), id("x", 20));
        let value = member(&mut a, "Other", "f");
        let block = exports(&mut a, &[export], &[value]);
        let effect = call(&mut a, "x", 10);
        let bound = member(&mut a, "Other", "f");
        let arm = a.let_(LetKind::Strict, local, bound, effect);
        let body = guarded(&mut a, arm);
        let root = a.seq_raw(body, block);
        let (blocks, arms) = block_rows(&a, root);
        assert_eq!(arms[0].0, Arm::MovedReused);
        assert_eq!(blocks[3], 1, "the block is flattened");
        assert!(blocks[0] >= 1 && blocks[1] >= 2, "{blocks:?}");
        let (_, text) = rule(a, root);
        assert_eq!(text.matches("let x = ").count(), 1, "{text}");
        assert!(text.contains("Other.f();") && !text.contains("x();"), "{text}");
    }

    /// Decision 13: the reused binding that moves is a held statement of
    /// the stack (the run of an argument of a static exit with two
    /// arguments is held in the argument's slot). The statements after it
    /// in the hold are written where they stood.
    #[test]
    fn a_removed_row_that_is_held_is_released_and_the_hold_is_written() {
        let mut a = LamArena::new();
        let (local, export) = (id("x", 10), id("x", 20));
        let value = member(&mut a, "Other", "f");
        let block = exports(&mut a, &[export], &[value]);
        let bound = member(&mut a, "Other", "f");
        let read = call(&mut a, "x", 10);
        let first = a.let_(LetKind::Strict, local, bound, read);
        let second = call(&mut a, "h", 8);
        let raise = a.static_raise(1, &[first, second]);
        let (p, q) = (id("p", 30), id("q", 31));
        let used = a.var(p);
        let handler = call_with(&mut a, "k", 9, used);
        let caught = a.static_catch(raise, 1, &[p, q], handler);
        let root = a.seq_raw(caught, block);
        let (_, arms) = block_rows(&a, root);
        assert_eq!(arms[0].0, Arm::MovedReused);
        let (_, text) = rule(a, root);
        assert_eq!(text.matches("let x = ").count(), 1, "{text}");
        assert!(text.contains("Other.f();") && !text.contains("x();"), "{text}");
    }

    #[test]
    fn a_literal_export_is_inserted_before_equal_later_bindings() {
        // `let b = 1` is the end of the block and `b` is a later export.
        let mut a = LamArena::new();
        let (first, b) = (id("a", 10), id("b", 20));
        let value = a.const_(C::Int { i: 1, comment: None });
        let read = a.var(b);
        let block = exports(&mut a, &[first, b], &[value, read]);
        let bound = a.const_(C::Int { i: 1, comment: None });
        let root = a.let_(LetKind::Variable, b, bound, block);
        let (arms, text) = rule(a, root);
        assert_eq!(arms[0].0, Arm::Inserted);
        let (first, second) = (text.find("let a = 1;").unwrap(), text.find("let b = 1;").unwrap());
        assert!(first < second, "{text}");
    }

    #[test]
    fn resolution_keeps_a_function_export_with_a_second_same_name_root() {
        let mut a = LamArena::new();
        let (other, export) = (id("x", 10), id("x", 20));
        let read = a.var(export);
        let block = exports(&mut a, &[export], &[read]);
        let second = function(&mut a, 6);
        let inner = a.let_(LetKind::Strict, export, second, block);
        let first = function(&mut a, 7);
        let root = a.let_(LetKind::Strict, other, first, inner);
        let (arms, _) = rule(a, root);
        assert_eq!(arms, [(Arm::DeclaredExport, Resolved::KeptFunction)]);
    }

    /// `let x = <first>; let x' = <second>; export x' = undefined`: the fold
    /// keeps the declaration, the resolution decides.
    fn resolved(kind: LetKind, first: fn(&mut LamArena) -> Lam, second: fn(&mut LamArena, Ident) -> Lam) -> Vec<(Arm, Resolved)> {
        let mut a = LamArena::new();
        let (other, export) = (id("x", 10), id("x", 20));
        let value = a.const_(C::JsUndefined { is_unit: false });
        let block = exports(&mut a, &[export], &[value]);
        let second = second(&mut a, other);
        let inner = a.let_(kind, export, second, block);
        let first = first(&mut a);
        let root = a.let_(LetKind::Strict, other, first, inner);
        rule(a, root).0
    }

    #[test]
    fn resolution_follows_a_same_name_self_alias() {
        let arms = resolved(LetKind::Alias, |a| call(a, "ext", 1), |a, other| a.var(other));
        assert_eq!(arms, [(Arm::Undefined, Resolved::SelfAlias)]);
    }

    #[test]
    fn resolution_reuses_a_same_name_binding_with_the_same_initialiser() {
        let arms = resolved(
            LetKind::Strict,
            |a| member(a, "Other", "f"),
            |a, _| member(a, "Other", "f"),
        );
        assert_eq!(arms, [(Arm::Undefined, Resolved::ReusableDeclared)]);
    }

    #[test]
    fn resolution_follows_the_alias_chain_through_a_variable_binding() {
        let arms = resolved(LetKind::Variable, |a| call(a, "ext", 1), |a, other| a.var(other));
        assert_eq!(arms, [(Arm::Undefined, Resolved::Chain(true))]);
    }

    #[test]
    fn resolution_leaves_an_export_without_alias() {
        let arms = resolved(LetKind::Strict, |a| call(a, "ext", 1), |a, _| call(a, "ext", 2));
        assert_eq!(arms, [(Arm::Undefined, Resolved::Chain(false))]);
    }

    #[test]
    fn a_finished_top_level_declares_its_undeclared_exports() {
        let mut a = LamArena::new();
        let (x, y) = (id("x", 10), id("y", 11));
        let payload = a.const_(C::JsNull);
        let raised = a.prim_raw(P::Praise, &[payload], LamLoc::NONE);
        let (rx, ry) = (a.var(x), a.var(y));
        let block = exports(&mut a, &[x, y], &[rx, ry]);
        let bound = call(&mut a, "ext", 1);
        let inner = a.let_(LetKind::Strict, y, raised, block);
        let root = a.let_(LetKind::Strict, x, bound, inner);
        let (arms, text) = rule(a, root);
        assert_eq!(arms.len(), 2);
        assert!(text.contains("let y;"), "{text}");
    }

    #[test]
    fn a_plain_export_is_extracted() {
        let mut a = LamArena::new();
        let x = id("x", 10);
        let value = call(&mut a, "ext", 1);
        let read = a.var(x);
        let block = exports(&mut a, &[x], &[read]);
        let root = a.let_(LetKind::Strict, x, value, block);
        let text = gate(a, root);
        assert!(text.contains("let x = ext();"), "{text}");
        assert!(text.contains("x,"), "{text}");
    }

    #[test]
    fn an_export_of_a_value_that_is_not_a_variable_is_extracted() {
        let mut a = LamArena::new();
        let value = a.const_(C::Int { i: 42, comment: None });
        let root = exports(&mut a, &[id("answer", 10)], &[value]);
        let text = gate(a, root);
        assert!(text.contains("let answer = 42;"), "{text}");
    }

    #[test]
    fn a_unit_without_exports_has_no_export_block() {
        let mut a = LamArena::new();
        let root = exports(&mut a, &[], &[]);
        gate(a, root);
        let mut a = LamArena::new();
        let root = a.const_(C::JsUndefined { is_unit: true });
        gate(a, root);
    }

    #[test]
    fn a_unit_whose_only_statement_is_an_effect() {
        let mut a = LamArena::new();
        let root = call(&mut a, "ext", 1);
        let text = gate(a, root);
        assert!(text.contains("ext();"), "{text}");
    }

    #[test]
    fn the_heads_of_a_comma_before_the_export_block_are_effects() {
        let mut a = LamArena::new();
        let first = call(&mut a, "first", 1);
        let second = call(&mut a, "second", 2);
        let value = a.const_(C::JsTrue);
        let block = exports(&mut a, &[id("flag", 10)], &[value]);
        let tail = a.seq_raw(second, block);
        let root = a.seq_raw(first, tail);
        let text = gate(a, root);
        let (first, second) = (text.find("first();").unwrap(), text.find("second();").unwrap());
        assert!(first < second, "{text}");
        assert!(text.contains("let flag = true;"), "{text}");
    }

    #[test]
    fn a_finished_unit_exports_undefined_values() {
        let mut a = LamArena::new();
        let x = id("x", 10);
        let payload = a.const_(C::JsNull);
        let raised = a.prim_raw(P::Praise, &[payload], LamLoc::NONE);
        let read = a.var(x);
        let block = exports(&mut a, &[x], &[read]);
        let root = a.let_(LetKind::Strict, x, raised, block);
        let text = gate(a, root);
        assert!(text.contains("throw null;"), "{text}");
        assert!(text.contains("let x;"), "{text}");
    }

    #[test]
    fn row_and_fact_sizes() {
        use std::mem::size_of;
        assert_eq!(size_of::<super::Row>(), 8);
        assert_eq!(size_of::<crate::bir::lower::scope::Site>(), 12);
        // Passed down the fold.
        assert_eq!(size_of::<super::Init>(), 12);
        assert_eq!(size_of::<super::Replacement>(), 8);
        assert_eq!(size_of::<super::Kind>(), 1);
        assert_eq!(size_of::<super::Mentions>(), 1);
    }

    /// `let x0 = ext(); ... let x9999 = ext(); export x0, ..., x9999`.
    #[test]
    fn ten_thousand_rows_with_ten_thousand_exports_are_coerced_in_linear_steps() {
        const N: usize = 10_000;
        let mut a = LamArena::new();
        let ids: Vec<Ident> = (0..N).map(|i| id(&format!("x{i}"), 100 + i as i32)).collect();
        let values: Vec<Lam> = ids.iter().map(|&x| a.var(x)).collect();
        let mut root = exports(&mut a, &ids, &values);
        for &x in ids.iter().rev() {
            let value = call(&mut a, "ext", 1);
            root = a.let_(LetKind::Strict, x, value, root);
        }
        let input = crate::bir::bridge::import_for_lowering(&a, root).0.unwrap();
        let lowered = super::super::lower(input, None, false).unwrap();
        assert_eq!(lowered.coerced.exports, ids);
        assert!(lowered.coerced.arms.iter().all(|arm| arm.0 == Arm::DeclaredExport));
        // The bound of `coerce_exports` and `coerced_list` for this shape:
        // two steps per row (written, copied) and eight per export (its
        // table entry, its turn in the fold and in the resolution, one link
        // of each of the four alias chains it reads and one declaration of
        // its name). No site is read: an export of its own variable asks
        // about no reference.
        println!("10,000 rows, 10,000 exports: {} steps", lowered.coerced.steps);
        assert!(lowered.coerced.steps <= 2 * N + 8 * N, "{}", lowered.coerced.steps);
        assert_eq!(lowered.coerced.site_visits, 0);
    }

    /// `let f = function; let x = f; x(); ... x(); export x` (10,000 calls).
    fn alias_with_references(a: &mut LamArena, n: usize, argument: bool) -> Lam {
        let (f, local, export) = (id("f", 5), id("x", 10), id("x", 20));
        let read = a.var(local);
        let mut tail = exports(a, &[export], &[read]);
        for _ in 0..n {
            let read = a.var(local);
            let effect = if argument {
                call_with(a, "use", 2, read)
            } else {
                let unit = a.const_(C::JsUndefined { is_unit: true });
                a.apply_raw(
                    read,
                    &[unit],
                    ApInfo {
                        status: ApplyStatus::InferFull,
                        loc: LamLoc::NONE,
                    },
                )
            };
            tail = a.seq_raw(effect, tail);
        }
        let alias = a.var(f);
        let inner = a.let_(LetKind::Alias, local, alias, tail);
        let function = function(a, 6);
        a.let_(LetKind::Strict, f, function, inner)
    }

    #[test]
    fn ten_thousand_references_to_a_moved_alias_are_each_visited_once() {
        const N: usize = 10_000;
        let mut a = LamArena::new();
        let root = alias_with_references(&mut a, N, false);
        let input = crate::bir::bridge::import_for_lowering(&a, root).0.unwrap();
        let lowered = super::super::lower(input, None, false).unwrap();
        lowered
            .program
            .arena
            .validate(Some(lowered.program.root))
            .unwrap();
        assert_eq!(lowered.coerced.arms, [(Arm::MovedAlias, Resolved::Chain(false))]);
        // The N calls and the export value are the sites of the alias, read
        // once by the one pass that decides and collects; the function's
        // one reference (the alias's initialiser) is read by the two
        // questions asked about the function.
        assert_eq!(lowered.coerced.site_visits, N + 1 + 2);
        // Per reference: the site, the call above it (entered once), and
        // the replacement. Per row: written, entered in the table dense by
        // node, and copied.
        println!("10,000 references to one alias: {} steps", lowered.coerced.steps);
        assert!(lowered.coerced.steps <= 3 * (N + 1) + 3 * (N + 2) + 32, "{}", lowered.coerced.steps);
    }

    #[test]
    fn rows_and_references_are_read_without_allocation_once_the_tables_are_warm() {
        use super::*;
        const N: usize = 10_000;
        let mut a = LamArena::new();
        // Used as an argument before an effect: the alias stays, so the
        // pass can be repeated on the same tree.
        let root = alias_with_references(&mut a, N, true);
        let input = crate::bir::bridge::import_for_lowering(&a, root).0.unwrap().into_imported();
        let root = input.root;
        let mut state = State::new(input);
        let probed = state.probe(Cx::value(), root).unwrap();
        let out = state.realize(Cx::value(), probed);
        let exports = state.extract_exports(out.value, out.finished).unwrap();
        let run = state.statements.since(Span { start: out.stmts.start, len: 0 });
        let mut vars = Vec::new();
        state.export_variables(&exports, &mut vars);
        let value = state.coercion.values.remove(0);
        // Warm: the tables get their capacity.
        state.build_rows(run, &vars);
        assert_eq!(state.coercion.rows.len(), N + 2);
        assert!(state.move_alias_to_tail(vars[0], &value).is_none());
        let visits = state.coercion.site_visits;
        let allocations = allocation_counter::measure(|| {
            state.build_rows(run, &vars);
            assert!(state.move_alias_to_tail(vars[0], &value).is_none());
        });
        assert!(state.coercion.site_visits - visits >= N);
        assert_eq!(allocations.count_total, 0, "{allocations:?}");
        println!(
            "10,002 rows and 10,001 references read again: {} heap allocations",
            allocations.count_total
        );
    }
}
