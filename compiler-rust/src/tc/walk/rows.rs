//! What the walk leaves for each expression and each pattern, at the node's
//! own index (CHECKER_REWRITE.md 10.22, decision 80).

use super::super::graph::{NONE, Ty};
use crate::parse_arena::{ExprIdx, ParseArena, PatIdx, SHARED_EXPRESSION_BASE};

/// The row of an expression: 12 bytes, written once when the node is left. A
/// node that is typed twice writes it twice.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct ExprRow {
    /// `exp_type`.
    pub ty: Ty,
    /// The scope the node stands in (`exp_env`).
    pub scope: u32,
    /// The `Resolved` of an identifier, of which an import names a row of
    /// `ForeignTypes::values`; the member of a field or a
    /// constructor; `cases::switch_row` of a match; of a record its first word
    /// in [`Rows::fields`], and of `{}` its type index; of a function its first
    /// entry in [`Rows::partial`] when a parameter's pattern can fail; of a local
    /// `open` its path, a row of `Scopes::paths`; [`NONE`]
    /// for every other node.
    pub resolved: u32,
}

/// The row of a pattern: 12 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct PatRow {
    /// `pat_type`.
    pub ty: Ty,
    /// Its place in the pool (`pattern::Pats::rows`).
    pub pat: u32,
    /// The member of a constructor; [`NONE`] for every other node.
    pub resolved: u32,
}

const NO_EXPR: ExprRow = ExprRow {
    ty: Ty(NONE),
    scope: NONE,
    resolved: NONE,
};

const NO_PAT: PatRow = PatRow {
    ty: Ty(NONE),
    pat: NONE,
    resolved: NONE,
};

/// A call whose arguments are not one for each parameter in the order written, or
/// of which one stands in a `Some`: 12 bytes. Any other call has none: its arguments are those of the node.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct CallRow {
    pub node: ExprIdx,
    /// Its entries: a run of pairs of [`Rows::call_args`] from this word on, one
    /// for each parameter that has an argument, that is `None`, or that a later
    /// one with an argument follows (`rev_args`,
    /// compiler/ml/typecore.ml:4547-4606).
    pub first: u32,
    pub len: u32,
}

/// First word of an entry, a bit beside the argument's place in the call: the
/// argument stands in a `Some`.
pub const WRAPPED: u32 = 1 << 31;
/// First word of an entry: no argument, so `None`.
pub const DEFAULTED: u32 = NONE - 1;
/// First word of an entry: the partial application leaves the parameter.
pub const OMITTED: u32 = NONE;

/// A call that OCaml's front end writes for an `await` or around the body of an `async`
/// function (compiler/ml/ast_await.ml:5, ast_async.ml:8): 12 bytes. The function has one
/// when it was typed against a type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct PromiseRow {
    /// The `await`, or the function.
    pub node: ExprIdx,
    /// What the external is used at: `part => promise<part>`, or the other way round.
    pub part: Ty,
    /// The type of the call. An `await` that is a body has another one in its own row
    /// (`Walker::give_type`).
    pub call: Ty,
}

/// The rows of a unit. Read by nobody when the unit is refused or declined.
#[derive(Default)]
pub struct Rows {
    /// By `ExprIdx`; [`NO_EXPR`] for a node that was not left.
    pub exprs: Vec<ExprRow>,
    /// By slot, of the expressions a rewrite made
    /// (`ParseArena::push_shared_expr`), whose indices start at 2^31.
    pub shared: Vec<ExprRow>,
    /// By `PatIdx`.
    pub pats: Vec<PatRow>,
    /// In the order the calls were matched; of a call typed twice the last holds.
    pub calls: Vec<CallRow>,
    /// The entries of [`Rows::calls`]: an argument, [`DEFAULTED`] or [`OMITTED`],
    /// then the label of the parameter as `graph::Param` has it.
    pub call_args: Vec<u32>,
    /// In the order they are typed; of a node typed twice the last holds.
    pub promises: Vec<PromiseRow>,
    /// The exceptions that are another one (`exception F = E`): the member row of
    /// `F`, that of `E` and where `E` is written (`Text_rebind`). (R5b-6)
    pub rebinds: Vec<[u32; 3]>,
    /// The unit has an `async` function or an `await`, a template, a literal with a spread,
    /// an `assert` or raw code, which `bridge/rows` does not make yet (R5b-6).
    pub unbridged: bool,
    /// Two words for each field a record expression writes, in the order of the
    /// declaration: its member, and its place among those written.
    pub fields: Vec<u32>,
    /// The parameters whose pattern does not match every value, a function's in
    /// their order.
    pub partial: Vec<PatIdx>,
    /// A node was typed in a second place, so its row says only what holds there
    /// ([`Declined::SharedNode`](super::super::Declined::SharedNode)). The value of a
    /// polymorphic field, typed again in its own place, does not count: its first
    /// attempt met each of its nodes, and would have told.
    pub shared_node: bool,
}

impl Rows {
    /// Rows for the expressions and patterns of `arena`, before the first `let`
    /// of a unit: one fill of 12 bytes a node, so that none is a push. A node
    /// that is made while the unit is checked gets its row when it is left.
    pub fn begin(&mut self, arena: &ParseArena) {
        if self.exprs.is_empty() {
            self.exprs.resize(arena.expression_count(), NO_EXPR);
            self.pats.resize(arena.pattern_count(), NO_PAT);
        }
    }

    /// Whether `node` had a row before. Amortized O(1), no step: one store of 12
    /// bytes, and a load of the same line.
    #[inline]
    #[must_use]
    pub fn set_expr(&mut self, node: ExprIdx, row: ExprRow) -> bool {
        match self.exprs.get_mut(node.0 as usize) {
            Some(slot) => std::mem::replace(slot, row).ty.0 != NONE,
            None => self.add_expr(node, row),
        }
    }

    /// The row of a node beyond the end of its table, which grows to it.
    #[inline(never)]
    fn add_expr(&mut self, node: ExprIdx, row: ExprRow) -> bool {
        let (rows, at) = match node.0.checked_sub(SHARED_EXPRESSION_BASE) {
            Some(slot) => (&mut self.shared, slot as usize),
            None => (&mut self.exprs, node.0 as usize),
        };
        if at >= rows.len() {
            rows.resize(at + 1, NO_EXPR);
        }
        std::mem::replace(&mut rows[at], row).ty.0 != NONE
    }

    /// The row of a node that was left. O(1).
    pub fn expr(&self, node: ExprIdx) -> ExprRow {
        match node.0.checked_sub(SHARED_EXPRESSION_BASE) {
            Some(slot) => self.shared[slot as usize],
            None => self.exprs[node.0 as usize],
        }
    }

    /// The type of a node that was left is `ty`, not its own: another name of an equal
    /// type (`Walker::give_type`). O(1).
    pub fn set_type(&mut self, node: ExprIdx, ty: Ty) {
        let row = match node.0.checked_sub(SHARED_EXPRESSION_BASE) {
            Some(slot) => &mut self.shared[slot as usize],
            None => &mut self.exprs[node.0 as usize],
        };
        row.ty = ty;
    }

    /// Whether `node` had a row before; its type can still be missing then
    /// (`Walker::settle_pattern`), its place in the pool not. Amortized O(1), no step.
    #[inline]
    #[must_use]
    pub fn set_pat(&mut self, node: PatIdx, row: PatRow) -> bool {
        let at = node.0 as usize;
        if at >= self.pats.len() {
            self.pats.resize(at + 1, NO_PAT);
        }
        std::mem::replace(&mut self.pats[at], row).pat != NONE
    }

    /// O(1): forget the unit. The pattern names every field.
    pub fn reset(&mut self) {
        let Rows {
            exprs,
            shared,
            pats,
            calls,
            call_args,
            promises,
            rebinds,
            unbridged,
            fields,
            partial,
            shared_node,
        } = self;
        exprs.clear();
        shared.clear();
        pats.clear();
        calls.clear();
        call_args.clear();
        promises.clear();
        rebinds.clear();
        *unbridged = false;
        fields.clear();
        partial.clear();
        *shared_node = false;
    }
}
