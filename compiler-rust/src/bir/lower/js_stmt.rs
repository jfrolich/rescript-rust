//! The statement half of the lowering's interface (THREE_TREES 11.4, "T6:
//! the interface" (a); slice T6l). [`Js`] is the expression half.
//!
//! # What a statement and a list are
//!
//! A statement in flight ([`JsStmt::S`]) is owned by whoever holds its
//! handle: the lowering's statement stack (`out.rs`) for the statements of
//! a run, a constructor for the statement it is given. It is not `Copy`.
//!
//! A list in flight ([`JsStmt::L`]) is a finished run of statements that
//! no statement holds yet: the body of a loop before the loop is built, a
//! branch before its `if`. It is made by [`JsStmt::list`] from the
//! statements of a run, each moved once, and it is consumed by the
//! constructor it is given to, which makes the block. A constructor takes
//! a body as a list and never as a block statement: the block is the
//! implementation's. A list is `Copy` (it is an index), so the type does
//! not stop a second use; the implementation panics on one ("a statement
//! attached twice" on rows, "a statement taken twice" on the builder).
//!
//! The interface has no staging stack: the lowering has one
//! (`StatementStack`), and a second one behind the interface would move
//! every statement twice.
//!
//! # Plain functions and rule functions
//!
//! As in [`Js`]. The rule functions are J-S1 ([`JsStmt::exp_rule`]), J-S3
//! ([`JsStmt::if_`], and [`JsStmt::if_head`] for its rules 0 to 6 over two
//! runs of the caller's stack) and J-M14 ([`JsStmt::effect`]). No other statement rule of
//! BACKEND_LOWERING 6 is called by the lowering: J-S2 and J-S5 are done on
//! its stack, and J-S4 has no call (a switch is built as given).
//!
//! # Cost
//!
//! Every function is O(1) unless its comment says otherwise. A constructor
//! that consumes a list costs one step per statement of the list (it
//! adopts each once). Nothing here allocates in a warm unit.
use super::js::{Found, Js, Pools};
use crate::bir::{FuncId, StrId, SwitchId, VarId};
use crate::emit::row::Kind;
use crate::lambda::LamLoc;
use crate::lambda::lam_compat::LetKind;

/// The bounds of a range loop. `init` is `None` when the variable is
/// declared before the loop and the loop starts from it; `direction` is a
/// `ForDirection`.
pub struct Range<E> {
    /// The first value.
    pub init: Option<E>,
    /// The bound.
    pub end: E,
    /// A `ForDirection`.
    pub direction: u16,
}

/// The runs of statements [`JsStmt::if_head`] works on. The lowering's
/// statement stack implements it (T6x-a): a run is a span of its slots,
/// and a branch that is kept stays where it was lowered. The functions
/// that release or move statements take the implementation and the pools,
/// because the runs own handles and the implementation owns what is behind
/// them.
pub trait Runs<B: JsStmt> {
    /// A run. `Copy`; at most 8 bytes.
    type Run: Copy;
    /// Drop the explicit empty blocks of `run`, each released. On the
    /// statement stack: two binary searches among the empty blocks it
    /// noted and one step per empty block of the run; no other statement
    /// of the run is read.
    fn trim(&mut self, js: &mut B, a: &mut Pools, run: Self::Run);
    /// A run without a statement. O(1).
    fn empty(&mut self) -> Self::Run;
    /// The last statement of `run`, read in place; `None` for a run
    /// without one. O(1) on a run that ends in a statement.
    fn last(&mut self, run: Self::Run) -> Option<&B::S>;
    /// The statement of a run that holds exactly one, read in place. O(1)
    /// on a run that starts with a statement: its first two are looked at.
    fn only(&mut self, run: Self::Run) -> Option<&B::S>;
    /// Release every statement of `run` ([`JsStmt::release_stmt`]); the run
    /// is consumed. One step per node released.
    fn release(&mut self, js: &mut B, a: &mut Pools, run: Self::Run);
    /// The statements of `run` as a list in flight ([`JsStmt::list`]), each
    /// moved once; the run is consumed. One step and one per statement.
    fn take(&mut self, js: &mut B, a: &mut Pools, run: Self::Run) -> B::L;
}

/// What [`JsStmt::if_head`] leaves of a conditional: the statement that
/// goes before the kept branch, if there is one, and the kept branch, which
/// was not moved. 16 bytes with the statement of rows and a run of 8.
pub struct IfHead<S, R> {
    /// The guard, the folded `return`, the test as a statement, or an
    /// empty block where the rule leaves nothing else.
    pub statement: Option<S>,
    /// The run that follows `statement`, where it was.
    pub tail: R,
}

/// What [`JsStmt::below`] finds among the expressions of a statement. 12
/// bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Below {
    /// A function literal, by its header; it is not entered.
    Function(FuncId),
    /// A reference to a variable that is a JavaScript global, and its site.
    Global(VarId, u32),
}

/// What [`JsStmt::imports`] finds. 8 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Import {
    /// A reference to an imported module or to a member of one.
    Module(crate::bir::ImportId),
    /// A `Some(value)` that prints as a call of `Primitive_option`
    /// ([`Js::optional`]), which no reference names.
    Option,
}

/// The statement half of the interface.
pub trait JsStmt: Js {
    /// A statement in flight. Not `Copy`.
    type S;
    /// A statement list in flight. `Copy`; at most 8 bytes.
    type L: Copy;

    // ---- Reading a statement in hand ----

    /// The kind of the statement. O(1).
    fn stmt_kind(&self, a: &Pools, s: &Self::S) -> Kind;
    /// The `aux` of the statement's kind as [`Kind`] documents it: the
    /// `LetKind` of a `Declare` (its low two bits), 1 for a string
    /// `Switch`, 1 for a `Block` that is explicit. O(1).
    fn stmt_aux(&self, a: &Pools, s: &Self::S) -> u8;
    /// The expression the statement evaluates first: the value of an
    /// `Exp`, a `Return`, a `Throw` and a `Declare` that has one, the test
    /// of an `If`, the condition of a `While`, the scrutinee of a
    /// `Switch`. `None` for every other statement. O(1). The reference
    /// borrows the statement and not the pools, so that the value of a
    /// statement the caller holds can be given to a function that takes
    /// the pools mutably ([`Js::copy_members`], [`Js::copy_leaf`]).
    fn value_of<'r>(&self, a: &Pools, s: &'r Self::S) -> Option<Self::Ref<'r>>;

    /// Whether the statement has a source location. O(1). (T6o.)
    fn stmt_located(&self, a: &Pools, s: &Self::S) -> bool;
    /// The source location of the statement, `None` when it has none. O(1);
    /// counts no step. (`splice.rs`, `open_list`: what stands in the place of
    /// a dead declaration.)
    fn stmt_location(&self, a: &Pools, s: &Self::S) -> Option<LamLoc>;
    /// The id of the statement, read in place: what [`Js::owner`] gives for
    /// its value, the id it has once a block holds it, and a key for
    /// [`Js::kind_of`]. It does not change while
    /// the statement lives, and no other live statement has it. O(1): on
    /// rows the row; on the builder the `node_id` of the owned node, one
    /// load. (T6x-a: the statement stack keys its empty-block table by it,
    /// since a slot is reused; `export.rs::row_of` keys its table by the
    /// id of each row's statement.)
    fn stmt_id(&self, a: &Pools, s: &Self::S) -> u32;

    // ---- Lists ----

    /// The list of `len` statements, in the order given. One step, and one
    /// per statement, each moved once; no allocation in a warm unit. Panics
    /// when `statements` does not yield `len`.
    fn list(&mut self, a: &mut Pools, len: u32, statements: impl Iterator<Item = Self::S>) -> Self::L;
    /// The number of statements of a list in flight. O(1).
    fn len(&self, a: &Pools, list: Self::L) -> u32;
    /// The kind of statement `index` of a list in flight. O(1). Panics
    /// when `index` is not below [`JsStmt::len`].
    fn kind_at(&self, a: &Pools, list: Self::L, index: u32) -> Kind;
    /// Statement `index` moved out of a list in flight that no statement
    /// holds. One step. The list may not be given to a constructor after
    /// it: every statement of it is taken, or none.
    fn take_at(&mut self, a: &mut Pools, list: Self::L, index: u32) -> Self::S;
    /// Statement `index` of a list in flight, read where it is: `read` is
    /// given the statement by reference, for the readers of a statement in
    /// hand ([`JsStmt::stmt_kind`], [`JsStmt::declared`],
    /// [`JsStmt::stmt_aux`], [`JsStmt::value_of`]), and what it returns is
    /// returned. The statement stays in the list, which is given to a
    /// constructor afterwards as if it had not been read. A reference into
    /// the statement ([`JsStmt::value_of`]) does not outlive `read`: what
    /// the caller keeps is a fact or an id ([`Js::id`]).
    ///
    /// O(1) and whatever `read` costs: the statement is found by its
    /// position, and no other statement of the list is read. Counts no
    /// step (a reader); allocates nothing. Panics when `index` is not
    /// below [`JsStmt::len`], and where a statement can be absent (the
    /// builder) when it was taken out before. (`splice::open_list`,
    /// which reads each declaration and the last `return` of a list between
    /// the list's making and the constructor that consumes it.)
    fn with_stmt_at<R>(&self, a: &Pools, list: Self::L, index: u32, read: impl FnOnce(&Self::S) -> R) -> R;

    // ---- Statements (plain) ----

    /// `value;`.
    fn exp(&mut self, a: &mut Pools, value: Self::E) -> Self::S;
    /// `var = value;`: marks the variable assigned, counts its occurrence
    /// and records the site.
    fn assign(&mut self, a: &mut Pools, var: VarId, value: Self::E) -> Self::S;
    /// `let var = value;` or `let var;`, with the declaration kind. Binds
    /// the variable. A value that is `undefined` is released: the statement
    /// is `let var;` (js_stmt_make.ml:65 `define_variable`).
    fn declare(&mut self, a: &mut Pools, kind: LetKind, var: VarId, value: Option<Self::E>) -> Self::S;
    /// `let var = value;` as [`JsStmt::declare`], but `let var = undefined;`
    /// for `undefined`: the declaration of a value that became `undefined`
    /// after the pass in use has made it. O(1). (`splice.rs`, `Plan::place`.)
    fn declare_replaced(&mut self, a: &mut Pools, kind: LetKind, var: VarId, value: Self::E) -> Self::S;
    /// `return value;`.
    fn return_(&mut self, a: &mut Pools, value: Self::E) -> Self::S;
    /// `throw value;`.
    fn throw(&mut self, a: &mut Pools, value: Self::E) -> Self::S;
    /// `debugger;`.
    fn debugger(&mut self, a: &mut Pools) -> Self::S;
    /// `break;` or `break label;`.
    fn break_(&mut self, a: &mut Pools, label: Option<StrId>) -> Self::S;
    /// `continue;` or `continue label;`.
    fn continue_(&mut self, a: &mut Pools, label: Option<StrId>) -> Self::S;
    /// The statements of `list` as one statement that prints without
    /// braces of its own (the body of something, or a run to splice). One
    /// step per statement.
    fn block_of(&mut self, a: &mut Pools, list: Self::L) -> Self::S;
    /// `{ ...list }` as written: a block that keeps its braces. One step
    /// per statement.
    fn explicit_block(&mut self, a: &mut Pools, list: Self::L) -> Self::S;
    /// `if (test) { yes } else { no }` as given: both blocks are kept, an
    /// empty one too, and the test is not rewritten (not J-S3). One step
    /// per statement of both lists.
    fn if_plain(&mut self, a: &mut Pools, test: Self::E, yes: Self::L, no: Self::L) -> Self::S;
    /// `while (condition) { body }`, with its label. One step per
    /// statement of the body.
    fn while_(&mut self, a: &mut Pools, condition: Self::E, body: Self::L, label: Option<StrId>) -> Self::S;
    /// `for (let var = init; var <direction> end; ...) { body }`. Binds the
    /// variable. One step per statement of the body.
    fn for_range(&mut self, a: &mut Pools, var: VarId, range: Range<Self::E>, body: Self::L, label: Option<StrId>) -> Self::S;
    /// `for (const var of iterable) { body }`; `awaited` makes it `for
    /// await`. Binds the variable. One step per statement of the body.
    fn for_of(
        &mut self,
        a: &mut Pools,
        var: VarId,
        iterable: Self::E,
        body: Self::L,
        label: Option<StrId>,
        awaited: bool,
    ) -> Self::S;
    /// `switch (scrutinee) { ...actions }` as given (not J-S4): `actions`
    /// holds one statement per clause of `header`, the default last, each
    /// a block ([`JsStmt::block_of`]: a debug build of rows checks it, and
    /// [`JsStmt::body`] takes the list of each); `string` says the keys
    /// are strings. One step per action.
    fn switch(&mut self, a: &mut Pools, scrutinee: Self::E, actions: Self::L, header: SwitchId, string: bool) -> Self::S;
    /// `try { body } catch (exception) { handler } finally { finaliser }`:
    /// a handler with its exception variable, a finaliser, or both.
    /// Panics without either. One step per statement of the lists.
    fn try_(&mut self, a: &mut Pools, body: Self::L, handler: Option<(VarId, Self::L)>, finaliser: Option<Self::L>) -> Self::S;
    /// The function literal of `header` with `body`. Strictly pure
    /// whatever its body is (a literal runs nothing). One step per
    /// statement of the body: the list is adopted, not copied.
    fn function(&mut self, a: &mut Pools, header: FuncId, body: Self::L) -> Self::E;

    // ---- What later slices add (each body is its slice's) ----

    /// Give the statement the source location `loc`; a comment it has is
    /// kept. O(1). (T6m: `prim.rs`, the statement of a `debugger` and of a
    /// raise; T6o: `location.rs`, the first statement of a switch run.)
    fn locate_stmt(&mut self, a: &mut Pools, s: &mut Self::S, loc: LamLoc);
    /// The value of an `Exp`, a `Return` or a `Throw`, taken out; the
    /// statement is released. One step. Panics on any other statement.
    /// (T6n: `cond.rs`, a lone expression statement that becomes the value,
    /// and the fold of `e1; e2; return v` into a comma.)
    fn take_value(&mut self, a: &mut Pools, s: Self::S) -> Self::E;
    /// The statements of a block statement, given to `sink` in order, each
    /// moved once; the block is released. One step and one per statement.
    /// Panics on a statement that is not a `Block`. (T6n: `cond.rs`,
    /// `unnest`; T6o: `untagged.rs`, a cached run that is staged.)
    fn unblock(&mut self, a: &mut Pools, s: Self::S, sink: impl FnMut(Self::S));
    /// Whether the statement is a block (explicit or not) without a
    /// statement. O(1). (T6n: `cond.rs`, an empty block placed in a slot
    /// is noted for the `if` above it; T6o: the empty action of a switch.)
    fn is_empty_block(&self, a: &Pools, s: &Self::S) -> bool;
    /// The variable a `Declare` or a `Rest` binds; `None` for any other
    /// statement. O(1). (T6q: `export.rs`, the rows of the top level.)
    fn declared(&self, a: &Pools, s: &Self::S) -> Option<VarId>;
    /// The ids of the statements of a block, given to `sink` in order; the
    /// statements stay in the block. O(statements); counts no step (a
    /// reader). Panics on a statement that is not a `Block`. Compiled for
    /// tests since T6x-e3: `export.rs::build_rows` reads a block with
    /// [`JsStmt::block_len`] and [`JsStmt::with_block_stmt`].
    #[cfg(test)]
    fn block_ids(&self, a: &Pools, s: &Self::S, sink: impl FnMut(u32));
    /// The number of statements of the block statement `block`, one that
    /// [`JsStmt::take_block_stmt`] took out counted: the bound of the
    /// indexes the three functions below take. O(1); counts no step (a
    /// reader). Panics on a statement that is not a `Block`. (THREE_TREES
    /// 11.4, "T6x-e and T6x-f: the fold reads where its rows are",
    /// decision 3: `export.rs::build_rows`.)
    fn block_len(&self, a: &Pools, block: &Self::S) -> u32;
    /// Statement `index` of the block statement `block`, read where it is:
    /// `read` is given it by reference, as [`JsStmt::with_stmt_at`] gives a
    /// statement of a list in flight, and what it returns is returned. A
    /// block the statement stack holds is not a list in flight: its
    /// statements are its own and stay in it. The caller holds `block`;
    /// the block owns the statement. A reference into the statement
    /// ([`JsStmt::value_of`]) does not outlive `read`.
    ///
    /// O(1) and whatever `read` costs: the statement is found by its
    /// position, and no other statement of the block is read. Counts no
    /// step; allocates nothing. Panics on a statement that is not a
    /// `Block`, when `index` is not below [`JsStmt::block_len`], and on a
    /// statement that was taken out. (Decision 3: `export.rs`, every read
    /// of a row that stands in a block of the top level.)
    fn with_block_stmt<R>(&self, a: &Pools, block: &Self::S, index: u32, read: impl FnOnce(&Self::S) -> R) -> R;
    /// Statement `index` of the block statement `block`, lent to `edit`
    /// with the implementation and the pools, so that `edit` may call a
    /// function that takes them mutably (a copy of its value, a reader
    /// that counts steps, [`JsStmt::substitute`], this function again for
    /// a block inside the block); what `edit` returns is returned. `edit`
    /// may not put another statement in its place. The caller holds
    /// `block`; the block owns the statement.
    ///
    /// O(1) and whatever `edit` costs; counts no step; allocates nothing.
    /// Panics as [`JsStmt::with_block_stmt`] does. (Decision 3:
    /// `export.rs`, a row nested in a block when `JsStmt::effect_free`, a
    /// copy or a substitution reads it.)
    fn lend_block_stmt<R>(
        &mut self,
        a: &mut Pools,
        block: &mut Self::S,
        index: u32,
        edit: impl FnOnce(&mut Self, &mut Pools, &mut Self::S) -> R,
    ) -> R;
    /// Statement `index` of the block statement `block` moved out, to the
    /// caller, who owns it from here. The block keeps a hole at `index`:
    /// the indexes of the statements after it do not change. A block with
    /// a hole is given to nothing but this function, the two readers
    /// above for its other statements, [`JsStmt::block_len`] and
    /// [`JsStmt::release_stmt`], which releases what the block still
    /// holds: it is never given to a list or a constructor, so a hole is
    /// never printed. One step (it takes a node apart); O(1). On rows the
    /// statement is detached and its entry stays in the block's list; an
    /// implementation that owns its nodes leaves an empty statement in the
    /// slot, which costs one node of its arena for each statement taken.
    /// Panics on a statement that is not a `Block`, when `index` is not
    /// below [`JsStmt::block_len`], and on a hole. (Decision 3:
    /// `export.rs::coerced_list`, the statements of a block it dissolves
    /// and a removed row of one.)
    fn take_block_stmt(&mut self, a: &mut Pools, block: &mut Self::S, index: u32) -> Self::S;
    /// Replace references to the variable `var` inside the statement `s`,
    /// which the caller holds, each by what `make` gives: at most `uses`
    /// of them, and the walk stops at the last. Returns the number
    /// replaced. A reference is a `Var` node of exactly `var` (a copy of
    /// the variable is another variable); what replaces it is not entered.
    /// `make` is called once per reference replaced, with the
    /// implementation and the pools, and gives a detached expression,
    /// which is consumed. The statement stays where it is and keeps its
    /// id. The facts of the nodes above a replaced reference are those of
    /// the implementation's own replacement (on rows `Bir::replace`); the
    /// caller replaces a strictly pure reference by a strictly pure
    /// expression. The caller substitutes only a variable that is never
    /// assigned (the export fold moves no declaration of
    /// `LetKind::Variable`): what an implementation does with a
    /// reference that is the target of an assignment is not specified
    /// (rows replace it as any other `Var`; the builder passes it), and
    /// a caller that knows how many references the statement holds
    /// checks the number returned against it.
    ///
    /// One step per node of the statement the walk reads, until the last
    /// reference replaced: O(nodes of the statement) for one call. A
    /// caller that substitutes k variables in one statement of n nodes
    /// pays k times n. Allocates nothing once the implementation's work
    /// stack has the statement's width and depth. (Decision 6:
    /// `export.rs::substitute_after`, for each later row that holds a use
    /// of a moved variable.)
    fn substitute(
        &mut self,
        a: &mut Pools,
        s: &mut Self::S,
        var: VarId,
        uses: u32,
        make: impl FnMut(&mut Self, &mut Pools) -> Self::E,
    ) -> u32;
    /// The variable the declaration whose statement has the id `id` binds
    /// its own to: the variable of its initialiser when that is a
    /// reference, `None` for a declaration without one or with any other
    /// initialiser and for a statement that is no `Declare`. `id` is a key
    /// (a variable's binder, `JsStmt::stmt_id`): the fact is the
    /// implementation's, kept where the declaration is made, and the node
    /// is not handed out. O(1) on rows; on an implementation that owns its
    /// nodes a search among the declarations whose initialiser is a
    /// reference, O(log of their number). Counts no step. (Decision 7:
    /// `export.rs::alias_of`, a variable no row declares.)
    fn alias_at(&self, a: &Pools, id: u32) -> Option<VarId>;
    /// The variable the statement binds: that of a `Declare` or a `Rest`,
    /// the variable of a range loop (with or without a first value: the
    /// loop names it) and of a loop over an iterable, the exception of a
    /// `Try` that has a handler. `None` for every other statement, a range
    /// loop over an existing variable too (it binds nothing). O(1): on
    /// rows one read of the row; on an implementation that owns its nodes
    /// the statement's row of facts (`emit::row::Row::payload`), no node.
    /// Counts no step. (THREE_TREES 11.4, "T6r: the naming replay behind
    /// the interface", decision 7: `names.rs`, `Replay::statement`, the
    /// binder a statement names before its literals and lists, and the
    /// catch variable `Replay::child` names between the body and the
    /// handler of a `try`.)
    fn binder(&self, a: &Pools, s: &Self::S) -> Option<VarId>;
    /// The status a `Declare` or a `Rest` carries: its `UsedStats` as a
    /// number (`js_ir::op::UsedStats`), which says whether the printer
    /// omits the declaration, writes its value alone or writes it with its
    /// binder. It is not part of [`JsStmt::stmt_aux`], which gives the
    /// `LetKind` alone. O(1): on rows the bits of the row's `aux` above
    /// the kind; on an implementation that owns its nodes the same bits of
    /// the statement's row of facts. Counts no step. Panics on a statement
    /// that is neither. (THREE_TREES 11.4, "T6r: the naming replay behind
    /// the interface", decision 7: `names.rs`, `Replay::declaration`.)
    fn status(&self, a: &Pools, s: &Self::S) -> u8;
    /// Of a range loop: the variable it runs over and the kind of its
    /// bound. The variable is the loop's own ([`JsStmt::binder`]) for a
    /// `ForRange`; for a `ForRangeExisting` it is the variable of its
    /// target when that is a reference, `None` otherwise. `None` for a
    /// statement that is no range loop. The bound is not handed out: the
    /// caller asks only whether it is a number or a reference. O(1): on
    /// rows the row and the operation of its bound; on an implementation
    /// that owns its nodes the statement's row of facts, which holds
    /// both. Counts no step. (THREE_TREES 11.4, "T6r: the naming replay
    /// behind the interface", decision 7: `names.rs`, `Replay::finish`,
    /// the cached bound of a range loop.)
    fn range_of(&self, a: &Pools, s: &Self::S) -> Option<(Option<VarId>, Kind)>;
    /// The number of statement lists the statement holds, in print order:
    /// one for a `Block` (its statements), a `While` and each loop (the
    /// body); one or two for an `If` (the then-list, and the else-list
    /// when it has one); two or three for a `Try` (the body, the handler
    /// when it has one, the finaliser when it has one); one per action for
    /// a `Switch`, the default last. Zero for every other statement. They
    /// are the indexes [`JsStmt::body`] and [`JsStmt::set_body`] take.
    /// O(1): one read of the statement; counts no step. (THREE_TREES 11.4,
    /// "T6r: the naming replay behind the interface", decision 7 and the
    /// cut's row of T6r-c: `names.rs`, `Replay::child`, which reads the
    /// lists of a statement by their index in the J row today.)
    fn bodies(&self, a: &Pools, s: &Self::S) -> u32;
    /// List `index` of the statement `s` ([`JsStmt::bodies`]), taken out
    /// of it as a list in flight: the caller takes its statements
    /// ([`JsStmt::take_at`]), makes a list of them again ([`JsStmt::list`])
    /// and puts that back with [`JsStmt::set_body`]. Until then `s` is
    /// given to no other function than [`JsStmt::body`] and
    /// [`JsStmt::set_body`] for its lists and the readers of a statement
    /// in hand. `s` stays the caller's and keeps its id.
    ///
    /// One step. On rows O(1): the pool list of the block that is the
    /// list, and the statements stay the block's (rows take nothing
    /// apart). On an implementation that owns its nodes one move per
    /// statement of the list while it keeps a compound statement as a
    /// node (the statements go from the node to the lists in flight), and
    /// one step per statement; O(1) once it keeps the lists of a compound
    /// statement as lists until its print form is written (T6v decides,
    /// as decision 2 does for a function literal). Allocates nothing once
    /// the implementation's list storage has its capacity. Panics when
    /// `index` is not below [`JsStmt::bodies`], and on rows on an action
    /// of a `Switch` that is no block (the lowering makes none).
    /// (THREE_TREES 11.4, "T6r: the naming replay behind the interface",
    /// the cut's row of T6r-c: `names.rs`, `Replay::child`, and decision
    /// 8, the root block `State::finish` holds.)
    fn body(&mut self, a: &mut Pools, s: &mut Self::S, index: u32) -> Self::L;
    /// `body` becomes list `index` of the statement `s`, in place of the
    /// one [`JsStmt::body`] took: a list of the statements that call gave,
    /// each taken and listed again (on rows a statement keeps its owner
    /// while it is out, so no other statement can be put back; a debug
    /// build checks it). The list is consumed. The facts `s` has of its
    /// lists are not computed again: the caller puts back what it took.
    ///
    /// One step. On rows O(1): the block is written over the new pool
    /// list with its flags and its `aux` (an explicit block stays one); a
    /// debug build reads each statement's owner. On an implementation
    /// that owns its nodes one move and one step per statement, into the
    /// vector the statements came from: no allocation when the list is no
    /// longer than the one taken. Panics when `index` is not below
    /// [`JsStmt::bodies`]. (`names.rs`, `Replay::statements`: the rebuilt
    /// list of a frame.)
    fn set_body(&mut self, a: &mut Pools, s: &mut Self::S, index: u32, body: Self::L);
    /// The body of the function literal of `header`, taken out of it as a
    /// list in flight: the caller takes its statements, lists them again
    /// and puts the list back with [`JsStmt::set_literal_body`]. The
    /// literal is addressed by its header, a key: a literal has one header
    /// and a copy gets its own, and no index of a literal in its statement
    /// exists. The literal stays where it is, inside a statement the
    /// caller holds or in a list it walks; its node is not handed out.
    ///
    /// One step; O(1) on both implementations. On rows the literal is
    /// found in the arena's table of literals by header and its body is
    /// the pool list of its block; an implementation that owns its nodes
    /// keeps the body of a function literal as a list by header from
    /// [`JsStmt::function`] until its print form is written, in a table
    /// indexed by header. Allocates nothing. Panics when no literal of
    /// `header` is live, and where a body can be absent (the builder) when
    /// it was taken before. (THREE_TREES 11.4, "T6r: the naming replay
    /// behind the interface", decision 2: `names.rs`, `Replay::literal`,
    /// which reads the body from the `JFun` row today.)
    fn literal_body(&mut self, a: &mut Pools, header: FuncId) -> Self::L;
    /// `body` becomes the body of the function literal of `header`, in
    /// place of the one [`JsStmt::literal_body`] took: a list of the
    /// statements that call gave, as for [`JsStmt::set_body`]. The list is
    /// consumed. One step; O(1) on both implementations (on rows the
    /// literal's block is written over the new pool list, and a debug
    /// build reads each statement's owner). Panics when no literal of
    /// `header` is live, and on the builder when its body was not taken.
    /// (Decision 2: `names.rs`, `Replay::statements`, the rebuilt list of
    /// a literal's frame.)
    fn set_literal_body(&mut self, a: &mut Pools, header: FuncId, body: Self::L);
    /// The function literals and the references to JavaScript globals
    /// among the expressions of the statement `s`, in one descent: `want`
    /// is `flag::HAS_FUN`, `flag::HAS_GLOBAL` (`emit::row::flag`) or both,
    /// and `visit` is given what is wanted, in operand order (the order of
    /// print). The expressions are the statement's own: its value, its
    /// test, its scrutinee, the bounds of a range loop, the variable of a
    /// range loop over a variable declared before it (a
    /// `ForRangeExisting`, whose variable is a reference and no binder:
    /// [`JsStmt::range_of`]), the iterable of a loop. Within an
    /// expression the variable an assignment writes is a reference like
    /// any other, and both references of `x === null || x === undefined`
    /// are given, also where an implementation keeps one node for the
    /// two: the finds are the references the lowering built. The
    /// statements of its lists are not read (the caller walks
    /// them: [`JsStmt::body`]), and a function literal is given by its
    /// header and not entered (the caller walks its body:
    /// [`JsStmt::literal_body`]).
    ///
    /// For a reference to a global, `visit` returns whether it prints as
    /// `globalThis.name`, and the implementation marks the reference when
    /// it does; what `visit` returns for a function literal is not read. A
    /// reference is to a global when its variable was one where the
    /// reference was built (the arena's `VarFlags::JS_GLOBAL`; on an
    /// implementation that owns its nodes what [`Js::var`] wrote into the
    /// reference's row). `visit` is given neither the implementation nor
    /// the pools, which the descent holds: it can call no function of the
    /// interface, so it can start no walk and replace no node. Returns the
    /// number of nodes read.
    ///
    /// Cost. On an implementation that keeps `HAS_FUN` and `HAS_GLOBAL`
    /// with every node and statement: nothing is read of a statement that
    /// has none of the flags wanted; of one that has, the row of each
    /// operand of each node on the way to what is wanted, and an operand
    /// without the flag is not entered. On rows, which keep neither flag
    /// (decision 1): one read per expression node of the statement
    /// outside function literals, whatever `want` is, until the flip.
    /// Counts no step (a reader; the caller counts the number returned).
    /// The walk is the implementation's, over its own work stack, above
    /// what that stack holds: no recursion on the depth of an expression,
    /// and nothing allocated once the stack has held an expression as wide
    /// and as deep. Panics when `want` has another flag. (THREE_TREES
    /// 11.4, "T6r: the naming replay behind the interface", decisions 1
    /// and 2: `names.rs`, the literals of a statement, which
    /// `Replay::prelude` finds by climbing from each literal today (slice
    /// T6r-e), and `globals.rs`, the references `decide` finds through
    /// the sites of each global (slice T6r-f).)
    fn below(&mut self, a: &mut Pools, s: &mut Self::S, want: u16, visit: impl FnMut(Below) -> bool) -> u32;
    /// The function literal of `header`, by its id, while it is live: `None`
    /// once it was released, and for a header no literal has. The id is a key
    /// ([`Js::owner`] climbs from it). O(1); counts no step. (`shake.rs`, the
    /// debug check of its walk; `names.rs`, whether a scope is still there.)
    fn literal(&self, a: &Pools, header: FuncId) -> Option<u32>;
    /// Every reference and every function literal of the statement `s`, in its
    /// expressions and in the statements of its lists, each given to `visit`
    /// once: [`Js::references`] of a whole statement. A function literal is
    /// given by its header and not entered. The variable a statement binds is
    /// no reference. The one a range loop over an existing variable writes
    /// ([`Kind::ForRangeExisting`]) is; the one of a [`Kind::ForRange`] is not,
    /// also when a declaration before the loop holds it (`shake.rs` adds that).
    /// The order is the implementation's. Returns the nodes read, the
    /// statement counted. The walk is the implementation's, over its own work
    /// stack: no recursion, and nothing allocated once the stack has held a
    /// statement as wide and as deep. Counts no step. (`shake.rs`: what a
    /// statement that is no root refers to.)
    fn references_in(&mut self, a: &Pools, s: &Self::S, visit: impl FnMut(Found)) -> u32;
    /// What refers to an imported module in the statement `s`, in the order of
    /// print, in its lists and in the bodies of its function literals too,
    /// until `visit` returns true. Returns the nodes read. No list of `s` is
    /// taken out. The walk is the implementation's, over its own work stack: no
    /// recursion, and nothing allocated once the stack has held a statement as
    /// wide and as deep. Counts no step. (`import.rs`, `State::first_named`: of
    /// two entries of one file the one the program refers to first.)
    fn imports(&mut self, a: &Pools, s: &Self::S, visit: impl FnMut(Import) -> bool) -> u32;
    /// The program is built, `root` its root block: what the implementation
    /// keeps beside the nodes for its own edits is computed here, once a unit
    /// and before [`JsStmt::body`] of `root` is taken. On rows one step per node
    /// (`Bir::finish_bulk`); an implementation that owns its nodes keeps
    /// nothing. (`mod.rs`, `State::finish`.)
    fn complete(&mut self, a: &mut Pools, root: &Self::S);
    /// Room for [`JsStmt::below`] of any statement of the unit as it is
    /// now, so that no descent of the replay grows the walk's stack: the
    /// caller asks once a unit, before its first descent, and only when
    /// it will descend. Without it the stack grows by doubling under the
    /// widest and deepest statement, a number of allocations that rises
    /// with the unit (`unit.rs`, the allocation tests: a unit of one
    /// array of 10,000 function literals).
    ///
    /// O(1): at most one allocation, none when the stack has the
    /// capacity; counts no step. On rows one entry of the work stack per
    /// node of the arena, 4 bytes each, above what the stack holds (the
    /// expressions of a statement are at most that many); on an
    /// implementation that owns its nodes one entry per node built,
    /// kept between units. (THREE_TREES 11.4, "T6r: the naming replay
    /// behind the interface", decision 23: `names.rs`, `replay`, before
    /// the walk; the probe sized the stack of its two descents to the
    /// arena in the same place.)
    fn reserve_below(&mut self, a: &Pools);
    /// The declarations the list `list` binds once the blocks among its
    /// statements are spliced into it: each `Declare` and each `Rest` of
    /// the list and of the block statements among its statements, to any
    /// depth of blocks in blocks, given to `visit` by reference with the
    /// implementation and the pools, in the order of print. A block
    /// statement that stands in a list is printed without braces (the
    /// flatten pass splices it), so what it declares is declared in that
    /// list. The lists of any other statement are not read (an `if`, a
    /// loop, a `switch`, a `try`: each of their lists is a scope of its
    /// own, asked for where the caller enters it), and no expression is.
    /// The statements stay where they are, and a reference into one does
    /// not outlive `visit`. A statement taken out of a block is passed
    /// over. Returns the number of statements read.
    ///
    /// Cost: one read per statement of the list and of the blocks spliced
    /// into it; counts no step (a reader; the caller counts the number
    /// returned). The walk is the implementation's, over its own work
    /// stack, above what that stack holds: no recursion on the depth of
    /// blocks in blocks, and nothing allocated once the stack has the
    /// room, which [`JsStmt::reserve_below`] gives it (a list has at most
    /// as many statements as the unit has nodes). `visit` holds the
    /// implementation by shared reference: it reads, and can start no
    /// walk. (THREE_TREES 11.4, "T6r: the naming replay behind the
    /// interface", decision 29: `globals.rs`, the bindings a list brings
    /// when the replay's walk enters it (slice T6r-f); the probe read them
    /// with [`JsStmt::with_stmt_at`] and [`JsStmt::with_block_stmt`] and
    /// recursed as deep as blocks nest.)
    fn declarations(&mut self, a: &Pools, list: Self::L, visit: impl FnMut(&Self, &Pools, &Self::S)) -> u32;
    /// The statement `s`, taken out of a list in flight
    /// ([`JsStmt::take_at`]) whose statements a statement or a function
    /// literal still holds ([`JsStmt::body`], [`JsStmt::literal_body`]),
    /// becomes the caller's own: it may be taken apart
    /// ([`JsStmt::take_value`], [`JsStmt::unblock`]) or released
    /// ([`JsStmt::release_stmt`]), which a statement taken out of such a
    /// list may not be until it is owned. A statement that is the
    /// caller's already (one a constructor made, one [`JsStmt::unblock`]
    /// gave) stays as it is. An owned statement is not put back with
    /// [`JsStmt::set_body`] or [`JsStmt::set_literal_body`]: the list
    /// that holds it, or what was made of it, goes back with
    /// [`JsStmt::set_body_adopting`] or
    /// [`JsStmt::set_literal_body_adopting`]. `s` keeps its id.
    ///
    /// O(1); counts no step; allocates nothing. On rows a statement of
    /// such a list keeps its block as owner while it is out: the link is
    /// cut (`Bir::detach`, one store, and the statement's use weight is
    /// pinned). An implementation that owns its nodes moved the statement
    /// out of the list when it was taken: nothing is done. (THREE_TREES
    /// 11.4, "T6u: the seal", decision 6: `seal.rs`, a statement a flatten
    /// rule rewrites, before its value is taken or its block is spliced.)
    fn own(&mut self, a: &mut Pools, s: &mut Self::S);
    /// [`JsStmt::set_body`] for a list the caller changed: `body` becomes
    /// list `index` of the statement `s`, in place of the one
    /// [`JsStmt::body`] took, and its statements are those that call gave
    /// that the caller put back, in any number, and statements that are
    /// the caller's own (made since, owned with [`JsStmt::own`], given by
    /// [`JsStmt::unblock`]), at any place. The list is consumed. The
    /// facts `s` and the statements around it have of the list are
    /// brought up to date: on rows the effect flags of the block and of
    /// its owners while one changes; on an implementation that keeps
    /// `HAS_FUN`, `SEAL` and `HAS_GLOBAL` with a statement, those of `s`
    /// gain what the statements put back have and lose nothing (a flag
    /// says "may hold": a walk that asks finds nothing below a flag that
    /// stayed on).
    ///
    /// Precondition: the statements adopted use no variable from the
    /// other side of a function or a loop than where the use was built
    /// (a rule makes them of the parts of a statement of this list): no
    /// capture is computed. On rows the arena holds no weighted switch,
    /// which an arena the lowering writes never does, so no use is
    /// counted again (`Bir::adopt_block_list`).
    ///
    /// One step, and one per statement adopted. On rows one read per
    /// statement of the list, one store per statement adopted, and
    /// `Bir::repair` of the block: its statements' flags, then one owner
    /// at a time while a fact changes. On an implementation that owns its nodes the moves
    /// of [`JsStmt::set_body`] and one store. Allocates nothing on rows;
    /// on such an implementation the list's vector grows when the list is
    /// longer than the one taken. Panics when `index` is not below
    /// [`JsStmt::bodies`]. (THREE_TREES 11.4, "T6u: the seal", decision 7:
    /// `names.rs`, `Replay::statements` and `Replay::give`, the rebuilt
    /// list of a frame in which a flatten rule replaced a statement.)
    fn set_body_adopting(&mut self, a: &mut Pools, s: &mut Self::S, index: u32, body: Self::L);
    /// [`JsStmt::set_literal_body`] for a list the caller changed, as
    /// [`JsStmt::set_body_adopting`] is [`JsStmt::set_body`] for one:
    /// `body` becomes the body of the function literal of `header`. The
    /// list is consumed. A function literal has no fact of its body (it
    /// runs nothing, and who walks the body takes it by header), so on an
    /// implementation that owns its nodes this is
    /// [`JsStmt::set_literal_body`]; on rows the body's block adopts and
    /// is repaired as a statement's list is. One step, and one per
    /// statement adopted; the costs of [`JsStmt::set_body_adopting`].
    /// Panics when no literal of `header` is live. (Decision 7:
    /// `names.rs`, the rebuilt list of a literal's frame in which a
    /// flatten rule replaced a statement.)
    fn set_literal_body_adopting(&mut self, a: &mut Pools, header: FuncId, body: Self::L);
    /// What `read` says of the immutable block literal `var` is declared by,
    /// with its declaration's value by reference, wherever the declaration
    /// stands. `None` when `var` has no declaration any more or one of
    /// another value. `var` is a key: the declaration is not handed out. O(1)
    /// and whatever `read` costs; counts no step. An implementation that owns
    /// its nodes keeps such a literal by its variable from
    /// [`JsStmt::declare`] until its print form is written, as it keeps the
    /// body of a function literal by header. (THREE_TREES 11.4, "T4e: block
    /// projections and dead declarations": `project.rs`, the elements a read
    /// becomes, before the list of the declaration is final.)
    fn declared_block<R>(&self, a: &Pools, var: VarId, read: impl for<'r> FnOnce(&Self, &'r Pools, Self::Ref<'r>) -> R) -> Option<R>;
    /// The elements of the block literal the `Declare` `s` declares, the
    /// caller's own, for which `named` gives a variable: each is taken out,
    /// a reference to the variable stands in its place, and the variable and
    /// the element are appended to `out`, in the order of the literal.
    /// `named` is given the position of each element once. The literal and
    /// the statement keep their locations and comments. The references have
    /// none, and are recorded in the innermost open function. One step per
    /// element. Panics on any other statement. (`splice.rs`,
    /// `open_list`: the elements that are declared before their block.)
    fn name_elements(&mut self, a: &mut Pools, s: &mut Self::S, named: impl FnMut(u32) -> Option<VarId>, out: &mut Vec<(VarId, Self::E)>);
    /// Write the status of the `Declare` or the `Rest` `s`
    /// ([`JsStmt::status`]). O(1); counts no step. Panics on any other
    /// statement. (`names.rs`, `Replay::statement`: the dead marks.)
    fn set_status(&mut self, a: &mut Pools, s: &mut Self::S, status: crate::js_ir::op::UsedStats);
    /// The value of the `Declare` `s`, taken out: the statement stays and
    /// declares its variable without one. `None` when it had none. One
    /// step. Panics on any other statement. (THREE_TREES 11.4, "T4g: the
    /// splice": `splice.rs`, a dead declaration.)
    fn take_initialiser(&mut self, a: &mut Pools, s: &mut Self::S) -> Option<Self::E>;
    /// The statements of the function literal of `header` as a list in
    /// flight whose statements are the caller's own. The literal stays where
    /// it is, an empty function without parameters and with another header,
    /// to be released with what holds it; the parameters of `header` are
    /// bound nowhere, so the caller may declare them. One step and one per
    /// statement. Panics when no literal of `header` is live. (`splice.rs`,
    /// the function a tail call takes.)
    fn take_function(&mut self, a: &mut Pools, header: FuncId) -> Self::L;
    /// Replace the parameters of `substitution` in the statement's own
    /// expressions (as [`JsStmt::below`] defines them): a reference is
    /// renamed to the variable that replaces it, keeping its location, or
    /// becomes a copy of the constant. A conditional whose test that decides
    /// (`splice::truth`) becomes its branch, in which the replacement goes
    /// on, and a negation it decides a boolean literal. A function literal
    /// is not entered: the caller walks its body. No parameter of
    /// `substitution` is assigned in the statement, and none is bound below
    /// it. What stood around a replaced reference is not simplified.
    ///
    /// One step per node read: every node of the expressions outside
    /// function literals but the branches that go, and one per node
    /// released. The walk is the implementation's, over its own work stack.
    /// Allocates nothing once the stack and the node storage have their
    /// capacity. (js_pass_tailcall_inline.ml:59-118; `splice.rs`, the
    /// bodies that are spliced.)
    fn substitute_parameters(&mut self, a: &mut Pools, s: &mut Self::S, substitution: &super::splice::Substitution<Self::E>);
    /// The statement's own expressions (as [`JsStmt::below`] defines them)
    /// with `object.label` replaced by a reference to the variable `read`
    /// gives for it, wherever `object` is a variable and `read` gives one,
    /// except where the member is a block's tag (`Js::dot` with `tag`), which
    /// `read` is not asked about (OCaml has `Caml_block_tag` for it, and the
    /// pass matches `Static_index`): the target of an assignment too, whose variable is then
    /// `VarFlags::ASSIGNED`. `read` is given each such member once. The
    /// reference has no location and no comment, and stands in the function
    /// the reference to `object` was recorded in. A function literal is not
    /// entered: the caller walks its body. What stood around a replaced read
    /// is not simplified.
    ///
    /// Returns the nodes read, one step each; one step more per node
    /// released. Nothing is allocated once the implementation's stack and
    /// the node storage have their capacity. (js_pass_record_rest.ml:22-45;
    /// `rest.rs`, the reads of the fields a rest removes.)
    fn replace_members(&mut self, a: &mut Pools, s: &mut Self::S, read: impl FnMut(&mut Pools, VarId, StrId) -> Option<VarId>) -> u32;
    /// The `Return` `s`, the caller's own, as two statements: the
    /// declaration of `var` by its value and the `return` of `var`, which
    /// has the location and the comment `s` had. The reference to `var` and
    /// its binder are recorded in the innermost open function. Two steps.
    /// Panics on any other statement. (js_pass_record_rest.ml:103-118;
    /// `rest.rs`, a returned rest.)
    fn declare_returned(&mut self, a: &mut Pools, s: Self::S, kind: LetKind, var: VarId) -> (Self::S, Self::S);
    /// The `Declare` `s` of a record rest, the caller's own, as the pattern
    /// `let {label: field, ...var} = source`: a [`Kind::Rest`]. The variables
    /// of the fields are those of the rest's information
    /// (`RestField::binding`), written before this call, one for each; they
    /// and the declared variable are bound here, in the innermost open
    /// function. The statement keeps its `LetKind`, its status, its location
    /// and its comment, and the rest its own. One step and one per field.
    /// Panics on any other statement. (`rest.rs`.)
    fn rest_pattern(&mut self, a: &mut Pools, s: &mut Self::S);
    /// The information of the rest a [`Kind::Rest`] declares: its fields and
    /// their variables. O(1). Panics on any other statement. (`names.rs`:
    /// the fields are named before the variable, naming.rs `stmt`.)
    fn rest_info(&self, a: &Pools, s: &Self::S) -> crate::bir::JsId;
    /// S:1053 `js_statement_no_side_effects`: the statement runs no code
    /// that can be observed. An expression statement and a `return` are
    /// free when their value is strictly pure (B:102); a declaration that is
    /// `gone`, which prints nothing, is; a block, an `if`, a
    /// `while`, a range loop, a `switch` and a `try` when every statement
    /// and expression below them is; a `throw`, a `debugger`, a jump, any
    /// other declaration and a loop over an iterable never are. `gone` is
    /// asked for the variable of each `Declare` the read reaches
    /// (`shake.rs`: `splice::Plan::is_gone`). One step per
    /// node read; the read stops at the first effect. An implementation
    /// that keeps the fact with the statement answers in O(1). (T6q:
    /// `export.rs::has_toplevel_effect`; the review of the T6l skeleton,
    /// decisions 4 and 9.)
    fn effect_free(&mut self, a: &Pools, s: &Self::S, gone: impl Fn(&Pools, VarId) -> bool) -> bool;
    /// A copy of the statement `s` and everything below it: the binders
    /// and the static labels inside it are fresh, and `(fresh, source)` is
    /// appended to `fresh` for each binder, in the order the fresh
    /// variables were made. One step per node copied; allocates nothing
    /// once the implementation's copy storage and `fresh` have their
    /// capacity. (T6o: `untagged.rs::copy_dispatch_output`, an action of a
    /// dispatch that is emitted more than once.)
    fn copy_stmt(&mut self, a: &mut Pools, s: &Self::S, fresh: &mut Vec<(VarId, VarId)>) -> Self::S;
    /// `s` is not used: its references and sites are given back. One step
    /// per node released. (T6n: `cond.rs::release_run`, a discarded run.)
    fn release_stmt(&mut self, a: &mut Pools, s: Self::S);
    /// An `If` taken apart: its test, its then-block and its else-block if
    /// it has one, each moved out; the statement is released. One step;
    /// O(1): no statement of a block is read. Panics on a statement that
    /// is not an `If`. (T6n: `splice.rs`.)
    fn take_if(&mut self, a: &mut Pools, s: Self::S) -> (Self::E, Self::S, Option<Self::S>);

    // ---- Rules of BACKEND_LOWERING 6 ----

    /// J-S1: the statement of a value used for its effect. Its cost: one
    /// visit per comma operand dropped; counted as one step.
    fn exp_rule(&mut self, a: &mut Pools, value: Self::E) -> Self::S;
    /// J-S3: `if` with its simplifications; may return a statement that is
    /// not an `if`. Its cost: that of the rule (BACKEND_LOWERING 6);
    /// counted as one step and one per statement of both lists.
    fn if_(&mut self, a: &mut Pools, test: Self::E, yes: Self::L, no: Self::L) -> Self::S;
    /// J-S3 rules 0 to 6 over two runs the caller holds (`runs` is its
    /// statement stack), for a conditional whose kept branch stays where it
    /// was lowered: the empty blocks of both runs are dropped, a boolean
    /// test keeps one run and releases the other, a negation is stripped
    /// and the runs are swapped, two lone `return`s fold into one, a lone
    /// `return` in the else-run or a then-run that ends in a jump becomes a
    /// guard and the other run is the tail. `None` when none of these
    /// applies: `test`, `yes` and `no` are then what the rules made of
    /// them (the negations stripped, the runs swapped), for
    /// [`JsStmt::if_`] over the two runs taken as lists. Otherwise the
    /// test and the runs that are not the tail are consumed.
    ///
    /// Its cost: that of the rule; counted as one step, and what `runs`
    /// counts for the statements it releases and takes (one per node
    /// released, one per statement moved into the guard's list); a
    /// negation stripped is O(1) and counts no step. The tail is not
    /// scanned and not moved: of a run that is kept, the empty blocks it
    /// noted are dropped ([`Runs::trim`]) and at most [`Runs::last`] and
    /// [`Runs::only`] are asked. No allocation in a warm unit. (T6x-a:
    /// `cond.rs::if_in_place`, the one call of `norm::simplify_if_head`
    /// from the lowering.)
    fn if_head<R: Runs<Self>>(
        &mut self,
        a: &mut Pools,
        runs: &mut R,
        test: &mut Self::E,
        yes: &mut R::Run,
        no: &mut R::Run,
    ) -> Option<IfHead<Self::S, R::Run>>
    where
        Self: Sized;
    /// J-M14: the statement of a value used for its effect, given to
    /// `sink`; a value without effect gives none and is released. A comma is
    /// one statement, which the seal splits. Its cost: O(1) and the nodes
    /// released; counted as one step and one per statement
    /// given. No allocation in a warm unit.
    fn effect(&mut self, a: &mut Pools, value: Self::E, sink: impl FnMut(Self::S));
}

#[cfg(test)]
#[path = "js_stmt_tests.rs"]
mod tests;
