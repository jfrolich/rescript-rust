//! The splice (THREE_TREES 11.4, "T4g: the splice"): a function used once,
//! by the tail call `return f(args)`, gives its statements to the list of
//! that `return`. What the backend in use does in
//! `lambda/js_pass_tailcall_inline.rs` (js_pass_tailcall_inline.ml).
//!
//! At the end of a unit, in this order:
//!
//! - [`Record`], the rules of the seal's walk: the flatten rules, and what
//!   they leave is recorded in a [`Plan`]: the declarations with their
//!   status, the function literals that can be spliced, the tail calls;
//! - [`Plan::decide`]: which tail call takes which function, from the tables
//!   of the plan alone;
//! - [`substitute`]: the parameters of the functions that are spliced. Only
//!   the bodies of those functions are walked, each once;
//! - [`open_list`], called where the substitution and the naming replay open
//!   a list: the statements of the function take the place of the `return`,
//!   and a declaration that is gone leaves the list.
use super::js::{Js, Pools};
use super::js_stmt::JsStmt;
use super::names::ScopeId;
use super::project::{Block, Element, Projections};
use super::scope::{Decision, Scope, VarFacts};
use super::seal::{self, Sealed};
use super::walk::{self, Mode, Outcome, Pending, Rules, Stacks};
use crate::bir::{FuncHeader, FuncId, VarFlags, VarId};
use crate::emit::row::{Kind, flag};
use crate::js_ir::op::UsedStats;
use crate::lambda::lam_compat::LetKind;

/// No row.
const NONE: u32 = u32::MAX;

/// A declaration, or a tail call, in the order of the pass's walk. Its
/// children are the entries up to `end`. 8 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Entry {
    /// The row of `Plan::declarations`, or with `CALL` that of
    /// `Plan::calls`.
    row: u32,
    end: u32,
}
const CALL: u32 = 1 << 31;

/// A declaration of a list the walk closed. 12 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Declaration {
    var: VarId,
    /// The function literal of its value when that can be spliced; with
    /// `Fate::Block` its row of `Projections::blocks`.
    callee: u32,
    fate: Fate,
    /// Dead, and left as it is by the tail-call pass, which did not come to it
    /// or came to it before it was dead: it stands in an argument of a spliced
    /// call, in the value of a dead declaration, or is a function called above
    /// it or in itself. The next pass takes it out (js_pass_flatten_and_mark_dead.ml:178-191):
    /// that one keeps the location of the declaration, and does not map the
    /// value of one with an effect, so the reads and the blocks in it stay
    /// (`project.rs`).
    left: bool,
}

/// What a declaration becomes in its list.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Fate {
    /// It stays.
    Live,
    /// It stays, and elements of its block literal are declared before it
    /// (js_pass_flatten_and_mark_dead.ml:216-268). Live once they are.
    Block,
    /// Dead with an effect: its value as a new statement, without the
    /// location of the declaration and without a trivial side of a sequence
    /// (`DeadNonPure`, `S.exp` in js_pass_tailcall_inline.ml:190-192). With
    /// `Declaration::left` both stay.
    Effect,
    /// Dead: an empty block. The printer writes nothing for it, but a
    /// function body that holds one keeps its braces
    /// (js_pass_flatten_and_mark_dead.ml:183-189, js_dump.ml:473).
    Hole,
}

/// A function literal that is no method, not `async` and without a
/// directive (`inline_function_decl_from_variable`), as the value of a
/// `let` or as what a tail call calls. 32 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Callee {
    header: FuncId,
    /// Its declaration; `NONE` for one called in place.
    declaration: u32,
    /// The callee whose literal it stands in.
    around: u32,
    /// The entries of its body.
    entries: (u32, u32),
    /// The function literals below it.
    literals: u32,
    /// The tail call it is spliced at.
    call: u32,
    /// Its statements are in the list of that call.
    placed: bool,
}

/// A `return f(args)` where the pass can splice: the last statement of its
/// list. 24 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Call {
    /// The callee called in place, or with `NAMED` the variable called.
    callee: u32,
    /// The id of the reference called ([`Js::id`]); `NONE` for a callee
    /// called in place.
    reference: u32,
    /// Its arguments in `Plan::arguments`: the last one's end, and how
    /// many. `NONE` arguments: not the last statement of its list.
    arguments_end: u32,
    arguments: u32,
    /// The callee whose literal it stands in.
    around: u32,
    /// The scope row of the function it stands in.
    row: u32,
}
const NAMED: u32 = 1 << 31;

/// What a parameter is replaced by. 12 bytes on rows.
#[derive(Debug, PartialEq, Eq)]
pub enum Argument<E> {
    /// A variable that cannot change (`var_may_change`), and the id of the
    /// argument that names it ([`Js::id`]).
    Var(VarId, u32),
    /// A copy of a constant as cheap as a variable
    /// (`is_substitutable_constant`).
    Constant(E),
    /// Bound to the parameter by a declaration.
    Bound,
}

/// Which parameters are replaced, and by what: what
/// [`JsStmt::substitute_parameters`] reads.
pub struct Substitution<E> {
    /// Per variable the row of `arguments` plus one, zero for none. Empty
    /// when no parameter is replaced.
    of_var: Vec<u32>,
    pub(crate) arguments: Vec<Argument<E>>,
}
impl<E> Substitution<E> {
    #[cfg(test)]
    pub(crate) fn for_test(variables: usize, replaced: Vec<(VarId, Argument<E>)>) -> Self {
        let mut of_var = vec![0; variables];
        for (row, (var, _)) in replaced.iter().enumerate() {
            of_var[var.index()] = index(row + 1);
        }
        Self { of_var, arguments: replaced.into_iter().map(|(_, argument)| argument).collect() }
    }
    /// What replaces `var`. O(1).
    pub fn of(&self, var: VarId) -> Option<&Argument<E>> {
        match self.of_var.get(var.index()) {
            Some(&row) if row != 0 => Some(&self.arguments[row as usize - 1]),
            _ => None,
        }
    }
}

/// What waits for the next visit of the body it stands in: the entries of
/// the arguments of a spliced call, or a callee that is not spliced and has
/// something waiting. 12 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Wait {
    Entries(u32, u32),
    Inside(u32),
}

/// The step of [`Plan::decide`]'s visit. 16 bytes.
#[derive(Clone, Copy, Debug)]
enum Task {
    /// The entries `[at, end)`, which stand in the body of `body`, from the
    /// last to the first.
    Visit { at: u32, end: u32, body: u32 },
    /// The entry `at` and what is below it.
    Entry { at: u32, body: u32 },
    /// What waits from `first` on, now in the body of `body`.
    Waiting { first: u32, body: u32 },
    /// The visit of the declaration of `callee`, in the body of `body`.
    Close { callee: u32, body: u32 },
}

/// The state of a callee in [`Plan::decide`]. 12 bytes.
#[derive(Clone, Copy, Debug)]
struct Visit {
    /// What waits in it, first and last link of `Plan::waiting`.
    first: u32,
    last: u32,
    visited: bool,
    open: bool,
}

/// What the splice did in one unit. Check mode reports it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::Serialize)]
pub(crate) struct Spliced {
    /// Tail calls that took the statements of a function.
    pub spliced: usize,
    /// Entries visited and links read by the decision, one step each.
    pub splice_steps: usize,
    /// Statements the substitution was offered, one step each.
    pub splice_statements: usize,
    /// Nodes the substitution's walk read to find function literals. One
    /// step each.
    pub splice_descended: usize,
}

/// The tables of one unit, reused by the next.
pub(crate) struct Plan<B: JsStmt> {
    entries: Vec<Entry>,
    declarations: Vec<Declaration>,
    callees: Vec<Callee>,
    calls: Vec<Call>,
    /// The arguments of the recorded calls. When the parameters are
    /// replaced, those of the calls that are spliced.
    pub(crate) substitution: Substitution<B::E>,
    /// The callee spliced at a call, by its header, plus one. Dense by
    /// FuncId; empty when nothing is spliced.
    of_header: Vec<u32>,
    /// The statements of a spliced function whose declaration left its list
    /// before its call was reached, by callee.
    parked: Vec<Option<B::L>>,
    /// The values of the dead declarations, released when every status was
    /// read.
    dead: Vec<B::E>,
    visits: Vec<Visit>,
    waiting: Vec<(Wait, u32)>,
    tasks: Vec<Task>,
    /// The callees whose only call stands in themselves, or in others that are
    /// taken into them: dead ([`Plan::visit`]).
    unreached: Vec<u32>,
    /// Uses built, by origin, for a unit with copies.
    totals: Vec<u32>,
    /// A variable of the unit prints as another.
    copied: bool,
    /// The variables of the unit when it was sealed.
    pub(super) variables: u32,
    /// The declarations of a block literal, and what their reads become.
    pub(super) projections: Projections,
    /// The elements taken out of one block literal.
    named: Vec<(VarId, B::E)>,
    /// The statements of a list being rebuilt.
    list: Vec<B::S>,
    /// The entry of each statement entered and not left, `NONE` for one
    /// without.
    entered: smallvec::SmallVec<[u32; 16]>,
    /// The callee and the scope row of each literal the walk is in.
    literals: smallvec::SmallVec<[(u32, u32); 8]>,
    /// The tail call entered last in each open list, `NONE` when its last
    /// statement is none.
    lists: smallvec::SmallVec<[u32; 16]>,
    /// The literals the walk went into.
    entered_literals: u32,
    /// [`Rules::literals`] of the substitution: what [`open_list`] put in
    /// place and took away since the walk asked.
    moved_literals: isize,
    /// A list of the unit changes.
    changes: bool,
    /// The statements that [`open_list`] made of the values the next pass does
    /// not map (`Declaration::left`), by id.
    pub(super) unmapped: Vec<u32>,
    pub(crate) done: Spliced,
}
impl<B: JsStmt> Default for Plan<B> {
    /// Empty tables. Cost: O(1), no allocation.
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            declarations: Vec::new(),
            callees: Vec::new(),
            calls: Vec::new(),
            substitution: Substitution { of_var: Vec::new(), arguments: Vec::new() },
            of_header: Vec::new(),
            parked: Vec::new(),
            dead: Vec::new(),
            visits: Vec::new(),
            waiting: Vec::new(),
            tasks: Vec::new(),
            unreached: Vec::new(),
            totals: Vec::new(),
            copied: false,
            variables: 0,
            projections: Projections::default(),
            named: Vec::new(),
            list: Vec::new(),
            entered: Default::default(),
            literals: Default::default(),
            lists: Default::default(),
            entered_literals: 0,
            moved_literals: 0,
            changes: false,
            unmapped: Vec::new(),
            done: Spliced::default(),
        }
    }
}

/// The rules of the seal's walk: F1 to F8 (`seal::step`), and the record of
/// what they leave.
pub(crate) struct Record<'a, B: JsStmt> {
    plan: &'a mut Plan<B>,
    sealed: &'a mut Sealed,
}

impl<B: JsStmt> Record<'_, B> {
    /// The callee whose literal the walk is in.
    /// Cost: O(1).
    fn around(&self) -> u32 {
        self.plan.literals.last().map_or(NONE, |&(callee, _)| callee)
    }

    /// A row for the function literal `header`, whose entries start here.
    /// Cost: O(1), one push.
    fn callee(&mut self, header: FuncId, declaration: u32, start: u32) -> u32 {
        let around = self.around();
        self.plan.callees.push(Callee { header, declaration, around, entries: (start, start), literals: 0, call: NONE, placed: false });
        index(self.plan.callees.len() - 1)
    }
}

impl<B: JsStmt> Rules<B> for Record<'_, B> {
    /// Cost: O(1), one push.
    fn open(&mut self, _: &mut B, _: &mut Pools, list: B::L) -> (B::L, bool) {
        self.plan.lists.push(NONE);
        (list, false)
    }

    /// Cost: that of `seal::step`.
    fn step(&mut self, js: &mut B, a: &mut Pools, statement: B::S, mode: Mode, pending: &mut Vec<Pending<B::S>>) -> Outcome<B::S> {
        seal::step(js, a, statement, mode, pending, self.sealed)
    }

    /// The statements of a group are expression statements: it declares
    /// nothing and ends in no `return`. Cost: O(1).
    fn group(&mut self) {
        self.sealed.seal_groups += 1;
    }

    /// One entry for a declaration and for a `return` of a call. Cost: O(1),
    /// the readers of the statement and of its value, two pushes.
    fn enter(&mut self, js: &mut B, a: &mut Pools, statement: &B::S) {
        let start = index(self.plan.entries.len());
        let mut tail = NONE;
        let mut row = NONE;
        match js.stmt_kind(a, statement) {
            Kind::Declare => {
                let var = js.declared(a, statement).expect("a declaration declares");
                let declaration = index(self.plan.declarations.len());
                let kind = u16::from(js.stmt_aux(a, statement));
                let lexical = kind != LetKind::Variable as u16;
                let header = js.value_of(a, statement).and_then(|value| can_splice(js, a, value)).filter(|_| lexical);
                let callee = header.map_or(NONE, |header| self.callee(header, declaration, start + 1));
                self.plan.declarations.push(Declaration { var, callee, fate: Fate::Live, left: false });
                a.js_scope.as_mut().expect("lowering scope").facts[var.index()].declaration = declaration;
                row = declaration;
            }
            Kind::Return => {
                let value = js.value_of(a, statement).expect("a returned value");
                if js.kind(a, value) == Kind::Call {
                    let callee = js.operand(a, value, 0);
                    let reference = js.id(a, callee);
                    let callee = match js.kind(a, callee) {
                        Kind::Var => js.var_of(a, callee).map(|var| NAMED | var.0),
                        Kind::Fun => can_splice(js, a, callee).map(|header| self.callee(header, NONE, start + 1)),
                        _ => None,
                    };
                    if let Some(callee) = callee {
                        let row_of = self.plan.literals.last().map_or(ScopeId::PROGRAM.0, |&(_, row)| row);
                        tail = index(self.plan.calls.len());
                        self.plan.calls.push(Call { callee, reference, arguments_end: 0, arguments: NONE, around: self.around(), row: row_of });
                        row = CALL | tail;
                    }
                }
            }
            _ => {}
        }
        if row != NONE {
            self.plan.entries.push(Entry { row, end: start + 1 });
        }
        self.plan.entered.push(if row == NONE { NONE } else { start });
        *self.plan.lists.last_mut().expect("an open list") = tail;
    }

    /// Cost: O(1), one write.
    fn leave(&mut self) {
        let entry = self.plan.entered.pop().expect("a statement entered");
        if entry != NONE {
            self.plan.entries[entry as usize].end = index(self.plan.entries.len());
        }
    }

    /// Cost: O(1), one push.
    fn enter_literal(&mut self, a: &Pools, header: FuncId) {
        // The literal is a callee when it is the value of the declaration
        // or the function of the call entered last: the last row made, as
        // nothing was entered since.
        let callee = match self.plan.callees.last() {
            Some(last) if last.header == header => index(self.plan.callees.len() - 1),
            _ => self.around(),
        };
        self.plan.entered_literals += 1;
        if callee != self.around() {
            self.plan.callees[callee as usize].literals = self.plan.entered_literals;
        }
        let log = &a.js_scope.as_ref().expect("lowering scope").names;
        self.plan.literals.push((callee, log.scope(header).expect("a function literal has a scope row").0));
    }

    /// Cost: O(1), one write.
    fn leave_literal(&mut self) {
        let (callee, _) = self.plan.literals.pop().expect("a literal entered");
        if callee != self.around() {
            let row = &mut self.plan.callees[callee as usize];
            row.entries.1 = index(self.plan.entries.len());
            row.literals = self.plan.entered_literals - row.literals;
        }
    }

    /// The list is final, and so is the count of each variable it declares:
    /// every use stands in the list or below it. The status of each
    /// declaration, the value of a dead one taken out, and the arguments of
    /// the tail call that ends the list. Cost: one step per statement and
    /// per argument.
    fn close(&mut self, js: &mut B, a: &mut Pools, statements: &mut [B::S]) -> bool {
        let mut changed = false;
        let call = self.plan.lists.pop().expect("an open list");
        a.js_scope.as_mut().expect("lowering scope").close_steps += statements.len();
        for statement in statements.iter_mut() {
            if js.stmt_kind(a, statement) != Kind::Declare {
                continue;
            }
            let var = js.declared(a, statement).expect("a declaration declares");
            let pure = js.value_of(a, statement).is_some_and(|value| js.has(a, value, flag::STRICT));
            let valued = js.value_of(a, statement).is_some();
            let scope = a.js_scope.as_mut().expect("lowering scope");
            let built = scope.uses[var.index()].remaining;
            let exported = scope.facts[a.vars.j_origin[var.index()].index()].state & VarFacts::EXPORTED != 0;
            let status = if exported {
                UsedStats::Exported
            } else if built == 0 {
                if pure { UsedStats::DeadPure } else { UsedStats::DeadNonPure }
            } else if built == 1 && pure {
                UsedStats::OncePure
            } else {
                UsedStats::Used
            };
            scope.decisions.push(Decision::new(var, status, false, built));
            let fate = match status {
                UsedStats::DeadPure => Fate::Hole,
                // A declaration without a value prints nothing.
                UsedStats::DeadNonPure if !valued => Fate::Hole,
                UsedStats::DeadNonPure => Fate::Effect,
                _ => Fate::Live,
            };
            let declaration = scope.facts[var.index()].declaration;
            let row = &mut self.plan.declarations[declaration as usize];
            (row.fate, row.left) = (fate, fate != Fate::Live);
            // An immutable block literal (`aux` 0): its reads can become its
            // elements (`project.rs`).
            let kind = js.stmt_aux(a, statement);
            if fate == Fate::Live
                && kind != LetKind::Variable as u8
                && js.value_of(a, statement).is_some_and(|value| js.kind(a, value) == Kind::BlockLit && js.aux(a, value) == 0)
            {
                self.plan.projections.blocks.push(Block { var, first: 0, len: 0, own: 0 });
            }
            if fate == Fate::Hole && valued {
                js.own(a, statement);
                self.plan.dead.extend(js.take_initialiser(a, statement));
                changed = true;
            }
        }
        if call != NONE {
            self.arguments(js, a, call, statements.last().expect("the tail call"));
        }
        changed
    }
}

impl<B: JsStmt> Record<'_, B> {
    /// Record the arguments of the tail call `call`, the statement
    /// `statement`: what each is, a constant as a copy. Nothing for a call
    /// of a parameter or of a JavaScript global, which no declaration in
    /// the unit binds. One step per argument.
    fn arguments(&mut self, js: &mut B, a: &mut Pools, call: u32, statement: &B::S) {
        let callee = self.plan.calls[call as usize].callee;
        if callee & NAMED != 0 {
            let var = VarId(callee & !NAMED);
            let scope = a.js_scope.as_ref().expect("lowering scope");
            if scope.names.home(var) == ScopeId::NONE || a.vars.flags(var).contains(VarFlags::PARAM) {
                return;
            }
        }
        let count = {
            let value = js.value_of(a, statement).expect("a returned call");
            js.arity(a, value) - 1
        };
        a.js_scope.as_mut().expect("lowering scope").close_steps += count as usize;
        for at in 0..count {
            let value = js.value_of(a, statement).expect("a returned call");
            let argument = js.operand(a, value, at + 1);
            let argument = match js.kind(a, argument) {
                Kind::Var => {
                    let var = js.var_of(a, argument).expect("a reference");
                    let flags = a.vars.flags(var);
                    if flags.contains(VarFlags::ASSIGNED) || flags.contains(VarFlags::JS_GLOBAL) {
                        Argument::Bound
                    } else {
                        Argument::Var(var, js.id(a, argument))
                    }
                }
                Kind::Number | Kind::Bool | Kind::Undefined | Kind::Null => {
                    let value = js.value_of(a, statement).expect("a returned call");
                    Argument::Constant(js.copy_operand(a, value, at + 1))
                }
                _ => Argument::Bound,
            };
            self.plan.substitution.arguments.push(argument);
        }
        let end = index(self.plan.substitution.arguments.len());
        let row = &mut self.plan.calls[call as usize];
        (row.arguments_end, row.arguments) = (end, count);
    }
}

/// The header of a function literal the pass can inline
/// (`inline_function_decl_from_variable`): no method, not `async`, no
/// directive. O(1).
fn can_splice<B: Js>(js: &B, a: &Pools, value: B::Ref<'_>) -> Option<FuncId> {
    let header = js.function_of(a, value)?;
    let attributes = a.function_attributes(header);
    (a.function(header).flags & FuncHeader::METHOD == 0 && !attributes.async_ && attributes.directive.is_none()).then_some(header)
}

/// The live function literals of the unit. Cost: one read per header.
pub(super) fn live_literals<B: JsStmt>(js: &B, a: &Pools) -> usize {
    (0..a.vars.funcs.len()).filter(|&header| js.literal(a, crate::bir::FuncId(index(header))).is_some()).count()
}

/// Seal the unit whose root block is `root`, and record what is left in
/// `plan`. Cost: `walk::run` with one record per statement; then one read
/// per variable, and one release per value of a dead declaration.
pub(crate) fn seal<B: JsStmt>(
    js: &mut B,
    a: &mut Pools,
    root: &mut B::S,
    plan: &mut Plan<B>,
    sealed: &mut Sealed,
    stacks: (&mut Stacks<B>, &mut Vec<B::S>),
) {
    *sealed = Sealed::default();
    plan.entries.clear();
    plan.declarations.clear();
    plan.callees.clear();
    plan.calls.clear();
    plan.unreached.clear();
    plan.substitution.of_var.clear();
    plan.of_header.clear();
    plan.parked.clear();
    plan.entered.clear();
    plan.literals.clear();
    plan.lists.clear();
    plan.entered_literals = 0;
    plan.unmapped.clear();
    plan.projections.blocks.clear();
    plan.variables = index(a.vars.len());
    plan.done = Spliced::default();
    a.js_scope.as_mut().expect("lowering scope").decisions.clear();
    let live = live_literals(js, a);
    if live != 0 {
        js.reserve_below(a);
    }
    let list = js.body(a, root, 0);
    let mut rules = Record { plan: &mut *plan, sealed: &mut *sealed };
    let (list, changed) = walk::run(js, a, &mut rules, list, Mode::Seal, live, (&mut *stacks.0, stacks.1));
    sealed.seal_descended = stacks.0.descended;
    if changed {
        js.set_body_adopting(a, root, 0, list);
    } else {
        js.set_body(a, root, 0, list);
    }
    sealed.seal_dropped_literals = live - live_literals(js, a);
    let mut scope = a.js_scope.take().expect("lowering scope");
    plan.count_copies(a, &mut scope);
    a.js_scope = Some(scope);
    for value in plan.dead.drain(..) {
        js.release(a, value);
    }
}

impl<B: JsStmt> Plan<B> {
    /// A copied function literal has variables of its own that print as
    /// their origins, and the pass counts by what a variable prints as: a
    /// variable used once in each of two copies is used twice. Then the
    /// callees that are called where they are used (`Decision::INLINE`).
    /// Cost: one read per variable, two in a unit with a copy, one step per
    /// decision and per tail call.
    fn count_copies(&mut self, a: &Pools, scope: &mut Scope) {
        let origins = &a.vars.j_origin;
        self.copied = origins.iter().enumerate().any(|(var, origin)| origin.index() != var);
        if self.copied {
            self.totals.clear();
            self.totals.resize(origins.len(), 0);
            for (uses, origin) in scope.uses.iter().zip(origins) {
                self.totals[origin.index()] += uses.remaining;
            }
            for decision in &mut scope.decisions {
                if decision.status() == UsedStats::OncePure as u32 && self.totals[origins[decision.var.index()].index()] != 1 {
                    *decision = Decision::new(decision.var, UsedStats::Used, false, decision.built());
                }
            }
        }
        // `inline_decls`: used once, pure, the callee of a tail call, a
        // literal that can be spliced.
        for call in &self.calls {
            if call.callee & NAMED != 0 && call.arguments != NONE {
                scope.facts[(call.callee & !NAMED) as usize].state |= VarFacts::TAIL_CALLED;
            }
        }
        for decision in &mut scope.decisions {
            let facts = scope.facts[decision.var.index()];
            let callee = self.declarations[facts.declaration as usize].callee;
            if callee != NONE {
                if decision.status() == UsedStats::OncePure as u32 && facts.state & (VarFacts::TAIL_CALLED | VarFacts::TWICE) == VarFacts::TAIL_CALLED {
                    decision.bits |= Decision::INLINE;
                } else {
                    // Never spliced: no body of its own in the visit.
                    self.declarations[facts.declaration as usize].callee = NONE;
                }
            }
        }
        scope.close_steps += self.calls.len() + scope.decisions.len();
    }

    /// Elements of the block `row`, the value of `var`, are declared before
    /// it where its list is opened next. O(1).
    pub(super) fn names_elements(&mut self, a: &Pools, var: VarId, row: u32) {
        let declaration = a.js_scope.as_ref().expect("lowering scope").facts[var.index()].declaration;
        let declaration = &mut self.declarations[declaration as usize];
        (declaration.fate, declaration.callee) = (Fate::Block, row);
        self.changes = true;
    }

    /// The variables of the elements that are still to be declared before the
    /// declaration of `var`. Cost: O(1), one read per element of such a block.
    pub(crate) fn undeclared(&self, a: &Pools, var: VarId) -> impl Iterator<Item = VarId> + '_ {
        let declaration = a.js_scope.as_ref().expect("lowering scope").facts[var.index()].declaration;
        let elements = match self.declarations.get(declaration as usize) {
            Some(&Declaration { fate: Fate::Block, callee, .. }) => self.elements(callee),
            _ => &[],
        };
        elements.iter().filter_map(|element| match element {
            Element::Own(variable) => Some(*variable),
            _ => None,
        })
    }

    /// Whether a variable of the unit prints as another. O(1).
    pub(super) fn has_copies(&self) -> bool {
        self.copied
    }

    /// Whether the declaration of `var` leaves its list when that is opened,
    /// without an effect. O(1).
    pub(super) fn is_gone(&self, a: &Pools, var: VarId) -> bool {
        let declaration = a.js_scope.as_ref().expect("lowering scope").facts[var.index()].declaration;
        self.declarations.get(declaration as usize).is_some_and(|declaration| declaration.fate == Fate::Hole)
    }

    /// Release the statements of each spliced function that wait for the list
    /// of their call to be opened, when `gone` says that the function the call
    /// stands in, by its scope row, goes. Cost: one read per callee, `gone` per
    /// one that waits, one step per node released.
    pub(super) fn release_waiting(&mut self, js: &mut B, a: &mut Pools, mut gone: impl FnMut(&mut Pools, u32) -> bool) {
        for callee in 0..self.parked.len() {
            if self.parked[callee].is_none() {
                continue;
            }
            let row = self.calls[self.callees[callee].call as usize].row;
            if gone(a, row) {
                self.callees[callee].placed = true;
                self.release_body(js, a, callee as u32);
            }
        }
    }

    /// Release the statements of the spliced `callee`. One step per node.
    fn release_body(&mut self, js: &mut B, a: &mut Pools, callee: u32) {
        let list = self.statements(js, a, callee);
        release_list(js, a, list);
    }

    /// What the reads of the elements of the block `row` became. O(1).
    fn elements(&self, row: u32) -> &[Element] {
        let Block { first, len, .. } = self.projections.blocks[row as usize];
        &self.projections.elements[first as usize..(first + len) as usize]
    }

    /// Put the elements with a variable of their own before the declaration
    /// `statement`, the caller's own (js_pass_flatten_and_mark_dead.ml:216-268):
    /// a variable is at home where that of the block is. One step per
    /// element.
    fn declare_elements(&mut self, js: &mut B, a: &mut Pools, statement: &mut B::S, out: &mut Vec<B::S>) {
        let var = js.declared(a, statement).expect("a declaration declares");
        let scope = a.js_scope.as_ref().expect("lowering scope");
        let (row, home) = (scope.facts[var.index()].declaration as usize, scope.names.home(var));
        let mut named = std::mem::take(&mut self.named);
        let elements = self.elements(self.declarations[row].callee);
        js.name_elements(a, statement, |index| match elements[index as usize] {
            Element::Own(variable) => Some(variable),
            _ => None,
        }, &mut named);
        for (variable, element) in named.drain(..) {
            out.push(js.declare(a, LetKind::Strict, variable, Some(element)));
            // The binder was written with no function open.
            a.js_scope.as_mut().expect("lowering scope").names.set_home(variable, home);
        }
        self.named = named;
        self.declarations[row].fate = Fate::Live;
        self.declarations[row].callee = NONE;
    }

    /// Decide which tail call takes which function, and what becomes of
    /// each declaration: the pass's walk (`TailcallInlineState`) over the
    /// entries.
    ///
    /// The pass maps a list from its last statement to its first
    /// (js_pass_tailcall_inline.ml:306), so a call takes a function declared
    /// above it before the declaration is reached. The entries of one list
    /// and those of the lists in one statement are visited from the last to
    /// the first alike: the order matters only between a declaration and the
    /// statement that holds its call, and those are of one list.
    ///
    /// The pass maps a spliced body again at the call and binds the
    /// arguments as they are (js_pass_tailcall_inline.ml:262-266): a tail
    /// call inside a function that is an argument waits until a body around
    /// it is mapped again, which happens when that body was mapped before it
    /// is spliced: when its call stands above it.
    ///
    /// Cost: one step per entry and one per link of `waiting`; a link is
    /// read once, and each is made by an entry or by a visit that left
    /// something waiting. Nothing recurses and
    /// nothing is allocated once the tables have their capacity.
    pub(crate) fn decide(&mut self, a: &Pools) {
        self.changes = self.declarations.iter().any(|declaration| declaration.fate != Fate::Live);
        if self.changes || self.calls.iter().any(|call| call.arguments != NONE) {
            self.visit_all(a);
        }
        // The visit also drops functions that only call each other.
        self.changes |= self.done.spliced != 0 || !self.unreached.is_empty();
    }

    /// The visit of [`Plan::decide`]. Cost: stated there.
    fn visit_all(&mut self, a: &Pools) {
        self.waiting.clear();
        self.visits.clear();
        self.visits.extend(self.callees.iter().map(|_| Visit { first: NONE, last: NONE, visited: false, open: false }));
        self.tasks.clear();
        self.tasks.push(Task::Visit { at: 0, end: index(self.entries.len()), body: NONE });
        while let Some(task) = self.tasks.pop() {
            match task {
                Task::Visit { mut at, end, body } => {
                    while at < end {
                        self.tasks.push(Task::Entry { at, body });
                        at = self.entries[at as usize].end;
                    }
                }
                Task::Entry { at, body } => {
                    self.done.splice_steps += 1;
                    self.visit(a, at, body);
                }
                Task::Waiting { first, body } => {
                    if first != NONE {
                        self.done.splice_steps += 1;
                        let (wait, next) = self.waiting[first as usize];
                        self.tasks.push(Task::Waiting { first: next, body });
                        match wait {
                            Wait::Entries(at, end) => self.tasks.push(Task::Visit { at, end, body }),
                            Wait::Inside(callee) => {
                                if self.callees[callee as usize].call == NONE {
                                    self.again(callee, body, true);
                                    self.visits[callee as usize].open = true;
                                }
                            }
                        }
                    }
                }
                Task::Close { callee, body } => {
                    self.visits[callee as usize].open = false;
                    let row = self.callees[callee as usize];
                    let dead = self.declarations[row.declaration as usize].fate == Fate::Hole;
                    if row.call == NONE && !dead && self.visits[callee as usize].first != NONE {
                        self.wait(body, Wait::Inside(callee));
                    }
                }
            }
        }
    }

    /// The first visit of the entry `at`, in the body of `body`. Cost: O(1),
    /// two pushes at most.
    fn visit(&mut self, a: &Pools, at: u32, body: u32) {
        let Entry { row, end } = self.entries[at as usize];
        if row & CALL == 0 {
            let Declaration { callee, fate, .. } = self.declarations[row as usize];
            // A dead declaration is not mapped (js_pass_tailcall_inline.ml:188-192).
            // The entries of a callee spliced below it were visited there; the
            // value of one with an effect is a statement from now on.
            self.declarations[row as usize].left = false;
            if fate == Fate::Hole {
                return;
            }
            if fate == Fate::Effect {
                if at + 1 < end {
                    self.wait(body, Wait::Entries(at + 1, end));
                }
                return;
            }
            if callee == NONE {
                self.tasks.push(Task::Visit { at: at + 1, end, body });
                return;
            }
            let visit = &mut self.visits[callee as usize];
            (visit.visited, visit.open) = (true, true);
            self.tasks.push(Task::Close { callee, body });
            self.tasks.push(Task::Visit { at: at + 1, end, body: callee });
            return;
        }
        let call = self.calls[(row & !CALL) as usize];
        let callee = if call.arguments == NONE {
            NONE
        } else if call.callee & NAMED != 0 {
            let scope = a.js_scope.as_ref().expect("lowering scope");
            match scope.facts[(call.callee & !NAMED) as usize].declaration {
                NONE => NONE,
                declaration => self.declarations[declaration as usize].callee,
            }
        } else {
            call.callee
        };
        let taken = callee != NONE && {
            let row = self.callees[callee as usize];
            row.call == NONE && a.function(row.header).params.len() == call.arguments as usize
        };
        // The one call of a function whose body is being visited: it stands in
        // that function, or in others that are taken into it, so nothing else
        // calls it. The pass takes the function there and so marks its
        // declaration dead (js_pass_tailcall_inline.ml:262); the arguments are
        // not mapped.
        if taken && self.visits[callee as usize].open {
            let declaration = &mut self.declarations[self.callees[callee as usize].declaration as usize];
            if declaration.fate != Fate::Hole {
                (declaration.fate, declaration.left) = (Fate::Hole, true);
                self.unreached.push(callee);
            }
            return;
        }
        if !taken {
            self.tasks.push(Task::Visit { at: at + 1, end, body });
            return;
        }
        self.done.spliced += 1;
        let Callee { declaration, entries: (first, last), .. } = self.callees[callee as usize];
        self.callees[callee as usize].call = row & !CALL;
        // The arguments wait: all entries of the call but those of a
        // callee called in place, which come first.
        let arguments = if declaration == NONE { last } else { at + 1 };
        if arguments < end {
            self.wait(body, Wait::Entries(arguments, end));
        }
        if declaration == NONE {
            self.tasks.push(Task::Visit { at: first, end: last, body });
            return;
        }
        // Until its declaration is reached: one called above it was.
        let row = &mut self.declarations[declaration as usize];
        (row.fate, row.left) = (Fate::Hole, true);
        if self.visits[callee as usize].visited {
            self.again(callee, body, false);
        } else {
            self.tasks.push(Task::Visit { at: first, end: last, body });
        }
    }

    /// Visit what waits in `callee` again: in its own body, closed after it,
    /// when it is `inside` one mapped again; in that of `body` when it is
    /// spliced there. Cost: O(1), two pushes.
    fn again(&mut self, callee: u32, body: u32, inside: bool) {
        let visit = &mut self.visits[callee as usize];
        let first = std::mem::replace(&mut visit.first, NONE);
        visit.last = NONE;
        if inside {
            self.tasks.push(Task::Close { callee, body });
        }
        self.tasks.push(Task::Waiting { first, body: if inside { callee } else { body } });
    }

    /// `wait` until the next visit of the body of `body`. The program's is
    /// visited once. Cost: O(1), one push.
    fn wait(&mut self, body: u32, wait: Wait) {
        if body == NONE {
            return;
        }
        let link = index(self.waiting.len());
        self.waiting.push((wait, NONE));
        let visit = &mut self.visits[body as usize];
        match visit.last {
            NONE => visit.first = link,
            last => self.waiting[last as usize].1 = link,
        }
        self.visits[body as usize].last = link;
    }
}

/// The parameters of the functions that are spliced, after
/// [`Plan::decide`] and before the free lists are settled: each is declared
/// by its call, or replaced in the body, by a variable or by a constant.
/// The functions spliced inside the body of another are put in their place
/// ([`open_list`]) by the walk of the outermost one, so a statement of a
/// spliced body is walked once however deep the splices nest. Then what is
/// spliced nowhere, at a call that went with a branch or a dead value, is
/// released, and before all the bodies of the functions nothing calls but
/// they themselves.
///
/// Cost: one step per callee and per parameter; `walk::run` over the bodies
/// of the outermost spliced functions, with one step per node of their
/// statements (`JsStmt::substitute_parameters`). No other list is read.
pub(crate) fn substitute<B: JsStmt>(js: &mut B, a: &mut Pools, plan: &mut Plan<B>, stacks: (&mut Stacks<B>, &mut Vec<B::S>)) {
    // First, so that no call in them is reached. One that stands in another is
    // gone with it.
    for callee in std::mem::take(&mut plan.unreached) {
        let header = plan.callees[callee as usize].header;
        if js.literal(a, header).is_some() {
            let list = js.take_function(a, header);
            release_list(js, a, list);
        }
    }
    if plan.done.spliced != 0 {
        plan.bind(js, a);
        for callee in 0..plan.callees.len() {
            let Callee { header, call, literals, .. } = plan.callees[callee];
            if call == NONE || plan.outer(call) != NONE || !plan.reached(js, a, call) {
                continue;
            }
            let list = js.literal_body(a, header);
            plan.moved_literals = 0;
            let (list, changed) = walk::run(js, a, &mut Substitute { plan: &mut *plan }, list, Mode::Off, literals as usize, (&mut *stacks.0, &mut *stacks.1));
            plan.done.splice_descended += stacks.0.descended;
            if changed {
                js.set_literal_body_adopting(a, header, list);
            } else {
                js.set_literal_body(a, header, list);
            }
        }
        for callee in 0..plan.callees.len() {
            let Callee { header, call, placed, .. } = plan.callees[callee];
            if call == NONE || placed || (plan.outer(call) == NONE && plan.reached(js, a, call)) {
                continue;
            }
            plan.callees[callee].placed = true;
            if plan.parked[callee].is_some() || js.literal(a, header).is_some() {
                plan.release_body(js, a, callee as u32);
            }
        }
    }
    for argument in plan.substitution.arguments.drain(..) {
        if let Argument::Constant(value) = argument {
            js.release(a, value);
        }
    }
}

/// Release the statements of `list`. One step per node.
fn release_list<B: JsStmt>(js: &mut B, a: &mut Pools, list: B::L) {
    for at in 0..js.len(a, list) {
        let statement = js.take_at(a, list, at);
        js.release_stmt(a, statement);
    }
}

/// The rules of the substitution's walk
/// (`SubstituteInline`, js_pass_tailcall_inline.ml:62-97). An inner binder
/// is a variable of its own, never the parameter, so nothing shadows one.
struct Substitute<'a, B: JsStmt> {
    plan: &'a mut Plan<B>,
}

impl<B: JsStmt> Rules<B> for Substitute<'_, B> {
    /// Cost: that of [`open_list`].
    fn open(&mut self, js: &mut B, a: &mut Pools, list: B::L) -> (B::L, bool) {
        open_list(js, a, self.plan, list)
    }

    /// Cost: O(1).
    fn literals(&mut self) -> isize {
        std::mem::take(&mut self.plan.moved_literals)
    }

    /// The references of the statement's own expressions; an `if` whose
    /// test the substitution decided is its branch, the statement when the
    /// branch has one and a block otherwise (`S::block`). Cost: one step per
    /// node read; for such an `if` one per node released and per statement
    /// of the branch.
    fn step(&mut self, js: &mut B, a: &mut Pools, mut statement: B::S, _: Mode, pending: &mut Vec<Pending<B::S>>) -> Outcome<B::S> {
        self.plan.done.splice_statements += 1;
        // Statements left the list around it, so nothing may read that list.
        js.own(a, &mut statement);
        let truth = match js.stmt_kind(a, &statement) {
            Kind::If => js.value_of(a, &statement).and_then(|test| truth(js, a, test, &self.plan.substitution)),
            _ => None,
        };
        let Some(truth) = truth else {
            js.substitute_parameters(a, &mut statement, &self.plan.substitution);
            return Outcome::Final { statement, literals: Mode::Off, bodies: Mode::Off, written: true };
        };
        let (test, yes, no) = js.take_if(a, statement);
        js.release(a, test);
        let (kept, dropped) = if truth { (Some(yes), no) } else { (no, Some(yes)) };
        if let Some(dropped) = dropped {
            js.release_stmt(a, dropped);
        }
        let start = pending.len();
        let mut give = |statement| pending.push(Pending { statement, mode: Mode::Off, group: false });
        if let Some(mut kept) = kept {
            // The pass spliced and dropped in the branch before it decided
            // the test: the statements are counted after that.
            let list = js.body(a, &mut kept, 0);
            let (list, changed) = open_list(js, a, self.plan, list);
            if changed {
                js.set_body_adopting(a, &mut kept, 0, list);
            } else {
                js.set_body(a, &mut kept, 0, list);
            }
            js.unblock(a, kept, &mut give);
        }
        if pending.len() != start + 1 {
            let count = index(pending.len() - start);
            let list = js.list(a, count, pending.drain(start..).map(|pending| pending.statement));
            let block = js.explicit_block(a, list);
            pending.push(Pending { statement: block, mode: Mode::Off, group: false });
        }
        Outcome::Replaced
    }
}

/// The truth of a test that is a parameter replaced by a boolean or an
/// integer, or its negation (`substituted_truth`): no other constant test is
/// decided. Cost: one read per negation.
pub(crate) fn truth<'r, B: Js>(js: &B, a: &'r Pools, mut test: B::Ref<'r>, substitution: &Substitution<B::E>) -> Option<bool> {
    let mut negated = false;
    while js.kind(a, test) == Kind::Not {
        test = js.operand(a, test, 0);
        negated = !negated;
    }
    let Some(Argument::Constant(constant)) = substitution.of(js.var_of(a, test)?) else { return None };
    let constant = B::of(constant);
    Some(decided(js.kind(a, constant), js.aux(a, constant), js.int(a, constant))? != negated)
}

/// The truth of a constant: of a boolean, whose `aux` says it, and of an integer
/// `int`. O(1).
pub(super) fn decided(kind: Kind, aux: u8, int: Option<i32>) -> Option<bool> {
    match kind {
        Kind::Bool => Some(aux != 0),
        Kind::Number => int.map(|int| int != 0),
        _ => None,
    }
}

/// `list` as the splice leaves it, and whether it is another list: a
/// declaration that is gone leaves it, a dead one with an effect is its
/// value, and the statements of the function spliced at the `return` that
/// ends it take its place, after the declarations of the parameters that
/// are not replaced, and the elements [`super::project`] gave a variable are
/// declared before their block; so again while the last statement is such a `return`.
/// Called where a walk opens a list. A second call finds nothing to do.
///
/// Cost: one read per statement; for a list that changes one move per
/// statement and per argument, and one step per node released. O(1) in a
/// unit in which nothing is dead or spliced.
pub(crate) fn open_list<B: JsStmt>(js: &mut B, a: &mut Pools, plan: &mut Plan<B>, mut list: B::L) -> (B::L, bool) {
    if !plan.changes {
        return (list, false);
    }
    let count = js.len(a, list);
    let stays = (0..count).all(|at| js.kind_at(a, list, at) != Kind::Declare || js.with_stmt_at(a, list, at, |statement| plan.fate(js, a, statement)).0 == Fate::Live);
    if stays && (count == 0 || js.with_stmt_at(a, list, count - 1, |statement| plan.taken(js, a, statement)) == NONE) {
        return (list, false);
    }
    let mut out = std::mem::take(&mut plan.list);
    loop {
        let count = js.len(a, list);
        let mut next = None;
        for at in 0..count {
            let mut statement = js.take_at(a, list, at);
            let callee = if at + 1 == count { plan.taken(js, a, &statement) } else { NONE };
            if callee != NONE {
                js.own(a, &mut statement);
                next = Some(plan.place(js, a, statement, callee, &mut out));
                break;
            }
            let (fate, callee) = plan.fate(js, a, &statement);
            if fate == Fate::Live {
                out.push(statement);
                continue;
            }
            js.own(a, &mut statement);
            let left = plan.left(js, a, &statement);
            let location = if left { js.stmt_location(a, &statement) } else { None };
            if fate == Fate::Effect {
                let mut value = js.take_initialiser(a, &mut statement).expect("a value with an effect");
                js.release_stmt(a, statement);
                if !left {
                    value = seal::strip(js, a, value);
                }
                let mut value = js.exp(a, value);
                if left {
                    plan.unmapped.push(js.stmt_id(a, &value));
                }
                if let Some(location) = location {
                    js.locate_stmt(a, &mut value, location);
                }
                out.push(value);
                continue;
            }
            if fate == Fate::Block {
                plan.declare_elements(js, a, &mut statement, &mut out);
                out.push(statement);
                continue;
            }
            if callee != NONE {
                // The literal goes, and what is below it with its statements.
                plan.moved_literals -= 1 + plan.callees[callee as usize].literals as isize;
            }
            if callee != NONE && !plan.callees[callee as usize].placed && plan.parked[callee as usize].is_none() {
                let body = plan.statements(js, a, callee);
                plan.parked[callee as usize] = Some(body);
            }
            js.release_stmt(a, statement);
            if fate == Fate::Hole {
                let empty = js.list(a, 0, std::iter::empty());
                let mut empty = js.explicit_block(a, empty);
                if let Some(location) = location {
                    js.locate_stmt(a, &mut empty, location);
                }
                out.push(empty);
            }
        }
        match next {
            Some(body) => list = body,
            None => break,
        }
    }
    let list = js.list(a, index(out.len()), out.drain(..));
    plan.list = out;
    (list, true)
}

impl<B: JsStmt> Plan<B> {
    /// The innermost spliced callee whose literal the call `call` stands
    /// in, `NONE` when there is none. Shortens `Callee::around` over the
    /// callees that are not spliced, so all calls together cost one step
    /// per callee and per call.
    fn outer(&mut self, call: u32) -> u32 {
        let spliced = |plan: &Self, at: u32| at == NONE || plan.callees[at as usize].call != NONE;
        let start = self.calls[call as usize].around;
        let mut outer = start;
        while !spliced(self, outer) {
            outer = self.callees[outer as usize].around;
        }
        let mut at = start;
        while !spliced(self, at) {
            at = std::mem::replace(&mut self.callees[at as usize].around, outer);
        }
        outer
    }

    /// Whether the function `call` stands in is still there: it went with
    /// the value of a dead declaration around it. O(1).
    fn reached(&self, js: &B, a: &Pools, call: u32) -> bool {
        let scope = a.js_scope.as_ref().expect("lowering scope");
        scope.names.is_live(js, a, ScopeId(self.calls[call as usize].row))
    }

    /// What `statement` becomes, and its callee when it is the declaration
    /// of a spliced one. O(1).
    fn fate(&self, js: &B, a: &Pools, statement: &B::S) -> (Fate, u32) {
        if js.stmt_kind(a, statement) != Kind::Declare {
            return (Fate::Live, NONE);
        }
        let var = js.declared(a, statement).expect("a declaration declares");
        let declaration = a.js_scope.as_ref().expect("lowering scope").facts[var.index()].declaration;
        if declaration == NONE {
            return (Fate::Live, NONE);
        }
        let Declaration { fate, callee, .. } = self.declarations[declaration as usize];
        (fate, if fate != Fate::Block && callee != NONE && self.callees[callee as usize].call != NONE { callee } else { NONE })
    }

    /// `Declaration::left` of the declaration `statement`. O(1).
    fn left(&self, js: &B, a: &Pools, statement: &B::S) -> bool {
        let var = js.declared(a, statement).expect("a declaration declares");
        let declaration = a.js_scope.as_ref().expect("lowering scope").facts[var.index()].declaration;
        self.declarations[declaration as usize].left
    }

    /// The values whose reads and blocks stay as they are, since the pass which
    /// replaces them does not map them (`Declaration::left`): `declared` gets
    /// the variables of their declarations, and `Plan::unmapped` has the
    /// statements of those in the lists that are open. Both ascending. Cost: one
    /// read per declaration of a unit that has a list that changes, and the
    /// sort of what is found.
    pub(super) fn unmapped(&mut self, declared: &mut Vec<VarId>) {
        declared.clear();
        if !self.changes {
            return;
        }
        let left = |declaration: &&Declaration| declaration.left && declaration.fate == Fate::Effect;
        declared.extend(self.declarations.iter().filter(left).map(|declaration| declaration.var));
        declared.sort_unstable();
        self.unmapped.sort_unstable();
    }

    /// The callee that is spliced at `statement`, `NONE` when none is. The
    /// variable of a spliced function has one use, its call, and a function
    /// called in place is known by its header. O(1).
    fn taken(&self, js: &B, a: &Pools, statement: &B::S) -> u32 {
        if self.done.spliced == 0 || js.stmt_kind(a, statement) != Kind::Return {
            return NONE;
        }
        let value = js.value_of(a, statement).expect("a returned value");
        if js.kind(a, value) != Kind::Call {
            return NONE;
        }
        let called = js.operand(a, value, 0);
        if let Some(var) = js.var_of(a, called) {
            let declaration = a.js_scope.as_ref().expect("lowering scope").facts[var.index()].declaration;
            if declaration == NONE {
                return NONE;
            }
            let Declaration { callee, fate, .. } = self.declarations[declaration as usize];
            return if fate != Fate::Block && callee != NONE && self.callees[callee as usize].call != NONE { callee } else { NONE };
        }
        let Some(header) = js.function_of(a, called) else { return NONE };
        self.of_header.get(header.index()).map_or(NONE, |&callee| callee.wrapping_sub(1))
    }

    /// The statements of the spliced `callee`, taken out of its literal, or
    /// the list they were kept in since its declaration left. One step per
    /// statement.
    fn statements(&mut self, js: &mut B, a: &mut Pools, callee: u32) -> B::L {
        match self.parked[callee as usize].take() {
            Some(list) => list,
            None => js.take_function(a, self.callees[callee as usize].header),
        }
    }

    /// Take the `return` of the call of `callee` apart: a declaration per
    /// parameter that is not replaced goes to `out`
    /// (js_pass_tailcall_inline.ml:128-153, `inline_call`); returns the
    /// statements of the function. One step per argument and per node
    /// released.
    fn place(&mut self, js: &mut B, a: &mut Pools, statement: B::S, callee: u32, out: &mut Vec<B::S>) -> B::L {
        let body = self.statements(js, a, callee);
        let row = &mut self.callees[callee as usize];
        row.placed = true;
        let header = row.header;
        // A function called in place was counted where it stands: only its
        // literal goes.
        self.moved_literals += if row.declaration == NONE { -1 } else { row.literals as isize };
        let call = js.take_value(a, statement);
        let count = js.unpack_rev(a, call) - 1;
        let called = js.pop();
        js.release(a, called);
        for at in 0..count {
            let argument = js.pop();
            let parameter = a.function_parameter(header, at as usize);
            if self.substitution.of_var[parameter.index()] != 0 {
                js.release(a, argument);
                continue;
            }
            // The parameter stays at home where it was.
            let home = a.js_scope.as_ref().expect("lowering scope").names.home(parameter);
            // The pass declares the parameter before it replaces the reads of
            // blocks: an argument that is `undefined` by now is written.
            let constant = a.js_scope.as_ref().expect("lowering scope").facts[parameter.index()].state & VarFacts::CONSTANT != 0;
            out.push(if constant {
                js.declare(a, LetKind::Variable, parameter, Some(argument))
            } else {
                js.declare_replaced(a, LetKind::Variable, parameter, argument)
            });
            a.js_scope.as_mut().expect("lowering scope").names.set_home(parameter, home);
        }
        body
    }

    /// Which parameters of the spliced functions are replaced
    /// (`inline_call`, js_pass_tailcall_inline.ml:128-153): one no self tail
    /// call assigns (`VarFlags::LOOP_PARAM`), by the variable or the constant
    /// it is given. A parameter replaced by a
    /// parameter that is replaced itself is replaced by what that one is.
    /// The scope row of each spliced function becomes one with that of the
    /// function around its call, and the references that go with the call
    /// ([`Plan::place`]) are in no row: the free lists are settled before the
    /// call is taken apart. Cost: one write per variable and per
    /// header of the unit, one step per parameter; a chain is read once per
    /// link (its links are shortened).
    fn bind(&mut self, js: &B, a: &mut Pools) {
        self.substitution.of_var.resize(a.vars.len(), 0);
        self.of_header.resize(a.vars.funcs.len(), 0);
        self.parked.resize_with(self.callees.len(), || None);
        let mut scope = a.js_scope.take().expect("lowering scope");
        for (index, callee) in self.callees.iter().enumerate() {
            if callee.call == NONE {
                continue;
            }
            let Call { reference, arguments, arguments_end, row, .. } = self.calls[callee.call as usize];
            // The call went with the value of a dead declaration around it.
            let reached = scope.names.is_live(js, a, ScopeId(row));
            if callee.declaration == NONE {
                self.of_header[callee.header.index()] = index as u32 + 1;
            } else if reached {
                scope.gone(VarId(self.calls[callee.call as usize].callee & !NAMED), js.site_of(a, reference));
            }
            let own = scope.names.scope(callee.header).expect("a function literal has a scope row");
            scope.names.merge(own, ScopeId(row));
            for at in 0..arguments {
                let parameter = a.function_parameter(callee.header, at as usize);
                let argument = arguments_end - arguments + at;
                if matches!(self.substitution.arguments[argument as usize], Argument::Constant(_)) {
                    scope.facts[parameter.index()].state |= VarFacts::CONSTANT;
                }
                if !a.vars.flags(parameter).contains(VarFlags::LOOP_PARAM) && !matches!(self.substitution.arguments[argument as usize], Argument::Bound) {
                    self.substitution.of_var[parameter.index()] = argument + 1;
                    if reached && let Argument::Var(var, reference) = self.substitution.arguments[argument as usize] {
                        scope.gone(var, js.site_of(a, reference));
                    }
                }
            }
        }
        a.js_scope = Some(scope);
        for parameter in 0..self.substitution.of_var.len() {
            if self.substitution.of_var[parameter] == 0 {
                continue;
            }
            let next = |of: &Substitution<B::E>, row: u32| match of.arguments[row as usize - 1] {
                Argument::Var(var, _) if of.of_var[var.index()] != 0 => Some(var),
                _ => None,
            };
            let mut last = self.substitution.of_var[parameter];
            while let Some(var) = next(&self.substitution, last) {
                last = self.substitution.of_var[var.index()];
            }
            let captured = a.vars.flags[parameter].contains(VarFlags::CAPTURED);
            let mut at = VarId(parameter as u32);
            loop {
                let row = std::mem::replace(&mut self.substitution.of_var[at.index()], last);
                match self.substitution.arguments[row as usize - 1] {
                    Argument::Var(var, _) if row != last => at = var,
                    _ => break,
                }
            }
            if captured && let Argument::Var(var, _) = self.substitution.arguments[last as usize - 1] {
                a.vars.flags[var.index()].0 |= VarFlags::CAPTURED;
            }
        }
    }
}

/// A `u32` index. Cost: O(1).
fn index(len: usize) -> u32 {
    u32::try_from(len).expect("splice table capacity")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The size of every row of the tables, with the values of rows (4
    /// bytes). The rows are read by reference or copied field by field.
    #[test]
    fn sizes() {
        use crate::bir::j::rows::E;
        assert_eq!(std::mem::size_of::<Entry>(), 8);
        assert_eq!(std::mem::size_of::<Declaration>(), 12);
        assert_eq!(std::mem::size_of::<Callee>(), 32);
        assert_eq!(std::mem::size_of::<Call>(), 24);
        assert_eq!(std::mem::size_of::<Argument<E>>(), 12);
        assert_eq!(std::mem::size_of::<Visit>(), 12);
        assert_eq!(std::mem::size_of::<Wait>(), 12);
        assert_eq!(std::mem::size_of::<Task>(), 16);
    }
}
