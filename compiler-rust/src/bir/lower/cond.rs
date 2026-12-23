//! Conditionals and short circuits (BACKEND_LOWERING sections 3.6 and 3.7).
//!
//! A branch that needs statements stays where it was lowered, as a run of the
//! statement stack. A rule that keeps one branch as the statements following
//! a guard leaves that run in place and puts the guard in a slot reserved
//! before both branches, so no statement is moved once per enclosing
//! conditional. A run becomes a child list exactly once.
use super::*;
use crate::bir::NodeFlags;
use crate::emit::row::{self, flag};
use crate::js_ir::BinOp;

/// The construct a `Conditional` frame lowers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Kind {
    /// `If(c, t, e)`.
    If,
    /// `l && r`: `If(l, r, false)` in a return continuation.
    And,
    /// `l || r`: `If(l, true, r)` in a return continuation.
    Or,
}

/// The variable the branches of a conditional assign.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Target {
    /// Rows R4 and R5, and a short circuit that is not declared or assigned.
    None,
    /// Row R1: the result the conditional creates.
    Result(VarId),
    /// Rows R2 and R3: the variable of the continuation.
    Given(VarId),
}

/// The operands of a conditional or short circuit, saved while its children
/// are lowered. One per frame of the source traversal.
pub(super) struct Conditional {
    condition: NodeId,
    then_: NodeId,
    /// The right operand again for a short circuit, whose other branch is a
    /// constant.
    else_: NodeId,
    target: Target,
    kind: Kind,
    /// Row R5 step 0 applies: only the test is lowered.
    unit: bool,
    /// A slot for a declaration is reserved before the head slot.
    declares: bool,
    /// Row R5 step 1 may apply: neither branch holds a construct that is
    /// lowered to statements in every continuation (C:5139).
    folds: bool,
}

/// Where the output of a conditional starts and where its head slot is. The
/// declaration slot, when there is one, is the slot before the head.
#[derive(Clone, Copy)]
struct Parts {
    start: u32,
    head: u32,
    /// Row R5 step 1 may apply (`Conditional::folds`).
    folds: bool,
}

pub(super) const EMPTY: Span = Span { start: 0, len: 0 };

impl<B: super::js_stmt::JsStmt> State<'_, B> {
    /// K1: C:1812, rows R1 to R6 and section 3.7, on entering the node. One
    /// call is constant, including the two cached branch facts for R5 step 0.
    pub(super) fn conditional(
        &mut self,
        cx: Cx,
        kind: Kind,
        condition: NodeId,
        then_: NodeId,
        else_: NodeId,
    ) -> Result<Conditional, Unsupported> {
        let returns = matches!(cx.cont, Cont::Effect(Tail::Return(_)));
        // R5 step 0, C:3691 compile_if_unit_return_tail_block: decided before
        // the branches are lowered, so nothing is lowered and discarded.
        let unit = returns
            && !matches!(cx.cont, Cont::Effect(Tail::Return(Ret::Named { loop_: Some(_), .. })))
            && cx.return_unit
            && kind == Kind::If
            && self.trivial_unit(then_)
            && self.trivial_unit(else_);
        let (target, declares) = match (kind, cx.cont) {
            // 3.8: the result precedes the identifiers of the branches.
            (Kind::If, Cont::Value(_)) => (Target::Result(self.fresh_variable("tmp")), true),
            (_, Cont::Declare(_, target)) => (Target::Given(target), true),
            (_, Cont::Assign(target)) => (Target::Given(target), false),
            (Kind::If, Cont::Effect(_)) => (Target::None, false),
            // 3.7: the result of a short circuit is created after its operands.
            (Kind::And | Kind::Or, Cont::Value(_) | Cont::Effect(_)) => (Target::None, !returns),
        };
        // C:5139 lambda_contains_statement_value_form, as two flag reads.
        let statement = |node: NodeId| {
            self.source.node(node).flags().contains(NodeFlags::HAS_STATEMENT)
        };
        let folds = !statement(then_) && !statement(else_);
        Ok(Conditional {
            condition,
            then_,
            else_,
            target,
            kind,
            unit,
            declares,
            folds,
        })
    }

    /// The continuation the branches are probed in (3.6, "The new lowering";
    /// 3.7 for the right operand of a short circuit). Constant.
    fn branch_cx(cx: Cx, conditional: &Conditional) -> Cx {
        let cont = match (conditional.kind, conditional.target, cx.cont) {
            (_, _, Cont::Effect(Tail::Return(_))) => cx.cont,
            (Kind::If, Target::Result(target) | Target::Given(target), _) => Cont::Assign(target),
            (Kind::If, Target::None, _) => Cont::Effect(Tail::No),
            (Kind::And | Kind::Or, _, _) => Cont::Value(Tail::No),
        };
        Cx {
            cont,
            probing: true,
            ..cx
        }
    }

    /// K1: C:1812. The test, then the branches unless row R5 step 0 applies.
    /// Constant.
    pub(super) fn conditional_children(
        &self,
        cx: Cx,
        conditional: &Conditional,
        into: &mut Vec<(Cx, NodeId)>,
    ) {
        into.push((
            Cx {
                cont: Cont::Value(Tail::No),
                ..cx
            },
            conditional.condition,
        ));
        if conditional.unit {
            return;
        }
        let branch = Self::branch_cx(cx, conditional);
        into.push((branch, conditional.then_));
        if conditional.kind == Kind::If {
            into.push((branch, conditional.else_));
        }
    }

    /// K1: C:1812, as each child completes; `cx` is the child's. The test is
    /// realized and the slots are reserved; a branch that needs statements
    /// gets the effect of its value (C:4875 compiled_to_effect_block, row R4)
    /// and is trimmed. Cost: O(P + H + R) for the P statements it pushes,
    /// the H holes it pops and the R nodes of a value it releases.
    pub(super) fn conditional_child(
        &mut self,
        cx: Cx,
        conditional: &Conditional,
        index: usize,
        child: Probed<B>,
    ) -> Probed<B> {
        if index == 0 {
            let mut out = self.realize(cx, child);
            if let Target::Result(target) = conditional.target {
                // 3.8: the result is named after the identifiers of the test.
                self.arena.vars.order[target.index()] = self.next_order;
                self.next_order += 1;
            }
            if !conditional.unit {
                if conditional.declares {
                    self.statements.reserve();
                }
                self.statements.reserve();
            }
            out.stmts = self.statements.since(Span {
                start: out.stmts.start,
                len: 0,
            });
            return Probed::Out(out);
        }
        let Probed::Out(mut out) = child else {
            return child;
        };
        match cx.cont {
            // 3.7: the value of the right operand is assigned by the rule.
            Cont::Value(_) => {}
            Cont::Effect(Tail::No) => {
                if let Some(value) = out.value.take() {
                    if out.finished == Finished::True {
                        self.js.release(&mut self.arena, value);
                    } else {
                        self.drop_pure_effect(value);
                    }
                }
                let source = if index == 1 { conditional.then_ } else { conditional.else_ };
                self.join_effect_run(source, out.stmts.start);
            }
            Cont::Effect(Tail::Return(_)) | Cont::Assign(_) | Cont::Declare(..) => {
                if let Some(value) = out.value.take() {
                    self.js.release(&mut self.arena, value);
                }
            }
        }
        out.stmts = self.statements.trim(Span {
            start: out.stmts.start,
            len: 0,
        });
        Probed::Out(out)
    }

    /// K1: C:1812, after the children: the row of `cx`. Cost: that row's,
    /// plus O(1); none of them reads a statement of a branch that stays in
    /// place.
    pub(super) fn finish_conditional(
        &mut self,
        cx: Cx,
        conditional: Conditional,
        mut children: impl Iterator<Item = Probed<B>>,
    ) -> Probed<B> {
        let Some(Probed::Out(test)) = children.next() else {
            unreachable!("the test was realized")
        };
        let start = test.stmts.start;
        let end = start + test.stmts.len;
        let test = test.value.expect("test value");
        if conditional.unit {
            // R5 step 0, C:3691: the test alone, kept only for its effects.
            self.push_s_if_empty(test);
            return Probed::Out(self.output(start, None, Finished::True));
        }
        let parts = Parts {
            start,
            head: end - 1,
            folds: conditional.folds,
        };
        let yes = children.next().expect("first branch");
        if conditional.kind == Kind::If {
            let no = children.next().expect("second branch");
            return self.finish_if(cx, conditional.target, parts, test, yes, no);
        }
        let and = conditional.kind == Kind::And;
        if !matches!(cx.cont, Cont::Effect(Tail::Return(_))) {
            return self.short_circuit(cx, and, parts, test, yes);
        }
        // 3.7, C:3187 compile_short_circuit_return_output: the If rule with
        // a constant branch; no L node is built.
        let constant = self.js.boolean(&mut self.arena, !and);
        let constant = Probed::Free(self.free.push(Free::Leaf(constant)));
        if and {
            self.finish_if(cx, Target::None, parts, test, yes, constant)
        } else {
            self.finish_if(cx, Target::None, parts, test, constant, yes)
        }
    }

    /// Rows R1 to R5 on the probed branches. Both free costs one deferred
    /// record, or one realization when the test has statements.
    /// Cost: O(1) when both branches are free and no statement was pushed;
    /// otherwise what `FreePool::realize` of the two branches costs, each
    /// deferred record consumed once, and one conditional.
    fn finish_if(
        &mut self,
        cx: Cx,
        target: Target,
        parts: Parts,
        test: B::E,
        yes: Probed<B>,
        no: Probed<B>,
    ) -> Probed<B> {
        let (yes, no) = match (yes, no) {
            (Probed::Free(then_), Probed::Free(else_)) => {
                // Nothing follows the reserved slots: drop them.
                self.statements.trim(Self::from(parts.start));
                if self.statements.since(Self::from(parts.start)).len == 0 {
                    return Probed::Free(self.free.push(Free::Cond { test, then_, else_ }));
                }
                if matches!(cx.cont, Cont::Effect(Tail::No)) {
                    // C:7612 compiled_from_effect_block reads the whole block.
                    let then_ = self.free_value(cx, then_);
                    let else_ = self.free_value(cx, else_);
                    self.free_effect(test, then_, else_);
                    return self.effect_output(parts.start);
                }
                let free = self.free.push(Free::Cond { test, then_, else_ });
                let out = self.realize(cx, Probed::Free(free));
                return Probed::Out(self.output(parts.start, out.value, out.finished));
            }
            branches => branches,
        };
        match (cx.cont, target) {
            (Cont::Effect(Tail::No), _) => self.effect_conditional(cx, parts, test, yes, no),
            (Cont::Effect(Tail::Return(_)), _) => self.return_conditional(cx, parts, test, yes, no),
            (_, Target::Result(target) | Target::Given(target)) => {
                let assign = Cx {
                    cont: Cont::Assign(target),
                    ..cx
                };
                let yes = self.run(assign, yes);
                let no = self.run(assign, no);
                self.assigning_conditional(cx.cont, parts, test, target, yes, no)
            }
            (_, Target::None) => {
                unreachable!("a value, declared or assigned conditional has a target")
            }
        }
    }

    /// The empty run at a stack position.
    fn from(start: u32) -> Span {
        Span { start, len: 0 }
    }

    /// The output from `start` to the top of the stack. O(1).
    fn output(&self, start: u32, value: Option<B::E>, finished: Finished) -> Out<B> {
        Out {
            stmts: self.statements.since(Self::from(start)),
            value,
            finished,
        }
    }

    /// The value of a free branch: one realization, no statement.
    /// Cost: that of `FreePool::realize` of the branch, each deferred
    /// record consumed once.
    fn free_value(&mut self, cx: Cx, free: FreeId) -> B::E {
        let cx = Cx {
            cont: Cont::Value(Tail::No),
            ..cx
        };
        let out = self.realize(cx, Probed::Free(free));
        debug_assert!(!self.statements.has_statements(out.stmts));
        out.value.expect("free value")
    }

    /// The run of a branch in `cx`: a free branch is converted (1.4), which
    /// pushes its one statement at the top of the stack. O(1) for a
    /// branch that is an output; otherwise the realization of the branch.
    fn run(&mut self, cx: Cx, branch: Probed<B>) -> Span {
        match branch {
            Probed::Free(_) => self.realize(cx, branch).stmts,
            Probed::Out(out) => out.stmts,
        }
    }

    /// Fill a reserved slot; an explicit empty block is recorded for the
    /// `if_` of an enclosing conditional, by the id read before the fill.
    /// O(1), and `note_empty_block`'s cost for an empty block.
    pub(super) fn place(&mut self, slot: u32, statement: B::S) {
        let empty = self.js.is_empty_block(&self.arena, &statement)
            .then(|| self.js.stmt_id(&self.arena, &statement));
        self.statements.fill(slot, statement);
        if let Some(id) = empty {
            self.statements.note_empty_block(slot, id);
        }
    }

    /// Forget two consumed runs, the upper one first so that both are popped
    /// when they are the top of the stack.
    fn kill(&mut self, first: Span, second: Span) {
        let (lower, upper) = if first.start <= second.start {
            (first, second)
        } else {
            (second, first)
        };
        self.statements.kill(upper);
        self.statements.kill(lower);
    }

    /// Release the statements of a discarded run, each moved out of its
    /// slot: one step per slot and per statement, and the nodes released.
    pub(super) fn release_run(&mut self, run: Span) {
        for statement in self.statements.take_run(run) {
            self.js.release_stmt(&mut self.arena, statement);
        }
        self.statements.kill(run);
    }

    /// `[return value]`: whether the run is one `return` with a value, read
    /// in place. O(1) on a trimmed run.
    fn single_return(&mut self, run: Span) -> bool {
        let Some((_, statement)) = self.statements.only(run) else {
            return false;
        };
        self.js.stmt_kind(&self.arena, statement) == row::Kind::Return
            && self.js.value_of(&self.arena, statement).is_some()
    }

    /// C:5187 take_single_result_assignment: `[target = value]`, the slot of
    /// the statement, read in place. O(1) on a trimmed run.
    pub(super) fn single_assignment(&mut self, run: Span, target: VarId) -> Option<u32> {
        let (slot, statement) = self.statements.only(run)?;
        if self.js.stmt_kind(&self.arena, statement) != row::Kind::Exp {
            return None;
        }
        let value = self.js.value_of(&self.arena, statement)?;
        if self.js.kind(&self.arena, value) != row::Kind::Bin
            || self.js.aux(&self.arena, value) != BinOp::Eq as u8
            || self.js.var_of(&self.arena, self.js.operand(&self.arena, value, 0)) != Some(target)
        {
            return None;
        }
        Some(slot)
    }

    /// The test without its negation, when it has one; `Err` gives the test
    /// back when it has none. O(1): one step and the negation released.
    fn positive(&mut self, test: B::E) -> Result<B::E, B::E> {
        if self.js.kind(&self.arena, B::of(&test)) != row::Kind::Not {
            return Err(test);
        }
        Ok(self.js.keep_operand(&mut self.arena, test, 0))
    }

    /// B:1575 simplify_if as one statement. Each run is copied into the
    /// arena once; all rules receive pool handles, never branch vectors.
    /// Cost: O(yes + no) statements copied, plus J-S3's.
    pub(super) fn if_statement(&mut self, test: B::E, yes: Span, no: Span) -> B::S {
        self.statements.drop_empty_blocks(&mut self.js, &mut self.arena, yes);
        self.statements.drop_empty_blocks(&mut self.js, &mut self.arena, no);
        let (yes, no) = if yes.start >= no.start {
            let yes = self.statements.take_list(&mut self.js, &mut self.arena, yes);
            (yes, self.statements.take_list(&mut self.js, &mut self.arena, no))
        } else {
            let no = self.statements.take_list(&mut self.js, &mut self.arena, no);
            (self.statements.take_list(&mut self.js, &mut self.arena, yes), no)
        };
        self.js.if_(&mut self.arena, test, yes, no)
    }

    /// J-S3 rules 0..6 through `JsStmt::if_head` over two runs of the
    /// stack leave a retained tail on the statement stack. Cost: that of
    /// `if_head` (O(consumed statements); a negation stripped counts no
    /// step), never the untouched tail; else `if_statement`'s.
    fn if_in_place(&mut self, head: u32, test: B::E, mut yes: Span, mut no: Span) {
        let mut condition = test;
        if let Some(result) =
            self.js.if_head(&mut self.arena, &mut self.statements, &mut condition, &mut yes, &mut no)
        {
            if let Some(statement) = result.statement {
                self.place(head, statement);
            }
        } else {
            let statement = self.if_statement(condition, yes, no);
            self.place(head, statement);
        }
    }

    /// B:1225 block over the statements from `head`: more than one becomes
    /// one explicit block. One step per statement wrapped, each wrapped once.
    fn block_statement(&mut self, head: u32) {
        let run = self.statements.trim(Self::from(head));
        if self.statements.only(run).is_some() {
            return;
        }
        let list = self.statements.take_list(&mut self.js, &mut self.arena, run);
        let block = self.js.explicit_block(&mut self.arena, list);
        // The empty-block table is keyed by the statement's id, read before
        // the stack takes the handle.
        let empty = self.js.is_empty_block(&self.arena, &block)
            .then(|| self.js.stmt_id(&self.arena, &block));
        self.statements.push(block);
        if let Some(id) = empty {
            self.statements.note_empty_block(head, id);
        }
    }

    /// B:1565 unnest_block over the output from `start`: a block that is its
    /// only statement is replaced by its statements. Constant when it is not;
    /// else one step per statement of the block. Gives the slot of the only
    /// statement.
    pub(super) fn unnest(&mut self, start: u32) -> Option<u32> {
        loop {
            let run = self.statements.trim(Self::from(start));
            let (slot, block) = self.statements.only(run)?;
            if self.js.stmt_kind(&self.arena, block) != row::Kind::Block {
                return Some(slot);
            }
            let block = self.statements.take(slot);
            let statements = &mut self.statements;
            self.js.unblock(&mut self.arena, block, |s| statements.push(s));
        }
    }

    /// C:7612 compiled_from_effect_block over the output from `start`: a
    /// lone expression statement becomes the value. O(1), plus `unnest`.
    fn effect_output(&mut self, start: u32) -> Probed<B> {
        let value = match self.unnest(start) {
            Some(slot) if self.js.stmt_kind(&self.arena, self.statements.at(slot)) == row::Kind::Exp => {
                let statement = self.statements.take(slot);
                let value = self.js.take_value(&mut self.arena, statement);
                self.statements.trim(Self::from(start));
                value
            }
            _ => self.js.undefined(&mut self.arena, false),
        };
        Probed::Out(self.output(start, Some(value), Finished::False))
    }

    /// O:359 push_s_if_empty: the test as a statement when it has effects.
    /// Cost: J-M14's: one step, O(1) per statement pushed, and the nodes of
    /// a pure test released.
    fn push_s_if_empty(&mut self, test: B::E) {
        let statements = &mut self.statements;
        self.js.effect_if_impure(&mut self.arena, test, |s| statements.push(s));
    }

    /// Rows R1 to R3 on the two runs that assign `target`. Cost:
    /// `if_statement`'s, or O(1) when both branches are one assignment.
    fn assigning_conditional(
        &mut self,
        cont: Cont,
        parts: Parts,
        test: B::E,
        target: VarId,
        yes: Span,
        no: Span,
    ) -> Probed<B> {
        if let Cont::Value(_) = cont {
            // R1, C:1812 compile_expr: `let tmp`, `if_(c, T, E)`, value `tmp`.
            let statement = self.if_statement(test, yes, no);
            self.place(parts.head, statement);
            let declaration = self.js.declare(&mut self.arena, LetKind::Strict, target, None);
            self.statements.fill(parts.head - 1, declaration);
            let value = self.js.var(&mut self.arena, target);
            return Probed::Out(self.output(parts.start, Some(value), Finished::False));
        }
        let merged = self.merge_assignments(test, target, yes, no);
        match (cont, merged) {
            // R2, C:5049 compile_declared_if_block.
            (Cont::Declare(kind, _), Ok(value)) => {
                let statement = self.js.declare(&mut self.arena, kind, target, Some(value));
                self.statements.fill(parts.head - 1, statement);
                self.statements.trim(Self::from(parts.head));
            }
            (Cont::Declare(kind, _), Err((test, yes, no))) => {
                let statement = self.if_statement(test, yes, no);
                self.place(parts.head, statement);
                let declaration = self.js.declare(&mut self.arena, kind, target, None);
                self.statements.fill(parts.head - 1, declaration);
            }
            // R3, C:5018 compile_test_assignment_block.
            (_, merged) => {
                let statement = self.assignment_statement(target, merged);
                self.place(parts.head, statement);
            }
        }
        Probed::Out(self.output(parts.start, None, Finished::False))
    }

    /// Rows R2 and R3 before their result: the swap of C:6741
    /// normalize_if_assignment_merge_order, then the conditional expression
    /// when each run is the one statement `target = x` (the runs are
    /// consumed), else the operands after the swap. O(1) on trimmed runs.
    pub(super) fn merge_assignments(
        &mut self,
        mut test: B::E,
        target: VarId,
        mut yes: Span,
        mut no: Span,
    ) -> Result<B::E, (B::E, Span, Span)> {
        if self.statements.first(no).is_some() {
            test = match self.positive(test) {
                Ok(value) => {
                    std::mem::swap(&mut yes, &mut no);
                    value
                }
                Err(test) => test,
            };
        }
        let (Some(then_), Some(else_)) = (
            self.single_assignment(yes, target),
            self.single_assignment(no, target),
        ) else {
            return Err((test, yes, no));
        };
        let then_ = self.statements.take(then_);
        let assignment = self.js.take_value(&mut self.arena, then_);
        let yes_value = self.js.keep_operand(&mut self.arena, assignment, 1);
        let else_ = self.statements.take(else_);
        let assignment = self.js.take_value(&mut self.arena, else_);
        let no_value = self.js.keep_operand(&mut self.arena, assignment, 1);
        self.kill(yes, no);
        Ok(self.js.cond(&mut self.arena, test, yes_value, no_value))
    }

    /// Row R3 as one statement: `target = cond(...)` or `if_(c, T, E)`.
    /// O(1) for the assignment; else `if_statement`'s cost.
    pub(super) fn assignment_statement(
        &mut self,
        target: VarId,
        merged: Result<B::E, (B::E, Span, Span)>,
    ) -> B::S {
        match merged {
            Ok(value) => self.js.assign(&mut self.arena, target, value),
            Err((test, yes, no)) => self.if_statement(test, yes, no),
        }
    }

    /// R4 steps 2 to 4, C:4884 compile_if_effect_block, then C:7612
    /// compiled_from_effect_block. Cost: one `if_statement` over the branch
    /// that becomes the guarded list; the other branch is not read.
    fn effect_conditional(
        &mut self,
        cx: Cx,
        parts: Parts,
        test: B::E,
        yes: Probed<B>,
        no: Probed<B>,
    ) -> Probed<B> {
        let yes = self.effect_run(cx, yes);
        let no = self.effect_run(cx, no);
        let statement = match (yes, no) {
            // Step 2: a free then branch without effects.
            (None, Some(no)) => {
                let test = self.js.not(&mut self.arena, test);
                self.if_statement(test, no, EMPTY)
            }
            // Step 3: a free else branch without effects.
            (Some(yes), None) => self.if_statement(test, yes, EMPTY),
            (Some(yes), Some(no)) => {
                // js_stmt_make.ml:186 block_last_is_return_throw_or_continue,
                // on the literal last statement.
                let terminal = self.statements.last(yes).is_some_and(|last| {
                    matches!(
                        self.js.stmt_kind(&self.arena, last),
                        row::Kind::Return | row::Kind::Throw | row::Kind::Break | row::Kind::Continue
                    )
                });
                if self.single_return(no) {
                    // Step 4, first form: the then branch follows in place.
                    let test = self.js.not(&mut self.arena, test);
                    self.if_statement(test, no, EMPTY)
                } else if terminal {
                    // Step 4, second form: the else branch follows in place.
                    self.if_statement(test, yes, EMPTY)
                } else {
                    self.if_statement(test, yes, no)
                }
            }
            (None, None) => unreachable!("two free branches are row R4 step 1"),
        };
        self.place(parts.head, statement);
        self.effect_output(parts.start)
    }

    /// `E(branch)` as a run (C:4875 compiled_to_effect_block), or nothing for
    /// a free branch whose value has no effect (E:15). O(1), plus J-M14 or
    /// the nodes of a strict value released.
    fn effect_run(&mut self, cx: Cx, branch: Probed<B>) -> Option<Span> {
        match branch {
            // B:1565 unnest_block has nothing to do here: no producer of an
            // effect output leaves one block as its only statement.
            Probed::Out(out) => Some(out.stmts),
            Probed::Free(free) => {
                let value = self.free_value(cx, free);
                if self.js.has(&self.arena, B::of(&value), flag::STRICT) {
                    self.js.release(&mut self.arena, value);
                    return None;
                }
                let mark = self.statements.mark();
                self.drop_pure_effect(value);
                self.join_expressions(mark.start);
                Some(self.statements.since(mark))
            }
        }
    }

    /// C: compile_effect_branch_output, on the output from `start` of the
    /// branch `source`: where OCaml has the values of a sequence in one comma
    /// expression (compiler/core/js_output.ml:127-137), so has the branch
    /// that meets `if_statement`. Cost: O(1) when `source` is not a
    /// sequence; else one step per part of it and `join_expressions`.
    pub(super) fn join_effect_run(&mut self, source: NodeId, start: u32) {
        if matches!(self.source.view(source), View::Seq { .. }) && self.is_expression_sequence(source) {
            self.join_expressions(start);
        }
    }

    /// Whether the parts of the sequence `source` are lowered to values and
    /// not to statements. One step per part, on the reused stack; no part
    /// is entered.
    fn is_expression_sequence(&mut self, source: NodeId) -> bool {
        let mut work = std::mem::take(&mut self.catch_work);
        work.push(source);
        let mut values = true;
        while let Some(part) = work.pop() {
            self.sequence_part_steps += 1;
            match self.source.view(part) {
                View::Seq { first, second } => work.extend([first, second]),
                View::Apply { .. }
                | View::Prim { .. }
                | View::Fun { .. }
                | View::Var { .. }
                | View::Global { .. }
                | View::Const { .. } => {}
                _ => {
                    values = false;
                    break;
                }
            }
        }
        work.clear();
        self.catch_work = work;
        values
    }

    /// The expression statements from `start`, when there are several and
    /// nothing else, as one comma expression. Cost: one step per statement
    /// read, and one comma per statement joined.
    fn join_expressions(&mut self, start: u32) {
        let run = self.statements.trim(Self::from(start));
        let mut count = 0;
        for statement in self.statements.statement_refs(run) {
            if self.js.stmt_kind(&self.arena, statement) != row::Kind::Exp {
                return;
            }
            count += 1;
        }
        if count < 2 {
            return;
        }
        let mut joined = None;
        for statement in self.statements.take_run(run) {
            let value = self.js.take_value(&mut self.arena, statement);
            joined = Some(match joined {
                Some(first) => self.js.seq_rule(&mut self.arena, first, value),
                None => value,
            });
        }
        self.statements.kill(run);
        let statement = self.js.exp(&mut self.arena, joined.expect("two statements"));
        self.statements.push(statement);
    }

    /// R4 step 1 on the values of two free branches: pushes the statements.
    /// O(1), plus J-M0 over the comma spine of each value.
    fn free_effect(&mut self, test: B::E, yes: B::E, no: B::E) {
        let yes = self.js.without_pure(&mut self.arena, yes);
        let no = self.js.without_pure(&mut self.arena, no);
        let (test, value) = match (yes, no) {
            (None, None) => return self.push_s_if_empty(test),
            (Some(yes), Some(no)) => {
                let value = self.js.cond(&mut self.arena, test, yes, no);
                return self.drop_pure_effect(value);
            }
            (Some(value), None) => (test, value),
            (None, Some(value)) => (self.js.not(&mut self.arena, test), value),
        };
        let mark = self.statements.mark();
        let statement = self.js.exp_rule(&mut self.arena, value);
        self.statements.push(statement);
        let run = self.statements.since(mark);
        let statement = self.if_statement(test, run, EMPTY);
        let empty = self.js.is_empty_block(&self.arena, &statement)
            .then(|| self.js.stmt_id(&self.arena, &statement));
        let slot = self.statements.mark().start;
        self.statements.push(statement);
        if let Some(id) = empty {
            self.statements.note_empty_block(slot, id);
        }
    }

    /// R5 steps 1 and 3, C:5267 compile_if_return_output, then the
    /// unnest_block of C:3179 compile_return_output. Step 1 reads the
    /// expression statements that lead each branch and stops at the first
    /// other statement; step 3 is `if_in_place`. A branch kept as the
    /// statements after a guard is not read, moved or copied. Cost: O(the
    /// statements read, folded or consumed), plus `if_in_place`'s.
    fn return_conditional(
        &mut self,
        cx: Cx,
        parts: Parts,
        test: B::E,
        yes: Probed<B>,
        no: Probed<B>,
    ) -> Probed<B> {
        let yes = self.run(cx, yes);
        let no = self.run(cx, no);
        if matches!(cx.cont, Cont::Effect(Tail::Return(Ret::Named { loop_: Some(_), .. }))) {
            return self.tail_return_conditional(parts, test, yes, no);
        }
        // Step 1, C:5241 try_fold_effect_only_return_tail, behind the legacy
        // gate lambda_contains_statement_value_form (C:5139): `folds`.
        if parts.folds && self.returns_after_effects(yes) && self.returns_after_effects(no) {
            let then_ = self.fold_return_tail(yes);
            let else_ = self.fold_return_tail(no);
            self.kill(yes, no);
            let value = self.js.cond(&mut self.arena, test, then_, else_);
            let statement = self.js.return_(&mut self.arena, value);
            self.statements.fill(parts.head, statement);
            return Probed::Out(self.output(parts.start, None, Finished::True));
        }
        // Step 3, C:5368 compile_test_return_block_with_fallback.
        if !self.single_return(yes) && self.single_return(no) {
            // One block of `if (!c) E` and `T`; `T` stays in place.
            let test = self.js.not(&mut self.arena, test);
            let statement = self.if_statement(test, no, EMPTY);
            self.place(parts.head, statement);
        } else {
            self.if_in_place(parts.head, test, yes, no);
        }
        let prelude = Span {
            start: parts.start,
            len: parts.head - parts.start,
        };
        if self.statements.first(prelude).is_some() {
            // The block is one of several statements and stays a block.
            self.block_statement(parts.head);
        } else {
            self.unnest(parts.start);
        }
        Probed::Out(self.output(parts.start, None, Finished::False))
    }

    /// R6: O(consumed statements), with the fallthrough run kept in place.
    /// Unlike R5, do not discard unit returns or fold non-free return tails.
    /// A unit return exits the loop; falling through repeats it.
    fn tail_return_conditional(&mut self, parts: Parts, test: B::E, yes: Span, no: Span) -> Probed<B> {
        let conjunction = self.js.kind(&self.arena, B::of(&test)) == row::Kind::Bin
            && self.js.aux(&self.arena, B::of(&test)) == BinOp::And as u8;
        let continues = self.statements.last(yes).is_some_and(|s| self.js.stmt_kind(&self.arena, s) == row::Kind::Continue);
        let terminal = self.statements.last(no).is_some_and(|s| matches!(self.js.stmt_kind(&self.arena, s), row::Kind::Return | row::Kind::Throw | row::Kind::Break));
        if conjunction && continues && terminal {
            let then_ = self.merge_tail_guard(no);
            let empty = self.js.list(&mut self.arena, 0, std::iter::empty());
            let else_ = self.js.block_of(&mut self.arena, empty);
            let condition = self.js.not(&mut self.arena, test);
            let statement = self.js.if_blocks(&mut self.arena, condition, then_, else_);
            self.place(parts.head, statement);
        } else {
            self.if_in_place(parts.head, test, yes, no);
            let prelude = Span { start: parts.start, len: parts.head - parts.start };
            if self.statements.first(prelude).is_some() { self.block_statement(parts.head); }
        }
        self.unnest(parts.start);
        Probed::Out(self.output(parts.start, None, Finished::False))
    }

    /// R6 guard merge (legacy merge_terminal_guard_fallthrough_else): O(s)
    /// consumed statements; inspect the leading guard and terminal endpoints.
    fn merge_tail_guard(&mut self, run: Span) -> B::S {
        let merge = match self.statements.first_single_slot(run) {
            Some((slot, guard)) => {
                let merges = self.js.stmt_kind(&self.arena, guard) == row::Kind::If
                    && self.js.branch_last_kind(&self.arena, guard, true).is_none()
                    && matches!(
                        self.js.branch_last_kind(&self.arena, guard, false),
                        Some(row::Kind::Return | row::Kind::Throw | row::Kind::Break | row::Kind::Continue)
                    );
                merges.then_some(slot)
            }
            None => None,
        };
        // The guard is not the last statement of the run: its slot holds one
        // statement, so the slots tell.
        let merge = merge.filter(|&slot| self.statements.last_slot(run) != Some(slot));
        if let Some(slot) = merge {
            let guard = self.statements.take(slot);
            let (condition, then_, empty) = self.js.take_if(&mut self.arena, guard);
            if let Some(empty) = empty {
                self.js.release_stmt(&mut self.arena, empty);
            }
            let rest = self.statements.take_list(&mut self.js, &mut self.arena, run);
            let else_ = self.js.block_of(&mut self.arena, rest);
            let statement = self.js.if_blocks(&mut self.arena, condition, then_, else_);
            let list = self.js.list(&mut self.arena, 1, std::iter::once(statement));
            self.js.block_of(&mut self.arena, list)
        } else {
            let list = self.statements.take_list(&mut self.js, &mut self.arena, run);
            self.js.block_of(&mut self.arena, list)
        }
    }

    /// C:5241: the run is expression statements followed by one `return`.
    /// One step per leading expression statement, counted in `scanned`.
    fn returns_after_effects(&mut self, run: Span) -> bool {
        let Some(last) = self.statements.last(run) else {
            return false;
        };
        if self.js.stmt_kind(&self.arena, last) != row::Kind::Return {
            return false;
        }
        let mut steps = 0;
        let mut folds = true;
        let mut statements = self.statements.statement_refs(run).peekable();
        while let Some(statement) = statements.next() {
            steps += 1;
            // The statement after which there is none is the `return`.
            if statements.peek().is_none() {
                break;
            }
            if self.js.stmt_kind(&self.arena, statement) != row::Kind::Exp {
                folds = false;
                break;
            }
        }
        drop(statements);
        self.statements.scanned += steps;
        folds
    }

    /// C:5241: `(e1, (e2, ..., value))` from `e1; e2; ...; return value`.
    /// One step per slot of the run, whose statements are moved out last
    /// first; the caller kills the run.
    fn fold_return_tail(&mut self, run: Span) -> B::E {
        let mut result = None;
        for statement in self.statements.take_run_rev(run) {
            // Checked by returns_after_effects: a `return` led by expression
            // statements.
            let value = self.js.take_value(&mut self.arena, statement);
            result = Some(match result {
                None => value,
                Some(result) => self.js.seq_rule(&mut self.arena, value, result),
            });
        }
        result.expect("a return statement")
    }

    /// C:3662 lambda_is_trivial_unit_undefined. One cached flag read,
    /// independent of branch size. Bir::repair records TRIVIAL_UNIT when
    /// building/importing L nodes; Bir::validate independently checks it.
    fn trivial_unit(&mut self, node: NodeId) -> bool {
        self.spine_steps += 1;
        self.source.node(node).flags().contains(NodeFlags::TRIVIAL_UNIT)
    }

    /// Section 3.7 outside a return continuation: C:2918
    /// compile_short_circuit_js, C:2971 compile_short_circuit_binding_block,
    /// C:5415 for an assignment. The right operand was lowered once, as a
    /// value. O(1) when it is free; else `if_statement` over its run.
    fn short_circuit(
        &mut self,
        cx: Cx,
        and: bool,
        parts: Parts,
        left: B::E,
        right: Probed<B>,
    ) -> Probed<B> {
        let right = match right {
            Probed::Free(free) => {
                let right = self.free_value(cx, free);
                let value = if and {
                    self.js.and(&mut self.arena, left, right)
                } else {
                    self.js.or(&mut self.arena, left, right)
                };
                self.statements.trim(Self::from(parts.start));
                if self.statements.since(Self::from(parts.start)).len == 0 {
                    return self.probe_leaf(cx, value);
                }
                let out = self.leaf(cx, value);
                return Probed::Out(self.output(parts.start, out.value, out.finished));
            }
            Probed::Out(right) => right,
        };
        let target = match cx.cont {
            Cont::Assign(target) | Cont::Declare(_, target) => target,
            Cont::Value(_) | Cont::Effect(_) => self.fresh_variable("tmp"),
        };
        if let Some(value) = right.value {
            if right.finished == Finished::True {
                self.js.release(&mut self.arena, value);
            } else {
                let statement = self.js.assign(&mut self.arena, target, value);
                self.statements.push(statement);
            }
        }
        let yes = self.statements.since(Self::from(right.stmts.start));
        let default = self.js.boolean(&mut self.arena, !and);
        let no = match cx.cont {
            Cont::Assign(_) => {
                let mark = self.statements.mark();
                let statement = self.js.assign(&mut self.arena, target, default);
                self.statements.push(statement);
                self.statements.since(mark)
            }
            Cont::Declare(..) | Cont::Value(_) | Cont::Effect(_) => {
                // lam_compile.ml:1128-1135: a declared target is `Variable`.
                let kind = if matches!(cx.cont, Cont::Declare(..)) {
                    LetKind::Variable
                } else {
                    LetKind::Strict
                };
                let statement = self.js.declare(&mut self.arena, kind, target, Some(default));
                self.statements.fill(parts.head - 1, statement);
                EMPTY
            }
        };
        let test = if and {
            left
        } else {
            self.js.not(&mut self.arena, left)
        };
        let statement = self.if_statement(test, yes, no);
        self.place(parts.head, statement);
        let value = match cx.cont {
            Cont::Value(_) | Cont::Effect(_) => {
                Some(self.js.var(&mut self.arena, target))
            }
            Cont::Declare(..) | Cont::Assign(_) => None,
        };
        Probed::Out(self.output(parts.start, value, Finished::False))
    }

    /// `realize(Free::Cond, k)` of section 3.6: on the values of the two
    /// branches, or in **A** on their assignments. O(1), plus
    /// `free_effect` and `effect_output` in an effect continuation.
    pub(super) fn realize_conditional(&mut self, cx: Cx, test: B::E, yes: Out<B>, no: Out<B>) -> Out<B> {
        match cx.cont {
            Cont::Effect(Tail::No) => {
                let start = self.statements.mark().start;
                let yes = yes.value.expect("free value");
                let no = no.value.expect("free value");
                self.free_effect(test, yes, no);
                let Probed::Out(out) = self.effect_output(start) else {
                    unreachable!()
                };
                out
            }
            Cont::Assign(target) => {
                // R3, C:4996: the branches were realized for `A(target)`.
                let start = yes.stmts.start;
                let merged = self.merge_assignments(test, target, yes.stmts, no.stmts);
                let statement = self.assignment_statement(target, merged);
                self.statements.trim(Self::from(start));
                self.statements.push(statement);
                self.output(start, None, Finished::False)
            }
            Cont::Value(_) | Cont::Declare(..) | Cont::Effect(Tail::Return(_)) => {
                let yes = yes.value.expect("free value");
                let no = no.value.expect("free value");
                let value = self.js.cond(&mut self.arena, test, yes, no);
                self.leaf(cx, value)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::bir::j::norm;

    fn pooled_if(b: &mut crate::bir::Bir, test: crate::bir::NodeId, yes: Vec<crate::bir::NodeId>, no: Vec<crate::bir::NodeId>) -> crate::bir::NodeId {
        let yes = b.lists.push(&yes);
        let no = b.lists.push(&no);
        norm::js3_simplify_if(b, test, yes, no)
    }

    use super::super::oracle_tests::compare;
    use super::*;
    use crate::bir::{bridge, bridge_j};
    use crate::ident::IdentFlags;
    use crate::js_ir::BinOp;
    use crate::lambda::arena::{Lam, LamArena};
    use crate::lambda::lam_constant::Constant;
    use crate::lambda::lam_primitive::Primitive;
    use crate::lambda::{ApInfo, ApplyStatus, FunctionAttribute, LamLoc};

    // Level-L shapes. Every oracle test lowers its shape in the five
    // continuations, probed and direct, against the legacy functions.
    fn var(a: &mut LamArena, name: &str, stamp: i32) -> Lam {
        a.var(Ident::new(name, stamp, IdentFlags::NONE))
    }
    fn int(a: &mut LamArena, i: i32) -> Lam {
        a.const_(Constant::Int { i, comment: None })
    }
    fn unit(a: &mut LamArena) -> Lam {
        a.const_(Constant::JsUndefined { is_unit: true })
    }
    /// A call: a value with an effect and no statement.
    fn effect(a: &mut LamArena, stamp: i32) -> Lam {
        let callee = var(a, "effect", stamp);
        let info = ApInfo {
            loc: LamLoc::NONE,
            status: ApplyStatus::InferFull,
        };
        a.apply_raw(callee, &[], info)
    }
    /// `let binding = null; body`: a form that needs a statement.
    fn bound(a: &mut LamArena, stamp: i32, body: Lam) -> Lam {
        let value = a.const_(Constant::JsNull);
        a.let_(
            LetKind::Strict,
            Ident::new("binding", stamp, IdentFlags::NONE),
            value,
            body,
        )
    }
    fn if_(a: &mut LamArena, stamp: i32, yes: Lam, no: Lam) -> Lam {
        let condition = var(a, "condition", stamp);
        a.if_raw(condition, yes, no)
    }
    fn short(a: &mut LamArena, and: bool, left: Lam, right: Lam) -> Lam {
        let op = if and {
            Primitive::Psequand
        } else {
            Primitive::Psequor
        };
        a.prim_raw(op, &[left, right], LamLoc::NONE)
    }
    fn check(build: impl FnOnce(&mut LamArena) -> Lam) {
        let mut a = LamArena::new();
        let root = build(&mut a);
        compare(a, root);
    }

    #[test]
    fn r1_r2_r3_both_free() {
        check(|a| {
            let (yes, no) = (int(a, 1), int(a, 2));
            if_(a, 1, yes, no)
        });
    }
    #[test]
    fn r1_r2_r3_statement_in_then() {
        check(|a| {
            let yes = int(a, 1);
            let (yes, no) = (bound(a, 2, yes), int(a, 2));
            if_(a, 1, yes, no)
        });
    }
    #[test]
    fn r1_r2_r3_statement_in_else() {
        check(|a| {
            let no = int(a, 2);
            let (yes, no) = (int(a, 1), bound(a, 2, no));
            if_(a, 1, yes, no)
        });
    }
    #[test]
    fn r1_r2_r3_statements_in_both() {
        check(|a| {
            let (yes, no) = (int(a, 1), int(a, 2));
            let (yes, no) = (bound(a, 2, yes), bound(a, 3, no));
            if_(a, 1, yes, no)
        });
    }
    #[test]
    fn r1_r2_free_sequence_is_a_comma_and_r3_assigns_in_statements() {
        check(|a| {
            let (head, one) = (effect(a, 2), int(a, 1));
            let (yes, no) = (a.seq_raw(head, one), int(a, 2));
            if_(a, 1, yes, no)
        });
    }
    #[test]
    fn r1_r2_r3_test_with_statements() {
        check(|a| {
            let test = var(a, "condition", 1);
            let test = bound(a, 2, test);
            let (yes, no) = (int(a, 1), int(a, 2));
            a.if_raw(test, yes, no)
        });
        check(|a| {
            let test = var(a, "condition", 1);
            let test = bound(a, 2, test);
            let yes = int(a, 1);
            let (yes, no) = (bound(a, 3, yes), int(a, 2));
            a.if_raw(test, yes, no)
        });
    }
    #[test]
    fn nested_conditionals_free_and_not() {
        for statement in [false, true] {
            for then_position in [false, true] {
                check(|a| {
                    let mut inner = int(a, 3);
                    if statement {
                        inner = bound(a, 9, inner);
                    }
                    let two = int(a, 2);
                    let inner = if_(a, 2, two, inner);
                    let one = int(a, 1);
                    if then_position {
                        if_(a, 1, inner, one)
                    } else {
                        if_(a, 1, one, inner)
                    }
                });
            }
        }
    }
    #[test]
    fn three_deep_chains_with_statements_at_each_level() {
        for then_position in [false, true] {
            check(|a| {
                let mut root = int(a, 0);
                root = bound(a, 10, root);
                for level in 1..4 {
                    let other = int(a, level);
                    let other = bound(a, 10 + level, other);
                    root = if then_position {
                        if_(a, level, root, other)
                    } else {
                        if_(a, level, other, root)
                    };
                }
                root
            });
        }
    }
    #[test]
    fn conditional_as_binding_argument_and_sequence_head() {
        check(|a| {
            let yes = int(a, 1);
            let (yes, no) = (bound(a, 3, yes), int(a, 2));
            let value = if_(a, 1, yes, no);
            let id = Ident::new("x", 4, IdentFlags::NONE);
            let body = a.var(id);
            a.let_(LetKind::Strict, id, value, body)
        });
        check(|a| {
            let (yes, no) = (effect(a, 2), effect(a, 3));
            let head = if_(a, 1, yes, no);
            let tail = int(a, 1);
            a.seq_raw(head, tail)
        });
    }

    #[test]
    fn r4_step1_neither_branch_has_an_effect() {
        check(|a| {
            let (yes, no) = (int(a, 1), int(a, 2));
            if_(a, 1, yes, no)
        });
    }
    #[test]
    fn r4_step1_both_branches_have_effects() {
        check(|a| {
            let (yes, no) = (effect(a, 2), effect(a, 3));
            if_(a, 1, yes, no)
        });
    }
    #[test]
    fn r4_step1_only_then_has_an_effect() {
        check(|a| {
            let (yes, no) = (effect(a, 2), int(a, 2));
            if_(a, 1, yes, no)
        });
    }
    #[test]
    fn r4_step1_only_else_has_an_effect() {
        check(|a| {
            let (yes, no) = (int(a, 1), effect(a, 3));
            if_(a, 1, yes, no)
        });
    }
    #[test]
    fn r4_step2_then_is_free_without_effects() {
        check(|a| {
            let no = effect(a, 3);
            let (yes, no) = (int(a, 1), bound(a, 4, no));
            if_(a, 1, yes, no)
        });
    }
    #[test]
    fn r4_step3_else_is_free_without_effects() {
        check(|a| {
            let yes = effect(a, 2);
            let (yes, no) = (bound(a, 4, yes), int(a, 2));
            if_(a, 1, yes, no)
        });
    }
    #[test]
    fn r4_step4_free_branch_with_an_effect_beside_statements() {
        check(|a| {
            let no = effect(a, 3);
            let (yes, no) = (effect(a, 2), bound(a, 4, no));
            if_(a, 1, yes, no)
        });
    }
    #[test]
    fn r4_step4_both_branches_need_statements() {
        check(|a| {
            let (yes, no) = (effect(a, 2), effect(a, 3));
            let (yes, no) = (bound(a, 4, yes), bound(a, 5, no));
            if_(a, 1, yes, no)
        });
    }

    /// `throw exception`: a branch that ends in a terminal statement.
    fn raise(a: &mut LamArena, stamp: i32) -> Lam {
        let exception = var(a, "exception", stamp);
        a.prim_raw(Primitive::Praise, &[exception], LamLoc::NONE)
    }
    fn not(a: &mut LamArena, value: Lam) -> Lam {
        a.prim_raw(Primitive::Pnot, &[value], LamLoc::NONE)
    }

    #[test]
    fn negated_test_swaps_the_branches_in_every_row() {
        for statement in [false, true] {
            check(|a| {
                let test = var(a, "condition", 1);
                let test = not(a, test);
                let (mut yes, no) = (int(a, 1), int(a, 2));
                if statement {
                    yes = bound(a, 2, yes);
                }
                a.if_raw(test, yes, no)
            });
            check(|a| {
                let test = var(a, "condition", 1);
                let test = not(a, test);
                let (mut yes, mut no) = (effect(a, 2), effect(a, 3));
                if statement {
                    yes = bound(a, 4, yes);
                    no = bound(a, 5, no);
                }
                a.if_raw(test, yes, no)
            });
        }
    }
    #[test]
    fn r4_step4_then_ends_in_throw() {
        check(|a| {
            let (head, yes) = (effect(a, 2), raise(a, 3));
            let yes = a.seq_raw(head, yes);
            let no = effect(a, 4);
            let no = bound(a, 5, no);
            if_(a, 1, yes, no)
        });
    }
    #[test]
    fn branches_that_throw_in_every_row() {
        for statement in [false, true] {
            for then_position in [false, true] {
                check(|a| {
                    let thrown = raise(a, 2);
                    let mut other = int(a, 1);
                    if statement {
                        other = bound(a, 3, other);
                    }
                    if then_position {
                        if_(a, 1, thrown, other)
                    } else {
                        if_(a, 1, other, thrown)
                    }
                });
            }
        }
        check(|a| {
            let (yes, no) = (raise(a, 2), raise(a, 3));
            if_(a, 1, yes, no)
        });
    }

    #[test]
    fn r5_step0_trivial_unit_branches_of_a_unit_function() {
        for spine in [false, true] {
            check(|a| {
                let id = Ident::new("condition", 1, IdentFlags::NONE);
                let condition = a.var(id);
                let (mut yes, mut no) = (unit(a), unit(a));
                if spine {
                    let pure = int(a, 1);
                    yes = a.seq_raw(pure, yes);
                    no = bound(a, 2, no);
                }
                let body = a.if_raw(condition, yes, no);
                let attr = FunctionAttribute {
                    return_unit: true,
                    ..Default::default()
                };
                a.function_(1, &[id], body, attr, LamLoc::NONE)
            });
        }
    }
    #[test]
    fn r5_step0_needs_both_branches_trivial() {
        check(|a| {
            let id = Ident::new("condition", 1, IdentFlags::NONE);
            let condition = a.var(id);
            let (head, tail) = (effect(a, 2), unit(a));
            let (yes, no) = (a.seq_raw(head, tail), unit(a));
            let body = a.if_raw(condition, yes, no);
            let attr = FunctionAttribute {
                return_unit: true,
                ..Default::default()
            };
            a.function_(1, &[id], body, attr, LamLoc::NONE)
        });
    }
    #[test]
    fn r5_step1_effects_before_one_return_fold_to_commas() {
        check(|a| {
            let (first, second) = (effect(a, 2), effect(a, 3));
            let (yes, no) = (unit(a), unit(a));
            let (yes, no) = (a.seq_raw(first, yes), a.seq_raw(second, no));
            if_(a, 1, yes, no)
        });
    }
    #[test]
    fn r5_step2_both_free() {
        check(|a| {
            let (yes, no) = (effect(a, 2), int(a, 2));
            if_(a, 1, yes, no)
        });
    }
    #[test]
    fn r5_step3_else_is_one_return() {
        // The block is the whole output and is unnested.
        check(|a| {
            let yes = int(a, 1);
            let (yes, no) = (bound(a, 2, yes), int(a, 2));
            if_(a, 1, yes, no)
        });
        // After the statements of the test it stays one block.
        check(|a| {
            let test = var(a, "condition", 1);
            let test = bound(a, 3, test);
            let yes = int(a, 1);
            let (yes, no) = (bound(a, 2, yes), int(a, 2));
            a.if_raw(test, yes, no)
        });
    }
    #[test]
    fn r5_step3_then_ends_in_return() {
        check(|a| {
            let no = int(a, 2);
            let (yes, no) = (int(a, 1), bound(a, 2, no));
            if_(a, 1, yes, no)
        });
        check(|a| {
            let (yes, no) = (int(a, 1), int(a, 2));
            let (yes, no) = (bound(a, 2, yes), bound(a, 3, no));
            if_(a, 1, yes, no)
        });
        check(|a| {
            let test = var(a, "condition", 1);
            let test = bound(a, 4, test);
            let (yes, no) = (int(a, 1), int(a, 2));
            let (yes, no) = (bound(a, 2, yes), bound(a, 3, no));
            a.if_raw(test, yes, no)
        });
    }
    #[test]
    fn r6_free_conditionals_accept_a_tail_continuation() {
        let mut a = LamArena::new();
        let (yes, no) = (int(&mut a, 1), int(&mut a, 2));
        let conditional = if_(&mut a, 1, yes, no);
        let (left, right) = (var(&mut a, "left", 2), var(&mut a, "right", 3));
        let circuit = short(&mut a, true, left, right);
        for root in [conditional, circuit] {
            let input = bridge::import_lambda(&a, root).unwrap();
            let node = input.root;
            let mut state = State::new(input);
            let named = Ret::Named {
                loop_: Some(LoopRef(0)),
                in_catch: false,
            };
            for cont in [
                Cont::Effect(Tail::Return(named)),
                Cont::Value(Tail::Return(named)),
            ] {
                let output = state.probe(Cx::new(cont), node).unwrap();
                let out = state.realize(Cx::new(cont), output);
                assert_eq!(out.finished, if matches!(cont, Cont::Effect(_)) { Finished::True } else { Finished::False });
            }
        }
    }

    // Section 3.7: each test covers the rows V, D, A, E and R.
    #[test]
    fn short_circuit_with_a_free_right_operand() {
        for and in [false, true] {
            check(|a| {
                let (left, right) = (var(a, "left", 1), var(a, "right", 2));
                short(a, and, left, right)
            });
            check(|a| {
                let (left, right) = (var(a, "left", 1), effect(a, 2));
                short(a, and, left, right)
            });
        }
    }
    #[test]
    fn short_circuit_whose_right_operand_needs_statements() {
        for and in [false, true] {
            check(|a| {
                let (left, right) = (var(a, "left", 1), var(a, "right", 2));
                let right = bound(a, 3, right);
                short(a, and, left, right)
            });
        }
    }
    #[test]
    fn short_circuit_whose_left_operand_needs_statements() {
        for and in [false, true] {
            for statement in [false, true] {
                check(|a| {
                    let (left, mut right) = (var(a, "left", 1), var(a, "right", 2));
                    let left = bound(a, 3, left);
                    if statement {
                        right = bound(a, 4, right);
                    }
                    short(a, and, left, right)
                });
            }
        }
    }
    #[test]
    fn short_circuits_nest_in_each_other_and_in_conditionals() {
        for and in [false, true] {
            for statement in [false, true] {
                check(|a| {
                    let (first, second) = (var(a, "first", 1), var(a, "second", 2));
                    let mut third = var(a, "third", 3);
                    if statement {
                        third = bound(a, 4, third);
                    }
                    let inner = short(a, !and, second, third);
                    short(a, and, first, inner)
                });
                check(|a| {
                    let (left, mut right) = (var(a, "left", 2), var(a, "right", 3));
                    if statement {
                        right = bound(a, 4, right);
                    }
                    let test = short(a, and, left, right);
                    let (yes, no) = (int(a, 1), int(a, 2));
                    a.if_raw(test, yes, no)
                });
                check(|a| {
                    let (left, mut right) = (var(a, "left", 2), var(a, "right", 3));
                    if statement {
                        right = bound(a, 4, right);
                    }
                    let yes = short(a, and, left, right);
                    let no = a.const_(Constant::JsFalse);
                    if_(a, 1, yes, no)
                });
            }
        }
    }

    #[test]
    fn conditional_branch_temporaries_preserve_legacy_names() {
        check(|a| {
            let callee = var(a, "callee", 2);
            let argument = effect(a, 3);
            let id = Ident::new("tmp", 4, IdentFlags::NONE);
            let value = a.const_(Constant::JsNull);
            let body = a.var(id);
            let binding = a.let_(LetKind::Strict, id, value, body);
            let info = ApInfo {
                loc: LamLoc::NONE,
                status: ApplyStatus::InferFull,
            };
            let yes = a.apply_raw(callee, &[argument, binding], info);
            let no = a.const_(Constant::JsFalse);
            if_(a, 1, yes, no)
        });
    }

    #[test]
    fn q2_conditional_loop_keeps_the_loop_boundary() {
        let mut a = LamArena::new();
        let loop_test = a.const_(Constant::JsTrue);
        let loop_body = unit(&mut a);
        let loop_ = a.while_(loop_test, loop_body);
        let one = int(&mut a, 1);
        let (yes, no) = (a.seq_raw(loop_, one), int(&mut a, 2));
        let root = if_(&mut a, 1, yes, no);
        super::super::oracle_tests::compare(a, root);
    }

    #[test]
    fn q5_nested_rec_in_a_conditional_matches_legacy() {
        let mut a = LamArena::new();
        let id = Ident::new("nested", 2, IdentFlags::NONE);
        let body = a.const_(Constant::JsTrue);
        let function = a.function_(0, &[], body, Default::default(), LamLoc::NONE);
        let yes = a.var(id);
        let yes = a.letrec(&[(id, function)], yes);
        let no = a.const_(Constant::JsFalse);
        let root = if_(&mut a, 1, yes, no);
        super::super::oracle_tests::compare(a, root);
    }

    // Level-J rule tests. The lowering cannot yet produce a constant test,
    // `break` or `continue`; the rules that read them, and every rule of
    // J-S3 on runs, are tested on statements built by hand, against J-S3 on
    // vectors.
    struct Hand {
        state: State<'static>,
        vars: [VarId; 4],
        /// The variable `l` declares in the then list and in the else list.
        declared: [VarId; 2],
        side: usize,
    }
    impl Hand {
        fn new() -> Self {
            let mut a = LamArena::new();
            let root = a.const_(Constant::JsNull);
            let mut state = State::new(bridge::import_lambda(&a, root).unwrap());
            let vars = ["c", "d", "x", "y"].map(|name| state.fresh_variable(name));
            let declared = ["m", "n"].map(|name| state.fresh_variable(name));
            Self {
                state,
                vars,
                declared,
                side: 0,
            }
        }
        fn var(&mut self, index: usize) -> NodeId {
            self.state.pure_expression(
                View::Var {
                    var: self.vars[index],
                },
                0,
            )
        }
        fn assign(&mut self, index: usize) -> NodeId {
            let one = crate::bir::j::plain::int(&mut self.state.arena, 1);
            crate::bir::j::assign(&mut self.state.arena, self.vars[index], one)
        }
        /// 0: `c`; 1: `!c`; 2: `true`; 3: `false`; 4: `x = 1` (an effect).
        fn test(&mut self, kind: u8) -> NodeId {
            match kind {
                0 => self.var(0),
                1 => {
                    let value = self.var(0);
                    self.state.arena.new_node(View::JNot { value }, 0)
                }
                2 | 3 => crate::bir::j::plain::boolean(&mut self.state.arena, kind == 2),
                _ => {
                    let (left, right) = (self.var(2), self.var(3));
                    self.state
                        .arena
                        .new_node(View::JBin { left, right }, BinOp::Eq as u16)
                }
            }
        }
        /// r: `return y`; e: `x = 1`; f: `y = 1`; l: `let m = c`; t: `throw x`;
        /// b: `break`; k: `continue`; o: `{}`; i: `if (d) { x = 1 }`;
        /// j: `if (d) { x = 1 } else { y = 1 }`.
        fn statement(&mut self, kind: char) -> NodeId {
            match kind {
                'r' => {
                    let value = self.var(3);
                    crate::bir::j::return_value(&mut self.state.arena, value)
                }
                'e' => self.assign(2),
                'f' => self.assign(3),
                'l' => {
                    let value = self.var(0);
                    let var = self.declared[self.side];
                    crate::bir::j::declare(&mut self.state.arena, LetKind::Strict, var, value)
                }
                't' => {
                    let value = self.var(2);
                    self.state.arena.new_node(View::SThrow { value }, 0)
                }
                'b' => self.state.arena.new_node(View::SBreak { label: None }, 0),
                'k' => self
                    .state
                    .arena
                    .new_node(View::SContinue { label: None }, 0),
                'o' => {
                    let list = self.state.arena.lists.push(&[]);
                    self.state.arena.explicit_block_from_list(list)
                }
                'i' | 'j' => {
                    let test = self.var(1);
                    let yes = self.assign(2);
                    let yes = self.state.arena.lists.push(&[yes]);
                    let no = if kind == 'j' {
                        vec![self.assign(3)]
                    } else {
                        vec![]
                    };
                    let no = self.state.arena.lists.push(&no);
                    // Both blocks as given: no rule of J-S3.
                    let then_ = self.state.arena.block_from_list(yes);
                    let else_ = self.state.arena.block_from_list(no);
                    self.state.arena.new_node(View::SIf { condition: test, then_, else_: Some(else_) }, 0)
                }
                _ => unreachable!(),
            }
        }
        fn list(&mut self, side: usize, kinds: &str) -> Vec<NodeId> {
            self.side = side;
            kinds.chars().map(|kind| self.statement(kind)).collect()
        }
        fn run(&mut self, side: usize, kinds: &str) -> Span {
            self.side = side;
            let mark = self.state.statements.mark();
            for kind in kinds.chars() {
                let statement = self.statement(kind);
                let slot = self.state.statements.mark().start;
                self.state.statements.push(crate::bir::j::rows::Rows::stmt_from_node(statement));
                if kind == 'o' {
                    self.state.statements.note_empty_block(slot, statement.0);
                }
            }
            self.state.statements.since(mark)
        }
        fn text(mut self, value: Option<NodeId>) -> String {
            let value = value.unwrap_or_else(|| self.state.pure_expression(View::JUndefined, 0));
            let out = self.state.output(0, Some(crate::bir::lower::out::of_row(value)), Finished::False);
            let lowered = self.state.complete(Cx::effect(), Probed::Out(out));
            lowered
                .program
                .arena
                .validate(Some(lowered.program.root))
                .unwrap();
            let program = bridge_j::export_js(&lowered.program).unwrap();
            crate::js_ir::print_deps_program_with_directives_and_options(
                &program,
                None,
                &[],
                false,
                false,
                false,
            )
        }
    }

    const LISTS: [&str; 16] = [
        "", "r", "e", "f", "l", "er", "le", "ef", "et", "eb", "ek", "i", "j", "o", "or", "eo",
    ];

    /// J-S3 on vectors: the statement `norm::js3_simplify_if` builds.
    fn reference(test: u8, yes: &str, no: &str) -> String {
        let mut hand = Hand::new();
        let (yes, no) = (hand.list(0, yes), hand.list(1, no));
        let test = hand.test(test);
        let statement = pooled_if(&mut hand.state.arena, test, yes, no);
        hand.state.statements.push(crate::bir::j::rows::Rows::stmt_from_node(statement));
        hand.text(None)
    }

    #[test]
    fn if_in_place_then_block_is_simplify_if_for_every_rule() {
        for test in 0..5 {
            for yes in LISTS {
                for no in LISTS {
                    for swapped in [false, true] {
                        let mut hand = Hand::new();
                        let head = hand.state.statements.reserve();
                        // A free branch realized late lies above the other.
                        let (yes_run, no_run) = if swapped {
                            let no_run = hand.run(1, no);
                            (hand.run(0, yes), no_run)
                        } else {
                            let yes_run = hand.run(0, yes);
                            (yes_run, hand.run(1, no))
                        };
                        let condition = hand.test(test);
                        hand.state.if_in_place(head, crate::bir::lower::out::of_row(condition), yes_run, no_run);
                        hand.state.block_statement(head);
                        assert_eq!(
                            hand.text(None),
                            reference(test, yes, no),
                            "test {test}, then {yes:?}, else {no:?}, swapped {swapped}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn if_statement_is_simplify_if_for_every_rule() {
        for test in 0..5 {
            for yes in LISTS {
                for no in LISTS {
                    let mut hand = Hand::new();
                    let (yes_run, no_run) = (hand.run(0, yes), hand.run(1, no));
                    let condition = hand.test(test);
                    let statement = hand.state.if_statement(crate::bir::lower::out::of_row(condition), yes_run, no_run);
                    hand.state.statements.push(statement);
                    assert_eq!(
                        hand.text(None),
                        reference(test, yes, no),
                        "test {test}, then {yes:?}, else {no:?}"
                    );
                }
            }
        }
    }

    /// C:4884 compile_if_effect_block steps 4 on two blocks, written with
    /// J-S3 on vectors: the guard is one statement, the other branch follows.
    fn effect_reference(yes: &str, no: &str) -> String {
        let mut hand = Hand::new();
        let (then_, else_) = (hand.list(0, yes), hand.list(1, no));
        let test = hand.test(0);
        let arena = &mut hand.state.arena;
        let statements = if no == "r" {
            let test = norm::je8_not(arena, test);
            let mut statements = vec![pooled_if(arena, test, else_, vec![])];
            statements.extend(then_);
            statements
        } else if yes.ends_with(['r', 't', 'b', 'k']) {
            let mut statements = vec![pooled_if(arena, test, then_, vec![])];
            statements.extend(else_);
            statements
        } else {
            vec![pooled_if(arena, test, then_, else_)]
        };
        for statement in statements {
            hand.state.statements.push(crate::bir::j::rows::Rows::stmt_from_node(statement));
        }
        hand.text(None)
    }

    fn effect_rule(yes: &str, no: &str) {
        let mut hand = Hand::new();
        let head = hand.state.statements.reserve();
        let branch = |hand: &mut Hand, side: usize, kinds: &str| {
            Probed::Out(Out {
                stmts: hand.run(side, kinds),
                value: None,
                finished: Finished::False,
            })
        };
        let (then_, else_) = (branch(&mut hand, 0, yes), branch(&mut hand, 1, no));
        let test = hand.test(0);
        let parts = Parts { start: 0, head, folds: true };
        let Probed::Out(out) =
            hand.state
                .effect_conditional(Cx::effect(), parts, crate::bir::lower::out::of_row(test), then_, else_)
        else {
            unreachable!()
        };
        assert_eq!(
            hand.text(out.value.map(crate::bir::lower::out::row)),
            effect_reference(yes, no),
            "then {yes:?}, else {no:?}"
        );
    }

    #[test]
    fn r4_step4_else_is_exactly_one_return() {
        for yes in ["le", "er", "et", "lef"] {
            effect_rule(yes, "r");
        }
    }
    #[test]
    fn r4_step4_then_ends_in_return_throw_break_or_continue() {
        for yes in ["er", "et", "eb", "ek", "ler"] {
            for no in ["le", "ef", "er", "lef"] {
                effect_rule(yes, no);
            }
        }
    }
    #[test]
    fn r4_step4_otherwise_one_conditional_statement() {
        for yes in ["le", "ef", "lef"] {
            for no in ["le", "ef", "er"] {
                effect_rule(yes, no);
            }
        }
    }

    // Step counts (section 7.4): 10,000 nested constructs, each L node read
    // once and each statement written and copied a constant number of times.
    fn steps(
        cont: u8,
        nodes: usize,
        build: impl FnOnce(&mut LamArena) -> Lam,
    ) -> (usize, usize, usize) {
        let mut a = LamArena::new();
        let root = build(&mut a);
        let input = bridge::import_lambda(&a, root).unwrap();
        let root = input.root;
        let mut state = State::new(input);
        let target = state.fresh_variable("result");
        let cx = match cont {
            0 => Cx::value(),
            1 => Cx::assign(target),
            2 => Cx::declare(LetKind::Strict, target),
            3 => Cx::effect(),
            _ => Cx::returning(),
        };
        let probed = state.probe(cx, root).unwrap();
        let out = state.realize(cx, probed);

        assert_eq!(state.source_steps, nodes, "each L node is read once");
        let counts = (
            state.statements.pushed,
            state.statements.copied,
            state.statements.scanned,
        );
        // The validator walks a nested tree once per level: it checks the
        // small inputs, the step counts check the large ones.
        if nodes <= 5_000 {
            let lowered = state.complete(cx, Probed::Out(out));
            lowered
                .program
                .arena
                .validate(Some(lowered.program.root))
                .unwrap();
        }
        counts
    }

    const DEPTH: i32 = 10_000;

    /// `if (c1) t else if (c2) t else ... else { let binding = null; -1 }`,
    /// or the same chain through the then branches.
    fn chain(a: &mut LamArena, depth: i32, then_position: bool, statement_arm: bool) -> Lam {
        let mut root = int(a, -1);
        root = bound(a, 1, root);
        for level in 0..depth {
            let mut arm = int(a, level);
            if statement_arm {
                arm = bound(a, depth + 2 + level, arm);
            }
            root = if then_position {
                if_(a, level + 2, root, arm)
            } else {
                if_(a, level + 2, arm, root)
            };
        }
        root
    }

    #[test]
    fn ten_thousand_nested_conditionals_are_linear_in_every_continuation() {
        for levels in [100, DEPTH] {
            let depth = levels as usize;
            for cont in 0..5 {
                for then_position in [false, true] {
                    for statement_arm in [false, true] {
                        let nodes = 3 * depth + 3 + if statement_arm { 2 * depth } else { 0 };
                        let (pushed, copied, scanned) = steps(cont, nodes, |a| {
                            chain(a, levels, then_position, statement_arm)
                        });
                        assert!(pushed <= 5 * depth + 5, "statements written: {pushed}");
                        assert!(copied <= 5 * depth + 5, "statements copied: {copied}");
                        assert!(scanned <= 8 * depth + 8, "slots skipped: {scanned}");
                    }
                }
            }
        }
    }

    #[test]
    fn the_else_chain_of_the_return_regression_is_linear() {
        // If(c1, 1, If(c2, 2, ... Let(Strict, x, null, -1))): the shape whose
        // return continuation copied 50,035,000 statements at this depth
        // when each level rebuilt the list of the levels below it.
        let depth = DEPTH as usize;
        let counts =
            [0, 1, 4].map(|cont| steps(cont, 3 * depth + 3, |a| chain(a, DEPTH, false, false)));
        let [value, assign, returning] = counts;
        // (written, copied to a list, holes and dead ranges skipped)
        assert_eq!(value, (2 * depth + 3, 2 * depth + 1, 0));
        assert_eq!(assign, (2 * depth + 2, 2 * depth + 1, 0));
        assert_eq!(returning, (2 * depth + 2, depth, 2 * depth));
    }

    #[test]
    fn ten_thousand_nested_short_circuits_are_linear_in_every_continuation() {
        for levels in [100, DEPTH] {
            let depth = levels as usize;
            for cont in 0..5 {
                for and in [false, true] {
                    for statement in [false, true] {
                        let nodes = 2 * depth + 1 + if statement { 2 } else { 0 };
                        let (pushed, copied, scanned) = steps(cont, nodes, |a| {
                            let mut root = var(a, "right", 1);
                            if statement {
                                root = bound(a, 2, root);
                            }
                            for level in 0..levels {
                                let left = var(a, "left", level + 3);
                                root = short(a, and, left, root);
                            }
                            root
                        });
                        assert!(pushed <= 4 * depth + 5, "statements written: {pushed}");
                        assert!(copied <= 4 * depth + 5, "statements copied: {copied}");
                        assert!(scanned <= 8 * depth + 8, "slots skipped: {scanned}");
                    }
                }
            }
        }
    }

    #[test]
    fn r5_step0_reads_each_spine_node_once() {
        // 10,000 conditionals in a unit function, each branch a pure
        // sequence spine of two nodes ending in the unit value.
        let mut a = LamArena::new();
        let mut body = unit(&mut a);
        for level in 0..DEPTH {
            let mut arms = [unit(&mut a), unit(&mut a)];
            for arm in &mut arms {
                let pure = int(&mut a, level);
                *arm = a.seq_raw(pure, *arm);
            }
            let conditional = if_(&mut a, level + 1, arms[0], arms[1]);
            body = a.seq_raw(conditional, body);
        }
        let attr = FunctionAttribute {
            return_unit: true,
            ..Default::default()
        };
        let root = a.function_(0, &[], body, attr.clone(), LamLoc::NONE);
        let input = bridge::import_lambda(&a, root).unwrap();
        let root = input.root;
        let mut state = State::new(input);
        state.probe(Cx::value(), root).unwrap();
        assert_eq!(state.spine_steps, 0, "an effect continuation has no step 0");
        let mut a = LamArena::new();
        let mut body = unit(&mut a);
        for level in 0..DEPTH {
            let pure = int(&mut a, level);
            body = a.seq_raw(pure, body);
        }
        let other = unit(&mut a);
        let body = if_(&mut a, 1, body, other);
        let root = a.function_(0, &[], body, attr, LamLoc::NONE);
        let input = bridge::import_lambda(&a, root).unwrap();
        let root = input.root;
        let mut state = State::new(input);
        state.probe(Cx::value(), root).unwrap();
        assert_eq!(state.spine_steps, 2);
        // Only the test was lowered: the conditional, its test, the function.
        assert_eq!(state.source_steps, 3);
    }

    #[test]
    fn r5_forty_thousand_nodes_cost_one_flag_read() {
        let mut a = LamArena::new();
        let mut body = unit(&mut a);
        for level in 0..20_000 {
            let pure = int(&mut a, level);
            body = a.seq_raw(pure, body);
        }
        let mut input = bridge::import_lambda(&a, body).unwrap();
        input.arena.validate(Some(input.root)).unwrap();
        let root = input.root;
        let flags = input.arena.node(root).flags();
        input.arena.nodes[root.index()].set_flags(NodeFlags(flags.0 ^ NodeFlags::TRIVIAL_UNIT));
        assert_eq!(input.arena.validate(Some(root)), Err("stale trivial unit flag".into()));
        input.arena.nodes[root.index()].set_flags(flags);
        let mut state = State::new(input);
        assert!(state.trivial_unit(root));
        assert_eq!(state.spine_steps, 1);
    }

    #[test]
    fn conditional_sizes() {
        use std::mem::size_of;
        assert_eq!(size_of::<Kind>(), 1);
        assert_eq!(size_of::<Target>(), 8);
        assert_eq!(size_of::<Conditional>(), 24);
        assert_eq!(size_of::<Parts>(), 12);
        assert_eq!(size_of::<Cx>(), 32);
    }
}
