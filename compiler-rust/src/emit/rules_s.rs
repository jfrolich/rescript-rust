//! The rules on statements, J-S1 to J-S5 and J-M14 of BACKEND_LOWERING 6, over
//! the builder's handles (THREE_TREES 11.4, "T6i: the rules on statements").
//!
//! A rule consumes its operands, as in `emit/rules_e.rs`. A list goes from one
//! statement into another whole ([`Builder::nested`]): its statements are read,
//! and move only where one before them goes or a guard comes.
//! Nothing here recurses.
#![cfg_attr(not(test), expect(dead_code, reason = "the lowering calls it (T6v)"))]
use super::builder::{Builder, J, Kind, List, Row, S, block_at, flag, recycle};
use super::builder_program::Case;
use super::builder_shape::Scalar;
use super::rules_e::{Ground, is_op};
use super::rules_logic::is_trivial;
use crate::js_ir::op::BinOp;
use oxc_ast::ast::*;
use oxc_span::{GetSpan, GetSpanMut, SPAN};
use oxc_syntax::node::NodeId;

/// The branches [`Builder::if_head`] works on: lists in flight here, runs of
/// its statement stack in the lowering, where a branch that is kept stays
/// where it was lowered.
pub(crate) trait Runs<'a> {
    /// A branch.
    type Run: Copy;
    /// `run` without its empty blocks.
    fn trim(&mut self, b: &mut Builder<'a>, run: Self::Run) -> Self::Run;
    /// A branch without a statement. O(1).
    fn empty(&mut self) -> Self::Run;
    /// The row of the last statement. O(1).
    fn last(&mut self, b: &Builder<'a>, run: Self::Run) -> Option<Row>;
    /// The row of the statement of a branch that has one. O(1).
    fn only(&mut self, b: &Builder<'a>, run: Self::Run) -> Option<Row>;
    /// Release the statements of `run`.
    fn release(&mut self, b: &mut Builder<'a>, run: Self::Run, ground: &mut impl Ground);
    /// The statements of `run` as a list. One move per statement.
    fn take(&mut self, b: &mut Builder<'a>, run: Self::Run) -> List;
}

/// What [`Builder::if_head`] leaves: a statement, and the branch after it,
/// which was not moved.
pub(crate) struct IfHead<'a, R> {
    pub statement: Option<S<'a>>,
    pub tail: R,
}

/// The test and the branches [`Builder::if_head`] leaves undecided.
type Undecided<'a, R> = (J<'a>, R, R);

/// Two lists that are compared, from the first pair not looked at yet on. With
/// the size and the alignment of the vector it is kept in ([`recycle`]).
#[derive(Clone, Copy)]
#[repr(align(8))]
struct Lined(List, List);

/// The branches of [`Builder::if_rule`].
struct Lists;
impl<'a> Runs<'a> for Lists {
    type Run = List;
    /// One step per statement; those behind an empty block move up.
    fn trim(&mut self, b: &mut Builder<'a>, list: List) -> List {
        b.trim(list)
    }
    fn empty(&mut self) -> List {
        List::EMPTY
    }
    fn last(&mut self, b: &Builder<'a>, list: List) -> Option<Row> {
        b.last_row(list)
    }
    fn only(&mut self, b: &Builder<'a>, list: List) -> Option<Row> {
        (list.len() == 1).then(|| b.row_at(list, 0))
    }
    fn release(&mut self, b: &mut Builder<'a>, list: List, ground: &mut impl Ground) {
        b.release_list(list, |given| ground.released(given));
    }
    fn take(&mut self, _: &mut Builder<'a>, list: List) -> List {
        list
    }
}

/// Whether `row` leaves the list it ends (`js_stmt_make.ml:193`).
fn leaves(row: Row) -> bool {
    matches!(row.kind, Kind::Return | Kind::Throw | Kind::Continue | Kind::Break)
}

/// The id of the label of a `break`, whose text is not written yet.
fn label(node: &BreakStatement<'_>) -> Option<NodeId> {
    node.label.as_ref().map(|label| label.node_id.get())
}

impl<'a> Builder<'a> {
    /// List `index` of `stmt`, which has it, where it is. O(1).
    fn list_in(&self, stmt: &Statement<'a>, index: usize) -> List {
        self.nested_at(block_at(stmt, index).expect("a list of the statement"))
    }

    fn is_empty_block(&self, statement: &S<'a>) -> bool {
        statement.row.kind == Kind::Block && self.list_in(&statement.stmt, 0).is_empty()
    }

    /// J-S1 (`js_stmt_make.ml:47`, `exp`): the statement of a value used for its
    /// effect. A number or `undefined` beside a comma says nothing; one that is
    /// the value is an empty block. One step per comma taken away.
    pub fn exp_rule(&mut self, mut value: J<'a>, ground: &mut impl Ground) -> S<'a> {
        while let Some([first, second]) = self.parts_of_seq(&value)
            && (is_trivial(first) || is_trivial(second))
        {
            value = self.keep_operand(value, usize::from(is_trivial(first)), ground);
        }
        if is_trivial(value.row) {
            self.drop_value(value, ground);
            return self.block(List::EMPTY);
        }
        self.exp(value)
    }

    /// J-M14 (`js_output.ml:65`, `block_with_opt_expr`): the statement of a value
    /// used for its effect, none for a pure one. A comma is one statement, which
    /// the seal splits. That of [`Builder::exp_rule`], or of the release.
    pub fn effect_rule(&mut self, mut value: J<'a>, ground: &mut impl Ground) -> Option<S<'a>> {
        // `STRICT`: the lowering says it of a value it knows to be pure. Who puts
        // an operand in the value later writes it again before this
        // (`a_purity_is_written_again_before_an_effect_is_dropped`).
        if value.row.has(flag::STRICT) {
            self.drop_value(value, ground);
            return None;
        }
        self.effect_value(&mut value);
        Some(self.exp_rule(value, ground))
    }

    /// The assignment of `(x.f = y, undefined)` takes the location of the pair:
    /// for its effect a store is the assignment alone
    /// (`lam_compile_primitive.ml:30`, `ensure_value_unit`). O(1).
    pub fn effect_value(&mut self, value: &mut J<'a>) {
        let place = value.expr.span();
        let Some([first, second]) = self.parts_of_seq(value) else { return };
        if place == SPAN || !is_op(first, BinOp::Eq) || second.kind != Kind::Undefined || second.aux != 0 {
            return;
        }
        let Expression::SequenceExpression(node) = &mut value.expr else { unreachable!("a sequence") };
        if node.expressions[0].span() == SPAN {
            *node.expressions[0].span_mut() = place;
        }
    }

    /// J-S2 (`js_stmt_make.ml:39`, `block`): the only statement of `list`, that
    /// of a block that is alone too, or a block. One step per block taken away,
    /// and one per statement when a block is made.
    pub fn block_rule(&mut self, list: List) -> S<'a> {
        if list.len() != 1 {
            return self.block(list);
        }
        let mut statement = self.take(list, 0);
        while statement.row.kind == Kind::Block && self.list_in(&statement.stmt, 0).len() == 1 {
            let inner = self.take_body(&mut statement, 0);
            statement = self.take(inner, 0);
        }
        statement
    }

    /// J-S5 (`js_output.ml:77`, `unnest_block`): the statements of a block that is
    /// alone in `list`. One step per such block.
    pub fn unnest_rule(&mut self, mut list: List) -> List {
        while list.len() == 1 && self.row_at(list, 0).kind == Kind::Block {
            let mut block = self.take(list, 0);
            list = self.take_body(&mut block, 0);
        }
        list
    }

    /// J-S4 (`js_stmt_make.ml:78` and `:132`, `int_switch` and `string_switch`): a
    /// switch on a literal is the statements of its clause, or of the default,
    /// without the `break` they end in. Else [`Builder::switch`]. One step per
    /// clause up to the one found, and those of the releases. Panics on a literal
    /// that has no clause in a switch without a default.
    pub fn switch_rule<'t>(
        &mut self,
        scrutinee: J<'a>,
        cases: impl ExactSizeIterator<Item = Case<'t>> + Clone,
        actions: List,
        header: u32,
        string: bool,
        ground: &mut impl Ground,
    ) -> S<'a> {
        let row = scrutinee.row;
        let is_known = if string { row.kind == Kind::Str } else { row.int().is_some() };
        if !is_known {
            return self.switch(scrutinee, cases, actions, header, string);
        }
        let mut default = None;
        let mut found = None;
        for (index, case) in cases.enumerate() {
            self.steps += 1;
            let is_it = match case.test {
                None => {
                    default = Some(index);
                    false
                }
                Some(Scalar::Int(key)) => row.int().is_some_and(|value| i64::from(value) == key),
                Some(Scalar::String(key)) => row.kind == Kind::Str && ground.text(row.payload) == key,
                Some(_) => false,
            };
            if is_it {
                found = Some(index);
                break;
            }
        }
        let found = found.or(default).expect("a literal that no clause of its switch is for");
        self.drop_value(scrutinee, ground);
        let mut kept = self.take(actions, found);
        for index in (0..actions.len()).filter(|index| *index != found) {
            let dropped = self.take(actions, index);
            self.release_statement(dropped, |given| ground.released(given));
        }
        let mut body = self.take_body(&mut kept, 0);
        if let Some(last) = body.len().checked_sub(1)
            && matches!(&self.statement_at(body, last).stmt, Statement::BreakStatement(node) if node.label.is_none())
        {
            self.take(body, last);
            body = body.part(0, last);
        }
        self.block_rule(body)
    }

    /// `list` without its empty blocks. One step per statement; those behind an
    /// empty block move up.
    fn trim(&mut self, list: List) -> List {
        let mut kept = 0;
        for index in 0..list.len() {
            self.steps += 1;
            if self.is_empty_block(self.statement_at(list, index)) {
                self.take(list, index);
                continue;
            }
            if kept != index {
                let statement = self.take(list, index);
                self.put(list, kept, statement);
            }
            kept += 1;
        }
        list.part(0, kept)
    }

    /// The arms of J-S3 (`js_stmt_make.ml:240`, `if_`) that read no more of a
    /// branch than its first and last statement: a known test, a negation, a
    /// branch without a statement, two `return`s, and a branch that leaves, which
    /// becomes a guard before the other. `None` when none of them applies, and
    /// then `test`, `then` and `otherwise` are what is left to decide.
    ///
    /// One turn per `!` taken away. The branch kept is not read, but for its
    /// empty blocks ([`Runs::trim`]).
    pub fn if_head<R: Runs<'a>>(
        &mut self,
        runs: &mut R,
        test: J<'a>,
        then: R::Run,
        otherwise: R::Run,
        ground: &mut impl Ground,
    ) -> Result<IfHead<'a, R::Run>, Undecided<'a, R::Run>> {
        let (then, otherwise) = (runs.trim(self, then), runs.trim(self, otherwise));
        self.if_ends(runs, test, then, otherwise, None, ground)
    }

    /// [`Builder::if_head`] of two branches without empty blocks. `flags` holds
    /// those of their statements, when they are known: a guard is made of one of
    /// them without a look at it. One turn per `!` taken away.
    fn if_ends<R: Runs<'a>>(
        &mut self,
        runs: &mut R,
        mut test: J<'a>,
        mut then: R::Run,
        mut otherwise: R::Run,
        flags: Option<u16>,
        ground: &mut impl Ground,
    ) -> Result<IfHead<'a, R::Run>, Undecided<'a, R::Run>> {
        loop {
            self.steps += 1;
            let (first, last) = (runs.last(self, then), runs.last(self, otherwise));
            if test.row.kind == Kind::Bool {
                let (kept, dropped) = if test.row.aux == 1 { (then, otherwise) } else { (otherwise, then) };
                self.drop_value(test, ground);
                runs.release(self, dropped, ground);
                let statement = runs.last(self, kept).is_none().then(|| self.block(List::EMPTY));
                return Ok(IfHead { statement, tail: kept });
            }
            if last.is_some() && test.row.kind == Kind::Not {
                test = self.under_not(test.expr);
                std::mem::swap(&mut then, &mut otherwise);
                continue;
            }
            let Some(first) = first else {
                if last.is_some() {
                    test = self.not_rule(test);
                    std::mem::swap(&mut then, &mut otherwise);
                    continue;
                }
                // `PURE` is written again as the `STRICT` of `effect_rule`.
                let statement = if test.row.has(flag::PURE) {
                    self.drop_value(test, ground);
                    self.block(List::EMPTY)
                } else {
                    self.exp_rule(test, ground)
                };
                return Ok(IfHead { statement: Some(statement), tail: then });
            };
            let returns = |row: Option<Row>| row.is_some_and(|row| row.kind == Kind::Return);
            let (statement, tail) = if returns(runs.only(self, otherwise)) {
                if returns(runs.only(self, then)) {
                    let [yes, no] = [then, otherwise].map(|run| {
                        let list = runs.take(self, run);
                        self.value_of(list)
                    });
                    let value = self.cond_rule(test, yes, no, ground);
                    (self.return_(value), runs.empty())
                } else {
                    let test = self.not_rule(test);
                    let guard = runs.take(self, otherwise);
                    (self.if_known(test, guard, List::EMPTY, flags), then)
                }
            } else if leaves(first) {
                let guard = runs.take(self, then);
                (self.if_known(test, guard, List::EMPTY, flags), otherwise)
            } else {
                return Err((test, then, otherwise));
            };
            return Ok(IfHead { statement: Some(statement), tail });
        }
    }

    /// [`Builder::if_`], with the flags of the statements of both lists when they
    /// are known.
    fn if_known(&mut self, test: J<'a>, then: List, otherwise: List, flags: Option<u16>) -> S<'a> {
        match flags {
            Some(flags) => self.if_with(test, then, otherwise, flags),
            None => self.if_(test, then, otherwise),
        }
    }

    /// [`Builder::if_head`] on lists in flight.
    #[cfg(test)]
    pub fn if_head_of_lists(
        &mut self,
        test: J<'a>,
        then: List,
        otherwise: List,
        ground: &mut impl Ground,
    ) -> Result<IfHead<'a, List>, Undecided<'a, List>> {
        self.if_head(&mut Lists, test, then, otherwise, ground)
    }

    /// The value of the only statement of `list`.
    fn value_of(&mut self, list: List) -> J<'a> {
        let statement = self.take(list, 0);
        self.take_value(statement)
    }

    /// J-S3 (`js_stmt_make.ml:240`, `if_`), its arms in order.
    ///
    /// One turn per `!` and per `if` that is joined with the one around it. A
    /// turn compares two branches until they differ, one of which goes when they do
    /// not. The branches of an inner `if` are not looked at again otherwise: they
    /// lost their empty blocks when it was made, and its row has their flags. So
    /// `n` ifs that join around `m` statements cost `n + m`.
    pub fn if_rule(&mut self, mut test: J<'a>, then: List, otherwise: List, ground: &mut impl Ground) -> S<'a> {
        let [mut then, mut otherwise] = [then, otherwise].map(|list| self.trim(list));
        // Those of the statements of both branches, once an inner `if` told them.
        let mut flags = None;
        loop {
            (test, then, otherwise) = match self.if_ends(&mut Lists, test, then, otherwise, flags, ground) {
                Ok(IfHead { statement: Some(statement), tail }) if tail.is_empty() => return statement,
                Ok(IfHead { statement: Some(statement), tail }) => {
                    let mark = self.stage_mark();
                    self.stage(statement);
                    for index in 0..tail.len() {
                        let statement = self.take(tail, index);
                        self.stage(statement);
                    }
                    let list = self.list(mark);
                    return self.block(list);
                }
                Ok(IfHead { statement: None, tail }) => return self.block_rule(tail),
                Err(rest) => rest,
            };
            let [inner, other] = [then, otherwise].map(|list| (list.len() == 1).then(|| self.row_at(list, 0).kind));
            if inner == Some(Kind::Exp) && other == Some(Kind::Exp) {
                let one_name = self.writes_one_name(then, otherwise, ground);
                let (mut yes, mut no) = (self.value_of(then), self.value_of(otherwise));
                if !one_name {
                    let value = self.cond_rule(test, yes, no, ground);
                    return self.exp_rule(value, ground);
                }
                self.unpack_rev(yes);
                let name = self.pop();
                yes = self.pop();
                no = self.keep_operand(no, 1, ground);
                let value = self.cond_rule(test, yes, no, ground);
                let value = self.bin(BinOp::Eq, name, value);
                return self.exp_rule(value, ground);
            }
            // `if (a) { if (b) { x } else { y } } else { y }` is
            // `if (a && b) { x } else { y }`; with `x` below, `a && !b`.
            if inner == Some(Kind::If)
                && let Some(shared) = self.shared_list(then, otherwise, [1, 0], ground)
            {
                self.release_list(otherwise, |given| ground.released(given));
                let (nested, lists, held) = self.take_if(then);
                flags = Some(held);
                let nested = if shared == 0 { self.not_rule(nested) } else { nested };
                test = self.and_rule(test, nested, ground);
                (then, otherwise) = (lists[1 - shared], lists[shared]);
                continue;
            }
            // `if (a) { x } else { if (b) { x } else { y } }` is
            // `if (a || b) { x } else { y }`; with `y` above, `a || !b`.
            if other == Some(Kind::If)
                && let Some(shared) = self.shared_list(otherwise, then, [0, 1], ground)
            {
                let (nested, lists, held) = self.take_if(otherwise);
                // `then` is equal to one of `lists`, so its flags are in `held`.
                flags = Some(held);
                self.release_list(lists[shared], |given| ground.released(given));
                let nested = if shared == 1 { self.not_rule(nested) } else { nested };
                test = self.or_rule(test, nested, ground);
                otherwise = lists[1 - shared];
                continue;
            }
            return self.if_known(test, then, otherwise, flags);
        }
    }

    /// Whether the only statements of two lists assign to one variable. An
    /// assignment to a field stays in its branch; to a name the unit does not
    /// bind there is none ([`Builder::assigned`]). O(1).
    fn writes_one_name(&self, then: List, otherwise: List, ground: &impl Ground) -> bool {
        let written = |list| match &self.statement_at(list, 0).stmt {
            Statement::ExpressionStatement(node) => {
                let target = self.assigned(&node.expression, self.row(&node.expression))?;
                Some(self.rows[target as usize].payload)
            }
            _ => None,
        };
        written(then).zip(written(otherwise)).is_some_and(|(x, y)| ground.is_one_variable(x, y))
    }

    /// The test and the two lists of the `if` that is alone in `list`, and its
    /// flags, which hold those of their statements. O(1). J-S3 made the `if`, or
    /// what made it left no empty block in its lists.
    fn take_if(&mut self, list: List) -> (J<'a>, [List; 2], u16) {
        let mut statement = self.take(list, 0);
        let lists = [0, 1].map(|index| self.take_body(&mut statement, index));
        debug_assert!(
            lists.iter().all(|list| (0..list.len()).all(|at| !self.is_empty_block(self.statement_at(*list, at)))),
            "an `if` with an empty block in a branch"
        );
        let flags = statement.row.flags;
        let Statement::IfStatement(node) = statement.stmt else { unreachable!("an if") };
        let expr = node.unbox().test;
        (J { row: self.row(&expr), expr }, lists, flags)
    }

    /// The list of the `if` alone in `nested` that is `other`, `lists` asked in
    /// order.
    fn shared_list(&mut self, nested: List, other: List, lists: [usize; 2], ground: &impl Ground) -> Option<usize> {
        let (mut statements, mut values) = (recycle(std::mem::take(&mut self.scratch.order)), recycle(std::mem::take(&mut self.tasks)));
        let mut steps = 0;
        let nested = &self.statement_at(nested, 0).stmt;
        let found = lists.into_iter().find(|index| {
            statements.clear();
            let list = self.list_in(nested, *index);
            if list.len() != other.len() {
                return false;
            }
            statements.push(Lined(list, other));
            self.are_equal(&mut statements, &mut values, ground, &mut steps)
        });
        statements.clear();
        (self.scratch.order, self.tasks) = (recycle(statements), recycle(values));
        self.steps += steps as u64;
        found
    }

    /// Whether the pairs of lists of one length in `statements` are equal as the rules compare them
    /// (`js_analyzer.ml`, `eq_statement`): most statements are unequal to
    /// themselves. One step per pair, and [`Builder::equal`]'s; it stops at the
    /// first that differs.
    fn are_equal<'s>(
        &'s self,
        statements: &mut Vec<Lined>,
        values: &mut Vec<(&'s Expression<'a>, &'s Expression<'a>)>,
        ground: &impl Ground,
        steps: &mut usize,
    ) -> bool {
        while let Some(Lined(x, y)) = statements.pop() {
            if x.is_empty() {
                continue;
            }
            *steps += 1;
            let pair = (&self.statement_at(x, 0).stmt, &self.statement_at(y, 0).stmt);
            statements.push(Lined(x.part(1, x.len() - 1), y.part(1, y.len() - 1)));
            let same = match pair {
                (Statement::ExpressionStatement(x), Statement::ExpressionStatement(y)) => {
                    self.is_one_value(&x.expression, &y.expression, ground, values, steps)
                }
                (Statement::ReturnStatement(x), Statement::ReturnStatement(y)) => {
                    let [x, y] = [x, y].map(|node| node.argument.as_ref().expect("a return with its value"));
                    self.is_one_value(x, y, ground, values, steps)
                }
                (Statement::DebuggerStatement(_), Statement::DebuggerStatement(_)) => true,
                (Statement::BreakStatement(x), Statement::BreakStatement(y)) => label(x) == label(y),
                (x @ Statement::BlockStatement(_), y @ Statement::BlockStatement(_)) => {
                    let [x, y] = [x, y].map(|stmt| self.list_in(stmt, 0));
                    statements.push(Lined(x, y));
                    x.len() == y.len()
                }
                _ => false,
            };
            if !same {
                return false;
            }
        }
        true
    }
}

const _: () = assert!(std::mem::size_of::<Lined>() == 16 && std::mem::align_of::<Lined>() == 8);
