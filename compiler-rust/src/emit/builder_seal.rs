//! The seal (THREE_TREES 11.4, "T6e: the print forms"): one pass down a
//! finished unit, after its names are known, that gives every statement and
//! every expression the form it is printed in.
//!
//! The pass goes from a node to its parts and holds what it has still to
//! visit in one vector ([`Task`]); nothing recurses. What a decision needs of
//! the place a node stands in comes with the task (the list is the unit's, a
//! function's body, the indentation), never from a parent.
//!
//! An expression is entered only when its row has a flag of [`Walk::mask`].
//! The body of a function literal is a list by header, so a function is
//! visited once, where its literal is found.
use super::builder::{Builder, INHERITED, J, Kind, List, Row, S, block_at, chains, flag, is_strict_equality, is_zero, nests, recycle, var};
use super::builder_jsx::through_some_mut;
use super::builder_equal::Shared;
use super::builder_program::{Arrow, fun};
use super::builder_shape::{argument_value_mut, element_value_mut, is_row, property_value_mut};
use super::raw::RawContext;
use crate::js_ir::op::{BinOp, UsedStats};
use crate::js_ir::printer;
use oxc_allocator::Vec as ArenaVec;
use oxc_ast::ast::*;
use oxc_span::{GetSpan, GetSpanMut, SPAN, Span};
use oxc_syntax::{
    node::NodeId,
    operator::{BinaryOperator, LogicalOperator, UnaryOperator},
};

/// What the seal asks of the unit it seals. Each answer is O(1).
pub(crate) trait Unit {
    /// The printed name of a variable; of a JavaScript global its own.
    fn name(&self, variable: u32) -> &str;
    /// The text of a label.
    fn label(&self, label: u32) -> &str;
    /// Whether the call of this information is of a ReScript function with
    /// as many arguments as it has parameters.
    fn is_full_call(&self, info: u32) -> bool;
    /// The first parameter of the method of this header, when its body reads
    /// it.
    fn this(&self, header: u32) -> Option<u32>;
    /// Whether the block of this tag information is a list cell, whose
    /// fields OCaml does not indent.
    fn is_cons(&self, info: u32) -> bool;
    /// Whether two ids of the lowering stand for equal things, as OCaml's `=`
    /// compares them.
    fn is_one(&self, what: Shared, left: u32, right: u32) -> bool;
    /// Whether two nodes, given by their spans, have one position in the
    /// source, or both have none.
    fn is_one_position(&self, left: Span, right: Span) -> bool {
        left == right
    }
}

/// Where a list stands, as bits.
mod place {
    /// The unit's own statements, and those of a block spliced among them.
    pub const TOP: u8 = 1 << 0;
    /// The body of a function: its last statement is the last thing done.
    pub const TAIL: u8 = 1 << 1;
    /// The function returns the unit value.
    pub const UNIT: u8 = 1 << 2;
}

/// The bit of a [`Task::Expression`]'s level that says it is below the target
/// of a member read.
const MEMBER: u8 = 1 << 7;

/// [`Row::payload`] of a chain [`Builder::turn`] made: what stands in it are
/// operands OCaml has in two nodes, so it is no `x === null || x === undefined`.
const TURNED: u32 = 1;

/// What is still to be visited, with its levels of indentation. 16 bytes.
enum Task<'s, 'a> {
    /// With its level (`js_dump.ml`, `expression ~level`) and [`MEMBER`].
    Expression(&'s mut Expression<'a>, u32, u8),
    Child(&'s mut JSXChild<'a>, u32),
    /// With its [`place`].
    List(&'s mut ArenaVec<'a, Statement<'a>>, u32, u8),
}

/// How a statement stands in its list.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Stands {
    Here,
    /// It prints nothing.
    Out,
    /// Its statements take its place.
    Spliced,
    /// A `;` follows it.
    Loop,
}

/// The pass over one unit.
struct Walk<'s, 'a> {
    tasks: Vec<Task<'s, 'a>>,
    /// An expression with none of these flags is in print form.
    mask: u16,
}

impl<'s, 'a> Walk<'s, 'a> {
    /// `expr` is visited when something at or below it needs it. One step.
    fn expression(&mut self, b: &mut Builder<'a>, expr: &'s mut Expression<'a>, indent: u32, level: u8) {
        b.steps += 1;
        if b.row(expr).flags & self.mask != 0 {
            self.tasks.push(Task::Expression(expr, indent, level));
        }
    }

    /// An argument of a call at `level`, a level deeper when the call is all
    /// that stands before a member read (`printer::call_argument_needs_extra_group_indent`).
    fn argument(&mut self, b: &mut Builder<'a>, expr: &'s mut Expression<'a>, indent: u32, level: u8) {
        let spread = b.row(expr).kind == Kind::Spread;
        let deeper = is_first_target(indent, level) && b.is_wide(expr);
        self.expression(b, expr, indent + u32::from(deeper), level & MEMBER | if spread { 3 } else { 0 });
    }
}

/// Whether an expression at `level` is a target without anything around it.
fn is_first_target(indent: u32, level: u8) -> bool {
    level == 15 && indent == 0
}

/// The two operands of a binary or logical expression. O(1).
pub(super) fn sides<'s, 'a>(expr: &'s mut Expression<'a>) -> (&'s mut Expression<'a>, &'s mut Expression<'a>) {
    match expr {
        Expression::LogicalExpression(node) => {
            let node = &mut **node;
            (&mut node.left, &mut node.right)
        }
        Expression::BinaryExpression(node) => {
            let node = &mut **node;
            (&mut node.left, &mut node.right)
        }
        _ => unreachable!("a chain that is no binary expression"),
    }
}

/// The block that is a part of a statement. O(1).
fn block<'s, 'a>(stmt: &'s mut Statement<'a>) -> &'s mut BlockStatement<'a> {
    let Statement::BlockStatement(node) = stmt else { unreachable!("the body of a statement is a block") };
    node
}

/// Whether a value is a name, which prints nothing as a statement
/// (`js_dump.ml:1236`, `Exp {expression_desc = Var _}`). A name that prints
/// as `globalThis.name` is a member read there. O(1).
fn is_name(row: Row) -> bool {
    match row.kind {
        Kind::Var => row.aux & var::QUALIFIED == 0,
        Kind::Named | Kind::Qualified => true,
        _ => false,
    }
}

/// Whether a value does nothing: `js_stmt_make.ml:47`, `exp`. O(1).
fn is_trivial(row: Row) -> bool {
    matches!(row.kind, Kind::Number | Kind::Undefined)
}

/// The position `span` of a node goes to `expr`, which is printed at its start:
/// of two positions at one column the outer stays (js_source_map.ml,
/// `add_mapping`). O(1).
fn carry(span: oxc_span::Span, expr: &mut Expression<'_>) {
    if span != SPAN {
        *expr.span_mut() = span;
    }
}

impl<'a> Builder<'a> {
    /// The statements of the unit in print form. `list` is consumed. To be
    /// called once a unit, after the naming: [`Unit::name`] is read, and
    /// `var::QUALIFIED`.
    ///
    /// Cost: four steps per statement, one per operand
    /// of a node that is entered, what the functions named `write_*` count,
    /// and one per operator of a chain that is turned. A list is written once
    /// more only from its first statement that changes it. The vectors are the
    /// builder's: nothing is allocated outside the arena once they have held
    /// as much.
    pub fn seal(&mut self, list: List, unit: &impl Unit) -> List {
        #[cfg(debug_assertions)]
        self.assert_placed(list);
        let mut statements = self.statements_of(list);
        let global = if self.qualified { flag::HAS_GLOBAL } else { 0 };
        let mut walk = Walk { tasks: recycle(std::mem::take(&mut self.tasks)), mask: flag::HAS_FUN | flag::SEAL | flag::JSX | global };
        walk.tasks.push(Task::List(&mut statements, 0, place::TOP));
        while let Some(task) = walk.tasks.pop() {
            match task {
                Task::Expression(expr, indent, level) => self.seal_expression(expr, indent, level, unit, &mut walk),
                Task::Child(child, indent) => self.seal_child(child, indent, unit, &mut walk),
                Task::List(list, indent, place) => self.seal_list(list, indent, place, unit, &mut walk),
            }
        }
        self.tasks = recycle(walk.tasks);
        let mark = self.stage_mark();
        for stmt in statements {
            let row = self.statement_row(&stmt);
            self.stage(S { stmt, row });
        }
        self.list(mark)
    }

    /// The statements of the list of `block`, written into its node, to be
    /// visited. One step per statement.
    pub(super) fn open<'s>(&mut self, block: &'s mut BlockStatement<'a>) -> &'s mut ArenaVec<'a, Statement<'a>> {
        let list = self.take_nested(block.scope_id.get().expect("the list of a block").index() as u32);
        block.body = self.statements_of(list);
        &mut block.body
    }

    /// [`Builder::open`] for a clause: the `break` that ends it goes behind
    /// its statements.
    pub(super) fn open_clause<'s>(&mut self, case: &'s mut SwitchCase<'a>) -> &'s mut ArenaVec<'a, Statement<'a>> {
        let exit = case.consequent.pop();
        let list = self.take_nested(case.node_id.get().index() as u32);
        case.consequent = self.statements_and(list, usize::from(exit.is_some()));
        case.consequent.extend(exit);
        &mut case.consequent
    }

    /// The statements of `list` that are printed, then each in its own form.
    fn seal_list<'s>(
        &mut self,
        list: &'s mut ArenaVec<'a, Statement<'a>>,
        indent: u32,
        place: u8,
        unit: &impl Unit,
        walk: &mut Walk<'s, 'a>,
    ) {
        self.arrange(list, place);
        for stmt in list.iter_mut() {
            self.seal_statement(stmt, indent, place & place::TOP != 0, unit, walk);
        }
    }

    /// Leave out of `list` what prints nothing, put the statements of a block
    /// in its place (`js_dump.ml:1262`, `Block b -> statements top`) and a `;`
    /// after a `while` (`js_dump.ml:1311`). Only the last statement of the list
    /// as it is given is at the end of its function: neither the one before a
    /// `return` that goes (`js_dump.ml:1603`) nor the last of a block. One step
    /// per statement, those of the spliced blocks too.
    fn arrange(&mut self, list: &mut ArenaVec<'a, Statement<'a>>, place: u8) {
        let count = list.len();
        let (mut at, mut stands) = (0, Stands::Here);
        while at < count {
            stands = self.stands(&mut list[at], if at + 1 == count { place } else { 0 });
            if stands != Stands::Here {
                break;
            }
            at += 1;
        }
        if at == count {
            return;
        }
        if at + 1 == count && stands == Stands::Out {
            list.pop();
            return;
        }
        let mut spliced = std::mem::take(&mut self.spliced);
        let rest = list.split_off(at);
        let mut left = rest.len();
        let mut rest = rest.into_iter();
        let mut next = rest.next();
        // The position of a block, and of a statement that prints nothing, is
        // that of the first statement printed from there on: the output has
        // not moved, and of two positions at one place the outer stays
        // (js_dump.ml:1227, js_source_map.ml:180).
        let mut begins = SPAN;
        while let Some(mut stmt) = next {
            if begins != SPAN && matches!(stands, Stands::Here | Stands::Loop) {
                *stmt.span_mut() = std::mem::replace(&mut begins, SPAN);
            }
            match stands {
                Stands::Here => list.push(stmt),
                // It is marked, and prints nothing.
                Stands::Out => {
                    if begins == SPAN {
                        begins = stmt.span();
                    }
                }
                Stands::Loop => list.extend([stmt, Statement::new_empty_statement(SPAN, &self.ast)]),
                Stands::Spliced => {
                    let Statement::BlockStatement(node) = stmt else { unreachable!("a block statement") };
                    let span = node.span;
                    let list = self.take_nested(block_at(&Statement::BlockStatement(node), 0).expect("the list of a block"));
                    // The last is popped first.
                    spliced.extend((0..list.len()).rev().map(|index| self.take(list, index).stmt));
                    if begins == SPAN {
                        begins = span;
                    }
                }
            }
            next = match spliced.pop() {
                Some(mut stmt) => {
                    stands = self.stands(&mut stmt, 0);
                    Some(stmt)
                }
                None => match rest.next() {
                    Some(mut stmt) => {
                        left -= 1;
                        stands = self.stands(&mut stmt, if left == 1 { place } else { 0 });
                        Some(stmt)
                    }
                    None => None,
                },
            };
        }
        self.spliced = spliced;
    }

    /// How `stmt` stands in its list. A declaration nobody reads becomes its
    /// value or goes (`js_dump.ml:1168`); the last statement of a function
    /// loses the `return` or the `else` that returns `undefined`
    /// (`js_dump.ml:1586`, `function_body`). One step.
    fn stands(&mut self, stmt: &mut Statement<'a>, place: u8) -> Stands {
        self.steps += 1;
        let row = self.statement_row(stmt);
        let tail = place & place::TAIL != 0;
        match row.kind {
            Kind::Block => Stands::Spliced,
            Kind::While => Stands::Loop,
            Kind::Declare | Kind::Rest if row.aux >> 2 == UsedStats::DeadPure as u8 => Stands::Out,
            Kind::Declare | Kind::Rest if row.aux >> 2 == UsedStats::DeadNonPure as u8 => match self.value_of_dead(stmt, row) {
                Some(value) => {
                    let span = stmt.span();
                    let stands = self.effect(stmt, value);
                    *stmt.span_mut() = span;
                    stands
                }
                // `js_pass_flatten_and_mark_dead.ml:191`.
                None => Stands::Out,
            },
            Kind::Exp => self.effect_stands(stmt),
            Kind::Return if tail => {
                let Statement::ReturnStatement(node) = stmt else { unreachable!("a return") };
                let mut value = self.row(node.argument.as_ref().expect("a return with its value"));
                if value.kind == Kind::Undefined {
                    Stands::Out
                } else if place & place::UNIT == 0 {
                    Stands::Here
                } else {
                    // `S.exp exp` has no position (js_dump.ml:1601).
                    let mut effect = node.argument.take().expect("a return with its value");
                    // The nesting of the constructors: this comes before a
                    // sequence is made flat.
                    while value.kind == Kind::Seq
                        && let Expression::SequenceExpression(node) = &mut effect
                        && let [first, second] = node.expressions.as_slice()
                        && let (first, second) = (self.row(first), self.row(second))
                        && (is_trivial(first) || is_trivial(second))
                    {
                        self.steps += 1;
                        if !is_trivial(first) {
                            node.expressions.pop();
                        }
                        effect = node.expressions.pop().expect("two parts");
                        value = self.row(&effect);
                    }
                    if is_trivial(value) { Stands::Out } else { self.effect(stmt, effect) }
                }
            }
            Kind::If if tail => {
                if self.only(stmt, 1).is_some_and(|only| self.returns_undefined(&only.stmt))
                {
                    let Statement::IfStatement(node) = stmt else { unreachable!("an if") };
                    node.alternate = None;
                }
                Stands::Here
            }
            _ => Stands::Here,
        }
    }

    /// The one statement of list `index` of `stmt`, when it is one. O(1).
    fn only(&self, stmt: &Statement<'a>, index: usize) -> Option<&S<'a>> {
        let list = self.nested_at(block_at(stmt, index)?);
        (list.len() == 1).then(|| self.statement_at(list, 0))
    }

    /// Whether `stmt` is `return undefined`. O(1).
    fn returns_undefined(&self, stmt: &Statement<'a>) -> bool {
        matches!(stmt, Statement::ReturnStatement(node) if node.argument.as_ref().is_some_and(|value| self.row(value).kind == Kind::Undefined))
    }

    /// The value of a declaration nobody reads. That of a rest pattern takes
    /// the fields out as an expression does.
    fn value_of_dead(&mut self, stmt: &mut Statement<'a>, row: Row) -> Option<Expression<'a>> {
        let Statement::VariableDeclaration(node) = stmt else { unreachable!("a declaration") };
        let declarator = &mut node.declarations[0];
        let value = declarator.init.take()?;
        if row.kind == Kind::Declare {
            return Some(value);
        }
        let BindingPattern::ObjectPattern(pattern) = &mut declarator.id else { unreachable!("a rest declaration") };
        let fields = std::mem::replace(&mut pattern.properties, ArenaVec::new_in(&self.ast));
        let row = self.row(&value);
        Some(self.rest_call(J { expr: value, row }, fields, 0).expr)
    }

    /// `stmt` becomes the expression statement of `value`, under its id.
    fn effect(&mut self, stmt: &mut Statement<'a>, value: Expression<'a>) -> Stands {
        let id = stmt.node_id();
        let row = self.row(&value);
        self.place(row, RawContext::Statement);
        *stmt = Statement::new_expression_statement(SPAN, value, &self.ast);
        stmt.set_node_id(id);
        self.rows[id.index()] = Self::statement(Kind::Exp, row.flags);
        self.effect_stands(stmt)
    }

    /// Whether an expression statement is printed: not a name
    /// (`js_dump.ml:1236`), a string, a template without values, a JSON literal
    /// (`js_dump.ml:1251`) or a raw literal without a comment. O(1).
    fn effect_stands(&self, stmt: &Statement<'a>) -> Stands {
        let Statement::ExpressionStatement(node) = stmt else { unreachable!("an expression statement") };
        let row = self.row(&node.expression);
        let text = matches!(row.kind, Kind::Str | Kind::Json) || (row.kind == Kind::Template && row.aux == 1);
        if text || is_name(row) || self.is_omitted_raw(row) { Stands::Out } else { Stands::Here }
    }

    /// The form of a statement that is printed, and its parts to visit: an
    /// `else` that is an `if` is visited here, so a chain of them is a loop.
    /// One step per `if` of the chain.
    fn seal_statement<'s>(
        &mut self,
        stmt: &'s mut Statement<'a>,
        indent: u32,
        top: bool,
        unit: &impl Unit,
        walk: &mut Walk<'s, 'a>,
    ) {
        // `let self = this`, the `;` of a directive or a `while`, the `break`
        // of a case.
        if stmt.node_id() == NodeId::DUMMY {
            return;
        }
        self.steps += 1;
        self.write_label(stmt, |id| unit.label(id));
        if let Statement::VariableDeclaration(_) = stmt {
            return self.seal_declaration(stmt, indent, top, unit, walk);
        }
        let mut stmt = stmt;
        if let Statement::LabeledStatement(node) = stmt {
            stmt = &mut node.body;
        }
        while let Statement::IfStatement(node) = stmt {
            let node = &mut **node;
            walk.expression(self, &mut node.test, indent + 1, 0);
            walk.tasks.push(Task::List(self.open(block(&mut node.consequent)), indent + 1, 0));
            // `js_dump.ml:1274`: whether there is an `else`, then its form.
            let form = match &mut node.alternate {
                Some(otherwise) => self.otherwise(otherwise),
                None => return,
            };
            match form {
                Else::Omitted => {
                    node.alternate = None;
                    return;
                }
                Else::If(nested) => node.alternate = Some(nested),
                Else::Block => {
                    let otherwise = node.alternate.as_mut().expect("the block");
                    walk.tasks.push(Task::List(self.open(block(otherwise)), indent + 1, 0));
                    return;
                }
            }
            stmt = node.alternate.as_mut().expect("the nested if");
            self.steps += 1;
        }
        match stmt {
            Statement::ExpressionStatement(node) => {
                // `js_dump.ml:1254`: in parentheses, a level deeper.
                let deeper = self.is_grouped(&node.expression);
                // `oxc_codegen` puts an object in parentheses by itself. The
                // function keeps this in the form it is given.
                if let Expression::ArrowFunctionExpression(function) = &mut node.expression {
                    function.pife = true;
                }
                walk.expression(self, &mut node.expression, indent + u32::from(deeper), 0);
            }
            Statement::ReturnStatement(node) => {
                // `js_dump.ml:1488`.
                let undefined = node.argument.as_ref().is_some_and(|value| self.row(value).kind == Kind::Undefined);
                if undefined {
                    node.argument = None;
                }
                if let Some(value) = &mut node.argument {
                    // js_dump.ml:1481: without `expression`.
                    self.unmark_function(value);
                    walk.expression(self, value, indent, 0);
                }
            }
            Statement::ThrowStatement(node) => walk.expression(self, &mut node.argument, indent, 0),
            Statement::WhileStatement(node) => {
                let node = &mut **node;
                // `js_dump.ml:1299`.
                if self.row(&node.test).int() == Some(1) {
                    node.test = Expression::new_boolean_literal(SPAN, true, &self.ast);
                }
                walk.expression(self, &mut node.test, indent + 1, 0);
                walk.tasks.push(Task::List(self.open(block(&mut node.body)), indent + 1, 0));
            }
            Statement::ForStatement(node) => {
                let node = &mut **node;
                Self::each_of_range_mut(&mut node.init, &mut node.test, |value| walk.expression(self, value, indent + 1, 0));
                walk.tasks.push(Task::List(self.open(block(&mut node.body)), indent + 1, 0));
            }
            Statement::ForOfStatement(node) => {
                let node = &mut **node;
                walk.expression(self, &mut node.right, indent + 1, 0);
                walk.tasks.push(Task::List(self.open(block(&mut node.body)), indent + 1, 0));
            }
            Statement::SwitchStatement(node) => {
                let node = &mut **node;
                walk.expression(self, &mut node.discriminant, indent + 1, 0);
                for case in &mut node.cases {
                    walk.tasks.push(Task::List(self.open_clause(case), indent + 2, 0));
                }
            }
            Statement::TryStatement(node) => {
                let node = &mut **node;
                let handler = node.handler.as_mut().map(|handler| &mut handler.body);
                let blocks = [Some(&mut node.block), handler, node.finalizer.as_mut()].into_iter().flatten();
                walk.tasks.extend(blocks.map(|block| Task::List(self.open(block), indent + 1, 0)));
            }
            Statement::BreakStatement(_) | Statement::ContinueStatement(_) | Statement::DebuggerStatement(_) => {}
            _ => unreachable!("a statement in a form the seal does not read"),
        }
    }

    /// The `else` that is the block `stmt` (`js_dump.ml:1274`), before its
    /// list is opened. Omitted comes first: a block without statements holds no
    /// `if`. O(1).
    fn otherwise(&mut self, stmt: &Statement<'a>) -> Else<'a> {
        let mut at = block_at(stmt, 0).expect("the list of a block");
        // The block itself, then a block that is all it holds.
        for inner in [false, true] {
            let list = self.nested_at(at);
            if list.is_empty() {
                return Else::Omitted;
            }
            if list.len() > 1 {
                return Else::Block;
            }
            let only = self.statement_at(list, 0);
            match only.row.kind {
                Kind::If => return Else::If(self.take(list, 0).stmt),
                Kind::Exp if !inner && only.value().is_some_and(|value| is_name(self.row(value))) => return Else::Omitted,
                Kind::Block if !inner => at = block_at(&only.stmt, 0).expect("the list of a block"),
                _ => return Else::Block,
            }
        }
        Else::Block
    }

    /// At the top a function is a declaration (`js_dump.ml:1185`, `Name_top`).
    fn seal_declaration<'s>(
        &mut self,
        stmt: &'s mut Statement<'a>,
        indent: u32,
        top: bool,
        unit: &impl Unit,
        walk: &mut Walk<'s, 'a>,
    ) {
        let declares = self.statement_row(stmt).kind == Kind::Declare;
        let Statement::VariableDeclaration(node) = &mut *stmt else { unreachable!("a declaration") };
        let node = &mut **node;
        let Some(value) = &mut node.declarations[0].init else { return };
        let row = self.row(value);
        if declares && row.kind == Kind::Fun {
            // js_dump.ml:1183: the position of a function is before the `let`,
            // also when its callee is printed for it.
            let span = std::mem::replace(value.span_mut(), SPAN);
            if node.span == SPAN {
                node.span = span;
            }
        }
        if declares && top && row.kind == Kind::Fun {
            let body = self.literal_body(row.payload);
            match self.reduced(value, body, unit) {
                Some(callee) => {
                    *value = callee;
                    *value.span_mut() = SPAN;
                }
                None => {
                    self.open_directive(value, row);
                    let this = if row.aux & fun::METHOD != 0 { unit.this(row.payload) } else { None };
                    self.write_declaration(stmt, this, body);
                    let Statement::FunctionDeclaration(function) = stmt else { unreachable!("just written") };
                    let body = &mut function.body.as_mut().expect("a body").statements;
                    walk.tasks.push(Task::List(body, indent + 1, function_place(row)));
                    return;
                }
            }
        }
        let Statement::VariableDeclaration(node) = stmt else { unreachable!("a declaration") };
        let value = node.declarations[0].init.as_mut().expect("the value");
        walk.expression(self, value, indent, 0);
    }

    /// The function `literal` over `body` is, when it only calls it
    /// (`js_dump.ml:384`, the first case of `pp_function`): the callee of
    /// `return callee(parameters)`, a full call of a ReScript function that is
    /// no parameter. Whether the callee is assigned after its declaration is
    /// not asked: `let top; try { top = two } ...` with a full call of `top` is
    /// reduced. The naming replay takes the same decision
    /// (`bir/lower/names.rs`, `eta_shape`). One step per parameter.
    fn reduced(&mut self, literal: &Expression<'a>, body: List, unit: &impl Unit) -> Option<Expression<'a>> {
        let Expression::ArrowFunctionExpression(function) = literal else { unreachable!("a function literal") };
        if self.row(literal).aux & (fun::METHOD | fun::ASYNC | fun::DIRECTIVE) != 0 || body.len() != 1 {
            return None;
        }
        let statement = self.statement_at(body, 0);
        let value = statement.value().filter(|_| statement.row.kind == Kind::Return)?;
        let call = self.row(value);
        let Expression::CallExpression(node) = value else { return None };
        let callee = self.row(&node.callee);
        let callee_is_name = is_name(callee) && callee.kind != Kind::Named;
        let (parameters, arguments) = (&function.params.items, &node.arguments);
        if call.kind != Kind::Call
            || call.aux != 0
            || !callee_is_name
            || arguments.len() != parameters.len()
            || !unit.is_full_call(call.payload)
        {
            return None;
        }
        for (parameter, argument) in parameters.iter().zip(arguments) {
            let BindingPattern::BindingIdentifier(binder) = &parameter.pattern else { unreachable!("a parameter is a variable") };
            let variable = binder.symbol_id.get().expect("a binder").index() as u32;
            let same = argument.as_expression().is_some_and(|argument| self.is_reference(argument, variable));
            if !same || self.is_reference(&node.callee, variable) {
                return None;
            }
        }
        self.steps += arguments.len() as u64;
        let Statement::ReturnStatement(node) = self.take(body, 0).stmt else { unreachable!("a return") };
        let Some(Expression::CallExpression(node)) = node.unbox().argument else { unreachable!("a call") };
        Some(node.unbox().callee)
    }

    /// The print form of a function literal that is an expression
    /// (`js_dump.ml:378`, `pp_function`).
    fn seal_function<'s>(
        &mut self,
        expr: &'s mut Expression<'a>,
        row: Row,
        indent: u32,
        unit: &impl Unit,
        walk: &mut Walk<'s, 'a>,
    ) {
        let body = self.literal_body(row.payload);
        if let Some(callee) = self.reduced(expr, body, unit) {
            let span = expr.span();
            *expr = callee;
            // The callee is printed without its position (js_dump.ml:384).
            *expr.span_mut() = span;
            self.rows[expr.node_id().index()].aux |= var::LOCATED;
            walk.expression(self, expr, indent, 0);
            return;
        }
        self.open_directive(expr, row);
        if row.aux & fun::METHOD != 0 {
            self.write_method(expr, unit.this(row.payload), body);
            let Expression::FunctionExpression(function) = expr else { unreachable!("just written") };
            let body = &mut function.body.as_mut().expect("a body").statements;
            walk.tasks.push(Task::List(body, indent + 1, function_place(row)));
            return;
        }
        let only = (body.len() == 1).then(|| self.statement_at(body, 0));
        // `js_dump.ml:468`: also after a directive, which is not printed then.
        let empty = only.is_some_and(|only| self.returns_undefined(&only.stmt));
        let value = only.is_some_and(|only| matches!(only.row.kind, Kind::Return | Kind::Exp)) && row.aux & fun::DIRECTIVE == 0;
        if empty {
            self.write_arrow(expr, Arrow::Block(List::EMPTY));
            let Expression::ArrowFunctionExpression(function) = expr else { unreachable!("just written") };
            if let ArrowFunctionBody::FunctionBody(body) = &mut function.body {
                body.directives.clear();
                body.statements.clear();
            }
            return;
        }
        if value {
            let only = self.take(body, 0);
            let value = self.take_value(only);
            self.write_arrow(expr, Arrow::Value(value));
        } else {
            self.write_arrow(expr, Arrow::Block(body));
        }
        let Expression::ArrowFunctionExpression(function) = expr else { unreachable!("just written") };
        match &mut function.body {
            ArrowFunctionBody::FunctionBody(body) => walk.tasks.push(Task::List(&mut body.statements, indent + 1, function_place(row))),
            value => walk.expression(self, value.to_expression_mut(), indent, 0),
        }
    }

    /// The form of `expr` and its operands to visit. The levels are those
    /// of `oxc_codegen`; indentation is read for JSX only.
    fn seal_expression<'s>(
        &mut self,
        expr: &'s mut Expression<'a>,
        indent: u32,
        level: u8,
        unit: &impl Unit,
        walk: &mut Walk<'s, 'a>,
    ) {
        let row = self.row(expr);
        // The body of a function literal says nothing in its row.
        let indent = if row.flags & (flag::JSX | flag::HAS_FUN) == 0 { indent } else { indent + self.own_indent(expr, row, level, unit) };
        match row.kind {
            Kind::Fun => return self.seal_function(expr, row, indent, unit, walk),
            Kind::Jsx => return self.seal_element(expr, indent, level, unit, walk),
            Kind::Var => {
                if row.aux & var::QUALIFIED != 0 {
                    self.qualify(expr, row, unit);
                }
                return;
            }
            // The module under it is no operand.
            Kind::Named | Kind::Qualified | Kind::Json => return,
            Kind::Bin if row.has(flag::SEAL) => self.seal_binary(expr, row, unit),
            Kind::Seq if row.has(flag::SEAL) => self.flatten(expr),
            Kind::Call if row.has(flag::SEAL) => self.write_operator(expr, unit),
            _ => {}
        }
        let member = level & MEMBER;
        match expr {
            Expression::UnaryExpression(node) => {
                // The parentheses the printer writes in `typeof (() => 1)`.
                if let Expression::ArrowFunctionExpression(function) = &mut node.argument {
                    function.pife = true;
                }
                walk.expression(self, &mut node.argument, indent, member | 3);
            }
            Expression::BinaryExpression(_) | Expression::LogicalExpression(_) => {
                let inner = member | if row.kind == Kind::In { 0 } else { 3 };
                let (left, right) = sides(expr);
                walk.expression(self, left, indent, inner);
                walk.expression(self, right, indent, inner);
            }
            Expression::ConditionalExpression(node) => {
                let node = &mut **node;
                walk.expression(self, &mut node.test, indent, member | 3);
                walk.expression(self, &mut node.consequent, indent + 1, member | 3);
                walk.expression(self, &mut node.alternate, indent + 1, member | 3);
            }
            Expression::SequenceExpression(node) => {
                node.expressions.iter_mut().for_each(|part| walk.expression(self, part, indent, member))
            }
            Expression::StaticMemberExpression(node) => {
                let tag = row.kind == Kind::Dot && row.aux == 1;
                walk.expression(self, &mut node.object, indent + u32::from(tag), 15 | if tag { member } else { MEMBER });
            }
            Expression::ComputedMemberExpression(node) => {
                let node = &mut **node;
                if row.kind == Kind::Index {
                    walk.expression(self, &mut node.object, indent + 1, member | 15);
                    walk.expression(self, &mut node.expression, indent + 2, member);
                } else {
                    walk.expression(self, &mut node.object, indent, 15 | MEMBER);
                }
            }
            Expression::AssignmentExpression(node) => {
                let node = &mut **node;
                match &mut node.left {
                    AssignmentTarget::StaticMemberExpression(target) => walk.expression(self, &mut target.object, indent, 15 | MEMBER),
                    AssignmentTarget::ComputedMemberExpression(target) => {
                        let target = &mut **target;
                        walk.expression(self, &mut target.object, indent, 15 | MEMBER);
                        walk.expression(self, &mut target.expression, indent, member);
                    }
                    // The lowering assigns to variables of its own only.
                    AssignmentTarget::AssignmentTargetIdentifier(target) => {
                        let row = self.rows[target.node_id.get().index()];
                        assert!(row.kind != Kind::Var || row.aux & var::QUALIFIED == 0, "an assignment to a JavaScript global");
                    }
                    _ => unreachable!("an assignment target no constructor of the builder makes"),
                }
                walk.expression(self, &mut node.right, indent, member);
            }
            Expression::CallExpression(node) => {
                let node = &mut **node;
                // `js_dump.ml:636`: a function that is called stands in
                // parentheses.
                if let Expression::ArrowFunctionExpression(function) = &mut node.callee {
                    function.pife = true;
                }
                match &mut node.callee {
                    callee if is_row(callee) => walk.expression(self, callee, indent, member | 15),
                    // `callee.apply`.
                    Expression::StaticMemberExpression(apply) => walk.expression(self, &mut apply.object, indent, member | 15),
                    _ => {}
                }
                let level = if row.kind == Kind::Call { level } else { member };
                // js_dump.ml:641: the only argument, without `expression`. A
                // `Some` that is a call prints as one (js_dump.ml:862).
                if matches!(row.kind, Kind::Call | Kind::Optional)
                    && let [argument] = &mut node.arguments[..]
                    && let Some(value) = argument.as_expression_mut()
                {
                    self.unmark_function(value);
                }
                for argument in node.arguments.iter_mut() {
                    walk.argument(self, argument_value_mut(argument), indent, level);
                }
            }
            Expression::NewExpression(node) => {
                let node = &mut **node;
                walk.expression(self, &mut node.callee, indent, member | 16);
                for argument in node.arguments.iter_mut() {
                    walk.argument(self, argument_value_mut(argument), indent, level);
                }
            }
            Expression::ParenthesizedExpression(node) => walk.expression(self, &mut node.expression, indent, level),
            Expression::AwaitExpression(node) => walk.expression(self, &mut node.argument, indent, member | 3),
            Expression::ArrayExpression(node) => {
                node.elements.iter_mut().for_each(|element| walk.expression(self, element_value_mut(element), indent, member))
            }
            Expression::ObjectExpression(node) => {
                node.properties.iter_mut().for_each(|entry| walk.expression(self, property_value_mut(entry), indent, member))
            }
            Expression::TemplateLiteral(node) => node.expressions.iter_mut().for_each(|value| walk.expression(self, value, indent, member)),
            Expression::TaggedTemplateExpression(node) => {
                let node = &mut **node;
                walk.expression(self, &mut node.tag, indent, member);
                node.quasi.expressions.iter_mut().for_each(|value| walk.expression(self, value, indent, member));
            }
            _ => unreachable!("an expression with a flag and no operand: {:?}", row.kind),
        }
    }

    /// Take the position of a function literal away where it is printed
    /// without `expression`, which marks it. O(1).
    fn unmark_function(&self, value: &mut Expression<'a>) {
        if self.row(value).kind == Kind::Fun {
            *value.span_mut() = SPAN;
        }
    }

    /// The levels of indentation `expr` puts around all of itself. O(1), and
    /// one read per entry of an object.
    fn own_indent(&self, expr: &Expression<'a>, row: Row, level: u8, unit: &impl Unit) -> u32 {
        u32::from(match (row.kind, expr) {
            (Kind::Cond, _) => level & !MEMBER > 2,
            (Kind::Array, _) => true,
            (Kind::BlockLit, _) => !unit.is_cons(self.shape(row).info),
            (Kind::Object, Expression::ObjectExpression(node)) => !node.properties.iter().all(ObjectPropertyKind::is_spread),
            _ => false,
        })
    }

    /// Whether an argument is printed on several lines wherever it stands
    /// (`printer::call_argument_needs_extra_group_indent`). O(1), and one read
    /// per `Some` around it.
    fn is_wide(&self, mut expr: &Expression<'a>) -> bool {
        while let (Row { kind: Kind::Optional, .. }, Expression::ParenthesizedExpression(node)) = (self.row(expr), expr) {
            expr = &node.expression;
        }
        match (self.row(expr).kind, expr) {
            (Kind::Object, _) => true,
            (Kind::Array, Expression::ArrayExpression(node)) => node.elements.len() > 1,
            _ => false,
        }
    }

    /// Whether an expression statement of `expr` is in parentheses
    /// (`js_dump.ml:219`, `exp_need_paren`; a block literal does not get here,
    /// rule F2), or is under a `Some` and would be no JavaScript without them.
    /// One read per `Some`.
    fn is_grouped(&self, expr: &Expression<'a>) -> bool {
        let mut value = expr;
        while let (Row { kind: Kind::Optional, .. }, Expression::ParenthesizedExpression(node)) = (self.row(value), value) {
            value = &node.expression;
        }
        let some = !std::ptr::eq(value, expr);
        match (self.row(value).kind, value) {
            (Kind::Fun, _) => !some || self.row(value).aux & fun::METHOD != 0,
            (Kind::Object, Expression::ObjectExpression(node)) => !some || node.properties.len() > 1,
            (Kind::Object | Kind::Json, _) => !some,
            _ if some => false,
            (Kind::Call, Expression::CallExpression(node)) => self.row(&node.callee).kind == Kind::Raw,
            _ => false,
        }
    }

    /// The print form of a binary operation the constructor or a substitution
    /// marked. O(1), and what [`Builder::turn`] costs.
    fn seal_binary(&mut self, expr: &mut Expression<'a>, row: Row, unit: &impl Unit) {
        if chains(row) {
            if row.payload != TURNED && self.is_nullish_pair(expr, unit) {
                let (test, _) = sides(expr);
                let (target, _) = sides(test);
                let target = std::mem::replace(target, Expression::new_null_literal(SPAN, &self.ast));
                let null = Expression::new_null_literal(SPAN, &self.ast);
                let test = Expression::new_binary_expression(SPAN, target, BinaryOperator::Equality, null, &self.ast);
                self.rewrite(expr, test);
                return;
            }
            self.turn(expr, row, unit);
            return;
        }
        if row.aux == BinOp::Minus as u8 {
            let (left, right) = sides(expr);
            if is_zero(self.row(left)) {
                let value = std::mem::replace(right, Expression::new_null_literal(SPAN, &self.ast));
                let value = self.negation(value);
                self.rewrite(expr, value);
            }
        }
    }

    /// `expr` is written as `form`, under its id. O(1).
    fn rewrite(&self, expr: &mut Expression<'a>, form: Expression<'a>) {
        let (id, span) = (expr.node_id(), expr.span());
        *expr = form;
        expr.set_node_id(id);
        *expr.span_mut() = span;
    }

    /// Whether the `||` of `expr` is `x === null || x === undefined`, in
    /// either order, which is one test (`js_dump.ml:811`, `when e1 = e2`).
    /// O(1), and [`Builder::is_one_tree`] of the two targets.
    fn is_nullish_pair(&mut self, expr: &Expression<'a>, unit: &impl Unit) -> bool {
        let Expression::LogicalExpression(node) = expr else { return false };
        let (Expression::BinaryExpression(l), Expression::BinaryExpression(r)) = (&node.left, &node.right) else { return false };
        if node.operator != LogicalOperator::Or || ![&node.left, &node.right].into_iter().all(|side| is_strict_equality(self.row(side))) {
            return false;
        }
        let pair = (self.row(&l.right).kind, self.row(&r.right).kind);
        matches!(pair, (Kind::Null, Kind::Undefined) | (Kind::Undefined, Kind::Null)) && self.is_one_tree(&l.left, &r.left, unit)
    }

    /// Turn a chain of an operator until its right operand is none:
    /// `a && (b && c)` is `(a && b) && c`, which prints without parentheses
    /// (`js_op_util.ml:31`, `op_prec`: both operands at the level of the
    /// operator). The left operand is turned when it is visited. A `Some` that
    /// prints as its value is no node to OCaml. One step per turn: each puts
    /// one operator on the left for good, so a chain costs its length however
    /// it nests.
    fn turn(&mut self, expr: &mut Expression<'a>, row: Row, unit: &impl Unit) {
        loop {
            let (left, right) = sides(expr);
            while self.row(right).kind == Kind::Optional
                && let Expression::ParenthesizedExpression(node) = right
            {
                let span = node.span;
                let inner = std::mem::replace(&mut node.expression, Expression::new_null_literal(SPAN, &self.ast));
                *right = inner;
                carry(span, right);
            }
            let id = right.node_id().index();
            let inner = self.rows[id];
            // `x == null` for `x === null || x === undefined` is one test.
            if inner.kind != Kind::Bin || inner.aux != row.aux || self.is_nullish_pair(right, unit) {
                return;
            }
            self.steps += 1;
            // `right` began at its left operand, which stays behind `left`.
            let span = std::mem::replace(right.span_mut(), SPAN);
            let (second, third) = sides(right);
            std::mem::swap(left, second);
            std::mem::swap(left, third);
            carry(span, third);
            // `right` is `left op second` now.
            let (first, second) = (self.row(second), self.row(third));
            let seal = if nests(inner, second) { flag::SEAL } else { 0 };
            self.rows[id].flags = (first.flags | second.flags) & INHERITED | seal;
            self.rows[id].payload = TURNED;
            std::mem::swap(left, right);
        }
    }

    /// One list for a sequence of sequences (`js_dump.ml:598`, `Seq` at level
    /// zero). One step per part and per sequence taken apart.
    fn flatten(&mut self, expr: &mut Expression<'a>) {
        let Expression::SequenceExpression(node) = expr else { unreachable!("a sequence") };
        if !node.expressions.iter().any(|part| self.row(part).kind == Kind::Seq) {
            return;
        }
        let mut parts = std::mem::take(&mut self.parts);
        let mut taken = std::mem::replace(&mut node.expressions, ArenaVec::new_in(&self.ast));
        loop {
            let from = parts.len();
            parts.extend(taken);
            parts[from..].reverse();
            taken = loop {
                self.steps += 1;
                let Some(part) = parts.pop() else {
                    self.parts = parts;
                    return;
                };
                if self.row(&part).kind == Kind::Seq
                    && let Expression::SequenceExpression(inner) = part
                {
                    let mut inner = inner.unbox();
                    carry(inner.span, &mut inner.expressions[0]);
                    break inner.expressions;
                }
                node.expressions.push(part);
            };
        }
    }

    /// `globalThis.name` for a reference to a JavaScript global a binding
    /// around it hides: the member read OCaml makes of it before it prints
    /// (`js_pass_external_shadow.ml`). O(length of the name).
    fn qualify(&mut self, expr: &mut Expression<'a>, row: Row, unit: &impl Unit) {
        let (id, span) = (expr.node_id(), expr.span());
        let global = self.named("globalThis", true);
        *expr = self.member(global.expr, unit.name(row.payload));
        *expr.span_mut() = span;
        expr.set_node_id(id);
        self.rows[id.index()] = Row { kind: Kind::Dot, aux: 0, payload: 0, ..row };
    }

    /// A call of a global named as an operator is that operator: OCaml writes
    /// `delete(x)`, and with two arguments the operand is their sequence. A
    /// call without an argument stays as it is written. One step per argument.
    fn write_operator(&mut self, expr: &mut Expression<'a>, unit: &impl Unit) {
        let Expression::CallExpression(node) = &mut *expr else { unreachable!("a call") };
        let callee = self.row(&node.callee);
        let name = match (callee.kind, &node.callee) {
            (Kind::Var, _) => unit.name(callee.payload),
            (Kind::Named, Expression::Identifier(name)) => name.name.as_str(),
            _ => return,
        };
        let operator = match name {
            "delete" => Some(UnaryOperator::Delete),
            "void" => Some(UnaryOperator::Void),
            "typeof" => Some(UnaryOperator::Typeof),
            "await" => None,
            _ => return,
        };
        if node.arguments.is_empty() || node.arguments.iter().any(Argument::is_spread) {
            return;
        }
        let (id, span) = (node.node_id.get(), node.span);
        let mut arguments = std::mem::replace(&mut node.arguments, ArenaVec::new_in(&self.ast));
        self.steps += arguments.len() as u64;
        let operand = if arguments.len() == 1 {
            arguments.pop().expect("one argument").into_expression()
        } else {
            let mut parts = ArenaVec::with_capacity_in(arguments.len(), &self.ast);
            parts.extend(arguments.into_iter().map(Argument::into_expression));
            let flags = self.rows[id.index()].flags & INHERITED;
            self.attach(Expression::new_sequence_expression(SPAN, parts, &self.ast), Row { flags, kind: Kind::Seq, aux: 0, payload: 0 })
                .expr
        };
        *expr = match operator {
            Some(operator) => Expression::new_unary_expression(SPAN, operator, operand, &self.ast),
            None => Expression::new_await_expression(SPAN, operand, &self.ast),
        };
        *expr.span_mut() = span;
        expr.set_node_id(id);
    }

    /// The tag of an element with the global it starts with written out, which
    /// decides whether JSX can name it. One step per member.
    fn qualify_tag(&mut self, element: &mut Expression<'a>, unit: &impl Unit) {
        let Expression::CallExpression(call) = element else { unreachable!("an element is built as its call") };
        let mut tag = argument_value_mut(&mut call.arguments[0]);
        while self.row(tag).kind == Kind::Dot
            && let Expression::StaticMemberExpression(node) = tag
        {
            self.steps += 1;
            tag = &mut node.object;
        }
        let row = self.row(tag);
        if row.kind == Kind::Var && row.aux & var::QUALIFIED != 0 {
            self.qualify(tag, row, unit);
        }
    }

    /// Write an element as JSX when JSX can name its tag. Its operands are
    /// written after it.
    fn element_form(&mut self, element: &mut Expression<'a>, indent: u32, unit: &impl Unit) -> bool {
        if self.qualified {
            self.qualify_tag(element, unit);
        }
        self.write_element(element, indent as usize, |variable| printer::is_jsx_value_name(unit.name(variable)))
    }

    /// An element as JSX or as its call, and its operands to visit.
    fn seal_element<'s>(
        &mut self,
        expr: &'s mut Expression<'a>,
        indent: u32,
        level: u8,
        unit: &impl Unit,
        walk: &mut Walk<'s, 'a>,
    ) {
        self.element_form(expr, indent, unit);
        match expr {
            Expression::JSXElement(node) => self.element_operands(node, indent, walk),
            Expression::JSXFragment(node) => self.children_of(&mut node.children, indent, walk),
            Expression::CallExpression(node) => self.element_arguments(node, indent, level, walk),
            _ => unreachable!("an element in another form"),
        }
    }

    /// A child of an element in JSX: an element of its own stands without
    /// braces, also under `Some`s that print as their value
    /// (`js_dump.ml:192`, `is_printable_jsx`).
    fn seal_child<'s>(
        &mut self,
        child: &'s mut JSXChild<'a>,
        indent: u32,
        unit: &impl Unit,
        walk: &mut Walk<'s, 'a>,
    ) {
        let JSXChild::ExpressionContainer(node) = &mut *child else { unreachable!("a child in its container") };
        let element = through_some_mut(self, node.expression.to_expression_mut());
        if self.row(element).kind == Kind::Jsx {
            let indent = indent + 1;
            if self.element_form(element, indent, unit) {
                *child = match std::mem::replace(element, Expression::new_null_literal(SPAN, &self.ast)) {
                    Expression::JSXElement(node) => JSXChild::Element(node),
                    Expression::JSXFragment(node) => JSXChild::Fragment(node),
                    _ => unreachable!("just written"),
                };
            }
            match child {
                JSXChild::Element(node) => self.element_operands(node, indent, walk),
                JSXChild::Fragment(node) => self.children_of(&mut node.children, indent, walk),
                JSXChild::ExpressionContainer(node) => {
                    let Expression::CallExpression(node) = through_some_mut(self, node.expression.to_expression_mut()) else {
                        unreachable!("an element in another form")
                    };
                    self.element_arguments(node, indent, 0, walk);
                }
                _ => unreachable!("a child in another form"),
            }
            return;
        }
        let JSXChild::ExpressionContainer(node) = child else { unreachable!("a child in its container") };
        walk.expression(self, node.expression.to_expression_mut(), indent + 1, 0);
    }

    /// The attributes and the children of an element in JSX, a level deeper
    /// than it (`js_dump.ml:1126`, `print_indented_list`). One step for each.
    fn element_operands<'s>(&mut self, node: &'s mut JSXElement<'a>, indent: u32, walk: &mut Walk<'s, 'a>) {
        for attribute in node.opening_element.attributes.iter_mut() {
            match attribute {
                JSXAttributeItem::Attribute(node) => {
                    let Some(JSXAttributeValue::ExpressionContainer(node)) = &mut node.value else {
                        unreachable!("an attribute in its container")
                    };
                    walk.expression(self, node.expression.to_expression_mut(), indent + 1, 0);
                }
                JSXAttributeItem::SpreadAttribute(node) => walk.expression(self, &mut node.argument, indent + 1, 3),
            }
        }
        self.children_of(&mut node.children, indent, walk);
    }

    fn children_of<'s>(&mut self, children: &'s mut ArenaVec<'a, JSXChild<'a>>, indent: u32, walk: &mut Walk<'s, 'a>) {
        for child in children.iter_mut() {
            let JSXChild::ExpressionContainer(node) = &mut *child else { continue };
            self.steps += 1;
            if self.row(node.expression.to_expression()).flags & walk.mask != 0 {
                walk.tasks.push(Task::Child(child, indent));
            }
        }
    }

    /// The operands of an element that stays a call.
    fn element_arguments<'s>(&mut self, node: &'s mut CallExpression<'a>, indent: u32, level: u8, walk: &mut Walk<'s, 'a>) {
        let node = &mut *node;
        walk.expression(self, &mut node.callee, indent, level & MEMBER | 15);
        let deeper = indent + 1 + u32::from(is_first_target(indent, level));
        let member = level & MEMBER;
        for argument in node.arguments.iter_mut() {
            let value = argument_value_mut(argument);
            if is_row(value) {
                walk.argument(self, value, indent, level);
                continue;
            }
            let Expression::ObjectExpression(props) = value else { unreachable!("the props of an element") };
            for entry in props.properties.iter_mut() {
                let inner = member | if entry.is_spread() { 3 } else { 0 };
                let value = property_value_mut(entry);
                if is_row(value) {
                    walk.expression(self, value, deeper, inner);
                    continue;
                }
                let Expression::ArrayExpression(children) = value else { unreachable!("the children of an element") };
                children.elements.iter_mut().for_each(|child| walk.expression(self, element_value_mut(child), deeper + 1, member));
            }
        }
    }
}

/// What is printed of an `else`.
enum Else<'a> {
    Omitted,
    If(Statement<'a>),
    Block,
}

/// The [`place`] of the body of a function literal of the row `row`.
fn function_place(row: Row) -> u8 {
    place::TAIL | if row.aux & fun::RETURN_UNIT != 0 { place::UNIT } else { 0 }
}

#[cfg(test)]
#[path = "builder_seal_tests.rs"]
mod tests;
