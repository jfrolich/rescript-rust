//! The statements of the builder that hold more than one thing, its function
//! literals, raw JavaScript and imported values (THREE_TREES 11.4, "T6d:
//! statements, functions, JSX and the program"). JSX is `emit/builder_jsx.rs`,
//! the file a unit is printed as `emit/builder_file.rs`.
//!
//! # The flags of a node
//!
//! As the table of `emit/builder.rs`, from `bir/j/facts.rs`.
//!
//! | Kind | `PURE` and `STRICT` | `DELAY_SAFE` | `SUBEXPR` | `DUPLICABLE` |
//! | --- | --- | --- | --- | --- |
//! | `Qualified` | yes | yes | yes | yes |
//! | `Raw` | no | no | no | no |
//!
//! # Nodes without a row
//!
//! As `emit/builder_shape.rs` lists them, and: the occurrences of a loop's
//! own variable and the `break` that ends a case.
//!
//! # Print forms
//!
//! The functions named `write_*` replace what a constructor wrote by its
//! print form. The seal calls them, once a node, with the decision it took;
//! no walk of the builder enters a node after that.
use super::builder::{Builder, INHERITED, J, Kind, List, PURITY, Row, S, block_at, flag, var};
use super::builder_shape::{Scalar, is_row, property_key};
use super::raw::{RawClass, RawContext};
use super::sourcemap::{held, holding};
use super::{literal, raw};
use crate::js_ir::op::Kind as Module;
use crate::js_ir::{ForDirection, printer};
use crate::lambda::LamLoc;
use oxc_allocator::{Box as ArenaBox, GetAllocator, Vec as ArenaVec};
use oxc_ast::ast::*;
use oxc_span::{GetSpan, GetSpanMut, SPAN};
use oxc_syntax::{
    node::NodeId,
    operator::{BinaryOperator, UpdateOperator},
    reference::ReferenceId,
    symbol::SymbolId,
};

/// [`Row::aux`] of a [`Kind::Fun`] on the builder.
pub(crate) mod fun {
    /// A method: its first parameter is `this`.
    pub const METHOD: u8 = 1 << 0;
    /// `async`.
    pub const ASYNC: u8 = 1 << 1;
    /// The function returns the unit value.
    pub const RETURN_UNIT: u8 = 1 << 2;
    /// The body starts with a directive. Written by the constructor.
    pub const DIRECTIVE: u8 = 1 << 3;
}

/// The end of a range loop. A constructor's argument, taken apart at once.
pub(crate) struct Bound<'a> {
    /// The last value, or the first one past it (`Up`).
    pub end: J<'a>,
    /// Which way the loop counts.
    pub direction: ForDirection,
    /// The variable that holds `end` when it is computed once: used by
    /// [`Builder::for_range`] or by a later [`Builder::substitute_parameters`].
    pub finish: u32,
}

/// One clause of a `switch`: the literal it is for, `None` for the default,
/// and whether a `break` ends it. An iterator's item.
pub(crate) struct Case<'t> {
    pub test: Option<Scalar<'t>>,
    pub breaks: bool,
}

/// The parts of a range loop its two constructors differ in: the declaration
/// of its variable, and the variable in the test and in the step.
struct Counter<'a> {
    declared: Option<VariableDeclarator<'a>>,
    test: Expression<'a>,
    step: IdentifierReference<'a>,
}

/// The body of an arrow function in print form. A writer's argument.
pub(crate) enum Arrow<'a> {
    Block(List),
    Value(J<'a>),
}

/// One piece of raw JavaScript. 48 bytes a piece in `Builder::raws`.
#[derive(Clone, Copy)]
pub(super) struct Raw<'a> {
    text: &'a str,
    /// The comment before a literal: what is printed of it as a statement.
    comment: Option<&'a str>,
    /// The lowering's id of the text.
    id: u32,
    /// The variable whose name is the hole the text goes into. Not read of a
    /// piece of the seal's own, whose node holds the hole.
    pub(super) variable: u32,
    /// The piece is no raw JavaScript of the source but text no tree has a
    /// form for ([`Builder::own_piece`]), and what goes with its hole.
    pub(super) own: Option<raw::Eats>,
    class: RawClass,
    /// Where the piece stands: an operand unless [`Builder::exp`] or
    /// [`Builder::write_arrow`] said otherwise.
    place: RawContext,
}

impl Raw<'_> {
    /// The same text with the hole `variable`. O(1).
    pub(super) fn named(self, variable: u32) -> Self {
        Self { variable, ..self }
    }
}

const BELL: u8 = 7;

/// What the node of a directive says when its text is no string: the seal
/// writes the text as a statement ([`Builder::open_directive`]). A directive's
/// own text holds no line break.
const UNQUOTED: &str = "\n";

/// Whether a loop reads its bound on each turn, because it is a number or a
/// name (OCaml `js_dump.ml:1387`, `ForRange`). O(1).
fn is_simple(bound: Kind) -> bool {
    matches!(bound, Kind::Number | Kind::Var | Kind::Named | Kind::Qualified)
}

/// What a `Qualified` names, by the lowering's ids. 8 bytes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Imported {
    pub import: u32,
    /// The `StrId` of the member plus one, 0 for the module itself.
    pub member: u32,
}

/// Whether two imported values print the same: one module and one member.
/// O(length of the member).
pub(super) fn is_same_import(left: &Expression<'_>, right: &Expression<'_>) -> bool {
    match (left, right) {
        (Expression::Identifier(left), Expression::Identifier(right)) => left.reference_id == right.reference_id,
        (Expression::StaticMemberExpression(left), Expression::StaticMemberExpression(right)) => {
            left.property.name == right.property.name && is_same_import(&left.object, &right.object)
        }
        (Expression::ComputedMemberExpression(left), Expression::ComputedMemberExpression(right)) => {
            matches!((&left.expression, &right.expression), (Expression::StringLiteral(l), Expression::StringLiteral(r)) if l.value == r.value)
                && is_same_import(&left.object, &right.object)
        }
        _ => false,
    }
}

/// Statements.
impl<'a> Builder<'a> {
    /// A name of `variable` that is no operand: it has no row. O(1).
    pub(super) fn occurrence(&self, variable: u32) -> IdentifierReference<'a> {
        IdentifierReference::new_with_reference_id(SPAN, "", ReferenceId::from_usize(variable as usize), &self.ast)
    }

    /// The name `name` once more, without a row: of a variable, or a name the
    /// unit does not bind. O(1).
    pub(super) fn again(&self, name: &IdentifierReference<'a>) -> IdentifierReference<'a> {
        let copy = IdentifierReference::new(SPAN, name.name, &self.ast);
        copy.reference_id.set(name.reference_id.get());
        copy
    }

    /// The binder of `variable`, printed through the name table: the symbol
    /// id is the variable's index. O(1).
    pub(super) fn binding(&self, variable: u32) -> BindingIdentifier<'a> {
        BindingIdentifier::new_with_symbol_id(SPAN, "", SymbolId::from_usize(variable as usize), &self.ast)
    }

    /// [`Builder::binding`] as a pattern. O(1).
    pub(super) fn pattern(&self, variable: u32) -> BindingPattern<'a> {
        BindingPattern::BindingIdentifier(ArenaBox::new_in(self.binding(variable), &self.ast))
    }

    /// `variable = value` of a `let`. O(1).
    pub(super) fn declarator(&self, variable: u32, value: Option<Expression<'a>>) -> VariableDeclarator<'a> {
        VariableDeclarator::new(SPAN, self.pattern(variable), None, value, false, &self.ast)
    }

    /// `let first`, with room for `room` declarators. O(1).
    fn let_(&self, first: Option<VariableDeclarator<'a>>, room: usize) -> VariableDeclaration<'a> {
        let mut declarations = ArenaVec::with_capacity_in(room, &self.ast);
        declarations.extend(first);
        VariableDeclaration::new(SPAN, VariableDeclarationKind::Let, declarations, false, &self.ast)
    }

    /// `label: loop_`. A label is an id until [`Builder::write_label`]. O(1).
    pub(super) fn labelled(&self, label: Option<u32>, loop_: Statement<'a>) -> Statement<'a> {
        match label {
            Some(label) => Statement::new_labeled_statement(SPAN, self.label(label), loop_, &self.ast),
            None => loop_,
        }
    }

    /// The label `id`, without its text: a label has no row, and its
    /// `node_id` holds the id. O(1).
    pub(super) fn label(&self, id: u32) -> LabelIdentifier<'a> {
        let label = LabelIdentifier::new(SPAN, "", &self.ast);
        label.node_id.set(NodeId::from_usize(id as usize));
        label
    }

    /// The label a labelled loop has, or a `break` or `continue` names. O(1).
    fn label_of<'s>(statement: &'s mut Statement<'a>) -> Option<&'s mut LabelIdentifier<'a>> {
        match statement {
            Statement::LabeledStatement(node) => Some(&mut node.label),
            Statement::BreakStatement(node) => node.label.as_mut(),
            Statement::ContinueStatement(node) => node.label.as_mut(),
            _ => None,
        }
    }

    /// Write the text of the label of `statement`, when it has one: `text`
    /// is given its id. O(length of the text): copied into the arena.
    pub fn write_label<'s>(&mut self, statement: &mut Statement<'a>, text: impl FnOnce(u32) -> &'s str) {
        if let Some(label) = Self::label_of(statement) {
            let id = label.node_id.get().index() as u32;
            label.name = self.ast.allocator().alloc_str(text(id)).into();
        }
    }

    /// `for (let variable = init, ...; variable <= end; ++variable) { body }`
    /// (OCaml `js_dump.ml:1387`). The loop declares its variable when it has
    /// a first value. The bound is computed once, into `bound.finish`, unless
    /// it is a number or a name. A first value that is a sequence is in
    /// parentheses, `let i = (a, b)`: OCaml leaves them out before a bound that
    /// is not computed, which declares `b`. One step for the loop, one for its
    /// test and one per statement of the body.
    pub fn for_range(&mut self, label: Option<u32>, variable: u32, init: Option<J<'a>>, bound: Bound<'a>, body: List) -> S<'a> {
        let flags = init.as_ref().map_or(0, |init| init.row.flags);
        let declared = init.map(|init| self.declarator(variable, Some(init.expr)));
        let row = Row { flags, kind: Kind::ForRange, aux: 0, payload: variable };
        let test = Expression::Identifier(ArenaBox::new_in(self.occurrence(variable), &self.ast));
        let counter = Counter { declared, test, step: self.occurrence(variable) };
        self.range(label, row, counter, bound, body)
    }

    /// `for (; target <= end; ++target) { body }`, over a variable declared
    /// before the loop. As [`Builder::for_range`]. Panics on a target that is
    /// no name, which would be computed twice a turn: the lowering counts in a
    /// variable.
    pub fn for_range_existing(&mut self, label: Option<u32>, target: J<'a>, bound: Bound<'a>, body: List) -> S<'a> {
        let Expression::Identifier(name) = &target.expr else { panic!("a range loop over a target that is no name") };
        let step = self.again(name);
        let payload = if target.row.kind == Kind::Var { target.row.payload + 1 } else { 0 };
        let row = Row { flags: target.row.flags, kind: Kind::ForRangeExisting, aux: 0, payload };
        let counter = Counter { declared: None, test: target.expr, step };
        self.range(label, row, counter, bound, body)
    }

    /// The two range loops, from the parts that differ. The row of the test
    /// holds the variable of the bound, used or not.
    fn range(&mut self, label: Option<u32>, mut row: Row, counter: Counter<'a>, bound: Bound<'a>, body: List) -> S<'a> {
        let Counter { declared, test: counter, step } = counter;
        let (operator, update) = match bound.direction {
            ForDirection::Upto => (BinaryOperator::LessEqualThan, UpdateOperator::Increment),
            ForDirection::Downto => (BinaryOperator::GreaterEqualThan, UpdateOperator::Decrement),
            ForDirection::Up => (BinaryOperator::LessThan, UpdateOperator::Increment),
        };
        let end = bound.end.row;
        let test = Expression::new_binary_expression(SPAN, counter, operator, bound.end.expr, &self.ast);
        let test = self.attach(test, Row { flags: 0, kind: Kind::Bin, aux: 0, payload: bound.finish });
        let step = SimpleAssignmentTarget::AssignmentTargetIdentifier(ArenaBox::new_in(step, &self.ast));
        let update = Expression::new_update_expression(SPAN, update, true, step, &self.ast);
        let (body, body_flags) = self.block_of(body);
        let init = declared.map(|declared| {
            // Room for the bound.
            ForStatementInit::VariableDeclaration(ArenaBox::new_in(self.let_(Some(declared), 2), &self.ast))
        });
        let mut node = ForStatement::boxed(SPAN, init, Some(test.expr), Some(update), body, &self.ast);
        if !is_simple(end.kind) {
            self.compute_once(&mut node);
        }
        row.aux = end.kind as u8;
        row.flags = (row.flags | end.flags | body_flags) & INHERITED;
        let statement = self.labelled(label, Statement::ForStatement(node));
        self.attach_statement(statement, row)
    }

    /// Move the bound of a range loop from its test into the declaration
    /// before it, under the variable the row of the test holds. O(1).
    fn compute_once(&mut self, node: &mut ForStatement<'a>) {
        let Some(Expression::BinaryExpression(test)) = &mut node.test else { unreachable!("the test of a range loop") };
        let finish = self.rows[test.node_id.get().index()].payload;
        let read = Expression::Identifier(ArenaBox::new_in(self.occurrence(finish), &self.ast));
        let end = std::mem::replace(&mut test.right, read);
        let bound = self.declarator(finish, Some(end));
        match &mut node.init {
            Some(ForStatementInit::VariableDeclaration(node)) => node.declarations.push(bound),
            init => *init = Some(ForStatementInit::VariableDeclaration(ArenaBox::new_in(self.let_(Some(bound), 1), &self.ast))),
        }
    }

    /// The bound of a range loop is where [`Builder::for_range`] writes one of
    /// its kind, after a walk that changed it: a computed bound that a
    /// replacement made a number or a name is read on each turn, and a global
    /// that prints as `globalThis.name` now (`var::QUALIFIED`) is computed once.
    /// OCaml has replaced both before it writes the loop (`js_dump.ml:1387`,
    /// `js_pass_external_shadow.ml`). Nothing for any other statement. O(1).
    pub(crate) fn place_bound(&mut self, statement: &mut S<'a>) {
        if !matches!(statement.row.kind, Kind::ForRange | Kind::ForRangeExisting) {
            return;
        }
        let at = statement.stmt.node_id().index();
        let mut stmt = &mut statement.stmt;
        if let Statement::LabeledStatement(node) = stmt {
            stmt = &mut node.body;
        }
        let Statement::ForStatement(node) = stmt else { unreachable!("a range loop") };
        let node = &mut **node;
        let Some(Expression::BinaryExpression(test)) = &node.test else { unreachable!("the test of a range loop") };
        let computed = !is_row(&test.right);
        let bound = match &node.init {
            _ if !computed => &test.right,
            Some(ForStatementInit::VariableDeclaration(declared)) => declared.declarations.last().and_then(|bound| bound.init.as_ref()).expect("the bound"),
            _ => unreachable!("a computed bound is declared"),
        };
        let row = self.row(bound);
        // One that prints as `globalThis.name` is the read of a member.
        let kind = if row.kind == Kind::Var && row.aux & var::QUALIFIED != 0 { Kind::Dot } else { row.kind };
        if is_simple(kind) != computed {
            return;
        }
        if computed {
            let Some(ForStatementInit::VariableDeclaration(declared)) = &mut node.init else { unreachable!("a computed bound is declared") };
            let bound = declared.declarations.pop().and_then(|bound| bound.init).expect("the bound");
            if declared.declarations.is_empty() {
                node.init = None;
            }
            let Some(Expression::BinaryExpression(test)) = &mut node.test else { unreachable!("the test of a range loop") };
            test.right = bound;
        } else {
            self.compute_once(node);
        }
        self.rows[at].aux = kind as u8;
        statement.row.aux = kind as u8;
    }

    /// The expressions of a range loop, in the order they are evaluated: the
    /// target of a loop over an existing variable, the first value, the
    /// bound. O(1).
    pub(super) fn each_of_range<'s>(node: &'s ForStatement<'a>, mut each: impl FnMut(&'s Expression<'a>)) {
        let Some(Expression::BinaryExpression(test)) = &node.test else { unreachable!("the test of a range loop") };
        if is_row(&test.left) {
            each(&test.left);
        }
        if let Some(ForStatementInit::VariableDeclaration(node)) = &node.init {
            node.declarations.iter().filter_map(|declarator| declarator.init.as_ref()).for_each(&mut each);
        }
        if is_row(&test.right) {
            each(&test.right);
        }
    }

    /// What [`Builder::substitute_parameters`] does with a range loop of the row `row`
    /// when its first value or its bound is itself a reference to replace:
    /// the loop gets the form [`Builder::for_range`] would have given it.
    /// `replace` gives the expression for a reference, or `None` when it stays.
    /// O(1).
    pub(super) fn substitute_range(
        &mut self,
        node: &mut ForStatement<'a>,
        row: usize,
        mut replace: impl FnMut(&mut Self, &Expression<'a>) -> Option<J<'a>>,
    ) {
        if self.rows[row].kind == Kind::ForRange
            && let Some(ForStatementInit::VariableDeclaration(node)) = &mut node.init
        {
            let init = node.declarations[0].init.as_mut().expect("the first value");
            if let Some(value) = replace(self, init) {
                *init = value.expr;
            }
        }
        if is_simple(Kind::ALL[self.rows[row].aux as usize]) {
            let Some(Expression::BinaryExpression(test)) = &mut node.test else { unreachable!("the test of a range loop") };
            if let Some(value) = replace(self, &test.right) {
                test.right = value.expr;
                self.rows[row].aux = value.row.kind as u8;
                if !is_simple(value.row.kind) {
                    self.compute_once(node);
                }
            }
        }
    }

    /// The first value and the bound of a range loop, to be changed. The
    /// target of a loop over an existing variable is left out: as the target
    /// of an assignment it is no reference that is replaced. O(1).
    pub(super) fn each_of_range_mut<'s>(
        init: &'s mut Option<ForStatementInit<'a>>,
        test: &'s mut Option<Expression<'a>>,
        mut each: impl FnMut(&'s mut Expression<'a>),
    ) {
        if let Some(ForStatementInit::VariableDeclaration(node)) = init {
            node.declarations.iter_mut().filter_map(|declarator| declarator.init.as_mut()).for_each(&mut each);
        }
        if let Some(Expression::BinaryExpression(test)) = test
            && is_row(&test.right)
        {
            each(&mut test.right);
        }
    }

    /// The variable a range loop computes its bound into, when it does: the
    /// one the replay names. O(1).
    pub fn finish_of(&self, statement: &S<'a>) -> Option<u32> {
        let mut stmt = &statement.stmt;
        if let Statement::LabeledStatement(node) = stmt {
            stmt = &node.body;
        }
        let Statement::ForStatement(node) = stmt else { return None };
        let Some(Expression::BinaryExpression(test)) = &node.test else { unreachable!("the test of a range loop") };
        (!is_row(&test.right)).then(|| self.rows[test.node_id.get().index()].payload)
    }

    /// `for (let variable of iterable) { body }`, `for await` when `awaited`.
    /// One step, and one per statement of the body.
    pub fn for_of(&mut self, label: Option<u32>, variable: u32, iterable: J<'a>, body: List, awaited: bool) -> S<'a> {
        let (body, flags) = self.block_of(body);
        let kind = if awaited { Kind::ForAwaitOf } else { Kind::ForOf };
        let row = Row { payload: variable, ..Self::statement(kind, iterable.row.flags | flags) };
        let left = self.let_(Some(self.declarator(variable, None)), 1);
        let left = ForStatementLeft::VariableDeclaration(ArenaBox::new_in(left, &self.ast));
        let loop_ = Statement::new_for_of_statement(SPAN, awaited, left, iterable.expr, body, &self.ast);
        let statement = self.labelled(label, loop_);
        self.attach_statement(statement, row)
    }

    /// `switch (scrutinee) { ... }`. Each clause has one block of `actions`,
    /// whose list becomes the clause's; an empty one without a `break`
    /// falls into the next clause. `header` is the lowering's id of the
    /// clauses, `string` the `aux` of [`Kind::Switch`]. One step, one per
    /// clause, and the bytes of its literal. Panics when an action is no block or there are not as
    /// many as clauses.
    pub fn switch<'t>(
        &mut self,
        scrutinee: J<'a>,
        cases: impl ExactSizeIterator<Item = Case<'t>>,
        actions: List,
        header: u32,
        string: bool,
    ) -> S<'a> {
        assert_eq!(cases.len(), actions.len(), "one action per clause of the switch");
        let mut clauses = ArenaVec::with_capacity_in(actions.len(), &self.ast);
        let mut flags = scrutinee.row.flags;
        for (index, case) in cases.enumerate() {
            let action = self.take(actions, index);
            flags |= action.row.flags;
            assert!(action.row.kind == Kind::Block, "an action of a switch that is no block");
            let list = block_at(&action.stmt, 0).expect("the list of a block");
            let Statement::BlockStatement(block) = action.stmt else { unreachable!("a block") };
            // The `break` alone: the seal puts the statements before it.
            let mut body = block.unbox().body;
            if case.breaks {
                body.push(Statement::new_break_statement(SPAN, None, &self.ast));
            }
            let test = case.test.map(|test| self.scalar(test));
            let clause = SwitchCase::new(SPAN, test, body, &self.ast);
            clause.node_id.set(NodeId::from_usize(list as usize));
            clauses.push(clause);
        }
        self.steps += clauses.len() as u64;
        let stmt = Statement::new_switch_statement(SPAN, scrutinee.expr, clauses, &self.ast);
        let row = Row { aux: u8::from(string), payload: header, ..Self::statement(Kind::Switch, flags) };
        self.attach_statement(stmt, row)
    }

    /// `try { body } catch (exception) { handler } finally { finaliser }`.
    /// One step, and one per statement of the lists. Panics without a handler
    /// and a finaliser.
    pub fn try_(&mut self, body: List, handler: Option<(u32, List)>, finaliser: Option<List>) -> S<'a> {
        assert!(handler.is_some() || finaliser.is_some(), "a try without a handler or a finaliser");
        let mut flags = 0;
        let mut block = |b: &mut Self, list| {
            let (block, of_list) = b.block_node(list);
            flags |= of_list;
            ArenaBox::new_in(block, &b.ast)
        };
        let body = block(self, body);
        let payload = handler.map_or(0, |(exception, _)| exception + 1);
        let handler = handler.map(|(exception, list)| {
            let list = block(self, list);
            let parameter = CatchParameter::new(SPAN, self.pattern(exception), None, &self.ast);
            ArenaBox::new_in(CatchClause::new(SPAN, Some(parameter), list, &self.ast), &self.ast)
        });
        let finaliser = finaliser.map(|list| block(self, list));
        let stmt = Statement::new_try_statement(SPAN, body, handler, finaliser, &self.ast);
        self.attach_statement(stmt, Row { payload, ..Self::statement(Kind::Try, flags) })
    }

    /// `let {label: field, ...variable} = value;`: `fields` are the labels
    /// left out of the rest, each with the variable it binds, or none, and
    /// then the label is the name too. `kind` as [`Builder::declare`] takes
    /// it. `oxc_codegen` leaves the label out when it is the name. One step,
    /// one per field, and the bytes of its label.
    pub fn rest<'s>(
        &mut self,
        variable: u32,
        kind: u8,
        fields: impl ExactSizeIterator<Item = (&'s str, Option<u32>)>,
        value: J<'a>,
    ) -> S<'a> {
        let mut properties = ArenaVec::with_capacity_in(fields.len(), &self.ast);
        for (label, field) in fields {
            let binder = match field {
                Some(field) => self.binding(field),
                None => BindingIdentifier::new(SPAN, self.ast.allocator().alloc_str(label), &self.ast),
            };
            let binder = BindingPattern::BindingIdentifier(ArenaBox::new_in(binder, &self.ast));
            let (key, computed) = property_key(label, &self.ast);
            properties.push(BindingProperty::new(SPAN, key, binder, false, computed, &self.ast));
        }
        self.steps += properties.len() as u64;
        self.rest_of(variable, kind, properties, value)
    }

    /// [`Builder::rest`] of the fields of its pattern. One step.
    pub(super) fn rest_of(&mut self, variable: u32, kind: u8, properties: ArenaVec<'a, BindingProperty<'a>>, value: J<'a>) -> S<'a> {
        let row = Row { aux: kind, payload: variable, ..Self::statement(Kind::Rest, value.row.flags) };
        let rest = BindingRestElement::new(SPAN, self.pattern(variable), &self.ast);
        let pattern = ObjectPattern::new(SPAN, properties, Some(ArenaBox::new_in(rest, &self.ast)), &self.ast);
        let pattern = BindingPattern::ObjectPattern(ArenaBox::new_in(pattern, &self.ast));
        let declarator = VariableDeclarator::new(SPAN, pattern, None, Some(value.expr), false, &self.ast);
        let declaration = self.let_(Some(declarator), 1);
        let stmt = Statement::VariableDeclaration(ArenaBox::new_in(declaration, &self.ast));
        self.attach_statement(stmt, row)
    }

    /// The variables a rest declaration binds beside its own, in order,
    /// `None` for a field that binds none. O(1) for each. Panics on another
    /// statement.
    #[cfg(test)]
    pub fn rest_fields<'s>(&self, statement: &'s S<'a>) -> impl Iterator<Item = Option<u32>> + use<'s, 'a> {
        let Statement::VariableDeclaration(node) = &statement.stmt else { panic!("not a rest declaration") };
        let BindingPattern::ObjectPattern(pattern) = &node.declarations[0].id else { panic!("not a rest declaration") };
        pattern.properties.iter().map(|property| {
            let BindingPattern::BindingIdentifier(binder) = &property.value else { unreachable!("a field of a rest") };
            binder.symbol_id.get().map(|symbol| symbol.index() as u32)
        })
    }

    /// The value of an expression statement, a `return` or a `throw`, which
    /// is dropped (the lowering's `JsStmt::take_value`): an operand again,
    /// without what the statement had written into it. One step. Panics on
    /// another statement.
    pub fn take_value(&mut self, statement: S<'a>) -> J<'a> {
        let expr = match statement.stmt {
            Statement::ExpressionStatement(node) => node.unbox().expression,
            Statement::ReturnStatement(node) => node.unbox().argument.expect("a return with its value"),
            Statement::ThrowStatement(node) => node.unbox().argument,
            _ => panic!("a statement without a value to take"),
        };
        self.steps += 1;
        let row = self.row(&expr);
        self.place(row, RawContext::Expression);
        let value = J { expr, row };
        if statement.row.kind == Kind::Throw { self.without_stack(value) } else { value }
    }

    /// Give `statement` the position `loc`. O(1).
    pub fn locate_statement(&mut self, statement: &mut S<'a>, loc: LamLoc) {
        *statement.stmt.span_mut() = holding(loc);
    }

    /// Give clause `index` of a `switch` the position `loc`. O(1).
    pub fn locate_clause(&mut self, statement: &mut S<'a>, index: usize, loc: LamLoc) {
        let Statement::SwitchStatement(node) = &mut statement.stmt else { panic!("not a switch") };
        node.cases[index].span = holding(loc);
    }
}

/// Function literals.
impl<'a> Builder<'a> {
    /// The function literal of `header` with `body` (the lowering's
    /// `JsStmt::function`), `form` of [`fun`] and the text of its directive.
    /// The node is an arrow function that has the parameters, `async` and the
    /// directive, and no statement: the print form is the seal's
    /// ([`Builder::write_arrow`], [`Builder::write_method`],
    /// [`Builder::write_declaration`]). The first parameter of a method is
    /// `this`, which is not written. `Err` for a method without one. A
    /// directive that is no string is kept for [`Builder::open_directive`].
    ///
    /// Until the print form is written the body stays the list in flight it
    /// was given as, in [`Builder::literals`] by header, so that the naming
    /// replay takes it and puts it back in O(1). The row is `Fun` with the
    /// header as its payload, which is the key of the literal's scope too,
    /// strictly pure and delay-safe whatever the body is, with `HAS_FUN`; it
    /// has none of the body's flags (the body is not below the node: who
    /// walks it takes it by header and reads its statements' rows).
    ///
    /// One step, and one per parameter; the list is adopted, not read. The
    /// table grows to the largest header seen, 8 bytes a header: an
    /// allocation only when it grows ([`Builder::reserve_literals`]). A
    /// directive is parsed ([`literal::directive`]). Panics on a header that
    /// has a literal, and on a method without a first parameter: its lowering
    /// keeps the one that stands for `this`.
    pub fn function(
        &mut self,
        header: u32,
        mut parameters: impl ExactSizeIterator<Item = u32>,
        form: u8,
        directive: Option<&str>,
        body: List,
    ) -> J<'a> {
        if form & fun::METHOD != 0 {
            parameters.next().expect("a method has a parameter for `this`");
        }
        let mut items = ArenaVec::with_capacity_in(parameters.len(), &self.ast);
        items.extend(parameters.map(|parameter| {
            let pattern = self.pattern(parameter);
            FormalParameter::new(SPAN, ArenaVec::new_in(&self.ast), pattern, None, None, false, None, false, false, &self.ast)
        }));
        self.steps += items.len() as u64;
        let parameters = FormalParameters::new(SPAN, FormalParameterKind::FormalParameter, items, None, &self.ast);
        let literal::Prologue { directives, empty: statements } = match directive {
            Some(text) => {
                self.keep_verbatim(text);
                // A text that is no string is kept: the seal writes it.
                literal::directive(text, &self.ast).unwrap_or_else(|_| {
                    let text = self.text_literal(text);
                    let directive = Directive::new(SPAN, text, UNQUOTED, &self.ast);
                    let mut directives = ArenaVec::with_capacity_in(1, &self.ast);
                    directives.push(directive);
                    literal::Prologue { directives, empty: ArenaVec::new_in(&self.ast) }
                })
            }
            None => literal::Prologue { directives: ArenaVec::new_in(&self.ast), empty: ArenaVec::new_in(&self.ast) },
        };
        // The parser numbers what it makes; an id here is a row's.
        statements.iter().for_each(|empty| empty.set_node_id(NodeId::DUMMY));
        self.adopt_literal(header, body);
        let empty = FunctionBody::new(SPAN, directives, statements, &self.ast);
        let expr = Expression::new_arrow_function_expression(
            SPAN,
            form & fun::ASYNC != 0,
            None,
            ArenaBox::new_in(parameters, &self.ast),
            None,
            ArrowFunctionBody::FunctionBody(ArenaBox::new_in(empty, &self.ast)),
            &self.ast,
        );
        let aux = form | if directive.is_some() { fun::DIRECTIVE } else { 0 };
        let flags = PURITY | flag::DELAY_SAFE | flag::HAS_FUN;
        self.attach(expr, Row { flags, kind: Kind::Fun, aux, payload: header })
    }

    /// The function literal `value` as a method: its first parameter, if it has
    /// one, is `this` and is not written. O(parameters).
    pub fn make_method(&mut self, value: &mut J<'a>) {
        let Expression::ArrowFunctionExpression(node) = &mut value.expr else { panic!("not a function literal") };
        assert!(value.row.aux & fun::METHOD == 0, "a method already");
        if !node.params.items.is_empty() {
            node.params.items.remove(0);
        }
        self.steps += node.params.items.len() as u64;
        value.row.aux |= fun::METHOD;
        let node = value.expr.node_id().index();
        self.rows[node] = value.row;
    }

    /// Write the directive of `literal`, whose row is `row`, as the statement
    /// it is when its text is no string: `use strict;` for `@directive("use
    /// strict")` (OCaml `js_dump.ml:1577`, `print_directive`, prints the text
    /// and a `;`). To be called before the print form is written, which keeps
    /// what stands in the body. O(length of the text).
    pub(super) fn open_directive(&mut self, literal: &mut Expression<'a>, row: Row) {
        if row.aux & fun::DIRECTIVE == 0 {
            return;
        }
        let Expression::ArrowFunctionExpression(node) = literal else { panic!("not a function literal") };
        let ArrowFunctionBody::FunctionBody(body) = &mut node.body else { panic!("a function literal written twice") };
        if body.directives[0].directive.as_str() != UNQUOTED {
            return;
        }
        let directive = body.directives.pop().expect("one directive");
        let text = directive.expression.value.as_str().expect("the text of a directive");
        let piece = self.own_piece(text, raw::Eats::Nothing);
        body.statements.push(Statement::new_expression_statement(SPAN, piece, &self.ast));
    }

    /// The statements of `list` after those the directive of `body` left, and
    /// `let this_ = this;` before them. One step per statement.
    fn fill(&mut self, body: &mut FunctionBody<'a>, this: Option<u32>, list: List) {
        if let Some(this) = this {
            let value = Expression::new_this_expression(SPAN, &self.ast);
            let binding = self.let_(Some(self.declarator(this, Some(value))), 1);
            body.statements.push(Statement::VariableDeclaration(ArenaBox::new_in(binding, &self.ast)));
        }
        let statements = self.statements_of(list);
        if body.statements.is_empty() {
            body.statements = statements;
        } else {
            body.statements.extend(statements);
        }
    }

    /// The print form of a function literal as an arrow function, with a body
    /// of statements or of one expression. A function that is that
    /// expression, also under a `Some` that prints as its value, is put in
    /// parentheses (`printer::arrow_expr_needs_paren`), which `oxc_codegen`
    /// reads on the function. One step per statement. Panics on another node, on
    /// a literal written before, and on an expression for a literal with a
    /// directive.
    pub fn write_arrow(&mut self, literal: &mut Expression<'a>, body: Arrow<'a>) {
        let row = self.row(literal);
        let Expression::ArrowFunctionExpression(node) = literal else { panic!("not a function literal") };
        match body {
            Arrow::Block(list) => {
                let ArrowFunctionBody::FunctionBody(body) = &mut node.body else { panic!("a function literal written twice") };
                self.fill(body, None, list);
            }
            Arrow::Value(mut value) => {
                assert!(row.aux & fun::DIRECTIVE == 0, "a directive before an expression");
                self.place(value.row, RawContext::Arrow);
                let mut inner = &mut value.expr;
                while let Expression::ParenthesizedExpression(node) = inner {
                    inner = &mut node.expression;
                }
                match inner {
                    Expression::ArrowFunctionExpression(function) => function.pife = true,
                    Expression::FunctionExpression(function) => function.pife = true,
                    _ => {}
                }
                node.body = ArrowFunctionBody::from(value.expr);
            }
        }
    }

    /// The function a literal is when it is no arrow. O(1), and one step per
    /// statement of `list`.
    fn as_function(&mut self, literal: Expression<'a>, name: Option<BindingIdentifier<'a>>, this: Option<u32>, list: List) -> ArenaBox<'a, Function<'a>> {
        let Expression::ArrowFunctionExpression(node) = literal else { panic!("not a function literal") };
        let ArrowFunctionExpression { r#async, params, body, pife, .. } = node.unbox();
        let ArrowFunctionBody::FunctionBody(mut body) = body else { panic!("a function literal written twice") };
        self.fill(&mut body, this, list);
        let kind = if name.is_some() { FunctionType::FunctionDeclaration } else { FunctionType::FunctionExpression };
        let mut function = Function::boxed(SPAN, kind, name, false, r#async, false, None, None, params, None, Some(body), &self.ast);
        function.pife = pife;
        function
    }

    /// The print form of a function literal as `function (...) { list }`: a
    /// method's. `this` is the method's first parameter when the body uses
    /// it. As [`Builder::write_arrow`].
    pub fn write_method(&mut self, literal: &mut Expression<'a>, this: Option<u32>, list: List) {
        let id = literal.node_id();
        let span = literal.span();
        let taken = std::mem::replace(literal, Expression::new_null_literal(SPAN, &self.ast));
        let function = self.as_function(taken, None, this, list);
        *literal = Expression::FunctionExpression(function);
        *literal.span_mut() = span;
        literal.set_node_id(id);
    }

    /// The print form of `let name = literal;` as `function name(...) { list
    /// }`, with `this` as [`Builder::write_method`] takes it. The statement
    /// keeps its id, its row and its span; without a span it has the
    /// literal's. One step per statement. Panics on another statement.
    pub fn write_declaration(&mut self, statement: &mut Statement<'a>, this: Option<u32>, list: List) {
        let (id, mut span) = (statement.node_id(), statement.span());
        let hole = Statement::new_empty_statement(SPAN, &self.ast);
        let Statement::VariableDeclaration(node) = std::mem::replace(statement, hole) else { panic!("not a declaration") };
        let declarator = node.unbox().declarations.pop().expect("a declaration");
        let BindingPattern::BindingIdentifier(name) = declarator.id else { panic!("not a declaration of a name") };
        let literal = declarator.init.expect("a declaration of a function");
        if span == SPAN {
            span = literal.span();
        }
        let mut function = self.as_function(literal, Some(name.unbox()), this, list);
        function.span = span;
        *statement = Statement::FunctionDeclaration(function);
        statement.set_node_id(id);
    }
}

/// Raw JavaScript, imported values and spans.
impl<'a> Builder<'a> {
    /// The raw JavaScript `text`, `id` its id in the lowering; `statement`
    /// says it is a statement. The node is a reference to `variable`, which
    /// the caller makes for it alone: the name of that variable is the hole
    /// the text pass fills, and [`Builder::print`] chooses it, as every name
    /// is chosen when the unit is printed. The text is printed as it is,
    /// without indentation of its own (`js_dump.ml:654`, `Raw_js_code`), and
    /// its parentheses are chosen by where it stands. One step, the bytes of
    /// the text and one parse of it (`raw::raw_class`).
    pub fn raw(&mut self, text: &str, id: u32, statement: bool, variable: u32) -> J<'a> {
        let allocator = self.ast.allocator();
        let (class, comment) = raw::raw_class(text, statement);
        let index = self.raws.len() as u32;
        self.raws.push(Raw {
            text: literal::arena_raw(text, allocator),
            comment: comment.map(|comment| literal::arena_raw(&comment, allocator)),
            id,
            variable,
            own: None,
            class,
            place: RawContext::Expression,
        });
        let expr = Expression::Identifier(ArenaBox::new_in(self.occurrence(variable), &self.ast));
        self.attach(expr, Row { flags: 0, kind: Kind::Raw, aux: u8::from(statement), payload: index })
    }

    /// `text` is printed as it is written, escapes and all (a template, a
    /// directive, a regular expression), so it must not hold the start of a
    /// hole ([`Builder::hole`]). O(length), one search for a byte.
    pub(super) fn keep_verbatim(&mut self, text: &str) {
        if text.as_bytes().contains(&BELL) {
            let runs = text.as_bytes().split(|byte| *byte != BELL).map(<[u8]>::len);
            self.bells = self.bells.max(runs.max().unwrap_or(0) as u32);
        }
    }

    /// The start of every hole of the unit: the bell, which is in no name and
    /// which `oxc_codegen` escapes in a string (it does not escape every
    /// control character), once more in a row than any text has it that is
    /// printed as it is written.
    pub(super) fn hole(&self) -> String {
        let mut hole = String::new();
        self.write_hole(&mut hole);
        hole
    }

    /// [`Builder::hole`] at the end of `out`.
    fn write_hole(&self, out: &mut String) {
        out.extend(std::iter::repeat_n(char::from(BELL), self.bells as usize + 1));
    }

    /// Text of the print form that no tree says: an identifier without a row
    /// whose name is the hole `text` goes into. The name is written here, so
    /// nothing may be kept verbatim after it ([`Builder::keep_verbatim`]): only
    /// the seal calls it. O(length of the name).
    pub(super) fn own_piece(&mut self, text: &'a str, eats: raw::Eats) -> Expression<'a> {
        use std::fmt::Write;
        let index = self.raws.len();
        self.raws.push(Raw { text, comment: None, id: 0, variable: u32::MAX, own: Some(eats), class: RawClass::Plain, place: RawContext::Expression });
        let mut name = std::mem::take(&mut self.text);
        name.clear();
        self.write_hole(&mut name);
        write!(name, "{index}$").expect("writing a String cannot fail");
        self.text = name;
        Expression::new_identifier(SPAN, self.ast.allocator().alloc_str(&self.text), &self.ast)
    }

    /// Say where the raw JavaScript of the row `row` stands; nothing for
    /// another node. O(1).
    pub(super) fn place(&mut self, row: Row, place: RawContext) {
        if row.kind == Kind::Raw {
            self.raws[row.payload as usize].place = place;
        }
    }

    /// The lowering's id of the text of a piece of raw JavaScript, by its
    /// row. O(1).
    pub fn raw_id(&self, row: Row) -> u32 {
        debug_assert_eq!(row.kind, Kind::Raw);
        self.raws[row.payload as usize].id
    }

    /// The text of a piece as the source has it. O(1).
    pub(super) fn raw_text(&self, row: Row) -> &'a str {
        self.raws[row.payload as usize].text
    }

    /// Whether an expression statement of the row `value` prints nothing
    /// because it is a raw literal without a comment (OCaml `js_dump.ml:1241`): the seal
    /// leaves it out. O(1).
    pub(super) fn is_omitted_raw(&self, value: Row) -> bool {
        value.kind == Kind::Raw && {
            let raw = &self.raws[value.payload as usize];
            raw.class == RawClass::Literal && raw.comment.is_none()
        }
    }

    /// The text of `statement` when it is raw JavaScript that is only a
    /// comment: at the start of a file it stands before the program. O(1).
    pub(super) fn comment(&self, statement: &Statement<'a>) -> Option<&'a str> {
        let Statement::ExpressionStatement(node) = statement else { return None };
        let row = self.row(&node.expression);
        let raw = (row.kind == Kind::Raw).then(|| &self.raws[row.payload as usize])?;
        (raw.class == RawClass::Comment).then_some(raw.text)
    }

    /// Piece `index` as the text pass writes it. O(1).
    pub(super) fn piece(&self, index: usize) -> raw::Piece<'a> {
        let raw = &self.raws[index];
        if let Some(eats) = raw.own {
            return raw::Piece { text: raw.text, before: "", after: "", eats };
        }
        let (text, (before, after, eats)) = if raw.class == RawClass::Literal && matches!(raw.place, RawContext::Statement) {
            (raw.comment.unwrap_or(""), ("", "", raw::Eats::Semicolon))
        } else {
            (raw.text, raw.class.wrapping(raw.place))
        };
        raw::Piece { text, before, after, eats }
    }

    /// The imported module `variable`, or its value `member`, `imported` the
    /// lowering's ids of both, `site` that of the reference. A member of a default import is the import itself
    /// (`js_dump.ml:371`), and one of a ReScript module is spelled as it is
    /// exported. The node is a leaf to every walk: the name of the module
    /// under it is no operand. O(length of the member).
    pub fn qualified(&mut self, variable: u32, module: &Module, member: Option<&str>, imported: Imported, site: u32) -> J<'a> {
        let name = self.occurrence(variable);
        let base = Expression::Identifier(ArenaBox::new_in(name, &self.ast));
        let expr = match (module, member) {
            (_, None) | (Module::External { default: true, .. }, _) => base,
            (Module::Ml | Module::Runtime, Some(member)) => self.member(base, &printer::js_export_name_cow(member)),
            (_, Some(member)) => self.member(base, member),
        };
        let flags = PURITY | flag::DELAY_SAFE | flag::SUBEXPR | flag::DUPLICABLE;
        self.imported.push(imported);
        let payload = self.imported.len() as u32 - 1;
        let aux = if member.is_some() { var::LOCATED } else { 0 };
        let row = Row {
            flags,
            kind: Kind::Qualified,
            aux,
            payload,
        };
        self.attach_with(expr, row, site)
    }

    /// What the `Qualified` of the row `row` names. O(1).
    pub fn imported(&self, row: Row) -> Imported {
        self.imported[row.payload as usize]
    }

    /// Give the expression `value` the position `loc`, a place in a source or
    /// [`LamLoc::NONE`], or the value inside a `Some` that prints as its value.
    /// With a source map `emit/start.rs` gives it to the token the expression
    /// begins with; without one it still tells two nodes apart
    /// ([`Builder::is_one_tree`]). O(1).
    pub fn locate(&mut self, value: &mut J<'a>, loc: LamLoc) {
        *positioned(&mut value.expr).span_mut() = holding(loc);
    }

    /// The position [`Builder::locate`] gave `expr`. O(1).
    pub fn position(&self, expr: &Expression<'a>) -> Option<LamLoc> {
        held(expr.without_parentheses().span())
    }

    /// The position of what an assignment writes. O(1).
    pub fn position_of_target(&self, target: &AssignmentTarget<'a>) -> Option<LamLoc> {
        held(target.span())
    }

    /// The position of `statement`. O(1).
    pub fn position_of(&self, statement: &S<'a>) -> Option<LamLoc> {
        held(statement.stmt.span())
    }

    /// Give `to` the position of `from`, when that has one: a variable that
    /// replaces a parameter stands at the reference it replaces, a constant
    /// where it was written (js_pass_tailcall_inline.ml, `substitute_arguments`).
    /// O(1).
    pub fn keep_position(&mut self, from: &Expression<'a>, to: &mut J<'a>) {
        if let Some(loc) = self.position(from) {
            self.locate(to, loc);
        }
    }

    /// Whether the statement of `expr` is raw JavaScript of which the comment
    /// is all that is printed, without `expression` (js_dump.ml:1237). O(1).
    pub(super) fn prints_comment(&self, expr: &Expression<'a>) -> bool {
        let row = self.row(expr);
        row.kind == Kind::Raw
            && matches!(
                self.raws[row.payload as usize].class,
                RawClass::Comment | RawClass::Literal
            )
    }

    /// The columns between the start of the piece `expr` is and its position:
    /// a parenthesis of the statement or arrow body it stands in comes before
    /// the position (js_dump.ml:1254). O(1).
    pub(super) fn columns_before_raw(&self, expr: &Expression<'a>) -> i32 {
        let row = self.row(expr);
        if row.kind != Kind::Raw {
            return 0;
        }
        let raw = &self.raws[row.payload as usize];
        let outer = matches!(raw.place, RawContext::Arrow | RawContext::Statement);
        i32::from(raw.own.is_none() && outer && matches!(raw.class, RawClass::Grouped | RawClass::Plain))
    }
}

/// The node that holds the position of `expr`: the value inside a `Some` that
/// prints as its value. O(1).
fn positioned<'e, 'a>(mut expr: &'e mut Expression<'a>) -> &'e mut Expression<'a> {
    while let Expression::ParenthesizedExpression(node) = expr {
        expr = &mut node.expression;
    }
    expr
}

#[cfg(test)]
#[path = "builder_program_tests.rs"]
mod tests;
