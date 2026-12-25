//! A tree of the builder dropped or made again (THREE_TREES 11.4, "T6e: the
//! print forms"): [`Builder::release`] tells the caller which references go,
//! [`Builder::copy`] makes the nodes again with binders, labels and function
//! literals of their own. Both read a tree as the constructors made it, before
//! the seal.
//!
//! Neither recurses. A release reads down one vector of nodes. A copy lists
//! the nodes from the root down, giving each binder its fresh variable, and
//! then makes them from the end of that list, so that the parts of a node are
//! on the builder's stacks when the node is made.
#![cfg_attr(not(test), expect(dead_code, reason = "the lowering calls it (T6v)"))]
use super::builder::{Builder, J, Kind, List, Mark, Row, S, recycle};
use super::builder_program::{Bound, ends_case, fun};
use super::builder_shape::{argument_value, element_value, is_row, property_value};
use crate::js_ir::ForDirection;
use oxc_allocator::{Box as ArenaBox, CloneIn, GetAllocator, Vec as ArenaVec};
use oxc_ast::ast::*;
use oxc_span::{GetSpan, GetSpanMut, SPAN};
use oxc_syntax::operator::BinaryOperator;

/// What a release takes out of the unit. 12 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Released {
    /// A reference to a variable, by the id of its node.
    Var { variable: u32, id: u32 },
    /// A name the unit does not bind.
    Named { id: u32 },
    /// The binder of a variable. The parameters of a function literal are not
    /// told: they are its header's.
    Binder(u32),
    /// A function literal, by its header.
    Function(u32),
}

/// Where a copy gets what it may not share with its original. Each is asked
/// for once per binder, label or literal of the tree, in the order
/// `Bir::copy_subtree_with_scratch` asks: a node before its parts, its last
/// part first.
pub(crate) trait Fresh {
    /// A variable for the copy of the binder of `source`; also for each piece
    /// of raw JavaScript, whose name is its hole.
    fn variable(&mut self, source: u32) -> u32;
    /// A label for the copy of the loop labelled `source`.
    fn label(&mut self, source: u32) -> u32;
    /// The first parameter of the method of the header `source`, which its
    /// node does not hold, when it is a variable of the unit.
    fn this(&self, source: u32) -> Option<u32>;
    /// A header for the copy of the literal of `source`, asked for after the
    /// variables of its parameters, `this` that of a method's first.
    fn function(&mut self, source: u32, this: Option<u32>) -> u32;
}

/// A node to read. 16 bytes.
#[derive(Clone, Copy)]
pub(super) enum Node<'s, 'a> {
    Expression(&'s Expression<'a>),
    Statement(&'s Statement<'a>),
}

/// The fresh ids of one copy, dense by the source's. Kept between copies with
/// nothing in it but its allocation.
#[derive(Default)]
struct Renaming {
    to: Vec<u32>,
    touched: Vec<u32>,
}

impl Scratch<'_> {
    /// The storage for a builder of another arena: nothing is in it. O(1).
    pub(super) fn emptied<'b>(self) -> Scratch<'b> {
        Scratch { pool: recycle(self.pool), dead: self.dead, order: self.order, variables: self.variables, labels: self.labels, functions: self.functions }
    }
}

impl Renaming {
    fn set(&mut self, source: u32, fresh: u32) {
        let at = source as usize;
        if self.to.len() <= at {
            self.to.resize(at + 1, u32::MAX);
        }
        self.to[at] = fresh;
        self.touched.push(source);
    }
    /// The fresh id, or the source's for one the tree does not bind. O(1).
    fn get(&self, source: u32) -> u32 {
        self.to.get(source as usize).copied().filter(|fresh| *fresh != u32::MAX).unwrap_or(source)
    }
    /// O(ids set).
    fn clear(&mut self) {
        for source in self.touched.drain(..) {
            self.to[source as usize] = u32::MAX;
        }
    }
}

/// What [`Builder::release`] and [`Builder::copy`] keep between calls. Empty
/// then: they allocate only for a tree larger than any before it.
#[derive(Default)]
pub(super) struct Scratch<'a> {
    /// The bodies of the literals a release has still to read.
    dead: Vec<List>,
    /// The allocation of the list of a copy's nodes, as `Builder::tasks`.
    pub(super) order: Vec<[usize; 2]>,
    /// The statements of the lists a copy makes, while the pool of its source
    /// is read.
    pool: Vec<Option<S<'a>>>,
    variables: Renaming,
    labels: Renaming,
    functions: Renaming,
}

/// The statement lists of a statement, in the order of print. O(their number).
pub(super) fn each_list<'s, 'a>(stmt: &'s Statement<'a>, mut each: impl FnMut(&'s [Statement<'a>])) {
    let mut block = |stmt: &'s Statement<'a>| {
        let Statement::BlockStatement(node) = stmt else { unreachable!("the body of a statement is a block") };
        each(&node.body);
    };
    match unlabelled(stmt) {
        stmt @ Statement::BlockStatement(_) => block(stmt),
        Statement::IfStatement(node) => {
            block(&node.consequent);
            block(node.alternate.as_ref().expect("both blocks of an if"));
        }
        Statement::WhileStatement(node) => block(&node.body),
        Statement::ForStatement(node) => block(&node.body),
        Statement::ForOfStatement(node) => block(&node.body),
        Statement::SwitchStatement(node) => node.cases.iter().for_each(|case| each(&case.consequent)),
        Statement::TryStatement(node) => {
            each(&node.block.body);
            node.handler.iter().for_each(|handler| each(&handler.body.body));
            node.finalizer.iter().for_each(|block| each(&block.body));
        }
        _ => {}
    }
}

/// The statements of a list: not the hole a statement taken out of a block
/// leaves ([`Builder::take_from_block`]), nor the `break` that ends a case.
pub(super) fn statements<'s, 'a>(list: &'s [Statement<'a>]) -> impl Iterator<Item = &'s Statement<'a>> {
    list.iter().filter(|stmt| !matches!(stmt, Statement::EmptyStatement(_)) && !ends_case(stmt))
}

pub(super) fn unlabelled<'s, 'a>(stmt: &'s Statement<'a>) -> &'s Statement<'a> {
    if let Statement::LabeledStatement(node) = stmt { &node.body } else { stmt }
}

/// The variable a binder binds; `None` for a field of a rest that keeps its
/// label.
pub(super) fn bound(pattern: &BindingPattern<'_>) -> Option<u32> {
    let BindingPattern::BindingIdentifier(binder) = pattern else { unreachable!("a binder of one variable") };
    binder.symbol_id.get().map(|symbol| symbol.index() as u32)
}

/// Dropping a tree.
impl<'a> Builder<'a> {
    /// `e` is not used (the lowering's `Js::release`): every reference, binder
    /// and function literal at or below it is given to `given`, once for each
    /// the lowering built, so that the caller takes back what it counted. The
    /// bodies of the literals go too, and their headers have no body after it.
    /// The nodes stay in the arena; a piece of raw JavaScript among them
    /// prints no hole, since no text has it.
    ///
    /// Returns the number of nodes, one step for each. The operand stack is
    /// not read. Allocates only for a tree wider than any before it.
    pub fn release(&mut self, e: J<'a>, mut given: impl FnMut(Released)) -> u32 {
        let count = self.release_node(Node::Expression(&e.expr), &mut given);
        count + self.release_bodies(0, &mut given)
    }

    /// [`Builder::release`] of a statement. A declaration has no alias after
    /// it ([`Builder::alias_at`]).
    pub fn release_statement(&mut self, statement: S<'a>, mut given: impl FnMut(Released)) -> u32 {
        let count = self.release_node(Node::Statement(&statement.stmt), &mut given);
        count + self.release_bodies(0, &mut given)
    }

    /// [`Builder::release`] of the statements of `list`, which is consumed.
    pub fn release_list(&mut self, list: List, mut given: impl FnMut(Released)) -> u32 {
        self.scratch.dead.push(list);
        self.release_bodies(0, &mut given)
    }

    fn release_bodies(&mut self, mut count: u32, given: &mut impl FnMut(Released)) -> u32 {
        while let Some(list) = self.scratch.dead.pop() {
            for index in 0..list.len() {
                let statement = self.take(list, index);
                count += self.release_node(Node::Statement(&statement.stmt), given);
            }
        }
        count
    }

    /// The nodes of one tree; the bodies of its literals are left in
    /// `Scratch::dead`.
    fn release_node(&mut self, root: Node<'_, 'a>, given: &mut impl FnMut(Released)) -> u32 {
        let mut work: Vec<Node<'_, '_>> = recycle(std::mem::take(&mut self.tasks));
        let mut count = 0;
        work.push(root);
        while let Some(node) = work.pop() {
            count += 1;
            let expr = match node {
                Node::Expression(expr) => expr,
                Node::Statement(stmt) => {
                    self.release_binders(stmt, given);
                    Self::each_part(node, |part| work.push(part));
                    continue;
                }
            };
            let id = expr.node_id().index() as u32;
            let row = self.rows[id as usize];
            match row.kind {
                Kind::Fun => {
                    given(Released::Function(row.payload));
                    let body = self.literal_body(row.payload);
                    self.scratch.dead.push(body);
                }
                Kind::Var => given(Released::Var { variable: row.payload, id }),
                Kind::Named => given(Released::Named { id }),
                Kind::Json | Kind::Qualified | Kind::Raw => {}
                _ => {
                    if let Some(target) = self.assigned(expr, row) {
                        count += 1;
                        given(Released::Var { variable: self.rows[target as usize].payload, id: target });
                    }
                    Self::each_part(node, |part| work.push(part));
                }
            }
        }
        self.tasks = recycle(work);
        self.steps += u64::from(count);
        count
    }

    /// The nodes with a row directly below `node`: the operands of an
    /// expression; the expressions of a statement, then its statements. The
    /// body of a function literal is a list by header and is not among them; a
    /// JSON literal and an imported value have parts that are no nodes of the
    /// unit, and are not to be given. O(their number).
    pub(super) fn each_part<'s>(node: Node<'s, 'a>, mut each: impl FnMut(Node<'s, 'a>)) {
        match node {
            Node::Statement(stmt) => {
                Self::each_own(stmt, |value| each(Node::Expression(value)));
                each_list(stmt, |list| statements(list).map(Node::Statement).for_each(&mut each));
            }
            Node::Expression(expr) => Self::each_operand(expr, |operand| {
                if is_row(operand) {
                    each(Node::Expression(operand));
                }
            }),
        }
    }

    fn release_binders(&mut self, stmt: &Statement<'a>, given: &mut impl FnMut(Released)) {
        let row = self.statement_row(stmt);
        match row.kind {
            Kind::Declare => {
                self.forget_alias(stmt.node_id().index() as u32);
                given(Released::Binder(row.payload));
            }
            Kind::Rest | Kind::ForRange | Kind::ForOf | Kind::ForAwaitOf => given(Released::Binder(row.payload)),
            Kind::Try if row.payload != 0 => given(Released::Binder(row.payload - 1)),
            _ => {}
        }
        if row.kind == Kind::Rest {
            rest_pattern(stmt).properties.iter().filter_map(|field| bound(&field.value)).for_each(|field| given(Released::Binder(field)));
        }
    }
}

pub(super) fn rest_pattern<'s, 'a>(stmt: &'s Statement<'a>) -> &'s ObjectPattern<'a> {
    let Statement::VariableDeclaration(node) = stmt else { unreachable!("a rest declaration") };
    let BindingPattern::ObjectPattern(pattern) = &node.declarations[0].id else { unreachable!("a rest declaration") };
    pattern
}

/// Making a tree again.
impl<'a> Builder<'a> {
    /// A copy of `e` and everything below it, the bodies of its function
    /// literals too (the lowering's `Js::copy`). What the tree binds is fresh,
    /// by `fresh`: a reference to it in the copy is to the fresh variable, one
    /// to any other variable is as in `e`. The rows are the originals', and a
    /// block shares its `Shape`, which is never changed. `e` stays whole.
    ///
    /// One step per node made, and one per statement of a list; the text of a
    /// literal and of a name is copied in the arena. Outside the arena it
    /// allocates only for a tree larger than any copied before. A JSON
    /// literal is copied by recursion on its nesting ([`Builder::copy_leaf`]).
    pub fn copy(&mut self, e: &Expression<'a>, fresh: &mut impl Fresh) -> J<'a> {
        self.copy_nodes(Some(e), List::EMPTY, fresh);
        self.operands.pop().expect("the copy")
    }

    /// A copy of the statements of `list`, which stays whole, as a list in
    /// flight. As [`Builder::copy`].
    pub fn copy_list(&mut self, list: List, fresh: &mut impl Fresh) -> List {
        self.copy_nodes(None, list, fresh)
    }

    /// Leave the copy of `expr` on the operand stack and return the copy of
    /// `list`. While the nodes are read the pool is that of the copy: a list of
    /// it is moved by the length of the source's.
    fn copy_nodes(&mut self, expr: Option<&Expression<'a>>, list: List, fresh: &mut impl Fresh) -> List {
        let mark = self.stage_mark();
        let mut source = std::mem::replace(&mut self.pool, std::mem::take(&mut self.scratch.pool));
        let base = source.len() as u32;
        let result = {
            let mut work: Vec<Node<'_, '_>> = recycle(std::mem::take(&mut self.tasks));
            let mut order: Vec<Node<'_, '_>> = recycle(std::mem::take(&mut self.scratch.order));
            work.extend(expr.map(Node::Expression));
            work.extend(in_flight(&source, list));
            while let Some(node) = work.pop() {
                order.push(node);
                self.freshen(node, fresh);
                if let Node::Expression(expr) = node
                    && let row = self.row(expr)
                    && matches!(row.kind, Kind::Fun | Kind::Json | Kind::Qualified)
                {
                    if row.kind == Kind::Fun {
                        work.extend(in_flight(&source, self.body_of(row.payload)));
                    }
                    continue;
                }
                Self::each_part(node, |part| work.push(part));
            }
            for node in order.iter().rev() {
                match node {
                    Node::Expression(expr) => {
                        let copy = self.copy_expression(expr, base);
                        self.operands.push(copy);
                    }
                    Node::Statement(stmt) => {
                        let copy = self.copy_statement(stmt);
                        self.staged.push(copy);
                    }
                }
            }
            self.tasks = recycle(work);
            self.scratch.order = recycle(order);
            self.list(mark).after(base)
        };
        source.append(&mut self.pool);
        self.scratch.pool = std::mem::replace(&mut self.pool, source);
        self.scratch.variables.clear();
        self.scratch.labels.clear();
        self.scratch.functions.clear();
        result
    }

    /// The list of the function literal of `header`, which stays its body.
    pub(super) fn body_of(&self, header: u32) -> List {
        let body = self.literals[header as usize];
        assert!(body != List::TAKEN, "a copy of a function literal whose body is out");
        body
    }

    /// The statements of `list`, which stay in flight.
    pub(super) fn in_flight<'s>(&'s self, list: List) -> impl Iterator<Item = Node<'s, 'a>> {
        in_flight(&self.pool, list)
    }

    /// Ask for what the copy of `node` binds.
    fn freshen(&mut self, node: Node<'_, 'a>, fresh: &mut impl Fresh) {
        let Self { rows, raws, scratch: Scratch { variables, labels, functions, .. }, .. } = self;
        let mut variable = |source| variables.set(source, fresh.variable(source));
        let stmt = match node {
            Node::Expression(Expression::ArrowFunctionExpression(node)) => {
                let row = rows[node.node_id.get().index()];
                if row.kind != Kind::Fun {
                    return;
                }
                let mut this = None;
                if row.aux & fun::METHOD != 0
                    && let Some(source) = fresh.this(row.payload)
                {
                    let copy = fresh.variable(source);
                    variables.set(source, copy);
                    this = Some(copy);
                }
                for source in node.params.items.iter().filter_map(|parameter| bound(&parameter.pattern)) {
                    variables.set(source, fresh.variable(source));
                }
                functions.set(row.payload, fresh.function(row.payload, this));
                return;
            }
            Node::Expression(expr) => {
                let row = rows[expr.node_id().index()];
                if row.kind == Kind::Raw {
                    variable(raws[row.payload as usize].variable);
                }
                return;
            }
            Node::Statement(stmt) => stmt,
        };
        let row = rows[stmt.node_id().index()];
        match row.kind {
            Kind::Declare | Kind::Rest | Kind::ForRange | Kind::ForOf | Kind::ForAwaitOf => variable(row.payload),
            Kind::Try if row.payload != 0 => variable(row.payload - 1),
            _ => {}
        }
        if row.kind == Kind::Rest {
            rest_pattern(stmt).properties.iter().filter_map(|field| bound(&field.value)).for_each(&mut variable);
        }
        if let Statement::ForStatement(node) = unlabelled(stmt) {
            // The variable of the bound.
            let test = node.test.as_ref().expect("the test of a range loop");
            variable(rows[test.node_id().index()].payload);
        }
        if let Statement::LabeledStatement(node) = stmt {
            let label = node.label.node_id.get().index() as u32;
            labels.set(label, fresh.label(label));
        }
    }

    /// The node of `src` made of the copies of its operands, the last of the
    /// operand stack. One step.
    fn copy_expression(&mut self, src: &Expression<'a>, base: u32) -> J<'a> {
        let mut row = self.row(src);
        let span = src.span();
        let mut expr = match row.kind {
            Kind::Var => {
                row.payload = self.scratch.variables.get(row.payload);
                Expression::Identifier(ArenaBox::new_in(self.occurrence(row.payload), &self.ast))
            }
            Kind::Named | Kind::Number | Kind::Str | Kind::Bool | Kind::Null | Kind::Undefined | Kind::Json | Kind::Qualified => {
                return self.copy_leaf(src);
            }
            Kind::Raw => {
                let raw = self.raws[row.payload as usize];
                let variable = self.scratch.variables.get(raw.variable);
                row.payload = self.raws.len() as u32;
                self.raws.push(raw.named(variable));
                Expression::Identifier(ArenaBox::new_in(self.occurrence(variable), &self.ast))
            }
            Kind::Fun => {
                let len = self.body_of(row.payload).len();
                let body = self.last_list(len).after(base);
                row.payload = self.scratch.functions.get(row.payload);
                self.adopt_literal(row.payload, body);
                self.copy_literal(src)
            }
            _ => {
                // `Error: new Error()`: the copy of the `throw` gives it back.
                let bare = self.unstacked(row);
                let trailing = usize::from(bare.is_some());
                row = bare.unwrap_or(row);
                self.copy_node(src, trailing)
            }
        };
        *expr.span_mut() = span;
        self.attach(expr, row)
    }

    /// The arrow function of a literal with its parameters and its directive.
    fn copy_literal(&self, src: &Expression<'a>) -> Expression<'a> {
        let Expression::ArrowFunctionExpression(node) = src else { unreachable!("a function literal") };
        let mut items = ArenaVec::with_capacity_in(node.params.items.len(), &self.ast);
        items.extend(node.params.items.iter().map(|parameter| {
            let variable = self.scratch.variables.get(bound(&parameter.pattern).expect("a parameter"));
            FormalParameter::new(
                SPAN,
                ArenaVec::new_in(&self.ast),
                self.pattern(variable),
                None,
                None,
                false,
                None,
                false,
                false,
                &self.ast,
            )
        }));
        let parameters = FormalParameters::new(SPAN, FormalParameterKind::FormalParameter, items, None, &self.ast);
        let body = node.body.clone_in(self.ast.allocator());
        Expression::new_arrow_function_expression(SPAN, node.r#async, None, ArenaBox::new_in(parameters, &self.ast), None, body, &self.ast)
    }

    /// The node of `src`, of a kind with operands. What the print form adds
    /// beside the operands has no row and is copied as it is, but for the last
    /// `trailing` properties of an object, which are left out.
    fn copy_node(&mut self, src: &Expression<'a>, trailing: usize) -> Expression<'a> {
        let mut count = 0;
        Self::each_operand(src, |operand| count += usize::from(is_row(operand)));
        let from = self.operands.len() - count;
        // The name an assignment writes has a row and is no operand.
        let written = match src {
            Expression::AssignmentExpression(node) => match &node.left {
                AssignmentTarget::AssignmentTargetIdentifier(target) => Some(self.copy_target(target)),
                _ => None,
            },
            _ => None,
        };
        let Self { ast, operands, .. } = self;
        let ast = &*ast;
        let allocator = ast.allocator();
        let mut operands = operands.drain(from..);
        let mut part = |src: &Expression<'a>| match is_row(src) {
            true => operands.next().expect("the copy of an operand").expr,
            false => src.clone_in(allocator),
        };
        match src {
            Expression::UnaryExpression(node) => Expression::new_unary_expression(SPAN, node.operator, part(&node.argument), ast),
            Expression::BinaryExpression(node) => {
                let left = part(&node.left);
                Expression::new_binary_expression(SPAN, left, node.operator, part(&node.right), ast)
            }
            Expression::LogicalExpression(node) => {
                let left = part(&node.left);
                Expression::new_logical_expression(SPAN, left, node.operator, part(&node.right), ast)
            }
            Expression::ConditionalExpression(node) => {
                let (test, yes) = (part(&node.test), part(&node.consequent));
                Expression::new_conditional_expression(SPAN, test, yes, part(&node.alternate), ast)
            }
            Expression::SequenceExpression(node) => {
                let mut parts = ArenaVec::with_capacity_in(node.expressions.len(), ast);
                parts.extend(node.expressions.iter().map(part));
                Expression::new_sequence_expression(SPAN, parts, ast)
            }
            Expression::StaticMemberExpression(node) => {
                Expression::new_static_member_expression(SPAN, part(&node.object), node.property.clone_in(allocator), false, ast)
            }
            Expression::ComputedMemberExpression(node) => {
                let object = part(&node.object);
                Expression::new_computed_member_expression(SPAN, object, part(&node.expression), false, ast)
            }
            Expression::AssignmentExpression(node) => {
                let target = match &node.left {
                    AssignmentTarget::StaticMemberExpression(target) => {
                        let object = part(&target.object);
                        let read = StaticMemberExpression::new(target.span, object, target.property.clone_in(allocator), false, ast);
                        read.node_id.set(target.node_id.get());
                        AssignmentTarget::StaticMemberExpression(ArenaBox::new_in(read, ast))
                    }
                    AssignmentTarget::ComputedMemberExpression(target) => {
                        let object = part(&target.object);
                        let read = ComputedMemberExpression::new(target.span, object, part(&target.expression), false, ast);
                        read.node_id.set(target.node_id.get());
                        AssignmentTarget::ComputedMemberExpression(ArenaBox::new_in(read, ast))
                    }
                    _ => written.expect("the name written"),
                };
                Expression::new_assignment_expression(SPAN, node.operator, target, part(&node.right), ast)
            }
            Expression::CallExpression(node) => {
                let callee = match &node.callee {
                    // `callee.apply`.
                    Expression::StaticMemberExpression(apply) if !is_row(&node.callee) && is_row(&apply.object) => {
                        Expression::new_static_member_expression(SPAN, part(&apply.object), apply.property.clone_in(allocator), false, ast)
                    }
                    callee => part(callee),
                };
                let arguments = copy_arguments(&node.arguments, &mut part, ast);
                let mut call = CallExpression::new(SPAN, callee, None, arguments, false, ast);
                call.pure = node.pure;
                Expression::CallExpression(ArenaBox::new_in(call, ast))
            }
            Expression::NewExpression(node) => {
                let callee = part(&node.callee);
                let arguments = copy_arguments(&node.arguments, &mut part, ast);
                Expression::new_new_expression(SPAN, callee, None, arguments, ast)
            }
            Expression::ParenthesizedExpression(node) => Expression::new_parenthesized_expression(SPAN, part(&node.expression), ast),
            Expression::AwaitExpression(node) => Expression::new_await_expression(SPAN, part(&node.argument), ast),
            Expression::ArrayExpression(node) => Expression::new_array_expression(SPAN, copy_elements(node, &mut part, ast), ast),
            Expression::ObjectExpression(node) => {
                // With the room `with_stack` may need.
                let mut properties = ArenaVec::with_capacity_in(node.properties.capacity(), ast);
                properties.extend(
                    node.properties
                        .iter()
                        .take(node.properties.len() - trailing)
                        .map(|entry| copy_property(entry, part(property_value(entry)), ast)),
                );
                Expression::new_object_expression(SPAN, properties, ast)
            }
            Expression::TemplateLiteral(node) => {
                let mut values = ArenaVec::with_capacity_in(node.expressions.len(), ast);
                values.extend(node.expressions.iter().map(part));
                Expression::new_template_literal(SPAN, node.quasis.clone_in(allocator), values, ast)
            }
            Expression::TaggedTemplateExpression(node) => {
                let tag = part(&node.tag);
                let mut values = ArenaVec::with_capacity_in(node.quasi.expressions.len(), ast);
                values.extend(node.quasi.expressions.iter().map(part));
                let quasi = TemplateLiteral::new(SPAN, node.quasi.quasis.clone_in(allocator), values, ast);
                Expression::new_tagged_template_expression(SPAN, tag, None, quasi, ast)
            }
            _ => unreachable!("an expression no constructor of the builder makes"),
        }
    }

    /// The identifier an assignment writes, with a row of its own. One step.
    fn copy_target(&mut self, target: &IdentifierReference<'a>) -> AssignmentTarget<'a> {
        let mut row = self.rows[target.node_id.get().index()];
        let copy = if row.kind == Kind::Var {
            row.payload = self.scratch.variables.get(row.payload);
            self.occurrence(row.payload)
        } else {
            self.again(target)
        };
        let copy = self.attach(Expression::Identifier(ArenaBox::new_in(copy, &self.ast)), row);
        let Expression::Identifier(mut copy) = copy.expr else { unreachable!("just made") };
        copy.span = target.span;
        AssignmentTarget::AssignmentTargetIdentifier(copy)
    }

    /// The last `len` staged statements as a list of the copy.
    fn last_list(&mut self, len: usize) -> List {
        let mark = Mark((self.staged.len() - len) as u32);
        self.list(mark)
    }

    fn last_operand(&mut self) -> J<'a> {
        self.operands.pop().expect("the copy of an operand")
    }

    /// The statement `src` made again by its constructor, from the copies of
    /// its expressions and of its statements.
    fn copy_statement(&mut self, src: &Statement<'a>) -> S<'a> {
        let row = self.statement_row(src);
        let mut lens = [0; 3];
        let mut lists = 0;
        if row.kind != Kind::Switch {
            each_list(src, |list| {
                lens[lists] = statements(list).count();
                lists += 1;
            });
        }
        let variable = |b: &Self| b.scratch.variables.get(row.payload);
        let label = match src {
            Statement::LabeledStatement(node) => Some(&node.label),
            Statement::BreakStatement(node) => node.label.as_ref(),
            Statement::ContinueStatement(node) => node.label.as_ref(),
            _ => None,
        };
        let label = label.map(|label| self.scratch.labels.get(label.node_id.get().index() as u32));
        let mut copy = match unlabelled(src) {
            Statement::ExpressionStatement(_) => {
                let value = self.last_operand();
                self.exp(value)
            }
            Statement::ReturnStatement(_) => {
                let value = self.last_operand();
                self.return_(value)
            }
            Statement::ThrowStatement(_) => {
                let value = self.last_operand();
                self.throw(value)
            }
            Statement::VariableDeclaration(_) if row.kind == Kind::Rest => self.copy_rest(src, row),
            Statement::VariableDeclaration(node) => {
                let value = node.declarations[0].init.is_some().then(|| self.last_operand());
                self.declare(variable(self), row.aux, value)
            }
            Statement::IfStatement(_) => {
                let otherwise = self.last_list(lens[1]);
                let then = self.last_list(lens[0]);
                let test = self.last_operand();
                self.if_(test, then, otherwise)
            }
            Statement::BlockStatement(_) => {
                let list = self.last_list(lens[0]);
                self.block(list)
            }
            Statement::WhileStatement(_) => {
                let (body, test) = (self.last_list(lens[0]), self.last_operand());
                self.while_(label, test, body)
            }
            Statement::BreakStatement(_) => self.break_(label),
            Statement::ContinueStatement(_) => self.continue_(label),
            Statement::DebuggerStatement(_) => self.debugger(),
            Statement::ForOfStatement(node) => {
                let (body, iterable) = (self.last_list(lens[0]), self.last_operand());
                self.for_of(label, variable(self), iterable, body, node.r#await)
            }
            Statement::ForStatement(node) => {
                let Some(Expression::BinaryExpression(test)) = &node.test else { unreachable!("the test of a range loop") };
                let direction = match test.operator {
                    BinaryOperator::LessEqualThan => ForDirection::Upto,
                    BinaryOperator::GreaterEqualThan => ForDirection::Downto,
                    _ => ForDirection::Up,
                };
                let finish = self.scratch.variables.get(self.rows[test.node_id.get().index()].payload);
                let (body, end) = (self.last_list(lens[0]), self.last_operand());
                let bound = Bound { end, direction, finish };
                let first = self.last_operand();
                if row.kind == Kind::ForRange {
                    self.for_range(label, variable(self), Some(first), bound, body)
                } else {
                    self.for_range_existing(label, first, bound, body).expect("the target is the identifier it was")
                }
            }
            Statement::TryStatement(node) => {
                let finaliser = node.finalizer.is_some().then(|| self.last_list(lens[lists - 1]));
                let handler = node.handler.is_some().then(|| self.last_list(lens[1]));
                let body = self.last_list(lens[0]);
                let handler = handler.map(|list| (self.scratch.variables.get(row.payload - 1), list));
                self.try_(body, handler, finaliser)
            }
            Statement::SwitchStatement(node) => self.copy_switch(node, row),
            _ => unreachable!("a statement no constructor of the builder makes"),
        };
        if src.span() != SPAN {
            *copy.stmt.span_mut() = src.span();
        }
        copy
    }

    /// `let {label: field, ...variable} = value;`, as [`Builder::rest`].
    fn copy_rest(&mut self, src: &Statement<'a>, row: Row) -> S<'a> {
        let source = rest_pattern(src);
        let value = self.last_operand();
        let allocator = self.ast.allocator();
        let mut fields = ArenaVec::with_capacity_in(source.properties.len(), &self.ast);
        for field in &source.properties {
            let binder = match bound(&field.value) {
                Some(variable) => self.pattern(self.scratch.variables.get(variable)),
                None => field.value.clone_in(allocator),
            };
            fields.push(BindingProperty::new(SPAN, field.key.clone_in(allocator), binder, false, field.computed, &self.ast));
        }
        self.steps += fields.len() as u64;
        self.rest_of(self.scratch.variables.get(row.payload), row.aux, fields, value)
    }

    fn copy_switch(&mut self, node: &SwitchStatement<'a>, row: Row) -> S<'a> {
        let count: usize = node.cases.iter().map(|case| statements(&case.consequent).count()).sum();
        let Self { ast, staged, .. } = self;
        let from = staged.len() - count;
        let mut bodies = staged.drain(from..);
        let mut cases = ArenaVec::with_capacity_in(node.cases.len(), &*ast);
        for case in &node.cases {
            let mut body = ArenaVec::with_capacity_in(case.consequent.len(), &*ast);
            body.extend(bodies.by_ref().take(statements(&case.consequent).count()).map(|statement| statement.stmt));
            if case.consequent.last().is_some_and(ends_case) {
                body.push(Statement::new_break_statement(SPAN, None, &*ast));
            }
            cases.push(SwitchCase::new(SPAN, case.test.clone_in(ast.allocator()), body, &*ast));
        }
        drop(bodies);
        self.steps += (count + node.cases.len()) as u64;
        let value = self.last_operand();
        let stmt = Statement::new_switch_statement(SPAN, value.expr, cases, &self.ast);
        self.attach_statement(stmt, row)
    }
}

/// The statements of `list`, a run of `pool`.
fn in_flight<'s, 'a>(pool: &'s [Option<S<'a>>], list: List) -> impl Iterator<Item = Node<'s, 'a>> {
    list.of(pool).iter().map(|slot| Node::Statement(&slot.as_ref().expect("a statement taken twice").stmt))
}

/// The arguments of a call or of a `new`. The props of an element, the one
/// object without a row among them, are made of the copies in them.
fn copy_arguments<'a>(
    arguments: &[Argument<'a>],
    part: &mut impl FnMut(&Expression<'a>) -> Expression<'a>,
    ast: &oxc_ast::builder::AstBuilder<'a>,
) -> ArenaVec<'a, Argument<'a>> {
    let mut copies = ArenaVec::with_capacity_in(arguments.len(), ast);
    copies.extend(arguments.iter().map(|argument| {
        let copy = match argument_value(argument) {
            value @ Expression::ObjectExpression(props) if !is_row(value) => copy_props(props, part, ast),
            value => part(value),
        };
        match argument.is_spread() {
            true => Argument::SpreadElement(super::builder_shape::spread(copy, ast)),
            false => Argument::from(copy),
        }
    }));
    copies
}

fn copy_elements<'a>(
    node: &ArrayExpression<'a>,
    part: &mut impl FnMut(&Expression<'a>) -> Expression<'a>,
    ast: &oxc_ast::builder::AstBuilder<'a>,
) -> ArenaVec<'a, ArrayExpressionElement<'a>> {
    let mut elements = ArenaVec::with_capacity_in(node.elements.len(), ast);
    elements.extend(node.elements.iter().map(|element| {
        let copy = part(element_value(element));
        match element.is_spread() {
            true => ArrayExpressionElement::SpreadElement(super::builder_shape::spread(copy, ast)),
            false => ArrayExpressionElement::from(copy),
        }
    }));
    elements
}

/// The entry `source` around the copy of its value. A field that is left out
/// when it is `undefined` keeps its mark.
fn copy_property<'a>(
    source: &ObjectPropertyKind<'a>,
    value: Expression<'a>,
    ast: &oxc_ast::builder::AstBuilder<'a>,
) -> ObjectPropertyKind<'a> {
    match source {
        ObjectPropertyKind::SpreadProperty(_) => ObjectPropertyKind::SpreadProperty(super::builder_shape::spread(value, ast)),
        ObjectPropertyKind::ObjectProperty(node) => {
            let copy = super::builder_shape::property((node.key.clone_in(ast.allocator()), node.computed), value, ast);
            if let ObjectPropertyKind::ObjectProperty(copy) = &copy {
                copy.node_id.set(node.node_id.get());
            }
            copy
        }
    }
}

/// The props object of an element, which has no row.
fn copy_props<'a>(
    props: &ObjectExpression<'a>,
    part: &mut impl FnMut(&Expression<'a>) -> Expression<'a>,
    ast: &oxc_ast::builder::AstBuilder<'a>,
) -> Expression<'a> {
    let mut properties = ArenaVec::with_capacity_in(props.properties.len(), ast);
    for entry in &props.properties {
        let value = property_value(entry);
        let copy = match value {
            Expression::ArrayExpression(children) if !is_row(value) => {
                Expression::new_array_expression(SPAN, copy_elements(children, part, ast), ast)
            }
            value => part(value),
        };
        properties.push(copy_property(entry, copy, ast));
    }
    Expression::new_object_expression(SPAN, properties, ast)
}
