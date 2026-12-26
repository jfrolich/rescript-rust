//! Taking a node of the builder apart, and the rules J-E1 to J-E4 and J-E8 of
//! BACKEND_LOWERING 6 over its handles (THREE_TREES 11.4, "T6g: the rules on
//! operands").
//!
//! A rule consumes its operands and returns what is left of them. It decides
//! from the rows of the nodes in its hands and of their operands where those
//! are, never from a flag of a node above them: a substitution writes the
//! operand, not the facts of what holds it ([`Builder::substitute_parameters`]). What a
//! rule drops goes through [`Builder::release`], so that the lowering takes
//! back the references it counted.
//!
//! Nothing here recurses. A plain constructor of `emit/builder.rs` has the
//! name of the node; the rule over it has `_rule` behind it.
use super::builder::{Builder, J, Kind, Row, flag, num, recycle};
use super::builder_copy::{Fresh, Released};
use super::builder_program::is_same_import;
use super::builder_seal::sides;
use super::builder_shape::{argument_value, callee, element_value, is_row, property_value};
use crate::js_ir::build::exp::{FoldedSum, fold_sum};
use super::rules_m::RuntimeCall;
use crate::js_ir::op::{BinOp, LengthObject};
use crate::lambda::TagInfo;
use oxc_ast::ast::*;
use oxc_span::{GetSpan, GetSpanMut, SPAN, Span};
use oxc_syntax::operator::{BinaryOperator, LogicalOperator};

/// What the rules ask of the lowering's tables, by the ids the rows hold.
pub(crate) trait Ground: Fresh {
    /// The text of a string literal ([`Builder::string`]). O(1).
    fn text(&self, id: u32) -> &str;
    /// The id of `text`. O(length).
    fn intern(&mut self, text: &str) -> u32;
    /// The text a template without interpolation stands for, by the id of its
    /// segments. O(1).
    fn cooked(&self, template: u32) -> &str;
    /// Whether two variables are one: a variable and one made for a copy of
    /// its binder are (`Bir`'s `j_origin`). O(1).
    fn is_one_variable(&self, x: u32, y: u32) -> bool;
    /// The text of that template as it is spelled. O(1).
    fn source(&self, template: u32) -> &str;
    /// The next segment of the template that is being made.
    fn segment(&mut self, source: &str, semantic: &str);
    /// The id of the template of the segments since the last one. O(1).
    fn end_template(&mut self) -> u32;
    /// The segments of a template as they are spelled.
    fn sources(&self, template: u32) -> impl ExactSizeIterator<Item = &str>;
    /// The tag information of a block. O(1).
    fn tag(&self, id: u32) -> &TagInfo;
    /// `Primitive_int.div`, or `mod_` with `modulo`: the import and a call of
    /// it are the lowering's.
    fn int_call(&mut self, modulo: bool) -> RuntimeCall;
    /// Whether two blocks have equal tag information. O(its size).
    fn is_one_tag(&self, x: u32, y: u32) -> bool;
    /// What the rule dropped.
    fn released(&mut self, given: Released);
}

/// A rule lends what it was given.
impl<G: Ground> Ground for &mut G {
    fn text(&self, id: u32) -> &str {
        (**self).text(id)
    }
    fn intern(&mut self, text: &str) -> u32 {
        (**self).intern(text)
    }
    fn cooked(&self, template: u32) -> &str {
        (**self).cooked(template)
    }
    fn source(&self, template: u32) -> &str {
        (**self).source(template)
    }
    fn segment(&mut self, source: &str, semantic: &str) {
        (**self).segment(source, semantic);
    }
    fn end_template(&mut self) -> u32 {
        (**self).end_template()
    }
    fn sources(&self, template: u32) -> impl ExactSizeIterator<Item = &str> {
        (**self).sources(template)
    }
    fn tag(&self, id: u32) -> &TagInfo {
        (**self).tag(id)
    }
    fn int_call(&mut self, modulo: bool) -> RuntimeCall {
        (**self).int_call(modulo)
    }
    fn is_one_variable(&self, x: u32, y: u32) -> bool {
        (**self).is_one_variable(x, y)
    }
    fn is_one_tag(&self, x: u32, y: u32) -> bool {
        (**self).is_one_tag(x, y)
    }
    fn released(&mut self, given: Released) {
        (**self).released(given);
    }
}

/// The comparison that holds when `op` does not. Of `<` and its like only the
/// integer ones: a float comparison is false for NaN both ways. O(1).
pub(super) fn opposite(op: u8) -> Option<(BinOp, BinaryOperator)> {
    use BinaryOperator as B;
    const PAIRS: [(BinOp, BinOp, BinaryOperator); 6] = [
        (BinOp::EqEqEq, BinOp::NotEqEq, B::StrictInequality),
        (BinOp::NotEqEq, BinOp::EqEqEq, B::StrictEquality),
        (BinOp::Lt, BinOp::Ge, B::GreaterEqualThan),
        (BinOp::Ge, BinOp::Lt, B::LessThan),
        (BinOp::Le, BinOp::Gt, B::GreaterThan),
        (BinOp::Gt, BinOp::Le, B::LessEqualThan),
    ];
    PAIRS.iter().find(|pair| pair.0 as u8 == op).map(|pair| (pair.1, pair.2))
}

pub(super) fn is_op(row: Row, op: BinOp) -> bool {
    row.kind == Kind::Bin && row.aux == op as u8
}

/// Whether `row` is of an equality [`Builder::negate`] turns over.
fn is_equality(row: Row) -> bool {
    is_op(row, BinOp::EqEqEq) || is_op(row, BinOp::NotEqEq)
}

pub(super) fn is_junction(row: Row) -> bool {
    is_op(row, BinOp::And) || is_op(row, BinOp::Or)
}

/// The property of two member reads is one: one name, or one literal key.
/// O(length).
fn is_one_property(x: &Expression<'_>, y: &Expression<'_>) -> bool {
    match (x, y) {
        (Expression::StaticMemberExpression(x), Expression::StaticMemberExpression(y)) => x.property.name == y.property.name,
        (Expression::ComputedMemberExpression(x), Expression::ComputedMemberExpression(y)) => is_one_key(&x.expression, &y.expression),
        _ => false,
    }
}

fn is_one_key(x: &Expression<'_>, y: &Expression<'_>) -> bool {
    match (x, y) {
        (Expression::StringLiteral(x), Expression::StringLiteral(y)) => x.value == y.value,
        (Expression::NumericLiteral(x), Expression::NumericLiteral(y)) => x.value == y.value,
        (Expression::UnaryExpression(x), Expression::UnaryExpression(y)) => is_one_key(&x.argument, &y.argument),
        _ => false,
    }
}

/// The digits of a bigint literal, whose sign its row has. O(1).
pub(super) fn digits<'s>(expr: &'s Expression<'_>) -> &'s str {
    match expr {
        Expression::UnaryExpression(node) => digits(&node.argument),
        Expression::BigIntLiteral(node) => &node.value,
        _ => unreachable!("a bigint"),
    }
}

/// The object of the member read `expr`. O(1).
fn object<'s, 'a>(expr: &'s Expression<'a>) -> &'s Expression<'a> {
    match expr {
        Expression::StaticMemberExpression(node) => &node.object,
        Expression::ComputedMemberExpression(node) => &node.object,
        _ => unreachable!("a member read"),
    }
}

/// Taking a node apart.
impl<'a> Builder<'a> {
    /// The handle of a node that is out of its parent. O(1).
    pub(super) fn held(&self, expr: Expression<'a>) -> J<'a> {
        J { row: self.row(&expr), expr }
    }

    /// [`Builder::hold`] of an operand that knew what it stood in.
    fn hold_apart(&mut self, expr: Expression<'a>) {
        self.rows.put(expr.node_id().index(), None);
        self.hold(expr);
    }

    fn hold(&mut self, expr: Expression<'a>) {
        let operand = self.held(expr);
        self.operands.push(operand);
    }

    /// The operands of `e` on the operand stack, the last one first, so that
    /// [`Builder::pop`] gives them in the order its constructor was given them
    /// (the lowering's `Js::unpack_rev`); the node is gone. Returns their
    /// number. An operand the print form leaves out is there: the `undefined`
    /// of an optional field and the unit value of a call are made again. The
    /// name an assignment writes is its first operand. What is only of the
    /// print form is not: the tag of a variant, the `null` of a nullish test,
    /// the key of a member read.
    ///
    /// One step, and one per operand, each moved twice. Panics on a function
    /// literal and on a JSX element, which the lowering does not take apart.
    pub fn unpack_rev(&mut self, e: J<'a>) -> u32 {
        let from = self.operands.len();
        self.unpack(e);
        self.operands[from..].reverse();
        let count = (self.operands.len() - from) as u32;
        self.steps += 1 + u64::from(count);
        count
    }

    /// [`Builder::unpack_rev`] that leaves a node behind which holds nothing,
    /// with the id and the row of `e` (the lowering's `Js::take_operands`): the
    /// caller builds the node again from its row, or drops it.
    pub fn take_operands(&mut self, e: &mut J<'a>) -> u32 {
        let empty = Expression::new_null_literal(SPAN, &self.ast);
        empty.set_node_id(e.expr.node_id());
        let expr = std::mem::replace(&mut e.expr, empty);
        *e.expr.span_mut() = expr.span();
        self.unpack_rev(J { expr, row: e.row })
    }

    /// The operand pushed last. O(1). Panics when there is none.
    pub fn pop(&mut self) -> J<'a> {
        self.operands.pop().expect("an operand")
    }

    /// Operand `index` of `e`; the others are released, and so is a `Some` that
    /// prints as a call (the lowering's `Js::keep_operand`). One step per operand, and those of the releases.
    pub fn keep_operand(&mut self, e: J<'a>, index: usize, ground: &mut impl Ground) -> J<'a> {
        if e.row.kind == Kind::Optional && e.row.aux == 0 {
            ground.released(Released::Wrapped);
        }
        let from = self.operands.len();
        let count = self.unpack_rev(e) as usize;
        assert!(index < count, "operand {index} of {count}");
        let kept = self.operands.swap_remove(from + count - 1 - index);
        while self.operands.len() > from {
            let dropped = self.pop();
            self.drop_value(dropped, ground);
        }
        kept
    }

    pub(super) fn drop_value(&mut self, value: J<'a>, ground: &mut impl Ground) {
        self.release(value, |given| ground.released(given));
    }

    /// The operands of `e` pushed in order.
    fn unpack(&mut self, e: J<'a>) {
        let J { expr, row } = e;
        if row.kind == Kind::BlockLit {
            return self.unpack_block(expr, row);
        }
        match expr {
            // The digits under a negative literal are no operand.
            Expression::UnaryExpression(_) if row.kind == Kind::Number => {}
            Expression::UnaryExpression(node) => self.hold(node.unbox().argument),
            Expression::BinaryExpression(node) => {
                let node = node.unbox();
                self.hold(node.left);
                if row.kind != Kind::IsNullish {
                    self.hold(node.right);
                }
            }
            Expression::LogicalExpression(node) => {
                let node = node.unbox();
                self.hold(node.left);
                self.hold(node.right);
            }
            Expression::AssignmentExpression(node) => {
                let node = node.unbox();
                self.hold_apart(match node.left {
                    AssignmentTarget::StaticMemberExpression(target) => Expression::StaticMemberExpression(target),
                    AssignmentTarget::ComputedMemberExpression(target) => Expression::ComputedMemberExpression(target),
                    AssignmentTarget::AssignmentTargetIdentifier(target) => Expression::Identifier(target),
                    _ => unreachable!("an assignment target no constructor of the builder makes"),
                });
                self.hold(node.right);
            }
            Expression::ConditionalExpression(node) => {
                let node = node.unbox();
                self.hold(node.test);
                self.hold(node.consequent);
                self.hold(node.alternate);
            }
            Expression::SequenceExpression(node) => node.unbox().expressions.into_iter().for_each(|part| self.hold(part)),
            _ if matches!(row.kind, Kind::Qualified | Kind::Json) => {}
            Expression::StaticMemberExpression(node) => self.hold_apart(node.unbox().object),
            Expression::ComputedMemberExpression(node) => {
                let node = node.unbox();
                self.hold_apart(node.object);
                if row.kind == Kind::Index {
                    self.hold(node.expression);
                }
            }
            Expression::CallExpression(node) => self.unpack_call(node.unbox(), row),
            Expression::NewExpression(node) => {
                let node = node.unbox();
                self.hold(node.callee);
                node.arguments.into_iter().for_each(|argument| self.hold_argument(argument));
            }
            Expression::ParenthesizedExpression(node) => self.hold(node.unbox().expression),
            Expression::AwaitExpression(node) => self.hold(node.unbox().argument),
            Expression::ArrayExpression(node) => node.unbox().elements.into_iter().for_each(|element| self.hold_element(element)),
            Expression::ObjectExpression(node) => node.unbox().properties.into_iter().for_each(|entry| self.hold_property(entry)),
            Expression::TemplateLiteral(node) => node.unbox().expressions.into_iter().for_each(|value| self.hold(value)),
            Expression::TaggedTemplateExpression(node) => {
                let node = node.unbox();
                self.hold(node.tag);
                node.quasi.expressions.into_iter().for_each(|value| self.hold(value));
            }
            Expression::Identifier(_)
            | Expression::NullLiteral(_)
            | Expression::BooleanLiteral(_)
            | Expression::StringLiteral(_)
            | Expression::NumericLiteral(_)
            | Expression::BigIntLiteral(_) => {}
            _ => unreachable!("the operands of a {:?}", row.kind),
        }
    }

    fn hold_argument(&mut self, argument: Argument<'a>) {
        self.hold(match argument {
            Argument::SpreadElement(node) => node.unbox().argument,
            argument => argument.into_expression(),
        });
    }

    fn hold_element(&mut self, element: ArrayExpressionElement<'a>) {
        self.hold(match element {
            ArrayExpressionElement::SpreadElement(node) => node.unbox().argument,
            element => element.into_expression(),
        });
    }

    fn hold_property(&mut self, entry: ObjectPropertyKind<'a>) {
        self.hold(match entry {
            ObjectPropertyKind::ObjectProperty(node) => node.unbox().value,
            ObjectPropertyKind::SpreadProperty(node) => node.unbox().argument,
        });
    }

    fn unpack_call(&mut self, node: CallExpression<'a>, row: Row) {
        let mut arguments = node.arguments.into_iter();
        match row.kind {
            Kind::Call => {
                self.hold(node.callee);
                arguments.for_each(|argument| self.hold_argument(argument));
                if row.aux == 1 {
                    let unit = self.undefined(true);
                    self.operands.push(unit);
                }
            }
            // `Primitive_option.some(value)`, whose unit value is not written.
            Kind::Optional => match arguments.next() {
                Some(value) => self.hold_argument(value),
                None => {
                    let unit = self.undefined(true);
                    self.operands.push(unit);
                }
            },
            // `callee.apply(null, args)`.
            Kind::FlatCall => {
                let Expression::StaticMemberExpression(apply) = node.callee else { unreachable!("the callee of a flat call") };
                self.hold(apply.unbox().object);
                self.hold_argument(arguments.nth(1).expect("the arguments of a flat call"));
            }
            Kind::RecordRest => self.hold_argument(arguments.next().expect("the source of a rest")),
            kind => unreachable!("the operands of a {kind:?}"),
        }
    }

    /// The operands of a block, with the ones left out where they were.
    fn unpack_block(&mut self, expr: Expression<'a>, row: Row) {
        let node = match expr {
            Expression::ArrayExpression(node) => {
                return node.unbox().elements.into_iter().for_each(|element| self.hold_element(element));
            }
            Expression::ObjectExpression(node) => node.unbox(),
            _ => unreachable!("a block"),
        };
        let shape = self.shape(row);
        let written = shape.written(node.properties.len());
        let mut left_out = shape.run();
        let mut index = 0;
        for entry in node.properties.into_iter().skip(written.start).take(written.len()) {
            while self.unpack_left_out(&mut left_out, index) {
                index += 1;
            }
            self.hold_property(entry);
            index += 1;
        }
        while self.unpack_left_out(&mut left_out, index) {
            index += 1;
        }
    }

    /// Push operand `index` when it is the next of the run `left_out`.
    fn unpack_left_out(&mut self, left_out: &mut std::ops::Range<usize>, index: usize) -> bool {
        let next = self.omitted[..left_out.end].get(left_out.start).filter(|next| next.index() == index);
        let Some(unit) = next.map(|next| next.is_unit()) else { return false };
        left_out.start += 1;
        let undefined = self.undefined(unit);
        self.operands.push(undefined);
        true
    }
}

/// Whether two expressions are equal.
impl<'a> Builder<'a> {
    /// Whether `left` and `right` are equal as the rules compare them
    /// (`js_analyzer.ml:230`, `eq_expression`).
    /// Partial on purpose: a kind OCaml does not compare is unequal to itself,
    /// a float, a string append and a function among them.
    ///
    /// One step per pair of nodes read, the pair that differs included, added
    /// to `steps`; it stops there. At most the nodes of the smaller tree, and
    /// the bytes of the texts compared. Allocates only for a tree wider than
    /// any walked before.
    pub fn equal(&mut self, left: &Expression<'a>, right: &Expression<'a>, ground: &impl Ground, steps: &mut usize) -> bool {
        let mut work = recycle(std::mem::take(&mut self.tasks));
        let same = self.is_one_value(left, right, ground, &mut work, steps);
        self.tasks = recycle(work);
        same
    }

    /// [`Builder::equal`] with the caller's `work`, whatever is in it.
    pub(super) fn is_one_value<'s>(
        &self,
        left: &'s Expression<'a>,
        right: &'s Expression<'a>,
        ground: &impl Ground,
        work: &mut Vec<(&'s Expression<'a>, &'s Expression<'a>)>,
        steps: &mut usize,
    ) -> bool {
        work.clear();
        work.push((left, right));
        while let Some((x, y)) = work.pop() {
            *steps += 1;
            if !self.is_one_node(x, y, ground, work) {
                return false;
            }
        }
        true
    }

    /// Whether `x` and `y` are equal but for their operands, which are pushed
    /// pair by pair, the first pair last. O(arity), and the bytes of a text.
    fn is_one_node<'s>(
        &self,
        x: &'s Expression<'a>,
        y: &'s Expression<'a>,
        ground: &impl Ground,
        work: &mut Vec<(&'s Expression<'a>, &'s Expression<'a>)>,
    ) -> bool {
        let (rx, ry) = (self.row(x), self.row(y));
        if rx.kind != ry.kind {
            return false;
        }
        match (rx.kind, x, y) {
            (Kind::Null, ..) => true,
            (Kind::Undefined | Kind::Bool, ..) => rx.aux == ry.aux,
            (Kind::Var, ..) => ground.is_one_variable(rx.payload, ry.payload),
            (Kind::Named, Expression::Identifier(x), Expression::Identifier(y)) => x.name == y.name,
            // A default import has one member, so that the node lacks it
            // costs nothing.
            (Kind::Qualified, ..) => is_same_import(x, y),
            (Kind::Number, ..) => match (rx.aux & num::CLASS, ry.aux & num::CLASS) {
                (num::INT, num::INT) => rx.payload == ry.payload,
                (num::BIGINT, num::BIGINT) => rx.aux == ry.aux && digits(x) == digits(y),
                _ => false,
            },
            (Kind::Str, Expression::StringLiteral(x), Expression::StringLiteral(y)) => x.value == y.value,
            // Without interpolation; the raw text decides the cooked one.
            (Kind::Template, Expression::TemplateLiteral(x), Expression::TemplateLiteral(y)) => {
                rx.aux == 1 && ry.aux == 1 && x.quasis[0].value.raw == y.quasis[0].value.raw
            }
            (Kind::Dot, ..) => {
                work.push((object(x), object(y)));
                rx.aux == 0 && ry.aux == 0 && rx.payload == ry.payload && is_one_property(x, y)
            }
            (Kind::Index, Expression::ComputedMemberExpression(x), Expression::ComputedMemberExpression(y)) => {
                work.push((&x.expression, &y.expression));
                work.push((&x.object, &y.object));
                true
            }
            (Kind::Bin, Expression::BinaryExpression(x), Expression::BinaryExpression(y)) => {
                work.push((&x.right, &y.right));
                work.push((&x.left, &y.left));
                rx.aux == ry.aux
            }
            (Kind::Bin, Expression::LogicalExpression(x), Expression::LogicalExpression(y)) => {
                work.push((&x.right, &y.right));
                work.push((&x.left, &y.left));
                rx.aux == ry.aux
            }
            (Kind::Bin, Expression::AssignmentExpression(x), Expression::AssignmentExpression(y)) => {
                work.push((&x.right, &y.right));
                self.is_one_target(&x.left, &y.left, ground, work)
            }
            (Kind::Seq, Expression::SequenceExpression(x), Expression::SequenceExpression(y)) => {
                work.extend(x.expressions.iter().zip(&y.expressions).rev());
                x.expressions.len() == y.expressions.len()
            }
            // A `Some` without an argument is the one of the unit value.
            (Kind::Optional, ..) => {
                let inner = |expr: &'s Expression<'a>| match expr {
                    Expression::ParenthesizedExpression(node) => Some(&node.expression),
                    Expression::CallExpression(node) => node.arguments.first().map(argument_value),
                    _ => unreachable!("a `Some`"),
                };
                let (x, y) = (inner(x), inner(y));
                work.extend(x.zip(y));
                rx.aux == ry.aux && x.is_some() == y.is_some()
            }
            (Kind::Call, Expression::CallExpression(x), Expression::CallExpression(y)) => {
                let pair = |(x, y): (&'s Argument<'a>, &'s Argument<'a>)| (argument_value(x), argument_value(y));
                work.extend(x.arguments.iter().zip(&y.arguments).rev().map(pair));
                work.extend(callee(&x.callee).zip(callee(&y.callee)));
                rx.aux == ry.aux && x.arguments.len() == y.arguments.len()
            }
            (Kind::BlockLit, ..) => rx.aux == ry.aux && self.is_one_block((x, rx), (y, ry), ground, work),
            _ => false,
        }
    }

    /// [`Builder::is_one_node`] of what two assignments write.
    fn is_one_target<'s>(
        &self,
        x: &'s AssignmentTarget<'a>,
        y: &'s AssignmentTarget<'a>,
        ground: &impl Ground,
        work: &mut Vec<(&'s Expression<'a>, &'s Expression<'a>)>,
    ) -> bool {
        let row = |id: usize| self.rows[id];
        match (x, y) {
            (AssignmentTarget::AssignmentTargetIdentifier(x), AssignmentTarget::AssignmentTargetIdentifier(y)) => {
                let (rx, ry) = (row(x.node_id.get().index()), row(y.node_id.get().index()));
                match (rx.kind, ry.kind) {
                    (Kind::Var, Kind::Var) => ground.is_one_variable(rx.payload, ry.payload),
                    (Kind::Named, Kind::Named) => x.name == y.name,
                    (Kind::Qualified, Kind::Qualified) => x.reference_id == y.reference_id,
                    _ => false,
                }
            }
            (AssignmentTarget::StaticMemberExpression(x), AssignmentTarget::StaticMemberExpression(y)) => {
                let (rx, ry) = (row(x.node_id.get().index()), row(y.node_id.get().index()));
                work.push((&x.object, &y.object));
                rx.kind == ry.kind && rx.aux == 0 && ry.aux == 0 && rx.payload == ry.payload && x.property.name == y.property.name
            }
            (AssignmentTarget::ComputedMemberExpression(x), AssignmentTarget::ComputedMemberExpression(y)) => {
                let (rx, ry) = (row(x.node_id.get().index()), row(y.node_id.get().index()));
                if rx.kind != ry.kind {
                    return false;
                }
                let index = rx.kind == Kind::Index;
                if index {
                    work.push((&x.expression, &y.expression));
                }
                work.push((&x.object, &y.object));
                index || rx.kind == Kind::Dot && rx.aux == 0 && ry.aux == 0 && rx.payload == ry.payload && is_one_key(&x.expression, &y.expression)
            }
            _ => false,
        }
    }

    /// [`Builder::is_one_node`] of two blocks of one mutability. What they
    /// leave out is compared here, entry by entry.
    fn is_one_block<'s>(
        &self,
        (x, rx): (&'s Expression<'a>, Row),
        (y, ry): (&'s Expression<'a>, Row),
        ground: &impl Ground,
        work: &mut Vec<(&'s Expression<'a>, &'s Expression<'a>)>,
    ) -> bool {
        let (sx, sy) = (self.shape(rx), self.shape(ry));
        if self.omitted[sx.run()] != self.omitted[sy.run()] || !ground.is_one_tag(sx.info, sy.info) {
            return false;
        }
        match (x, y) {
            (Expression::ArrayExpression(x), Expression::ArrayExpression(y)) => {
                work.extend(x.elements.iter().map(element_value).zip(y.elements.iter().map(element_value)).rev());
                x.elements.len() == y.elements.len()
            }
            (Expression::ObjectExpression(x), Expression::ObjectExpression(y)) => {
                let x = &x.properties[sx.written(x.properties.len())];
                let y = &y.properties[sy.written(y.properties.len())];
                work.extend(x.iter().map(property_value).zip(y.iter().map(property_value)).rev());
                x.len() == y.len()
            }
            _ => false,
        }
    }
}

/// The rules.
impl<'a> Builder<'a> {
    /// The text of a string literal, or of a template without interpolation
    /// (`js_exp_make.ml:709`, `string_literal_semantic`). O(1).
    fn literal_text(row: Row, ground: &impl Ground) -> Option<&str> {
        match row.kind {
            Kind::Str => Some(ground.text(row.payload)),
            Kind::Template if row.aux == 1 => Some(ground.cooked(row.payload)),
            _ => None,
        }
    }

    /// The literal of two texts one after the other, located at `span`.
    /// `None` when `left` or `right` is no literal. O(length).
    fn joined(&mut self, left: Row, right: Row, span: Span, ground: &mut impl Ground) -> Option<J<'a>> {
        let mut text = std::mem::take(&mut self.text);
        text.clear();
        let both = Self::literal_text(left, ground).zip(Self::literal_text(right, ground));
        if let Some((left, right)) = both {
            text.push_str(left);
            text.push_str(right);
        }
        let literal = both.is_some().then(|| {
            let id = ground.intern(&text);
            let mut literal = self.string(&text, id);
            *literal.expr.span_mut() = span;
            literal
        });
        self.text = text;
        literal
    }

    /// The operands of a string append.
    fn halves(&self, append: J<'a>) -> (J<'a>, J<'a>) {
        let Expression::BinaryExpression(node) = append.expr else { unreachable!("a string append") };
        let node = node.unbox();
        (self.held(node.left), self.held(node.right))
    }

    /// The row of the left (`false`) or right operand of a string append;
    /// `None` for any other node. O(1).
    fn half(&self, append: &J<'a>, right: bool) -> Option<Row> {
        let (Kind::StrAppend, Expression::BinaryExpression(node)) = (append.row.kind, &append.expr) else { return None };
        Some(self.row(if right { &node.right } else { &node.left }))
    }

    /// J-E1 (`js_exp_make.ml:720`, `string_append`): the empty literal goes,
    /// and literals that meet are joined, through the association on either
    /// side.
    ///
    /// Each turn but the last joins two literals or takes an append out, so
    /// the turns are at most the appends of the two operands. A joined literal
    /// is copied, so `n` literals of a chain cost the sum of the lengths so
    /// far, as in OCaml. A right operand that waits is on the operand stack.
    pub fn append_rule(&mut self, mut left: J<'a>, mut right: J<'a>, ground: &mut impl Ground) -> J<'a> {
        let waiting = self.operands.len();
        loop {
            self.steps += 1;
            let is_literal = |row: Row| row.kind == Kind::Str || row.kind == Kind::Template && row.aux == 1;
            let is_empty = |row: Row, ground: &_| Self::literal_text(row, ground).is_some_and(str::is_empty);
            let (literal, literal_right) = (is_literal(left.row), is_literal(right.row));
            let value = if is_empty(left.row, ground) {
                right
            } else if is_empty(right.row, ground) {
                left
            } else if literal && literal_right {
                self.joined(left.row, right.row, SPAN, ground).expect("two literals")
            } else {
                let last = self.half(&left, true).filter(|row| is_literal(*row));
                let first = self.half(&right, false).filter(|row| is_literal(*row));
                match (last, first) {
                    // `(a ^ "b") ^ ("c" ^ d)` is `(a ^ "bc") ^ d`.
                    (Some(_), Some(_)) => {
                        let ((a, b), (c, d)) = (self.halves(left), self.halves(right));
                        self.operands.push(d);
                        left = a;
                        right = self.joined(b.row, c.row, b.expr.span(), ground).expect("two literals");
                        continue;
                    }
                    // `"a" ^ ("b" ^ c)` is `"ab" ^ c`.
                    (_, Some(_)) if literal => {
                        let (b, c) = self.halves(right);
                        left = self.joined(left.row, b.row, left.expr.span(), ground).expect("two literals");
                        right = c;
                        continue;
                    }
                    // `(c ^ "b") ^ "a"` is `c ^ "ba"`.
                    (Some(_), _) if literal_right => {
                        let (c, b) = self.halves(left);
                        left = c;
                        right = self.joined(b.row, right.row, b.expr.span(), ground).expect("two literals");
                        continue;
                    }
                    _ => self.str_append(left, right),
                }
            };
            if self.operands.len() == waiting {
                return value;
            }
            left = value;
            right = self.pop();
        }
    }

    /// J-E2 (`js_exp_make.ml:702` and `:715`, `array_length` and
    /// `string_length`): the length of a literal. An array or a block that is
    /// not pure keeps its elements. O(1), O(length) of a string, and the
    /// release of what goes.
    pub fn length_rule(&mut self, value: J<'a>, of: LengthObject, ground: &mut impl Ground) -> J<'a> {
        let length = match (of, value.row.kind) {
            (LengthObject::Array, Kind::Array | Kind::BlockLit) if value.row.has(flag::PURE) => Some(self.arity(&value.expr) as i32),
            (LengthObject::String, _) => Self::literal_text(value.row, ground)
                .map(|text| crate::string_literal::utf16_length(text).expect("the text of a literal") as i32),
            // The parameter for `this` is not among them.
            (LengthObject::Function, Kind::Fun) => {
                let Expression::ArrowFunctionExpression(node) = &value.expr else { unreachable!("a function literal") };
                Some(node.params.items.len() as i32)
            }
            _ => None,
        };
        match length {
            Some(length) => {
                self.drop_value(value, ground);
                self.int(length)
            }
            None => self.length(value),
        }
    }

    /// J-E3 (`js_exp_make.ml:1786`, `is_null_undefined`): the test of a
    /// literal, which is dropped with its effects, as OCaml does. O(1), and
    /// the release.
    pub fn is_nullish_rule(&mut self, value: J<'a>, ground: &mut impl Ground) -> J<'a> {
        let nullish = match value.row.kind {
            Kind::Null | Kind::Undefined => true,
            Kind::Number | Kind::Array | Kind::BlockLit => false,
            _ => return self.is_nullish(value),
        };
        self.drop_value(value, ground);
        self.boolean(nullish)
    }

    /// J-E4 (`js_exp_make.ml:785`, `bin`, and what `float_add` and `float_minus`
    /// fold, `fold_sum`). O(1); of `===`, one step per `Some` around both
    /// operands, and the release of what goes; of `&&` and `||`, the cost of J-E5
    /// and J-E6 (`emit/rules_logic.rs`).
    pub fn bin_rule(&mut self, op: BinOp, left: J<'a>, right: J<'a>, ground: &mut impl Ground) -> J<'a> {
        match op {
            BinOp::And => return self.and_rule(left, right, ground),
            BinOp::Or => return self.or_rule(left, right, ground),
            BinOp::EqEqEq => return self.strict_equality_rule(left, right, ground),
            BinOp::Plus | BinOp::Minus => {
                if let Some(r) = right.row.int() {
                    let behind = match &left.expr {
                        Expression::BinaryExpression(node)
                            if left.row.kind == Kind::Bin && left.row.aux == BinOp::Plus as u8 =>
                        {
                            self.row(&node.right).int()
                        }
                        _ => None,
                    };
                    match fold_sum(op, left.row.int(), behind, r) {
                        Some(FoldedSum::Literal(sum)) => {
                            self.drop_value(left, ground);
                            self.drop_value(right, ground);
                            return self.int(sum);
                        }
                        Some(FoldedSum::Less(positive)) => {
                            let mut positive = self.int(positive);
                            *positive.expr.span_mut() = right.expr.span();
                            return self.bin(BinOp::Minus, left, positive);
                        }
                        Some(FoldedSum::More(sum)) => {
                            let first = self.keep_operand(left, 0, ground);
                            self.drop_value(right, ground);
                            let sum = self.int(sum);
                            return self.bin(BinOp::Plus, first, sum);
                        }
                        None => {}
                    }
                }
            }
            BinOp::Ge if self.is_length_and_zero(&left, &right) && self.row(object(&left.expr)).has(flag::PURE) => {
                self.drop_value(left, ground);
                return self.boolean(true);
            }
            BinOp::Gt if self.is_length_and_zero(&left, &right) => return self.bin(BinOp::NotEqEq, left, right),
            _ => {}
        }
        self.bin(op, left, right)
    }

    fn is_length_and_zero(&self, left: &J<'a>, right: &J<'a>) -> bool {
        left.row.kind == Kind::Length && right.row.int() == Some(0)
    }

    /// `===` of J-E4 (`js_exp_make.ml:764`, `triple_equal`).
    fn strict_equality_rule(&mut self, mut left: J<'a>, mut right: J<'a>, ground: &mut impl Ground) -> J<'a> {
        while left.row.kind == Kind::Optional && right.row.kind == Kind::Optional {
            left = self.keep_operand(left, 0, ground);
            right = self.keep_operand(right, 0, ground);
        }
        let (l, r) = (left.row, right.row);
        let is_nullish = |row: Row| matches!(row.kind, Kind::Null | Kind::Undefined);
        // Neither `null` nor `undefined`, and without an effect.
        let is_present = |row: Row| {
            row.has(flag::PURE)
                && matches!(row.kind, Kind::Bool | Kind::Number | Kind::Typeof | Kind::Fun | Kind::Array | Kind::BlockLit)
        };
        let is_some = |row: Row| row.has(flag::PURE) && row.kind == Kind::Optional;
        let equal = if is_nullish(l) && is_nullish(r) {
            Some(l.kind == r.kind)
        } else if is_nullish(l) && is_present(r)
            || is_nullish(r) && is_present(l)
            || l.kind == Kind::Undefined && is_some(r)
            || r.kind == Kind::Undefined && is_some(l)
        {
            Some(false)
        } else {
            l.int().zip(r.int()).map(|(l, r)| l == r)
        };
        let Some(equal) = equal else { return self.bin(BinOp::EqEqEq, left, right) };
        self.drop_value(left, ground);
        self.drop_value(right, ground);
        self.boolean(equal)
    }

    /// J-E8 (`js_exp_make.ml:1308`, `not`): the literal, the operand of a `!`,
    /// the opposite comparison, or De Morgan where every part can be negated;
    /// else the negation. A comparison and a junction are turned where they
    /// are: they keep their id and their location, a literal does not.
    ///
    /// One step for a leaf. For `&&` and `||`, one per node of the tree they
    /// make until a part cannot be negated, and as many again when all can.
    pub fn not_rule(&mut self, value: J<'a>) -> J<'a> {
        let J { mut expr, row } = value;
        if let Some(value) = row.int() {
            return self.boolean(value == 0);
        }
        match row.kind {
            Kind::Bool => return self.boolean(row.aux == 0),
            Kind::Not => return self.under_not(expr),
            Kind::Bin => {
                if let (Some((op, operator)), Expression::BinaryExpression(node)) = (opposite(row.aux), &mut expr) {
                    node.operator = operator;
                    self.steps += 1;
                    self.rows[node.node_id.get().index()].aux = op as u8;
                    return self.held(expr);
                }
                if is_junction(row) && self.can_negate(&expr) {
                    self.negate(&mut expr);
                    return self.held(expr);
                }
            }
            _ => {}
        }
        self.not(J { expr, row })
    }

    pub(super) fn under_not(&self, expr: Expression<'a>) -> J<'a> {
        let Expression::UnaryExpression(node) = expr else { unreachable!("a negation") };
        self.held(node.unbox().argument)
    }

    /// Whether [`Builder::negate`] can turn `expr` over
    /// (`js_exp_make.ml:822`, `push_negation`, gives something). One step per
    /// node read; stops at the first that cannot.
    fn can_negate(&mut self, expr: &Expression<'a>) -> bool {
        let mut work: Vec<&Expression<'a>> = recycle(std::mem::take(&mut self.spare));
        work.push(expr);
        let mut can = true;
        while can && let Some(expr) = work.pop() {
            self.steps += 1;
            let row = self.row(expr);
            if is_junction(row) {
                let Expression::LogicalExpression(node) = expr else { unreachable!("a junction") };
                work.push(&node.right);
                work.push(&node.left);
            } else {
                can = matches!(row.kind, Kind::Not | Kind::Bool) || is_equality(row);
            }
        }
        self.spare = recycle(work);
        can
    }

    /// Turn `expr` over, all of whose parts [`Builder::can_negate`] accepts.
    /// A junction's flags are those its constructor computes: `||` over two
    /// `===` may print as one nullish test, `&&` over two `!==` may not. One
    /// step per node.
    fn negate(&mut self, expr: &mut Expression<'a>) {
        let mut work: Vec<&mut Expression<'a>> = recycle(std::mem::take(&mut self.spare));
        // The id of each junction and those of its parts, parents first.
        let mut turned = std::mem::take(&mut self.path);
        work.push(expr);
        while let Some(expr) = work.pop() {
            self.steps += 1;
            let id = expr.node_id().index();
            let row = self.rows[id];
            match (row.kind, &mut *expr) {
                (Kind::Not, _) => {
                    let negation = std::mem::replace(expr, Expression::new_null_literal(SPAN, &self.ast));
                    *expr = self.under_not(negation).expr;
                }
                (Kind::Bool, Expression::BooleanLiteral(node)) => {
                    node.value = !node.value;
                    node.span = SPAN;
                    self.rows[id].aux ^= 1;
                }
                (Kind::Bin, Expression::BinaryExpression(node)) => {
                    let (op, operator) = opposite(row.aux).expect("an equality");
                    node.operator = operator;
                    self.rows[id].aux = op as u8;
                }
                (Kind::Bin, Expression::LogicalExpression(node)) => {
                    let (op, operator) = match node.operator {
                        LogicalOperator::And => (BinOp::Or, LogicalOperator::Or),
                        _ => (BinOp::And, LogicalOperator::And),
                    };
                    node.operator = operator;
                    self.rows[id].aux = op as u8;
                    let (left, right) = sides(expr);
                    turned.extend([id as u32, self.id_negated(left), self.id_negated(right)]);
                    work.push(right);
                    work.push(left);
                }
                _ => unreachable!("a part that cannot be negated"),
            }
        }
        for ids in turned.chunks_exact(3).rev() {
            let [id, left, right] = [ids[0], ids[1], ids[2]].map(|id| id as usize);
            let op = if is_op(self.rows[id], BinOp::And) { BinOp::And } else { BinOp::Or };
            self.rows[id] = Self::bin_row(op, self.rows[left], self.rows[right]);
        }
        turned.clear();
        self.path = turned;
        self.spare = recycle(work);
    }

    /// The id of `expr` once it is negated: a `!` gives way to its operand.
    fn id_negated(&self, expr: &Expression<'a>) -> u32 {
        let expr = match expr {
            Expression::UnaryExpression(node) if self.row(expr).kind == Kind::Not => &node.argument,
            _ => expr,
        };
        debug_assert!(is_row(expr));
        expr.node_id().index() as u32
    }
}

#[cfg(test)]
#[path = "rules_e_tests.rs"]
pub(super) mod tests;
