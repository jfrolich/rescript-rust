//! Where a node of the finished file begins, from the first token
//! `oxc_codegen` maps (THREE_TREES 11.4, "T6y").
//!
//! A located node holds its position as its span (`sourcemap::holding`), and a
//! token gets a row of [`Spans`]. `oxc_codegen` writes
//! no mapping for a call, a member read or a binary expression: such a node
//! begins where its first part does, or some parentheses before it. [`place`]
//! gives the position of each of them to the first token in it, with the bytes
//! between the two. It runs after the seal, and with a source map only.
use super::builder::{Builder, Kind, var};
use super::sourcemap::{Spans, held};
use crate::lambda::LamLoc;
use oxc_ast::ast::*;
use oxc_span::{GetSpanMut, SPAN, Span};
use oxc_syntax::operator::LogicalOperator;
use oxc_syntax::precedence::{GetPrecedence, Precedence};

/// The literals and `this`: a token of their own, and no part.
macro_rules! literal {
    () => {
        Expression::BooleanLiteral(_)
            | Expression::NullLiteral(_)
            | Expression::NumericLiteral(_)
            | Expression::BigIntLiteral(_)
            | Expression::RegExpLiteral(_)
            | Expression::StringLiteral(_)
            | Expression::ThisExpression(_)
    };
}
/// What no constructor of the builder makes. In the parsed text of a JSON
/// literal it holds no position (`NoSpans`).
macro_rules! parsed {
    () => {
        Expression::Super(_)
            | Expression::ChainExpression(_)
            | Expression::ClassExpression(_)
            | Expression::ImportExpression(_)
            | Expression::ImportMeta(_)
            | Expression::NewTarget(_)
            | Expression::PrivateFieldExpression(_)
            | Expression::PrivateInExpression(_)
            | Expression::YieldExpression(_)
            | Expression::TSAsExpression(_)
            | Expression::TSSatisfiesExpression(_)
            | Expression::TSTypeAssertion(_)
            | Expression::TSNonNullExpression(_)
            | Expression::TSInstantiationExpression(_)
            | Expression::V8IntrinsicExpression(_)
    };
}
/// A target that is no read of a member: the token of it is its own.
macro_rules! name_target {
    () => {
        AssignmentTarget::AssignmentTargetIdentifier(_)
            | AssignmentTarget::ArrayAssignmentTarget(_)
            | AssignmentTarget::ObjectAssignmentTarget(_)
            | AssignmentTarget::PrivateFieldExpression(_)
            | AssignmentTarget::TSAsExpression(_)
            | AssignmentTarget::TSSatisfiesExpression(_)
            | AssignmentTarget::TSNonNullExpression(_)
            | AssignmentTarget::TSTypeAssertion(_)
    };
}

/// The operator an expression is the left operand of (`BinaryExpressionVisitor`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeftOf {
    None,
    Binary,
    Logical(Precedence),
}

/// What the place of an expression says about the parentheses around it.
#[derive(Clone, Copy, Debug)]
pub struct Place {
    pub precedence: Precedence,
    pub left_of: LeftOf,
    pub forbid_call: bool,
    pub forbid_in: bool,
    /// Nothing is written yet of the statement or of the body of the arrow.
    pub statement: bool,
    pub arrow: bool,
    /// It is the whole first statement of a body, where a string is a directive.
    pub directive: bool,
}
impl Place {
    pub const fn at(precedence: Precedence) -> Self {
        Place { precedence, left_of: LeftOf::None, forbid_call: false, forbid_in: false, statement: false, arrow: false, directive: false }
    }
}

/// Whether `expr` is `&&` or `||`, which `??` takes in parentheses only.
fn mixes_with_coalesce(expr: &Expression<'_>) -> bool {
    matches!(expr.without_parentheses(), Expression::LogicalExpression(e) if e.operator != LogicalOperator::Coalesce)
}

impl Place {
    /// The right operand of `??`: the one place that depends on what is in it.
    pub fn right_of_coalesce(expr: &Expression<'_>) -> Self {
        Place::at(if mixes_with_coalesce(expr) { Precedence::Prefix } else { Precedence::NullishCoalescing })
    }
}

/// The bytes before the first token of `expr` that is mapped, and what is
/// first in it when it has no token of its own there.
pub fn step<'s, 'a>(expr: &'s Expression<'a>, place: Place) -> (u32, Option<(&'s Expression<'a>, Place)>) {
    let Place { precedence, forbid_call, forbid_in, .. } = place;
    // After a parenthesis nothing is at the start any more.
    let into = |wrap: bool, next: Precedence, forbid_call: bool, forbid_in: bool| Place {
        precedence: next, left_of: LeftOf::None, forbid_call, forbid_in, directive: false,
        statement: place.statement && !wrap, arrow: place.arrow && !wrap,
    };
    let own = |wrap: bool| (u32::from(wrap), None);
    match expr {
        Expression::ParenthesizedExpression(e) => (0, Some((&e.expression, place))),
        Expression::StaticMemberExpression(e) => (0, Some((&e.object, into(false, Precedence::Postfix, forbid_call, false)))),
        Expression::ComputedMemberExpression(e) => (0, Some((&e.object, into(false, Precedence::Postfix, forbid_call, false)))),
        Expression::TaggedTemplateExpression(e) => (0, Some((&e.tag, into(false, Precedence::Postfix, forbid_call, false)))),
        Expression::CallExpression(e) => {
            let wrap = precedence >= Precedence::New || forbid_call || e.pure && precedence >= Precedence::Postfix;
            // A pure call has the mapping of its comment.
            if e.pure { return own(wrap); }
            let mut next = into(wrap, Precedence::Postfix, false, false);
            // gen.rs:1624: the start of a statement moves over the parenthesis.
            next.statement = place.statement;
            (u32::from(wrap), Some((&e.callee, next)))
        }
        Expression::BinaryExpression(e) => {
            let own_precedence = e.operator.precedence();
            let wrap = precedence >= own_precedence && place.left_of != LeftOf::Logical(precedence) || e.operator == BinaryOperator::In && forbid_in;
            let mut left = if own_precedence.is_right_associative() { own_precedence } else { e.operator.lower_precedence() };
            if e.operator == BinaryOperator::Exponential
                && matches!(e.left.without_parentheses(), Expression::UnaryExpression(_) | Expression::AwaitExpression(_) | Expression::NumericLiteral(_) | Expression::BigIntLiteral(_))
            { left = Precedence::Call; }
            let mut next = into(wrap, left, forbid_call, forbid_in && !wrap);
            next.left_of = LeftOf::Binary;
            (u32::from(wrap), Some((&e.left, next)))
        }
        Expression::LogicalExpression(e) => {
            let own_precedence = e.operator.precedence();
            // Left of a binary operator the parentheses are there without need too.
            let wrap = precedence >= own_precedence && match place.left_of {
                LeftOf::None => own_precedence != precedence,
                LeftOf::Binary => true,
                LeftOf::Logical(outer) => outer != precedence,
            };
            let mut left = e.operator.lower_precedence();
            if e.operator == LogicalOperator::Coalesce && mixes_with_coalesce(&e.left) { left = Precedence::Prefix; }
            let mut next = into(wrap, left, forbid_call, forbid_in && !wrap);
            next.left_of = LeftOf::Logical(own_precedence);
            (u32::from(wrap), Some((&e.left, next)))
        }
        Expression::ConditionalExpression(e) => {
            let wrap = precedence >= Precedence::Conditional;
            (u32::from(wrap), Some((&e.test, into(wrap, Precedence::Conditional, false, forbid_in && !wrap))))
        }
        Expression::SequenceExpression(e) => {
            let wrap = precedence >= Precedence::Comma;
            (u32::from(wrap), Some((&e.expressions[0], into(wrap, Precedence::Lowest, false, forbid_in))))
        }
        Expression::ArrowFunctionExpression(e) => {
            let wrap = precedence >= Precedence::Assign || e.pife;
            if e.r#async { return own(wrap); }
            // No token of its own: the first parameter's, behind `(`, or that
            // of the body, behind `() => `.
            if !e.params.items.is_empty() || e.params.rest.is_some() { return (u32::from(wrap) + 1, None); }
            let body = match &e.body {
                ArrowFunctionBody::FunctionBody(_) => None,
                body => Some((body.to_expression(), Place { arrow: true, forbid_call, forbid_in: forbid_in && !wrap, ..Place::at(Precedence::Comma) })),
            };
            (u32::from(wrap) + 6, body)
        }
        Expression::FunctionExpression(e) => own(place.statement || e.pife),
        Expression::ObjectExpression(_) => own(place.statement || place.arrow),
        Expression::AssignmentExpression(e) => {
            // The token of the target takes the place of its own, at the same
            // column (`SourcemapBuilder::add_source_mapping`).
            let wrap = precedence >= Precedence::Assign;
            let object = match &e.left {
                AssignmentTarget::StaticMemberExpression(target) => &target.object,
                AssignmentTarget::ComputedMemberExpression(target) => &target.object,
                name_target!() => return own(wrap),
            };
            (
                u32::from(wrap),
                Some((object, into(wrap, Precedence::Postfix, false, false))),
            )
        }
        Expression::UpdateExpression(e) => own(precedence >= e.precedence()),
        Expression::UnaryExpression(e) => own(precedence >= e.precedence()),
        Expression::AwaitExpression(e) => own(precedence >= e.precedence()),
        Expression::NewExpression(e) => own(precedence >= e.precedence() || e.pure && precedence >= Precedence::Postfix),
        Expression::StringLiteral(_) if place.directive => own(true),
        literal!() | parsed!() => own(false),
        Expression::Identifier(_)
        | Expression::ArrayExpression(_)
        | Expression::TemplateLiteral(_)
        | Expression::JSXElement(_)
        | Expression::JSXFragment(_) => own(false),
    }
}

/// Give the positions of the statements of `program` to the tokens
/// `oxc_codegen` maps. One step per node; the walk recurses on the nesting of
/// the tree, as `oxc_codegen` does after it. Allocates the rows, and room for
/// the longest chain of nodes that begin with one token.
pub(super) fn place<'a>(program: &mut Program<'a>, spans: &mut Spans, builder: &Builder<'a>) {
    placed(program, spans, builder);
    #[cfg(test)]
    oxc_ast_visit::VisitMut::visit_program(&mut tests::NoneHeld, program);
}

pub(super) fn placed<'a>(program: &mut Program<'a>, spans: &mut Spans, builder: &Builder<'a>) {
    Walk { spans, builder, chain: Vec::new() }.statements(&mut program.body);
}

struct Walk<'s, 'a> {
    spans: &'s mut Spans,
    /// What a node is to the lowering.
    builder: &'s Builder<'a>,
    /// The located nodes around the one that is read that begin with it, from
    /// the outermost: the position of each, and the columns from the start
    /// of the chain to it. Chains that are not finished lie below.
    chain: Vec<(LamLoc, i32)>,
}

/// The bytes of `/* @__PURE__ */ `.
const PURE: i32 = 16;

impl<'a> Walk<'_, 'a> {
    fn statements(&mut self, list: &mut [Statement<'a>]) {
        for (index, stmt) in list.iter_mut().enumerate() {
            self.statement(stmt, index == 0);
        }
    }

    /// `expr`, printed at `place`, and what is in it.
    fn at(&mut self, expr: &mut Expression<'a>, place: Place) {
        self.first(expr, place, None);
    }

    fn value(&mut self, expr: &mut Expression<'a>, precedence: Precedence) {
        self.at(expr, Place::at(precedence));
    }

    /// A token with a span of its own, where the node that holds a position in
    /// `span` begins. O(1).
    fn token(&mut self, span: &mut Span) {
        if let Some(loc) = held(*span) {
            *span = self.spans.row([(loc, 0)]);
        }
    }

    /// The same, where the position `around` is too. The parts that are not
    /// first are read on the way, each as a chain of its own.
    fn first(&mut self, expr: &mut Expression<'a>, place: Place, around: Option<LamLoc>) {
        let base = self.chain.len();
        self.chain.extend(around.map(|loc| (loc, 0)));
        let (mut expr, mut place, mut before) = (expr, place, 0);
        loop {
            #[cfg(test)]
            {
                self.spans.steps += 1;
            }
            let (bytes, next) = step(expr, place);
            let bytes = bytes as i32;
            let next = next.map(|(_, place)| place);
            if let Some(loc) = held(std::mem::replace(expr.span_mut(), SPAN)) {
                let own = match &*expr {
                    // The `(` of its parameters is its own.
                    Expression::ArrowFunctionExpression(e) if !e.r#async => i32::from(place.precedence >= Precedence::Assign || e.pife),
                    Expression::Identifier(_) => self.builder.columns_before_raw(expr),
                    // Behind the comment (js_dump.ml:564).
                    Expression::CallExpression(e) if e.pure => bytes + PURE,
                    Expression::NewExpression(e) if e.pure => bytes + PURE,
                    // As an operand it has its parentheses from its own
                    // level (js_dump.ml:1012), and not from the statement.
                    Expression::ObjectExpression(_) if place.precedence > Precedence::Comma => 0,
                    Expression::ObjectExpression(_) | Expression::FunctionExpression(_) | Expression::ArrowFunctionExpression(_) => bytes,
                    literal!() | parsed!() => 0,
                    Expression::ParenthesizedExpression(_)
                    | Expression::StaticMemberExpression(_)
                    | Expression::ComputedMemberExpression(_)
                    | Expression::TaggedTemplateExpression(_)
                    | Expression::CallExpression(_)
                    | Expression::BinaryExpression(_)
                    | Expression::LogicalExpression(_)
                    | Expression::ConditionalExpression(_)
                    | Expression::SequenceExpression(_)
                    | Expression::AssignmentExpression(_)
                    | Expression::NewExpression(_)
                    | Expression::UnaryExpression(_)
                    | Expression::UpdateExpression(_)
                    | Expression::AwaitExpression(_)
                    | Expression::ArrayExpression(_)
                    | Expression::TemplateLiteral(_)
                    | Expression::JSXElement(_)
                    | Expression::JSXFragment(_) => 0,
                };
                self.chain.push((loc, before + own));
            }
            before += bytes;
            if let Expression::AssignmentExpression(e) = &mut *expr {
                let target = std::mem::replace(e.left.span_mut(), SPAN);
                self.chain.extend(held(target).map(|loc| (loc, before)));
            }
            let Some(inner) = next else {
                // The token of the leaf has all that begins with it.
                if self.chain.len() > base {
                    *token(expr) = self.spans.row(
                        self.chain
                            .drain(base..)
                            .map(|(loc, start)| (loc, before - start)),
                    );
                }
                self.parts(expr);
                return;
            };
            // Inside parentheses an `in` needs none.
            (expr, place) = (self.rest(expr, place.forbid_in && bytes == 0), inner);
        }
    }

    /// The first part of `expr`, after a visit of the others, which `forbid_in`
    /// is for too.
    fn rest<'e>(
        &mut self,
        expr: &'e mut Expression<'a>,
        forbid_in: bool,
    ) -> &'e mut Expression<'a> {
        match expr {
            Expression::ParenthesizedExpression(e) => &mut e.expression,
            Expression::StaticMemberExpression(e) => &mut e.object,
            Expression::ComputedMemberExpression(e) => {
                let e = &mut **e;
                self.value(&mut e.expression, Precedence::Lowest);
                &mut e.object
            }
            Expression::TaggedTemplateExpression(e) => {
                let e = &mut **e;
                e.quasi.expressions.iter_mut().for_each(|value| self.value(value, Precedence::Lowest));
                &mut e.tag
            }
            Expression::CallExpression(e) => {
                let e = &mut **e;
                self.arguments(&mut e.arguments);
                &mut e.callee
            }
            Expression::BinaryExpression(e) => {
                let e = &mut **e;
                let own = e.operator.precedence();
                let right = if own.is_right_associative() { e.operator.lower_precedence() } else { own };
                self.at(&mut e.right, Place { forbid_in, ..Place::at(right) });
                &mut e.left
            }
            Expression::LogicalExpression(e) => {
                let e = &mut **e;
                let own = e.operator.precedence();
                let right = if e.operator == LogicalOperator::Coalesce { Place::right_of_coalesce(&e.right) } else { Place::at(own) };
                self.at(&mut e.right, Place { forbid_in, ..right });
                &mut e.left
            }
            Expression::ConditionalExpression(e) => {
                let e = &mut **e;
                self.value(&mut e.consequent, Precedence::Yield);
                self.at(
                    &mut e.alternate,
                    Place {
                        forbid_in,
                        ..Place::at(Precedence::Yield)
                    },
                );
                &mut e.test
            }
            Expression::SequenceExpression(e) => {
                let (first, others) = e.expressions.split_first_mut().expect("a sequence has parts");
                others.iter_mut().for_each(|part| self.value(part, Precedence::Lowest));
                first
            }
            Expression::ArrowFunctionExpression(e) => e.body.to_expression_mut(),
            Expression::AssignmentExpression(e) => {
                let e = &mut **e;
                self.value(&mut e.right, Precedence::Comma);
                match &mut e.left {
                    AssignmentTarget::StaticMemberExpression(target) => &mut target.object,
                    AssignmentTarget::ComputedMemberExpression(target) => {
                        let target = &mut **target;
                        self.value(&mut target.expression, Precedence::Lowest);
                        &mut target.object
                    }
                    name_target!() => unreachable!("a target with a token of its own"),
                }
            }
            literal!()
            | parsed!()
            | Expression::Identifier(_)
            | Expression::FunctionExpression(_)
            | Expression::ObjectExpression(_)
            | Expression::ArrayExpression(_)
            | Expression::NewExpression(_)
            | Expression::UnaryExpression(_)
            | Expression::UpdateExpression(_)
            | Expression::AwaitExpression(_)
            | Expression::TemplateLiteral(_)
            | Expression::JSXElement(_)
            | Expression::JSXFragment(_) => unreachable!("an expression without a first part"),
        }
    }

    /// The parts of an expression with a token of its own.
    fn parts(&mut self, expr: &mut Expression<'a>) {
        match expr {
            Expression::CallExpression(e) => {
                let e = &mut **e;
                self.value(&mut e.callee, Precedence::Postfix);
                self.arguments(&mut e.arguments);
            }
            Expression::NewExpression(e) => {
                let e = &mut **e;
                self.at(&mut e.callee, Place { forbid_call: true, ..Place::at(Precedence::New) });
                self.arguments(&mut e.arguments);
            }
            Expression::ArrowFunctionExpression(e) => match &mut e.body {
                ArrowFunctionBody::FunctionBody(body) => self.statements(&mut body.statements),
                body => self.at(body.to_expression_mut(), Place { arrow: true, ..Place::at(Precedence::Comma) }),
            },
            Expression::FunctionExpression(e) => {
                if let Some(body) = &mut e.body {
                    self.statements(&mut body.statements);
                }
            }
            Expression::ObjectExpression(e) => {
                for property in &mut e.properties {
                    match property {
                        ObjectPropertyKind::ObjectProperty(property) => {
                            let property = &mut **property;
                            if property.computed {
                                self.value(property.key.to_expression_mut(), Precedence::Comma);
                            }
                            // js_dump.ml:1146: a variable is written by name.
                            let row = self.builder.row(&property.value);
                            if matches!(row.kind, Kind::Var | Kind::Qualified)
                                && row.aux & var::LOCATED == 0
                            {
                                *property.value.span_mut() = SPAN;
                            }
                            self.value(&mut property.value, Precedence::Comma);
                        }
                        ObjectPropertyKind::SpreadProperty(spread) => self.spread(spread),
                    }
                }
            }
            Expression::ArrayExpression(e) => {
                for element in &mut e.elements {
                    match element {
                        ArrayExpressionElement::SpreadElement(spread) => self.spread(spread),
                        ArrayExpressionElement::Elision(_) => {}
                        element => self.value(element.to_expression_mut(), Precedence::Comma),
                    }
                }
            }
            Expression::AssignmentExpression(e) => self.value(&mut e.right, Precedence::Comma),
            Expression::UnaryExpression(e) => self.value(&mut e.argument, Precedence::Exponentiation),
            Expression::AwaitExpression(e) => self.value(&mut e.argument, Precedence::Exponentiation),
            Expression::TemplateLiteral(e) => e.expressions.iter_mut().for_each(|value| self.value(value, Precedence::Lowest)),
            Expression::JSXElement(e) => self.element(e),
            Expression::JSXFragment(e) => self.children(&mut e.children),
            // The counter of a range loop.
            Expression::UpdateExpression(e) => self.token(e.argument.span_mut()),
            literal!() | parsed!() | Expression::Identifier(_) => {}
            // Their first part is read, with what stands beside it.
            Expression::ParenthesizedExpression(_)
            | Expression::StaticMemberExpression(_)
            | Expression::ComputedMemberExpression(_)
            | Expression::TaggedTemplateExpression(_)
            | Expression::BinaryExpression(_)
            | Expression::LogicalExpression(_)
            | Expression::ConditionalExpression(_)
            | Expression::SequenceExpression(_) => unreachable!("an expression with a first part"),
        }
    }

    /// A spread has the position of its operand at the dots, and the operand
    /// has it again behind them (js_dump.ml:1015, `Spread`).
    fn spread(&mut self, spread: &mut SpreadElement<'a>) {
        let mut operand = &mut spread.argument;
        while let Expression::ParenthesizedExpression(node) = operand {
            operand = &mut node.expression;
        }
        spread.span = *operand.span_mut();
        self.token(&mut spread.span);
        self.value(&mut spread.argument, Precedence::Comma);
    }

    fn arguments(&mut self, arguments: &mut [Argument<'a>]) {
        for argument in arguments {
            match argument {
                Argument::SpreadElement(spread) => self.spread(spread),
                argument => self.value(argument.to_expression_mut(), Precedence::Comma),
            }
        }
    }

    fn element(&mut self, element: &mut JSXElement<'a>) {
        let closing = element
            .closing_element
            .as_mut()
            .map(|closing| &mut closing.name);
        for name in [Some(&mut element.opening_element.name), closing]
            .into_iter()
            .flatten()
        {
            if let Some(name) = first_name(name) {
                self.token(&mut name.span);
            }
        }
        for attribute in &mut element.opening_element.attributes {
            match attribute {
                JSXAttributeItem::SpreadAttribute(spread) => self.value(&mut spread.argument, Precedence::Comma),
                JSXAttributeItem::Attribute(attribute) => match &mut attribute.value {
                    Some(JSXAttributeValue::ExpressionContainer(container)) => self.container(container),
                    Some(JSXAttributeValue::Element(element)) => self.nested(element),
                    Some(JSXAttributeValue::Fragment(fragment)) => self.nested_fragment(fragment),
                    Some(JSXAttributeValue::StringLiteral(_)) | None => {}
                },
            }
        }
        self.children(&mut element.children);
    }

    fn container(&mut self, container: &mut JSXExpressionContainer<'a>) {
        if let Some(expr) = container.expression.as_expression_mut() {
            self.value(expr, Precedence::Lowest);
        }
    }

    /// An element is mapped by its opening tag.
    fn nested(&mut self, element: &mut JSXElement<'a>) {
        element.opening_element.span = std::mem::replace(&mut element.span, SPAN);
        self.token(&mut element.opening_element.span);
        self.element(element);
    }

    fn nested_fragment(&mut self, fragment: &mut JSXFragment<'a>) {
        fragment.opening_fragment.span = std::mem::replace(&mut fragment.span, SPAN);
        self.token(&mut fragment.opening_fragment.span);
        self.children(&mut fragment.children);
    }

    fn children(&mut self, children: &mut [JSXChild<'a>]) {
        for child in children {
            match child {
                JSXChild::Element(element) => self.nested(element),
                JSXChild::Fragment(fragment) => self.nested_fragment(fragment),
                JSXChild::ExpressionContainer(container) => self.container(container),
                JSXChild::Spread(spread) => self.value(&mut spread.expression, Precedence::Lowest),
                JSXChild::Text(_) => {}
            }
        }
    }

    fn declaration(&mut self, declaration: &mut VariableDeclaration<'a>, forbid_in: bool) {
        for declarator in &mut declaration.declarations {
            if let Some(value) = &mut declarator.init {
                self.at(value, Place { forbid_in, ..Place::at(Precedence::Comma) });
            }
        }
    }

    /// `stmt`, the first of its body or not. Every statement has a token of its
    /// own but that of an expression.
    fn statement(&mut self, stmt: &mut Statement<'a>, first: bool) {
        use Precedence::Lowest;
        #[cfg(test)]
        {
            self.spans.steps += 1;
        }
        if !matches!(stmt, Statement::ExpressionStatement(_)) {
            self.token(stmt.span_mut());
        }
        match stmt {
            Statement::ExpressionStatement(s) => {
                let s = &mut **s;
                let around = held(std::mem::replace(&mut s.span, SPAN));
                if self.builder.prints_comment(&s.expression) {
                    *s.expression.span_mut() = SPAN;
                }
                self.first(
                    &mut s.expression,
                    Place {
                        statement: true,
                        directive: first,
                        ..Place::at(Lowest)
                    },
                    around,
                );
            }
            Statement::VariableDeclaration(s) => self.declaration(s, false),
            Statement::FunctionDeclaration(s) => {
                if let Some(body) = &mut s.body {
                    self.statements(&mut body.statements);
                }
            }
            Statement::ReturnStatement(s) => {
                if let Some(value) = &mut s.argument {
                    self.value(value, Lowest);
                }
            }
            Statement::ThrowStatement(s) => self.value(&mut s.argument, Lowest),
            Statement::IfStatement(s) => {
                let s = &mut **s;
                self.value(&mut s.test, Lowest);
                self.statement(&mut s.consequent, false);
                if let Some(otherwise) = &mut s.alternate {
                    self.statement(otherwise, false);
                }
            }
            Statement::BlockStatement(s) => self.block(s),
            Statement::LabeledStatement(s) => {
                let s = &mut **s;
                // The position is before the label.
                let span = std::mem::replace(s.body.span_mut(), SPAN);
                if span != SPAN {
                    s.span = span;
                    self.token(&mut s.span);
                }
                self.statement(&mut s.body, false);
            }
            Statement::WhileStatement(s) => {
                let s = &mut **s;
                self.value(&mut s.test, Lowest);
                self.statement(&mut s.body, false);
            }
            Statement::ForStatement(s) => {
                let s = &mut **s;
                if let Some(ForStatementInit::VariableDeclaration(init)) = &mut s.init {
                    self.declaration(init, true);
                }
                for value in [&mut s.test, &mut s.update].into_iter().flatten() {
                    self.value(value, Lowest);
                }
                self.statement(&mut s.body, false);
            }
            Statement::ForOfStatement(s) => {
                let s = &mut **s;
                self.value(&mut s.right, Precedence::Comma);
                self.statement(&mut s.body, false);
            }
            Statement::SwitchStatement(s) => {
                let s = &mut **s;
                self.value(&mut s.discriminant, Lowest);
                for case in &mut s.cases {
                    // A clause has its position at the value (js_dump.ml:521).
                    let around = held(std::mem::replace(&mut case.span, SPAN));
                    if let Some(test) = &mut case.test {
                        self.first(test, Place::at(Lowest), around);
                    }
                    for stmt in &mut case.consequent {
                        self.statement(stmt, false);
                    }
                }
            }
            Statement::TryStatement(s) => {
                let s = &mut **s;
                self.block(&mut s.block);
                if let Some(handler) = &mut s.handler {
                    self.block(&mut handler.body);
                }
                if let Some(finalizer) = &mut s.finalizer {
                    self.block(finalizer);
                }
            }
            Statement::BreakStatement(_)
            | Statement::ContinueStatement(_)
            | Statement::DebuggerStatement(_)
            | Statement::EmptyStatement(_) => {}
            // The imports and exports of the file: names only.
            Statement::ImportDeclaration(_) | Statement::ExportNamedDeclaration(_) => {}
            Statement::DoWhileStatement(_)
            | Statement::ForInStatement(_)
            | Statement::WithStatement(_)
            | Statement::ClassDeclaration(_)
            | Statement::ExportAllDeclaration(_)
            | Statement::ExportDefaultDeclaration(_)
            | Statement::ExportDeclaration(_)
            | Statement::ExportFromDeclaration(_)
            | Statement::TSTypeAliasDeclaration(_)
            | Statement::TSInterfaceDeclaration(_)
            | Statement::TSEnumDeclaration(_)
            | Statement::TSExternalModuleDeclaration(_)
            | Statement::TSNamespaceDeclaration(_)
            | Statement::TSGlobalDeclaration(_)
            | Statement::TSImportEqualsDeclaration(_)
            | Statement::TSExportAssignment(_)
            | Statement::TSNamespaceExportDeclaration(_) => {
                unreachable!("a statement no constructor of the builder makes")
            }
        }
    }

    /// A string that begins a block is no directive.
    fn block(&mut self, block: &mut BlockStatement<'a>) {
        self.token(&mut block.span);
        for stmt in &mut block.body {
            self.statement(stmt, false);
        }
    }
}

/// The variable the name of an element begins with. One step per member.
fn first_name<'e, 'a>(name: &'e mut JSXElementName<'a>) -> Option<&'e mut IdentifierReference<'a>> {
    let mut member = match name {
        JSXElementName::IdentifierReference(name) => return Some(name),
        JSXElementName::MemberExpression(member) => member,
        JSXElementName::Identifier(_)
        | JSXElementName::NamespacedName(_)
        | JSXElementName::ThisExpression(_) => return None,
    };
    loop {
        match &mut member.object {
            JSXMemberExpressionObject::IdentifierReference(name) => return Some(name),
            JSXMemberExpressionObject::MemberExpression(inner) => member = inner,
            JSXMemberExpressionObject::ThisExpression(_) => return None,
        }
    }
}

/// The span `oxc_codegen` reads for the first token of an expression without a
/// first part ([`step`]): its own but for these. O(1).
fn token<'e>(expr: &'e mut Expression<'_>) -> &'e mut Span {
    match expr {
        Expression::JSXElement(e) => &mut e.opening_element.span,
        Expression::JSXFragment(e) => &mut e.opening_fragment.span,
        // The name written is mapped at the same column, and stays.
        Expression::AssignmentExpression(e) => e.left.span_mut(),
        Expression::ArrowFunctionExpression(e) if !e.r#async => {
            let e = &mut **e;
            match (e.params.items.first_mut(), &mut e.body) {
                (Some(first), _) => &mut first.span,
                (None, ArrowFunctionBody::FunctionBody(body)) => &mut body.span,
                (None, _) => unreachable!("the value of an arrow without parameters is its first part"),
            }
        }
        literal!()
        | parsed!()
        | Expression::Identifier(_)
        | Expression::ArrowFunctionExpression(_)
        | Expression::FunctionExpression(_)
        | Expression::ObjectExpression(_)
        | Expression::ArrayExpression(_)
        | Expression::CallExpression(_)
        | Expression::NewExpression(_)
        | Expression::UnaryExpression(_)
        | Expression::UpdateExpression(_)
        | Expression::AwaitExpression(_)
        | Expression::TemplateLiteral(_) => expr.span_mut(),
        Expression::ParenthesizedExpression(_)
        | Expression::StaticMemberExpression(_)
        | Expression::ComputedMemberExpression(_)
        | Expression::TaggedTemplateExpression(_)
        | Expression::BinaryExpression(_)
        | Expression::LogicalExpression(_)
        | Expression::ConditionalExpression(_)
        | Expression::SequenceExpression(_) => unreachable!("an expression with a first part"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use oxc_allocator::{Allocator, CloneIn};
    use oxc_codegen::{Codegen, CodegenOptions};
    use oxc_parser::Parser;
    use oxc_span::SourceType;

    /// No node holds a position once all are placed.
    pub(super) struct NoneHeld;
    impl oxc_ast_visit::VisitMut<'_> for NoneHeld {
        fn visit_span(&mut self, span: &mut Span) {
            assert_eq!(held(*span), None, "a position was given to no token");
        }
    }

    /// Texts with a hole `Q` for what stands first in them.
    const KINDS: &[&str] = &[
        "Q", "Q.p", "Q[0]", "Q(1)", "Q`t`", "Q + 1", "Q - 1", "Q * 2", "Q ** 2", "Q | 0", "Q in o", "Q === 1", "Q < 1",
        "Q && z", "Q || z", "Q ?? z", "Q ? 1 : 2", "(Q, 1)", "x => 1", "(x, y) => ({})", "async x => 1", "() => {}", "() => Q",
        "function () {}", "async function () {}", "{}", "{a: 1}", "[1]", "x = 1", "x.y = 1", "Q.y = 1", "Q[0] = 1", "x++", "++x", "-x", "!x", "typeof x", "delete x.y", "void 0", "await x",
        "new K()", "new K.L(1)", "1", "-1", "1.5", "'s'", "`t`", "null", "true", "this", "3n", "-3n",
        "/* @__PURE__ */ Q(1)", "<div/>", "<M.N/>", "<></>",
    ];
    /// Every place an expression of the builder stands in.
    const PLACES: &[(&str, Place)] = &{
        use Precedence::*;
        let a = Place::at;
        [
            ("Q;", Place { statement: true, directive: true, ..a(Lowest) }), ("v; Q;", Place { statement: true, ..a(Lowest) }), ("x => Q;", Place { arrow: true, ..a(Comma) }),
            ("async () => { return Q; };", a(Lowest)), ("let v = Q;", a(Comma)), ("if (Q) {}", a(Lowest)), ("throw Q;", a(Lowest)),
            ("while (Q) {}", a(Lowest)), ("switch (Q) {}", a(Lowest)), ("switch (1) { case Q: }", a(Lowest)),
            ("for (const v of Q) {}", a(Comma)), ("for (let i = Q; i < 1; ++i) {}", Place { forbid_in: true, ..a(Comma) }),
            ("for (let i = 0; Q; ++i) {}", a(Lowest)),
            ("for (let i = v + Q; i < 1; ++i) {}", Place { forbid_in: true, ..a(Add) }),
            ("for (let i = v ? 1 : Q; i < 1; ++i) {}", Place { forbid_in: true, ..a(Yield) }),
            ("for (let i = f(Q); i < 1; ++i) {}", a(Comma)), ("if (v) {} else if (Q) {}", a(Lowest)),
            ("f(Q);", a(Comma)), ("f(...Q);", a(Comma)), ("new K(Q);", a(Comma)), ("new Q(1);", Place { forbid_call: true, ..a(New) }),
            ("[Q];", a(Comma)), ("[...Q];", a(Comma)), ("v = {p: Q};", a(Comma)), ("v = {...Q};", a(Comma)), ("v = {[Q]: 1};", a(Comma)),
            ("v = Q;", a(Comma)), ("v[Q];", a(Lowest)), ("(v, Q);", a(Lowest)),
            ("v = Q.p;", a(Postfix)), ("v = Q[0];", a(Postfix)), ("v = Q(1);", a(Postfix)), ("v = Q`t`;", a(Postfix)),
            ("!Q;", a(Exponentiation)), ("-Q;", a(Exponentiation)), ("typeof Q;", a(Exponentiation)), ("await Q;", a(Exponentiation)),
            ("v ? Q : 1;", a(Yield)), ("v ? 1 : Q;", a(Yield)), ("v = Q ? 1 : 2;", a(Conditional)),
            ("v + Q;", a(Add)), ("v - Q;", a(Add)), ("v * Q;", a(Multiply)), ("v | Q;", a(BitwiseOr)), ("v === Q;", a(Equals)), ("v < Q;", a(Compare)),
            ("v && Q;", a(LogicalAnd)), ("v || Q;", a(LogicalOr)), ("v ?? Q;", a(NullishCoalescing)), ("`a${Q}`;", a(Lowest)),
            ("<div>{Q}</div>;", a(Lowest)), ("<div a={Q}/>;", a(Lowest)), ("<div {...Q}/>;", a(Comma)),
        ]
    };

    fn parse<'a>(al: &'a Allocator, text: &str) -> Program<'a> {
        let parsed = Parser::new(al, al.alloc_str(text), SourceType::jsx()).parse();
        assert!(parsed.diagnostics.is_empty(), "{text}: {:?}", parsed.diagnostics);
        parsed.program
    }
    fn expression<'a>(al: &'a Allocator, text: &str) -> Expression<'a> {
        let program = parse(al, &format!("async () => {{ v = ({text}) }}"));
        let mut found = Find(None);
        found.first_assignment(program, al);
        found.0.unwrap()
    }
    struct Find<'a>(Option<Expression<'a>>);
    impl<'a> Find<'a> {
        fn first_assignment(&mut self, program: Program<'a>, al: &'a Allocator) {
            let Statement::ExpressionStatement(s) = &program.body[0] else { panic!() };
            let Expression::ArrowFunctionExpression(f) = &s.expression else { panic!() };
            let ArrowFunctionBody::FunctionBody(b) = &f.body else { panic!() };
            let Statement::ExpressionStatement(s) = &b.statements[0] else { panic!() };
            let Expression::AssignmentExpression(e) = &s.expression else { panic!() };
            self.0 = Some(e.right.without_parentheses().clone_in(al));
        }
    }
    /// Takes every span away, and puts `with` where `Q` is.
    struct Put<'a, 'b> { al: &'a Allocator, with: Option<&'b Expression<'a>>, leaf: bool }
    impl<'a> oxc_ast_visit::VisitMut<'a> for Put<'a, '_> {
        fn visit_span(&mut self, span: &mut oxc_span::Span) { *span = SPAN; }
        fn visit_expression(&mut self, e: &mut Expression<'a>) {
            if matches!(e, Expression::Identifier(id) if id.name == "Q") {
                match self.with { Some(with) => *e = with.clone_in(self.al), None if self.leaf => *oxc_span::GetSpanMut::span_mut(e) = oxc_span::Span::new(0, 2), None => {} }
            } else { oxc_ast_visit::walk_mut::walk_expression(self, e) }
        }
    }
    /// Takes every span away, those of the identifiers `Q` as well.
    struct Clear;
    impl oxc_ast_visit::VisitMut<'_> for Clear {
        fn visit_span(&mut self, span: &mut oxc_span::Span) { *span = SPAN; }
    }
    /// Gives the first node of `expr` that is not itself behind another the
    /// position of a `Q`.
    fn locate_first(expr: &mut Expression<'_>) {
        match expr {
            Expression::ParenthesizedExpression(e) => locate_first(&mut e.expression),
            Expression::StaticMemberExpression(e) => locate_first(&mut e.object),
            Expression::ComputedMemberExpression(e) => locate_first(&mut e.object),
            Expression::TaggedTemplateExpression(e) => locate_first(&mut e.tag),
            Expression::CallExpression(e) if !e.pure => locate_first(&mut e.callee),
            Expression::BinaryExpression(e) => locate_first(&mut e.left),
            Expression::LogicalExpression(e) => locate_first(&mut e.left),
            Expression::ConditionalExpression(e) => locate_first(&mut e.test),
            Expression::SequenceExpression(e) => locate_first(&mut e.expressions[0]),
            Expression::AssignmentExpression(e) => match &mut e.left {
                AssignmentTarget::StaticMemberExpression(target) => {
                    locate_first(&mut target.object)
                }
                AssignmentTarget::ComputedMemberExpression(target) => {
                    locate_first(&mut target.object)
                }
                target => *oxc_span::GetSpanMut::span_mut(target) = oxc_span::Span::new(0, 2),
            },
            Expression::ArrowFunctionExpression(e) if !e.r#async => {
                if let Some(first) = e.params.items.first_mut() { return first.span = oxc_span::Span::new(0, 2); }
                match &mut e.body {
                    ArrowFunctionBody::FunctionBody(body) => body.span = oxc_span::Span::new(0, 2),
                    body => locate_first(body.to_expression_mut()),
                }
            }
            // An element is mapped by its opening tag.
            Expression::JSXElement(e) => e.opening_element.span = oxc_span::Span::new(0, 2),
            Expression::JSXFragment(e) => e.opening_fragment.span = oxc_span::Span::new(0, 2),
            _ => *oxc_span::GetSpanMut::span_mut(expr) = oxc_span::Span::new(0, 2),
        }
    }
    fn print(program: &Program<'_>) -> (String, Vec<(u32, u32)>) {
        let out = Codegen::new().with_options(CodegenOptions { source_map_path: Some("a".into()), ..crate::emit::program::codegen_options() }).build(program);
        let tokens = out.map.unwrap().get_tokens().filter(|t| t.get_src_col() == 0).map(|t| (t.get_dst_line(), t.get_dst_col())).collect();
        (out.code, tokens)
    }
    fn offset(text: &str, (line, column): (u32, u32)) -> usize {
        text.split_inclusive('\n').take(line as usize).map(str::len).sum::<usize>() + column as usize
    }

    #[test]
    fn the_start_of_a_node_is_known_from_its_first_token() { check(false); }

    /// The same with three nodes in each other: a million texts, some minutes.
    #[test]
    #[ignore = "a million texts"]
    fn the_start_of_a_node_is_known_from_its_first_token_three_deep() { check(true); }

    fn check(deep: bool) {
        use oxc_ast_visit::VisitMut;
        let (mut checked, mut wrong) = (0, Vec::new());
        for (place_text, place) in PLACES {
            for outer in KINDS { for middle in KINDS { for inner in KINDS {
                if !outer.contains('Q') && (*middle != "Q" || *inner != "Q") || (!deep || !middle.contains('Q')) && *inner != "Q" { continue; }
                let al = Allocator::default();
                // The nodes are nested as trees, so every parenthesis is codegen's.
                let mut value = expression(&al, outer);
                Put { al: &al, with: Some(&expression(&al, middle)), leaf: false }.visit_expression(&mut value);
                Put { al: &al, with: Some(&expression(&al, inner)), leaf: false }.visit_expression(&mut value);
                Clear.visit_expression(&mut value);
                let mut program = parse(&al, place_text);
                program.source_text = "  \n";
                program.comments.clear();
                Put { al: &al, with: None, leaf: true }.visit_program(&mut program);
                let (text, tokens) = print(&program);
                assert_eq!(tokens.len(), 1, "{text}");
                let start = offset(&text, tokens[0]);
                // The first token of the value, by the rule.
                let (mut expr, mut at, mut before) = (&value, if *place_text == "v ?? Q;" { Place::right_of_coalesce(&value) } else { *place }, 0);
                loop {
                    let (bytes, next) = step(expr, at);
                    before += bytes as usize;
                    match next { Some((e, p)) => (expr, at) = (e, p), None => break }
                }
                // Its text without the parentheses, and where it stands.
                let mut located = value.clone_in(&al);
                locate_first(&mut located);
                Put { al: &al, with: Some(&located), leaf: false }.visit_program(&mut program);
                let (printed, tokens) = print(&program);
                // `- -x` has a space, which is before the node.
                let space = usize::from(*place_text == "-Q;" && printed[start..].starts_with(' '));
                let token: Vec<_> = tokens.iter().map(|t| offset(&printed, *t)).collect();
                checked += 1;
                if (token != [start + space + before] || printed[..start] != text[..start]) && wrong.len() < 40 {
                    wrong.push(format!("{place_text}  {outer} / {middle} / {inner}: token {token:?}, not {start}+{space}+{before} in {printed:?}"));
                }
            }}}
        }
        println!("checked {checked}");
        assert!(wrong.is_empty(), "{checked} checked\n{}", wrong.join("\n"));
    }
}
