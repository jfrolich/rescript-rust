//! OCaml's `=` on two expressions of the builder, for the one print form that
//! asks it: `x === null || y === undefined` is one test when `x = y`
//! (compiler/core/js_dump.ml:819). `js_ir/equal.rs` is the same equality for
//! the printer in use, and the two answer alike: a pair that is one tree here
//! only loses a call, one that is one there only prints twice.
//!
//! What that one reads and no node or row here holds:
//!
//! - the comment of a number: `Builder::comments`;
//! - the comments of the clauses of a `switch`, the information of a call, the
//!   tag and mutability of a block, the keys of an object, the labels of a rest,
//!   the text of a JSON literal, the first parameter of a method: asked of the
//!   unit ([`Shared`]);
//! - any other comment of an expression, one of a statement: the unit is
//!   refused before (`emit/walk.rs`, `emit/build.rs`);
//! - a position: each located node has a span of its own, and the unit says
//!   which are of one position ([`Unit::is_one_position`]);
//! - the kind of an imported module and whether its import is dynamic: an
//!   identifier has one kind, and a dynamic import is a call.
use super::builder::{Builder, Kind, blocks_of, flag, num, recycle};
use super::builder_copy::{Node, bound, rest_pattern, unlabelled};
use super::builder_program::{fun, is_same_import};
use super::builder_seal::Unit;
use super::builder_shape::is_row;
use oxc_ast::ast::*;
use oxc_span::GetSpan;
use oxc_syntax::operator::BinaryOperator;

/// What two ids given to a constructor stand for ([`Unit::is_one`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Shared {
    /// The information of a call: whether it is of a ReScript function, of
    /// the runtime or of an external.
    Call,
    /// The tag information of a block, and its mutability.
    Tag,
    /// The headers of two methods: their first parameter, which no node has.
    This,
    /// The keys of an object or of the props of an element.
    Keys,
    /// The labels a record rest leaves out.
    Fields,
    /// The text of a JSON literal.
    Json,
    /// The comments of two numbers.
    Comment,
    /// The comments of the clauses of two switches of as many.
    Clauses,
}

impl<'a> Builder<'a> {
    /// Whether `left` and `right`, which are not sealed yet, are one tree:
    /// node by node, their locations and what the lowering knows of them too.
    /// Two functions that bind a variable are not, for each binder is its own.
    /// Not [`Builder::equal`], the partial equality of the rules.
    ///
    /// One step per pair of nodes read; it stops at the first that differs.
    /// Allocates only for a tree wider than any before it.
    pub(super) fn is_one_tree(&mut self, left: &Expression<'a>, right: &Expression<'a>, unit: &impl Unit) -> bool {
        // Two parts of a pair one after the other.
        let mut work: Vec<Node<'_, '_>> = recycle(std::mem::take(&mut self.scratch.order));
        work.extend([Node::Expression(left), Node::Expression(right)]);
        let mut steps = 0;
        let mut same = true;
        while same && let (Some(right), Some(left)) = (work.pop(), work.pop()) {
            steps += 1;
            same = match (left, right) {
                (Node::Expression(left), Node::Expression(right)) => {
                    self.is_like(left, right, unit) && self.pair_operands(left, right, &mut work)
                }
                (Node::Statement(left), Node::Statement(right)) => {
                    self.is_like_statement(left, right, unit) && self.pair_parts([left, right].map(Node::Statement), &mut work)
                }
                _ => false,
            };
        }
        work.clear();
        self.scratch.order = recycle(work);
        self.steps += steps;
        same
    }

    /// Push the operands of two nodes, and the statements of two functions.
    /// Whether they are as many.
    fn pair_operands<'s>(&'s self, left: &'s Expression<'a>, right: &'s Expression<'a>, work: &mut Vec<Node<'s, 'a>>) -> bool {
        match self.row(left).kind {
            Kind::Json | Kind::Qualified => true,
            Kind::Fun => {
                let [left, right] = [left, right].map(|literal| self.body_of(self.row(literal).payload));
                let pairs = self.in_flight(left).zip(self.in_flight(right));
                work.extend(pairs.flat_map(|(left, right)| [left, right]));
                left.len() == right.len()
            }
            _ => self.pair_parts([left, right].map(Node::Expression), work),
        }
    }

    /// Whether two expressions are one but for their operands. O(1), and the
    /// length of a text.
    fn is_like(&self, left: &Expression<'a>, right: &Expression<'a>, unit: &impl Unit) -> bool {
        let (l, r) = (self.row(left), self.row(right));
        let ids = |what| unit.is_one(what, l.payload, r.payload);
        l.kind == r.kind
            && unit.is_one_position(left.span(), right.span())
            && match l.kind {
                Kind::Var => l.payload == r.payload,
                Kind::Number => {
                    l.aux == r.aux
                        && l.has(flag::CHAR) == r.has(flag::CHAR)
                        && l.has(flag::COMMENT) == r.has(flag::COMMENT)
                        && (!l.has(flag::COMMENT) || unit.is_one(Shared::Comment, self.comment_of(left), self.comment_of(right)))
                        && match l.aux & num::CLASS {
                            num::INT => l.payload == r.payload,
                            num::FLOAT => self.float_text(l) == self.float_text(r),
                            _ => is_one_leaf(left, right),
                        }
                }
                Kind::Bool | Kind::Undefined | Kind::Optional => l.aux == r.aux,
                Kind::Bin => l.aux == r.aux && self.is_like_target(left, right, unit),
                Kind::Named | Kind::Str => is_one_leaf(left, right),
                Kind::Dot => (l.aux, l.payload) == (r.aux, r.payload) && is_one_leaf(left, right),
                Kind::Qualified => is_same_import(left, right),
                Kind::Call => l.aux == r.aux && is_pure(left) == is_pure(right) && ids(Shared::Call),
                Kind::BlockLit => {
                    let (l, r) = (self.shape(l), self.shape(r));
                    self.omitted[l.run()] == self.omitted[r.run()] && unit.is_one(Shared::Tag, l.info, r.info)
                }
                Kind::Object => ids(Shared::Keys),
                Kind::Jsx => l.aux == r.aux && ids(Shared::Keys) && is_one_element(left, right),
                Kind::RecordRest => ids(Shared::Fields),
                Kind::Json => ids(Shared::Json),
                Kind::Raw => l.aux == r.aux && self.raw_text(l) == self.raw_text(r),
                Kind::Template | Kind::Tagged => {
                    quasis(left).iter().map(|part| part.value.raw).eq(quasis(right).iter().map(|part| part.value.raw))
                }
                Kind::Fun => l.aux == r.aux && is_one_header(left, right) && (l.aux & fun::METHOD == 0 || ids(Shared::This)),
                _ => true,
            }
    }

    /// Whether two assignments write one name, or the member of one name;
    /// `true` for any other operation. Its object is an operand. O(1).
    fn is_like_target(
        &self,
        left: &Expression<'a>,
        right: &Expression<'a>,
        unit: &impl Unit,
    ) -> bool {
        use AssignmentTarget::*;
        let (Expression::AssignmentExpression(left), Expression::AssignmentExpression(right)) = (left, right) else { return true };
        let row = |target: &AssignmentTarget<'a>| match target {
            AssignmentTargetIdentifier(node) => self.rows[node.node_id.get().index()],
            StaticMemberExpression(node) => self.rows[node.node_id.get().index()],
            ComputedMemberExpression(node) => self.rows[node.node_id.get().index()],
            _ => unreachable!("an assignment target no constructor of the builder makes"),
        };
        let (l, r) = (row(&left.left), row(&right.left));
        l.kind == r.kind
            // What a `Qualified` names is told by the names below.
            && (l.kind == Kind::Qualified || l.payload == r.payload)
            && unit.is_one_position(left.left.span(), right.left.span())
            && match (&left.left, &right.left) {
                (AssignmentTargetIdentifier(left), AssignmentTargetIdentifier(right)) => {
                    l.kind != Kind::Named && l.kind != Kind::Qualified
                        || (left.name, left.reference_id.get()) == (right.name, right.reference_id.get())
                }
                (StaticMemberExpression(left), StaticMemberExpression(right)) => left.property.name == right.property.name,
                (ComputedMemberExpression(left), ComputedMemberExpression(right)) => {
                    l.kind == Kind::Index || is_one_leaf(&left.expression, &right.expression)
                }
                _ => false,
            }
    }

    /// Whether two statements are one but for their expressions and
    /// statements. O(clauses, fields and lists).
    fn is_like_statement(&self, left: &Statement<'a>, right: &Statement<'a>, unit: &impl Unit) -> bool {
        let (l, r) = (self.statement_row(left), self.statement_row(right));
        if (l.kind, l.aux) != (r.kind, r.aux) || !unit.is_one_position(left.span(), right.span()) {
            return false;
        }
        let [labels, others] = [left, right].map(|statement| {
            let label = match statement {
                Statement::LabeledStatement(node) => Some(&node.label),
                Statement::BreakStatement(node) => node.label.as_ref(),
                Statement::ContinueStatement(node) => node.label.as_ref(),
                _ => None,
            };
            label.map(|label| unit.label(label.node_id.get().index() as u32))
        });
        let lens = |statement| blocks_of(statement).map(|at| self.nested_at(at).len());
        labels == others
            && lens(left).eq(lens(right))
            && match (unlabelled(left), unlabelled(right)) {
                (Statement::SwitchStatement(left), Statement::SwitchStatement(right)) => {
                    let mut cases = left.cases.iter().zip(&right.cases);
                    // Before the seal a clause holds its `break` alone.
                    let ends = |case: &SwitchCase<'a>| !case.consequent.is_empty();
                    left.cases.len() == right.cases.len()
                        && cases.all(|(left, right)| {
                            let test = match (&left.test, &right.test) {
                                (Some(left), Some(right)) => is_one_leaf(left, right),
                                (left, right) => left.is_none() && right.is_none(),
                            };
                            test && ends(left) == ends(right)
                                && unit.is_one_position(left.span, right.span)
                        })
                        && unit.is_one(Shared::Clauses, l.payload, r.payload)
                }
                (one, other) => {
                    l.payload == r.payload
                        && counts(one) == counts(other)
                        && (l.kind != Kind::Rest || is_one_rest(left, right))
                }
            }
    }

    /// Push the parts of two nodes, pair by pair. Whether they are as many.
    fn pair_parts<'s>(&'s self, [left, right]: [Node<'s, 'a>; 2], work: &mut Vec<Node<'s, 'a>>) -> bool {
        let from = work.len();
        self.parts(left, |part| work.extend([part, part]));
        let mut at = from + 1;
        self.parts(right, |part| {
            if let Some(slot) = work.get_mut(at) {
                *slot = part;
            }
            at += 2;
        });
        at == work.len() + 1
    }
}

/// Whether two literals, names, or keys of a member read are one. The object
/// of the read is not compared. O(length). Recurses once, under a sign.
fn is_one_leaf(left: &Expression<'_>, right: &Expression<'_>) -> bool {
    match (left, right) {
        (Expression::Identifier(left), Expression::Identifier(right)) => left.name == right.name,
        (Expression::StringLiteral(left), Expression::StringLiteral(right)) => left.value == right.value,
        (Expression::NumericLiteral(left), Expression::NumericLiteral(right)) => left.value == right.value,
        (Expression::BigIntLiteral(left), Expression::BigIntLiteral(right)) => left.value == right.value,
        (Expression::BooleanLiteral(left), Expression::BooleanLiteral(right)) => left.value == right.value,
        (Expression::NullLiteral(_), Expression::NullLiteral(_)) => true,
        (Expression::UnaryExpression(left), Expression::UnaryExpression(right)) => is_one_leaf(&left.argument, &right.argument),
        (Expression::StaticMemberExpression(left), Expression::StaticMemberExpression(right)) => left.property.name == right.property.name,
        (Expression::ComputedMemberExpression(left), Expression::ComputedMemberExpression(right)) => {
            is_one_leaf(&left.expression, &right.expression)
        }
        _ => false,
    }
}

/// Whether a call has the comment `@__PURE__`. O(1).
fn is_pure(call: &Expression<'_>) -> bool {
    matches!(call, Expression::CallExpression(node) if node.pure)
}

/// The texts of a template. O(1).
fn quasis<'s, 'a>(expr: &'s Expression<'a>) -> &'s [TemplateElement<'a>] {
    match expr {
        Expression::TemplateLiteral(node) => &node.quasis,
        Expression::TaggedTemplateExpression(node) => &node.quasi.quasis,
        _ => unreachable!("a template"),
    }
}

/// The directive of a function as it is printed, and its text, which is all of
/// one that is no string. O(1).
fn directive<'s>(body: &'s ArrowFunctionBody<'_>) -> Option<(&'s str, Option<&'s str>)> {
    let ArrowFunctionBody::FunctionBody(body) = body else { unreachable!("a function literal before the seal") };
    body.directives.first().map(|one| (one.directive.as_str(), one.expression.value.as_str()))
}

/// Whether two literals have one list of parameters, as far as the nodes have
/// it, and one directive. O(parameters).
fn is_one_header(left: &Expression<'_>, right: &Expression<'_>) -> bool {
    let (Expression::ArrowFunctionExpression(left), Expression::ArrowFunctionExpression(right)) = (left, right) else {
        unreachable!("a function literal")
    };
    let parameters = |node: &ArrowFunctionExpression<'_>| node.params.items.len();
    let mut pairs = left.params.items.iter().zip(&right.params.items);
    let same_directive = directive(&left.body) == directive(&right.body);
    parameters(left) == parameters(right) && pairs.all(|(left, right)| bound(&left.pattern) == bound(&right.pattern)) && same_directive
}

/// Whether the calls two elements are have as many arguments, and children
/// written alike. O(properties).
fn is_one_element(left: &Expression<'_>, right: &Expression<'_>) -> bool {
    let (Expression::CallExpression(left), Expression::CallExpression(right)) = (left, right) else { unreachable!("an element") };
    let in_array = |node: &CallExpression<'_>| match node.arguments.get(1).map(super::builder_shape::argument_value) {
        Some(value @ Expression::ObjectExpression(props)) if !is_row(value) => props
            .properties
            .last()
            .map(super::builder_shape::property_value)
            .is_some_and(|value| matches!(value, Expression::ArrayExpression(_)) && !is_row(value)),
        _ => false,
    };
    left.arguments.len() == right.arguments.len() && in_array(left) == in_array(right)
}

/// Which way a range loop counts, by the operator of its test: its row does not
/// say. `None` for any other statement. O(1).
fn counts(statement: &Statement<'_>) -> Option<BinaryOperator> {
    let Statement::ForStatement(node) = statement else { return None };
    let Some(Expression::BinaryExpression(test)) = &node.test else { unreachable!("the test of a range loop") };
    Some(test.operator)
}

/// Whether two rest declarations bind one list of fields. O(fields).
fn is_one_rest(left: &Statement<'_>, right: &Statement<'_>) -> bool {
    let (left, right) = (rest_pattern(left), rest_pattern(right));
    let mut pairs = left.properties.iter().zip(&right.properties);
    left.properties.len() == right.properties.len()
        && pairs.all(|(left, right)| left.key.static_name() == right.key.static_name() && bound(&left.value) == bound(&right.value))
}
