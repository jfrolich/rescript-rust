//! The rules J-E5 to J-E7, J-E9 and J-E10 of BACKEND_LOWERING 6 over the
//! handles of the builder, and J-M1, which J-E7 ends in (THREE_TREES 11.4,
//! "T6h: the logical rules"). As `emit/rules_e.rs`: a rule consumes its
//! operands, decides from rows, and gives back what it drops.
//!
//! J-E9 tries: it builds `a && e` and `b && e` to see whether either is
//! simpler, and may use an operand twice or not at all. So it decides first, on
//! recipes over the operands where they stand ([`Attempt`]), and only the
//! recipe that is chosen is made: a part used once is moved into it, one used
//! again is copied before anything moves.
#![cfg_attr(not(test), expect(dead_code, reason = "the lowering calls it (T6v)"))]
use super::builder::{Builder, J, Kind, Row, flag, num, recycle};
use super::builder_program::is_same_import;
use super::builder_seal::sides;
use super::builder_shape::argument_value;
use super::rules_e::{Ground, is_junction, is_op, opposite};
use crate::js_ir::op::BinOp;
use oxc_ast::ast::*;
use oxc_span::{GetSpan, GetSpanMut, SPAN, Span};

/// The recursion of J-E9 stops here (`js_exp_make.ml:840`,
/// `simplify_max_depth`).
const DEPTH: u32 = 10;

/// A part of an operand where it stands, or a recipe by its index. 16 bytes.
enum Term<'s, 'a> {
    Source(&'s Expression<'a>),
    Recipe(u32),
}
impl Clone for Term<'_, '_> {
    fn clone(&self) -> Self {
        *self
    }
}
impl Copy for Term<'_, '_> {}

/// What J-E9 would build.
#[derive(Clone, Copy)]
enum Recipe<'s, 'a> {
    Bool(bool),
    /// With the location of what it is the negation of.
    Bin(BinOp, Term<'s, 'a>, Term<'s, 'a>, Span),
    Not(Term<'s, 'a>),
    /// The part without its location.
    Clean(Term<'s, 'a>),
}

/// A stage of a walk over terms: a term to enter, or what is made of the last
/// values.
enum Stage<'s, 'a> {
    Enter(Term<'s, 'a>),
    Leave(Recipe<'s, 'a>),
}

/// A step that makes the chosen recipe, operands first.
enum Step<'a> {
    /// The part of this place in the list of those that move.
    Take(u32),
    /// A part used a second time, or below one that moves.
    Copied(J<'a>),
    Bool(bool),
    Bin(BinOp, Span),
    Not,
    Clean,
}

/// The vectors of an [`Attempt`], empty between two: a warm builder allocates
/// for none.
#[derive(Default)]
pub(super) struct Attempts {
    recipes: Vec<Recipe<'static, 'static>>,
    stages: Vec<Stage<'static, 'static>>,
    terms: Vec<Term<'static, 'static>>,
    steps: Vec<Step<'static>>,
    moved: Vec<Option<J<'static>>>,
    used: Vec<&'static Expression<'static>>,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<Term<'_, '_>>() == 16);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<Recipe<'_, '_>>() == 48);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<Stage<'_, '_>>() == 48);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<Step<'_>>() == 24);

/// `Bool _ | Null | Undefined _ | Number _ | Str _`.
#[derive(Clone, Copy)]
enum Literal<'s, 'a> {
    Bool(bool),
    Null,
    Undefined,
    Number(&'s Expression<'a>),
    /// Bytes, for a lone surrogate.
    Text(&'s [u8]),
}

impl Literal<'_, '_> {
    /// What `typeof` says of the value; `undefined` has no arm in J-E9.
    fn type_name(self) -> &'static [u8] {
        match self {
            Literal::Bool(_) => b"boolean",
            Literal::Null => b"object",
            Literal::Undefined => b"undefined",
            Literal::Number(_) => b"number",
            Literal::Text(_) => b"string",
        }
    }
}

/// How the operands of an attempt are read.
#[derive(Clone, Copy, PartialEq)]
enum Join {
    And,
    Or,
    /// `!left && right`.
    NotAnd,
}

/// One try of J-E9 or J-E10 over operands that stay whole.
struct Attempt<'t, 's, 'a, G> {
    b: &'t mut Builder<'a>,
    ground: &'t G,
    recipes: Vec<Recipe<'s, 'a>>,
    /// Of walks that end before the next starts, but for the recursion of J-E9.
    stages: Vec<Stage<'s, 'a>>,
    values: Vec<Term<'s, 'a>>,
}

impl<'s, 'a, G: Ground> Attempt<'_, 's, 'a, G> {
    fn add(&mut self, recipe: Recipe<'s, 'a>) -> Term<'s, 'a> {
        self.recipes.push(recipe);
        Term::Recipe(self.recipes.len() as u32 - 1)
    }
    fn boolean(&mut self, value: bool) -> Term<'s, 'a> {
        self.add(Recipe::Bool(value))
    }
    fn raw(&mut self, op: BinOp, l: Term<'s, 'a>, r: Term<'s, 'a>) -> Term<'s, 'a> {
        self.add(Recipe::Bin(op, l, r, SPAN))
    }

    /// The term, or what is cleaned. O(cleanings around it), at most the depth
    /// of J-E9.
    fn seen(&self, mut term: Term<'s, 'a>) -> Result<&'s Expression<'a>, Recipe<'s, 'a>> {
        loop {
            match term {
                Term::Source(expr) => return Ok(expr),
                Term::Recipe(at) => match self.recipes[at as usize] {
                    Recipe::Clean(inner) => term = inner,
                    recipe => return Err(recipe),
                },
            }
        }
    }

    fn bool_of(&self, term: Term<'s, 'a>) -> Option<bool> {
        match self.seen(term) {
            Ok(expr) => Some(self.b.row(expr)).filter(|row| row.kind == Kind::Bool).map(|row| row.aux == 1),
            Err(Recipe::Bool(value)) => Some(value),
            Err(_) => None,
        }
    }

    /// The operator, as [`Row::aux`] has it, and the operands of a `Bin`.
    fn bin(&self, term: Term<'s, 'a>) -> Option<(u8, Term<'s, 'a>, Term<'s, 'a>)> {
        let expr = match self.seen(term) {
            Ok(expr) => expr,
            Err(Recipe::Bin(op, l, r, _)) => return Some((op as u8, l, r)),
            Err(_) => return None,
        };
        let row = self.b.row(expr);
        if row.kind != Kind::Bin {
            return None;
        }
        let (l, r) = match expr {
            Expression::BinaryExpression(node) => (&node.left, &node.right),
            Expression::LogicalExpression(node) => (&node.left, &node.right),
            _ => return None,
        };
        Some((row.aux, Term::Source(l), Term::Source(r)))
    }
    fn is_bin(&self, term: Term<'s, 'a>, op: BinOp) -> Option<(Term<'s, 'a>, Term<'s, 'a>)> {
        self.bin(term).filter(|bin| bin.0 == op as u8).map(|(_, l, r)| (l, r))
    }

    fn not_of(&self, term: Term<'s, 'a>) -> Option<Term<'s, 'a>> {
        match self.seen(term) {
            Ok(expr) => match expr {
                Expression::UnaryExpression(node) if self.b.row(expr).kind == Kind::Not => Some(Term::Source(&node.argument)),
                _ => None,
            },
            Err(Recipe::Not(inner)) => Some(inner),
            Err(_) => None,
        }
    }

    fn variable(&self, term: Term<'s, 'a>) -> Option<&'s Expression<'a>> {
        self.seen(term).ok().filter(|expr| is_variable(self.b.row(expr)))
    }

    fn literal(&self, term: Term<'s, 'a>) -> Option<Literal<'s, 'a>> {
        let expr = match self.seen(term) {
            Ok(expr) => expr,
            Err(_) => return self.bool_of(term).map(Literal::Bool),
        };
        let row = self.b.row(expr);
        Some(match (row.kind, expr) {
            (Kind::Bool, _) => Literal::Bool(row.aux == 1),
            (Kind::Null, _) => Literal::Null,
            (Kind::Undefined, _) => Literal::Undefined,
            (Kind::Number, _) => Literal::Number(expr),
            (Kind::Str, Expression::StringLiteral(node)) => Literal::Text(node.value.as_bytes()),
            _ => return None,
        })
    }

    /// `typeof x === "name"`: `x` and the name.
    fn type_test(&self, term: Term<'s, 'a>) -> Option<(&'s Expression<'a>, &'s [u8])> {
        let (l, r) = self.is_bin(term, BinOp::EqEqEq)?;
        let typeof_ = self.seen(l).ok()?;
        let (Kind::Typeof, Expression::UnaryExpression(node)) = (self.b.row(typeof_).kind, typeof_) else { return None };
        let Some(Literal::Text(name)) = self.literal(r) else { return None };
        self.variable(Term::Source(&node.argument)).map(|x| (x, name))
    }

    /// `Array.isArray(x)`: `x`.
    fn array_test(&self, term: Term<'s, 'a>) -> Option<&'s Expression<'a>> {
        let call = self.seen(term).ok()?;
        let (Kind::Call, Expression::CallExpression(node)) = (self.b.row(call).kind, call) else { return None };
        let [argument] = node.arguments.as_slice() else { return None };
        let x = (!argument.is_spread() && self.b.is_array_is_array(&node.callee)).then(|| argument_value(argument))?;
        self.variable(Term::Source(x))
    }

    /// `x === literal`, or `x !== literal` for `false`: whether it is the
    /// first, `x` and the literal.
    fn comparison(&self, term: Term<'s, 'a>) -> Option<(bool, &'s Expression<'a>, Literal<'s, 'a>)> {
        let (op, l, r) = self.bin(term)?;
        let equal = op == BinOp::EqEqEq as u8;
        if !equal && op != BinOp::NotEqEq as u8 {
            return None;
        }
        Some((equal, self.variable(l)?, self.literal(r)?))
    }

    fn is_one(&self, x: &Expression<'a>, y: &Expression<'a>) -> bool {
        self.b.is_one_name(x, y, self.ground)
    }

    /// [`Builder::equal`] of two terms. One step per pair of terms, and those
    /// of the parts.
    fn equal(&mut self, l: Term<'s, 'a>, r: Term<'s, 'a>) -> bool {
        let from = self.values.len();
        self.values.extend([l, r]);
        let mut same = true;
        while same && self.values.len() > from {
            let (r, l) = (self.values.pop().expect("a pair"), self.values.pop().expect("a pair"));
            self.b.steps += 1;
            same = if let (Ok(l), Ok(r)) = (self.seen(l), self.seen(r)) {
                let mut steps = 0;
                let same = self.b.equal(l, r, self.ground, &mut steps);
                self.b.steps += steps as u64;
                same
            } else if let (Some(l), Some(r)) = (self.bool_of(l), self.bool_of(r)) {
                l == r
            } else if let (Some((op, l0, l1)), Some((other, r0, r1))) = (self.bin(l), self.bin(r)) {
                self.values.extend([l1, r1, l0, r0]);
                op == other
            } else {
                false
            };
        }
        self.values.truncate(from);
        same
    }

    /// `push_negation` (`js_exp_make.ml:822`): the negation of a term all of
    /// whose parts can be negated. Two steps per junction and one per part,
    /// until one cannot.
    fn negate(&mut self, term: Term<'s, 'a>) -> Option<Term<'s, 'a>> {
        let (stages, values) = (self.stages.len(), self.values.len());
        self.stages.push(Stage::Enter(term));
        while self.stages.len() > stages
            && let Some(stage) = self.stages.pop()
        {
            self.b.steps += 1;
            let term = match stage {
                Stage::Enter(term) => term,
                Stage::Leave(Recipe::Bin(op, .., span)) => {
                    let r = self.values.pop().expect("the right part");
                    let l = self.values.pop().expect("the left part");
                    let value = self.add(Recipe::Bin(op, l, r, span));
                    self.values.push(value);
                    continue;
                }
                Stage::Leave(_) => unreachable!("a junction"),
            };
            let value = if let Some(inner) = self.not_of(term) {
                inner
            } else if let Some(value) = self.bool_of(term) {
                self.boolean(!value)
            } else {
                let turned = |op| match op {
                    op if op == BinOp::EqEqEq as u8 => Some(BinOp::NotEqEq),
                    op if op == BinOp::NotEqEq as u8 => Some(BinOp::EqEqEq),
                    op if op == BinOp::And as u8 => Some(BinOp::Or),
                    op if op == BinOp::Or as u8 => Some(BinOp::And),
                    _ => None,
                };
                let bin = self.bin(term).and_then(|(op, l, r)| Some((turned(op)?, l, r)));
                let Some((op, l, r)) = bin else {
                    self.stages.truncate(stages);
                    self.values.truncate(values);
                    return None;
                };
                let span = self.span(term);
                if matches!(op, BinOp::And | BinOp::Or) {
                    self.stages.extend([Stage::Leave(Recipe::Bin(op, l, r, span)), Stage::Enter(r), Stage::Enter(l)]);
                    continue;
                }
                self.add(Recipe::Bin(op, l, r, span))
            };
            self.values.push(value);
        }
        self.values.pop()
    }

    /// The location a node made of `term` in its place has.
    fn span(&self, term: Term<'s, 'a>) -> Span {
        match term {
            Term::Source(expr) => expr.span(),
            Term::Recipe(at) => match self.recipes[at as usize] {
                Recipe::Bin(.., span) => span,
                _ => SPAN,
            },
        }
    }

    /// The whole of J-E8 on a term, which it can always negate.
    fn not(&mut self, term: Term<'s, 'a>) -> Term<'s, 'a> {
        let int = self.seen(term).ok().and_then(|expr| self.b.row(expr).int());
        if let Some(value) = int {
            return self.boolean(value == 0);
        }
        if let Some((op, l, r)) = self.bin(term)
            && let Some((op, _)) = opposite(op)
        {
            let span = self.span(term);
            return self.add(Recipe::Bin(op, l, r, span));
        }
        self.negate(term).unwrap_or_else(|| self.add(Recipe::Not(term)))
    }

    /// J-E9 (`js_exp_make.ml:881`, `simplify_and_`), in the order of its arms.
    /// The one recursion of the rules, at most [`DEPTH`] deep whatever the
    /// operands are. Under it a junction asks up to four times, as OCaml's does,
    /// so the bound is `O(4^DEPTH)`; what a chain costs is in
    /// `a_chain_of_tests_costs_its_length_on_a_small_stack`. Every other walk
    /// is a loop.
    fn and(&mut self, n: u32, l: Term<'s, 'a>, r: Term<'s, 'a>) -> Option<Term<'s, 'a>> {
        self.b.steps += 1;
        if n > DEPTH {
            return None;
        }
        match (self.bool_of(l), self.bool_of(r)) {
            (Some(false), _) | (_, Some(false)) => return Some(self.boolean(false)),
            (Some(true), _) => return Some(r),
            (_, Some(true)) => return Some(l),
            _ => {}
        }
        if let Some((a, b)) = self.is_bin(l, BinOp::And) {
            return match (self.and(n + 1, a, r), self.and(n + 1, b, r)) {
                (None, None) => {
                    let both = self.and(n + 1, a, b)?;
                    Some(self.and_force(n + 1, both, r))
                }
                (one, two) => Some(self.and_force(n + 1, one.unwrap_or(a), two.unwrap_or(b))),
            };
        }
        if let Some((a, b)) = self.is_bin(r, BinOp::And) {
            let first = self.raw(BinOp::And, l, a);
            return self.and(n + 1, first, b);
        }
        if let Some((a, b)) = self.is_bin(l, BinOp::Or) {
            let parts = (self.and(n + 1, a, r), self.and(n + 1, b, r));
            let is_false = |part| self.bool_of(part) == Some(false);
            return match parts {
                (Some(part), None) if is_false(part) => Some(self.raw(BinOp::And, b, r)),
                (None, Some(part)) if is_false(part) => Some(self.raw(BinOp::And, a, r)),
                (Some(a), Some(b)) => Some(self.or_force(n + 1, a, b)),
                _ => {
                    let either = self.or(n + 1, a, b)?;
                    Some(self.and_force(n + 1, either, r))
                }
            };
        }
        if let Some(result) = self.test_and_fact(l, r) {
            return result;
        }
        if self.equal(l, r) {
            return Some(l);
        }
        let ((one, x, c), (two, y, d)) = self.comparison(l).zip(self.comparison(r))?;
        if !self.is_one(x, y) || !one && !two {
            return None;
        }
        // `x === 1 && x === 2`, `x === 1 && x !== 2` and the other way round.
        let same = self.b.is_one_literal(c, d)?;
        Some(match (one, two) {
            (true, true) if same => l,
            (true, false) if !same => l,
            (false, true) if !same => r,
            _ => self.boolean(false),
        })
    }

    /// The arms of a type test of `x` with something said of `x`, in either
    /// order: `Some` when one of them matches, and then its result.
    fn test_and_fact(&mut self, l: Term<'s, 'a>, r: Term<'s, 'a>) -> Option<Option<Term<'s, 'a>>> {
        if let Some((test, fact, x, name, first)) =
            (self.type_test(l).map(|(x, name)| (l, r, x, name, true))).or_else(|| self.type_test(r).map(|(x, name)| (r, l, x, name, false)))
        {
            // `typeof x === "boolean"` with `x`, `!x` or `x !== b`.
            let says = if let Some(y) = self.variable(fact) {
                Some((y, true))
            } else if let Some(y) = self.not_of(fact).and_then(|inner| self.variable(inner)) {
                Some((y, false))
            } else if let Some((false, y, Literal::Bool(value))) = self.comparison(fact) {
                Some((y, !value))
            } else {
                None
            };
            if let Some((y, value)) = says.filter(|(y, _)| name == b"boolean" && self.is_one(x, y)) {
                let (y, value) = (self.add(Recipe::Clean(Term::Source(y))), self.boolean(value));
                return Some(Some(self.raw(BinOp::EqEqEq, y, value)));
            }
            let (equal, y, literal) = self.comparison(fact)?;
            if !self.is_one(x, y) || !matches!(name, b"boolean" | b"string" | b"number" | b"object") {
                return None;
            }
            let of_type = literal.type_name() == name;
            return match (equal, of_type) {
                (true, _) if name == b"object" => None,
                (true, true) => Some(Some(self.add(Recipe::Clean(fact)))),
                (true, false) => Some(Some(self.boolean(false))),
                // Nothing is known then.
                (false, true) => Some(None),
                // With the test second OCaml names three of the literals.
                (false, false) if first || matches!(literal, Literal::Bool(_) | Literal::Null | Literal::Undefined) => {
                    Some(Some(self.add(Recipe::Clean(test))))
                }
                (false, false) => None,
            };
        }
        let (test, fact, x) = (self.array_test(l).map(|x| (l, r, x))).or_else(|| self.array_test(r).map(|x| (r, l, x)))?;
        let (equal, y, _) = self.comparison(fact)?;
        self.is_one(x, y).then(|| Some(if equal { self.boolean(false) } else { self.add(Recipe::Clean(test)) }))
    }

    fn and_force(&mut self, n: u32, l: Term<'s, 'a>, r: Term<'s, 'a>) -> Term<'s, 'a> {
        self.and(n, l, r).unwrap_or_else(|| self.raw(BinOp::And, l, r))
    }

    /// J-E10 (`js_exp_make.ml:1238`, `simplify_or_`): `l || r` is
    /// `!(!l && !r)`.
    fn or(&mut self, n: u32, l: Term<'s, 'a>, r: Term<'s, 'a>) -> Option<Term<'s, 'a>> {
        self.b.steps += 1;
        match (self.bool_of(l), self.bool_of(r)) {
            (Some(true), _) | (_, Some(true)) => return Some(self.boolean(true)),
            (Some(false), _) => return Some(r),
            (_, Some(false)) => return Some(l),
            _ => {}
        }
        let (l, r) = (self.negate(l)?, self.negate(r)?);
        let value = self.and(n + 1, l, r)?;
        self.negate(value)
    }

    fn or_force(&mut self, n: u32, l: Term<'s, 'a>, r: Term<'s, 'a>) -> Term<'s, 'a> {
        self.or(n, l, r).unwrap_or_else(|| self.raw(BinOp::Or, l, r))
    }
}

fn is_variable(row: Row) -> bool {
    matches!(row.kind, Kind::Var | Kind::Named | Kind::Qualified)
}

/// A number or `undefined`, which says nothing where its value is not read.
pub(super) fn is_trivial(row: Row) -> bool {
    matches!(row.kind, Kind::Number | Kind::Undefined)
}

/// The parts of an expression a recipe reaches: those of `&&`, `||`, a
/// comparison and a `!`.
fn is_opened(row: Row) -> bool {
    is_junction(row) || opposite(row.aux).is_some() && row.kind == Kind::Bin || row.kind == Kind::Not
}

/// What the rules read of names and literals.
impl<'a> Builder<'a> {
    /// `Js_op_util.same_vident`: whether two references are of one variable,
    /// or of one member of one module. O(length of the member).
    fn is_one_name(&self, x: &Expression<'a>, y: &Expression<'a>, ground: &impl Ground) -> bool {
        let (l, r) = (self.row(x), self.row(y));
        match (l.kind, r.kind) {
            (Kind::Var, Kind::Var) => ground.is_one_variable(l.payload, r.payload),
            (Kind::Named, Kind::Named) => matches!((x, y), (Expression::Identifier(x), Expression::Identifier(y)) if x.name == y.name),
            (Kind::Qualified, Kind::Qualified) => is_same_import(x, y),
            _ => false,
        }
    }

    /// `Js_analyzer.eq_literal`: whether two literals are one value under
    /// `===`; `None` for a float OCaml cannot read.
    fn is_one_literal(&self, x: Literal<'_, 'a>, y: Literal<'_, 'a>) -> Option<bool> {
        Some(match (x, y) {
            (Literal::Bool(x), Literal::Bool(y)) => x == y,
            (Literal::Text(x), Literal::Text(y)) => x == y,
            (Literal::Null, Literal::Null) | (Literal::Undefined, Literal::Undefined) => true,
            (Literal::Number(x), Literal::Number(y)) => {
                let (l, r) = (self.row(x), self.row(y));
                let is_big = |row: Row| row.aux & num::CLASS == num::BIGINT;
                match (is_big(l), is_big(r)) {
                    (true, true) => l.aux == r.aux && super::rules_e::digits(x) == super::rules_e::digits(y),
                    (false, false) => self.number_value(l)? == self.number_value(r)?,
                    _ => false,
                }
            }
            _ => false,
        })
    }

    /// The value of an integer or a float (`Js_analyzer.number_value`).
    /// O(length of its text).
    fn number_value(&self, row: Row) -> Option<f64> {
        row.int().map(f64::from).or_else(|| crate::ocaml_float::float_of_string(self.float_text(row)))
    }
}

/// Making the recipe that was chosen.
impl<'a> Builder<'a> {
    /// J-E9 or J-E10 over two pure operands. `Ok` with what is left, of which
    /// the rest is given back; `Err` with the operands as they were, when
    /// nothing is simpler or one has an effect.
    ///
    /// The steps of the attempt ([`Attempt::and`]); then one per node of the
    /// recipe and of the junctions of the operands, each looked up among the
    /// parts used, and the copies.
    fn simplify(&mut self, join: Join, mut l: J<'a>, mut r: J<'a>, ground: &mut impl Ground) -> Result<J<'a>, (J<'a>, J<'a>)> {
        if !l.row.has(flag::PURE) || !r.row.has(flag::PURE) {
            return Err((l, r));
        }
        let Attempts { recipes, stages, terms, steps, moved, used } = std::mem::take(&mut self.attempts);
        let mut attempt = Attempt { b: self, ground: &*ground, recipes: recycle(recipes), stages: recycle(stages), values: recycle(terms) };
        let (left, right) = (Term::Source(&l.expr), Term::Source(&r.expr));
        let result = match join {
            Join::And => attempt.and(0, left, right),
            Join::Or => attempt.or(0, left, right),
            Join::NotAnd => {
                let left = attempt.not(left);
                attempt.and(0, left, right)
            }
        };
        let Attempt { recipes, mut stages, values, .. } = attempt;
        let mut steps: Vec<Step<'a>> = recycle(steps);
        let mut moved: Vec<Option<J<'a>>> = recycle(moved);
        let mut used = recycle(used);
        let found = result.is_some();
        if let Some(result) = result {
            stages.push(Stage::Enter(result));
            self.plan([&l.expr, &r.expr], &recipes, &mut stages, &mut steps, &mut used, ground);
        }
        self.attempts = Attempts {
            recipes: recycle(recipes),
            stages: recycle(stages),
            terms: recycle(values),
            used: recycle(used),
            ..Attempts::default()
        };
        if !found {
            (self.attempts.steps, self.attempts.moved) = (recycle(steps), recycle(moved));
            return Err((l, r));
        }
        moved.resize_with(self.path.len(), || None);
        // `false && x` uses nothing of `x`: no part is looked for.
        if !moved.is_empty() {
            for root in [&mut l.expr, &mut r.expr] {
                self.take_parts(root, &mut moved);
            }
        }
        for step in steps.drain(..) {
            self.steps += 1;
            let value = match step {
                Step::Take(at) => moved[at as usize].take().expect("a part moves once"),
                Step::Copied(value) => value,
                Step::Bool(value) => self.boolean(value),
                Step::Bin(op, span) => {
                    let (right, left) = (self.pop(), self.pop());
                    let mut value = self.bin(op, left, right);
                    *value.expr.span_mut() = span;
                    value
                }
                Step::Not => {
                    let value = self.pop();
                    self.not(value)
                }
                Step::Clean => {
                    let mut value = self.pop();
                    *value.expr.span_mut() = SPAN;
                    value
                }
            };
            self.operands.push(value);
        }
        self.path.clear();
        (self.attempts.steps, self.attempts.moved) = (recycle(steps), recycle(moved));
        let value = self.pop();
        self.drop_value(l, ground);
        self.drop_value(r, ground);
        Ok(value)
    }

    /// The steps that make the recipe on `stages`. The parts of `roots` that
    /// move are left in `Builder::path` by id, in ascending order: those a
    /// recipe uses that are not below another it uses. The first use of each
    /// takes it, any other use is a copy, made here while the tree is whole.
    /// `used` is no `Builder::spare`: a copy and its references are walked with
    /// that one.
    #[allow(clippy::too_many_arguments)]
    fn plan<'s>(
        &mut self,
        roots: [&'s Expression<'a>; 2],
        recipes: &[Recipe<'s, 'a>],
        stages: &mut Vec<Stage<'s, 'a>>,
        steps: &mut Vec<Step<'a>>,
        used: &mut Vec<&'s Expression<'a>>,
        ground: &mut impl Ground,
    ) {
        while let Some(stage) = stages.pop() {
            match stage {
                // `Take` of the place among those used, for now.
                Stage::Enter(Term::Source(expr)) => {
                    steps.push(Step::Take(used.len() as u32));
                    used.push(expr);
                }
                Stage::Enter(Term::Recipe(at)) => {
                    let recipe = recipes[at as usize];
                    stages.push(Stage::Leave(recipe));
                    match recipe {
                        Recipe::Bool(_) => {}
                        Recipe::Bin(_, l, r, _) => stages.extend([Stage::Enter(r), Stage::Enter(l)]),
                        Recipe::Not(inner) | Recipe::Clean(inner) => stages.push(Stage::Enter(inner)),
                    }
                }
                Stage::Leave(recipe) => steps.push(match recipe {
                    Recipe::Bool(value) => Step::Bool(value),
                    Recipe::Bin(op, .., span) => Step::Bin(op, span),
                    Recipe::Not(_) => Step::Not,
                    Recipe::Clean(_) => Step::Clean,
                }),
            }
        }
        let id = |expr: &Expression<'a>| expr.node_id().index() as u32;
        let mut wanted = std::mem::take(&mut self.path);
        wanted.extend(used.iter().map(|expr| id(expr)));
        wanted.sort_unstable();
        // Those met from the roots down, without entering one, move.
        let mut moving = std::mem::take(&mut self.depths);
        moving.clear();
        if !used.is_empty() {
            stages.extend(roots.map(|root| Stage::Enter(Term::Source(root))));
        }
        while let Some(Stage::Enter(Term::Source(expr))) = stages.pop() {
            self.steps += 1;
            if wanted.binary_search(&id(expr)).is_ok() {
                moving.push(id(expr));
            } else if is_opened(self.row(expr)) {
                Self::each_operand(expr, |part| stages.push(Stage::Enter(Term::Source(part))));
            }
        }
        moving.sort_unstable();
        wanted.clear();
        wanted.append(&mut moving);
        self.depths = moving;
        // Which have been taken: the high bit of the id, which no node has.
        const TAKEN: u32 = 1 << 31;
        for step in steps.iter_mut() {
            let Step::Take(place) = step else { continue };
            let expr = used[*place as usize];
            let found = wanted.binary_search_by_key(&id(expr), |id| id & !TAKEN);
            *step = match found {
                Ok(at) if wanted[at] & TAKEN == 0 => {
                    wanted[at] |= TAKEN;
                    Step::Take(at as u32)
                }
                _ => {
                    let copy = self.copy(expr, ground);
                    self.references(&copy, |_, reference| ground.copied(reference));
                    Step::Copied(copy)
                }
            };
        }
        wanted.iter_mut().for_each(|id| *id &= !TAKEN);
        self.path = wanted;
    }

    /// Take the parts listed in `Builder::path` out of `root` into their places
    /// of `moved`. What stays there reads as `null`.
    fn take_parts(&mut self, root: &mut Expression<'a>, moved: &mut [Option<J<'a>>]) {
        let mut open: Vec<&mut Expression<'a>> = recycle(std::mem::take(&mut self.spare));
        open.push(root);
        while let Some(expr) = open.pop() {
            self.steps += 1;
            let row = self.row(expr);
            if let Ok(at) = self.path.binary_search(&(expr.node_id().index() as u32)) {
                let part = std::mem::replace(expr, Expression::new_null_literal(SPAN, &self.ast));
                moved[at] = Some(J { expr: part, row });
            } else if row.kind == Kind::Not {
                let Expression::UnaryExpression(node) = expr else { unreachable!("a negation") };
                open.push(&mut node.argument);
            } else if is_opened(row) {
                let (left, right) = sides(expr);
                open.extend([left, right]);
            }
        }
        self.spare = recycle(open);
    }
}

/// The rules.
impl<'a> Builder<'a> {
    /// J-E5 (`js_exp_make.ml:1269`, `and_`). O(1) but for J-E9
    /// ([`Builder::simplify`]). OCaml's arm for `x !== undefined && x === 1`
    /// is not here: J-E9 has the same answer.
    pub fn and_rule(&mut self, left: J<'a>, right: J<'a>, ground: &mut impl Ground) -> J<'a> {
        let (left, right) = match self.join_name(BinOp::And, left, right, ground) {
            Ok(value) => return value,
            Err(operands) => operands,
        };
        self.simplify(Join::And, left, right, ground).unwrap_or_else(|(left, right)| self.bin(BinOp::And, left, right))
    }

    /// J-E6 (`js_exp_make.ml:1290`, `or_`). As [`Builder::and_rule`], with
    /// J-E10.
    pub fn or_rule(&mut self, left: J<'a>, right: J<'a>, ground: &mut impl Ground) -> J<'a> {
        let (left, right) = match self.join_name(BinOp::Or, left, right, ground) {
            Ok(value) => return value,
            Err(operands) => operands,
        };
        self.simplify(Join::Or, left, right, ground).unwrap_or_else(|(left, right)| self.bin(BinOp::Or, left, right))
    }

    /// `x op x` is `x`, `x op (x op r)` its right operand, and `x op (l op x)`
    /// is `x op l`, in the node of the right operand, whose location it keeps
    /// (`{e2 with ...}`). O(1).
    fn join_name(&mut self, op: BinOp, left: J<'a>, mut right: J<'a>, ground: &mut impl Ground) -> Result<J<'a>, (J<'a>, J<'a>)> {
        if !is_variable(left.row) {
            return Err((left, right));
        }
        if self.is_one_name(&left.expr, &right.expr, ground) {
            self.drop_value(right, ground);
            return Ok(left);
        }
        if !is_op(right.row, op) {
            return Err((left, right));
        }
        let (first, second) = sides(&mut right.expr);
        if !self.is_one_name(&left.expr, first, ground) {
            if !self.is_one_name(&left.expr, second, ground) {
                return Err((left, right));
            }
            std::mem::swap(first, second);
            let row = Self::bin_row(op, self.row(first), self.row(second));
            self.rows[right.expr.node_id().index()] = row;
            right.row = row;
        }
        self.drop_value(left, ground);
        Ok(right)
    }

    /// J-E7 (`js_exp_make.ml:1329`, `econd`), its arms in order. Each turn but
    /// the last takes a conditional, a `!` or a pair of sequences out of the
    /// operands, so the turns are at most those; the comparison of two branches
    /// stops where they differ, and may be made again on the next turn.
    pub fn cond_rule(&mut self, mut test: J<'a>, mut then: J<'a>, mut otherwise: J<'a>, ground: &mut impl Ground) -> J<'a> {
        // The `undefined` after both branches, once per pair of sequences.
        let mut suffixes = 0;
        let mut value = loop {
            self.steps += 1;
            let (t, y, n) = (test.row, then.row, otherwise.row);
            let is_bool = |row: Row, value: bool| row.kind == Kind::Bool && (row.aux == 1) == value;
            if is_bool(t, false) || t.int() == Some(0) {
                self.drop_value(test, ground);
                self.drop_value(then, ground);
                break otherwise;
            }
            if matches!(t.kind, Kind::Number | Kind::Array | Kind::BlockLit) && t.has(flag::PURE) || is_bool(t, true) {
                self.drop_value(test, ground);
                self.drop_value(otherwise, ground);
                break then;
            }
            if is_bool(y, true) && is_bool(n, false) {
                self.drop_value(then, ground);
                self.drop_value(otherwise, ground);
                break test;
            }
            // `t ? (u ? a : b) : b` is `t && u ? a : b`; `t ? (u ? a : b) : a`
            // is `t && !u ? b : a`.
            if let Some(kept) = self.shared_branch(&then, &otherwise, [2, 1], ground) {
                let (inner, branch) = self.merged(then, kept, kept == 2, ground);
                test = self.and_rule(test, inner, ground);
                then = branch;
                continue;
            }
            // `t ? a : (u ? a : b)` is `t || u ? a : b`; `t ? b : (u ? a : b)`
            // is `t || !u ? b : a`.
            if let Some(kept) = self.shared_branch(&otherwise, &then, [1, 2], ground) {
                let (inner, branch) = self.merged(otherwise, kept, kept == 1, ground);
                test = self.or_rule(test, inner, ground);
                otherwise = branch;
                continue;
            }
            if t.kind == Kind::Not && n.int() != Some(0) && n.kind != Kind::Undefined {
                test = self.under_not(test.expr);
                std::mem::swap(&mut then, &mut otherwise);
                continue;
            }
            if self.ends_undefined(&then) && self.ends_undefined(&otherwise) {
                then = self.keep_operand(then, 0, ground);
                otherwise = self.keep_operand(otherwise, 0, ground);
                suffixes += 1;
                continue;
            }
            if is_bool(n, false) {
                match self.simplify(Join::And, test, then, ground) {
                    Ok(value) => {
                        self.drop_value(otherwise, ground);
                        break value;
                    }
                    Err(operands) => (test, then) = operands,
                }
            } else if is_bool(y, false) {
                match self.simplify(Join::NotAnd, test, otherwise, ground) {
                    Ok(value) => {
                        self.drop_value(then, ground);
                        break value;
                    }
                    Err(operands) => (test, otherwise) = operands,
                }
            }
            if !self.is_equal(&then.expr, &otherwise.expr, ground) {
                break self.cond(test, then, otherwise);
            }
            self.drop_value(otherwise, ground);
            if !t.has(flag::PURE) {
                break self.seq_rule(test, then, ground);
            }
            self.drop_value(test, ground);
            break then;
        };
        for _ in 0..suffixes {
            let undefined = self.undefined(false);
            value = self.seq_rule(value, undefined, ground);
        }
        value
    }

    /// The branch of the conditional `inner` that is not `other`, when one is,
    /// `branches` asked in order.
    fn shared_branch(&mut self, inner: &J<'a>, other: &J<'a>, branches: [usize; 2], ground: &impl Ground) -> Option<usize> {
        let (Kind::Cond, Expression::ConditionalExpression(node)) = (inner.row.kind, &inner.expr) else { return None };
        let branch = |index| if index == 1 { &node.consequent } else { &node.alternate };
        branches.into_iter().find(|index| self.is_equal(branch(*index), &other.expr, ground)).map(|index| 3 - index)
    }

    /// The test of the conditional `inner`, negated when `negate`, and its
    /// branch `kept`.
    fn merged(&mut self, inner: J<'a>, kept: usize, negate: bool, ground: &mut impl Ground) -> (J<'a>, J<'a>) {
        self.unpack_rev(inner);
        let [test, then, otherwise] = std::array::from_fn(|_| self.pop());
        let (kept, dropped) = if kept == 1 { (then, otherwise) } else { (otherwise, then) };
        self.drop_value(dropped, ground);
        (if negate { self.not_rule(test) } else { test }, kept)
    }

    fn is_equal(&mut self, x: &Expression<'a>, y: &Expression<'a>, ground: &impl Ground) -> bool {
        let mut steps = 0;
        let same = self.equal(x, y, ground, &mut steps);
        self.steps += steps as u64;
        same
    }

    /// The rows of the two parts of a sequence before the seal. O(1).
    pub(super) fn parts_of_seq(&self, value: &J<'a>) -> Option<[Row; 2]> {
        let (Kind::Seq, Expression::SequenceExpression(node)) = (value.row.kind, &value.expr) else { return None };
        Some([self.row(&node.expressions[0]), self.row(&node.expressions[1])])
    }

    fn ends_undefined(&self, value: &J<'a>) -> bool {
        self.parts_of_seq(value).is_some_and(|[_, last]| last.kind == Kind::Undefined)
    }

    /// J-M1 (`js_exp_make.ml:394`, `seq`): a number or `undefined` whose value
    /// nobody reads goes, and so does a name. The value of the sequence stays.
    /// Each turn takes a sequence out of the operands. A last part that waits is
    /// on the operand stack.
    pub fn seq_rule(&mut self, mut left: J<'a>, mut right: J<'a>, ground: &mut impl Ground) -> J<'a> {
        let waiting = self.operands.len();
        loop {
            self.steps += 1;
            if let Some([first, second]) = self.parts_of_seq(&left)
                && (is_trivial(first) || is_trivial(second))
            {
                left = self.keep_operand(left, usize::from(!is_trivial(second)), ground);
                continue;
            }
            if let Some([first, second]) = self.parts_of_seq(&right) {
                if is_trivial(first) {
                    right = self.keep_operand(right, 1, ground);
                    continue;
                }
                if is_trivial(second) {
                    self.unpack_rev(right);
                    right = self.pop();
                    continue;
                }
            }
            let value = if is_trivial(left.row) || is_variable(left.row) {
                self.drop_value(left, ground);
                right
            } else {
                self.seq(left, right)
            };
            if self.operands.len() == waiting {
                return value;
            }
            left = value;
            right = self.pop();
        }
    }
}
