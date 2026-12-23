//! Acceptance tests of the builder (THREE_TREES 11.4, "T6 design").
//!
//! The oracle form: one description of an expression ([`T`]) is built twice,
//! as legacy JS IR with the plain arena constructors (no rule runs) and
//! through the builder. The legacy printer's text, reformatted once, must be
//! the text `oxc_codegen` prints for the builder's node, and the builder's
//! facts must be what the legacy predicates compute on the legacy node. No
//! expected text is written down.
use super::*;
use crate::ident::{Ident, IdentFlags};
use crate::js_ir::arena::{Expr, ExprKind, FieldPos, JsArena};
use crate::js_ir::op::{FloatLit, LengthObject};
use crate::js_ir::CallInfo;
use js_reformat::{ReformatOptions, reformat};

impl<'a> Builder<'a> {
    /// A function literal without parameters, for a test of its body.
    pub(crate) fn plain(&mut self, header: u32, body: List) -> J<'a> {
        self.function(header, std::iter::empty(), 0, None, body).unwrap()
    }
}

/// An expression, described once.
#[derive(Clone)]
enum T {
    Named(&'static str),
    /// A JavaScript identifier (`IdentFlags::JS`).
    Js(&'static str),
    Int(i32),
    Float(&'static str),
    Str(&'static str),
    Bool(bool),
    Null,
    Undefined(bool),
    Bin(BinOp, Box<T>, Box<T>),
    Not(Box<T>),
    Bnot(Box<T>),
    Typeof(Box<T>),
    IsNullish(Box<T>),
    In(Box<T>, Box<T>),
    StrAppend(Box<T>, Box<T>),
    Cond(Box<T>, Box<T>, Box<T>),
    Seq(Box<T>, Box<T>),
    Dot(Box<T>, &'static str, Option<u32>),
    Length(Box<T>),
    Index(Box<T>, Box<T>),
    Call(Box<T>, Vec<T>),
    New(Box<T>, Vec<T>),
}

fn n(name: &'static str) -> T {
    T::Named(name)
}
fn bin(op: BinOp, l: T, r: T) -> T {
    T::Bin(op, Box::new(l), Box::new(r))
}
fn call(f: T, args: Vec<T>) -> T {
    T::Call(Box::new(f), args)
}
fn dot(o: T, name: &'static str) -> T {
    T::Dot(Box::new(o), name, None)
}

fn legacy(t: &T, a: &mut JsArena) -> Expr {
    let kind = match t {
        T::Named(name) => ExprKind::Var(a.ident_id(Ident::new(*name, 0, IdentFlags::NONE))),
        T::Js(name) => ExprKind::Var(a.ident_id(Ident::new(*name, 0, IdentFlags::JS))),
        T::Int(i) => ExprKind::Number(a.number_id(Number::int(*i))),
        T::Float(f) => ExprKind::Number(a.number_id(Number::Float(FloatLit { f: (*f).into() }))),
        T::Str(s) => ExprKind::Str(a.str(s)),
        T::Bool(b) => ExprKind::Bool(*b),
        T::Null => ExprKind::Null,
        T::Undefined(unit) => ExprKind::Undefined { is_unit: *unit },
        T::Bin(op, l, r) => ExprKind::Bin(*op, legacy(l, a), legacy(r, a)),
        T::Not(e) => ExprKind::JsNot(legacy(e, a)),
        T::Bnot(e) => ExprKind::JsBnot(legacy(e, a)),
        T::Typeof(e) => ExprKind::Typeof(legacy(e, a)),
        T::IsNullish(e) => ExprKind::IsNullOrUndefined(legacy(e, a)),
        T::In(l, r) => ExprKind::In(legacy(l, a), legacy(r, a)),
        T::StrAppend(l, r) => ExprKind::StringAppend(legacy(l, a), legacy(r, a)),
        T::Cond(c, x, y) => ExprKind::Cond(legacy(c, a), legacy(x, a), legacy(y, a)),
        T::Seq(l, r) => ExprKind::Seq(legacy(l, a), legacy(r, a)),
        T::Dot(o, name, position) => {
            let o = legacy(o, a);
            ExprKind::StaticIndex(o, a.str(name), FieldPos::new(position.map(|p| p as i32)))
        }
        T::Length(e) => ExprKind::Length(legacy(e, a), LengthObject::Array),
        T::Index(o, i) => ExprKind::ArrayIndex(legacy(o, a), legacy(i, a)),
        T::Call(f, args) => {
            let f = legacy(f, a);
            let args: Vec<Expr> = args.iter().map(|x| legacy(x, a)).collect();
            let args = a.expr_list(&args);
            ExprKind::Call(f, args, a.call_id(CallInfo::default()))
        }
        T::New(f, args) => {
            let f = legacy(f, a);
            let args: Vec<Expr> = args.iter().map(|x| legacy(x, a)).collect();
            ExprKind::New(f, Some(a.expr_list(&args)))
        }
    };
    a.expr(kind)
}

fn built<'a>(t: &T, b: &mut Builder<'a>) -> J<'a> {
    match t {
        T::Named(name) => b.named(name, false),
        T::Js(name) => b.named(name, true),
        T::Int(i) => b.int(*i),
        T::Float(f) => b.number(&Number::Float(FloatLit { f: (*f).into() })).unwrap(),
        T::Str(s) => b.string(s, 0),
        T::Bool(v) => b.boolean(*v),
        T::Null => b.null(),
        T::Undefined(unit) => b.undefined(*unit),
        T::Bin(op, l, r) => {
            let (l, r) = (built(l, b), built(r, b));
            b.bin(*op, l, r).unwrap()
        }
        T::Not(e) => {
            let e = built(e, b);
            b.not(e)
        }
        T::Bnot(e) => {
            let e = built(e, b);
            b.bnot(e)
        }
        T::Typeof(e) => {
            let e = built(e, b);
            b.typeof_(e)
        }
        T::IsNullish(e) => {
            let e = built(e, b);
            b.is_nullish(e)
        }
        T::In(l, r) => {
            let (l, r) = (built(l, b), built(r, b));
            b.in_(l, r)
        }
        T::StrAppend(l, r) => {
            let (l, r) = (built(l, b), built(r, b));
            b.str_append(l, r)
        }
        T::Cond(c, x, y) => {
            let (c, x, y) = (built(c, b), built(x, b), built(y, b));
            b.cond(c, x, y)
        }
        T::Seq(l, r) => {
            let (l, r) = (built(l, b), built(r, b));
            b.seq(l, r)
        }
        T::Dot(o, name, position) => {
            let o = built(o, b);
            b.dot(o, name, *position, false)
        }
        T::Length(e) => {
            let e = built(e, b);
            b.length(e)
        }
        T::Index(o, i) => {
            let (o, i) = (built(o, b), built(i, b));
            b.index(o, i)
        }
        T::Call(f, args) => {
            let f = built(f, b);
            let mark = b.mark();
            for x in args {
                let x = built(x, b);
                b.push(x);
            }
            b.call(f, mark, 0, false)
        }
        T::New(f, args) => {
            let f = built(f, b);
            let mark = b.mark();
            for x in args {
                let x = built(x, b);
                b.push(x);
            }
            b.new_(f, mark)
        }
    }
}

/// `let value = <expr>;` printed by `oxc_codegen` with the emitter's options.
fn printed<'a>(b: &Builder<'a>, value: Expression<'a>) -> String {
    use super::super::build::Allocate;
    let ast = &b.ast;
    let binding = BindingIdentifier::new(SPAN, "value", ast);
    let declarator = VariableDeclarator::new(
        SPAN,
        BindingPattern::BindingIdentifier(ast.alloc(binding)),
        None,
        Some(value),
        false,
        ast,
    );
    let statement = Statement::new_variable_declaration(
        SPAN,
        VariableDeclarationKind::Let,
        ast.vec1(declarator),
        false,
        ast,
    );
    let program = Program::new(
        SPAN,
        oxc_span::SourceType::mjs(),
        "",
        ast.vec(),
        None,
        ast.vec(),
        ast.vec1(statement),
        ast,
    );
    oxc_codegen::Codegen::new()
        .with_options(super::super::program::codegen_options())
        .build(&program)
        .code
}

pub(crate) fn mode() -> ReformatOptions {
    ReformatOptions { drop_decoration_comments: true, ..Default::default() }
}

/// The oracle: same text as the legacy printer, same purity as the legacy
/// predicates, and a row in the table equal to the handle's.
fn oracle(t: &T) {
    let mut a = JsArena::default();
    let e = legacy(t, &mut a);
    let text = crate::js_ir::printer::print_expr_with_options(&a, e, 1, false, false);
    let expected = reformat(&format!("let value = {text};"), mode()).unwrap();
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let j = built(t, &mut b);
    assert_eq!(b.row(&j.expr), j.row, "{text}: the table row is the handle's");
    assert_eq!(
        j.row.has(flag::PURE),
        crate::js_ir::build::expression_has_no_side_effects(&a, e),
        "{text}: PURE"
    );
    assert_eq!(
        j.row.has(flag::STRICT),
        crate::lambda::js_exp_make::js_expr_no_side_effects(&a, e),
        "{text}: STRICT"
    );
    let actual = printed(&b, j.expr);
    assert_eq!(expected, actual, "{text}");
    assert_eq!(reformat(&actual, mode()).unwrap(), actual, "{text}: a fixed point");
}

#[test]
fn kinds_and_flags_are_dense_and_distinct() {
    // A kind is its position: a row's kind indexes a table without a map.
    for (index, kind) in Kind::ALL.iter().enumerate() {
        assert_eq!(*kind as usize, index);
    }
    let flags = [
        flag::PURE,
        flag::STRICT,
        flag::DELAY_SAFE,
        flag::SUBEXPR,
        flag::DUPLICABLE,
        flag::HAS_FUN,
        flag::SEAL,
    ];
    assert_eq!(flags.iter().fold(0, |all, f| all | f).count_ones() as usize, flags.len());
    assert_eq!([num::INT, num::FLOAT, num::BIGINT].map(|class| class & num::CLASS), [0, 1, 2]);
    assert_eq!((num::CLASS | num::NONZERO | num::POSITIVE).count_ones(), 4);
    assert_eq!((var::ASSIGNED | var::GLOBAL).count_ones(), 2);
    let row = Row { flags: flag::PURE | flag::STRICT, kind: Kind::Number, aux: num::INT, payload: 7 };
    assert!(row.has(flag::PURE) && row.has(flag::PURE | flag::STRICT) && !row.has(flag::PURE | flag::SEAL));
    assert_eq!(row.int(), Some(7));
    assert_eq!(Row { aux: num::FLOAT, ..row }.int(), None);
    assert_eq!(Row { kind: Kind::Str, ..row }.int(), None);
}

#[test]
fn a_new_builder_is_empty() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    assert_eq!((b.nodes(), b.steps, b.mark().0, b.stage_mark().0), (0, 0, 0, 0));
    b.clear();
    assert_eq!((b.nodes(), b.steps), (0, 0));
    assert!(List::EMPTY.is_empty());
    assert_eq!(List::EMPTY.len(), 0);
}

#[test]
fn sizes() {
    assert_eq!(std::mem::size_of::<Row>(), 8);
    assert_eq!(std::mem::size_of::<J<'_>>(), 24);
    assert_eq!(std::mem::size_of::<Kind>(), 1);
    assert_eq!(std::mem::size_of::<Mark>(), 4);
    assert_eq!(std::mem::size_of::<Expression<'_>>(), 16);
}

#[test]
fn leaves_print_as_the_legacy_printer_prints_them() {
    for t in [
        n("x"),
        T::Int(0),
        T::Int(42),
        T::Int(-7),
        T::Int(i32::MIN),
        T::Float("1.5"),
        T::Float("-0.5"),
        T::Float("1."),
        T::Float("1e21"),
        T::Float("1e400"),
        T::Float("-1e400"),
        T::Str("plain"),
        T::Str("a \"quoted\" \\ string\n"),
        T::Str("Ã©"),
        T::Bool(true),
        T::Bool(false),
        T::Null,
        T::Undefined(false),
        T::Undefined(true),
    ] {
        oracle(&t);
    }
}

#[test]
fn every_binary_operator_prints_as_the_legacy_printer_prints_it() {
    use BinOp::*;
    for op in [
        Or, And, EqEqEq, NotEqEq, Lt, Le, Gt, Ge, FloatLt, FloatLe, FloatGt, FloatGe, Bor, Bxor,
        Band, Lsl, Lsr, Asr, Plus, Minus, Mul, Div, Mod, Pow, InstanceOf,
    ] {
        oracle(&bin(op, n("a"), n("b")));
        // Precedence on both sides is oxc's; the legacy text must agree.
        oracle(&bin(op, bin(Plus, n("a"), n("b")), bin(Mul, n("c"), n("d"))));
        oracle(&bin(Mul, bin(op, n("a"), n("b")), n("c")));
    }
    oracle(&bin(Eq, n("a"), n("b")));
    oracle(&bin(Eq, dot(n("a"), "f"), T::Int(1)));
    oracle(&bin(Eq, T::Index(Box::new(n("a")), Box::new(T::Int(0))), n("b")));
}

#[test]
fn the_strict_flag_of_a_division_follows_its_right_operand() {
    use BinOp::*;
    for op in [Div, Mod, Pow] {
        for right in [T::Int(0), T::Int(2), T::Float("0."), T::Float("2.5"), n("y")] {
            oracle(&bin(op, n("x"), right));
        }
    }
}

#[test]
fn zero_minus_a_value_prints_as_a_negation() {
    oracle(&bin(BinOp::Minus, T::Int(0), n("x")));
    oracle(&bin(BinOp::Minus, T::Float("0."), n("x")));
    oracle(&bin(BinOp::Minus, T::Int(0), bin(BinOp::Plus, n("x"), n("y"))));
    oracle(&bin(BinOp::Minus, T::Int(1), n("x")));
    oracle(&bin(BinOp::Minus, n("x"), T::Int(0)));
}

#[test]
fn the_two_strict_nullish_tests_of_one_name_print_as_one_loose_test() {
    let test = |name, null_first: bool| {
        let (a, b) = if null_first { (T::Null, T::Undefined(false)) } else { (T::Undefined(false), T::Null) };
        bin(BinOp::Or, bin(BinOp::EqEqEq, n(name), a), bin(BinOp::EqEqEq, n(name), b))
    };
    oracle(&test("x", true));
    oracle(&test("x", false));
    // Not the shape: an `&&`, a `!==`, a test against a number.
    oracle(&bin(
        BinOp::And,
        bin(BinOp::EqEqEq, n("x"), T::Null),
        bin(BinOp::EqEqEq, n("x"), T::Undefined(false)),
    ));
    oracle(&bin(
        BinOp::Or,
        bin(BinOp::NotEqEq, n("x"), T::Null),
        bin(BinOp::EqEqEq, n("x"), T::Undefined(false)),
    ));
    oracle(&bin(
        BinOp::Or,
        bin(BinOp::EqEqEq, n("x"), T::Null),
        bin(BinOp::EqEqEq, n("x"), T::Int(0)),
    ));
}

#[test]
fn two_nullish_tests_of_different_targets_have_no_rule() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let t = bin(
        BinOp::Or,
        bin(BinOp::EqEqEq, n("x"), T::Null),
        bin(BinOp::EqEqEq, n("y"), T::Undefined(false)),
    );
    let T::Bin(op, l, r) = &t else { unreachable!() };
    let (l, r) = (built(l, &mut b), built(r, &mut b));
    // The emitter's rule today (`walk::nullish_target`): the whole unit falls
    // back. The reason must stay the same string.
    assert_eq!(b.bin(*op, l, r).err(), Some(Unsupported("nullish comparison target equality")));
}

#[test]
fn unary_and_conditional_forms_print_as_the_legacy_printer_prints_them() {
    let x = || Box::new(n("x"));
    for t in [
        T::Not(x()),
        T::Not(Box::new(T::Not(x()))),
        T::Not(Box::new(bin(BinOp::And, n("a"), n("b")))),
        T::Bnot(x()),
        T::Typeof(x()),
        T::Typeof(Box::new(call(n("f"), vec![]))),
        T::IsNullish(x()),
        T::IsNullish(Box::new(bin(BinOp::Plus, n("a"), n("b")))),
        T::In(Box::new(T::Str("k")), x()),
        T::StrAppend(Box::new(T::Str("a")), x()),
        T::StrAppend(Box::new(T::StrAppend(x(), Box::new(T::Str("b")))), Box::new(T::Str("c"))),
        T::StrAppend(x(), Box::new(T::StrAppend(Box::new(T::Str("b")), Box::new(T::Str("c"))))),
        T::Cond(x(), Box::new(T::Int(1)), Box::new(T::Int(2))),
        T::Cond(
            Box::new(T::Cond(x(), Box::new(n("a")), Box::new(n("b")))),
            Box::new(T::Cond(x(), Box::new(n("c")), Box::new(n("d")))),
            Box::new(T::Cond(x(), Box::new(n("e")), Box::new(n("f")))),
        ),
        T::Cond(Box::new(bin(BinOp::Eq, n("a"), n("b"))), Box::new(T::Int(1)), Box::new(T::Int(2))),
        T::Seq(Box::new(call(n("f"), vec![])), x()),
        call(n("f"), vec![T::Seq(Box::new(n("a")), Box::new(n("b")))]),
    ] {
        oracle(&t);
    }
}

#[test]
fn members_calls_and_constructions_print_as_the_legacy_printer_prints_them() {
    let x = || Box::new(n("x"));
    for t in [
        dot(n("x"), "field"),
        dot(n("x"), "not-an-identifier"),
        dot(n("x"), "0"),
        dot(n("x"), "\\\"exotic\""),
        dot(n("x"), "$ok_1"),
        dot(dot(n("x"), "a"), "b"),
        dot(call(n("f"), vec![]), "a"),
        dot(T::Int(1), "a"),
        T::Dot(x(), "f", Some(0)),
        T::Length(x()),
        T::Length(Box::new(T::Str("abc"))),
        T::Index(x(), Box::new(T::Int(0))),
        T::Index(x(), Box::new(bin(BinOp::Plus, n("i"), T::Int(1)))),
        call(n("f"), vec![]),
        call(n("f"), vec![T::Undefined(true)]),
        call(n("f"), vec![T::Undefined(false)]),
        call(n("f"), vec![T::Undefined(true), T::Undefined(true)]),
        call(n("f"), vec![n("a"), T::Int(1), T::Str("s")]),
        call(dot(n("o"), "m"), vec![n("a")]),
        call(call(n("f"), vec![n("a")]), vec![n("b")]),
        // B:164: pure only as `Array.isArray(x)` on the JavaScript identifier.
        call(dot(T::Js("Array"), "isArray"), vec![n("a")]),
        call(dot(T::Js("Array"), "isArray"), vec![call(n("f"), vec![])]),
        call(dot(T::Js("Array"), "isArray"), vec![n("a"), n("b")]),
        call(T::Dot(Box::new(T::Js("Array")), "isArray", Some(0)), vec![n("a")]),
        call(dot(n("Array"), "isArray"), vec![n("a")]),
        call(dot(T::Js("Other"), "isArray"), vec![n("a")]),
        T::New(Box::new(n("C")), vec![]),
        T::New(Box::new(n("C")), vec![n("a"), n("b")]),
        T::New(Box::new(dot(n("M"), "C")), vec![n("a")]),
    ] {
        oracle(&t);
    }
}

#[test]
fn a_reference_carries_the_index_of_its_variable() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let plain = b.reference(7, 0);
    let assigned = b.reference(8, var::ASSIGNED);
    let global = b.reference(9, var::GLOBAL);
    let Expression::Identifier(node) = &plain.expr else { panic!("an identifier") };
    assert_eq!(node.reference_id.get().map(|id| id.index()), Some(7));
    assert_eq!((plain.row.kind, plain.row.payload), (Kind::Var, 7));
    // A:28 and X:60 on a variable (`bir::j::facts::{delay_safe, external_duplicable}`).
    let facts = |j: &J<'_>| (j.row.has(flag::DELAY_SAFE), j.row.has(flag::DUPLICABLE));
    assert_eq!(facts(&plain), (true, true));
    assert_eq!(facts(&assigned), (false, true));
    assert_eq!(facts(&global), (false, false));
    for j in [&plain, &assigned, &global] {
        assert!(j.row.has(flag::PURE | flag::STRICT | flag::SUBEXPR));
        assert_eq!(b.row(&j.expr), j.row);
    }
    // The nullish form compares variables by index.
    fn test<'a>(b: &mut Builder<'a>, v: u32, null: bool) -> J<'a> {
        let (x, y) = (b.reference(v, 0), if null { b.null() } else { b.undefined(false) });
        b.bin(BinOp::EqEqEq, x, y).unwrap()
    }
    let (l, r) = (test(&mut b, 3, true), test(&mut b, 3, false));
    let same = b.bin(BinOp::Or, l, r).unwrap();
    assert!(matches!(&same.expr, Expression::BinaryExpression(e) if e.operator == BinaryOperator::Equality));
    let (l, r) = (test(&mut b, 3, true), test(&mut b, 4, false));
    assert!(b.bin(BinOp::Or, l, r).is_err());
}

#[test]
fn the_facts_of_a_node_are_computed_from_the_rows_of_its_operands() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let has = |b: &mut Builder<'_>, t: &T, f: u16| built(t, b).row.has(f);
    // A:28 delay_safe: no property read, no call, no assignment.
    assert!(has(&mut b, &bin(BinOp::Plus, T::Int(1), T::Int(2)), flag::DELAY_SAFE));
    assert!(has(&mut b, &T::Not(Box::new(T::Bool(true))), flag::DELAY_SAFE));
    assert!(!has(&mut b, &dot(n("x"), "f"), flag::DELAY_SAFE));
    assert!(!has(&mut b, &bin(BinOp::Plus, call(n("f"), vec![]), T::Int(2)), flag::DELAY_SAFE));
    // E:146 is_pure_subexpression: an index of two, a sequence of two.
    assert!(has(&mut b, &T::Index(Box::new(n("a")), Box::new(T::Int(0))), flag::SUBEXPR));
    assert!(!has(&mut b, &T::Index(Box::new(n("a")), Box::new(call(n("f"), vec![]))), flag::SUBEXPR));
    assert!(!has(&mut b, &bin(BinOp::Plus, T::Int(1), T::Int(2)), flag::SUBEXPR));
    // X:60 duplicable: a field with a known position of a duplicable object.
    assert!(!has(&mut b, &dot(T::Bool(true), "f"), flag::DUPLICABLE));
    assert!(has(&mut b, &T::Dot(Box::new(T::Bool(true)), "f", Some(0)), flag::DUPLICABLE));
    assert!(has(
        &mut b,
        &T::Cond(Box::new(T::Bool(true)), Box::new(T::Int(1)), Box::new(T::Str("s"))),
        flag::DUPLICABLE
    ));
    // The kinds and what they carry.
    let j = built(&T::Dot(Box::new(n("x")), "f", Some(3)), &mut b);
    assert_eq!((j.row.kind, j.row.payload, j.row.aux), (Kind::Dot, 4, 0));
    let j = built(&bin(BinOp::Lsr, n("x"), T::Int(0)), &mut b);
    assert_eq!((j.row.kind, j.row.aux), (Kind::Bin, BinOp::Lsr as u8));
    assert_eq!(built(&T::Int(-5), &mut b).row.int(), Some(-5));
    assert_eq!(built(&T::Float("5."), &mut b).row.int(), None);
    assert_eq!(built(&T::Undefined(true), &mut b).row.aux, 1);
    assert_eq!(built(&T::Length(Box::new(n("x"))), &mut b).row.kind, Kind::Length);
    assert_eq!(built(&T::IsNullish(Box::new(n("x"))), &mut b).row.kind, Kind::IsNullish);
    assert_eq!(built(&T::StrAppend(Box::new(n("x")), Box::new(n("y"))), &mut b).row.kind, Kind::StrAppend);
}

#[test]
fn a_chain_or_a_sequence_that_is_not_in_print_form_is_marked_for_the_seal() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let seal = |b: &mut Builder<'_>, t: &T| built(t, b).row.has(flag::SEAL);
    for op in [BinOp::And, BinOp::Or, BinOp::Bor] {
        // Left-nested is the print form; right-nested is what the rules build.
        assert!(!seal(&mut b, &bin(op, bin(op, n("a"), n("b")), n("c"))), "{op:?}");
        assert!(seal(&mut b, &bin(op, n("a"), bin(op, n("b"), n("c")))), "{op:?}");
        // The mark is of the subtree: a parent of another kind keeps it.
        assert!(seal(&mut b, &T::Not(Box::new(bin(op, n("a"), bin(op, n("b"), n("c")))))), "{op:?}");
        assert!(seal(&mut b, &call(n("f"), vec![bin(op, n("a"), bin(op, n("b"), n("c")))])), "{op:?}");
    }
    assert!(!seal(&mut b, &bin(BinOp::And, n("a"), bin(BinOp::Or, n("b"), n("c")))));
    assert!(!seal(&mut b, &bin(BinOp::Plus, n("a"), bin(BinOp::Plus, n("b"), n("c")))));
    assert!(!seal(&mut b, &T::Seq(Box::new(n("a")), Box::new(n("b")))));
    assert!(seal(&mut b, &T::Seq(Box::new(n("a")), Box::new(T::Seq(Box::new(n("b")), Box::new(n("c")))))));
    assert!(seal(&mut b, &T::Seq(Box::new(T::Seq(Box::new(n("a")), Box::new(n("b")))), Box::new(n("c")))));
}

/// Builds `width` calls `f(a.b, 1, "s")` and one call of all of them, and
/// returns the steps and the nodes.
fn wide<'a>(b: &mut Builder<'a>, width: usize) -> (u64, usize) {
    let (steps, nodes) = (b.steps, b.nodes());
    let outer = b.named("g", false);
    let all = b.mark();
    for _ in 0..width {
        let f = b.named("f", false);
        let mark = b.mark();
        let a = b.named("a", false);
        let member = b.dot(a, "b", None, false);
        b.push(member);
        let one = b.int(1);
        b.push(one);
        let s = b.string("s", 0);
        b.push(s);
        let call = b.call(f, mark, 0, false);
        b.push(call);
    }
    b.call(outer, all, 0, false);
    (b.steps - steps, b.nodes() - nodes)
}

/// A member chain `x.f.f...` of `depth` reads under `depth` negations.
fn deep<'a>(b: &mut Builder<'a>, depth: usize) -> (u64, usize) {
    let (steps, nodes) = (b.steps, b.nodes());
    let mut value = b.named("x", false);
    for _ in 0..depth {
        value = b.dot(value, "f", None, false);
    }
    for _ in 0..depth {
        value = b.not(value);
    }
    assert!(value.row.has(flag::PURE));
    (b.steps - steps, b.nodes() - nodes)
}

/// A string concatenation of `terms` terms, left-nested.
fn concatenation<'a>(b: &mut Builder<'a>, terms: usize) -> (u64, usize) {
    let (steps, nodes) = (b.steps, b.nodes());
    let mut value = b.string("s", 0);
    for _ in 1..terms {
        let next = b.named("x", false);
        value = b.str_append(value, next);
    }
    (b.steps - steps, b.nodes() - nodes)
}

#[test]
fn ten_thousand_nodes_cost_ten_times_a_thousand() {
    // Relations between two sizes, not constants: the builder states one
    // step per node and one per operand of a list.
    type Shape = for<'a> fn(&mut Builder<'a>, usize) -> (u64, usize);
    for (name, shape) in [
        ("wide", wide as Shape),
        ("deep", deep as Shape),
        ("concatenation", concatenation as Shape),
    ] {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let (small_steps, small_nodes) = shape(&mut b, 1_000);
        let (large_steps, large_nodes) = shape(&mut b, 10_000);
        // Exactly linear: the part that does not depend on the size is the
        // same in both.
        let per_unit = (large_steps - small_steps) / 9_000;
        assert_eq!(large_steps - small_steps, per_unit * 9_000, "{name}: steps");
        assert_eq!((large_nodes - small_nodes) % 9_000, 0, "{name}: nodes");
        // A step is a node or an operand of a list: never more than two
        // steps a node.
        assert!(large_steps <= 2 * large_nodes as u64, "{name}: {large_steps} steps, {large_nodes} nodes");
        assert!(large_steps >= large_nodes as u64, "{name}");
    }
}

#[test]
fn a_warm_builder_allocates_nothing_outside_the_arena() {
    // Warm: one arena chunk that holds the unit (a reset arena keeps its
    // largest chunk), and the table and the operand stack at the capacity a
    // first unit of the same shape needed.
    let allocator = Allocator::with_capacity(64 << 20);
    let capacity = {
        let first = Allocator::default();
        let mut b = Builder::new(&first);
        wide(&mut b, 10_000);
        deep(&mut b, 10_000);
        (b.nodes(), 10_004)
    };
    let mut b = Builder::new(&allocator);
    b.reserve(capacity.0, capacity.1);
    let allocations = allocation_counter::measure(|| {
        wide(&mut b, 10_000);
        deep(&mut b, 10_000);
    });
    assert_eq!(allocations.count_total, 0, "{allocations:?}");
    assert_eq!(b.nodes(), capacity.0);
}

#[test]
fn a_warm_builder_builds_float_literals_without_allocating() {
    // Warm: the arena chunk, the table at the capacity of the unit, and the
    // builder's float text grown by one literal of the longest text.
    let texts = ["1.5", "0.25", "1_000.125", "3.", "1e21", "-0.5", "007.75", "0."];
    let literals: Vec<Number> =
        (0..10_000).map(|i| Number::Float(FloatLit { f: texts[i % texts.len()].into() })).collect();
    let allocator = Allocator::with_capacity(64 << 20);
    let mut b = Builder::new(&allocator);
    b.reserve(10_001, 0);
    b.number(&Number::Float(FloatLit { f: "1_000.125".into() })).unwrap();
    let allocations = allocation_counter::measure(|| {
        for literal in &literals {
            b.number(literal).unwrap();
        }
    });
    assert_eq!(allocations.count_total, 0, "{allocations:?}");
    assert_eq!(b.nodes(), 10_001);
}

#[test]
fn clearing_the_builder_keeps_its_capacity() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    wide(&mut b, 1_000);
    let nodes = b.nodes();
    b.clear();
    assert_eq!((b.nodes(), b.steps), (0, 0));
    let allocations = allocation_counter::measure(|| b.reserve(nodes, 1_000));
    assert_eq!(allocations.count_total, 0);
}

/// T6b: statements and statement lists.
pub(crate) mod statements {
    use super::*;
    use crate::js_ir::arena::{JsDepsProgram, JsProgram, Stmt, StmtKind, VarDecl};
    use crate::js_ir::op::IdentInfo;
    use crate::js_ir::ModulePathResolver;
    use crate::lambda::lam_compat::LetKind;

    /// A statement, described once. Only shapes the printer writes as the
    /// lowering builds them: the forms that the seal decides (a block's
    /// braces, a dropped `else`, an omitted declaration) are not T6b's.
    #[derive(Clone)]
    enum St {
        Exp(T),
        Return(T),
        Throw(T),
        /// A variable by index; its name is `v<index>`.
        Declare(u32, Option<T>),
        If(T, Vec<St>, Vec<St>),
        While(T, Vec<St>),
        Break,
        Continue,
        Debugger,
    }

    fn variable(index: u32) -> Ident {
        Ident::new(format!("v{index}").as_str(), 0, IdentFlags::NONE)
    }

    fn legacy_statement(s: &St, a: &mut JsArena) -> Stmt {
        let kind = match s {
            St::Exp(e) => StmtKind::Exp(legacy(e, a)),
            St::Return(e) => StmtKind::Return(legacy(e, a)),
            St::Throw(e) => StmtKind::Throw(legacy(e, a)),
            St::Declare(index, value) => {
                let value = value.as_ref().map(|value| legacy(value, a));
                StmtKind::Variable(a.var_id(VarDecl {
                    ident: variable(*index),
                    value,
                    property: LetKind::Strict,
                    ident_info: IdentInfo::default(),
                }))
            }
            St::If(c, t, e) => {
                let c = legacy(c, a);
                let (t, e) = (legacy_list(t, a), legacy_list(e, a));
                StmtKind::If(c, a.stmt_list(&t), a.stmt_list(&e))
            }
            St::While(c, body) => {
                let c = legacy(c, a);
                let body = legacy_list(body, a);
                StmtKind::While(None, c, a.stmt_list(&body))
            }
            St::Break => StmtKind::Break(None),
            St::Continue => StmtKind::Continue(None),
            St::Debugger => StmtKind::Debugger,
        };
        a.stmt(kind)
    }

    fn legacy_list(list: &[St], a: &mut JsArena) -> Vec<Stmt> {
        list.iter().map(|s| legacy_statement(s, a)).collect()
    }

    fn built_statement<'a>(s: &St, b: &mut Builder<'a>) -> S<'a> {
        match s {
            St::Exp(e) => {
                let e = built(e, b);
                b.exp(e)
            }
            St::Return(e) => {
                let e = built(e, b);
                b.return_(e)
            }
            St::Throw(e) => {
                let e = built(e, b);
                b.throw(e)
            }
            St::Declare(index, value) => {
                let value = value.as_ref().map(|value| built(value, b));
                b.declare(*index, LetKind::Strict as u8, value)
            }
            St::If(c, t, e) => {
                let c = built(c, b);
                let (t, e) = (built_list(t, b), built_list(e, b));
                b.if_(c, t, e)
            }
            St::While(c, body) => {
                let c = built(c, b);
                let body = built_list(body, b);
                b.while_(None, c, body)
            }
            St::Break => b.break_(None),
            St::Continue => b.continue_(None),
            St::Debugger => b.debugger(),
        }
    }

    fn built_list<'a>(list: &[St], b: &mut Builder<'a>) -> List {
        let mark = b.stage_mark();
        for s in list {
            let s = built_statement(s, b);
            b.stage(s);
        }
        b.list(mark)
    }

    /// The name table `oxc_codegen` reads: symbol `i` is named `v<i>`, and
    /// reference `i` resolves to symbol `i`. This is the mechanism of
    /// "T6 design" (d), built by hand here; the program slice builds it
    /// from the replay's names.
    fn names(variables: u32) -> oxc_semantic::Scoping {
        use oxc_syntax::{node::NodeId, reference::{Reference, ReferenceFlags}, scope::ScopeFlags, symbol::SymbolFlags};
        let mut scoping = oxc_semantic::Scoping::default();
        let scope = scoping.add_scope(None, NodeId::DUMMY, ScopeFlags::Top);
        for index in 0..variables {
            let name = format!("v{index}");
            let symbol = scoping.create_symbol(
                SPAN,
                oxc_ast::ast::Ident::from(name.as_str()),
                SymbolFlags::empty(),
                scope,
                NodeId::DUMMY,
            );
            let reference = scoping.create_reference(Reference::new_with_symbol_id(
                NodeId::DUMMY,
                symbol,
                scope,
                ReferenceFlags::Read,
            ));
            assert_eq!((symbol.index(), reference.index()), (index as usize, index as usize));
        }
        scoping
    }

    pub(crate) fn print_program<'a>(b: &Builder<'a>, body: ArenaVec<'a, Statement<'a>>, variables: u32) -> String {
        use super::super::super::build::Allocate;
        let ast = &b.ast;
        let program =
            Program::new(SPAN, oxc_span::SourceType::mjs(), "", ast.vec(), None, ast.vec(), body, ast);
        oxc_codegen::Codegen::new()
            .with_options(super::super::super::program::codegen_options())
            .with_scoping(Some(names(variables)))
            .build(&program)
            .code
    }

    /// The legacy program's statements (without the directive and the
    /// trailer comment of the file), reformatted once.
    fn legacy_text(list: &[St]) -> String {
        let mut a = JsArena::default();
        let block = legacy_list(list, &mut a);
        let p = JsDepsProgram {
            program: JsProgram::new_in(block, vec![], a),
            modules: vec![],
            side_effect: None,
        };
        let resolver = ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
        let text = crate::js_ir::program_printer::print_deps_program_with_directives_and_options(
            &p,
            Some(&resolver),
            &[],
            false,
            false,
            false,
        );
        // The file's frame is the program slice's: compare the statements.
        let body = text.strip_suffix("/* No side effect */\n").expect("the trailer");
        let body = body.strip_prefix("'use strict';\n").expect("the CommonJS directive");
        reformat(body, mode()).unwrap()
    }

    fn oracle(list: &[St], variables: u32) {
        let expected = legacy_text(list);
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let built = built_list(list, &mut b);
        let body = b.statements_of(built);
        let actual = print_program(&b, body, variables);
        assert_eq!(expected, actual);
        assert_eq!(reformat(&actual, mode()).unwrap(), actual, "a fixed point");
    }

    fn f(name: &'static str) -> St {
        St::Exp(call(n(name), vec![]))
    }

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<S<'_>>(), 24);
        assert_eq!(std::mem::size_of::<Option<S<'_>>>(), 24);
        assert_eq!(std::mem::size_of::<List>(), 8);
        assert_eq!(std::mem::size_of::<Statement<'_>>(), 16);
    }

    #[test]
    fn plain_statements_print_as_the_legacy_printer_prints_them() {
        oracle(&[f("a"), f("b")], 0);
        oracle(&[St::Exp(bin(BinOp::Eq, dot(n("o"), "f"), T::Int(1)))], 0);
        oracle(&[St::Throw(n("e"))], 0);
        oracle(&[St::Debugger], 0);
        oracle(&[St::Declare(0, Some(T::Int(1))), St::Declare(1, Some(call(n("f"), vec![])))], 2);
        oracle(&[St::If(n("c"), vec![f("a")], vec![f("b")])], 0);
        oracle(&[St::If(n("c"), vec![f("a"), f("b")], vec![St::Throw(n("e"))])], 0);
        oracle(&[St::If(n("c"), vec![St::If(n("d"), vec![f("a")], vec![f("b")])], vec![f("e")])], 0);
    }

    #[test]
    fn a_reference_and_a_binder_print_the_name_of_their_variable() {
        // The declaration's binder carries the symbol and a use carries the
        // reference of the same index: both print the table's name.
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let mark = b.stage_mark();
        let one = b.int(1);
        let declaration = b.declare(1, LetKind::Strict as u8, Some(one));
        assert_eq!((declaration.row.kind, declaration.row.payload), (Kind::Declare, 1));
        assert_eq!(declaration.row.aux, LetKind::Strict as u8);
        b.stage(declaration);
        let callee = b.named("f", false);
        let arguments = b.mark();
        let use_ = b.reference(1, 0);
        b.push(use_);
        let call = b.call(callee, arguments, 0, false);
        let statement = b.exp(call);
        b.stage(statement);
        let list = b.list(mark);
        let body = b.statements_of(list);
        assert_eq!(print_program(&b, body, 2), "let v1 = 1;\nf(v1);\n");
    }

    #[test]
    fn a_statement_is_written_in_the_form_the_rules_read() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        // A `return` keeps its value, `undefined` too.
        let unit = b.undefined(true);
        let statement = b.return_(unit);
        assert!(matches!(&statement.stmt, Statement::ReturnStatement(r) if r.argument.is_some()));
        // An `if` keeps both blocks, the empty one too.
        let test = b.named("c", false);
        let then = built_list(&[f("a")], &mut b);
        let statement = b.if_(test, then, List::EMPTY);
        let Statement::IfStatement(node) = &statement.stmt else { panic!("an if") };
        assert!(matches!(&node.alternate, Some(Statement::BlockStatement(block)) if block.body.is_empty()));
        assert!(matches!(&node.consequent, Statement::BlockStatement(block) if block.body.len() == 1));
        // A declaration keeps its value, `undefined` too.
        let unit = b.undefined(false);
        let statement = b.declare(0, LetKind::Variable as u8, Some(unit));
        let Statement::VariableDeclaration(node) = &statement.stmt else { panic!("a declaration") };
        assert!(node.declarations[0].init.is_some());
        assert_eq!(statement.row.aux, LetKind::Variable as u8);
        // The row of a statement is in the table.
        assert_eq!(b.statement_row(&statement.stmt), statement.row);
        // A block statement keeps its braces and its statements.
        let list = built_list(&[f("a"), f("b")], &mut b);
        let statement = b.block(list);
        assert_eq!(statement.row.kind, Kind::Block);
        assert!(matches!(&statement.stmt, Statement::BlockStatement(block) if block.body.len() == 2));
        // A loop is one statement: the `;` the legacy printer writes after
        // a `while` is the seal's (observed: `while (c) {...}\n;`).
        let test = b.named("c", false);
        let body = built_list(&[f("a"), St::Break, St::Continue], &mut b);
        let statement = b.while_(None, test, body);
        let Statement::WhileStatement(node) = &statement.stmt else { panic!("a while") };
        let Statement::BlockStatement(block) = &node.body else { panic!("a block") };
        assert_eq!(block.body.len(), 3);
        assert_eq!(b.statement_row(&block.body[1]).kind, Kind::Break);
        assert_eq!(b.statement_row(&block.body[2]).kind, Kind::Continue);
        let test = b.named("c", false);
        let mut statement = b.while_(Some(5), test, List::EMPTY);
        assert_eq!(statement.row.kind, Kind::While);
        let name = |id| if id == 5 { "loop" } else { "another" };
        b.write_label(&mut statement.stmt, name);
        let Statement::LabeledStatement(node) = &statement.stmt else { panic!("a label") };
        assert_eq!(node.label.name, "loop");
        let mut exit = b.break_(Some(5));
        b.write_label(&mut exit.stmt, name);
        assert!(matches!(&exit.stmt, Statement::BreakStatement(node) if node.label.as_ref().is_some_and(|l| l.name == "loop")));
        let mut next = b.continue_(Some(5));
        b.write_label(&mut next.stmt, name);
        assert!(matches!(&next.stmt, Statement::ContinueStatement(node) if node.label.as_ref().is_some_and(|l| l.name == "loop")));
        assert_eq!(b.debugger().row.kind, Kind::Debugger);
    }

    #[test]
    fn a_list_in_flight_is_read_and_taken_by_position() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let list = built_list(&[f("a"), St::Declare(3, None), St::Return(n("x"))], &mut b);
        assert_eq!(list.len(), 3);
        assert!(!list.is_empty() && List::EMPTY.is_empty());
        assert_eq!(b.last_row(list).map(|row| row.kind), Some(Kind::Return));
        assert_eq!(b.last_row(List::EMPTY), None);
        assert_eq!(b.row_at(list, 1).kind, Kind::Declare);
        assert_eq!(b.row_at(list, 1).payload, 3);
        assert_eq!(b.statement_at(list, 0).row.kind, Kind::Exp);
        // Lists nest: a list built while another is being staged is its own run.
        let mark = b.stage_mark();
        let first = built_statement(&f("p"), &mut b);
        b.stage(first);
        let inner = built_list(&[f("q"), f("r")], &mut b);
        let test = b.named("c", false);
        let nested = b.if_(test, inner, List::EMPTY);
        b.stage(nested);
        let outer = b.list(mark);
        assert_eq!(outer.len(), 2);
        assert_eq!(b.row_at(outer, 1).kind, Kind::If);
        // A statement is taken once; the others stay.
        let taken = b.take(list, 2);
        assert_eq!(taken.row.kind, Kind::Return);
        assert_eq!(b.row_at(list, 0).kind, Kind::Exp);
        let again = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| b.row_at(list, 2)));
        assert!(again.is_err(), "a taken statement is not read again");
    }

    /// What the close of a list reads (`bir::lower::close::decide`), on
    /// the builder: each statement of a list in flight where it is, last
    /// first. A declaration gives its variable and its kind from the row
    /// in the handle and the flags of its value from the value's row; a
    /// `return` gives its value. No read counts a step or takes a
    /// statement, at 1,000 and at 10,000 statements, and the list is then
    /// consumed whole in one step per statement.
    #[test]
    fn the_statements_of_a_list_in_flight_are_read_where_they_are() {
        let read = |statements: usize| {
            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            let mark = b.stage_mark();
            for variable in 1..statements as u32 {
                let value = b.reference(0, 0);
                let declaration = b.declare(variable, LetKind::Strict as u8, Some(value));
                b.stage(declaration);
            }
            let call = {
                let callee = b.named("f", false);
                let mark = b.mark();
                b.call(callee, mark, 0, false)
            };
            let last = b.return_(call);
            b.stage(last);
            let list = b.list(mark);
            let before = b.steps;
            let (mut declared, mut returned) = (0, 0);
            for index in (0..statements).rev() {
                let statement = b.statement_at(list, index);
                let value = statement.value().expect("a declaration with a value, or a return");
                match statement.row.kind {
                    Kind::Declare => {
                        assert_eq!(statement.row.payload as usize, index + 1);
                        assert_eq!(statement.row.aux, LetKind::Strict as u8);
                        assert!(b.row(value).has(flag::STRICT));
                        declared += 1;
                    }
                    Kind::Return => {
                        assert_eq!(index + 1, statements);
                        assert_eq!(b.row(value).kind, Kind::Call);
                        assert!(!b.row(value).has(flag::STRICT));
                        returned += 1;
                    }
                    kind => panic!("{kind:?}"),
                }
            }
            assert_eq!((declared, returned), (statements - 1, 1));
            assert_eq!(b.steps, before, "a read counts no step");
            // The list is whole: it is consumed as if it had not been read.
            assert_eq!(b.statements_of(list).len(), statements);
            b.steps - before
        };
        let (one, ten) = (read(1_000), read(10_000));
        assert_eq!((one, ten), (1_000, 10_000));
    }

    #[test]
    fn a_statement_reads_the_expression_it_evaluates_first() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let shapes = [
            (St::Exp(n("a")), true),
            (St::Return(n("a")), true),
            (St::Throw(n("a")), true),
            (St::Declare(1, Some(n("a"))), true),
            (St::Declare(1, None), false),
            (St::If(n("a"), vec![], vec![]), true),
            (St::While(n("a"), vec![]), true),
            (St::Break, false),
            (St::Continue, false),
            (St::Debugger, false),
        ];
        for (shape, has_value) in shapes {
            let statement = built_statement(&shape, &mut b);
            let value = statement.value();
            assert_eq!(value.is_some(), has_value, "{:?}", statement.row.kind);
            if let Some(value) = value {
                assert_eq!(b.row(value).kind, Kind::Named);
            }
        }
    }

    #[test]
    fn the_marks_of_a_statement_are_those_of_what_it_holds() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let chain = || bin(BinOp::And, n("a"), bin(BinOp::And, n("b"), n("c")));
        let marked = |b: &mut Builder<'_>, s: &St| built_statement(s, b).row.has(flag::SEAL);
        assert!(marked(&mut b, &St::Exp(chain())));
        assert!(marked(&mut b, &St::Return(chain())));
        assert!(marked(&mut b, &St::Throw(chain())));
        assert!(marked(&mut b, &St::Declare(0, Some(chain()))));
        assert!(marked(&mut b, &St::If(chain(), vec![], vec![])));
        assert!(marked(&mut b, &St::If(n("c"), vec![St::Exp(chain())], vec![])));
        assert!(marked(&mut b, &St::If(n("c"), vec![], vec![St::Exp(chain())])));
        assert!(marked(&mut b, &St::While(n("c"), vec![St::Exp(chain())])));
        assert!(marked(&mut b, &St::While(chain(), vec![])));
        assert!(!marked(&mut b, &St::If(n("c"), vec![f("a")], vec![f("b")])));
        assert!(!marked(&mut b, &St::Declare(0, None)));
        assert!(!marked(&mut b, &St::Break));
    }

    /// A list of `length` statements `f(v0);` under `depth` nested `if`s.
    fn tower<'a>(b: &mut Builder<'a>, length: usize, depth: usize) -> (u64, usize) {
        let (steps, nodes) = (b.steps, b.nodes());
        let mark = b.stage_mark();
        for _ in 0..length {
            let callee = b.named("f", false);
            let arguments = b.mark();
            let argument = b.reference(0, 0);
            b.push(argument);
            let call = b.call(callee, arguments, 0, false);
            let statement = b.exp(call);
            b.stage(statement);
        }
        let mut list = b.list(mark);
        for _ in 0..depth {
            let test = b.named("c", false);
            let statement = b.if_(test, list, List::EMPTY);
            let mark = b.stage_mark();
            b.stage(statement);
            list = b.list(mark);
        }
        let body = b.statements_of(list);
        assert_eq!(body.len(), if depth == 0 { length } else { 1 });
        (b.steps - steps, b.nodes() - nodes)
    }

    #[test]
    fn ten_thousand_statements_cost_ten_times_a_thousand() {
        // Relations between two sizes: a statement is staged once, moved
        // into its list once and into its parent once, however long the
        // list and however deep the nesting.
        for (name, long, deep) in [("a long list", true, false), ("a deep nest", false, true), ("both", true, true)] {
            let size = |n: usize| (if long { n } else { 1 }, if deep { n } else { 0 });
            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            let (small_length, small_depth) = size(1_000);
            let (large_length, large_depth) = size(10_000);
            let (small_steps, small_nodes) = tower(&mut b, small_length, small_depth);
            let (large_steps, large_nodes) = tower(&mut b, large_length, large_depth);
            let per_unit = (large_steps - small_steps) / 9_000;
            assert_eq!(large_steps - small_steps, per_unit * 9_000, "{name}: steps");
            assert_eq!((large_nodes - small_nodes) % 9_000, 0, "{name}: nodes");
            // A statement costs its node and at most three moves (staged,
            // into its list, into its parent); an expression node at most
            // two steps (T6a).
            assert!(large_steps <= 4 * large_nodes as u64, "{name}: {large_steps} steps, {large_nodes} nodes");
        }
    }

    #[test]
    fn a_warm_builder_builds_statements_without_allocating() {
        let allocator = Allocator::with_capacity(64 << 20);
        let (nodes, statements) = {
            let first = Allocator::default();
            let mut b = Builder::new(&first);
            tower(&mut b, 10_000, 0);
            tower(&mut b, 1, 10_000);
            (b.nodes(), 20_002)
        };
        let mut b = Builder::new(&allocator);
        b.reserve(nodes, 4);
        b.reserve_statements(statements, 10_000);
        let allocations = allocation_counter::measure(|| {
            tower(&mut b, 10_000, 0);
            tower(&mut b, 1, 10_000);
        });
        assert_eq!(allocations.count_total, 0, "{allocations:?}");
        // Clearing keeps the capacity.
        b.clear();
        let allocations = allocation_counter::measure(|| b.reserve_statements(statements, 10_000));
        assert_eq!(allocations.count_total, 0);
    }

    /// One statement as the text of a program that holds only it.
    fn text<'a>(b: &mut Builder<'a>, statement: S<'a>, variables: u32) -> String {
        let mark = b.stage_mark();
        b.stage(statement);
        let list = b.list(mark);
        let body = b.statements_of(list);
        print_program(b, body, variables)
    }

    /// `v0.a[0]["x-y"].a...`: `depth` reads over a reference, their names
    /// in turn an identifier, an index and a string key, every other one
    /// with a position.
    fn chain<'a>(b: &mut Builder<'a>, depth: usize) -> J<'a> {
        let mut value = b.reference(0, 0);
        for read in 0..depth {
            let name = ["a", "0", "x-y"][read % 3];
            value = b.dot(value, name, (read % 2 == 0).then_some(read as u32), read % 5 == 0);
        }
        value
    }

    /// The rows of a chain from its top to its leaf.
    fn chain_rows<'a>(b: &Builder<'a>, mut at: &Expression<'a>) -> Vec<Row> {
        let mut rows = Vec::new();
        loop {
            rows.push(b.row(at));
            at = match at {
                Expression::StaticMemberExpression(member) => &member.object,
                Expression::ComputedMemberExpression(member) => &member.object,
                _ => return rows,
            };
        }
    }

    /// THREE_TREES 11.4, "T6x-e and T6x-f", decision 2: the copy of a
    /// chain of member reads prints as the chain, has the rows the
    /// constructors give, reports one id a node in the order made, and
    /// costs one step a node at 1,000 and at 10,000 reads; a second copy
    /// of the same depth allocates nothing outside the arena.
    #[test]
    fn a_copy_of_a_member_chain_is_the_chain_built_again() {
        let mut counts = [0; 2];
        for (at, depth) in [1_000usize, 10_000].into_iter().enumerate() {
            let allocator = Allocator::with_capacity(64 << 20);
            let mut b = Builder::new(&allocator);
            b.reserve(4 * depth + 8, 0);
            let original = chain(&mut b, depth);
            let mut made = Vec::with_capacity(depth + 1);
            let before = (b.steps, b.nodes());
            let copy = b.copy_members(&original.expr, |id| made.push(id));
            counts[at] = b.steps - before.0;
            assert_eq!(b.nodes() - before.1, depth + 1);
            assert_eq!(made, (before.1 as u32 + 1..=b.nodes() as u32).collect::<Vec<_>>());
            assert_eq!(chain_rows(&b, &copy.expr), chain_rows(&b, &original.expr));
            assert_eq!(copy.row, original.row);
            let again = allocation_counter::measure(|| {
                b.copy_members(&original.expr, |_| {});
            });
            assert_eq!(again.count_total, 0, "{depth}: {again:?}");
            if depth == 1_000 {
                assert_eq!(printed(&b, copy.expr), printed(&b, original.expr));
            }
        }
        assert_eq!(counts, [1_001, 10_001]);
    }

    /// The value of a statement the caller holds is copied where it is:
    /// the reference `S::value` gives borrows the statement, not the
    /// builder (decision 4).
    #[test]
    fn the_value_of_a_statement_in_hand_is_copied_where_it_is() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let value = chain(&mut b, 4);
        let declaration = b.declare(1, LetKind::Strict as u8, Some(value));
        let copy = b.copy_members(declaration.value().expect("an initialiser"), |_| {});
        let second = b.declare(2, LetKind::Strict as u8, Some(copy));
        let (first, second) = (text(&mut b, declaration, 3), text(&mut b, second, 3));
        assert_eq!(first.replace("v1", "v2"), second);
        assert!(first.contains("v0.a[0][\"x-y\"].a"), "{first}");
    }

    /// Every leaf the builder makes is copied with its node and its row.
    #[test]
    fn a_copy_of_a_leaf_is_the_leaf_built_again() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let float = Number::Float(crate::js_ir::op::FloatLit { f: "1.5".into() });
        let leaves = [
            b.reference(3, 0),
            b.named("f", true),
            b.undefined(true),
            b.null(),
            b.boolean(true),
            b.string("text", 0),
            b.int(-7),
            b.number(&float).unwrap(),
        ];
        for leaf in leaves {
            let before = b.steps;
            let copy = b.copy_leaf(&leaf.expr);
            assert_eq!(b.steps, before + 1);
            assert_eq!(copy.row, leaf.row);
            assert_ne!(copy.expr.node_id(), leaf.expr.node_id());
            assert_eq!(printed(&b, copy.expr), printed(&b, leaf.expr));
        }
    }

    /// A block of `width` statements: `v0;` but for statement `width / 2`,
    /// `let v1 = v0;`.
    fn wide_block<'a>(b: &mut Builder<'a>, width: usize) -> S<'a> {
        let mark = b.stage_mark();
        for index in 0..width {
            let value = b.reference(0, 0);
            let statement = if index == width / 2 {
                b.declare(1, LetKind::Strict as u8, Some(value))
            } else {
                b.exp(value)
            };
            b.stage(statement);
        }
        let list = b.list(mark);
        b.block(list)
    }

    /// Decision 3: the statements of a block the caller holds are counted,
    /// read by their index where they are and lent to an edit, without a
    /// step, at 1,000 and at 10,000 statements.
    #[test]
    fn the_statements_of_a_block_in_hand_are_read_and_lent_where_they_are() {
        for width in [1_000usize, 10_000] {
            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            let mut block = wide_block(&mut b, width);
            let before = b.steps;
            assert_eq!(b.block_len(&block), width);
            for index in [0, width / 2, width - 1] {
                let statement = b.block_statement(&block, index);
                let row = b.statement_row(statement);
                let expected = if index == width / 2 { Kind::Declare } else { Kind::Exp };
                assert_eq!(row.kind, expected);
                let id = statement.node_id();
                let lent = b.block_statement_mut(&mut block, index);
                assert_eq!(lent.node_id(), id);
            }
            assert_eq!(b.steps, before, "a read and a lend count no step");
        }
    }

    /// Decision 3: a statement taken out of a block leaves a hole, the
    /// statements after it keep their indexes, and the take is one step.
    #[test]
    fn a_statement_taken_out_of_a_block_leaves_a_hole() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let mut block = wide_block(&mut b, 5);
        let ids: Vec<_> = (0..5).map(|index| b.block_statement(&block, index).node_id()).collect();
        let before = b.steps;
        let taken = b.take_from_block(&mut block, 2);
        assert_eq!(b.steps, before + 1);
        assert_eq!(taken.stmt.node_id(), ids[2]);
        assert_eq!(taken.row.kind, Kind::Declare);
        assert_eq!(b.block_len(&block), 5);
        for index in [0, 1, 3, 4] {
            assert_eq!(b.block_statement(&block, index).node_id(), ids[index]);
        }
        // The statement is the caller's: it goes into a list of its own.
        assert_eq!(text(&mut b, taken, 2), "let v1 = v0;\n");
    }

    #[test]
    #[should_panic(expected = "a statement taken out of its block")]
    fn a_hole_of_a_block_is_not_read() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let mut block = wide_block(&mut b, 3);
        b.take_from_block(&mut block, 1);
        b.block_statement(&block, 1);
    }

    #[test]
    #[should_panic(expected = "a statement taken out of its block")]
    fn a_hole_of_a_block_is_not_taken_again() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let mut block = wide_block(&mut b, 3);
        b.take_from_block(&mut block, 1);
        b.take_from_block(&mut block, 1);
    }

    /// `f(v0, .., v2, ..)`: `uses` references to variable 0 after `pad`
    /// references to variable 2, as an expression statement.
    fn wide_call<'a>(b: &mut Builder<'a>, pad: usize, uses: usize) -> S<'a> {
        let callee = b.named("f", false);
        let mark = b.mark();
        for index in 0..pad + uses {
            let value = b.reference(if index < pad { 2 } else { 0 }, 0);
            b.push(value);
        }
        let call = b.call(callee, mark, 0, false);
        b.exp(call)
    }

    /// Decision 6: the references to a variable in a statement the caller
    /// holds are replaced where they are, through every node the builder
    /// makes; the count is returned; the walk stops at the last one asked
    /// for and reads nothing when asked for none.
    #[test]
    fn the_references_to_a_variable_in_a_statement_are_replaced_where_they_are() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        // Each shape with references to `variable` where the uses are and
        // its number of uses: built with variable 0 and substituted, it
        // must print as the shape built with variable 1.
        fn shape<'a>(b: &mut Builder<'a>, which: usize, variable: u32) -> (S<'a>, u32) {
            let u = |b: &mut Builder<'a>| b.reference(variable, 0);
            let other = |b: &mut Builder<'a>| b.reference(2, 0);
            match which {
                0 => {
                    let callee = b.named("f", false);
                    let mark = b.mark();
                    let first = u(b);
                    b.push(first);
                    let (left, right) = (u(b), other(b));
                    let sum = b.bin(BinOp::Plus, left, right).unwrap();
                    b.push(sum);
                    let call = b.call(callee, mark, 0, false);
                    (b.exp(call), 2)
                }
                1 => {
                    let test = u(b);
                    let inner = u(b);
                    let then = b.not(inner);
                    let otherwise = other(b);
                    let value = b.cond(test, then, otherwise);
                    (b.return_(value), 2)
                }
                2 => {
                    let object = u(b);
                    let value = b.dot(object, "a", None, false);
                    (b.throw(value), 1)
                }
                3 => {
                    let first = u(b);
                    let (object, index) = (other(b), u(b));
                    let second = b.index(object, index);
                    let value = b.seq(first, second);
                    (b.declare(3, LetKind::Strict as u8, Some(value)), 2)
                }
                4 => {
                    let test = u(b);
                    let then = {
                        let mark = b.stage_mark();
                        let value = u(b);
                        let statement = b.exp(value);
                        b.stage(statement);
                        let statement = b.break_(None);
                        b.stage(statement);
                        b.list(mark)
                    };
                    let otherwise = {
                        let test = u(b);
                        let body = {
                            let mark = b.stage_mark();
                            let (left, right) = (u(b), u(b));
                            let value = b.bin(BinOp::And, left, right).unwrap();
                            let statement = b.exp(value);
                            b.stage(statement);
                            b.list(mark)
                        };
                        let inner = b.while_(Some(9), test, body);
                        let mark = b.stage_mark();
                        b.stage(inner);
                        let list = b.list(mark);
                        let block = b.block(list);
                        let mark = b.stage_mark();
                        b.stage(block);
                        b.list(mark)
                    };
                    (b.if_(test, then, otherwise), 5)
                }
                _ => {
                    let object = u(b);
                    let target = b.dot(object, "a", None, false);
                    let callee = u(b);
                    let mark = b.mark();
                    let argument = u(b);
                    b.push(argument);
                    let value = b.new_(callee, mark);
                    let assignment = b.bin(BinOp::Eq, target, value).unwrap();
                    (b.exp(assignment), 3)
                }
            }
        }
        for which in 0..6 {
            let (mut statement, uses) = shape(&mut b, which, 0);
            let id = statement.stmt.node_id();
            let replaced = b.substitute(&mut statement, 0, u32::MAX, |b| b.reference(1, 0));
            assert_eq!(replaced, uses, "shape {which}");
            assert_eq!(statement.stmt.node_id(), id);
            let after = text(&mut b, statement, 4);
            let (expected, _) = shape(&mut b, which, 1);
            assert_eq!(after, text(&mut b, expected, 4), "shape {which}");
            assert!(!after.contains("v0"), "{after}");
        }
        let mut statement = wide_call(&mut b, 0, 5);
        assert_eq!(b.substitute(&mut statement, 0, 2, |b| b.reference(1, 0)), 2);
        let before = b.steps;
        assert_eq!(b.substitute(&mut statement, 0, 0, |b| b.reference(1, 0)), 0);
        assert_eq!(b.steps, before);
        assert_eq!(text(&mut b, statement, 3).matches("v0").count(), 3);
    }

    /// The stated cost of a substitution: one step a node read, linear
    /// from 1,000 to 10,000 references, and a reference behind n other
    /// nodes costs n.
    #[test]
    fn a_substitution_reads_the_statement_up_to_the_last_reference() {
        let steps = |pad: usize, uses: usize| {
            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            // The walk reads the arguments from the last.
            let mut statement = wide_call(&mut b, pad, uses);
            let before = (b.steps, b.nodes());
            assert_eq!(b.substitute(&mut statement, 0, uses as u32, |b| b.reference(1, 0)) as usize, uses);
            // What `make` builds is counted by its constructor.
            b.steps - before.0 - (b.nodes() - before.1) as u64
        };
        let (one, ten) = (steps(0, 1_000), steps(0, 10_000));
        assert_eq!(ten - 2, 10 * (one - 2));
        assert_eq!(steps(10_000, 0), 0);
        // One reference in front of the padding is found at once; the
        // callee and the padding are not read.
        assert_eq!(steps(10_000, 1), steps(1_000, 1));
        // The padding behind a reference the walk is asked for is read.
        let behind = |pad: usize| {
            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            let callee = b.named("f", false);
            let mark = b.mark();
            let value = b.reference(0, 0);
            b.push(value);
            for _ in 0..pad {
                let value = b.reference(2, 0);
                b.push(value);
            }
            let call = b.call(callee, mark, 0, false);
            let mut statement = b.exp(call);
            let before = b.steps;
            assert_eq!(b.substitute(&mut statement, 0, 1, |b| b.reference(1, 0)), 1);
            b.steps - before
        };
        assert_eq!(behind(10_000) - behind(1_000), 9_000);
    }

    /// A substitution that is asked for fewer references than the
    /// statement holds stops at the last it was asked for: asked for 100,
    /// it reads the same with 1,000 and with 10,000 references, and each
    /// further reference asked for costs one step (what `make` builds is
    /// counted by its constructor and taken off). The references left are
    /// still there.
    #[test]
    fn a_substitution_that_stops_with_references_left_reads_no_further() {
        let steps = |uses: usize, asked: u32| {
            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            let mut statement = wide_call(&mut b, 3, uses);
            let before = (b.steps, b.nodes());
            assert_eq!(b.substitute(&mut statement, 0, asked, |b| b.reference(1, 0)), asked);
            let steps = b.steps - before.0 - (b.nodes() - before.1) as u64;
            // A second call finds exactly the references the first left.
            assert_eq!(b.substitute(&mut statement, 0, u32::MAX, |b| b.reference(1, 0)) as usize, uses - asked as usize);
            steps
        };
        assert_eq!(steps(10_000, 100), steps(1_000, 100));
        assert_eq!(steps(10_000, 1_000) - steps(10_000, 100), 900);
        assert_eq!(steps(10_000, 10_000) - steps(10_000, 1_000), 9_000);
    }

    /// Decision 7: the alias of a declaration is read through its id, and
    /// follows a substitution of its initialiser.
    #[test]
    fn the_variable_a_declaration_aliases_is_read_through_its_id() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let id = |s: &S<'_>| s.stmt.node_id().index() as u32;
        let value = b.reference(0, 0);
        let mut alias = b.declare(1, LetKind::Strict as u8, Some(value));
        let value = chain(&mut b, 1);
        let member = b.declare(2, LetKind::Strict as u8, Some(value));
        let bare = b.declare(3, LetKind::Strict as u8, None);
        let value = b.reference(0, 0);
        let statement = b.exp(value);
        let value = b.reference(2, 0);
        let mut late = b.declare(4, LetKind::Strict as u8, Some(value));
        assert_eq!(b.alias_at(id(&alias)), Some(0));
        assert_eq!(b.alias_at(id(&late)), Some(2));
        for other in [&member, &bare, &statement] {
            assert_eq!(b.alias_at(id(other)), None);
        }
        // The initialiser is replaced by another reference, then by a
        // literal: the fact follows.
        assert_eq!(b.substitute(&mut alias, 0, 1, |b| b.reference(5, 0)), 1);
        assert_eq!(b.alias_at(id(&alias)), Some(5));
        assert_eq!(b.substitute(&mut late, 2, 1, |b| b.int(1)), 1);
        assert_eq!(b.alias_at(id(&late)), None);
        assert_eq!(b.alias_at(id(&alias)), Some(5));
        b.clear();
        assert_eq!(b.alias_at(id(&alias)), None);
    }

    /// A leaf constructor leaves the operand stack alone: operands pushed
    /// before leaves are made are the arguments of the call, in order.
    /// (`Js::release` has no body on the builder until T6e.)
    #[test]
    fn a_leaf_leaves_the_operand_stack_alone() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let float = Number::Float(crate::js_ir::op::FloatLit { f: "1.5".into() });
        let callee = b.named("f", false);
        let mark = b.mark();
        let first = b.reference(0, 0);
        b.push(first);
        b.reference(1, 0);
        b.named("g", false);
        b.undefined(false);
        b.null();
        b.boolean(false);
        b.string("s", 0);
        b.int(1);
        b.number(&float).unwrap();
        let second = b.reference(2, 0);
        b.push(second);
        let call = b.call(callee, mark, 0, false);
        let statement = b.exp(call);
        assert_eq!(text(&mut b, statement, 3), "f(v0, v2);\n");
    }

    /// A `return` without a value evaluates nothing first. The builder
    /// writes none (`Builder::return_` takes a value); the seal does.
    #[test]
    fn a_return_without_a_value_reads_no_expression() {
        let allocator = Allocator::default();
        let b = Builder::new(&allocator);
        let stmt = Statement::new_return_statement(SPAN, None, &b.ast);
        let statement = S { stmt, row: Row { flags: 0, kind: Kind::Return, aux: 0, payload: 0 } };
        assert!(statement.value().is_none());
    }
}

/// The walks the naming log's close and the close of a list read an
/// expression with (THREE_TREES 11.4, "T6r: the naming replay behind the
/// interface", decision 5): the lowering's `Js::references` and
/// `JsStmt::return_calls` on the builder.
mod walks {
    use super::*;

    /// `callee()`.
    fn call_of<'a>(b: &mut Builder<'a>, callee: J<'a>) -> J<'a> {
        let mark = b.mark();
        b.call(callee, mark, 0, false)
    }

    /// `return value` as the one statement of a list in flight.
    fn returning<'a>(b: &mut Builder<'a>, value: J<'a>) -> List {
        let mark = b.stage_mark();
        let statement = b.return_(value);
        b.stage(statement);
        b.list(mark)
    }

    /// The calls `Builder::return_calls` gives for `value`, by variable,
    /// and the nodes it read.
    fn calls<'a>(b: &mut Builder<'a>, value: J<'a>, last: bool) -> (Vec<u32>, u32) {
        let list = returning(b, value);
        let mut found = Vec::new();
        let before = b.steps;
        let read = b.return_calls(list, 0, last, |variable, call| {
            assert_ne!(call, 0);
            found.push(variable)
        });
        assert_eq!(b.steps, before, "a reader counts no step");
        // The statement stays in its list.
        assert_eq!(b.row_at(list, 0).kind, Kind::Return);
        (found, read)
    }

    #[test]
    fn the_calls_a_return_ends_in_are_read_through_conditionals_and_sequences() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        // `return v1()`: a site only when the `return` ends its list.
        for (last, expected) in [(true, vec![1]), (false, vec![])] {
            let callee = b.reference(1, 0);
            let call = call_of(&mut b, callee);
            assert_eq!(calls(&mut b, call, last), (expected, 1));
        }
        // `return (v0, v1())`: the last operand, as its sequence.
        for (last, expected) in [(true, vec![1]), (false, vec![])] {
            let first = b.reference(0, 0);
            let callee = b.reference(1, 0);
            let second = call_of(&mut b, callee);
            let value = b.seq(first, second);
            assert_eq!(calls(&mut b, value, last), (expected, 2));
        }
        // `return v0() ? v1() : (v1(), v0())`: both branches whatever
        // `last` is, the then-branch first; the test is not read.
        for last in [true, false] {
            let test = b.reference(0, 0);
            let test = call_of(&mut b, test);
            let then = b.reference(1, 0);
            let then = call_of(&mut b, then);
            let first = b.reference(1, 0);
            let first = call_of(&mut b, first);
            let second = b.reference(0, 0);
            let second = call_of(&mut b, second);
            let otherwise = b.seq(first, second);
            let value = b.cond(test, then, otherwise);
            assert_eq!(calls(&mut b, value, last), (vec![1, 0], 4));
        }
        // A call of something that is no variable, and a value that is no
        // call, give nothing.
        let callee = b.named("f", false);
        let call = call_of(&mut b, callee);
        assert_eq!(calls(&mut b, call, true), (vec![], 1));
        let value = b.reference(0, 0);
        assert_eq!(calls(&mut b, value, true), (vec![], 1));
    }

    /// `v0 ? (v0 ? ... v1() ... : v0()) : v0()`, the conditionals nested
    /// `depth` deep in their then-branches.
    fn nested_conditionals<'a>(b: &mut Builder<'a>, depth: u32) -> J<'a> {
        let callee = b.reference(1, 0);
        let mut value = call_of(b, callee);
        for _ in 0..depth {
            let test = b.reference(0, 0);
            let callee = b.reference(0, 0);
            let otherwise = call_of(b, callee);
            value = b.cond(test, value, otherwise);
        }
        value
    }

    #[test]
    fn the_calls_of_a_return_cost_two_reads_a_conditional_at_any_depth() {
        let mut reads = Vec::new();
        for depth in [1_000, 10_000] {
            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            let value = nested_conditionals(&mut b, depth);
            let (found, read) = calls(&mut b, value, false);
            // Each conditional and its else-branch, and the innermost call.
            assert_eq!(read, 2 * depth + 1);
            assert_eq!(found.len() as u32, depth + 1);
            assert_eq!(found[0], 1, "the innermost then-branch is read first");
            reads.push(read);
            // A second walk of a value as deep allocates nothing: the
            // stack of references is taken from the builder's storage and
            // given back.
            let again = nested_conditionals(&mut b, depth);
            let list = returning(&mut b, again);
            let allocations = allocation_counter::measure(|| {
                b.return_calls(list, 0, false, |_, _| {});
            });
            assert_eq!(allocations.count_total, 0, "{allocations:?}");
        }
        assert_eq!(reads[1] - 1, 10 * (reads[0] - 1));
    }

    #[test]
    #[should_panic(expected = "not a return statement")]
    fn the_calls_of_a_statement_that_is_no_return_are_not_read() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let mark = b.stage_mark();
        let value = b.reference(0, 0);
        let statement = b.exp(value);
        b.stage(statement);
        let list = b.list(mark);
        b.return_calls(list, 0, true, |_, _| {});
    }

    #[test]
    fn the_references_below_an_expression_are_found() {
        assert_eq!(std::mem::size_of::<Reference>(), 12);
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        // `v1(v0, f.name, -1, v0 + v2)`.
        let callee = b.reference(1, 0);
        let mark = b.mark();
        let first = b.reference(0, 0);
        b.push(first);
        let object = b.named("f", false);
        let member = b.dot(object, "name", None, false);
        b.push(member);
        let negative = b.int(-1);
        b.push(negative);
        let (left, right) = (b.reference(0, 0), b.reference(2, 0));
        let sum = b.bin(BinOp::Plus, left, right).unwrap();
        b.push(sum);
        let call = b.call(callee, mark, 0, false);
        let mut found = Vec::new();
        let before = b.steps;
        let read = b.references(&call, |b, reference| {
            // The implementation is lent: a row is read by the id given.
            if let Reference::Var { variable, id } = reference {
                assert_eq!(b.rows[id as usize].payload, variable);
            }
            found.push(reference)
        });
        assert_eq!(b.steps, before, "a reader counts no step");
        let mut variables: Vec<u32> = found
            .iter()
            .filter_map(|reference| match reference {
                Reference::Var { variable, id } => {
                    assert_ne!(*id, 0);
                    Some(*variable)
                }
                _ => None,
            })
            .collect();
        variables.sort();
        assert_eq!(variables, [0, 0, 1, 2]);
        assert_eq!(found.iter().filter(|reference| matches!(reference, Reference::Named { .. })).count(), 1);
        // The call, its callee, `v0`, the member and its object, the
        // negative literal and the digit it is printed over, the sum and
        // its two operands.
        assert_eq!(read, 10);
        // The expression is the caller's still.
        assert_eq!(call.row.kind, Kind::Call);
    }

    /// `size` deep: `v0, (v0, (v0, ...))`; `size` wide: `v1(v0, ...)`.
    fn deep_and_wide<'a>(b: &mut Builder<'a>, size: u32) -> J<'a> {
        let mut deep = b.reference(0, 0);
        for _ in 0..size {
            let first = b.reference(0, 0);
            deep = b.seq(first, deep);
        }
        let callee = b.reference(1, 0);
        let mark = b.mark();
        for _ in 0..size {
            let value = b.reference(0, 0);
            b.push(value);
        }
        let wide = b.call(callee, mark, 0, false);
        b.seq(deep, wide)
    }

    #[test]
    fn the_references_of_an_expression_cost_one_read_a_node_at_any_depth_and_width() {
        let mut reads = Vec::new();
        for size in [1_000u32, 10_000] {
            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            let value = deep_and_wide(&mut b, size);
            let mut references = 0;
            let read = b.references(&value, |_, _| references += 1);
            assert_eq!(references, 2 * size + 2);
            // The sequences, their operands, the call, its callee and its
            // arguments.
            assert_eq!(read, 3 * size + 4);
            reads.push(read);
            let again = deep_and_wide(&mut b, size);
            let allocations = allocation_counter::measure(|| {
                b.references(&again, |_, _| {});
            });
            assert_eq!(allocations.count_total, 0, "{allocations:?}");
        }
        assert_eq!(reads[1] - 4, 10 * (reads[0] - 4));
    }
}

/// What the naming replay reads of a statement and takes out of it
/// (THREE_TREES 11.4, "T6r: the naming replay behind the interface", slice
/// T6r-c).
pub(crate) mod replay {
    use super::*;
    use crate::emit::builder_program::Bound;
    use crate::js_ir::ForDirection;
    use crate::lambda::lam_compat::LetKind;

    /// The bound of a range loop: `end`, counted up to, under variable 90.
    pub(crate) fn up_to(end: J<'_>) -> Bound<'_> {
        Bound { end, direction: ForDirection::Upto, finish: 90 }
    }

    #[test]
    fn the_binder_of_a_statement_is_the_variable_in_its_row() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        // The one binding statement the builder constructs.
        let one = b.int(1);
        let declaration = b.declare(4, 0, Some(one));
        let bare = b.declare(5, 0, None);
        let steps = b.steps;
        assert_eq!(b.binder(&declaration), Some(4));
        assert_eq!(b.binder(&bare), Some(5));
        let value = b.reference(1, 0);
        let rest = b.rest(7, 0, [("a", Some(6))].into_iter(), value);
        let (init, end) = (b.int(0), b.int(9));
        let range = b.for_range(Some(3), 7, Some(init), up_to(end), List::EMPTY);
        let end = b.int(9);
        let bare_range = b.for_range(None, 7, None, up_to(end), List::EMPTY);
        let iterable = b.reference(1, 0);
        let each = b.for_of(None, 7, iterable, List::EMPTY, false);
        let iterable = b.reference(1, 0);
        let awaited = b.for_of(Some(3), 7, iterable, List::EMPTY, true);
        let caught = b.try_(List::EMPTY, Some((7, List::EMPTY)), None);
        for (statement, kind) in [
            (rest, Kind::Rest),
            (range, Kind::ForRange),
            (bare_range, Kind::ForRange),
            (each, Kind::ForOf),
            (awaited, Kind::ForAwaitOf),
            (caught, Kind::Try),
        ] {
            assert_eq!(statement.row.kind, kind);
            assert_eq!(b.binder(&statement), Some(7), "{kind:?}");
        }
        let finished = b.try_(List::EMPTY, None, Some(List::EMPTY));
        assert_eq!(b.binder(&finished), None);
        let (target, end) = (b.reference(7, 0), b.int(9));
        let existing = b.for_range_existing(None, target, up_to(end), List::EMPTY).unwrap();
        assert_eq!((existing.row.kind, b.binder(&existing)), (Kind::ForRangeExisting, None));
        // No other statement binds.
        let value = b.reference(4, 0);
        let effect = b.exp(value);
        let value = b.reference(4, 0);
        let returned = b.return_(value);
        let steps_after = b.steps;
        assert_eq!(b.binder(&effect), None);
        assert_eq!(b.binder(&returned), None);
        assert_eq!(b.steps, steps_after);
        assert!(steps_after > steps);
    }

    #[test]
    fn the_status_of_a_declaration_is_the_bits_of_its_row_above_the_kind() {
        use crate::js_ir::op::UsedStats;
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        for status in [UsedStats::DeadPure, UsedStats::DeadNonPure, UsedStats::Used] {
            let one = b.int(1);
            let declaration = b.declare(4, LetKind::Alias as u8 | (status as u8) << 2, Some(one));
            let steps = b.steps;
            assert_eq!(b.status(&declaration), status as u8);
            // The kind is the low two bits, as the lowering's `stmt_aux`
            // reads them.
            assert_eq!(declaration.row.aux & 0b11, LetKind::Alias as u8);
            assert_eq!(b.steps, steps);
            let value = b.reference(1, 0);
            let rest = b.rest(4, LetKind::Alias as u8 | (status as u8) << 2, std::iter::empty(), value);
            assert_eq!(b.status(&rest), status as u8);
        }
    }

    #[test]
    #[should_panic(expected = "not a declaration")]
    fn the_status_of_a_statement_that_declares_nothing_is_not_read() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let value = b.int(1);
        let statement = b.exp(value);
        b.status(&statement);
    }

    #[test]
    fn a_range_loop_gives_its_variable_and_the_kind_of_its_bound_from_its_row() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        fn bound<'a>(b: &mut Builder<'a>, kind: Kind) -> J<'a> {
            match kind {
                Kind::Number => b.int(9),
                Kind::Var => b.reference(1, 0),
                Kind::Qualified => b.qualified(1, &crate::js_ir::op::Kind::Ml, Some("size"), 0),
                Kind::Dot => {
                    let object = b.reference(1, 0);
                    b.dot(object, "size", None, false)
                }
                Kind::Call => {
                    let (callee, mark) = (b.reference(1, 0), b.mark());
                    b.call(callee, mark, 0, false)
                }
                _ => unreachable!("a bound of this test"),
            }
        }
        // Every kind a bound can have is told by its number.
        for kind in [Kind::Number, Kind::Var, Kind::Qualified, Kind::Dot, Kind::Call] {
            let computed = matches!(kind, Kind::Dot | Kind::Call).then_some(90);
            for label in [None, Some(3)] {
                let (init, end) = (b.int(0), bound(&mut b, kind));
                let own = b.for_range(label, 6, Some(init), up_to(end), List::EMPTY);
                assert_eq!((b.range_of(&own), b.finish_of(&own)), (Some((Some(6), kind)), computed));
                let (target, end) = (b.reference(6, 0), bound(&mut b, kind));
                let existing = b.for_range_existing(label, target, up_to(end), List::EMPTY).unwrap();
                assert_eq!((b.range_of(&existing), b.finish_of(&existing)), (Some((Some(6), kind)), computed));
                let (target, end) = (b.named("i", false), bound(&mut b, kind));
                let named = b.for_range_existing(label, target, up_to(end), List::EMPTY).unwrap();
                assert_eq!((b.range_of(&named), b.finish_of(&named)), (Some((None, kind)), computed));
            }
        }
        // The number of a kind is its place in `Kind::ALL`.
        for (place, kind) in Kind::ALL.into_iter().enumerate() {
            assert_eq!(kind as usize, place);
        }
        // No other statement is a range loop, and nothing counts a step.
        let one = b.int(1);
        let declaration = b.declare(4, 0, Some(one));
        let iterable = b.reference(1, 0);
        let each = b.for_of(None, 6, iterable, List::EMPTY, false);
        let steps = b.steps;
        assert_eq!((b.range_of(&declaration), b.finish_of(&declaration)), (None, None));
        assert_eq!((b.range_of(&each), b.finish_of(&each)), (None, None));
        assert_eq!(b.steps, steps);
    }

    /// The list of `len` statements `v0;`.
    pub(crate) fn effects<'a>(b: &mut Builder<'a>, len: usize) -> List {
        let mark = b.stage_mark();
        for _ in 0..len {
            let value = b.reference(0, 0);
            let statement = b.exp(value);
            b.stage(statement);
        }
        b.list(mark)
    }

    #[test]
    fn a_statement_says_how_many_lists_it_holds() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let list = effects(&mut b, 3);
        let block = b.block(list);
        let (test, then, otherwise) = (b.reference(0, 0), effects(&mut b, 1), effects(&mut b, 0));
        let conditional = b.if_(test, then, otherwise);
        let (test, list) = (b.reference(0, 0), effects(&mut b, 2));
        let looped = b.while_(None, test, list);
        let (test, list) = (b.reference(0, 0), effects(&mut b, 2));
        let labelled = b.while_(Some(9), test, list);
        let value = b.reference(0, 0);
        let effect = b.exp(value);
        let value = b.reference(0, 0);
        let declaration = b.declare(1, 0, Some(value));
        let stop = b.break_(None);
        let steps = b.steps;
        let counts = [&block, &conditional, &looped, &labelled, &effect, &declaration, &stop].map(|s| b.bodies(s));
        assert_eq!(counts, [1, 2, 1, 1, 0, 0, 0]);
        assert_eq!(b.steps, steps, "a reader counts no step");
    }

    /// The ids of the statements of list `index` of `statement`, read in
    /// the node.
    pub(crate) fn listed<'a>(statement: &mut S<'a>, index: usize) -> Vec<usize> {
        Builder::list_of(&mut statement.stmt, index).iter().map(|stmt| stmt.node_id().index()).collect()
    }

    /// Take list `index` of `statement`, take each statement of it, list
    /// them again and put the list back, as the replay does. Returns the
    /// ids of the statements taken, in order.
    pub(crate) fn walk<'a>(b: &mut Builder<'a>, statement: &mut S<'a>, index: usize) -> Vec<usize> {
        let list = b.take_body(statement, index);
        let mark = b.stage_mark();
        let mut ids = Vec::new();
        for at in 0..list.len() {
            let taken = b.take(list, at);
            // The row a statement is taken with is the one it was built
            // with.
            assert_eq!(taken.row, b.statement_row(&taken.stmt));
            ids.push(taken.stmt.node_id().index());
            b.stage(taken);
        }
        let rebuilt = b.list(mark);
        b.set_body(statement, index, rebuilt);
        ids
    }

    #[test]
    fn the_lists_of_a_statement_are_taken_and_put_back_by_their_index() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let list = effects(&mut b, 3);
        let block = b.block(list);
        let (test, then, otherwise) = (b.reference(0, 0), effects(&mut b, 2), effects(&mut b, 0));
        let conditional = b.if_(test, then, otherwise);
        let (test, list) = (b.reference(0, 0), effects(&mut b, 2));
        let looped = b.while_(None, test, list);
        let (test, list) = (b.reference(0, 0), effects(&mut b, 4));
        let labelled = b.while_(Some(9), test, list);
        for mut statement in [block, conditional, looped, labelled] {
            let (row, id) = (statement.row, statement.stmt.node_id());
            for index in 0..b.bodies(&statement) as usize {
                let before = listed(&mut statement, index);
                let steps = b.steps;
                let ids = walk(&mut b, &mut statement, index);
                assert_eq!(ids, before, "{:?}: the statements in order", row.kind);
                assert_eq!(listed(&mut statement, index), before, "{:?}: the list put back", row.kind);
                // One step to take the list and one to put it back, and a
                // step a statement for each of the three moves.
                assert_eq!(b.steps - steps, 2 + 3 * before.len() as u64);
            }
            assert_eq!((statement.row, statement.stmt.node_id()), (row, id));
        }
    }

    /// A list taken and put back costs one step and one move a statement
    /// in each direction, ten times as many at ten times the width. Each
    /// take appends the statements to the pool of lists in flight, which
    /// is cleared a unit and not before: with room for them there
    /// (`reserve_statements`) a round allocates nothing outside the
    /// arena, and nothing in it either (the node keeps its vector).
    #[test]
    fn a_list_taken_and_put_back_costs_two_steps_a_statement_at_any_width() {
        let mut steps = Vec::new();
        for width in [1_000usize, 10_000] {
            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            let list = effects(&mut b, width);
            let mut block = b.block(list);
            let before = b.steps;
            let list = b.take_body(&mut block, 0);
            assert_eq!(list.len(), width);
            assert_eq!(b.block_len(&block), 0);
            b.set_body(&mut block, 0, list);
            steps.push(b.steps - before);
            assert_eq!(b.block_len(&block), width);
            let slots = b.pool.len();
            assert_eq!(slots, 2 * width, "the list as built and as taken");
            b.reserve_statements(width, 0);
            let arena = allocator.used_bytes();
            let allocations = allocation_counter::measure(|| {
                let list = b.take_body(&mut block, 0);
                b.set_body(&mut block, 0, list);
            });
            assert_eq!(allocations.count_total, 0, "{allocations:?}");
            assert_eq!(allocator.used_bytes(), arena);
            assert_eq!(b.pool.len(), slots + width);
        }
        assert_eq!(steps[0], 2 + 2 * 1_000);
        assert_eq!(steps[1] - 2, 10 * (steps[0] - 2));
    }

    #[test]
    #[should_panic(expected = "statement list 1 of a statement that has no such list")]
    fn a_list_a_statement_does_not_hold_is_not_taken() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let list = effects(&mut b, 1);
        let mut block = b.block(list);
        b.take_body(&mut block, 1);
    }

    #[test]
    #[should_panic(expected = "a statement list put back that was not taken")]
    fn a_list_is_put_back_only_where_one_was_taken() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let list = effects(&mut b, 1);
        let mut block = b.block(list);
        let other = effects(&mut b, 1);
        b.set_body(&mut block, 0, other);
    }

    /// Operands for [`built_over`]: operand number `at` of a run is the
    /// special one, every other is a reference to a local variable.
    pub(crate) struct Operands<'a> {
        special: fn(&mut Builder<'a>) -> J<'a>,
        pub at: u32,
        pub next: u32,
    }

    impl<'a> Operands<'a> {
        pub(crate) fn next(&mut self, b: &mut Builder<'a>) -> J<'a> {
            self.next += 1;
            if self.next - 1 == self.at { (self.special)(b) } else { b.reference(1, 0) }
        }
        pub(crate) fn list(&mut self, b: &mut Builder<'a>, len: usize) -> List {
            let mark = b.stage_mark();
            for _ in 0..len {
                let value = self.next(b);
                let statement = b.exp(value);
                b.stage(statement);
            }
            b.list(mark)
        }
    }

    /// One node or statement from every constructor of the builder that
    /// takes an operand or a list, its operands drawn from `operands`:
    /// the name of the constructor, the flags of the row it wrote, and
    /// whether the special operand went into it.
    fn built_over<'a>(b: &mut Builder<'a>, o: &mut Operands<'a>) -> Vec<(&'static str, u16, bool)> {
        let mut made = Vec::new();
        macro_rules! expression {
            ($name:literal, $build:expr) => {{
                let from = o.next;
                let node: J<'a> = $build;
                assert_eq!(b.row(&node.expr), node.row, "{}: the table row is the handle's", $name);
                made.push(($name, node.row.flags, (from..o.next).contains(&o.at)));
            }};
        }
        macro_rules! statement {
            ($name:literal, $build:expr) => {{
                let from = o.next;
                let node: S<'a> = $build;
                assert_eq!(b.statement_row(&node.stmt), node.row, "{}: the table row is the handle's", $name);
                made.push(($name, node.row.flags, (from..o.next).contains(&o.at)));
            }};
        }
        expression!("not", { let v = o.next(b); b.not(v) });
        expression!("bnot", { let v = o.next(b); b.bnot(v) });
        expression!("typeof", { let v = o.next(b); b.typeof_(v) });
        expression!("is_nullish", { let v = o.next(b); b.is_nullish(v) });
        expression!("in", { let (l, r) = (o.next(b), o.next(b)); b.in_(l, r) });
        expression!("str_append", { let (l, r) = (o.next(b), o.next(b)); b.str_append(l, r) });
        for op in [BinOp::Plus, BinOp::And, BinOp::Or, BinOp::Bor, BinOp::Div, BinOp::EqEqEq] {
            expression!("bin", { let (l, r) = (o.next(b), o.next(b)); b.bin(op, l, r).unwrap() });
        }
        // `0 - x` is written as a negation, and an assignment over a
        // member as an assignment.
        expression!("negation", { let (l, r) = (b.int(0), o.next(b)); b.bin(BinOp::Minus, l, r).unwrap() });
        expression!("assignment", {
            let (object, r) = (o.next(b), o.next(b));
            let l = b.dot(object, "f", None, false);
            b.bin(BinOp::Eq, l, r).unwrap()
        });
        expression!("cond", { let (c, x, y) = (o.next(b), o.next(b), o.next(b)); b.cond(c, x, y) });
        expression!("seq", { let (l, r) = (o.next(b), o.next(b)); b.seq(l, r) });
        expression!("dot", { let v = o.next(b); b.dot(v, "f", Some(0), false) });
        expression!("length", { let v = o.next(b); b.length(v) });
        expression!("index", { let (l, r) = (o.next(b), o.next(b)); b.index(l, r) });
        expression!("call", {
            let callee = o.next(b);
            let mark = b.mark();
            for _ in 0..2 {
                let argument = o.next(b);
                b.push(argument);
            }
            b.call(callee, mark, 0, false)
        });
        expression!("new", {
            let callee = o.next(b);
            let mark = b.mark();
            let argument = o.next(b);
            b.push(argument);
            b.new_(callee, mark)
        });
        statement!("exp", { let v = o.next(b); b.exp(v) });
        statement!("return", { let v = o.next(b); b.return_(v) });
        statement!("throw", { let v = o.next(b); b.throw(v) });
        statement!("declare", { let v = o.next(b); b.declare(2, 0, Some(v)) });
        statement!("if", {
            let test = o.next(b);
            let (then, otherwise) = (o.list(b, 2), o.list(b, 1));
            b.if_(test, then, otherwise)
        });
        statement!("block", { let list = o.list(b, 2); b.block(list) });
        statement!("while", { let test = o.next(b); let list = o.list(b, 2); b.while_(Some(9), test, list) });
        made
    }

    /// Every constructor of the builder gives its row `flag` exactly when
    /// the operand `special` makes went into it, whichever of its operands
    /// or of its lists' statements that is. Returns the operands drawn.
    fn inherited_by_every_constructor(special: for<'a> fn(&mut Builder<'a>) -> J<'a>, flag: u16) -> u32 {
        inherited_by(built_over, special, flag)
    }

    /// The nodes and statements a list of forms makes from the operands
    /// it draws ([`built_over`]).
    pub(crate) type Built = for<'a> fn(&mut Builder<'a>, &mut Operands<'a>) -> Vec<(&'static str, u16, bool)>;

    /// What [`inherited_by_every_constructor`] asserts, of the nodes and
    /// statements `built` makes.
    pub(crate) fn inherited_by(built: Built, special: for<'a> fn(&mut Builder<'a>) -> J<'a>, flag: u16) -> u32 {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let mut count = Operands { special, at: u32::MAX, next: 0 };
        for (name, flags, _) in built(&mut b, &mut count) {
            assert_eq!(flags & flag, 0, "{name}: without the operand");
        }
        for at in 0..count.next {
            let mut operands = Operands { special, at, next: 0 };
            let made = built(&mut b, &mut operands);
            assert_eq!(made.iter().filter(|(_, _, holds)| *holds).count(), 1);
            for (name, flags, holds) in made {
                assert_eq!(flags & flag != 0, holds, "{name}: operand {at}");
            }
        }
        count.next
    }

    #[test]
    fn a_reference_to_a_global_marks_every_node_and_statement_built_over_it() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        // Where the flag starts: a reference the caller knows as a global.
        assert!(b.reference(3, var::GLOBAL).row.has(flag::HAS_GLOBAL));
        assert!(b.reference(3, var::GLOBAL | var::ASSIGNED).row.has(flag::HAS_GLOBAL));
        assert!(!b.reference(3, 0).row.has(flag::HAS_GLOBAL));
        assert!(!b.reference(3, var::ASSIGNED).row.has(flag::HAS_GLOBAL));
        // A name the unit does not bind has no variable to decide: no flag.
        assert!(!b.named("window", true).row.has(flag::HAS_GLOBAL));
        // A copy of a leaf and of a chain of member reads over one.
        let global = b.reference(3, var::GLOBAL);
        assert!(b.copy_leaf(&global.expr).row.has(flag::HAS_GLOBAL));
        let chain = b.dot(global, "a", None, false);
        let chain = b.dot(chain, "b", Some(1), false);
        assert!(b.copy_members(&chain.expr, |_| {}).row.has(flag::HAS_GLOBAL));
        // Every constructor, with the reference as each of its operands.
        let operands = inherited_by_every_constructor(|b| b.reference(3, var::GLOBAL), flag::HAS_GLOBAL);
        assert_eq!(operands, 50);
    }

    /// The ids of the statements of `list`, read in the pool.
    fn ids<'a>(b: &Builder<'a>, list: List) -> Vec<usize> {
        (0..list.len()).map(|at| b.statement_at(list, at).stmt.node_id().index()).collect()
    }

    #[test]
    fn a_function_literal_keeps_its_body_as_a_list_by_its_header() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        b.reserve_literals(8);
        // Two literals, the headers out of order: a header names its own.
        let (long, short) = (effects(&mut b, 3), effects(&mut b, 1));
        let (long_ids, short_ids) = (ids(&b, long), ids(&b, short));
        let steps = b.steps;
        let first = b.plain(7, long);
        assert_eq!(b.steps - steps, 1, "the list is adopted, not read");
        let second = b.plain(2, short);
        for (literal, header) in [(&first, 7), (&second, 2)] {
            assert_eq!((literal.row.kind, literal.row.payload), (Kind::Fun, header));
            // Strictly pure and delay-safe whatever the body is; not a
            // subexpression and not duplicable (`bir/j/facts.rs`, `JFun`).
            assert_eq!(literal.row.flags, flag::PURE | flag::STRICT | flag::DELAY_SAFE | flag::HAS_FUN);
            assert_eq!(b.row(&literal.expr), literal.row);
        }
        // The body is taken by the header, walked and put back, in O(1)
        // for the taking and the putting back.
        for (header, expected) in [(2, &short_ids), (7, &long_ids)] {
            let steps = b.steps;
            let list = b.literal_body(header);
            assert_eq!(b.steps - steps, 1);
            assert_eq!(&ids(&b, list), expected);
            let mark = b.stage_mark();
            for at in 0..list.len() {
                let statement = b.take(list, at);
                b.stage(statement);
            }
            let rebuilt = b.list(mark);
            let steps = b.steps;
            b.set_literal_body(header, rebuilt);
            assert_eq!(b.steps - steps, 1);
            // What is there now is the rebuilt list, the same statements.
            let again = b.literal_body(header);
            assert_eq!((again, &ids(&b, again)), (rebuilt, expected));
            b.set_literal_body(header, again);
        }
        // A new unit has no literal.
        b.clear();
        assert!(b.literals.is_empty());
    }

    /// Taking the body of a literal and putting it back is O(1): two steps
    /// at 1,000 and at 10,000 statements, no statement moved, nothing
    /// allocated.
    #[test]
    fn the_body_of_a_function_literal_costs_two_steps_at_any_width() {
        let mut steps = Vec::new();
        for width in [1_000usize, 10_000] {
            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            let list = effects(&mut b, width);
            let _literal = b.plain(0, list);
            let (before, slots, arena) = (b.steps, b.pool.len(), allocator.used_bytes());
            let allocations = allocation_counter::measure(|| {
                let body = b.literal_body(0);
                assert_eq!(body.len(), width);
                b.set_literal_body(0, body);
            });
            assert_eq!(allocations.count_total, 0, "{allocations:?}");
            assert_eq!((b.pool.len(), allocator.used_bytes()), (slots, arena));
            steps.push(b.steps - before);
        }
        assert_eq!(steps, [2, 2]);
    }

    #[test]
    fn a_function_literal_marks_every_node_and_statement_built_over_it() {
        fn literal<'a>(b: &mut Builder<'a>) -> J<'a> {
            let header = b.literals.len() as u32;
            let body = effects(b, 1);
            b.plain(header, body)
        }
        inherited_by_every_constructor(literal, flag::HAS_FUN);
        // A global reference in the body of a literal does not mark the
        // literal: the body is not below its node.
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let mark = b.stage_mark();
        let global = b.reference(3, var::GLOBAL);
        let statement = b.exp(global);
        assert!(statement.row.has(flag::HAS_GLOBAL));
        b.stage(statement);
        let body = b.list(mark);
        assert!(!b.plain(0, body).row.has(flag::HAS_GLOBAL));
    }

    /// `Builder::references` gives a function literal by its header and
    /// does not enter it: the arm the builder could not reach before it
    /// had a literal.
    #[test]
    fn the_references_of_an_expression_give_a_function_literal_by_its_header() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        // `v1(function 4 { v9; v9; }, v2)`.
        let mark = b.stage_mark();
        for _ in 0..2 {
            let inner = b.reference(9, 0);
            let statement = b.exp(inner);
            b.stage(statement);
        }
        let body = b.list(mark);
        let callee = b.reference(1, 0);
        let arguments = b.mark();
        let literal = b.plain(4, body);
        b.push(literal);
        let argument = b.reference(2, 0);
        b.push(argument);
        let call = b.call(callee, arguments, 0, false);
        let mut found = Vec::new();
        let read = b.references(&call, |_, reference| found.push(reference));
        found.sort_by_key(|reference| match *reference {
            Reference::Var { variable, .. } => variable,
            Reference::Named { .. } => u32::MAX - 1,
            Reference::Function(header) => u32::MAX - header,
        });
        assert!(matches!(
            found[..],
            [Reference::Var { variable: 1, .. }, Reference::Var { variable: 2, .. }, Reference::Function(4)]
        ));
        // The call, its callee and its two arguments: the body is not
        // read.
        assert_eq!(read, 4);
        assert_eq!(b.literal_body(4).len(), 2);
    }

    #[test]
    #[should_panic(expected = "the body of a function literal taken twice")]
    fn the_body_of_a_function_literal_is_taken_once() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let body = effects(&mut b, 1);
        let _literal = b.plain(0, body);
        b.literal_body(0);
        b.literal_body(0);
    }

    #[test]
    #[should_panic(expected = "a function literal that is not there")]
    fn the_body_of_a_header_without_a_literal_is_not_taken() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let body = effects(&mut b, 1);
        let _literal = b.plain(3, body);
        b.literal_body(1);
    }

    #[test]
    #[should_panic(expected = "the body of a function literal put back that was not taken")]
    fn the_body_of_a_function_literal_is_put_back_only_when_it_is_out() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let body = effects(&mut b, 1);
        let _literal = b.plain(0, body);
        let other = effects(&mut b, 1);
        b.set_literal_body(0, other);
    }

    #[test]
    #[should_panic(expected = "two function literals of one header")]
    fn a_header_has_one_function_literal() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let (first, second) = (effects(&mut b, 1), effects(&mut b, 1));
        let _literal = b.plain(0, first);
        b.plain(0, second);
    }

    #[test]
    #[should_panic(expected = "a substitution in a statement with a function literal is not built (T6v)")]
    fn a_substitution_does_not_pass_a_function_literal_silently() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let body = effects(&mut b, 1);
        let literal = b.plain(0, body);
        let mut statement = b.exp(literal);
        b.substitute(&mut statement, 0, 1, |b| b.int(1));
    }

    /// A function literal with the next free header over one `v0;`.
    fn literal<'a>(b: &mut Builder<'a>) -> (J<'a>, u32) {
        let header = b.literals.len() as u32;
        let body = effects(b, 1);
        (b.plain(header, body), header)
    }

    /// `callee(...arguments)`.
    fn call<'a>(b: &mut Builder<'a>, callee: J<'a>, arguments: Vec<J<'a>>) -> J<'a> {
        let mark = b.mark();
        for argument in arguments {
            b.push(argument);
        }
        b.call(callee, mark, 0, false)
    }

    /// What `below` gives for `statement` with `want`, qualifying the
    /// globals of `qualify`, and the rows it read.
    pub(crate) fn found<'a>(b: &mut Builder<'a>, statement: &S<'a>, want: u16, qualify: &[u32]) -> (Vec<Below>, u32) {
        let mut found = Vec::new();
        let steps = b.steps;
        let read = b.below(statement, want, |below| {
            found.push(below);
            matches!(below, Below::Global(variable) if qualify.contains(&variable))
        });
        assert_eq!(b.steps, steps, "a reader counts no step");
        (found, read)
    }

    const BOTH: u16 = flag::HAS_FUN | flag::HAS_GLOBAL;

    #[test]
    fn the_literals_and_the_global_references_of_a_statement_are_found_in_operand_order() {
        assert_eq!(std::mem::size_of::<Below>(), 8);
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        // `v1(g8, function 0 {..}, v1 + g9, function 1 {..}).name;`
        let callee = b.reference(1, 0);
        let first = b.reference(8, var::GLOBAL);
        let first_id = first.expr.node_id().index();
        let (outer, a) = literal(&mut b);
        let (left, right) = (b.reference(1, 0), b.reference(9, var::GLOBAL));
        let right_id = right.expr.node_id().index();
        let sum = b.bin(BinOp::Plus, left, right).unwrap();
        let (inner, c) = literal(&mut b);
        let value = call(&mut b, callee, vec![first, outer, sum, inner]);
        let value = b.dot(value, "name", None, false);
        let statement = b.exp(value);
        // The dot, the call, its callee and four arguments, the two
        // operands of the sum.
        assert_eq!(
            found(&mut b, &statement, BOTH, &[]),
            (vec![Below::Global(8), Below::Function(a), Below::Global(9), Below::Function(c)], 9)
        );
        // With one flag wanted, an operand that has only the other is
        // read (its row) and not entered: the sum's operands are not read
        // for literals.
        assert_eq!(found(&mut b, &statement, flag::HAS_FUN, &[]), (vec![Below::Function(a), Below::Function(c)], 7));
        assert_eq!(b.rows[first_id].aux, var::GLOBAL);
        assert_eq!(found(&mut b, &statement, flag::HAS_GLOBAL, &[9]), (vec![Below::Global(8), Below::Global(9)], 9));
        // The reference the visitor says is shadowed is marked in its
        // row, the other is not; nothing else of a row changes.
        assert_eq!(b.rows[first_id].aux, var::GLOBAL);
        assert_eq!(b.rows[right_id].aux, var::GLOBAL | var::QUALIFIED);
        assert!(b.rows[right_id].has(flag::HAS_GLOBAL));
        assert_eq!(found(&mut b, &statement, 0, &[]), (vec![], 0));
    }

    #[test]
    fn the_descent_reads_the_expression_of_a_statement_and_not_its_lists() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        // A list whose one statement holds a global reference and a
        // literal.
        fn inside<'a>(b: &mut Builder<'a>) -> List {
            let mark = b.stage_mark();
            let callee = b.reference(8, var::GLOBAL);
            let (argument, _) = literal(b);
            let value = call(b, callee, vec![argument]);
            let statement = b.exp(value);
            b.stage(statement);
            b.list(mark)
        }
        let list = inside(&mut b);
        let block = b.block(list);
        let (test, then, otherwise) = (b.reference(8, var::GLOBAL), inside(&mut b), inside(&mut b));
        let conditional = b.if_(test, then, otherwise);
        let (test, list) = (b.reference(8, var::GLOBAL), inside(&mut b));
        let looped = b.while_(Some(9), test, list);
        // A test without either: the statement has the flags of its
        // lists, and the row of its test is all that is read.
        let (test, list) = (b.reference(1, 0), inside(&mut b));
        let plain = b.while_(None, test, list);
        for (statement, own) in [(block, 0), (conditional, 1), (looped, 1), (plain, 0)] {
            assert!(statement.row.has(BOTH), "the flags of its lists");
            let kind = statement.row.kind;
            let (given, read) = found(&mut b, &statement, BOTH, &[]);
            assert_eq!(given, vec![Below::Global(8); own], "{kind:?}");
            assert_eq!(read, u32::from(kind != Kind::Block), "{kind:?}: the row of its test");
        }
        let value = b.reference(8, var::GLOBAL);
        let returned = b.return_(value);
        let value = b.reference(8, var::GLOBAL);
        let thrown = b.throw(value);
        let value = b.reference(8, var::GLOBAL);
        let declaration = b.declare(2, 0, Some(value));
        for statement in [returned, thrown, declaration] {
            assert_eq!(found(&mut b, &statement, BOTH, &[]), (vec![Below::Global(8)], 1));
            // The other flag alone: the statement is not read.
            assert_eq!(found(&mut b, &statement, flag::HAS_FUN, &[]), (vec![], 0));
        }
        let bare = b.declare(3, 0, None);
        assert_eq!(found(&mut b, &bare, BOTH, &[]), (vec![], 0));
    }

    /// Statement `index` of the step test: `v1(v1, v1 + x, v1);`, where
    /// `x` is a function literal, a reference to a global, or `v1`.
    fn step_statement<'a>(b: &mut Builder<'a>, what: u8) -> S<'a> {
        let callee = b.reference(1, 0);
        let (first, left, last) = (b.reference(1, 0), b.reference(1, 0), b.reference(1, 0));
        let right = match what {
            0 => b.reference(1, 0),
            1 => literal(b).0,
            _ => b.reference(8, var::GLOBAL),
        };
        let sum = b.bin(BinOp::Plus, left, right).unwrap();
        let value = call(b, callee, vec![first, sum, last]);
        b.exp(value)
    }

    /// One descent of each of `statements`: the rows read and the finds.
    fn round<'a>(b: &mut Builder<'a>, statements: &[S<'a>], want: u16) -> (u32, u32) {
        let (mut read, mut found) = (0, 0);
        for statement in statements {
            read += b.below(statement, want, |_| {
                found += 1;
                false
            });
        }
        (read, found)
    }

    /// The point of decision 1 on the implementation that survives the
    /// flip: of `count` statements of which `count / 50` hold a function
    /// literal and `count / 50` a reference to a global, the descent reads
    /// the expressions of those and nothing of the others, at 1,000 and at
    /// 10,000 statements. A descent that read every statement would read
    /// seven rows of each. A second round allocates nothing.
    #[test]
    fn the_descent_reads_only_the_statements_that_hold_what_is_wanted() {
        let mut reads = Vec::new();
        for count in [1_000u32, 10_000] {
            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            let mut statements = Vec::new();
            for index in 0..count {
                statements.push(step_statement(&mut b, if index % 50 == 7 { 1 } else if index % 50 == 31 { 2 } else { 0 }));
            }
            let holders = count / 50;
            // The call, its callee and three arguments, the two operands
            // of the sum: seven rows of a statement that is read.
            const ROWS: u32 = 7;
            assert_eq!(round(&mut b, &statements, flag::HAS_FUN), (ROWS * holders, holders));
            assert_eq!(round(&mut b, &statements, flag::HAS_GLOBAL), (ROWS * holders, holders));
            assert_eq!(round(&mut b, &statements, BOTH), (ROWS * 2 * holders, 2 * holders));
            reads.push(round(&mut b, &statements, BOTH).0);
            let allocations = allocation_counter::measure(|| {
                round(&mut b, &statements, BOTH);
            });
            assert_eq!(allocations.count_total, 0, "{allocations:?}");
        }
        assert_eq!(reads[1], 10 * reads[0]);
        assert_eq!(reads[0], 7 * 2 * 20, "20 of 1,000 statements hold a literal and 20 a global");
    }

    /// The descent enters only what has the flag: below `depth` sequences
    /// that end in a function literal it reads two rows a sequence, and a
    /// chain as deep without one is not read at all. No recursion; a
    /// second descent as deep allocates nothing.
    #[test]
    fn the_descent_costs_two_rows_a_node_on_the_way_at_any_depth() {
        let mut reads = Vec::new();
        for depth in [1_000u32, 10_000] {
            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            let mut chains = Vec::new();
            for with in [true, false] {
                let mut value = if with { literal(&mut b).0 } else { b.reference(1, 0) };
                for _ in 0..depth {
                    let first = b.reference(1, 0);
                    value = b.seq(first, value);
                }
                chains.push(b.exp(value));
            }
            let (given, read) = found(&mut b, &chains[0], flag::HAS_FUN, &[]);
            assert_eq!((given.len() as u32, read), (1, 2 * depth + 1));
            assert_eq!(found(&mut b, &chains[1], BOTH, &[]), (vec![], 0));
            reads.push(read);
            let allocations = allocation_counter::measure(|| {
                b.below(&chains[0], flag::HAS_FUN, |_| false);
            });
            assert_eq!(allocations.count_total, 0, "{allocations:?}");
        }
        assert_eq!(reads[1] - 1, 10 * (reads[0] - 1));
    }

    #[test]
    #[should_panic(expected = "a descent for a flag that is neither HAS_FUN nor HAS_GLOBAL")]
    fn the_descent_is_asked_for_literals_and_globals_only() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let value = b.reference(1, 0);
        let statement = b.exp(value);
        b.below(&statement, flag::SEAL, |_| false);
    }

    /// A reference to a global put in the place of a moved variable by
    /// the export fold is found by the replay's descent, which runs after
    /// the fold: `substitute` gives the flag to every node and statement
    /// above the reference, and to none beside it.
    #[test]
    fn a_global_substituted_into_a_statement_is_found_by_the_descent() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        // `if (v1) { v1(v2 + 1, v1); } else { }`, and `let v3 = v2;`.
        fn build<'a>(b: &mut Builder<'a>) -> (S<'a>, [usize; 3], usize, usize, usize) {
            let callee = b.reference(1, 0);
            let (moved, one, last) = (b.reference(2, 0), b.int(1), b.reference(1, 0));
            let sum = b.bin(BinOp::Plus, moved, one).unwrap();
            let ids = [callee.expr.node_id().index(), sum.expr.node_id().index(), last.expr.node_id().index()];
            let value = call(b, callee, vec![sum, last]);
            let call_id = value.expr.node_id().index();
            let mark = b.stage_mark();
            let inner = b.exp(value);
            let inner_id = inner.stmt.node_id().index();
            b.stage(inner);
            let (test, then, otherwise) = (b.reference(1, 0), b.list(mark), effects(b, 1));
            let test_id = test.expr.node_id().index();
            (b.if_(test, then, otherwise), ids, call_id, inner_id, test_id)
        }
        // A replacement without a flag changes no row.
        let (mut plain, ..) = build(&mut b);
        let rows = b.rows.clone();
        assert_eq!(b.substitute(&mut plain, 2, 1, |b| b.reference(4, 0)), 1);
        assert_eq!(b.rows[..rows.len()], rows[..]);
        assert!(!plain.row.has(flag::HAS_GLOBAL));
        assert_eq!(found(&mut b, &plain, BOTH, &[]), (vec![], 0));
        // A global: the sum, the call, the statement in the list and the
        // `if`, in the table and in the handle; not the callee, the other
        // argument or the test.
        let (mut statement, [callee, sum, last], call_id, inner_id, test_id) = build(&mut b);
        assert_eq!(b.substitute(&mut statement, 2, 1, |b| b.reference(8, var::GLOBAL)), 1);
        for id in [sum, call_id, inner_id, statement.stmt.node_id().index()] {
            assert!(b.rows[id].has(flag::HAS_GLOBAL), "row {id}");
        }
        for id in [callee, last, test_id, 0] {
            assert!(!b.rows[id].has(flag::HAS_GLOBAL), "row {id}");
        }
        assert!(statement.row.has(flag::HAS_GLOBAL));
        assert_eq!(statement.row, b.statement_row(&statement.stmt));
        // The descent of the `if` reads its test; that of the statement
        // in its list finds the global.
        assert_eq!(found(&mut b, &statement, flag::HAS_GLOBAL, &[]), (vec![], 1));
        let list = b.take_body(&mut statement, 0);
        let inner = b.take(list, 0);
        // The call, its callee and two arguments, the two operands of
        // the sum.
        assert_eq!(found(&mut b, &inner, flag::HAS_GLOBAL, &[]), (vec![Below::Global(8)], 6));
        // The initialiser of a declaration: the declaration is above it.
        let moved = b.reference(2, 0);
        let mut declaration = b.declare(3, 0, Some(moved));
        assert_eq!(b.substitute(&mut declaration, 2, 1, |b| b.reference(8, var::GLOBAL)), 1);
        assert!(declaration.row.has(flag::HAS_GLOBAL));
        assert_eq!(found(&mut b, &declaration, flag::HAS_GLOBAL, &[]), (vec![Below::Global(8)], 1));
        // The walk's path and depths are left empty.
        assert!(b.path.is_empty() && b.depths.is_empty());
    }

    /// A statement taken out of a list is the caller's on the builder:
    /// `own_statement` counts no step and leaves the statement, its row
    /// and the pool as they were, and the statement can then be dropped
    /// while another takes its place.
    #[test]
    fn a_statement_taken_out_of_a_list_is_the_callers_own() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let list = effects(&mut b, 2);
        let mut block = b.block(list);
        let list = b.take_body(&mut block, 0);
        let (first, mut second) = (b.take(list, 0), b.take(list, 1));
        let (steps, slots, row, id) = (b.steps, b.pool.len(), second.row, second.stmt.node_id());
        b.own_statement(&mut second);
        assert_eq!((b.steps, b.pool.len(), second.row, second.stmt.node_id()), (steps, slots, row, id));
        assert_eq!(b.statement_row(&second.stmt), row);
        // The owned statement is dropped: `return v1;` stands in its place.
        let kept = first.stmt.node_id().index();
        let value = b.reference(1, 0);
        let replaced = b.return_(value);
        let made = replaced.stmt.node_id().index();
        let mark = b.stage_mark();
        b.stage(first);
        b.stage(replaced);
        let rebuilt = b.list(mark);
        b.set_body_adopting(&mut block, 0, rebuilt);
        assert_eq!(listed(&mut block, 0), [kept, made]);
    }

    /// A list the caller changed is put back with its statements in
    /// order, a longer list too, and the statement gains the inherited
    /// flags of what was put into it, in the handle and in the table:
    /// here the `HAS_FUN` of a function literal. `set_body` writes no
    /// row, so the same list put back with it leaves the flag off.
    #[test]
    fn a_changed_list_is_put_back_and_its_statement_gains_the_flags_of_its_statements() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        b.reserve_literals(4);
        for adopting in [true, false] {
            let list = effects(&mut b, 2);
            let mut block = b.block(list);
            const INHERITED: u16 = flag::HAS_FUN | flag::SEAL | flag::HAS_GLOBAL;
            assert_eq!(block.row.flags & INHERITED, 0);
            let list = b.take_body(&mut block, 0);
            let (first, mut second) = (b.take(list, 0), b.take(list, 1));
            b.own_statement(&mut second);
            // Three statements made since, each the one carrier of one
            // inherited flag: a function literal, a reference to a
            // global, a sequence that is not in print form.
            let body = effects(&mut b, 1);
            let literal = b.plain(u32::from(adopting), body);
            let literal = b.exp(literal);
            let global = b.reference(1, var::GLOBAL);
            let global = b.exp(global);
            let (one, two, three) = (b.reference(0, 0), b.reference(0, 0), b.reference(0, 0));
            let inner = b.seq(two, three);
            let chain = b.seq(one, inner);
            let chain = b.exp(chain);
            assert_eq!([literal.row.flags & INHERITED, global.row.flags & INHERITED, chain.row.flags & INHERITED], [flag::HAS_FUN, flag::HAS_GLOBAL, flag::SEAL]);
            let expected = [first.stmt.node_id().index(), literal.stmt.node_id().index(), global.stmt.node_id().index(), chain.stmt.node_id().index()];
            let mark = b.stage_mark();
            for statement in [first, literal, global, chain] {
                b.stage(statement);
            }
            let rebuilt = b.list(mark);
            let steps = b.steps;
            if adopting {
                b.set_body_adopting(&mut block, 0, rebuilt);
            } else {
                b.set_body(&mut block, 0, rebuilt);
            }
            // One step, and one a statement moved.
            assert_eq!(b.steps - steps, 1 + 4);
            assert_eq!(listed(&mut block, 0), expected);
            // Every inherited flag is taken over, each from its one
            // carrier; the plain form takes none.
            assert_eq!(block.row.flags & INHERITED, if adopting { INHERITED } else { 0 });
            assert_eq!(b.statement_row(&block.stmt), block.row);
            assert_eq!(block.row.kind, Kind::Block);
        }
    }

    /// A changed list put back costs one step and one move a statement:
    /// ten times as many at ten times the width, every statement of the
    /// list made since the list was taken.
    #[test]
    fn a_changed_list_put_back_costs_one_step_a_statement_at_any_width() {
        let mut steps = Vec::new();
        for width in [1_000usize, 10_000] {
            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            let list = effects(&mut b, width);
            let mut block = b.block(list);
            let list = b.take_body(&mut block, 0);
            for at in 0..width {
                let mut taken = b.take(list, at);
                b.own_statement(&mut taken);
            }
            let rebuilt = effects(&mut b, width);
            let before = b.steps;
            b.set_body_adopting(&mut block, 0, rebuilt);
            steps.push(b.steps - before);
            assert_eq!(b.block_len(&block), width);
        }
        assert!(steps[0] >= 1_000, "{steps:?}");
        assert!(steps[1] <= 11 * steps[0], "{steps:?}");
    }

    /// The changed body of a function literal is put back by its header:
    /// what is there afterwards is the list given, a statement made since
    /// the body was taken among its statements.
    #[test]
    fn the_changed_body_of_a_function_literal_is_put_back_by_its_header() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        b.reserve_literals(4);
        let body = effects(&mut b, 2);
        let literal = b.plain(3, body);
        let row = literal.row;
        let list = b.literal_body(3);
        let (first, mut second) = (b.take(list, 0), b.take(list, 1));
        b.own_statement(&mut second);
        let value = b.reference(1, 0);
        let replaced = b.return_(value);
        let expected = [first.stmt.node_id().index(), replaced.stmt.node_id().index()];
        let mark = b.stage_mark();
        b.stage(first);
        b.stage(replaced);
        let rebuilt = b.list(mark);
        let steps = b.steps;
        b.set_literal_body_adopting(3, rebuilt);
        assert_eq!(b.steps - steps, 1);
        let again = b.literal_body(3);
        assert_eq!((again, &ids(&b, again)[..]), (rebuilt, &expected[..]));
        assert_eq!([b.row_at(again, 0).kind, b.row_at(again, 1).kind], [Kind::Exp, Kind::Return]);
        b.set_literal_body(3, again);
        // The literal's row has none of its body's facts: it is as built.
        assert_eq!(b.row(&literal.expr), row);
    }

    /// What [`found`] gives as (is a literal, header or variable): the
    /// form the tests of `bir::j` compare the two implementations in
    /// (`rows_stmt_tests.rs`, `replay::both`).
    pub(crate) fn found_here<'a>(b: &mut Builder<'a>, statement: &S<'a>, want: u16, qualify: &[u32]) -> Vec<(bool, u32)> {
        let (found, _) = found(b, statement, want, qualify);
        found
            .into_iter()
            .map(|below| match below {
                Below::Function(header) => (true, header),
                Below::Global(variable) => (false, variable),
            })
            .collect()
    }

    /// The variables `Builder::references` gives for `e`, sorted, one
    /// each: the caller of the lowering builds a set.
    pub(crate) fn referenced<'a>(b: &mut Builder<'a>, e: &J<'a>) -> Vec<u32> {
        let mut found = Vec::new();
        b.references(e, |_, reference| {
            if let Reference::Var { variable, .. } = reference {
                found.push(variable);
            }
        });
        found.sort();
        found.dedup();
        found
    }

    /// `g8 = g9 + v1;`: the variable an assignment writes is a reference.
    /// The builder makes it the assignment's target, which is no operand
    /// of the node; the descent and the walk of references read it by its
    /// row all the same, before the value, and the descent marks it
    /// (`bir::j`, `replay::both`, compares the finds with those of rows).
    #[test]
    fn the_variable_an_assignment_writes_is_read_by_its_row() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let target = b.reference(8, var::GLOBAL);
        let target_id = target.expr.node_id().index();
        let (left, right) = (b.reference(9, var::GLOBAL), b.reference(1, 0));
        let sum = b.bin(BinOp::Plus, left, right).unwrap();
        let assignment = b.bin(BinOp::Eq, target, sum).unwrap();
        assert!(assignment.row.has(flag::HAS_GLOBAL));
        assert_eq!(referenced(&mut b, &assignment), [1, 8, 9]);
        // The assignment, its target, the sum and its two operands.
        assert_eq!(b.references(&assignment, |_, _| {}), 5);
        let statement = b.exp(assignment);
        assert_eq!(found(&mut b, &statement, BOTH, &[8]), (vec![Below::Global(8), Below::Global(9)], 5));
        assert_eq!(b.rows[target_id].aux, var::GLOBAL | var::QUALIFIED);
        // Asked for literals alone, nothing of the statement is read.
        assert_eq!(found(&mut b, &statement, flag::HAS_FUN, &[]), (vec![], 0));
        // A local variable written: a reference for the log, no global.
        let (target, value) = (b.reference(2, var::ASSIGNED), b.reference(8, var::GLOBAL));
        let assignment = b.bin(BinOp::Eq, target, value).unwrap();
        assert_eq!(referenced(&mut b, &assignment), [2, 8]);
        let statement = b.exp(assignment);
        // The assignment, its target's row and the value.
        assert_eq!(found(&mut b, &statement, BOTH, &[]), (vec![Below::Global(8)], 3));
    }

    /// `name = v1;`: the builder makes an assignment to any identifier,
    /// and the lowering makes one to a variable only (`JsStmt::assign`).
    /// The walks that find references read the target's row as a
    /// reference to a variable; a debug build refuses a target that is
    /// none, which would be reported as variable 0.
    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "an assignment to an identifier that is no reference to a variable")]
    fn an_assignment_to_a_name_is_refused_by_the_walks_that_read_its_target() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let (target, value) = (b.named("name", false), b.reference(1, 0));
        let assignment = b.bin(BinOp::Eq, target, value).unwrap();
        referenced(&mut b, &assignment);
    }

    /// `g8 === null || g8 === undefined`, on a reference of row `known`.
    pub(crate) fn nullish<'a>(b: &mut Builder<'a>, variable: u32, known: u8) -> J<'a> {
        let (x, null) = (b.reference(variable, known), b.null());
        let left = b.bin(BinOp::EqEqEq, x, null).unwrap();
        let (x, undefined) = (b.reference(variable, known), b.undefined(false));
        let right = b.bin(BinOp::EqEqEq, x, undefined).unwrap();
        b.bin(BinOp::Or, left, right).unwrap()
    }

    /// `x === null || x === undefined` on one variable is one test of
    /// `x` on the builder and two references in the lowering: the node
    /// has the flag of the global it tests, the descent gives the global
    /// twice (the count the replay takes is of the references built) and
    /// marks the one reference the node kept; the walk of references,
    /// whose caller builds a set, gives it once.
    #[test]
    fn a_global_tested_for_null_and_undefined_is_two_references_of_the_descent() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let test = nullish(&mut b, 8, var::GLOBAL);
        assert!(matches!(&test.expr, Expression::BinaryExpression(node) if node.operator == BinaryOperator::Equality));
        assert!(test.row.has(flag::HAS_GLOBAL));
        let Expression::BinaryExpression(node) = &test.expr else { unreachable!() };
        let kept = node.left.node_id().index();
        assert_eq!(referenced(&mut b, &test), [8]);
        // The test, the reference and the `null` of the printed form.
        assert_eq!(b.references(&test, |_, _| {}), 3);
        let statement = b.exp(test);
        // The test, the reference twice and the `null`.
        assert_eq!(found(&mut b, &statement, BOTH, &[8]), (vec![Below::Global(8), Below::Global(8)], 4));
        assert_eq!(b.rows[kept].aux, var::GLOBAL | var::QUALIFIED);
        // A local variable tested: no flag, nothing read.
        let test = nullish(&mut b, 1, 0);
        assert!(!test.row.has(flag::HAS_GLOBAL));
        let statement = b.exp(test);
        assert_eq!(found(&mut b, &statement, BOTH, &[]), (vec![], 0));
        // A `||` that is no such pair is entered as any node: once each.
        let (left, right) = (b.reference(8, var::GLOBAL), b.reference(9, var::GLOBAL));
        let either = b.bin(BinOp::Or, left, right).unwrap();
        let statement = b.exp(either);
        assert_eq!(found(&mut b, &statement, BOTH, &[]), (vec![Below::Global(8), Below::Global(9)], 3));
    }

    /// The forms [`built_over`] leaves out: an assignment to an
    /// identifier (its target is drawn from `o` when `target` says the
    /// special operand can be one: a reference), a call whose one
    /// argument is the unit value, which is not printed, and a `while`
    /// without a label.
    fn built_over_the_rest<'a>(b: &mut Builder<'a>, o: &mut Operands<'a>, target: bool) -> Vec<(&'static str, u16, bool)> {
        let mut made = Vec::new();
        let from = o.next;
        let written = if target { o.next(b) } else { b.reference(1, var::ASSIGNED) };
        let value = o.next(b);
        let node = b.bin(BinOp::Eq, written, value).unwrap();
        assert!(matches!(&node.expr, Expression::AssignmentExpression(_)));
        made.push(("assignment to an identifier", node.row.flags, (from..o.next).contains(&o.at)));
        let from = o.next;
        let callee = o.next(b);
        let mark = b.mark();
        let unit = b.undefined(true);
        b.push(unit);
        let node = b.call(callee, mark, 0, false);
        assert!(matches!(&node.expr, Expression::CallExpression(call) if call.arguments.is_empty()));
        made.push(("call with a unit argument", node.row.flags, (from..o.next).contains(&o.at)));
        let from = o.next;
        let test = o.next(b);
        let list = o.list(b, 2);
        let node = b.while_(None, test, list);
        assert!(matches!(&node.stmt, Statement::WhileStatement(_)));
        made.push(("while without a label", node.row.flags, (from..o.next).contains(&o.at)));
        made
    }

    /// The flags a node inherits, in the forms the test of every
    /// constructor leaves out (the review of design turn 11): the target
    /// and the value of an assignment to an identifier, the callee of a
    /// call with a unit argument, the test and the body of a `while`
    /// without a label; and the one test of `x === null || x ===
    /// undefined`, whose two references are one variable.
    #[test]
    fn the_inherited_flags_reach_the_forms_the_test_of_every_constructor_leaves_out() {
        fn literal<'a>(b: &mut Builder<'a>) -> J<'a> {
            let header = b.literals.len() as u32;
            let body = effects(b, 1);
            b.plain(header, body)
        }
        let global = inherited_by(|b, o| built_over_the_rest(b, o, true), |b| b.reference(3, var::GLOBAL), flag::HAS_GLOBAL);
        // The target and the value; the callee; the test and two
        // statements.
        assert_eq!(global, 2 + 1 + 3);
        // A function literal is no target.
        let fun = inherited_by(|b, o| built_over_the_rest(b, o, false), literal, flag::HAS_FUN);
        assert_eq!(fun, 1 + 1 + 3);
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        assert!(nullish(&mut b, 3, var::GLOBAL).row.has(flag::HAS_GLOBAL));
        assert!(!nullish(&mut b, 3, 0).row.has(flag::HAS_GLOBAL));
    }

    /// `!(typeof v2) + v2;` with both references replaced by a global,
    /// one at a time (the walk reads the last operand first): the flag
    /// is written into the rows above each replacement and no other,
    /// one level for the first and three for the second, into the
    /// statement and its handle, and the descent finds both.
    #[test]
    fn a_global_substituted_at_two_depths_marks_each_path() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let (deep, shallow) = (b.reference(2, 0), b.reference(2, 0));
        let kind = b.typeof_(deep);
        let kind_id = kind.expr.node_id().index();
        let not = b.not(kind);
        let not_id = not.expr.node_id().index();
        let sum = b.bin(BinOp::Plus, not, shallow).unwrap();
        let sum_id = sum.expr.node_id().index();
        let mut statement = b.exp(sum);
        // The reference one level down: the path below `!` is not marked.
        assert_eq!(b.substitute(&mut statement, 2, 1, |b| b.reference(8, var::GLOBAL)), 1);
        assert!(b.rows[sum_id].has(flag::HAS_GLOBAL) && statement.row.has(flag::HAS_GLOBAL));
        assert!(!b.rows[not_id].has(flag::HAS_GLOBAL) && !b.rows[kind_id].has(flag::HAS_GLOBAL));
        // The sum and its two operands.
        assert_eq!(found(&mut b, &statement, flag::HAS_GLOBAL, &[]), (vec![Below::Global(8)], 3));
        // The reference three levels down.
        assert_eq!(b.substitute(&mut statement, 2, 1, |b| b.reference(9, var::GLOBAL)), 1);
        for id in [sum_id, not_id, kind_id, statement.stmt.node_id().index()] {
            assert!(b.rows[id].has(flag::HAS_GLOBAL), "row {id}");
        }
        assert_eq!(statement.row, b.statement_row(&statement.stmt));
        // The sum, the `!`, the `typeof` and the two references.
        assert_eq!(found(&mut b, &statement, flag::HAS_GLOBAL, &[]), (vec![Below::Global(9), Below::Global(8)], 5));
        assert!(b.path.is_empty() && b.depths.is_empty());
    }

    /// `g8();` (a call whose one argument is the unit value) and a
    /// `while (g8) {}` without a label, for the comparison with rows
    /// (`bir::j`, `replay::both`).
    pub(crate) fn unit_call_and_loop<'a>(b: &mut Builder<'a>) -> [S<'a>; 2] {
        let callee = b.reference(4, var::GLOBAL);
        let mark = b.mark();
        let unit = b.undefined(true);
        b.push(unit);
        let value = b.call(callee, mark, 0, false);
        let test = b.reference(5, var::GLOBAL);
        let body = effects(b, 1);
        [b.exp(value), b.while_(None, test, body)]
    }

    /// A node of a printed form without a row of its own reads row 0,
    /// which has no flag, so the descent stops at it. Every such node a
    /// constructor makes today is a leaf beside the operands: the digits
    /// under a negative literal, `Infinity` under one, the key of a
    /// member read that is no identifier, the `null` of a nullish test.
    /// Each is built here, and a global beside one is still found.
    #[test]
    fn a_node_without_a_row_is_a_leaf_of_a_printed_form() {
        use crate::js_ir::op::BigIntLit;
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        b.int(-3);
        b.number(&Number::BigInt(BigIntLit { positive: false, value: "7".into() })).unwrap();
        b.number(&Number::Float(FloatLit { f: "-1.5".into() })).unwrap();
        b.number(&Number::Float(FloatLit { f: "-inf".into() })).unwrap();
        // `g8[-1] == null`, and `0 - g8` written `-g8`.
        let object = b.reference(8, var::GLOBAL);
        let member = b.dot(object, "-1", None, false);
        assert!(matches!(&member.expr, Expression::ComputedMemberExpression(_)));
        let test = b.is_nullish(member);
        let statement = b.exp(test);
        assert_eq!(found(&mut b, &statement, BOTH, &[]), (vec![Below::Global(8)], 5));
        let (zero, global) = (b.int(0), b.reference(9, var::GLOBAL));
        let negated = b.bin(BinOp::Minus, zero, global).unwrap();
        assert!(matches!(&negated.expr, Expression::UnaryExpression(_)));
        let statement = b.exp(negated);
        assert_eq!(found(&mut b, &statement, BOTH, &[]), (vec![Below::Global(9)], 2));
    }

    /// A constructor that wrapped an operand in a node without a row
    /// would hide what the operand holds from the descent: a debug build
    /// refuses it where the node is attached.
    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "an operand without a row that is no leaf of a printed form")]
    fn an_operand_wrapped_in_a_node_without_a_row_is_refused() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let global = b.reference(8, var::GLOBAL);
        // `-(-g8)`: the inner negation gets no row.
        let inner = b.negation(global.expr);
        let outer = b.negation(inner);
        b.attach(outer, Row { flags: global.row.flags, kind: Kind::Bin, aux: BinOp::Minus as u8, payload: 0 });
    }

    /// A statement wider than any before it is descended without an
    /// allocation once the walk's stack was given room for the unit
    /// (`reserve_below`, one allocation); without the room its first
    /// descent grows the stack.
    #[test]
    fn the_descent_of_a_wide_statement_allocates_nothing_after_the_reservation() {
        fn wide<'a>(b: &mut Builder<'a>) -> S<'a> {
            let callee = b.reference(1, 0);
            let arguments = (0..10_000).map(|_| b.reference(8, var::GLOBAL)).collect();
            let value = call(b, callee, arguments);
            b.exp(value)
        }
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let statement = wide(&mut b);
        let reserved = allocation_counter::measure(|| b.reserve_below());
        assert_eq!(reserved.count_total, 1, "{reserved:?}");
        let descended = allocation_counter::measure(|| {
            assert_eq!(b.below(&statement, flag::HAS_GLOBAL, |_| false), 10_002);
        });
        assert_eq!(descended.count_total, 0, "{descended:?}");
        // The room is kept: a second reservation as large is free.
        let again = allocation_counter::measure(|| b.reserve_below());
        assert_eq!(again.count_total, 0, "{again:?}");
        // Without it, the first descent of a wide statement allocates.
        let mut b = Builder::new(&allocator);
        let statement = wide(&mut b);
        let grown = allocation_counter::measure(|| {
            b.below(&statement, flag::HAS_GLOBAL, |_| false);
        });
        assert!(grown.count_total > 0, "{grown:?}");
    }

    /// Stage `let variable = v0;`.
    fn stage_declaration<'a>(b: &mut Builder<'a>, variable: u32) {
        let value = b.reference(0, 0);
        let statement = b.declare(variable, 0, Some(value));
        b.stage(statement);
    }

    /// `v0; let v2 = v0; { let v3 = v0; { let v4 = v0; } v0; } if (v0) {
    /// let v5 = v0; } else { v0; } let v6 = v0;`: the declarations of the
    /// list and of the blocks among its statements, a block in a block
    /// too, in the order of print, each with the row that names its
    /// variable; the lists of the `if` are not read. Nine statements are
    /// read, as on rows (`bir::j`, the test of the same name), and a
    /// hole of a block is passed over.
    #[test]
    fn the_declarations_of_a_list_are_its_own_and_those_of_the_blocks_spliced_into_it() {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let innermost = b.stage_mark();
        stage_declaration(&mut b, 4);
        let innermost = b.list(innermost);
        let inner = b.stage_mark();
        stage_declaration(&mut b, 3);
        let block = b.block(innermost);
        b.stage(block);
        let value = b.reference(0, 0);
        let tail = b.exp(value);
        b.stage(tail);
        let inner = b.list(inner);
        let yes = b.stage_mark();
        stage_declaration(&mut b, 5);
        let yes = b.list(yes);
        let no = effects(&mut b, 1);
        let mark = b.stage_mark();
        let first = b.reference(0, 0);
        let first = b.exp(first);
        b.stage(first);
        stage_declaration(&mut b, 2);
        let block = b.block(inner);
        b.stage(block);
        let test = b.reference(0, 0);
        let branch = b.if_(test, yes, no);
        b.stage(branch);
        stage_declaration(&mut b, 6);
        let list = b.list(mark);
        let steps = b.steps;
        let mut found = Vec::new();
        let read = b.declarations(list, |b, statement, row| {
            assert_eq!(b.statement_row(statement), row);
            assert_eq!(row.kind, Kind::Declare);
            found.push(row.payload);
        });
        assert_eq!((found, read), (vec![2, 3, 4, 6], 9));
        assert_eq!(b.steps, steps, "a reader counts no step");
        // A statement taken out of the block leaves a hole, which is no
        // statement of it.
        let mut block = b.take(list, 2);
        let taken = b.take_from_block(&mut block, 0);
        assert_eq!(taken.row.payload, 3);
        let mark = b.stage_mark();
        b.stage(block);
        let list = b.list(mark);
        let mut found = Vec::new();
        let read = b.declarations(list, |_, _, row| found.push(row.payload));
        assert_eq!((found, read), (vec![4], 4));
    }

    /// The declarations of a list cost one read a statement at any depth
    /// of blocks in blocks and at any width: 1,000 and 10,000
    /// declarations in the list beside as many blocks nested in each
    /// other, a declaration in each. Nothing is allocated once the stack
    /// has the room of `reserve_below`, and the walk does not recurse.
    #[test]
    fn the_declarations_of_a_list_cost_one_read_a_statement_at_any_depth_and_width() {
        let mut reads = Vec::new();
        for depth in [1_000u32, 10_000] {
            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            let mut inner: Option<S<'_>> = None;
            for _ in 0..depth {
                let mark = b.stage_mark();
                stage_declaration(&mut b, 2);
                if let Some(block) = inner.take() {
                    b.stage(block);
                }
                let list = b.list(mark);
                inner = Some(b.block(list));
            }
            let mark = b.stage_mark();
            for _ in 0..depth {
                stage_declaration(&mut b, 3);
            }
            b.stage(inner.expect("a block"));
            let list = b.list(mark);
            b.reserve_below();
            let (mut found, mut read) = (0, 0);
            let allocations = allocation_counter::measure(|| {
                read = b.declarations(list, |_, _, _| found += 1);
            });
            assert_eq!(allocations.count_total, 0, "{allocations:?}");
            // In the list `depth` declarations and one block; in each
            // block one declaration, and one block in all but the last.
            assert_eq!((found, read), (2 * depth, 3 * depth));
            reads.push(read);
        }
        assert_eq!(reads[1], 10 * reads[0]);
    }
}
