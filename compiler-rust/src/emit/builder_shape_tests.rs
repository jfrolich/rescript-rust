//! Tests of the shaped literals (THREE_TREES 11.4, "T6c: the shaped
//! literals").
//!
//! The oracle form of `builder_tests.rs`, with two oracles more: one
//! description ([`T`]) is built as JS IR, through the builder and as rows of
//! `bir/j`. The builder's text must be the text of the legacy printer after
//! one reformat, and the opt-in printer's of the JS IR (`emit/build.rs`); its
//! flags, kinds and operands must be those of the rows. No expected text is
//! written down.
use super::super::builder::tests::{mode, replay::up_to, statements::{print_program, substitute, written}};
use super::super::builder::{Below, List, Reference, S, var};
use super::super::builder_program::{Case, fun};
use super::*;
use crate::bir::j::plain;
use crate::bir::j::rows::Rows;
use crate::bir::lower::js::Js;
use crate::bir::{
    Bir, JsPayload, NodeId as Node, PropertyKey as BirKey, RestField, TemplatePart, VarFlags, View,
};
use crate::ident::{Ident, IdentFlags};
use crate::js_ir::arena::{
    Expr, ExprKind, JsArena, JsDepsProgram, JsProgram, PropName, StmtKind, VarDecl,
};
use crate::js_ir::op::{IdentInfo, MutableFlag};
use crate::js_ir::{BinOp, CallInfo, ModulePathResolver, Number, RecordRestField};
use crate::lambda::lam_compat::LetKind;
use crate::lambda::lam_tag_info::{RecordInlinedTag, RecordTag};
use crate::name::Name;
use crate::parser::ast::MutableFlag as Mutable;
use crate::string_literal::StringLiteral;
use js_reformat::reformat;
use oxc_allocator::Allocator;

/// An expression, described once. Variable `i` is named `v<i>`.
#[derive(Clone, Debug)]
enum T {
    Var(u32, u8),
    Int(i32),
    Str(&'static str),
    Null,
    Undefined(bool),
    Call(Box<T>, Vec<T>),
    Cond(Box<T>, Box<T>, Box<T>),
    Seq(Box<T>, Box<T>),
    Length(Box<T>),
    Bin(BinOp, Box<T>, Box<T>),
    New(Box<T>, Vec<T>),
    Array(Vec<T>, u8),
    Object(Vec<(K, T)>),
    Block(TagInfo, Vec<T>),
    Some(Box<T>, bool),
    Spread(Box<T>),
    Await(Box<T>),
    Template(Vec<&'static str>, Vec<T>),
    Tagged(Box<T>, Vec<&'static str>, Vec<T>),
    Json(&'static str),
    Flat(Box<T>, Box<T>),
    Rest(Vec<&'static str>, Box<T>),
    /// A reference whose row has these flags too: for the builder alone.
    Flagged(u16),
}

/// A key of an object, described once.
#[derive(Clone, Copy, Debug)]
enum K {
    Name(&'static str),
    Symbol,
    Spread,
    RecordSpread,
}

fn v(index: u32) -> T {
    T::Var(index, 0)
}
fn b(t: T) -> Box<T> {
    Box::new(t)
}
fn call(f: T, args: Vec<T>) -> T {
    T::Call(b(f), args)
}
/// `v0()`: not pure.
fn effect() -> T {
    call(v(0), vec![])
}
const UNDEFINED: T = T::Undefined(false);
const UNIT: T = T::Undefined(true);

fn mutable(aux: u8) -> MutableFlag {
    [MutableFlag::Immutable, MutableFlag::Mutable, MutableFlag::NA][aux as usize]
}

/// The mutability a described block has: every value, by its size.
fn block_mutability(items: &[T]) -> u8 {
    (items.len() % 3) as u8
}

fn segment(text: &'static str) -> StringLiteral {
    StringLiteral::Valid {
        source: text.into(),
        semantic: text.into(),
    }
}

fn ident(index: u32) -> Ident {
    Ident::new(
        format!("v{index}").as_str(),
        index as i32 + 1,
        IdentFlags::NONE,
    )
}

fn legacy(t: &T, a: &mut JsArena) -> Expr {
    let list = |items: &[T], a: &mut JsArena| {
        let items: Vec<Expr> = items.iter().map(|t| legacy(t, a)).collect();
        a.expr_list(&items)
    };
    let kind = match t {
        T::Var(index, _) => ExprKind::Var(a.ident_id(ident(*index))),
        T::Int(i) => ExprKind::Number(a.number_id(Number::int(*i))),
        T::Str(s) => ExprKind::Str(a.str(s)),
        T::Null => ExprKind::Null,
        T::Undefined(unit) => ExprKind::Undefined { is_unit: *unit },
        T::Call(f, args) => {
            let (f, args) = (legacy(f, a), list(args, a));
            ExprKind::Call(f, args, a.call_id(CallInfo::default()))
        }
        T::Cond(c, x, y) => ExprKind::Cond(legacy(c, a), legacy(x, a), legacy(y, a)),
        T::Seq(x, y) => ExprKind::Seq(legacy(x, a), legacy(y, a)),
        T::New(f, args) => {
            let (f, args) = (legacy(f, a), list(args, a));
            ExprKind::New(f, Some(args))
        }
        T::Length(x) => ExprKind::Length(legacy(x, a), crate::js_ir::op::LengthObject::Array),
        T::Bin(op, x, y) => ExprKind::Bin(*op, legacy(x, a), legacy(y, a)),
        T::Array(items, aux) => ExprKind::Array(list(items, a), mutable(*aux)),
        T::Object(entries) => {
            let entries: Vec<_> = entries
                .iter()
                .map(|(key, value)| {
                    let key = match key {
                        K::Name(name) => PropName::Lit(a.str(name)),
                        K::Symbol => PropName::Symbol,
                        K::Spread => PropName::Spread,
                        K::RecordSpread => PropName::RecordSpread,
                    };
                    (key, legacy(value, a))
                })
                .collect();
            ExprKind::Object(a.prop_list(&entries))
        }
        T::Block(tag, items) => {
            let mutability = mutable(block_mutability(items));
            let items = list(items, a);
            ExprKind::CamlBlock(items, mutability, a.tag_id(tag.clone()))
        }
        T::Some(x, identity) => ExprKind::OptionalBlock(legacy(x, a), *identity),
        T::Spread(x) => ExprKind::Spread(legacy(x, a)),
        T::Await(x) => ExprKind::Await(legacy(x, a)),
        T::Template(segments, values) if values.is_empty() => {
            ExprKind::TemplateLiteral(a.template_id(segment(segments[0])))
        }
        T::Template(segments, values) => {
            let values = list(values, a);
            let segments = segments.iter().map(|s| segment(s)).collect();
            ExprKind::InterpolatedTemplate(a.segments_id(segments), values)
        }
        T::Tagged(tag, segments, values) => {
            let (tag, values) = (legacy(tag, a), list(values, a));
            let segments = segments.iter().map(|s| s.to_string()).collect();
            ExprKind::TaggedTemplate(tag, a.tagged_id(segments), values)
        }
        T::Json(text) => ExprKind::JsonLiteral(a.str(text)),
        T::Flat(f, args) => ExprKind::FlatCall(legacy(f, a), legacy(args, a)),
        T::Flagged(_) => unreachable!("no text of its own"),
        T::Rest(labels, x) => {
            let fields = labels
                .iter()
                .map(|label| RecordRestField {
                    label: label.to_string(),
                    ident: None,
                })
                .collect();
            let x = legacy(x, a);
            ExprKind::RecordRest(a.rest_id(fields), x)
        }
    };
    a.expr(kind)
}

fn pushed<'a>(items: &[T], b: &mut Builder<'a>) -> Mark {
    let mark = b.mark();
    for item in items {
        let item = built(item, b);
        b.push(item);
    }
    mark
}

fn built<'a>(t: &T, b: &mut Builder<'a>) -> J<'a> {
    match t {
        T::Var(index, known) => b.reference(*index, *known),
        T::Int(i) => b.int(*i),
        T::Str(s) => b.string(s, 0),
        T::Null => b.null(),
        T::Undefined(unit) => b.undefined(*unit),
        T::Call(f, args) => {
            let f = built(f, b);
            let mark = pushed(args, b);
            b.call(f, mark, 0, false)
        }
        T::New(f, args) => {
            let f = built(f, b);
            let mark = pushed(args, b);
            b.new_(f, mark)
        }
        T::Cond(c, x, y) => {
            let (c, x, y) = (built(c, b), built(x, b), built(y, b));
            b.cond(c, x, y)
        }
        T::Seq(x, y) => {
            let (x, y) = (built(x, b), built(y, b));
            b.seq(x, y)
        }
        T::Length(x) => {
            let x = built(x, b);
            b.length(x)
        }
        T::Bin(op, x, y) => {
            let (x, y) = (built(x, b), built(y, b));
            b.bin(*op, x, y)
        }
        T::Array(items, aux) => {
            let mark = pushed(items, b);
            b.array(mark, *aux)
        }
        T::Object(entries) => {
            let mark = b.mark();
            for (_, value) in entries {
                let value = built(value, b);
                b.push(value);
            }
            let keys = entries.iter().enumerate().map(|(at, (key, _))| match key {
                K::Name(_) => Key::Name(at as u32),
                K::Symbol => Key::Symbol,
                K::Spread => Key::Spread,
                K::RecordSpread => Key::RecordSpread,
            });
            let text = |at: u32| match entries[at as usize].0 {
                K::Name(name) => name,
                _ => unreachable!("a key without a name"),
            };
            b.object(mark, keys, text, 7)
        }
        T::Block(tag, items) => {
            let mark = pushed(items, b);
            b.block_literal(mark, tag, 5, block_mutability(items))
        }
        T::Some(x, identity) => {
            let x = built(x, b);
            b.optional(x, (!identity).then_some(OPTION))
        }
        T::Spread(x) => {
            let x = built(x, b);
            b.spread(x)
        }
        T::Await(x) => {
            let x = built(x, b);
            b.await_(x)
        }
        T::Template(segments, values) => {
            let mark = pushed(values, b);
            b.template(segments.iter().copied(), mark, 3)
        }
        T::Tagged(tag, segments, values) => {
            let tag = built(tag, b);
            let mark = pushed(values, b);
            b.tagged(tag, segments.iter().copied(), mark, 4)
        }
        T::Json(text) => b.json(text, 9),
        T::Flat(f, args) => {
            let (f, args) = (built(f, b), built(args, b));
            b.flat_call(f, args)
        }
        T::Flagged(flags) => {
            let mut value = b.reference(1, 0);
            value.row.flags |= flags;
            b.rows[value.expr.node_id().index()] = value.row;
            value
        }
        T::Rest(labels, x) => {
            let x = built(x, b);
            b.record_rest(x, labels.iter().copied(), 6)
        }
    }
}

/// The description as rows, written by the constructors the lowering uses.
/// `vars` holds the variables by their index.
fn rows(t: &T, b: &mut Bir, vars: &mut Vec<crate::bir::VarId>) -> Node {
    let list = |items: &[T], b: &mut Bir, vars: &mut Vec<_>| -> Vec<Node> {
        items.iter().map(|t| rows(t, b, vars)).collect()
    };
    let parts = |segments: &[&str], b: &mut Bir, tagged| {
        let parts: Vec<_> = segments
            .iter()
            .map(|text| {
                let raw = b.intern_text(text);
                TemplatePart {
                    raw,
                    cooked: Some(raw),
                }
            })
            .collect();
        b.template_info(&parts, tagged)
    };
    match t {
        T::Var(index, known) => {
            while vars.len() <= *index as usize {
                let at = vars.len() as u32;
                vars.push(b.new_var_id(Name::new(&format!("v{at}")), at));
            }
            let id = vars[*index as usize];
            if known & var::ASSIGNED != 0 {
                // The fact is the assignment's: one is built.
                let value = plain::int(b, 0);
                b.new_node(View::Assign { var: id, value }, 0);
                assert!(b.vars().flags(id).contains(VarFlags::ASSIGNED));
            }
            if known & var::GLOBAL != 0 {
                b.mark_js_global(id);
            }
            plain::node(b, View::Var { var: id }, 0)
        }
        T::Int(i) => plain::int(b, *i),
        T::Str(s) => plain::string(b, s),
        T::Null => plain::node(b, View::JNull, 0),
        T::Undefined(unit) => plain::node(b, View::JUndefined, u16::from(*unit)),
        T::Call(f, args) => {
            let (callee, args) = (rows(f, b, vars), list(args, b, vars));
            let info = b.js_info(JsPayload::Call(CallInfo::default()));
            plain::node(
                b,
                View::JCall {
                    callee,
                    args: &args,
                    info,
                },
                0,
            )
        }
        T::Cond(c, x, y) => {
            let (condition, then_, else_) = (rows(c, b, vars), rows(x, b, vars), rows(y, b, vars));
            plain::node(
                b,
                View::JCond {
                    condition,
                    then_,
                    else_,
                },
                0,
            )
        }
        T::Seq(x, y) => {
            let (x, y) = (rows(x, b, vars), rows(y, b, vars));
            plain::seq(b, x, y)
        }
        T::New(f, args) => {
            let (callee, args) = (rows(f, b, vars), list(args, b, vars));
            plain::node(
                b,
                View::JNew {
                    callee,
                    args: &args,
                },
                1,
            )
        }
        T::Length(x) => {
            let value = rows(x, b, vars);
            plain::node(b, View::JLength { value }, 0)
        }
        T::Bin(op, x, y) => {
            let (x, y) = (rows(x, b, vars), rows(y, b, vars));
            plain::bin(b, *op, x, y)
        }
        T::Array(items, aux) => {
            let values = list(items, b, vars);
            plain::node(b, View::JArray { values: &values }, u16::from(*aux))
        }
        T::Object(entries) => {
            let values: Vec<_> = entries
                .iter()
                .map(|(_, value)| rows(value, b, vars))
                .collect();
            let keys: Vec<_> = entries
                .iter()
                .map(|(key, _)| match key {
                    K::Name(name) => BirKey::Literal(b.intern_text(name)),
                    K::Symbol => BirKey::Symbol,
                    K::Spread => BirKey::Spread,
                    K::RecordSpread => BirKey::RecordSpread,
                })
                .collect();
            let info = b.object_info(&keys);
            plain::node(
                b,
                View::JObject {
                    values: &values,
                    info,
                },
                0,
            )
        }
        T::Block(tag, items) => {
            let values = list(items, b, vars);
            let info = b.js_info(JsPayload::Block(tag.clone()));
            plain::node(
                b,
                View::JBlockLit {
                    values: &values,
                    info,
                },
                u16::from(block_mutability(items)),
            )
        }
        T::Some(x, identity) => {
            let value = rows(x, b, vars);
            plain::node(b, View::JOptional { value }, u16::from(*identity))
        }
        T::Spread(x) => {
            let value = rows(x, b, vars);
            plain::node(b, View::JSpread { value }, 0)
        }
        T::Await(x) => {
            let value = rows(x, b, vars);
            plain::node(b, View::JAwait { value }, 0)
        }
        T::Template(segments, values) => {
            let values = list(values, b, vars);
            let info = parts(segments, b, false);
            plain::node(
                b,
                View::JTemplate {
                    values: &values,
                    info,
                },
                u16::from(values.is_empty()),
            )
        }
        T::Tagged(tag, segments, values) => {
            let (tag, values) = (rows(tag, b, vars), list(values, b, vars));
            let info = parts(segments, b, true);
            plain::node(
                b,
                View::JTagged {
                    tag,
                    values: &values,
                    info,
                },
                0,
            )
        }
        T::Json(text) => {
            let text = b.intern_text(text);
            plain::node(b, View::JJson { text }, 0)
        }
        T::Flat(f, args) => {
            let (callee, args) = (rows(f, b, vars), rows(args, b, vars));
            plain::node(b, View::JFlatCall { callee, args }, 0)
        }
        T::Flagged(_) => unreachable!("no row of its own"),
        T::Rest(labels, x) => {
            let value = rows(x, b, vars);
            let fields: Vec<_> = labels
                .iter()
                .map(|label| RestField {
                    name: b.intern_text(label),
                    binding: None,
                })
                .collect();
            let info = b.rest_info(fields);
            plain::node(b, View::JRecordRest { value, info }, 0)
        }
    }
}

/// The statement an expression is printed in.
#[derive(Clone, Copy, PartialEq)]
enum Place {
    Let,
    Throw,
    Exp,
}

/// `<t>` in the statement `place`, on variable `v9`, as the legacy printer writes it after one
/// reformat, and as the opt-in printer writes its JS IR.
fn texts(t: &T, place: Place, debug: bool) -> (String, String) {
    let (legacy, walked) = printed(t, place, debug);
    (reformat(&legacy, mode()).unwrap(), walked)
}

/// [`texts`] before the reformat, which refuses a text that is no program.
fn printed(t: &T, place: Place, debug: bool) -> (String, String) {
    let mut a = JsArena::default();
    let value = legacy(t, &mut a);
    let kind = match place {
        Place::Throw => StmtKind::Throw(value),
        Place::Exp => StmtKind::Exp(value),
        Place::Let => StmtKind::Variable(a.var_id(VarDecl {
            ident: ident(9),
            value: Some(value),
            property: LetKind::Strict,
            ident_info: IdentInfo::default(),
        })),
    };
    let statement = a.stmt(kind);
    let program = JsDepsProgram {
        program: JsProgram::new_in(vec![statement], vec![], a),
        modules: vec![],
        side_effect: None,
    };
    let resolver =
        ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
    // The file's frame is the program slice's: only the statement is compared.
    let framed = |text: &str| {
        let text = text
            .strip_suffix("/* No side effect */\n")
            .expect("the trailer")
            .trim_end();
        let text = text
            .trim_start_matches("\"use strict\";")
            .trim_start_matches("'use strict';");
        format!("{}\n", text.trim())
    };
    let printed = crate::js_ir::program_printer::print_deps_program_with_directives_and_options(
        &program,
        Some(&resolver),
        &[],
        debug,
        false,
        false,
    );
    let (walked, _) = crate::emit::emit(&program, &resolver, &[], debug, false, false).unwrap();
    (framed(&printed), framed(&walked))
}

/// `value` as [`texts`] frames it, printed from the builder's tree.
fn program<'a>(b: &mut Builder<'a>, value: J<'a>, place: Place) -> String {
    let statement = match place {
        Place::Throw => b.throw(value),
        Place::Exp => b.exp(value),
        Place::Let => b.declare(9, LetKind::Strict as u8, Some(value)),
    };
    text(b, statement)
}

fn text<'a>(b: &mut Builder<'a>, statement: S<'a>) -> String {
    let mark = b.stage_mark();
    b.stage(statement);
    let list = b.list(mark);
    let body = written(b, list);
    print_program(b, body, OPTION)
}

/// The variable of `Primitive_option`, after those of [`print_program`].
const OPTION: u32 = 10;

/// The kinds, `aux` and flags of the node, and of every operand below it that
/// this file's readers reach, are those of the row built from the same
/// description.
fn same_rows<'a>(b: &Builder<'a>, expr: &Expression<'a>, a: &Bir, node: Node, t: &T) {
    let (js, row) = (Rows::default(), b.row(expr));
    assert_eq!(row.kind, js.kind(a, node), "{t:?}");
    for (name, bit) in [
        ("PURE", flag::PURE),
        ("STRICT", flag::STRICT),
        ("DELAY_SAFE", flag::DELAY_SAFE),
        ("SUBEXPR", flag::SUBEXPR),
        ("DUPLICABLE", flag::DUPLICABLE),
    ] {
        assert_eq!(
            row.has(bit),
            js.has(a, node, bit),
            "{name} of a {:?} in {t:?}",
            row.kind
        );
    }
    let shaped = [
        Kind::Array,
        Kind::Object,
        Kind::BlockLit,
        Kind::Optional,
        Kind::Spread,
        Kind::Await,
        Kind::Template,
        Kind::Tagged,
        Kind::Json,
        Kind::FlatCall,
        Kind::RecordRest,
    ];
    if !shaped.contains(&row.kind) {
        return;
    }
    // That of an object says whether a spread in it can run a getter.
    let aux = match a.view(node) {
        View::JObject { info, .. } => {
            let crate::bir::JsPayload::Object(keys) = a.javascript(info) else { panic!("an object's keys") };
            u8::from(a.property_keys(*keys).contains(&crate::bir::PropertyKey::Spread))
        }
        _ => js.aux(a, node),
    };
    assert_eq!(row.aux, aux, "aux of a {:?} in {t:?}", row.kind);
    let arity = b.arity(expr);
    assert_eq!(
        arity,
        js.arity(a, node) as usize,
        "operands of a {:?} in {t:?}",
        row.kind
    );
    for index in 0..arity {
        let operand = js.operand(a, node, index as u32);
        match b.operand(expr, index) {
            Operand::Node(expr) => same_rows(b, expr, a, operand, t),
            Operand::Written(_) => unreachable!("no assignment is described"),
            Operand::Block(_) | Operand::Item { .. } => {
                unreachable!("no declared block is described")
            }
            Operand::Undefined { unit } => {
                assert_eq!(
                    js.kind(a, operand),
                    Kind::Undefined,
                    "operand {index} of {t:?}"
                );
                assert_eq!(
                    u8::from(unit),
                    js.aux(a, operand),
                    "operand {index} of {t:?}"
                );
            }
        }
    }
}

/// What is asserted of every form. Returns the text.
fn compare(t: &T, place: Place, debug: bool) -> String {
    let (expected, walked) = texts(t, place, debug);
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    b.debug = debug;
    let value = built(t, &mut b);
    assert_eq!(
        b.row(&value.expr),
        value.row,
        "the table row is the handle's"
    );
    let mut arena = Bir::for_rows();
    let node = rows(t, &mut arena, &mut Vec::new());
    same_rows(&b, &value.expr, &arena, node, t);
    let actual = program(&mut b, value, place);
    assert_eq!(expected, actual, "{t:?}");
    assert_eq!(walked, actual, "the walk of the JS IR: {t:?}");
    assert_eq!(reformat(&actual, mode()).unwrap(), actual, "a fixed point");
    actual
}

/// Every form in a declaration and in a `throw`, with and without the debug
/// name.
fn oracle(t: &T) {
    for place in [Place::Let, Place::Throw] {
        for debug in [false, true] {
            compare(t, place, debug);
        }
    }
}

/// Operands of every kind of flags: pure and duplicable, assigned, global,
/// literal, `null`, an effect, `undefined`, the unit value, a pure operand
/// that is not delay safe.
fn values() -> Vec<T> {
    vec![
        v(1),
        T::Var(5, var::ASSIGNED),
        T::Var(6, var::GLOBAL),
        T::Int(-1),
        T::Str("s"),
        T::Null,
        effect(),
        UNDEFINED,
        UNIT,
        T::Length(b(v(1))),
        T::Seq(b(v(1)), b(v(2))),
        T::Cond(b(v(1)), b(v(2)), b(v(4))),
    ]
}

/// Operands that print with a unary operator in front, which the left side of
/// `**` may not.
fn negatives() -> Vec<T> {
    vec![T::Await(b(v(1))), T::Json("-2"), T::Object(vec![])]
}

/// A form that begins a statement: an object there has parentheses, also
/// under an identity `Some`. (A statement without an effect is dropped by
/// the program, which is not the constructors'.)
#[test]
fn a_form_begins_an_expression_statement() {
    let object = || T::Object(vec![(K::Name("a"), v(1))]);
    let block = || T::Block(TagInfo::Extension, vec![v(1), v(2)]);
    for t in [
        T::Await(b(v(1))),
        T::Flat(b(v(0)), b(v(1))),
        T::Tagged(b(v(0)), vec!["a"], vec![]),
        T::Some(b(effect()), true),
        T::Array(vec![effect()], 0),
        call(T::Length(b(object())), vec![]),
        call(T::Length(b(block())), vec![]),
        call(T::Length(b(T::Some(b(object()), true))), vec![]),
        call(T::Length(b(T::Array(vec![v(1)], 0))), vec![]),
    ] {
        compare(&t, Place::Exp, false);
    }
}

#[test]
fn sizes() {
    assert_eq!(std::mem::size_of::<Shape>(), 16);
    assert_eq!(std::mem::size_of::<Omitted>(), 4);
    assert_eq!(std::mem::size_of::<Key>(), 8);
    assert_eq!(std::mem::size_of::<Operand<'_, '_>>(), 16);
    assert_eq!(std::mem::size_of::<Facts>(), 4);
    assert_eq!(std::mem::size_of::<Names<'_>>(), 24);
}

#[test]
fn arrays_print_as_both_printers_print_them() {
    oracle(&T::Array(vec![], 0));
    for value in values() {
        oracle(&T::Array(vec![value.clone()], 1));
        oracle(&T::Array(vec![v(1), value.clone()], 0));
        oracle(&T::Array(vec![T::Spread(b(value.clone()))], 0));
        oracle(&T::Array(
            vec![v(1), T::Spread(b(value)), T::Array(vec![UNDEFINED], 0)],
            2,
        ));
    }
}

#[test]
fn a_spread_is_an_argument_and_an_operand() {
    oracle(&call(v(0), vec![T::Spread(b(v(1)))]));
    oracle(&call(
        v(0),
        vec![v(1), T::Spread(b(T::Array(vec![v(2)], 0))), v(3)],
    ));
    oracle(&T::New(b(v(0)), vec![T::Spread(b(v(1)))]));
    oracle(&T::New(b(v(0)), vec![v(1), T::Spread(b(v(2)))]));
    // The unit value that is spread is written: only the bare one is not.
    oracle(&call(v(0), vec![T::Spread(b(UNIT))]));
}

#[test]
fn object_keys_are_identifiers_strings_or_computed() {
    let names = [
        "a",
        "a",
        "not-an-identifier",
        "0",
        "123",
        "default",
        "let",
        "",
        "__proto__",
        "__proto__",
        "é",
        "\\\"exotic\"",
        "\\\"with space\"",
        "a\"b",
    ];
    for name in names {
        for value in values() {
            oracle(&T::Object(vec![(K::Name(name), value)]));
        }
    }
    // Two keys of one name are both written, in the order given.
    oracle(&T::Object(
        names.iter().map(|name| (K::Name(name), v(1))).collect(),
    ));
    oracle(&T::Object(vec![]));
    // A key that is the name of its value.
    oracle(&T::Object(vec![(K::Name("v1"), v(1))]));
    oracle(&T::Object(vec![(K::Name("v1"), T::Some(b(v(1)), true))]));
}

#[test]
fn a_spread_of_an_object_is_an_entry() {
    for spread in [K::Spread, K::RecordSpread] {
        for value in values() {
            oracle(&T::Object(vec![(spread, value.clone())]));
            oracle(&T::Object(vec![
                (spread, v(1)),
                (K::Name("a"), value.clone()),
            ]));
            oracle(&T::Object(vec![
                (K::Name("a"), v(1)),
                (spread, value),
                (spread, v(2)),
            ]));
        }
    }
}

/// A symbol key, and an exotic `__proto__`, whose name is compared before its
/// quotes go (OCaml `js_dump_property.ml`, `property_key`): a plain key.
#[test]
fn a_symbol_and_an_exotic_proto_are_keys() {
    oracle(&T::Object(vec![(K::Name("a"), v(1)), (K::Symbol, T::Str("n"))]));
    oracle(&T::Object(vec![(K::Name("\\\"__proto__\""), v(1))]));
}

/// The forms of a block by the variants of the tag information: a variant
/// that is added has no arm here, and one that has no case below fails
/// [`every_variant_of_the_tag_information_has_a_case`].
fn variant(tag: &TagInfo) -> usize {
    match tag {
        TagInfo::Constructor(_) => 0,
        TagInfo::RecordInlined(_) => 1,
        TagInfo::Tuple => 2,
        TagInfo::PolyVar(_) => 3,
        TagInfo::Record(_) => 4,
        TagInfo::Module(_) => 5,
        TagInfo::ModuleExport(_) => 6,
        TagInfo::Extension => 7,
        TagInfo::Some => 8,
        TagInfo::SomeNotNested => 9,
        TagInfo::RecordExt { .. } => 10,
    }
}
const VARIANTS: usize = 11;

/// The same for the literal a constructor is tagged with.
fn literal_variant(tag: &VariantLiteralTag) -> usize {
    match tag {
        VariantLiteralTag::String(_) => 0,
        VariantLiteralTag::Int(_) => 1,
        VariantLiteralTag::Float(_) => 2,
        VariantLiteralTag::BigInt(_) => 3,
        VariantLiteralTag::Bool(_) => 4,
        VariantLiteralTag::Null => 5,
        VariantLiteralTag::Undefined => 6,
    }
}
const LITERALS: usize = 7;

fn literals() -> Vec<VariantLiteralTag> {
    use VariantLiteralTag as L;
    vec![
        L::String("A".into()),
        L::String("quo\"ted é".into()),
        L::Int(0),
        L::Int(-42),
        L::Int(4_294_967_297),
        L::Float("-1.5".into()),
        L::Float("2.".into()),
        L::Float("0x1.8".into()),
        L::Float("-0x1p-1".into()),
        L::Float("1_000.5".into()),
        L::Float("0e1".into()),
        L::Float("-007.5".into()),
        L::Float("0_00.5".into()),
        L::Float("1e400".into()),
        L::BigInt("-12345678901234567890".into()),
        L::BigInt("+0_012".into()),
        L::BigInt("0".into()),
        L::Bool(true),
        L::Bool(false),
        L::Null,
        L::Undefined,
    ]
}

fn constructor(name: &str, literal: VariantLiteralTag, tag_name: Option<&str>) -> TagInfo {
    let TagInfo::Constructor(mut tag) = TagInfo::constructor(name, 1) else {
        unreachable!()
    };
    tag.runtime.tag.literal = literal;
    tag.runtime.tag_name = tag_name.map(str::to_string);
    TagInfo::Constructor(tag)
}

fn fields(names: &[(&str, bool)]) -> Vec<(String, bool)> {
    names
        .iter()
        .map(|(name, optional)| (name.to_string(), *optional))
        .collect()
}

fn inlined(
    names: &[(&str, bool)],
    literal: Option<VariantLiteralTag>,
    tag_name: Option<&str>,
) -> TagInfo {
    let TagInfo::Constructor(tag) = constructor(
        "Inline",
        literal.clone().unwrap_or(VariantLiteralTag::Null),
        tag_name,
    ) else {
        unreachable!()
    };
    let runtime = if literal.is_some() {
        VariantBlock::Tagged(*tag.runtime)
    } else {
        VariantBlock::Untagged {
            tag: tag.runtime.tag,
            block_type: crate::types::VariantBlockType::Object,
        }
    };
    TagInfo::RecordInlined(Box::new(RecordInlinedTag {
        name: "Inline".into(),
        num_nonconst: 1,
        fields: fields(names),
        mutable_flag: Mutable::Immutable,
        runtime: Box::new(runtime),
    }))
}

fn exception(names: &[&str]) -> TagInfo {
    TagInfo::RecordExt {
        fields: names.iter().map(|name| name.to_string()).collect(),
        mutable_flag: Mutable::Mutable,
    }
}

fn array_record() -> TagInfo {
    TagInfo::Record(Box::new(RecordTag {
        fields: fields(&[("a", true), ("b", false)]),
        sparse: None,
        mutable_flag: Mutable::Immutable,
        array: true,
    }))
}

/// Four fields, of which the first, the third and the last are optional.
const FIELDS: [(&str, bool); 4] = [
    ("first", true),
    ("second", false),
    ("third", true),
    ("last", true),
];

/// Blocks of every form, each with operands that reach its rules.
fn blocks() -> Vec<(TagInfo, Vec<T>)> {
    let mut all = Vec::new();
    let pairs = |tag: TagInfo, all: &mut Vec<_>| {
        for value in values() {
            all.push((tag.clone(), vec![value.clone(), v(1)]));
            all.push((tag.clone(), vec![v(1), value]));
        }
    };
    pairs(TagInfo::Tuple, &mut all);
    pairs(TagInfo::Some, &mut all);
    pairs(TagInfo::SomeNotNested, &mut all);
    pairs(TagInfo::ModuleExport(vec![]), &mut all);
    all.push((TagInfo::Tuple, vec![v(1), T::Spread(b(v(2)))]));
    // A record of the declared fields, an array by its declaration, and one
    // whose names are not as many as its operands.
    pairs(
        TagInfo::record(fields(&[("a", true), ("b", true)]), Mutable::Immutable),
        &mut all,
    );
    pairs(array_record(), &mut all);
    pairs(TagInfo::ref_tag(), &mut all);
    all.push((TagInfo::ref_tag(), vec![UNDEFINED]));
    all.push((TagInfo::record(vec![], Mutable::Immutable), vec![]));
    let odd = [
        ("__proto__", true),
        ("123", false),
        ("a-b", true),
        ("default", false),
        ("\\\"exotic\"", false),
    ];
    all.push((
        TagInfo::record(fields(&odd), Mutable::Mutable),
        vec![v(1), v(2), UNIT, UNDEFINED, v(1)],
    ));
    // Which of the optional fields are left out: every choice.
    for choice in 0..1 << FIELDS.len() {
        let values = |absent: T| -> Vec<T> {
            (0..FIELDS.len())
                .map(|i| {
                    if choice >> i & 1 == 1 {
                        absent.clone()
                    } else {
                        v(i as u32)
                    }
                })
                .collect()
        };
        for absent in [UNDEFINED, UNIT] {
            all.push((
                TagInfo::record(fields(&FIELDS), Mutable::Immutable),
                values(absent.clone()),
            ));
            all.push((inlined(&FIELDS, None, None), values(absent.clone())));
            all.push((
                inlined(&FIELDS, Some(VariantLiteralTag::Int(3)), Some("kind")),
                values(absent),
            ));
        }
    }
    all.push((
        inlined(&FIELDS, Some(VariantLiteralTag::Null), None),
        vec![v(1)],
    ));
    for literal in literals() {
        all.push((constructor("A", literal.clone(), None), vec![v(1)]));
        all.push((
            constructor("A", literal.clone(), Some("custom-tag")),
            vec![UNDEFINED, v(2)],
        ));
        all.push((constructor("A", literal.clone(), Some("__proto__")), vec![]));
        all.push((
            inlined(&[("a", true)], Some(literal), None),
            vec![UNDEFINED],
        ));
    }
    pairs(
        constructor("Two", VariantLiteralTag::String("Two".into()), None),
        &mut all,
    );
    // A list cell, and the two sizes a cell has not.
    pairs(TagInfo::constructor("::", 1), &mut all);
    all.push((TagInfo::constructor("::", 1), vec![]));
    all.push((
        TagInfo::constructor("::", 1),
        vec![v(1), UNDEFINED, v(2), v(4)],
    ));
    pairs(TagInfo::poly_var("ignored"), &mut all);
    all.push((TagInfo::poly_var("ignored"), vec![T::Int(1)]));
    let module = ["default", "a-b", "value", "\\\"Foo\"", "'", "let"];
    let module = TagInfo::Module(module.iter().map(|name| name.to_string()).collect());
    all.push((
        module.clone(),
        vec![v(1), effect(), UNDEFINED, UNIT, v(2), v(4)],
    ));
    all.push((module, vec![v(1)]));
    pairs(TagInfo::Extension, &mut all);
    all.push((TagInfo::Extension, vec![T::Str("E")]));
    all.push((TagInfo::Extension, (0..12).map(|i| v(i % 5)).collect()));
    pairs(exception(&["message"]), &mut all);
    all.push((
        exception(&["__proto__", "123"]),
        vec![v(1), UNDEFINED, v(2), v(4)],
    ));
    all
}

#[test]
fn blocks_print_as_both_printers_print_them() {
    for (tag, operands) in blocks() {
        oracle(&T::Block(tag, operands));
    }
}

#[test]
fn every_variant_of_the_tag_information_has_a_case() {
    let (mut tags, mut tagged, mut inline) =
        ([false; VARIANTS], [false; LITERALS], [false; LITERALS]);
    for (tag, _) in blocks() {
        tags[variant(&tag)] = true;
        match &tag {
            TagInfo::Constructor(tag) => tagged[literal_variant(&tag.runtime.tag.literal)] = true,
            TagInfo::RecordInlined(tag) => {
                if let VariantBlock::Tagged(block) = &*tag.runtime {
                    inline[literal_variant(&block.tag.literal)] = true;
                }
            }
            _ => {}
        }
    }
    assert_eq!(tags, [true; VARIANTS]);
    assert_eq!((tagged, inline), ([true; LITERALS], [true; LITERALS]));
}

/// The rows of the forms, which the two printers do not show: the shape, the
/// ids of the lowering's pools, and what a constructor leaves out.
#[test]
fn a_shape_says_what_the_print_form_adds_and_leaves_out() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let tag = inlined(&FIELDS, Some(VariantLiteralTag::Int(3)), None);
    let value = built(&T::Block(tag, vec![UNIT, v(1), v(2), UNDEFINED]), &mut b);
    let shape = b.shape(value.row);
    assert_eq!(shape.info, 5);
    assert_eq!(
        (
            shape.leading,
            shape.trailing,
            shape.omitted,
            shape.exception
        ),
        (1, 0, 2, false)
    );
    assert_eq!(b.arity(&value.expr), 4);
    let Expression::ObjectExpression(node) = &value.expr else {
        panic!("an object")
    };
    assert_eq!(node.properties.len(), 3);
    assert!(matches!(
        b.operand(&value.expr, 0),
        Operand::Undefined { unit: true }
    ));
    assert!(matches!(
        b.operand(&value.expr, 3),
        Operand::Undefined { unit: false }
    ));
    for (index, variable) in [(1, 1), (2, 2)] {
        let Operand::Node(operand) = b.operand(&value.expr, index) else {
            panic!("a field")
        };
        assert_eq!(
            (b.row(operand).kind, b.row(operand).payload),
            (Kind::Var, variable)
        );
    }
    for (t, kind, payload) in [
        (T::Object(vec![(K::Name("a"), v(1))]), Kind::Object, 7),
        (T::Template(vec!["a"], vec![]), Kind::Template, 3),
        (T::Tagged(b_(v(0)), vec!["a"], vec![]), Kind::Tagged, 4),
        (T::Rest(vec!["a"], b_(v(0))), Kind::RecordRest, 6),
        (T::Json("1"), Kind::Json, 9),
    ] {
        let value = built(&t, &mut b);
        assert_eq!((value.row.kind, value.row.payload), (kind, payload));
    }
    b.clear();
    assert!(b.shapes.is_empty() && b.omitted.is_empty());
}
/// [`b`], where a builder has the name.
fn b_(t: T) -> Box<T> {
    Box::new(t)
}

/// A thrown exception block gets its field in the room it was built with, and
/// a shape of its own: the operands are read as before, and a node that
/// shares the first shape is not changed.
#[test]
fn a_thrown_exception_gets_its_stack_once() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let block = T::Block(TagInfo::Extension, vec![v(1), v(2)]);
    let value = built(&block, &mut b);
    let first = value.row.payload;
    let room = |value: &J<'_>| {
        let Expression::ObjectExpression(node) = &value.expr else {
            panic!("an object")
        };
        (node.properties.len(), node.properties.capacity())
    };
    assert_eq!(room(&value), (2, 3));
    let value = b.with_stack(value);
    assert_eq!(room(&value), (3, 3));
    assert_eq!(b.row(&value.expr), value.row);
    assert_eq!(
        (
            b.shapes[first as usize].trailing,
            b.shape(value.row).trailing
        ),
        (0, 1)
    );
    assert_eq!(b.arity(&value.expr), 2);
    let again = b.with_stack(value);
    assert_eq!(room(&again), (3, 3));
    // `throw` is where it happens, and only for the block itself.
    let some = T::Some(b_(block.clone()), true);
    assert!(compare(&block, Place::Throw, false).contains("new Error()"));
    assert!(!compare(&some, Place::Throw, false).contains("new Error()"));
    assert!(!compare(&block, Place::Let, false).contains("new Error()"));
}

#[test]
fn an_option_is_its_value_or_a_call_of_the_runtime() {
    for callee in [v(1), effect(), T::Length(b(effect()))] {
        oracle(&T::New(b(T::Some(b(callee), true)), vec![v(1)]));
    }
    for identity in [true, false] {
        for value in values() {
            oracle(&T::New(b(v(1)), vec![T::Some(b(value.clone()), identity)]));
            oracle(&T::Some(b(value.clone()), identity));
            oracle(&T::Length(b(T::Some(b(value.clone()), identity))));
            oracle(&T::Bin(
                BinOp::Plus,
                b(v(1)),
                b(T::Some(b(value.clone()), identity)),
            ));
            oracle(&call(T::Some(b(value), identity), vec![UNIT]));
        }
        oracle(&T::Some(b(T::Some(b(UNIT), false)), identity));
        oracle(&T::Length(b(T::Some(b(T::Object(vec![])), identity))));
    }
}

/// `oxc_codegen` reads the shape of the left operand of `**`; under a wrapper
/// the precedence it hands down has to do. The legacy printer writes the text
/// of a JSON literal at any level, and `-2 ** x` is no JavaScript: its own
/// expected text.
#[test]
fn the_base_of_a_power_has_its_parentheses_through_an_option() {
    for value in values().into_iter().chain(negatives()) {
        let some = |t: T| T::Some(b(t), true);
        for base in [value.clone(), some(value.clone()), some(some(value.clone()))] {
            let t = T::Bin(BinOp::Pow, b(base), b(v(1)));
            if matches!(value, T::Json(_)) {
                assert_eq!(printed(&t, Place::Let, false).1, "let v9 = (-2) ** v1;\n", "{t:?}");
            } else {
                compare(&t, Place::Let, false);
            }
        }
    }
}

#[test]
fn templates_print_their_segments_as_they_are_spelled() {
    for text in ["", "plain", "a\\n\\u{61} `", "é \n two lines", "\\`\\${"] {
        let text = if text.ends_with('`') {
            "a\\n\\u{61}"
        } else {
            text
        };
        oracle(&T::Template(vec![text], vec![]));
        oracle(&T::Tagged(b(v(0)), vec![text], vec![]));
        for value in values() {
            oracle(&T::Template(vec![text, "b"], vec![value.clone()]));
            oracle(&T::Template(vec!["", text, ""], vec![v(1), value.clone()]));
            oracle(&T::Tagged(b(v(0)), vec!["", text], vec![value]));
        }
    }
    // An escape a tag may be given and a literal may not.
    oracle(&T::Tagged(b(v(0)), vec!["\\unicode"], vec![]));
    oracle(&T::Tagged(b(effect()), vec!["a"], vec![]));
    oracle(&T::Tagged(
        b(T::Length(b(v(1)))),
        vec!["a", "b"],
        vec![v(2)],
    ));
}

/// Every text a literal copies is in the byte form the parser gives it
/// (`Ã©` for `é`) and is decoded: a key, a tag and the constructor's name,
/// a label, a segment, JSON.
#[test]
fn texts_in_the_byte_form_are_decoded() {
    let tag = VariantLiteralTag::String("Ã©".into());
    for t in [
        T::Object(vec![(K::Name("Ã©"), v(1))]),
        T::Object(vec![(K::Name("a Ã©"), v(1))]),
        T::Block(constructor("Ã©", tag.clone(), Some("k Ã©")), vec![v(1)]),
        T::Block(inlined(&[("a Ã©", true)], Some(tag), None), vec![v(1)]),
        T::Array(vec![T::Rest(vec!["a Ã©"], b(v(1)))], 0),
        T::Template(vec!["Ã©"], vec![]),
        T::Template(vec!["Ã©", "a Ã©"], vec![v(1)]),
        T::Tagged(b(v(0)), vec!["Ã©"], vec![]),
        T::Json("{\"Ã©\": \"Ã©\"}"),
    ] {
        oracle(&t);
        let text = compare(&t, Place::Let, true);
        assert!(text.contains('é') && !text.contains('Ã'), "{text}");
    }
}

#[test]
fn json_is_one_node_whatever_it_holds() {
    for text in [
        "null",
        "-1.5e3",
        "\"a\"",
        "[]",
        "[1, [2, {\"a\": [true]}]]",
        "{\"a\": 1, \"a\": {\"b-c\": \"é\"}}",
        "/a+/g",
    ] {
        oracle(&T::Json(text));
        // The legacy printer writes `-1.5e3.length`, which reads the length
        // before it negates; the tree has parentheses.
        if text != "-1.5e3" {
            oracle(&T::Length(b(T::Json(text))));
        }
        oracle(&T::Array(vec![T::Json(text), v(1)], 0));
    }
}

#[test]
fn await_flat_calls_and_record_rests_print_as_both_printers_print_them() {
    for value in values() {
        oracle(&T::Await(b(value.clone())));
        oracle(&T::Length(b(T::Await(b(value.clone())))));
        oracle(&T::Flat(b(value.clone()), b(T::Array(vec![v(1)], 0))));
        oracle(&T::Flat(b(v(0)), b(value.clone())));
        for labels in [
            vec![],
            vec!["a"],
            vec!["a", "with-dash", "__proto__", "default"],
        ] {
            // A declaration of one is a pattern (T6d): it stands in a list.
            // A comma is [`the_source_of_a_record_rest_is_one_argument`]'s.
            if !matches!(value, T::Seq(..)) {
                oracle(&T::Array(vec![T::Rest(labels, b(value.clone()))], 0));
            }
        }
        if !matches!(value, T::Seq(..)) {
            oracle(&T::Length(b(T::Rest(vec!["a"], b(value)))));
        }
    }
}

/// OCaml (`js_dump.ml:592`) and the legacy printer write the source of a
/// record rest at level 0, so that of a comma only the first part is the
/// argument: `rest(a, b)`. The builder writes a tree, whose argument is the
/// comma.
#[test]
fn the_source_of_a_record_rest_is_one_argument() {
    let t = T::Array(vec![T::Rest(vec!["a"], b(T::Seq(b(v(1)), b(v(2)))))], 0);
    let (legacy, actual) = texts(&t, Place::Let, false);
    assert!(legacy.contains("(v1, v2)") && actual.contains("((v1, v2))"));
}

/// What the constructors cannot be given, because the lowering, the parser or
/// the check of an external excludes it, is a defect of the caller.
#[test]
#[cfg(debug_assertions)]
fn what_has_no_form_is_a_defect() {
    const SPREAD: &str = "a spread that is no element or argument";
    let spread = || b(T::Spread(b(v(1))));
    let build = |t: &T, statement: bool| {
        let t = t.clone();
        std::panic::catch_unwind(move || {
            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            let value = built(&t, &mut b);
            if statement {
                b.exp(value);
            }
        })
        .map_err(|panic| {
            let text = panic.downcast_ref::<&str>().map(|text| text.to_string());
            text.or_else(|| panic.downcast_ref::<String>().cloned()).expect("a text")
        })
    };
    let polymorphic = "a polymorphic variant has a name and at most one value";
    let segments = "the segments of a template stand around its values";
    for (t, reason) in [
        (T::Some(spread(), true), SPREAD),
        (T::Some(spread(), false), SPREAD),
        (T::Await(spread()), SPREAD),
        (T::Spread(spread()), SPREAD),
        (T::Flat(spread(), b(v(1))), SPREAD),
        (T::Flat(b(v(1)), spread()), SPREAD),
        (T::Rest(vec!["a"], spread()), SPREAD),
        (T::Length(spread()), SPREAD),
        (T::Seq(b(v(1)), spread()), SPREAD),
        (T::Cond(b(v(1)), b(v(1)), spread()), SPREAD),
        (call(*spread(), vec![*spread()]), SPREAD),
        (T::New(spread(), vec![]), SPREAD),
        (T::Block(TagInfo::ref_tag(), vec![*spread()]), SPREAD),
        (T::Object(vec![(K::Name("a"), *spread())]), SPREAD),
        (T::Template(vec!["a", "b"], vec![*spread()]), SPREAD),
        (T::Tagged(b(v(0)), vec!["a", "b"], vec![*spread()]), SPREAD),
        (T::Tagged(spread(), vec!["a"], vec![]), SPREAD),
        (T::Bin(BinOp::Plus, b(v(1)), spread()), SPREAD),
        (T::Bin(BinOp::Plus, spread(), b(v(1))), SPREAD),
        (T::Bin(BinOp::Eq, b(T::Int(1)), b(v(1))), "an assignment to what is neither a name nor a member"),
        (T::Bin(BinOp::Bnot, b(v(1)), b(v(1))), "an operator of two operands"),
        (T::Block(TagInfo::poly_var("p"), vec![]), polymorphic),
        (T::Block(TagInfo::poly_var("p"), vec![v(1), v(2), v(3)]), polymorphic),
        (T::Template(vec!["a", "b"], vec![]), segments),
        (T::Tagged(b(v(0)), vec!["a"], vec![v(1)]), segments),
        (T::Json("{\"a\": }"), "the check of the external parsed this text"),
    ] {
        let panic = build(&t, false).expect_err("a defect");
        assert!(panic.contains(reason), "{t:?}: {panic}");
    }
    assert_eq!(build(&spread(), false), Ok(()));
    assert_eq!(build(&spread(), true), Err(SPREAD.to_string()));
}

/// `f()` says whether its one argument was the unit value.
#[test]
fn a_call_remembers_the_unit_argument_it_does_not_print() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let mut aux = |args| built(&call(v(0), args), &mut b).row.aux;
    assert_eq!(
        [
            aux(vec![UNIT]),
            aux(vec![]),
            aux(vec![UNDEFINED]),
            aux(vec![UNIT, UNIT])
        ],
        [1, 0, 0, 0]
    );
}

#[test]
fn a_copy_of_a_literal_without_operands_is_the_literal() {
    for t in [
        T::Json("[1, {\"a\": null}]"),
        T::Template(vec!["a\\n"], vec![]),
    ] {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let value = built(&t, &mut b);
        let copy = b.copy_leaf(&value.expr, 0);
        assert_eq!(copy.row, value.row);
        assert_ne!(copy.expr.node_id(), value.expr.node_id());
        assert_eq!(
            program(&mut b, copy, Place::Let),
            program(&mut b, value, Place::Let)
        );
    }
}

/// Every form that has an operand, over `n` operands drawn from `next`.
fn forms(next: &mut dyn FnMut() -> T) -> Vec<T> {
    vec![
        T::Array(vec![next(), T::Spread(b(next())), next()], 0),
        call(v(1), vec![T::Spread(b(next())), next()]),
        T::Object(vec![
            (K::Name("a"), next()),
            (K::Spread, next()),
            (K::Symbol, next()),
        ]),
        T::Block(TagInfo::Tuple, vec![next(), T::Spread(b(next()))]),
        T::Block(
            constructor("A", VariantLiteralTag::BigInt("-1".into()), None),
            vec![next(), next()],
        ),
        T::Block(
            inlined(&FIELDS, Some(VariantLiteralTag::Bool(true)), None),
            vec![next(), next(), UNIT, next()],
        ),
        T::Block(TagInfo::Extension, vec![next(), next()]),
        T::Some(b(next()), true),
        T::Some(b(next()), false),
        T::Await(b(next())),
        T::Template(vec!["", "", ""], vec![next(), next()]),
        T::Tagged(b(next()), vec!["", "", ""], vec![next(), next()]),
        T::Flat(b(next()), b(next())),
        T::Rest(vec!["a"], b(next())),
        T::Array(vec![T::Json("{\"a\": [1]}"), next()], 0),
    ]
}

/// The walks of the builder enter every operand of every form: a global in
/// any place marks the nodes above it, is found by the descent and by the
/// walk over references, and a variable there is replaced where it is.
#[test]
fn the_walks_reach_every_operand_of_every_form() {
    let mut count = 0;
    forms(&mut || {
        count += 1;
        v(1)
    });
    assert_eq!(count, 29);
    for at in 0..count {
        let mut next = 0;
        let made = forms(&mut || {
            next += 1;
            if next - 1 == at { v(8) } else { v(1) }
        });
        let holds: Vec<_> = made
            .iter()
            .filter(|t| format!("{t:?}").contains("Var(8"))
            .collect();
        let [t] = holds[..] else {
            panic!("one form draws operand {at}")
        };
        for throw in [false, true] {
            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            let value = built(t, &mut b);
            let mut found = 0;
            b.references(&value, |_, r| {
                found += u32::from(matches!(r, Reference::Var { variable: 8, .. }))
            });
            assert_eq!(found, 1, "{t:?}");
            assert!(!value.row.has(flag::HAS_GLOBAL));
            let mut statement = if throw { b.throw(value) } else { b.exp(value) };
            assert_eq!(
                substitute(&mut b, &mut statement, 8, 1, |b| b.reference(3, var::GLOBAL)),
                1,
                "{t:?}"
            );
            assert!(statement.row.has(flag::HAS_GLOBAL));
            let mut globals = Vec::new();
            b.below(&statement, flag::HAS_GLOBAL, |found| {
                globals.push(found);
                false
            });
            assert_eq!(globals, [Below::Global(3, 0)], "{t:?}");
            // The same form built over the global says the same.
            let mut next = 0;
            let direct = forms(&mut || {
                next += 1;
                if next - 1 == at {
                    T::Var(3, var::GLOBAL)
                } else {
                    v(1)
                }
            });
            let t = direct
                .iter()
                .find(|t| format!("{t:?}").contains("Var(3"))
                .unwrap();
            let value = built(t, &mut b);
            assert!(value.row.has(flag::HAS_GLOBAL), "{t:?}");
            let expected = if throw { b.throw(value) } else { b.exp(value) };
            assert_eq!(text(&mut b, statement), text(&mut b, expected));
        }
    }
}

/// A unit whose variable `n` is `v<n>`, which it calls by `.0[n]`.
struct Numbered(Vec<String>);
impl super::super::builder_seal::Unit for Numbered {
    fn name(&self, variable: u32) -> &str {
        &self.0[variable as usize]
    }
    fn label(&self, _: u32) -> &str {
        unreachable!("no label")
    }
    fn is_full_call(&self, _: u32) -> bool {
        false
    }
    fn this(&self, _: u32) -> Option<u32> {
        None
    }
    fn is_cons(&self, _: u32) -> bool {
        false
    }
    fn is_one(&self, _: crate::emit::builder_equal::Shared, left: u32, right: u32) -> bool {
        left == right
    }
}

type Over = for<'a> fn(&mut Builder<'a>, &mut dyn FnMut(&mut Builder<'a>) -> J<'a>) -> S<'a>;

/// The forms of the other slices a descent for a global meets, each over the
/// operands drawn from `next`, in the order they are read.
const OVER: [(&str, Over); 17] = [
    ("typeof", |b, next| { let v = next(b); let v = b.typeof_(v); b.exp(v) }),
    ("not", |b, next| { let v = next(b); let v = b.not(v); b.exp(v) }),
    ("bnot", |b, next| { let v = next(b); let v = b.bnot(v); b.exp(v) }),
    ("in", |b, next| { let (l, r) = (next(b), next(b)); let v = b.in_(l, r); b.exp(v) }),
    ("string append", |b, next| { let (l, r) = (next(b), next(b)); let v = b.str_append(l, r); b.exp(v) }),
    ("index", |b, next| { let (l, r) = (next(b), next(b)); let v = b.index(l, r); b.exp(v) }),
    ("a member no identifier names", |b, next| { let v = next(b); let v = b.dot(v, "a-b", None, false); b.exp(v) }),
    ("assignment to an item", |b, next| {
        let (object, index) = (next(b), next(b));
        let item = b.index(object, index);
        let value = next(b);
        let v = b.bin(BinOp::Eq, item, value);
        b.exp(v)
    }),
    ("assignment to a member no identifier names", |b, next| {
        let object = next(b);
        let member = b.dot(object, "a-b", None, false);
        let value = next(b);
        let v = b.bin(BinOp::Eq, member, value);
        b.exp(v)
    }),
    ("=== null", |b, next| { let (l, r) = (next(b), b.null()); let v = b.bin(BinOp::EqEqEq, l, r); b.exp(v) }),
    ("null ===", |b, next| { let (l, r) = (b.null(), next(b)); let v = b.bin(BinOp::EqEqEq, l, r); b.exp(v) }),
    ("new", |b, next| {
        let (callee, mark) = (next(b), b.mark());
        for _ in 0..2 {
            let argument = next(b);
            b.push(argument);
        }
        let v = b.new_(callee, mark);
        b.exp(v)
    }),
    ("range", |b, next| {
        let (init, end) = (next(b), next(b));
        b.for_range(None, 5, Some(init), up_to(end), List::EMPTY)
    }),
    ("range with a computed bound", |b, next| {
        let (init, end) = (next(b), next(b));
        let end = b.length(end);
        b.for_range(None, 5, Some(init), up_to(end), List::EMPTY)
    }),
    ("range over a variable", |b, next| {
        // No assignment writes a global, so the target is none.
        let (target, end) = (b.reference(1, 0), next(b));
        b.for_range_existing(None, target, up_to(end), List::EMPTY)
    }),
    ("for of", |b, next| { let v = next(b); b.for_of(None, 5, v, List::EMPTY, false) }),
    ("switch", |b, next| {
        let v = next(b);
        let mark = b.stage_mark();
        let body = b.block(List::EMPTY);
        b.stage(body);
        let clauses = b.list(mark);
        b.switch(v, std::iter::once(Case { test: Option::Some(Scalar::Int(1)), breaks: true }), clauses, 0, false)
    }),
];

/// The descent meets the globals of every form in the order of its operands,
/// and the one that is shadowed is written `globalThis.name`: that one and no
/// other, whichever it is.
#[test]
fn of_the_globals_of_a_form_only_the_one_that_is_shadowed_is_qualified() {
    // Descends into `make()`, for each global once as the shadowed one.
    fn check(name: &str, make: &dyn for<'a> Fn(&mut Builder<'a>) -> (S<'a>, u32)) -> u32 {
        let mut shadowed = 0;
        loop {
            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            let (statement, count) = make(&mut b);
            let mut met = Vec::new();
            b.below(&statement, flag::HAS_GLOBAL, |below| {
                met.push(below);
                below == Below::Global(100 + shadowed, 0)
            });
            assert_eq!(met, (0..count).map(|at| Below::Global(100 + at, 0)).collect::<Vec<_>>(), "{name}: in order");
            let mark = b.stage_mark();
            b.stage(statement);
            let list = b.list(mark);
            let variables = 100 + count;
            let list = b.seal(
                list,
                &Numbered((0..variables).map(|n| format!("v{n}")).collect()),
            );
            let body = b.statements_of(list);
            let written = print_program(&b, body, variables);
            for at in 0..count {
                let global = format!("v{}", 100 + at);
                assert!(written.contains(&global), "{name}: {written}");
                assert_eq!(written.contains(&format!("globalThis.{global}")), at == shadowed, "{name}: {written}");
            }
            shadowed += 1;
            if shadowed == count {
                return count;
            }
        }
    }
    let mut count = 0;
    for (name, over) in OVER {
        count += check(name, &|b| {
            let mut drawn = 0;
            let statement = over(b, &mut |b| {
                drawn += 1;
                b.reference(99 + drawn, var::GLOBAL)
            });
            (statement, drawn)
        });
    }
    assert_eq!(count, 27);
    for at in 0..forms(&mut || v(1)).len() {
        // Only the form in hand draws from 100 on.
        let mut drawn = 0;
        let made = forms(&mut || {
            drawn += 1;
            T::Var(drawn, var::GLOBAL)
        });
        let printed = format!("{:?}", made[at]);
        let own: Vec<u32> = (1..=drawn).filter(|global| printed.contains(&format!("Var({global}, {})", var::GLOBAL))).collect();
        let mut drawn = 0;
        let made = forms(&mut || {
            drawn += 1;
            if own.contains(&drawn) { T::Var(100 + drawn - own[0], var::GLOBAL) } else { v(1) }
        });
        let form = &made[at];
        count += check(&format!("{form:?}"), &|b| {
            let value = built(form, b);
            (b.exp(value), own.len() as u32)
        });
    }
    assert_eq!(count, 27 + 29);
}

/// The operand positions of [`OVER`] and of a copy hand on the flags a node
/// inherits.
#[test]
fn every_operand_of_the_other_forms_hands_its_flags_on() {
    for bit in [flag::HAS_FUN, flag::SEAL, flag::HAS_GLOBAL] {
        let mut count = 0;
        for (name, over) in OVER {
            let mut at = 0;
            loop {
                let allocator = Allocator::default();
                let mut b = Builder::new(&allocator);
                let mut drawn = 0;
                let statement = over(&mut b, &mut |b| {
                    drawn += 1;
                    built(&if drawn - 1 == at { T::Flagged(bit) } else { v(1) }, b)
                });
                assert_eq!(statement.row.flags & INHERITED, if at < drawn { bit } else { 0 }, "{name}: operand {at}");
                count += u32::from(at < drawn);
                at += 1;
                if at > drawn {
                    break;
                }
            }
        }
        assert_eq!(count, 27);
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let leaf = built(&T::Flagged(bit), &mut b);
        assert_eq!(b.copy_leaf(&leaf.expr, 0).row.flags & INHERITED, bit);
        let member = b.dot(leaf, "a", None, false);
        assert_eq!(b.copy_members(&member.expr, 0, |_| {}).row.flags & INHERITED, bit);
        let leaf = b.reference(1, 0);
        assert_eq!(b.copy_leaf(&leaf.expr, 0).row.flags & INHERITED, 0);
    }
}

/// The body of a function is not below its node: whatever flags it has, the
/// literal has `HAS_FUN` and no other, as a method too.
#[test]
fn a_function_has_no_flag_of_its_body() {
    for bit in [0, flag::HAS_FUN, flag::SEAL, flag::HAS_GLOBAL] {
        for form in [0, fun::METHOD] {
            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            let value = built(&T::Flagged(bit), &mut b);
            let mark = b.stage_mark();
            let statement = b.exp(value);
            assert_eq!(statement.row.flags & INHERITED, bit);
            b.stage(statement);
            let body = b.list(mark);
            let literal = b.function(0, [6, 7].into_iter(), form, None, body);
            assert_eq!(literal.row.flags & INHERITED, flag::HAS_FUN);
        }
    }
}

/// A function literal, a global and a node the seal rewrites are announced
/// by every form over them: the descents are pruned by the flags.
#[test]
fn every_form_inherits_what_the_descents_look_for() {
    for bit in [flag::HAS_FUN, flag::SEAL, flag::HAS_GLOBAL] {
        for at in 0..29 {
            let mut next = 0;
            let made = forms(&mut || {
                next += 1;
                if next - 1 == at {
                    T::Flagged(bit)
                } else {
                    v(1)
                }
            });
            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            for t in made {
                let holds = format!("{t:?}").contains("Flagged");
                let row = built(&t, &mut b).row;
                assert_eq!(row.flags & INHERITED, if holds { bit } else { 0 }, "{t:?}");
            }
        }
    }
}

/// A substitution reads a JSON literal as one node: a step, and none of its
/// parts, among which a regular expression is no node of the builder.
#[test]
fn a_substitution_does_not_enter_json() {
    for text in ["/a+/g", "[1, {\"a\": [null, true]}]"] {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let value = built(&T::Array(vec![v(8), T::Json(text)], 0), &mut b);
        let mut statement = b.exp(value);
        let before = (b.steps, b.nodes());
        assert_eq!(substitute(&mut b, &mut statement, 8, 1, |b| b.reference(1, 0)), 1);
        // The statement, the array, the literal and the reference.
        assert_eq!(b.steps - before.0 - (b.nodes() - before.1) as u64, 4);
        let value = built(&T::Array(vec![v(1), T::Json(text)], 0), &mut b);
        let direct = b.exp(value);
        assert_eq!(self::text(&mut b, statement), self::text(&mut b, direct));
    }
}

/// Two nodes of one builder are the same to every reader: kind, `aux`,
/// the flags `kept`, what the shape says, and the operands in order.
fn same_nodes<'a>(
    b: &Builder<'a>,
    left: &Expression<'a>,
    right: &Expression<'a>,
    kept: u16,
    t: &T,
) {
    let (l, r) = (b.row(left), b.row(right));
    assert_eq!(
        (l.kind, l.aux, l.flags & kept),
        (r.kind, r.aux, r.flags & kept),
        "{t:?}"
    );
    if l.kind == Kind::BlockLit {
        let facts = |row| {
            let shape = b.shape(row);
            (
                shape.info,
                shape.omitted,
                shape.leading,
                shape.trailing,
                shape.exception,
            )
        };
        assert_eq!(facts(l), facts(r), "{t:?}");
    } else {
        assert_eq!(l.payload, r.payload, "{t:?}");
    }
    match (l.kind, left, right) {
        (Kind::Call, Expression::CallExpression(left), Expression::CallExpression(right)) => {
            assert_eq!(left.arguments.len(), right.arguments.len(), "{t:?}");
            for (left, right) in left.arguments.iter().zip(&right.arguments) {
                same_nodes(b, argument_value(left), argument_value(right), kept, t);
            }
        }
        (Kind::BlockLit | Kind::Optional | Kind::Spread | Kind::Object, ..) => {
            assert_eq!(b.arity(left), b.arity(right), "{t:?}");
            for index in 0..b.arity(left) {
                match (b.operand(left, index), b.operand(right, index)) {
                    (Operand::Node(left), Operand::Node(right)) => {
                        same_nodes(b, left, right, kept, t)
                    }
                    (Operand::Undefined { unit: left }, Operand::Undefined { unit: right }) => {
                        assert_eq!(left, right, "operand {index} of {t:?}")
                    }
                    _ => panic!("operand {index} of {t:?} is written in one of the two"),
                }
            }
        }
        (Kind::Var | Kind::Undefined | Kind::Number, ..) => {}
        (kind, ..) => panic!("a {kind:?} in {t:?}"),
    }
}

/// OCaml decides when it prints whether an optional field and the one
/// argument of a call are written, so a substitution gives what building over
/// the replacement gives: the text, the rows and the operands.
#[test]
fn a_substitution_gives_what_a_direct_build_gives() {
    let record = || TagInfo::record(fields(&FIELDS), Mutable::Immutable);
    let tagged = || inlined(&FIELDS, Some(VariantLiteralTag::Int(3)), Some("kind"));
    let two = || TagInfo::record(fields(&[("a", true), ("b", false)]), Mutable::Immutable);
    // Each over what is replaced, and the number of references to it.
    type Over<'t> = (u32, Box<dyn Fn(T) -> T + 't>);
    let over: Vec<Over<'_>> = vec![
        // The reviewed cases.
        (1, Box::new(|x| T::Block(two(), vec![x, v(2)]))),
        (1, Box::new(|x| T::Some(b(x), false))),
        (1, Box::new(|x| call(v(0), vec![x]))),
        // Several fields, among them the required one.
        (
            4,
            Box::new(|x| T::Block(record(), vec![x.clone(), x.clone(), x.clone(), x])),
        ),
        (
            2,
            Box::new(|x| T::Block(tagged(), vec![x.clone(), v(1), v(2), x])),
        ),
        (
            1,
            Box::new(|x| T::Block(record(), vec![v(1), x, v(2), v(2)])),
        ),
        // Fields left out before, between and after.
        (
            1,
            Box::new(|x| T::Block(record(), vec![UNIT, v(1), x, UNDEFINED])),
        ),
        (
            1,
            Box::new(|x| T::Block(record(), vec![x, v(1), UNIT, UNDEFINED])),
        ),
        (
            1,
            Box::new(|x| T::Block(tagged(), vec![UNDEFINED, v(1), UNIT, x])),
        ),
        (
            2,
            Box::new(|x| T::Block(tagged(), vec![x.clone(), v(1), UNIT, x])),
        ),
        // A field beside a reference further down, and a block in a block.
        (
            2,
            Box::new(|x| T::Block(two(), vec![x.clone(), call(v(0), vec![x])])),
        ),
        (
            3,
            Box::new(|x| {
                let inner = T::Block(record(), vec![x.clone(), v(1), UNIT, x.clone()]);
                T::Block(two(), vec![inner, x])
            }),
        ),
        // Forms that write the operand whatever it is.
        (
            1,
            Box::new(|x| T::Block(two(), vec![T::Some(b(x), true), v(2)])),
        ),
        (1, Box::new(|x| T::Block(TagInfo::Extension, vec![v(1), x]))),
        (1, Box::new(|x| T::Object(vec![(K::Name("a"), x)]))),
        (2, Box::new(|x| call(v(0), vec![x.clone(), x]))),
        (1, Box::new(|x| call(v(0), vec![T::Spread(b(x))]))),
        // A callee, and an argument of a call that is an argument.
        (2, Box::new(|x| call(x.clone(), vec![x]))),
        (1, Box::new(|x| call(v(0), vec![call(v(1), vec![x])]))),
        (1, Box::new(|x| T::Some(b(T::Some(b(x), false)), false))),
    ];
    for (uses, over) in &over {
        for by in [UNDEFINED, UNIT, v(2), T::Var(3, var::GLOBAL), T::Int(1)] {
            let t = over(v(8));
            // All at once, and one reference a call.
            for each in [*uses, 1] {
                for throw in [false, true] {
                    let allocator = Allocator::default();
                    let mut b = Builder::new(&allocator);
                    let value = built(&t, &mut b);
                    let mut statement = if throw { b.throw(value) } else { b.exp(value) };
                    for _ in 0..uses / each {
                        let replaced =
                            substitute(&mut b, &mut statement, 8, each, |b| built(&by, b));
                        assert_eq!(replaced, each, "{t:?}");
                    }
                    assert_eq!(substitute(&mut b, &mut statement, 8, 1, |b| b.null()), 0, "{t:?}");
                    let value = built(&over(by.clone()), &mut b);
                    let direct = if throw { b.throw(value) } else { b.exp(value) };
                    let (left, right) = (statement.value().unwrap(), direct.value().unwrap());
                    // Of a global, which is not delay safe, only the flags the
                    // substitution writes.
                    let kept = if matches!(by, T::Var(_, var::GLOBAL)) {
                        INHERITED
                    } else {
                        u16::MAX
                    };
                    same_nodes(&b, left, right, kept, &t);
                    assert_eq!(statement.row.flags & kept, direct.row.flags & kept, "{t:?}");
                    assert_eq!(
                        text(&mut b, statement),
                        text(&mut b, direct),
                        "{t:?} by {by:?}"
                    );
                }
            }
        }
    }
}

/// A shape that two blocks may share is not changed, and two substitutions
/// in one block add up.
#[test]
fn a_field_left_out_later_gets_a_shape_of_its_own() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let tag = || TagInfo::record(fields(&FIELDS), Mutable::Immutable);
    let t = T::Block(tag(), vec![v(7), v(1), v(8), v(2)]);
    let value = built(&t, &mut b);
    let first = b.shape(value.row);
    let mut statement = b.exp(value);
    assert_eq!(substitute(&mut b, &mut statement, 8, 1, |b| b.undefined(true)), 1);
    assert_eq!(
        substitute(&mut b, &mut statement, 7, 1, |b| b.undefined(false)),
        1
    );
    assert_eq!(b.shapes[0], first);
    let t = T::Block(tag(), vec![UNDEFINED, v(1), UNIT, v(2)]);
    let value = built(&t, &mut b);
    same_nodes(&b, statement.value().unwrap(), &value.expr, u16::MAX, &t);
    let direct = b.exp(value);
    assert_eq!(text(&mut b, statement), text(&mut b, direct));
}

/// A block of n optional fields, all replaced by one call: a step for the
/// statement and the block, one per reference and one per field left out.
#[test]
fn a_substitution_of_every_field_is_linear() {
    for n in [1_000, 10_000] {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let mark = b.mark();
        for _ in 0..n {
            let value = b.reference(8, 0);
            b.push(value);
        }
        let value = b.block_literal(mark, &record_of(n), 0, 0);
        let mut statement = b.exp(value);
        let before = (b.steps, b.nodes());
        assert_eq!(
            substitute(&mut b, &mut statement, 8, n as u32, |b| b.undefined(false)),
            n as u32
        );
        // What `make` builds is counted by its constructor.
        let steps = b.steps - before.0 - (b.nodes() - before.1) as u64;
        assert_eq!(steps, 2 + 2 * n as u64);
        let block = statement.value().unwrap();
        assert_eq!(b.arity(block), n);
        assert!(
            (0..n)
                .all(|index| matches!(b.operand(block, index), Operand::Undefined { unit: false }))
        );
    }
}

/// A copy that renames nothing.
struct Same;
impl super::super::builder_copy::Fresh for Same {
    fn enter(&mut self, _: u32) {}
    fn leave(&mut self) {}
    fn site(&mut self, _: super::super::builder_copy::Named, _: u32) -> u32 {
        0
    }
    fn wrapped(&mut self) {}
    fn counter(&mut self, _: u32) {}
    fn variable(&mut self, source: u32) -> u32 {
        source
    }
    fn label(&mut self, source: u32) -> u32 {
        source
    }
    fn this(&self, _: u32) -> Option<u32> {
        None
    }
    fn function(&mut self, source: u32, _: Option<u32>) -> u32 {
        source
    }
}

/// A copy of a block keeps which fields are left out when they are
/// `undefined`, and which were; the original is not touched by a substitution
/// in the copy.
#[test]
fn a_copy_of_a_block_keeps_its_optional_fields() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let mark = b.mark();
    let (first, second, third) = (b.reference(8, 0), b.undefined(false), b.int(1));
    [first, second, third].into_iter().for_each(|value| b.push(value));
    let original = b.block_literal(mark, &record_of(3), 0, 0);
    let copy = b.copy(&original.expr, &mut Same);
    assert_eq!((copy.row, b.arity(&copy.expr)), (original.row, 3));
    let mut statement = b.exp(copy);
    assert_eq!(substitute(&mut b, &mut statement, 8, 1, |b| b.undefined(false)), 1);
    let copy = statement.value().unwrap();
    assert!(matches!(b.operand(copy, 0), Operand::Undefined { unit: false }));
    assert!(matches!(b.operand(copy, 1), Operand::Undefined { unit: false }));
    assert!(matches!(b.operand(&original.expr, 0), Operand::Node(_)));
    // One node each, the third field's and the block's.
    let mut references = 0;
    assert_eq!(b.release(original, |_| references += 1), 3);
    assert_eq!(references, 1);
}

/// The module of a `Some` that is a call is a variable: it prints by the name
/// the unit gives it, in a copy too.
#[test]
fn a_some_and_its_copy_name_the_module_they_are_given() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let value = b.reference(1, 0);
    let some = b.optional(value, Some(7));
    let copy = b.copy(&some.expr, &mut Same);
    assert_eq!(copy.row, some.row);
    let unit = b.undefined(true);
    let empty = b.optional(unit, Some(OPTION));
    for (value, expected) in
        [(some, "v7.some(v1);\n"), (copy, "v7.some(v1);\n"), (empty, "Primitive_option.some();\n")]
    {
        let statement = b.exp(value);
        assert_eq!(text(&mut b, statement), expected);
    }
}

/// A literal of `n` parts, and what it has beside them: how many operands a
/// part is, and how many operands there are that are no part.
type Wide = for<'a, 'x> fn(&mut Builder<'a>, usize, &'x TagInfo) -> J<'a>;

fn operands<'a>(b: &mut Builder<'a>, n: usize) -> Mark {
    let mark = b.mark();
    for index in 0..n {
        // Every other one is left out where its field is optional.
        let operand = if index % 2 == 0 {
            b.reference(1, 0)
        } else {
            b.undefined(false)
        };
        b.push(operand);
    }
    mark
}

const WIDE: [(&str, usize, usize, Wide); 7] = [
    ("array", 1, 0, |b, n, _| {
        let mark = operands(b, n);
        b.array(mark, 0)
    }),
    ("object", 1, 0, |b, n, _| {
        let mark = operands(b, n);
        b.object(mark, (0..n as u32).map(Key::Name), |_| "name", 0)
    }),
    ("block", 1, 0, |b, n, tag| {
        let mark = operands(b, n);
        b.block_literal(mark, tag, 0, 0)
    }),
    ("constructor", 1, 0, |b, n, _| {
        let mark = operands(b, n);
        b.block_literal(mark, &TagInfo::Extension, 0, 0)
    }),
    ("template", 1, 0, |b, n, _| {
        let mark = operands(b, n);
        b.template(std::iter::repeat_n("text", n + 1), mark, 0)
    }),
    ("tagged", 1, 1, |b, n, _| {
        let tag = b.reference(1, 0);
        let mark = operands(b, n);
        b.tagged(tag, std::iter::repeat_n("text", n + 1), mark, 0)
    }),
    ("record rest", 0, 1, |b, n, _| {
        let value = b.reference(1, 0);
        b.record_rest(value, std::iter::repeat_n("name", n), 0)
    }),
];

fn record_of(n: usize) -> TagInfo {
    TagInfo::record(
        (0..n).map(|i| (format!("field{i}"), true)).collect(),
        Mutable::Immutable,
    )
}

/// One step a node and one a part, at 1,000 and at 10,000 operands, and
/// nothing allocated outside the arena once the builder is warm.
#[test]
fn a_wide_literal_costs_its_parts_and_no_allocation() {
    for (name, each, other, wide) in WIDE {
        let tags = [1_000, 10_000].map(record_of);
        let mut steps = [0; 2];
        for (at, n) in [1_000, 10_000].into_iter().enumerate() {
            let allocator = Allocator::with_capacity(64 << 20);
            let mut b = Builder::new(&allocator);
            b.reserve(2 * n + 4, n);
            b.reserve_shapes(2, n);
            // The scratch text grows to its longest name.
            b.text.reserve(32);
            let allocations = allocation_counter::measure(|| {
                let value = wide(&mut b, n, &tags[at]);
                assert_eq!(b.arity(&value.expr), each * n + other);
            });
            assert_eq!(allocations.count_total, 0, "{name} of {n}: {allocations:?}");
            assert_eq!(b.nodes(), each * n + other + 1);
            steps[at] = b.steps - other as u64;
        }
        let part = 1 + each as u64;
        assert_eq!(steps, [1_000 * part + 1, 10_000 * part + 1], "{name}");
    }
}

/// The operands of a wide block with every other field left out are read back
/// by their index.
#[test]
fn the_operands_of_a_wide_block_are_read_by_index() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let tag = record_of(1_000);
    let mark = operands(&mut b, 1_000);
    let value = b.block_literal(mark, &tag, 0, 0);
    for index in 0..1_000 {
        let left_out = matches!(
            b.operand(&value.expr, index),
            Operand::Undefined { unit: false }
        );
        assert_eq!(left_out, index % 2 == 1);
    }
}

/// A level of each form around the one below it.
type Level = for<'a> fn(&mut Builder<'a>, J<'a>) -> J<'a>;

const DEEP: [(&str, u64, Level); 9] = [
    ("array", 2, |b, value| {
        let mark = b.mark();
        b.push(value);
        b.array(mark, 0)
    }),
    ("object", 2, |b, value| {
        let mark = b.mark();
        b.push(value);
        b.object(mark, std::iter::once(Key::Name(0)), |_| "name", 0)
    }),
    ("block", 2, |b, value| {
        let mark = b.mark();
        b.push(value);
        b.block_literal(mark, &TagInfo::Extension, 0, 0)
    }),
    ("template", 2, |b, value| {
        let mark = b.mark();
        b.push(value);
        b.template(["a", "b"].into_iter(), mark, 0)
    }),
    ("spread", 3, |b, value| {
        let value = b.spread(value);
        let mark = b.mark();
        b.push(value);
        b.array(mark, 0)
    }),
    ("some", 1, |b, value| b.optional(value, None)),
    ("runtime some", 1, |b, value| b.optional(value, Some(OPTION))),
    ("await", 1, |b, value| b.await_(value)),
    ("record rest", 2, |b, value| {
        b.record_rest(value, ["a"].into_iter(), 0)
    }),
];

/// A nest costs its levels: 10,000 deep, ten times a thousand, without
/// recursion and without an allocation outside the arena; and the walk over
/// what it holds reads each level once.
#[test]
fn a_nest_costs_its_levels_at_any_depth() {
    for (name, cost, level) in DEEP {
        let mut counts = [(0, 0); 2];
        for (at, depth) in [1_000, 10_000].into_iter().enumerate() {
            let allocator = Allocator::with_capacity(64 << 20);
            let mut b = Builder::new(&allocator);
            b.reserve(3 * depth + 4, 4);
            b.reserve_shapes(depth, 0);
            b.text.reserve(32);
            let mut value = Some(b.reference(1, 0));
            let allocations = allocation_counter::measure(|| {
                for _ in 0..depth {
                    value = value.take().map(|value| level(&mut b, value));
                }
            });
            assert_eq!(
                allocations.count_total, 0,
                "{name}, {depth} deep: {allocations:?}"
            );
            let read = b.references(value.as_ref().unwrap(), |_, _| {});
            counts[at] = (b.steps - 1, u64::from(read) - 1);
        }
        assert_eq!(counts[0].0, cost * 1_000, "{name}: steps");
        assert_eq!(counts[1], (counts[0].0 * 10, counts[0].1 * 10), "{name}");
        assert!(counts[0].1 <= 2 * 1_000, "{name}: {} reads", counts[0].1);
    }
}
