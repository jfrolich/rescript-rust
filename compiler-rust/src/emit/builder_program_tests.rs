//! The statements, functions, raw JavaScript and JSX of the builder. Their
//! text for the programs the JS IR holds is compared by
//! `builder_file_tests.rs`; here is what a program of the JS IR does not
//! show: a form an operand gets later, the walks, the marks and the costs.
use super::super::builder::tests::replay::{Operands, effects, found, inherited_by, listed, referenced, up_to, walk};
use super::super::builder::tests::statements::{open_lists, substitute, substitute_below};
use super::super::builder::{Below, Builder, J, Kind, List, MISPLACED_SPREAD, Row, S, flag, var};
use super::super::builder_file::File;
use super::super::builder_seal::Unit;
use super::super::builder_jsx::{Element, jsx};
use super::super::builder_program::{Arrow, Bound, Case, Imported, Raw, fun};
use super::super::builder_shape::{Key, Scalar};
use super::super::{Unsupported, raw::RawContext};
use crate::js_ir::ForDirection;
use crate::js_ir::op::{BinOp, Kind as Module};
use crate::lambda::TagInfo;
use oxc_allocator::Allocator;
use oxc_ast::ast::{Expression, ForStatementInit, Statement};

const BOTH: u16 = flag::HAS_FUN | flag::HAS_GLOBAL;

/// The text of `statement`, variable `n` named `v<n>`, without the comment at
/// the end. A label is named `l<id>`.
fn text<'a>(b: &mut Builder<'a>, mut statement: S<'a>) -> Result<String, Unsupported> {
    b.write_label(&mut statement.stmt, |id| Names.label(id));
    open_lists(b, &mut statement.stmt);
    let mark = b.stage_mark();
    b.stage(statement);
    let list = b.list(mark);
    printed(b, list)
}

/// The text of `list`, whose statements are in print form.
fn printed(b: &mut Builder<'_>, list: List) -> Result<String, Unsupported> {
    let names: Vec<_> = (0..100).map(|n| format!("v{n}")).collect();
    let (text, _) = b.print(list, &File::default(), names.iter().map(String::as_str), None, None)?;
    Ok(text.trim_end().trim_end_matches("/* No side effect */").trim_end().to_string())
}

/// An operand by what it is.
#[derive(Clone, Copy, Debug, PartialEq)]
enum V {
    Int,
    Var,
    Global,
    Str,
    Dot,
    Imported,
    Module,
    Seq,
    Named,
    Undefined,
    Unit,
    Raw,
    Some,
}

const VALUES: [V; 13] =
    [V::Int, V::Named, V::Var, V::Global, V::Str, V::Dot, V::Imported, V::Module, V::Seq, V::Undefined, V::Unit, V::Raw, V::Some];

fn value<'a>(b: &mut Builder<'a>, v: V) -> J<'a> {
    match v {
        V::Int => b.int(7),
        V::Var => b.reference(1, 0),
        V::Global => b.reference(2, var::GLOBAL),
        V::Str => b.string("div", 11),
        V::Dot => {
            let object = b.reference(1, 0);
            b.dot(object, "Item", None, false)
        }
        V::Imported => b.qualified(3, &Module::Ml, Some("make"), Imported { import: 5, member: 0 }, 0),
        V::Module => b.qualified(3, &Module::Ml, None, Imported { import: 6, member: 0 }, 0),
        V::Seq => {
            let (first, second) = (b.reference(1, 0), b.reference(1, 0));
            b.seq(first, second)
        }
        V::Named => b.named("name", true),
        V::Undefined => b.undefined(false),
        V::Unit => b.undefined(true),
        V::Raw => raw(b, "a + b", false),
        V::Some => {
            let inner = b.reference(1, 0);
            b.optional(inner, None)
        }
    }
}

/// Raw JavaScript with a variable of its own.
fn raw<'a>(b: &mut Builder<'a>, code: &str, statement: bool) -> J<'a> {
    let variable = 50 + b.raws.len() as u32;
    b.raw(code, 0, statement, variable)
}

/// The variable a substitution replaces.
const LATER: u32 = 40;

/// One operand of a form: its value, or a reference a substitution replaces.
type Operand = for<'a> fn(&mut Builder<'a>, V) -> J<'a>;
fn later<'a>(b: &mut Builder<'a>, _: V) -> J<'a> {
    b.reference(LATER, 0)
}

type Form = for<'a> fn(&mut Builder<'a>, Operand, V) -> S<'a>;

fn one_child(key: bool, spread: bool) -> Element {
    Element { children: Some(1), spread, key, multi: false, fragment: false }
}

/// Every place a form of this slice has for an operand, by name. The operand
/// is the special one, what else the form holds is not.
const FORMS: [(&str, Form); 22] = [
    ("range: first value", |b, operand, v| {
        let (init, end) = (operand(b, v), b.int(9));
        b.for_range(Some(1), 5, Some(init), up_to(end), List::EMPTY)
    }),
    ("range: first value, computed bound", |b, operand, v| {
        let (init, end) = (operand(b, v), b.reference(6, 0));
        let end = b.length(end);
        b.for_range(None, 5, Some(init), up_to(end), List::EMPTY)
    }),
    ("range: bound", |b, operand, v| {
        let (init, end) = (b.int(0), operand(b, v));
        b.for_range(Some(1), 5, Some(init), up_to(end), List::EMPTY)
    }),
    ("range: both", |b, operand, v| {
        let (init, end) = (operand(b, v), operand(b, v));
        b.for_range(None, 5, Some(init), up_to(end), List::EMPTY)
    }),
    ("range without a first value: bound", |b, operand, v| {
        let end = operand(b, v);
        b.for_range(None, 5, None, up_to(end), List::EMPTY)
    }),
    ("range over a variable: bound", |b, operand, v| {
        let (target, end) = (b.reference(5, var::ASSIGNED), operand(b, v));
        let bound = Bound { end, direction: ForDirection::Downto, finish: 90 };
        b.for_range_existing(Some(2), target, bound, List::EMPTY)
    }),
    ("range: inside the bound and the body", |b, operand, v| {
        let (init, end) = (b.int(0), operand(b, v));
        let end = b.length(end);
        let body = one(b, operand, v);
        b.for_range(Some(1), 5, Some(init), up_to(end), body)
    }),
    ("for of", |b, operand, v| {
        let iterable = operand(b, v);
        let body = one(b, operand, v);
        b.for_of(Some(1), 5, iterable, body, false)
    }),
    ("for await of", |b, operand, v| {
        let iterable = operand(b, v);
        b.for_of(None, 5, iterable, List::EMPTY, true)
    }),
    ("switch", |b, operand, v| {
        let scrutinee = operand(b, v);
        let mark = b.stage_mark();
        for _ in 0..3 {
            let body = one(b, operand, v);
            let block = b.block(body);
            b.stage(block);
        }
        let actions = b.list(mark);
        let cases = [(Some(Scalar::Int(1)), true), (Some(Scalar::String("a")), false), (None, false)];
        let cases = cases.map(|(test, breaks)| Case { test, breaks });
        b.switch(scrutinee, cases.into_iter(), actions, 0, true)
    }),
    ("try", |b, operand, v| {
        let (body, handler, finaliser) = (one(b, operand, v), one(b, operand, v), one(b, operand, v));
        b.try_(body, Some((5, handler)), Some(finaliser))
    }),
    ("rest", |b, operand, v| {
        let source = operand(b, v);
        b.rest(5, 0, [("a", Some(6)), ("not-a-name", Some(7))].into_iter(), source)
    }),
    ("expression statement", |b, operand, v| {
        let value = operand(b, v);
        b.exp(value)
    }),
    ("element: tag", |b, operand, v| {
        let tag = operand(b, v);
        element(b, tag, |_| {}, Element { children: None, ..one_child(false, false) })
    }),
    ("element: spread alone", |b, operand, v| {
        let (tag, spread) = (b.string("p", 0), operand(b, v));
        element(b, tag, |b| b.push(spread), Element { children: None, ..one_child(false, true) })
    }),
    ("element: spread, child and key", |b, operand, v| {
        let tag = b.string("p", 0);
        let operands = [operand(b, v), operand(b, v), operand(b, v)];
        element(b, tag, |b| operands.into_iter().for_each(|x| b.push(x)), one_child(true, true))
    }),
    ("element: two children", |b, operand, v| {
        let tag = b.string("p", 0);
        let children = [operand(b, v), operand(b, v)];
        let shape = Element { children: Some(2), multi: true, ..one_child(false, false) };
        element(b, tag, |b| children.into_iter().for_each(|x| b.push(x)), shape)
    }),
    ("fragment", |b, operand, v| {
        let (tag, child) = (operand(b, v), operand(b, v));
        element(b, tag, |b| b.push(child), Element { fragment: true, ..one_child(false, false) })
    }),
    ("element: value", |b, operand, v| {
        let (tag, value) = (b.string("p", 0), operand(b, v));
        let (callee, mark) = (b.named("jsx", false), b.mark());
        b.push(tag);
        b.push(value);
        let shape = Element { children: None, ..one_child(false, false) };
        let element = b.jsx(callee, mark, shape, [Key::Name(0)].into_iter(), |_| "data-x", 0);
        b.exp(element)
    }),
    ("element: callee", |b, operand, v| {
        let (callee, mark) = (operand(b, v), b.mark());
        let tag = b.string("p", 0);
        b.push(tag);
        let shape = Element { children: None, ..one_child(false, false) };
        let element = b.jsx(callee, mark, shape, std::iter::empty(), |_| "", 0);
        b.exp(element)
    }),
    ("element in a child", |b, operand, v| {
        let inner = operand(b, v);
        let (tag, callee) = (b.string("i", 0), b.named("jsx", false));
        let mark = b.mark();
        b.push(tag);
        b.push(inner);
        let child = b.jsx(callee, mark, one_child(false, false), std::iter::empty(), |_| "", 0);
        let child = b.optional(child, None);
        let tag = b.string("p", 0);
        element(b, tag, |b| b.push(child), one_child(false, false))
    }),
    ("block", |b, operand, v| {
        let list = one(b, operand, v);
        b.block(list)
    }),
];

/// The list of the one statement `operand;`.
fn one<'a>(b: &mut Builder<'a>, operand: Operand, v: V) -> List {
    let mark = b.stage_mark();
    let value = operand(b, v);
    let statement = b.exp(value);
    b.stage(statement);
    b.list(mark)
}

/// `jsx(tag, ...);` of the operands `push` pushes after the tag.
fn element<'a>(b: &mut Builder<'a>, tag: J<'a>, push: impl FnOnce(&mut Builder<'a>), shape: Element) -> S<'a> {
    let (callee, mark) = (b.named("jsx", false), b.mark());
    b.push(tag);
    push(b);
    let element = b.jsx(callee, mark, shape, std::iter::empty(), |_| "", 0);
    b.exp(element)
}

/// A unit whose variable `n` is `v<n>`, and spelled as a component is unless
/// it is variable 3. A label is named `l<id>`.
struct Names;
impl Unit for Names {
    fn name(&self, variable: u32) -> &str {
        if variable == 3 { "v3" } else { "V" }
    }
    fn label(&self, label: u32) -> &str {
        ["l0", "l1", "l2", "l3"][label as usize]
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

/// The text of `statement` in print form.
fn sealed_text<'a>(b: &mut Builder<'a>, statement: S<'a>) -> Result<String, Unsupported> {
    let mark = b.stage_mark();
    b.stage(statement);
    let list = b.list(mark);
    let list = b.seal(list, &Names)?;
    printed(b, list)
}

/// What a statement is once it is sealed: its text, or why it has none, the
/// rows its readers read, and what the descents find in it.
type Sealed = (Result<String, Unsupported>, Row, Option<(Option<u32>, Kind)>, Option<u32>, Vec<Below>);

fn sealed<'a>(b: &mut Builder<'a>, mut statement: S<'a>) -> Sealed {
    assert_eq!(statement.row, b.statement_row(&statement.stmt), "the table row is the handle's");
    let mut holds = found(b, &statement, BOTH, &[]).0;
    for index in 0..b.bodies(&statement) as usize {
        let list = b.take_body(&mut statement, index);
        let inner: Vec<_> = (0..list.len()).map(|at| b.take(list, at)).collect();
        let mark = b.stage_mark();
        for inner in inner {
            holds.extend(found(b, &inner, BOTH, &[]).0);
            b.stage(inner);
        }
        let list = b.list(mark);
        b.set_body(&mut statement, index, list);
    }
    let (row, range, finish) = (statement.row, b.range_of(&statement), b.finish_of(&statement));
    let text = sealed_text(b, statement);
    (text, row, range, finish, holds)
}

/// The lesson of T6c: a form that depends on an operand is the same whether
/// the operand is there when it is built or is put there by a substitution.
#[test]
fn a_form_is_the_same_when_its_operand_comes_later() {
    let allocator = Allocator::default();
    let mut texts = std::collections::BTreeSet::new();
    for (name, form) in FORMS {
        for v in VALUES {
            for preserve in [false, true] {
                let mut b = Builder::new(&allocator);
                b.preserve = preserve;
                let statement = form(&mut b, value, v);
                let expected = sealed(&mut b, statement);
                let mut b = Builder::new(&allocator);
                b.preserve = preserve;
                let mut statement = form(&mut b, later, v);
                let replaced = substitute_below(&mut b, &mut statement, LATER, &|b| value(b, v));
                assert!(replaced > 0, "{name}");
                assert_eq!(sealed(&mut b, statement), expected, "{name}: {v:?}, preserve {preserve}");
                texts.insert(expected.0.expect("nothing is refused"));
            }
        }
    }
    // The values make different forms: a bound that is computed or not, a tag
    // JSX can name or not.
    assert!(texts.len() > 150, "{}", texts.len());
    for expected in [
        "l1: for (let v5 = 0, v90 = v1.Item; v5 <= v90; ++v5) {}",
        "l1: for (let v5 = 0; v5 <= v3.make; ++v5) {}",
        "l1: for (let v5 = 0; v5 <= name; ++v5) {}",
        "for (; v5 <= name; ++v5) {}",
        "l1: for (let v5 = (v1, v1); v5 <= 9; ++v5) {}",
        "for (let v90 = v1.Item; v5 <= v90; ++v5) {}",
        "l2: for (let v90 = v1.Item; v5 >= v90; --v5) {}",
        "<v1.Item />;",
        "jsx(7, {});",
        "<p key={v1.Item} {...v1.Item}>",
        "((a + b));",
    ] {
        assert!(texts.iter().any(|text| text.starts_with(expected)), "{expected}: {texts:#?}");
    }
}

/// JSX spreads one object, which `Element::spread` says, and no key or child.
#[test]
fn a_spread_among_the_keys_or_children_of_an_element_is_a_defect() {
    for (spread_key, children) in [(true, None), (false, Some(1))] {
        let build = move |misplaced: bool| {
            std::panic::catch_unwind(move || {
                let allocator = Allocator::default();
                let mut b = Builder::new(&allocator);
                let (callee, mark, tag, value) = (b.named("jsx", false), b.mark(), b.string("p", 0), b.reference(1, 0));
                let value = if misplaced { b.spread(value) } else { value };
                b.push(tag);
                b.push(value);
                let shape = Element { children, ..one_child(false, false) };
                b.jsx(callee, mark, shape, spread_key.then_some(Key::Name(0)).into_iter(), |_| "a", 0);
            })
        };
        assert!(build(false).is_ok());
        let panic = build(true).expect_err("a defect");
        let text = panic.downcast_ref::<String>().map(String::as_str).or(panic.downcast_ref::<&str>().copied());
        assert_eq!(text, Some(MISPLACED_SPREAD));
    }
}

/// JSX has no attribute for `[Symbol.for("name")]`: the element stays a call.
#[test]
fn a_symbol_among_the_props_is_no_jsx() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    b.preserve = true;
    let (callee, mark, tag, value) = (b.named("jsx", false), b.mark(), b.string("p", 0), b.int(7));
    b.push(tag);
    b.push(value);
    let shape = Element { children: None, ..one_child(false, false) };
    let mut element = b.jsx(callee, mark, shape, std::iter::once(Key::Symbol), |_| "", 0);
    assert!(!element.row.has(flag::JSX));
    assert!(!b.write_element(&mut element.expr, 0, |_| true));
    let statement = b.exp(element);
    assert_eq!(text(&mut b, statement).unwrap(), "jsx(\"p\", { [Symbol.for(\"name\")]: 7 });");
}

/// A sequence as a value, a key and a child of JSX has the parentheses OCaml
/// writes (`js_dump.ml:1084`, at level one), which `oxc_codegen` leaves out. A
/// spread and an argument have them from `oxc_codegen`.
#[test]
fn a_sequence_in_a_container_of_jsx_is_in_parentheses() {
    let allocator = Allocator::default();
    let mut contained = 0;
    for preserve in [false, true] {
        for (name, form) in FORMS.iter().filter(|(name, _)| name.starts_with("element") || *name == "fragment") {
            let mut b = Builder::new(&allocator);
            b.preserve = preserve;
            let statement = form(&mut b, value, V::Seq);
            let written = sealed_text(&mut b, statement).unwrap();
            let container = !["element: tag", "element: callee", "element: spread alone"].contains(name);
            assert_eq!(written.contains("{(v1, v1)}"), preserve && container, "{name}: {written}");
            assert_eq!(b.raws.len() % 2, 0);
            contained += b.raws.len() / 2;
            let parsed = oxc_parser::Parser::new(&allocator, &written, oxc_span::SourceType::jsx()).parse();
            assert!(parsed.diagnostics.is_empty(), "{name}: {written}");
        }
    }
    // A child each of two forms, a child and a key, two children, a value.
    assert_eq!(contained, 7);
}

/// With fewer uses than references the others stay, also when the form is
/// decided again.
#[test]
fn a_substitution_stops_at_its_uses_inside_a_loop() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let mut statement = FORMS.iter().find(|(name, _)| *name == "range: both").unwrap().1(&mut b, later, V::Dot);
    assert_eq!(substitute(&mut b, &mut statement, LATER, 1, |b| value(b, V::Dot)), 1);
    assert_eq!(b.range_of(&statement), Some((Some(5), Kind::Var)));
    assert_eq!(text(&mut b, statement).unwrap(), "for (let v5 = v1.Item; v5 <= v40; ++v5) {}");
}

/// A sequence before a bound that is not computed is in parentheses, whichever
/// of the two comes later: OCaml's `let i = g(), 1` is no JavaScript. The text
/// is parsed: one declaration, whose value calls `g` once, and no call in what
/// is computed each turn.
#[test]
fn a_sequence_before_a_simple_bound_is_one_value_computed_once() {
    use oxc_ast::ast::Statement as Parsed;
    fn sequence<'a>(b: &mut Builder<'a>) -> J<'a> {
        let (callee, mark) = (b.reference(1, 0), b.mark());
        let call = b.call(callee, mark, 0, false);
        let one = b.int(1);
        b.seq(call, one)
    }
    let allocator = Allocator::default();
    for (init_later, bound) in [(false, None), (true, None), (false, Some(V::Var)), (true, Some(V::Var))] {
        let mut b = Builder::new(&allocator);
        let init = if init_later { b.reference(LATER, 0) } else { sequence(&mut b) };
        let end = if bound.is_some() { b.reference(LATER + 1, 0) } else { b.reference(2, 0) };
        let mut statement = b.for_range(None, 5, Some(init), up_to(end), List::EMPTY);
        if init_later {
            assert_eq!(substitute(&mut b, &mut statement, LATER, 1, sequence), 1);
        }
        if bound.is_some() {
            assert_eq!(substitute(&mut b, &mut statement, LATER + 1, 1, |b| b.reference(2, 0)), 1);
        }
        let text = text(&mut b, statement).unwrap();
        assert_eq!(text, "for (let v5 = (v1(), 1); v5 <= v2; ++v5) {}");
        let parsed = oxc_parser::Parser::new(&allocator, &text, oxc_span::SourceType::mjs()).parse();
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let [Parsed::ForStatement(node)] = parsed.program.body.as_slice() else { panic!("{text}") };
        let Some(ForStatementInit::VariableDeclaration(first)) = &node.init else { panic!("{text}") };
        let [declared] = first.declarations.as_slice() else { panic!("one variable: {text}") };
        let value = declared.init.as_ref().unwrap().without_parentheses();
        let Expression::SequenceExpression(value) = value else { panic!("{text}") };
        assert!(matches!(value.expressions.as_slice(), [Expression::CallExpression(_), Expression::NumericLiteral(_)]));
        let Some(Expression::BinaryExpression(test)) = &node.test else { panic!("{text}") };
        assert!(matches!((&test.left, &test.right), (Expression::Identifier(_), Expression::Identifier(_))));
    }
}

/// A member read that a name takes the place of (the field of a record rest) is
/// no computed bound any more: OCaml replaces the read before it writes the
/// loop, which then has no variable for its bound (`js_dump.ml`, `ForRange`). A
/// call stays computed. Keeping the variable fails every row but the last.
#[test]
fn a_bound_that_becomes_a_name_is_read_on_each_turn() {
    use super::super::builder::Parameters;
    use super::super::builder_copy::Released;
    struct Fields;
    impl<'a> Parameters<'a> for Fields {
        fn replaces(&self, row: Row) -> bool {
            row.kind == Kind::Dot
        }
        fn in_order(&self) -> bool {
            true
        }
        fn replaced(&mut self, b: &mut Builder<'a>, _: &Expression<'a>) -> Option<J<'a>> {
            Some(b.reference(2, 0))
        }
        fn truth(&mut self, _: &Builder<'a>, _: &Expression<'a>) -> Option<bool> {
            None
        }
        fn released(&mut self, _: Released) {
            unreachable!("nothing is dropped")
        }
    }
    let allocator = Allocator::default();
    for (label, existing, called, expected) in [
        (None, false, false, "for (let v5 = 0; v5 <= v2; ++v5) {}"),
        (Some(1), false, false, "for (let v5 = 0; v5 <= v2; ++v5) {}"),
        (None, true, false, "for (; v5 <= v2; ++v5) {}"),
        (Some(1), true, false, "for (; v5 <= v2; ++v5) {}"),
        (None, false, true, "v90 = v2()"),
    ] {
        let mut b = Builder::new(&allocator);
        let object = b.reference(1, 0);
        let mut end = b.dot(object, "size", None, false);
        if called {
            let mark = b.mark();
            end = b.call(end, mark, 0, false);
        }
        let mut statement = if existing {
            let target = b.reference(5, 0);
            b.for_range_existing(label, target, up_to(end), List::EMPTY)
        } else {
            let init = b.int(0);
            b.for_range(label, 5, Some(init), up_to(end), List::EMPTY)
        };
        assert_eq!(b.substitute_parameters(&mut statement, &mut Fields), 1);
        let kind = if called { Kind::Call } else { Kind::Var };
        assert_eq!(b.range_of(&statement), Some((Some(5), kind)));
        assert_eq!(b.finish_of(&statement).is_some(), called);
        let text = text(&mut b, statement).unwrap();
        assert!(text.contains(expected), "{expected}: {text}");
        assert_eq!(text.contains("v90"), called, "{text}");
    }
}

/// A bound that is a global is read on each turn, until a walk says that it
/// prints as `globalThis.name`: OCaml has that member read before it writes the
/// loop and computes it once (`js_pass_external_shadow.ml`). Leaving the bound in
/// the test fails every row.
#[test]
fn a_bound_that_is_read_from_global_this_is_computed_once() {
    let allocator = Allocator::default();
    for (label, existing) in [(None, false), (Some(1), false), (None, true), (Some(1), true)] {
        for qualified in [false, true] {
            let mut b = Builder::new(&allocator);
            let end = b.reference(2, var::GLOBAL);
            let mut statement = if existing {
                let target = b.reference(5, 0);
                b.for_range_existing(label, target, up_to(end), List::EMPTY)
            } else {
                let init = b.int(0);
                b.for_range(label, 5, Some(init), up_to(end), List::EMPTY)
            };
            b.below(&statement, flag::HAS_GLOBAL, |_| qualified);
            b.place_bound(&mut statement);
            // A second walk finds it in its place.
            b.place_bound(&mut statement);
            let kind = if qualified { Kind::Dot } else { Kind::Var };
            assert_eq!(b.range_of(&statement), Some((Some(5), kind)));
            assert_eq!(b.finish_of(&statement).is_some(), qualified);
            let text = text(&mut b, statement).unwrap();
            assert_eq!(text.contains("v90 = globalThis.v2; v5 <= v90;"), qualified, "{text}");
            assert_eq!(text.contains("v5 <= v2;"), !qualified, "{text}");
        }
    }
}

/// A variant tagged with a float has the number OCaml writes, in the block and
/// in a `switch`: `@as(0x1.8)` is `1.5` (`js_exp_make.ml`, `literal_tag`, which
/// makes the tag a number as any constant).
#[test]
fn a_float_tag_is_the_number_of_its_literal() {
    let allocator = Allocator::default();
    for (literal, expected) in [("0x1.8", "1.5"), ("-0x1p-1", "-.5"), ("0x1p2", "4"), ("1_000.5", "1000.5"), ("1.5e3", "1500")] {
        let mut b = Builder::new(&allocator);
        let TagInfo::Constructor(mut tag) = TagInfo::constructor("A", 1) else { unreachable!() };
        tag.runtime.tag.literal = crate::types::VariantLiteralTag::Float(literal.into());
        let (mark, field) = (b.mark(), b.int(7));
        b.push(field);
        let block = b.block_literal(mark, &TagInfo::Constructor(tag), 0, 0);
        let statement = b.declare(5, 0, Some(block));
        assert_eq!(text(&mut b, statement).unwrap(), format!("let v5 = {{\n  TAG: {expected},\n  _0: 7\n}};"));

        b.clear();
        let (scrutinee, mark) = (b.reference(1, 0), b.stage_mark());
        let body = b.block(List::EMPTY);
        b.stage(body);
        let actions = b.list(mark);
        let case = Case { test: Some(Scalar::Float(literal)), breaks: true };
        let switch = b.switch(scrutinee, std::iter::once(case), actions, 0, false);
        let text = text(&mut b, switch).unwrap();
        assert!(text.contains(&format!("case {expected}:")), "{text}");
    }
}

fn literal<'a>(b: &mut Builder<'a>) -> J<'a> {
    b.plain(b.nodes() as u32, List::EMPTY)
}

/// The constructors of this slice over operands drawn from `o`
/// ([`inherited_by`]): the test of a flag that is inherited.
fn built_over<'a>(b: &mut Builder<'a>, o: &mut Operands<'a>) -> Vec<(&'static str, u16, bool)> {
    let mut made = Vec::new();
    let mut from = o.next;
    let mut add = |name, flags, o: &Operands<'a>| {
        made.push((name, flags, (from..o.next).contains(&o.at)));
        from = o.next;
    };
    for computed in [false, true] {
        let (init, mut end) = (o.next(b), o.next(b));
        if computed {
            end = b.length(end);
        }
        let body = o.list(b, 2);
        let node = b.for_range(Some(1), 5, Some(init), up_to(end), body);
        add("range", node.row.flags, o);
        let (target, mut end) = (b.reference(5, 0), o.next(b));
        if computed {
            end = b.length(end);
        }
        let body = o.list(b, 1);
        let node = b.for_range_existing(None, target, up_to(end), body);
        add("range over a variable", node.row.flags, o);
        let iterable = o.next(b);
        let body = o.list(b, 2);
        let node = b.for_of(Some(1), 5, iterable, body, computed);
        add("for of", node.row.flags, o);
    }
    let scrutinee = o.next(b);
    let mark = b.stage_mark();
    for _ in 0..3 {
        let body = o.list(b, 1);
        let block = b.block(body);
        b.stage(block);
    }
    let actions = b.list(mark);
    let cases = [Some(Scalar::Int(1)), Some(Scalar::Null), None].map(|test| Case { test, breaks: true });
    let node = b.switch(scrutinee, cases.into_iter(), actions, 0, false);
    add("switch", node.row.flags, o);
    let (body, handler, finaliser) = (o.list(b, 1), o.list(b, 1), o.list(b, 1));
    let node = b.try_(body, Some((5, handler)), Some(finaliser));
    add("try", node.row.flags, o);
    let source = o.next(b);
    let node = b.rest(5, 0, std::iter::once(("a", None)), source);
    add("rest", node.row.flags, o);
    let callee = o.next(b);
    let mark = b.mark();
    for _ in 0..6 {
        let operand = o.next(b);
        b.push(operand);
    }
    let shape = Element { children: Some(2), spread: true, key: true, multi: true, fragment: false };
    let node = b.jsx(callee, mark, shape, std::iter::once(Key::Symbol), |_| "", 0);
    add("element", node.row.flags, o);
    made
}

#[test]
fn the_inherited_flags_reach_every_form() {
    let operands = inherited_by(built_over, |b| b.reference(3, var::GLOBAL), flag::HAS_GLOBAL);
    assert_eq!(operands, 2 * (4 + 2 + 3) + 4 + 3 + 1 + 7);
    assert_eq!(inherited_by(built_over, literal, flag::HAS_FUN), operands);
    fn element_of<'a>(b: &mut Builder<'a>) -> J<'a> {
        b.preserve = true;
        let (callee, mark) = (b.named("jsx", false), b.mark());
        let tag = b.string("p", 0);
        b.push(tag);
        let shape = Element { children: None, ..one_child(false, false) };
        let element = b.jsx(callee, mark, shape, std::iter::empty(), |_| "", 0);
        b.preserve = false;
        element
    }
    assert_eq!(inherited_by(built_over, element_of, flag::JSX), operands);
    // The target of a loop over an existing variable.
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let (target, end) = (b.reference(3, var::GLOBAL), b.int(1));
    let node = b.for_range_existing(None, target, up_to(end), List::EMPTY);
    assert!(node.row.has(flag::HAS_GLOBAL));
    assert_eq!(found(&mut b, &node, BOTH, &[3]).0, [Below::Global(3, 0)]);
}

/// Each list of a loop, a `switch` and a `try` is taken and put back by its
/// index; the `break` of a case stays where it is and is no statement of the
/// list.
#[test]
fn the_lists_of_every_form_are_taken_and_put_back() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let mut statements = Vec::new();
    for label in [None, Some(1)] {
        let (init, end, body) = (b.int(0), b.int(1), effects(&mut b, 2));
        statements.push((b.for_range(label, 5, Some(init), up_to(end), body), vec![2]));
        let (target, end, body) = (b.reference(5, 0), b.int(1), effects(&mut b, 3));
        statements.push((b.for_range_existing(label, target, up_to(end), body), vec![3]));
        let (iterable, body) = (b.reference(1, 0), effects(&mut b, 1));
        statements.push((b.for_of(label, 5, iterable, body, false), vec![1]));
    }
    for (handler, finaliser) in [(Some(2), Some(3)), (None, Some(3)), (Some(2), None)] {
        let body = effects(&mut b, 1);
        let handler = handler.map(|len| (5, effects(&mut b, len)));
        let finaliser = finaliser.map(|len| effects(&mut b, len));
        let lens = [Some(1), handler.map(|(_, list)| list.len()), finaliser.map(List::len)];
        statements.push((b.try_(body, handler, finaliser), lens.into_iter().flatten().collect()));
    }
    let (scrutinee, mark) = (b.reference(1, 0), b.stage_mark());
    for len in [0, 0, 2, 1] {
        let body = effects(&mut b, len);
        let block = b.block(body);
        b.stage(block);
    }
    let actions = b.list(mark);
    let cases = [(Some(1), false), (Some(2), true), (Some(3), true), (None, false)];
    let cases = cases.map(|(test, breaks)| Case { test: test.map(Scalar::Int), breaks });
    statements.push((b.switch(scrutinee, cases.into_iter(), actions, 4, false), vec![0, 0, 2, 1]));
    for (mut statement, lens) in statements {
        assert_eq!(b.bodies(&statement) as usize, lens.len());
        let id = statement.stmt.node_id();
        for (index, len) in lens.into_iter().enumerate() {
            let before = listed(&b, &statement, index);
            let taken = walk(&mut b, &mut statement, index);
            assert_eq!(taken.len(), len);
            assert_eq!(listed(&b, &statement, index), before, "the list with its `break`");
        }
        assert_eq!(statement.stmt.node_id(), id);
        if statement.row.kind == Kind::Switch {
            assert_eq!((statement.row.payload, statement.value().map(|value| b.row(value).kind)), (4, Some(Kind::Var)));
            // A list put back longer than it was.
            b.take_body(&mut statement, 1);
            let longer = effects(&mut b, 2);
            b.set_body(&mut statement, 1, longer);
            let expected = "switch (v1) {\n  case 1:\n  case 2:\n    v0;\n    v0;\n    break;\n  case 3:\n    v0;\n    v0;\n    break;\n  default: v0;\n}";
            assert_eq!(text(&mut b, statement).unwrap(), expected);
        }
    }
}

/// The fields of a rest declaration are read from its pattern.
#[test]
fn a_rest_declaration_binds_its_fields() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let source = b.reference(1, 0);
    let fields = [("a", Some(6)), ("v7", Some(7)), ("plain", None), ("__proto__", Some(8)), ("a-b", Some(9))];
    let statement = b.rest(5, 0, fields.into_iter(), source);
    assert_eq!(b.rest_fields(&statement).collect::<Vec<_>>(), [Some(6), Some(7), None, Some(8), Some(9)]);
    let expected = "let { a: v6, v7, plain, [\"__proto__\"]: v8, \"a-b\": v9, ...v5 } = v1;";
    assert_eq!(text(&mut b, statement).unwrap(), expected);
}

/// The value of a statement is an operand again: raw JavaScript has the
/// parentheses of one, and an exception loses the field its `throw` gave it.
#[test]
fn a_value_taken_out_of_its_statement_is_an_operand() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let raw = b.raw("a + b", 3, false, 50);
    assert_eq!(b.raw_id(raw.row), 3);
    let statement = b.exp(raw);
    let value = b.take_value(statement);
    let statement = b.return_(value);
    let value = b.take_value(statement);
    let statement = b.declare(5, 0, Some(value));
    assert_eq!(text(&mut b, statement).unwrap(), "let v5 = (a + b);");
    b.clear();
    let mark = b.mark();
    let name = b.string("E", 0);
    b.push(name);
    let value = b.block_literal(mark, &TagInfo::Extension, 0, 0);
    let statement = b.throw(value);
    let value = b.take_value(statement);
    assert_eq!(b.arity(&value.expr), 1);
    let statement = b.declare(5, 0, Some(value));
    assert_eq!(text(&mut b, statement).unwrap(), "let v5 = { RE_EXN_ID: \"E\" };");
    let mark = b.mark();
    let name = b.string("E", 0);
    b.push(name);
    let value = b.block_literal(mark, &TagInfo::Extension, 0, 0);
    let statement = b.throw(value);
    let value = b.take_value(statement);
    let statement = b.throw(value);
    assert_eq!(text(&mut b, statement).unwrap(), "throw {\n  RE_EXN_ID: \"E\",\n  Error: new Error()\n};");
}

/// Raw JavaScript by its class and by where it stands. The texts are the
/// legacy printer's (`builder_file_tests`); a statement in an operand has
/// none, and one that is dropped is no error.
#[test]
fn raw_javascript_is_wrapped_by_where_it_stands() {
    let allocator = Allocator::default();
    let build = |code: &str, statement: bool, place: u8| {
        let mut b = Builder::new(&allocator);
        let raw = raw(&mut b, code, statement);
        let statement = match place {
            0 => b.exp(raw),
            1 => {
                let mut literal = b.plain(0, List::EMPTY);
                b.write_arrow(&mut literal.expr, Arrow::Value(raw)).unwrap();
                b.declare(5, 0, Some(literal))
            }
            _ => b.declare(5, 0, Some(raw)),
        };
        let omitted = statement.row.kind == Kind::Exp && statement.value().is_some_and(|value| b.is_omitted_raw(b.row(value)));
        assert!(!omitted || place == 0);
        (text(&mut b, statement), omitted)
    };
    let printed = |code, statement, place| build(code, statement, place).0.unwrap();
    assert_eq!(printed("a + b", false, 0), "((a + b));");
    assert_eq!(printed("a + b", false, 1), "let v5 = () => ((a + b));");
    assert_eq!(printed("a + b", false, 2), "let v5 = (a + b);");
    assert_eq!(printed("name", false, 0), "(name);");
    assert_eq!(printed("name", false, 2), "let v5 = name;");
    assert_eq!(build("12", false, 0), (Ok(String::new()), true));
    assert_eq!(build("/* c */ 12", false, 0), (Ok("/* c */".into()), false));
    assert_eq!(printed("/* c */ 12", false, 2), "let v5 = /* c */ 12;");
    assert_eq!(printed("x();\n  y()", true, 0), "\nx();\n  y()\n;");
    assert_eq!(printed("// c", true, 0), "// c");
    // No unit has one: written as OCaml writes it (`js_dump.ml:729-735`).
    assert_eq!(printed("x()", true, 2), "let v5 = \nx()\n;");
    assert_eq!(printed("/* c */", true, 1), "let v5 = () => /* c */;");
}

/// A hole is told from every text that is printed as it is written, in a
/// template, a tagged template, a directive and a regular expression, when the
/// piece of that number is placed and when it was dropped, and from the strings
/// and the raw JavaScript that hold the same characters. (The builder first
/// used one bell always, and printed a dropped piece inside a template.)
#[test]
fn the_hole_of_raw_javascript_is_in_no_other_text() {
    #[derive(Clone, Copy, Debug, PartialEq)]
    enum Text {
        Template,
        Tagged,
        Regex,
        Directive,
        String,
        Raw,
    }
    use Text::*;
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    for bells in ["\u{7}", "\u{7}\u{7}\u{7}", "\u{7}a\u{7}\u{7}"] {
        for tail in ["", "0$", "1$", "$"] {
            for dropped in [false, true] {
                // Alone in its unit, so that each is known to be recorded.
                for kind in [Template, Tagged, Regex, Directive, String, Raw] {
                    b.clear();
                    assert_eq!(b.hole(), "\u{7}", "a new unit starts with one bell");
                    let held = format!("x{bells}{tail}y");
                    let first = raw(&mut b, "first()", false);
                    let from = b.mark();
                    let (value, printed) = match kind {
                        Template => (b.template(std::iter::once(held.as_str()), from, 0), format!("`{held}`")),
                        Tagged => {
                            let tag = b.reference(1, 0);
                            (b.tagged(tag, std::iter::once(held.as_str()), from, 0), format!("v1`{held}`"))
                        }
                        Regex => (b.json(&format!("/{held}/"), 0), format!("/{held}/")),
                        Directive => {
                            let directive = format!("'{held}'");
                            let mut literal = b.function(0, std::iter::empty(), 0, Some(&directive), List::EMPTY);
                            b.write_arrow(&mut literal.expr, Arrow::Block(List::EMPTY)).unwrap();
                            (literal, format!("() => {{\n  \"{held}\";\n}}"))
                        }
                        String => (b.string(&held, 0), format!("\"{}\"", held.replace('\u{7}', "\\x07"))),
                        Raw => (raw(&mut b, &format!("`{held}`"), false), format!("(`{held}`)")),
                    };
                    let (value, before) = if dropped { (value, "") } else { (b.str_append(first, value), "(first()) + ") };
                    let statement = b.declare(5, 0, Some(value));
                    // An arrow is an operand in parentheses.
                    let printed = if kind == Directive && !dropped { format!("({printed})") } else { printed };
                    assert_eq!(text(&mut b, statement).unwrap(), format!("let v5 = {before}{printed};"), "{kind:?}");
                }
            }
        }
    }
}

/// A variable that is printed has a name; one that is not needs none.
#[test]
#[should_panic(expected = "a variable without a name is printed")]
fn a_variable_without_a_name_is_not_printed() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let value = b.reference(1, 0);
    let statement = b.exp(value);
    let mark = b.stage_mark();
    b.stage(statement);
    let list = b.list(mark);
    let _ = b.print(list, &File::default(), ["", ""].into_iter(), None, None);
}

/// Raw JavaScript moves the columns after it, which a source map is not told:
/// the unit is given up, as today. A span goes to the node a token is written
/// for, through a `Some` that prints as its value.
#[test]
fn spans_go_to_what_has_a_token() {
    use super::super::sourcemap::{Options, Spans};
    use crate::js_ir::source_map::SourceMapMode;
    use oxc_span::{GetSpan, Span};
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let path = std::path::Path::new("a.res");
    let options = Options {
        target: path,
        source: path,
        mode: SourceMapMode::Hidden,
        sources_content: false,
        source_root: "",
        locations: Default::default(),
    };
    let spans = Spans::new(options.locations.clone(), path);
    for (v, printed) in [(V::Raw, false), (V::Var, true)] {
        let value = value(&mut b, v);
        let statement = b.exp(value);
        let mark = b.stage_mark();
        b.stage(statement);
        let list = b.list(mark);
        let result = b.print(list, &File::default(), ["v0", "v1"].into_iter(), Some((&options, &spans)), None);
        assert_eq!(result.is_ok(), printed, "{v:?}");
        b.clear();
    }

    let span = Span::new(3, 4);
    let mut located = value(&mut b, V::Some);
    b.locate(&mut located, span).unwrap();
    let Expression::ParenthesizedExpression(node) = &located.expr else { panic!("a `Some`") };
    assert_eq!(node.expression.span(), span);
    for v in [V::Dot, V::Seq] {
        let mut value = value(&mut b, v);
        assert_eq!(b.locate(&mut value, span), Err(Unsupported("source map: located compound expression")));
    }
    // Without a source map a span is the caller's: any node takes it, and what
    // has one is printed as what has none.
    b.mapped = false;
    let mut call = value(&mut b, V::Dot);
    b.locate(&mut call, span).unwrap();
    assert_eq!(call.expr.span(), span);
    let mut arrow = b.plain(1, List::EMPTY);
    b.locate(&mut arrow, span).unwrap();
    b.write_arrow(&mut arrow.expr, Arrow::Block(List::EMPTY)).unwrap();
    let mut statement = b.exp(call);
    b.locate_statement(&mut statement, span).unwrap();
    assert_eq!(statement.stmt.span(), span);
    b.mapped = true;
    let mut literal = b.plain(0, List::EMPTY);
    b.locate(&mut literal, span).unwrap();
    let written = b.write_arrow(&mut literal.expr, Arrow::Block(List::EMPTY));
    assert_eq!(written, Err(Unsupported("source map: located compound expression")), "an arrow has no token");
    let mut statement = b.declare(5, 0, Some(literal));
    b.locate_statement(&mut statement, span).unwrap();
    b.write_declaration(&mut statement.stmt, None, List::EMPTY);
    assert_eq!(statement.stmt.span(), span, "the declaration has the statement's");
    let value = b.reference(1, 0);
    let mut statement = b.exp(value);
    assert_eq!(b.locate_statement(&mut statement, span), Err(Unsupported("source map: statement without start token")));
}

/// The print forms of a function literal; the row and the id stay.
#[test]
fn a_function_literal_is_written_in_the_form_it_is_given() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let all = fun::METHOD | fun::ASYNC | fun::RETURN_UNIT;
    let body = effects(&mut b, 2);
    let mut literal = b.function(4, [6, 7, 8].into_iter(), all, Some("'use x'"), body);
    let (row, id) = (literal.row, literal.expr.node_id());
    assert_eq!((row.payload, row.aux), (4, all | fun::DIRECTIVE));
    let body = b.literal_body(4);
    b.write_method(&mut literal.expr, Some(6), body).unwrap();
    assert_eq!((b.row(&literal.expr), literal.expr.node_id()), (row, id));
    let statement = b.declare(5, 0, Some(literal));
    let inside = "(v7, v8) {\n  \"use x\";\n  let v6 = this;\n  v0;\n  v0;\n}";
    assert_eq!(text(&mut b, statement).unwrap(), format!("let v5 = async function{inside};"));
    b.clear();
    let body = effects(&mut b, 2);
    let literal = b.function(4, [6, 7, 8].into_iter(), all, Some("'use x'"), body);
    let mut statement = b.declare(5, 0, Some(literal));
    let (row, id) = (statement.row, statement.stmt.node_id());
    let body = b.literal_body(4);
    b.write_declaration(&mut statement.stmt, None, body);
    assert_eq!((b.statement_row(&statement.stmt), statement.stmt.node_id()), (row, id));
    let inside = inside.replace("  let v6 = this;\n", "");
    assert_eq!(text(&mut b, statement).unwrap(), format!("async function v5{inside}"));
    b.clear();
    // A function that is an arrow's body has parentheses, also under a
    // `Some`; what is no function has none.
    let inner = b.plain(1, List::EMPTY);
    let inner = b.optional(inner, None);
    let mut literal = b.plain(0, List::EMPTY);
    b.write_arrow(&mut literal.expr, Arrow::Value(inner)).unwrap();
    let statement = b.declare(5, 0, Some(literal));
    assert_eq!(text(&mut b, statement).unwrap(), "let v5 = () => (() => {});");
}

#[test]
#[should_panic(expected = "a range loop over a target that is no name")]
fn a_range_loop_counts_in_a_name() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let (target, end) = (value(&mut b, V::Dot), b.int(1));
    b.for_range_existing(None, target, up_to(end), List::EMPTY);
}

/// `x === null || x === undefined` over imported values: one test when both
/// are one member of one module.
#[test]
fn a_nullish_test_of_an_imported_value_is_one_test() {
    let allocator = Allocator::default();
    let external = || Module::External { name: "m".into(), default: false, import_attributes: None };
    for (member, other, module, same) in [
        ("make", "make", 3, true),
        ("make", "other", 3, false),
        ("make", "make", 4, false),
        ("a-b", "a-b", 3, true),
        ("a-b", "a-c", 3, false),
    ] {
        let mut b = Builder::new(&allocator);
        let (x, null) = (b.qualified(3, &external(), Some(member), Imported { import: 5, member: 0 }, 0), b.null());
        let left = b.bin(BinOp::EqEqEq, x, null);
        // Another id of the lowering for the same value.
        let (x, undefined) = (b.qualified(module, &external(), Some(other), Imported { import: 6, member: 0 }, 0), b.undefined(false));
        let right = b.bin(BinOp::EqEqEq, x, undefined);
        let test = b.bin(BinOp::Or, left, right);
        assert_eq!(referenced(&mut b, &test), [] as [u32; 0], "leaves");
        let statement = b.declare(5, (crate::js_ir::op::UsedStats::Used as u8) << 2, Some(test));
        let read = if member == "make" { "v3.make" } else { "v3[\"a-b\"]" };
        let text = sealed_text(&mut b, statement).unwrap();
        assert_eq!(text == format!("let v5 = {read} == null;"), same, "{member} {other}: {text}");
    }
}

/// An imported value is a leaf that is copied, assigned to and replaced.
#[test]
fn an_imported_value_is_a_leaf() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let imported = value(&mut b, V::Imported);
    let copy = b.copy_leaf(&imported.expr, 0);
    assert_eq!((copy.row, b.imported(copy.row).import), (imported.row, 5));
    let chain = b.dot(copy, "field", Some(0), false);
    let copy = b.copy_members(&chain.expr, 0, |_| {});
    assert_eq!(copy.row, chain.row);
    let all = flag::PURE | flag::STRICT | flag::DELAY_SAFE | flag::SUBEXPR | flag::DUPLICABLE;
    assert_eq!(imported.row.flags, all);
    let right = b.reference(3, 0);
    let assignment = b.bin(BinOp::Eq, imported, right);
    assert_eq!(referenced(&mut b, &assignment), [3]);
    let mut statement = b.exp(assignment);
    // The module under the member is no reference to variable 3.
    assert_eq!(substitute(&mut b, &mut statement, 3, u32::MAX, |b| b.int(1)), 1);
    assert_eq!(text(&mut b, statement).unwrap(), "v3.make = 1;");
    let default = Module::External { name: "m".into(), default: true, import_attributes: None };
    let (value, right) = (b.qualified(3, &default, Some("x"), Imported { import: 0, member: 0 }, 0), b.int(1));
    let assignment = b.bin(BinOp::Eq, value, right);
    assert_eq!(referenced(&mut b, &assignment), [] as [u32; 0]);
    let statement = b.exp(assignment);
    assert_eq!(text(&mut b, statement).unwrap(), "v3 = 1;");
}

#[test]
fn sizes() {
    assert_eq!(std::mem::size_of::<Element>(), 12);
    assert_eq!(std::mem::size_of::<Raw<'_>>(), 48);
    assert_eq!(std::mem::size_of::<RawContext>(), 1);
    assert_eq!(std::mem::size_of::<Scalar<'_>>(), 24);
    assert_eq!(std::mem::size_of::<Bound<'_>>(), 32);
    assert_eq!(std::mem::size_of::<Case<'_>>(), 32);
    assert_eq!(std::mem::size_of::<Arrow<'_>>(), 24);
    assert_eq!(jsx::CHILDREN | jsx::PRESERVE | jsx::FRAGMENT, 7);
    assert_eq!(fun::METHOD | fun::ASYNC | fun::RETURN_UNIT | fun::DIRECTIVE, 15);
}

/// Every form of `n` parts; returns the steps.
fn wide<'a>(b: &mut Builder<'a>, form: u8, n: usize) -> u64 {
    let before = b.steps;
    match form {
        0 => {
            b.function(b.nodes() as u32, 0..n as u32, 0, None, List::EMPTY);
        }
        1 => {
            let (scrutinee, mark) = (b.reference(1, 0), b.stage_mark());
            for _ in 0..n {
                let block = b.block(List::EMPTY);
                b.stage(block);
            }
            let actions = b.list(mark);
            let cases = (0..n).map(|at| Case { test: Some(Scalar::Int(at as i64)), breaks: true });
            b.switch(scrutinee, cases, actions, 0, false);
        }
        2 => {
            let (init, end, body) = (b.int(0), b.int(1), effects(b, n));
            b.for_range(None, 5, Some(init), up_to(end), body);
        }
        3 => {
            let (body, handler) = (effects(b, n), effects(b, n));
            b.try_(body, Some((5, handler)), None);
        }
        4 | 5 => {
            let (callee, mark) = (b.named("jsx", false), b.mark());
            for _ in 0..n + 1 {
                let operand = b.string("p", 0);
                b.push(operand);
            }
            let (children, keys) = if form == 4 { (Some(n as u32), 0) } else { (None, n) };
            let shape = Element { children, multi: true, ..one_child(false, false) };
            let mut element = b.jsx(callee, mark, shape, (0..keys).map(|_| Key::Name(0)), |_| "x", 0);
            assert!(b.write_element(&mut element.expr, 2, |_| true));
        }
        6 => {
            let source = b.reference(1, 0);
            b.rest(5, 0, (0..n).map(|at| ("a", Some(at as u32))), source);
        }
        _ => {
            let body = effects(b, n);
            let mut literal = b.plain(b.nodes() as u32, body);
            let body = b.literal_body(literal.row.payload);
            b.write_arrow(&mut literal.expr, Arrow::Block(body)).unwrap();
        }
    }
    b.steps - before
}

/// Ten times the parts cost ten times the steps, and a builder that has built
/// the form once allocates nothing outside the arena.
#[test]
fn a_wide_form_costs_its_parts_and_no_allocation() {
    for form in 0..8 {
        // Room for both rounds: the arena's own blocks are not counted.
        let allocator = Allocator::with_capacity(128 << 20);
        let mut b = Builder::new(&allocator);
        b.preserve = true;
        let small = wide(&mut b, form, 1_000);
        let large = wide(&mut b, form, 10_000);
        let each = (large - small) / 9_000;
        assert!((1..=8).contains(&each), "{form}: {each}");
        assert_eq!(large - small, 9_000 * each, "{form}");
        assert!(small - 1_000 * each <= 6, "{form}: {small}");
        b.clear();
        let again = allocation_counter::measure(|| {
            wide(&mut b, form, 10_000);
        });
        assert_eq!(again.count_total, 0, "{form}: {again:?}");
    }
}

/// A file costs one step per statement, import, attribute and export, in both
/// module formats, and allocates only in the arena; the name table has one symbol
/// and one reference per variable.
#[test]
fn a_wide_file_costs_its_imports_and_exports() {
    use crate::emit::builder_file::{Export, Import};
    for commonjs in [false, true] {
        let mut steps = Vec::new();
        let mut bytes = Vec::new();
        for n in [1_000usize, 10_000] {
            let attributes = vec![("type".to_string(), "json".to_string()); n];
            // The attributes are those of the last import.
            let attributes = |at| if at + 1 == n { &attributes[..] } else { &[] };
            let imports: Vec<_> = (0..n)
                .map(|at| Import { variable: at as u32, path: "./m.js", default: at % 2 == 0, attributes: attributes(at) })
                .collect();
            let exports: Vec<_> = (0..n).map(|at| Export { variable: at as u32, name: "value" }).collect();
            let file = File { commonjs, imports: &imports, exports: &exports, ..File::default() };
            let allocator = Allocator::with_capacity(64 << 20);
            let mut b = Builder::new(&allocator);
            let body = effects(&mut b, 1);
            let (before, used) = (b.steps, allocator.used_bytes());
            let mut statements = 0;
            let allocations = allocation_counter::measure(|| statements = b.program(body, &file, &mut String::new(), None).body.len());
            assert_eq!(allocations.count_total, 0, "{allocations:?}");
            assert_eq!(statements, n + 1 + if commonjs { n } else { 1 });
            steps.push(b.steps - before);
            bytes.push(allocator.used_bytes() - used);
            let scoping = Builder::scoping((0..n).map(|_| "v"));
            assert_eq!((scoping.symbols_len(), scoping.references_len()), (n, n));
        }
        assert_eq!(steps[1] - steps[0], 3 * 9_000);
        assert!(bytes[1] <= 10 * bytes[0], "{bytes:?}");
    }
}

/// Loops, `try`, `switch` and functions `depth` deep, one in another, and
/// every walk of the builder over the nest: no recursion, and steps in the
/// size of the nest. (Printing is `oxc_codegen`'s, which recurses.)
#[test]
fn a_deep_nest_costs_its_levels() {
    let mut costs = Vec::new();
    for depth in [1_000u32, 10_000] {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let mut inner = effects(&mut b, 1);
        let (mut uses, mut substituted) = (0, 0);
        for level in 0..depth {
            let mark = b.stage_mark();
            let mut statement = match level % 6 {
                0 => {
                    let (init, end) = (b.reference(LATER, 0), b.reference(LATER, 0));
                    b.for_range(Some(1), 5, Some(init), up_to(end), inner)
                }
                1 => b.try_(inner, Some((5, List::EMPTY)), None),
                2 => b.try_(List::EMPTY, None, Some(inner)),
                3 => {
                    let iterable = b.reference(LATER, 0);
                    b.for_of(None, 5, iterable, inner, false)
                }
                4 => {
                    let (scrutinee, block) = (b.reference(LATER, 0), b.block(inner));
                    b.stage(block);
                    let actions = b.list(mark);
                    let cases = std::iter::once(Case { test: Some(Scalar::Int(1)), breaks: true });
                    b.switch(scrutinee, cases, actions, 0, false)
                }
                _ => {
                    let (target, end) = (b.reference(5, 0), b.reference(LATER, 0));
                    b.for_range_existing(None, target, up_to(end), inner)
                }
            };
            let before = b.steps;
            uses += substitute(&mut b, &mut statement, LATER, u32::MAX, |b| value(b, V::Dot));
            substituted += b.steps - before;
            b.stage(statement);
            inner = b.list(mark);
        }
        let built = b.steps - substituted;
        assert_eq!(uses, (0..depth).map(|level| [2, 0, 0, 1, 1, 1][level as usize % 6]).sum::<u32>());
        // Functions, whose bodies are lists by header.
        let mut body = List::EMPTY;
        for level in 0..depth {
            let mark = b.stage_mark();
            let literal = b.function(level, 0..2, 0, None, body);
            let statement = b.return_(literal);
            b.stage(statement);
            body = b.list(mark);
        }
        let mut mark = b.stage_mark();
        let mut list = body;
        for level in (0..depth).rev() {
            let Statement::ReturnStatement(_) = &b.statement_at(list, 0).stmt else { unreachable!() };
            let mut statement = b.take(list, 0);
            let Statement::ReturnStatement(node) = &mut statement.stmt else { unreachable!() };
            list = b.literal_body(level);
            // The body goes into the node when it is written itself; here the
            // form is what is measured.
            b.write_arrow(node.argument.as_mut().unwrap(), Arrow::Block(List::EMPTY)).unwrap();
            b.stage(statement);
            let taken = b.list(mark);
            b.take(taken, 0);
            mark = b.stage_mark();
        }
        costs.push([built, substituted, b.steps - built - substituted]);
    }
    for (small, large) in costs[0].iter().zip(&costs[1]) {
        assert!(*small >= 1_000 && *large <= 10 * small + 40 && *large + 40 >= 10 * small - 40, "{costs:?}");
    }
}

/// The name of an element whose tag is a member read `n` deep: one step a
/// member to read it and one for each time it is written, without recursion on
/// a small stack, though the element is closed.
#[test]
fn a_tag_costs_its_members() {
    let run = || {
        let mut steps = Vec::new();
        for depth in [1_000usize, 10_000] {
            for closed in [false, true] {
                let allocator = Allocator::default();
                let mut b = Builder::new(&allocator);
                b.preserve = true;
                let mut tag = b.reference(1, 0);
                for _ in 0..depth {
                    tag = b.dot(tag, "Part", None, false);
                }
                let (callee, mark) = (b.named("jsx", false), b.mark());
                b.push(tag);
                let mut shape = Element { children: None, ..one_child(false, false) };
                if closed {
                    let child = b.int(1);
                    b.push(child);
                    shape.children = Some(1);
                }
                let mut element = b.jsx(callee, mark, shape, std::iter::empty(), |_| "", 0);
                let before = b.steps;
                assert!(b.write_element(&mut element.expr, 0, |_| true));
                steps.push(b.steps - before);
            }
        }
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        b.preserve = true;
        let (tag, child) = (b.reference(1, 0), b.int(1));
        let tag = b.dot(tag, "First", None, false);
        let tag = b.dot(tag, "Second", None, false);
        let statement = element(&mut b, tag, |b| b.push(child), one_child(false, false));
        assert_eq!(sealed_text(&mut b, statement).unwrap(), "<v1.First.Second>\n  {1}\n</v1.First.Second>;");
        // The child is a step.
        assert_eq!(steps, [2_000, 3_001, 20_000, 30_001]);
    };
    std::thread::Builder::new().stack_size(256 << 10).spawn(run).unwrap().join().unwrap();
}
