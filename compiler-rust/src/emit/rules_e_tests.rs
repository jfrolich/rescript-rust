//! The rules on operands (THREE_TREES 11.4, "T6g: the rules on operands").
//!
//! The oracle form of `bir/j/norm_tests.rs`: operands are described once
//! ([`T`]), built as JS IR and through the builder, and given to the rule in
//! use (`js_ir::build`) and to the rule here. The texts must be one after a
//! reformat, the purity one, and the references the rule gave back those that
//! are gone. Every case runs a second time with the leaves of its operands put
//! there by [`Builder::substitute_parameters`]. No expected text is written down.
use super::super::builder::tests::{mode, statements::{print_with_copies, substitute}};
use super::super::builder::{Reference, S, var};
use super::super::builder_copy::Named;
use super::super::builder_program::{Imported, fun};
use super::super::builder_seal::Unit;
use super::super::builder_shape::Operand;
use super::*;
use crate::ident::{Ident, IdentFlags};
use crate::js_ir::arena::{Expr, ExprKind, FieldPos, FunInfo, JsArena};
use crate::js_ir::build::{exp as E, expression_has_no_side_effects, ocaml_eq_expression};
use crate::js_ir::op::{BigIntLit, FloatLit, MutableFlag};
use crate::js_ir::{CallInfo, Kind as Module, ModuleId, Number};
use crate::lambda::TagInfo;
use crate::lambda::lam_loc::LamLoc;
use crate::lambda::lam_tag_info::{RecordTag, SparseFields};
use crate::string_literal::StringLiteral;
use js_reformat::reformat;
use oxc_allocator::Allocator;
use std::cell::Cell;

/// The logical rules, over the same values.
#[path = "rules_logic_tests.rs"]
mod logic;

/// The rules of the primitives, over the same values.
#[path = "rules_m_tests.rs"]
mod primitives;

/// The rules on statements, over the same values.
#[path = "rules_s_tests.rs"]
mod statements;

/// An expression, described once. Variable `i` is named `v<i>`.
#[derive(Clone, Debug)]
enum T {
    Var(u32),
    Int(i32),
    Float(&'static str),
    Big(bool, &'static str),
    Str(&'static str),
    Template(&'static str),
    Bool(bool),
    Null,
    Undefined(bool),
    Bin(BinOp, Box<T>, Box<T>),
    Not(Box<T>),
    Typeof(Box<T>),
    Nullish(Box<T>),
    Append(Box<T>, Box<T>),
    Cond(Box<T>, Box<T>, Box<T>),
    Seq(Box<T>, Box<T>),
    Dot(Box<T>, &'static str, Option<u32>),
    Index(Box<T>, Box<T>),
    Length(Box<T>),
    Call(Box<T>, Vec<T>),
    Array(Vec<T>),
    Tuple(Vec<T>),
    /// A tuple that is a constant: its mutability is `NA`.
    Constant(Vec<T>),
    /// A record whose fields `f0`, `f1`, ... are optional.
    Record(Vec<T>),
    /// The fields written of a record of so many, by their positions.
    Sparse(Vec<(usize, T)>, usize),
    /// The tag of a variant.
    Tag(Box<T>),
    /// `Some(value)` that prints as its value.
    Some(Box<T>),
    /// A function of so many parameters.
    Fun(u32),
    /// `Array.isArray(value)`.
    IsArray(Box<T>),
    /// A member of the module `v40` or `v41`.
    Import(u32, &'static str),
    /// The JavaScript global `a` or `b`.
    Global(&'static str),
}
use T::*;

/// What the builder's side has of the lowering's tables.
#[derive(Default)]
pub(in crate::emit) struct Pool {
    texts: Vec<String>,
    /// The segments of each template, as they are spelled and what they stand
    /// for, the last of the one being made.
    templates: Vec<Vec<(String, String)>>,
    open: Vec<(String, String)>,
    tags: Vec<TagInfo>,
    released: Vec<Released>,
    copied: Vec<Released>,
    functions: u32,
}

/// The variable the runtime's integers are imported as.
const INTEGERS: u32 = 49;
/// The first id of a variable that is a copy of `id - COPIES`.
const COPIES: u32 = 50;
/// The variable of the global `a` or `b`, which prints as `v42` or `v43`.
fn global(name: &str) -> u32 {
    if name == "a" { 42 } else { 43 }
}

impl Ground for Pool {
    fn text(&self, id: u32) -> &str {
        &self.texts[id as usize]
    }
    fn intern(&mut self, text: &str) -> u32 {
        self.texts.push(text.into());
        self.texts.len() as u32 - 1
    }
    fn cooked(&self, template: u32) -> &str {
        &self.templates[template as usize][0].1
    }
    fn source(&self, template: u32) -> &str {
        &self.templates[template as usize][0].0
    }
    fn segment(&mut self, source: &str, semantic: &str) {
        self.open.push((source.into(), semantic.into()));
    }
    fn end_template(&mut self) -> u32 {
        self.templates.push(std::mem::take(&mut self.open));
        self.templates.len() as u32 - 1
    }
    fn sources(&self, template: u32) -> impl ExactSizeIterator<Item = &str> {
        self.templates[template as usize].iter().map(|segment| segment.0.as_str())
    }
    fn tag(&self, id: u32) -> &TagInfo {
        &self.tags[id as usize]
    }
    fn int_call(&mut self, _: bool) -> RuntimeCall {
        RuntimeCall { module: INTEGERS, import: Imported { import: 9, member: 0 }, info: 0 }
    }
    fn is_one_variable(&self, x: u32, y: u32) -> bool {
        x % COPIES == y % COPIES
    }
    fn is_one_tag(&self, x: u32, y: u32) -> bool {
        self.tags[x as usize] == self.tags[y as usize]
    }
    fn released(&mut self, given: Released) {
        self.released.push(given);
    }
}

/// What is told when `reference` goes; the sites of a test are 0.
fn as_released(reference: Reference) -> Option<Released> {
    Option::Some(match reference {
        Reference::Var { variable, .. } => Released::Var { variable, site: 0 },
        Reference::Import { import, .. } => Released::Import { import, site: 0 },
        Reference::Named { .. } => return Option::None,
        Reference::Function(header) => Released::Function(header),
    })
}

impl Fresh for Pool {
    fn enter(&mut self, _: u32) {}
    fn leave(&mut self) {}
    fn site(&mut self, named: Named, _: u32) -> u32 {
        self.copied.push(match named {
            Named::Var(variable) => Released::Var { variable, site: 0 },
            Named::Import(import) => Released::Import { import, site: 0 },
        });
        0
    }
    fn wrapped(&mut self) {}
    fn counter(&mut self, _: u32) {}
    fn variable(&mut self, source: u32) -> u32 {
        source + COPIES
    }
    fn label(&mut self, source: u32) -> u32 {
        source
    }
    fn this(&self, _: u32) -> Option<u32> {
        None
    }
    fn function(&mut self, _: u32, _: Option<u32>) -> u32 {
        self.functions += 1;
        self.copied.push(Released::Function(self.functions - 1));
        self.functions - 1
    }
}

struct Names(Vec<String>);
impl Names {
    fn new() -> Self {
        Self((0..100).map(|i| format!("v{}", i % COPIES)).collect())
    }
}
impl Unit for Names {
    fn name(&self, variable: u32) -> &str {
        &self.0[variable as usize]
    }
    fn label(&self, _: u32) -> &str {
        "l"
    }
    fn is_full_call(&self, _: u32) -> bool {
        true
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

fn v(index: u32) -> T {
    Var(index)
}
fn bin(op: BinOp, x: T, y: T) -> T {
    Bin(op, x.into(), y.into())
}
fn append(x: T, y: T) -> T {
    Append(x.into(), y.into())
}
fn dot(x: T, name: &'static str) -> T {
    Dot(x.into(), name, None)
}
/// `v0()`: not pure.
fn effect() -> T {
    Call(v(0).into(), vec![])
}
fn not(x: T) -> T {
    Not(x.into())
}
fn some(x: T) -> T {
    Some(x.into())
}

fn ident(index: u32) -> Ident {
    Ident::new(format!("v{index}").as_str(), index as i32 + 1, IdentFlags::NONE)
}

fn record(fields: usize) -> TagInfo {
    TagInfo::record((0..fields).map(|i| (format!("f{i}"), true)).collect(), crate::parser::ast::MutableFlag::Immutable)
}

/// The record of `count` fields of which `items` are written.
fn sparse(items: &[(usize, T)], count: usize) -> TagInfo {
    TagInfo::Record(Box::new(RecordTag {
        fields: items.iter().map(|(at, _)| (format!("f{at}"), true)).collect(),
        sparse: Option::Some(SparseFields::for_test(count, items.iter().map(|(at, _)| *at as u32).collect())),
        mutable_flag: crate::parser::ast::MutableFlag::Immutable,
        array: false,
    }))
}

/// What the text of a [`T::Template`] stands for.
fn cooked(source: &str) -> String {
    source.replace("\\n", "\n")
}

fn number(t: &T) -> Number {
    match t {
        Float(f) => Number::Float(FloatLit { f: (*f).into() }),
        Big(positive, value) => Number::BigInt(BigIntLit { positive: *positive, value: (*value).into() }),
        _ => unreachable!("a float or a bigint"),
    }
}

fn legacy(t: &T, a: &mut JsArena) -> Expr {
    let list = |items: &[T], a: &mut JsArena| {
        let items: Vec<Expr> = items.iter().map(|t| legacy(t, a)).collect();
        a.expr_list(&items)
    };
    let kind = match t {
        Var(index) => ExprKind::Var(a.ident_id(ident(*index))),
        Int(i) => ExprKind::Number(a.number_id(Number::int(*i))),
        Float(_) | Big(..) => ExprKind::Number(a.number_id(number(t))),
        Str(s) => ExprKind::Str(a.str(s)),
        Template(s) => {
            ExprKind::TemplateLiteral(a.template_id(StringLiteral::Valid { source: (*s).into(), semantic: cooked(s).into() }))
        }
        Bool(value) => ExprKind::Bool(*value),
        Null => ExprKind::Null,
        Undefined(unit) => ExprKind::Undefined { is_unit: *unit },
        Bin(op, x, y) => ExprKind::Bin(*op, legacy(x, a), legacy(y, a)),
        Not(x) => ExprKind::JsNot(legacy(x, a)),
        Typeof(x) => ExprKind::Typeof(legacy(x, a)),
        Nullish(x) => ExprKind::IsNullOrUndefined(legacy(x, a)),
        Append(x, y) => ExprKind::StringAppend(legacy(x, a), legacy(y, a)),
        Cond(x, y, z) => ExprKind::Cond(legacy(x, a), legacy(y, a), legacy(z, a)),
        Seq(x, y) => ExprKind::Seq(legacy(x, a), legacy(y, a)),
        Dot(x, name, at) => {
            let (x, name) = (legacy(x, a), a.str(name));
            ExprKind::StaticIndex(x, name, FieldPos::new(at.map(|at| at as i32)))
        }
        Index(x, y) => ExprKind::ArrayIndex(legacy(x, a), legacy(y, a)),
        Length(x) => ExprKind::Length(legacy(x, a), LengthObject::Array),
        Call(f, args) => {
            let (f, args) = (legacy(f, a), list(args, a));
            ExprKind::Call(f, args, a.call_id(CallInfo::default()))
        }
        Array(items) => ExprKind::Array(list(items, a), MutableFlag::Mutable),
        Constant(items) => {
            let items = list(items, a);
            ExprKind::CamlBlock(items, MutableFlag::NA, a.tag_id(TagInfo::Tuple))
        }
        Tuple(items) => {
            let items = list(items, a);
            ExprKind::CamlBlock(items, MutableFlag::Immutable, a.tag_id(TagInfo::Tuple))
        }
        Record(items) => {
            let tag = a.tag_id(record(items.len()));
            ExprKind::CamlBlock(list(items, a), MutableFlag::Immutable, tag)
        }
        Sparse(items, count) => {
            let values: Vec<T> = items.iter().map(|item| item.1.clone()).collect();
            let tag = a.tag_id(sparse(items, *count));
            ExprKind::CamlBlock(list(&values, a), MutableFlag::Immutable, tag)
        }
        Tag(x) => {
            let x = legacy(x, a);
            ExprKind::CamlBlockTag(x, a.str("TAG"))
        }
        Some(x) => ExprKind::OptionalBlock(legacy(x, a), true),
        Fun(count) => {
            let params: Vec<_> = (0..*count).map(|i| ident(20 + i)).collect();
            let (params, body) = (a.ident_list(&params), a.stmt_list(&[]));
            ExprKind::Fun(a.fun_id(FunInfo {
                is_method: false,
                params,
                loop_params: None,
                body,
                return_unit: false,
                async_: false,
                directive: None,
            }))
        }
        IsArray(x) => {
            let array = Ident::new("Array", 0, IdentFlags::JS);
            let (array, name) = (a.ident_id(array), a.str("isArray"));
            let array = a.expr(ExprKind::Var(array));
            let callee = a.expr(ExprKind::StaticIndex(array, name, FieldPos::NONE));
            let args = list(std::slice::from_ref(x), a);
            ExprKind::Call(callee, args, a.call_id(CallInfo::default()))
        }
        Import(module, member) => {
            let kind = Module::External { name: format!("m{module}"), default: false, import_attributes: Option::None };
            let id = Ident::new(format!("v{module}").as_str(), 0, IdentFlags::JS);
            let module = ModuleId { id, kind, dynamic_import: false };
            ExprKind::Qualified(a.qual_id(module, Option::Some((*member).into())))
        }
        Global(name) => ExprKind::Var(a.ident_id(Ident::new(format!("v{}", global(name)).as_str(), 0, IdentFlags::JS))),
    };
    let value = a.expr(kind);
    match next_place() {
        Option::Some(place) => a.with_expr_loc(value, Option::Some(place_of(place))),
        Option::None => value,
    }
}

thread_local! {
    /// The place the next node [`legacy`] and [`built`] make gets, when they
    /// give one; both make the nodes of a [`T`] in one order.
    static PLACE: Cell<Option<u32>> = const { Cell::new(Option::None) };
}
fn place_of(place: u32) -> LamLoc {
    LamLoc::for_test(place)
}
fn next_place() -> Option<u32> {
    let place = PLACE.get();
    PLACE.set(place.map(|place| place + 1));
    place
}

fn pushed<'a>(items: &[T], b: &mut Builder<'a>, pool: &mut Pool) -> super::super::builder::Mark {
    let mark = b.mark();
    for item in items {
        let item = built(item, b, pool);
        b.push(item);
    }
    mark
}

fn built<'a>(t: &T, b: &mut Builder<'a>, pool: &mut Pool) -> J<'a> {
    let mut value = built_plain(t, b, pool);
    if let Option::Some(place) = next_place() {
        *value.expr.span_mut() = Span::new(place, place + 1);
    }
    value
}

fn built_plain<'a>(t: &T, b: &mut Builder<'a>, pool: &mut Pool) -> J<'a> {
    let mut two = |x: &T, y: &T, b: &mut Builder<'a>| (built(x, b, pool), built(y, b, pool));
    match t {
        Var(index) => b.reference(*index, 0),
        Int(i) => b.int(*i),
        Float(_) | Big(..) => b.number(&number(t)),
        Str(s) => {
            let id = pool.intern(s);
            b.string(s, id)
        }
        Template(s) => {
            pool.segment(s, &cooked(s));
            let (id, mark) = (pool.end_template(), b.mark());
            b.template([*s].into_iter(), mark, id)
        }
        Bool(value) => b.boolean(*value),
        Null => b.null(),
        Undefined(unit) => b.undefined(*unit),
        Bin(op, x, y) => {
            let (x, y) = two(x, y, b);
            b.bin(*op, x, y)
        }
        Not(x) => {
            let x = built(x, b, pool);
            b.not(x)
        }
        Typeof(x) => {
            let x = built(x, b, pool);
            b.typeof_(x)
        }
        Nullish(x) => {
            let x = built(x, b, pool);
            b.is_nullish(x)
        }
        Append(x, y) => {
            let (x, y) = two(x, y, b);
            b.str_append(x, y)
        }
        Cond(x, y, z) => {
            let (x, y) = two(x, y, b);
            let z = built(z, b, pool);
            b.cond(x, y, z)
        }
        Seq(x, y) => {
            let (x, y) = two(x, y, b);
            b.seq(x, y)
        }
        Dot(x, name, at) => {
            let x = built(x, b, pool);
            b.dot(x, name, *at, false)
        }
        Index(x, y) => {
            let (x, y) = two(x, y, b);
            b.index(x, y)
        }
        Length(x) => {
            let x = built(x, b, pool);
            b.length(x)
        }
        Call(f, args) => {
            let f = built(f, b, pool);
            let mark = pushed(args, b, pool);
            b.call(f, mark, 0, false)
        }
        Array(items) => {
            let mark = pushed(items, b, pool);
            b.array(mark, 1)
        }
        Tuple(items) | Constant(items) | Record(items) => {
            let tag = if matches!(t, Record(_)) { record(items.len()) } else { TagInfo::Tuple };
            let mark = pushed(items, b, pool);
            pool.tags.push(tag.clone());
            b.block_literal(mark, &tag, pool.tags.len() as u32 - 1, if matches!(t, Constant(_)) { 2 } else { 0 })
        }
        Sparse(items, count) => {
            let values: Vec<T> = items.iter().map(|item| item.1.clone()).collect();
            let (mark, tag) = (pushed(&values, b, pool), sparse(items, *count));
            pool.tags.push(tag.clone());
            b.block_literal(mark, &tag, pool.tags.len() as u32 - 1, 0)
        }
        Tag(x) => {
            let x = built(x, b, pool);
            b.dot(x, "TAG", Option::None, true)
        }
        Some(x) => {
            let x = built(x, b, pool);
            b.optional(x, Option::None)
        }
        Fun(count) => {
            let (mark, header) = (b.stage_mark(), pool.functions);
            pool.functions += 1;
            let body = b.list(mark);
            b.function(header, 20..20 + *count, 0, Option::None, body)
        }
        IsArray(x) => {
            let array = b.named("Array", true);
            let callee = b.dot(array, "isArray", Option::None, false);
            let mark = pushed(std::slice::from_ref(x), b, pool);
            b.call(callee, mark, 0, false)
        }
        Import(module, member) => {
            let kind = Module::External { name: format!("m{module}"), default: false, import_attributes: Option::None };
            b.qualified(*module, &kind, Option::Some(member), Imported { import: 0, member: 0 }, 0)
        }
        Global(name) => b.reference(global(name), var::GLOBAL),
    }
}

const _: () = assert!(fun::METHOD != 0);

/// The references and function literals at or below `value`.
fn references<'a>(b: &mut Builder<'a>, value: &J<'a>) -> Vec<Released> {
    let mut found = Vec::new();
    b.references(value, |_, reference| found.extend(as_released(reference)));
    found
}

/// `v9 = value;`.
fn text<'a>(b: &mut Builder<'a>, value: J<'a>) -> String {
    let (mark, name) = (b.stage_mark(), b.reference(9, 0));
    let assignment = b.bin(BinOp::Eq, name, value);
    let statement = b.exp(assignment);
    b.stage(statement);
    let list = b.list(mark);
    let list = b.seal(list, &Names::new()).unwrap();
    let body = b.statements_of(list);
    print_with_copies(b, body, 2 * COPIES, COPIES).replace(&format!("v{INTEGERS}."), "Primitive_int.")
}

fn legacy_text(a: &JsArena, value: Expr) -> String {
    let text = crate::js_ir::printer::print_expr_with_options(a, value, 1, false, false);
    reformat(&format!("v9 = {text};"), mode()).unwrap()
}

/// `t` with a reference for each leaf that a substitution can bring, which are
/// taken out in order. A literal to the right of `/`, `%` or `**` stays: put
/// there later it would make the operation pure, a fact of the nodes above,
/// which [`Builder::substitute_parameters`] does not write and no rule reads after it.
fn without_leaves(t: &T, leaves: &mut Vec<T>) -> T {
    let mut each = |t: &T| Box::new(without_leaves(t, leaves));
    match t {
        // The name an assignment writes is none that a substitution replaces.
        Bin(BinOp::Eq, x, y) if matches!(**x, Var(_)) => Bin(BinOp::Eq, x.clone(), each(y)),
        Bin(op @ (BinOp::Div | BinOp::Mod | BinOp::Pow), x, y) if matches!(**y, Int(_) | Float(_) | Big(..)) => {
            Bin(*op, each(x), y.clone())
        }
        Bin(op, x, y) => Bin(*op, each(x), each(y)),
        Not(x) => Not(each(x)),
        Typeof(x) => Typeof(each(x)),
        Nullish(x) => Nullish(each(x)),
        Append(x, y) => Append(each(x), each(y)),
        Cond(x, y, z) => Cond(each(x), each(y), each(z)),
        Seq(x, y) => Seq(each(x), each(y)),
        Dot(x, name, at) => Dot(each(x), name, *at),
        Index(x, y) => Index(each(x), each(y)),
        Length(x) => Length(each(x)),
        Call(f, args) => Call(each(f), args.iter().map(|x| *each(x)).collect()),
        Array(items) => Array(items.iter().map(|x| *each(x)).collect()),
        Tuple(items) => Tuple(items.iter().map(|x| *each(x)).collect()),
        Constant(items) => Constant(items.iter().map(|x| *each(x)).collect()),
        Record(items) => Record(items.iter().map(|x| *each(x)).collect()),
        Sparse(items, count) => Sparse(items.iter().map(|(at, x)| (*at, *each(x))).collect(), *count),
        Tag(x) => Tag(each(x)),
        Some(x) => Some(each(x)),
        // A substitution does not walk past a function.
        Fun(_) | Import(..) => t.clone(),
        IsArray(x) => IsArray(each(x)),
        leaf => {
            leaves.push(leaf.clone());
            Var(LATER + leaves.len() as u32 - 1)
        }
    }
}

/// The variables that stand for a leaf that comes later.
const LATER: u32 = 100;

fn has_function(t: &T) -> bool {
    format!("{t:?}").contains("Fun(")
}

/// `t` with its leaves put there by a substitution.
fn substituted<'a>(t: &T, b: &mut Builder<'a>, pool: &mut Pool) -> J<'a> {
    let mut leaves = Vec::new();
    let shell = without_leaves(t, &mut leaves);
    let value = built(&shell, b, pool);
    let mut statement: S<'a> = b.exp(value);
    for (index, leaf) in leaves.iter().enumerate() {
        let replaced = substitute(b, &mut statement, LATER + index as u32, 1, |b| built(leaf, b, pool));
        assert_eq!(replaced, 1, "{t:?}");
    }
    let Statement::ExpressionStatement(node) = statement.stmt else { unreachable!("an expression") };
    b.held(node.unbox().expression)
}

type Old<'f> = &'f dyn Fn(&mut JsArena, &[Expr]) -> Expr;
type New<'f> = &'f dyn for<'a> Fn(&mut Builder<'a>, Vec<J<'a>>, &mut Pool) -> J<'a>;

/// The oracle of the header, for one list of operands.
fn oracle(operands: &[T], old: Old<'_>, new: New<'_>) -> String {
    let mut a = JsArena::default();
    let values: Vec<Expr> = operands.iter().map(|t| legacy(t, &mut a)).collect();
    let expected = old(&mut a, &values);
    let wanted = legacy_text(&a, expected);
    let later = !operands.iter().any(has_function);
    for substitution in [false, true] {
        if substitution && !later {
            continue;
        }
        let allocator = Allocator::default();
        let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
        let make = if substitution { substituted } else { built };
        let values: Vec<J<'_>> = operands.iter().map(|t| make(t, &mut b, &mut pool)).collect();
        let mut before: Vec<Released> = values.iter().flat_map(|value| references(&mut b, value)).collect();
        let result = new(&mut b, values, &mut pool);
        assert_eq!(b.row(&result.expr), result.row, "{operands:?}: the table row is the handle's");
        assert_eq!(b.operands.len(), 0, "{operands:?}: the operand stack is as it was");
        if !substitution {
            // A substitution does not write the facts of the nodes above.
            assert_eq!(result.row.has(flag::PURE), expression_has_no_side_effects(&a, expected), "{operands:?}: PURE");
            assert_eq!(
                result.row.has(flag::STRICT),
                crate::js_ir::build::expression_has_no_side_effects(&a, expected),
                "{operands:?}: STRICT"
            );
        }
        let mut after = references(&mut b, &result);
        after.append(&mut pool.released);
        before.append(&mut pool.copied);
        before.sort_unstable();
        after.sort_unstable();
        assert_eq!(before, after, "{operands:?}: the references kept and given back are all");
        assert_eq!(text(&mut b, result), wanted, "{operands:?}, substitution {substitution}");
    }
    wanted
}

fn append_oracle(x: &T, y: &T) -> String {
    oracle(&[x.clone(), y.clone()], &|a, e| E::string_append(e[0], e[1], a), &|b, mut e, pool| {
        let y = e.pop().unwrap();
        b.append_rule(e.pop().unwrap(), y, pool)
    })
}
fn length_oracle(x: &T, of: LengthObject) -> String {
    oracle(std::slice::from_ref(x), &|a, e| E::length(e[0], of, a), &|b, mut e, pool| b.length_rule(e.pop().unwrap(), of, pool))
}
fn nullish_oracle(x: &T) -> String {
    oracle(std::slice::from_ref(x), &|a, e| E::is_null_or_undefined(e[0], a), &|b, mut e, pool| b.is_nullish_rule(e.pop().unwrap(), pool))
}
fn bin_oracle(op: BinOp, x: &T, y: &T) -> String {
    oracle(&[x.clone(), y.clone()], &|a, e| E::bin(op, e[0], e[1], a), &|b, mut e, pool| {
        let y = e.pop().unwrap();
        b.bin_rule(op, e.pop().unwrap(), y, pool)
    })
}
fn not_oracle(x: &T) -> String {
    oracle(std::slice::from_ref(x), &|a, e| E::not(e[0], a), &|b, mut e, _| b.not_rule(e.pop().unwrap()))
}

/// One value of every kind the rules tell apart, and the near misses.
fn values() -> Vec<T> {
    vec![
        v(1),
        v(2),
        Global("a"),
        Global("b"),
        Int(0),
        Int(1),
        Int(-1),
        Int(i32::MIN),
        Int(i32::MAX),
        Float("0."),
        Float("1.5"),
        Big(true, "0"),
        Big(true, "7"),
        Big(false, "7"),
        Str(""),
        Str("a"),
        Str("é💚"),
        Template(""),
        Template("a"),
        Bool(true),
        Bool(false),
        Null,
        Undefined(false),
        Undefined(true),
        effect(),
        Call(v(0).into(), vec![Undefined(true)]),
        Call(v(0).into(), vec![Undefined(false), v(1)]),
        Typeof(v(1).into()),
        Typeof(effect().into()),
        Nullish(v(1).into()),
        not(v(1)),
        not(effect()),
        not(not(v(1))),
        dot(v(1), "a"),
        dot(v(1), "b"),
        dot(v(1), "a-b"),
        dot(v(1), "0"),
        Dot(v(1).into(), "a", Option::Some(0)),
        Dot(v(1).into(), "a", Option::Some(1)),
        dot(effect(), "a"),
        Index(v(1).into(), v(2).into()),
        Index(v(1).into(), Int(0).into()),
        Length(v(1).into()),
        Length(effect().into()),
        Array(vec![]),
        Array(vec![v(1), Int(2)]),
        Array(vec![effect()]),
        Tuple(vec![v(1), v(2)]),
        Tuple(vec![Int(1)]),
        Constant(vec![Int(1)]),
        Tuple(vec![v(1), effect()]),
        Record(vec![v(1), Undefined(false), Undefined(true), v(2)]),
        Record(vec![v(1), Undefined(true), Undefined(true), v(2)]),
        Record(vec![Undefined(false), effect()]),
        some(v(1)),
        some(some(v(1))),
        some(Int(1)),
        some(Undefined(false)),
        some(effect()),
        Fun(0),
        Fun(3),
        Seq(effect().into(), v(1).into()),
        Seq(v(1).into(), v(2).into()),
        Cond(v(1).into(), v(2).into(), Int(0).into()),
        append(v(1), v(2)),
        append(v(1), Str("a")),
        append(Str("a"), v(1)),
        append(v(1), Template("t")),
        append(Str(""), v(1)),
        bin(BinOp::EqEqEq, v(1), Null),
        bin(BinOp::NotEqEq, v(1), Undefined(false)),
        bin(BinOp::Lt, v(1), v(2)),
        bin(BinOp::Le, v(1), v(2)),
        bin(BinOp::Gt, v(1), v(2)),
        bin(BinOp::Ge, v(1), v(2)),
        bin(BinOp::FloatLt, v(1), v(2)),
        bin(BinOp::Plus, v(1), v(2)),
        bin(BinOp::Plus, effect(), Int(2)),
        bin(BinOp::Plus, v(1), Int(i32::MAX)),
        bin(BinOp::Minus, v(1), Int(2)),
        bin(BinOp::Div, v(1), Int(0)),
        bin(BinOp::Div, v(1), Int(2)),
        bin(BinOp::Eq, v(1), v(2)),
        bin(BinOp::Eq, dot(v(1), "a"), v(2)),
        bin(BinOp::Eq, dot(v(1), "a-b"), v(2)),
        bin(BinOp::Eq, Index(v(1).into(), v(3).into()), v(2)),
        bin(BinOp::And, v(1), v(2)),
        bin(BinOp::And, not(v(1)), bin(BinOp::EqEqEq, v(2), Int(1))),
        bin(BinOp::Or, not(v(1)), Int(1)),
        bin(BinOp::And, bin(BinOp::NotEqEq, v(1), Null), bin(BinOp::NotEqEq, v(1), Undefined(false))),
        bin(BinOp::Or, bin(BinOp::EqEqEq, v(1), Null), bin(BinOp::EqEqEq, v(1), Undefined(false))),
    ]
}

fn pairs(mut each: impl FnMut(&T, &T)) {
    let values = values();
    for x in &values {
        for y in &values {
            each(x, y);
        }
    }
}

#[test]
fn je1_an_append_is_that_of_the_rule_in_use() {
    pairs(|x, y| {
        append_oracle(x, y);
    });
}

#[test]
fn je2_a_length_is_that_of_the_rule_in_use() {
    for x in &values() {
        for of in [LengthObject::Array, LengthObject::String, LengthObject::Function] {
            length_oracle(x, of);
        }
    }
}

/// `fn.length` of a method does not count `this`, which its node lacks.
#[test]
fn je2_the_length_of_a_method_leaves_this_out() {
    let allocator = Allocator::default();
    let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
    let mark = b.stage_mark();
    let body = b.list(mark);
    let method = b.function(0, 20..23, fun::METHOD, Option::None, body);
    let length = b.length_rule(method, LengthObject::Function, &mut pool);
    assert_eq!(length.row.int(), Option::Some(2));
    assert_eq!(pool.released, [Released::Function(0)]);
}

#[test]
fn je3_a_nullish_test_is_that_of_the_rule_in_use() {
    for x in &values() {
        nullish_oracle(x);
    }
}

#[test]
fn je4_an_operation_is_that_of_the_rule_in_use() {
    use BinOp::*;
    for op in [Plus, Minus, Ge, Gt, EqEqEq] {
        pairs(|x, y| {
            bin_oracle(op, x, y);
        });
    }
    // Nothing is decided about these.
    for op in [Lt, Le, NotEqEq, FloatLt, FloatGe] {
        for x in &values() {
            for y in [Int(0), Int(-1), Null, x.clone()] {
                bin_oracle(op, x, &y);
                bin_oracle(op, &y, x);
            }
        }
    }
}

#[test]
fn je8_a_negation_is_that_of_the_rule_in_use() {
    let values = values();
    for x in &values {
        not_oracle(x);
        for op in [BinOp::And, BinOp::Or] {
            for y in &values {
                not_oracle(&bin(op, x.clone(), y.clone()));
            }
        }
    }
}

/// Pseudo random numbers, one sequence for each seed (xorshift).
struct Random(u64);
impl Random {
    fn below(&mut self, n: u32) -> u32 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) as u32 % n
    }
    fn of<X: Clone>(&mut self, of: &[X]) -> X {
        of[self.below(of.len() as u32) as usize].clone()
    }
    /// An operand of `rule` at most `depth` deep: mostly the kinds it reads.
    fn value(&mut self, rule: u32, depth: u32, all: &[T]) -> T {
        if depth == 0 || self.below(5) == 0 {
            return match rule {
                1 if self.below(4) != 0 => self.of(&[Str("a"), Str(""), Template("t"), v(1), Str("b")]),
                _ => self.of(all),
            };
        }
        let mut next = || Box::new(self.value(rule, depth - 1, all));
        match rule {
            1 => Append(next(), next()),
            4 => match self.below(6) {
                0 | 1 => some(self.value(rule, depth - 1, all)),
                2 => Length(self.value(rule, depth - 1, all).into()),
                3 => Array(vec![self.value(rule, depth - 1, all)]),
                4 => Record(vec![self.value(rule, depth - 1, all), Undefined(false)]),
                _ => Index(self.value(rule, depth - 1, all).into(), v(1).into()),
            },
            _ => match self.below(6) {
                0 => not(self.value(rule, depth - 1, all)),
                1 => bin(BinOp::EqEqEq, self.value(rule, depth - 1, all), Null),
                2 => bin(BinOp::NotEqEq, v(1), self.value(rule, 0, all)),
                n => bin(
                    if n % 2 == 0 { BinOp::And } else { BinOp::Or },
                    self.value(rule, depth - 1, all),
                    self.value(rule, depth - 1, all),
                ),
            },
        }
    }
}

#[test]
fn generated_operands_agree_with_the_rules_in_use() {
    let all = values();
    // How often each rule left something other than the plain node.
    let mut decided = [0; 5];
    for seed in 1..=1_500u64 {
        let mut random = Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
        let (x, y) = (random.value(1, 4, &all), random.value(1, 4, &all));
        decided[0] += usize::from(append_oracle(&x, &y) != plain(&append(x, y)));
        let x = random.value(4, 3, &all);
        let (op, l, y) = match random.below(5) {
            0 => (BinOp::Ge, Length(x.clone().into()), random.of(&[Int(0), Int(0), Int(1)])),
            1 => (BinOp::Gt, Length(x.clone().into()), random.of(&[Int(0), Int(0), Int(1)])),
            2 => (BinOp::Plus, x.clone(), Int(random.below(9) as i32 - 6)),
            3 => (BinOp::EqEqEq, some(x.clone()), some(random.value(4, 2, &all))),
            _ => (BinOp::EqEqEq, x.clone(), random.of(&[Null, Undefined(false), Int(1), v(1)])),
        };
        decided[1] += usize::from(bin_oracle(op, &l, &y) != plain(&bin(op, l, y)));
        decided[2] += usize::from(length_oracle(&x, LengthObject::Array) != plain(&Length(x.clone().into())));
        decided[3] += usize::from(nullish_oracle(&x) != plain(&Nullish(x.into())));
        let x = random.value(8, 4, &all);
        decided[4] += usize::from(not_oracle(&x) != plain(&not(x)));
    }
    assert!(decided.iter().all(|count| *count > 100), "{decided:?}");
}

fn plain(t: &T) -> String {
    let mut a = JsArena::default();
    let value = legacy(t, &mut a);
    legacy_text(&a, value)
}

/// `===` reads through two `Some` that print as calls: they are gone, and the
/// lowering counts them.
#[test]
fn an_equality_gives_back_the_calls_it_reads_through() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let mut pool = Pool::default();
    let [left, right] = [1, 2].map(|variable| {
        let value = b.reference(variable, 0);
        b.optional(value, Option::Some(9))
    });
    let equal = b.bin_rule(BinOp::EqEqEq, left, right, &mut pool);
    assert_eq!(equal.row.kind, Kind::Bin);
    assert_eq!(pool.released, [Released::Wrapped, Released::Wrapped]);
}

/// The equality of the rules is the one in use, on every pair of values and on
/// pairs of one shape with one leaf apart.
#[test]
fn an_equality_is_the_one_in_use() {
    let check = |x: &T, y: &T| {
        let mut a = JsArena::default();
        let (l, r) = (legacy(x, &mut a), legacy(y, &mut a));
        let expected = ocaml_eq_expression(&a, l, r);
        let allocator = Allocator::default();
        let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
        let (l, r) = (built(x, &mut b, &mut pool), built(y, &mut b, &mut pool));
        assert_eq!(b.equal(&l.expr, &r.expr, &pool, &mut 0), expected, "{x:?} and {y:?}");
        expected
    };
    let mut equal = 0;
    pairs(|x, y| equal += usize::from(check(x, y)));
    let all = values();
    for x in &all {
        for y in &all {
            for wrap in [
                |x: T| bin(BinOp::Eq, dot(v(1), "a"), x),
                |x: T| Seq(v(1).into(), x.into()),
                |x: T| Call(dot(v(1), "f").into(), vec![v(2), x]),
                |x: T| Record(vec![x, v(1)]),
                |x: T| Tuple(vec![v(1), x]),
                |x: T| Index(x.into(), v(1).into()),
            ] {
                equal += usize::from(check(&wrap(x.clone()), &wrap(y.clone())));
            }
        }
    }
    assert!(equal > 200, "{equal}");
}

/// A variable and the one a copy of its binder made are one.
#[test]
fn a_copied_variable_is_its_original() {
    let allocator = Allocator::default();
    let (mut b, pool) = (Builder::new(&allocator), Pool::default());
    for (y, expected) in [(1, true), (COPIES + 1, true), (2, false), (COPIES + 2, false)] {
        let (l, r) = (b.reference(1, 0), b.reference(y, 0));
        let mut steps = 0;
        assert_eq!(b.equal(&l.expr, &r.expr, &pool, &mut steps), expected);
        assert_eq!(steps, 1);
    }
}

/// What a constructor was given comes back in order, whatever its print form
/// leaves out, and by index too.
#[test]
fn a_node_taken_apart_gives_back_its_operands() {
    let what = |b: &Builder<'_>, expr: &Expression<'_>| {
        let row = b.rows[expr.node_id().index()];
        (row.kind, row.aux, row.payload)
    };
    let given = [v(1), Undefined(true), v(2), Undefined(false), effect()];
    let forms: [(&str, usize, New<'_>); 24] = {
        fn two<'a>(e: Vec<J<'a>>) -> (J<'a>, J<'a>) {
            let [x, y] = <[J<'a>; 2]>::try_from(e).unwrap_or_else(|_| panic!("two"));
            (x, y)
        }
        fn list<'a>(b: &mut Builder<'a>, e: Vec<J<'a>>) -> super::super::builder::Mark {
            let mark = b.mark();
            e.into_iter().for_each(|x| b.push(x));
            mark
        }
        [
            ("not", 1, &|b, mut e, _| b.not(e.pop().unwrap())),
            ("bnot", 1, &|b, mut e, _| b.bnot(e.pop().unwrap())),
            ("typeof", 1, &|b, mut e, _| b.typeof_(e.pop().unwrap())),
            ("nullish", 1, &|b, mut e, _| b.is_nullish(e.pop().unwrap())),
            ("length", 1, &|b, mut e, _| b.length(e.pop().unwrap())),
            ("dot", 1, &|b, mut e, _| b.dot(e.pop().unwrap(), "a", Option::None, false)),
            ("dot by key", 1, &|b, mut e, _| b.dot(e.pop().unwrap(), "a-b", Option::Some(1), false)),
            ("some", 1, &|b, mut e, _| b.optional(e.pop().unwrap(), Option::None)),
            ("some of the runtime", 1, &|b, mut e, _| b.optional(e.pop().unwrap(), Option::Some(9))),
            ("await", 1, &|b, mut e, _| b.await_(e.pop().unwrap())),
            ("spread", 1, &|b, mut e, _| b.spread(e.pop().unwrap())),
            ("bin", 2, &|b, e, _| {
                let (x, y) = two(e);
                b.bin(BinOp::Plus, x, y)
            }),
            ("and", 2, &|b, e, _| {
                let (x, y) = two(e);
                b.bin(BinOp::And, x, y)
            }),
            ("in", 2, &|b, e, _| {
                let (x, y) = two(e);
                b.in_(x, y)
            }),
            ("append", 2, &|b, e, _| {
                let (x, y) = two(e);
                b.str_append(x, y)
            }),
            ("seq", 2, &|b, e, _| {
                let (x, y) = two(e);
                b.seq(x, y)
            }),
            ("index", 2, &|b, e, _| {
                let (x, y) = two(e);
                b.index(x, y)
            }),
            ("cond", 3, &|b, e, _| {
                let [x, y, z] = <[J<'_>; 3]>::try_from(e).unwrap_or_else(|_| panic!("three"));
                b.cond(x, y, z)
            }),
            ("call", 0, &|b, mut e, _| {
                let f = e.remove(0);
                let mark = list(b, e);
                b.call(f, mark, 0, false)
            }),
            ("new", 0, &|b, mut e, _| {
                let f = e.remove(0);
                let mark = list(b, e);
                b.new_(f, mark)
            }),
            ("array", 0, &|b, e, _| {
                let mark = list(b, e);
                b.array(mark, 1)
            }),
            ("tuple", 0, &|b, e, pool| {
                let mark = list(b, e);
                pool.tags.push(TagInfo::Tuple);
                b.block_literal(mark, &TagInfo::Tuple, 0, 0)
            }),
            ("record", 0, &|b, e, pool| {
                let (tag, mark) = (record(e.len()), list(b, e));
                pool.tags.push(tag.clone());
                b.block_literal(mark, &tag, 0, 0)
            }),
            ("template", 0, &|b, e, _| {
                let segments = vec!["s"; e.len() + 1];
                let mark = list(b, e);
                b.template(segments.into_iter(), mark, 0)
            }),
        ]
    };
    for (name, arity, make) in forms {
        let counts = if arity == 0 { 1..=given.len() } else { arity..=arity };
        for count in counts {
            for start in 0..given.len() {
                let operands: Vec<T> = given.iter().cycle().skip(start).take(count).cloned().collect();
                let allocator = Allocator::default();
                let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
                let values: Vec<_> = operands.iter().map(|t| built(t, &mut b, &mut pool)).collect();
                let expected: Vec<_> = values.iter().map(|x| what(&b, &x.expr)).collect();
                let mut value = make(&mut b, values, &mut pool);
                assert_eq!(b.arity(&value.expr), count, "{name}");
                for (index, expected) in expected.iter().enumerate() {
                    let found = match b.operand(&value.expr, index) {
                        Operand::Node(expr) => what(&b, expr),
                        Operand::Undefined { unit } => (Kind::Undefined, u8::from(unit), 0),
                        Operand::Written(_) | Operand::Block(_) | Operand::Item { .. } => unreachable!("no assignment and no declared block"),
                    };
                    assert_eq!(found, *expected, "{name}, operand {index}");
                }
                let (id, row, steps) = (value.expr.node_id(), value.row, b.steps);
                assert_eq!(b.take_operands(&mut value), count as u32, "{name}");
                assert_eq!((value.expr.node_id(), value.row), (id, row), "{name}: the node stays");
                assert!(b.steps - steps <= 2 * count as u64 + 1, "{name}");
                let mut found = Vec::new();
                for _ in 0..count {
                    let operand = b.pop();
                    assert_eq!(b.row(&operand.expr), operand.row);
                    found.push(what(&b, &operand.expr));
                }
                assert_eq!(found, expected, "{name} of {operands:?}");
                assert_eq!(b.operands.len(), 0);
            }
        }
    }
}

/// What an assignment writes is its first operand.
#[test]
fn an_assignment_taken_apart_gives_back_its_target() {
    for target in [v(1), dot(v(1), "a"), dot(v(1), "a-b"), Index(v(1).into(), v(2).into())] {
        let allocator = Allocator::default();
        let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
        let value = built(&bin(BinOp::Eq, target.clone(), v(3)), &mut b, &mut pool);
        let Operand::Written(written) = b.operand(&value.expr, 0) else { panic!("what is written") };
        assert!(b.is_one_target(written, written, &pool, &mut Vec::new()));
        assert!(matches!(b.operand(&value.expr, 1), Operand::Node(_)));
        assert_eq!(b.unpack_rev(value), 2);
        let (left, right) = (b.pop(), b.pop());
        assert_eq!((right.row.kind, right.row.payload), (Kind::Var, 3));
        assert_eq!(text(&mut b, left), plain(&target));
        // The value alone: what is written is given back.
        let value = built(&bin(BinOp::Eq, target.clone(), v(3)), &mut b, &mut pool);
        let kept = b.keep_operand(value, 1, &mut pool);
        assert_eq!(kept.row.payload, 3);
        assert!(pool.released.iter().any(|given| matches!(given, Released::Var { variable: 1, .. })), "{target:?}");
    }
}

/// The location of a comparison and of a junction stays where it is negated,
/// a literal has none (`{e with expression_desc = ...}` against `bool`), and a
/// joined literal has the one OCaml's `concat` keeps.
#[test]
fn a_location_goes_where_ocaml_puts_it() {
    let allocator = Allocator::default();
    let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
    let (first, second) = (Span::new(1, 2), Span::new(3, 4));
    for (t, kept) in [
        (bin(BinOp::Lt, v(1), v(2)), true),
        (bin(BinOp::And, not(v(1)), Bool(true)), true),
        (Bool(true), false),
        (Int(0), false),
    ] {
        let mut value = built(&t, &mut b, &mut pool);
        *value.expr.span_mut() = first;
        let result = b.not_rule(value);
        assert_eq!(result.expr.span(), if kept { first } else { SPAN }, "{t:?}");
    }
    let id = pool.intern("a");
    // `(v1 ^ first) ^ second`, and `first ^ (second ^ v1)`.
    for to_the_right in [false, true] {
        let (mut x, mut y, one) = (b.string("a", id), b.string("a", id), b.reference(1, 0));
        *x.expr.span_mut() = first;
        *y.expr.span_mut() = second;
        let joined = if to_the_right {
            let right = b.str_append(y, one);
            b.append_rule(x, right, &mut pool)
        } else {
            let left = b.str_append(one, x);
            b.append_rule(left, y, &mut pool)
        };
        let Expression::BinaryExpression(node) = &joined.expr else { panic!("an append") };
        assert_eq!(if to_the_right { &node.left } else { &node.right }.span(), first);
    }
    // Two literals alone, and the literal behind a `+`.
    let (mut x, y) = (b.string("a", id), b.string("a", id));
    *x.expr.span_mut() = first;
    assert_eq!(b.append_rule(x, y, &mut pool).expr.span(), SPAN);
    let (one, mut negative) = (b.reference(1, 0), b.int(-3));
    *negative.expr.span_mut() = first;
    let difference = b.bin_rule(BinOp::Plus, one, negative, &mut pool);
    let Expression::BinaryExpression(node) = &difference.expr else { panic!("a difference") };
    assert_eq!(node.right.span(), first);
}

/// Each loop costs its chain, on a stack no recursion over it fits.
#[test]
fn a_chain_costs_its_length_on_a_small_stack() {
    std::thread::Builder::new().stack_size(256 << 10).spawn(chains).unwrap().join().unwrap();
}

fn chains() {
    type Chain = (&'static str, fn(&mut Builder<'_>, &mut Pool, usize) -> u64);
    fn chain<'a>(b: &mut Builder<'a>, n: usize, mut step: impl FnMut(&mut Builder<'a>, J<'a>) -> J<'a>) -> J<'a> {
        let mut value = b.reference(1, 0);
        for _ in 0..n {
            value = step(b, value);
        }
        value
    }
    /// A junction of `n` parts that can be negated, nested to one side.
    fn junction<'a>(b: &mut Builder<'a>, n: usize, right: bool, last: bool) -> J<'a> {
        let start = b.reference(1, 0);
        let mut value = if last { b.not(start) } else { start };
        for at in 0..n {
            let part = b.boolean(true);
            let op = if at % 3 == 0 { BinOp::And } else { BinOp::Or };
            value = if right { b.bin(op, part, value) } else { b.bin(op, value, part) };
        }
        value
    }
    let cases: [Chain; 7] = [
        ("append to the right", |b, pool, n| {
            let id = pool.intern("a");
            let value = chain(b, n, |b, value| {
                let part = b.string("a", id);
                b.str_append(part, value)
            });
            let first = b.string("a", id);
            let from = b.steps;
            let value = b.append_rule(first, value, pool);
            assert_eq!(b.half(&value, false).map(|row| pool.text(row.payload).len()), Option::Some(n + 1));
            b.steps - from
        }),
        ("append from both sides", |b, pool, n| {
            // `((.. ^ "a") ^ ..) ^ ("a" ^ (.. ^ ..))`: each join leaves the
            // next one, with an operand that waits.
            let id = pool.intern("a");
            let left = chain(b, n, |b, value| {
                let part = b.string("a", id);
                b.str_append(value, part)
            });
            let right = b.string("a", id);
            let from = b.steps;
            b.append_rule(left, right, pool);
            b.steps - from
        }),
        ("equal", |b, pool, n| {
            fn sum<'a>(b: &mut Builder<'a>, value: J<'a>) -> J<'a> {
                let part = b.reference(2, 0);
                b.bin(BinOp::Plus, part, value)
            }
            let (x, y) = (chain(b, n, sum), chain(b, n, sum));
            let mut steps = 0;
            assert!(b.equal(&x.expr, &y.expr, pool, &mut steps));
            steps as u64
        }),
        ("strict equality of options", |b, pool, n| {
            let x = chain(b, n, |b, value| b.optional(value, Option::None));
            let y = chain(b, n, |b, value| b.optional(value, Option::None));
            let from = b.steps;
            let value = b.bin_rule(BinOp::EqEqEq, x, y, pool);
            assert!(matches!(b.operand(&value.expr, 0), Operand::Node(expr) if b.row(expr).kind == Kind::Var));
            b.steps - from
        }),
        ("negation, to the left", |b, _, n| {
            let value = junction(b, n, false, true);
            let from = b.steps;
            assert_eq!(b.not_rule(value).row.kind, Kind::Bin);
            b.steps - from
        }),
        ("negation, to the right", |b, _, n| {
            let value = junction(b, n, true, true);
            let from = b.steps;
            assert_eq!(b.not_rule(value).row.kind, Kind::Bin);
            b.steps - from
        }),
        ("negation that the last part refuses", |b, _, n| {
            let value = junction(b, n, true, false);
            let from = b.steps;
            assert_eq!(b.not_rule(value).row.kind, Kind::Not);
            b.steps - from
        }),
    ];
    for (name, run) in cases {
        let [small, large] = [1_000, 10_000].map(|n| {
            let allocator = Allocator::default();
            run(&mut Builder::new(&allocator), &mut Pool::default(), n)
        });
        assert!(small >= 1_000, "{name}: {small}");
        assert!(large <= 10 * small + 20, "{name}: {small} and {large}");
        assert!(large <= 60_000, "{name}: {large}");
    }
}
