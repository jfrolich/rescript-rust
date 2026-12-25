//! The values whose call OCaml types by a rule of their own, which the type they
//! are declared with does not say (CHECKER_REWRITE.md 10.22, "R5b-3 as designed").
//!
//! A rule is a byte beside the value's scheme (`WalkState::rules`), written at the
//! value's first use in a unit, and bits 8 to 15 of [`super::Typed::flags`] of an
//! expression that is the value: braces and an annotation pass it on, as
//! `exp_desc` stays that of the inner expression in OCaml. Any other construct
//! drops it.

use super::super::graph::NONE;
use super::super::name_table::Name;
use super::super::scope::Scopes;
use super::super::segment::Segment;
use crate::parse_arena::ExprIdx;
use crate::parser::ast::ArgLabel;
use crate::raw_lambda::convert::primitive_reads_syntax;

/// The paths of `Unified_ops.index_by_path` (compiler/ml/unified_ops.ml:277), in
/// `Pervasives`: the first [`UNARY`] take one argument, the others two. The rule
/// of an operator is its index here and 1.
pub const OPERATORS: [&str; 16] = [
    "~+", "~-", "~~~", "+", "-", "*", "/", "%", "mod", "**", "<<", ">>", ">>>", "|||", "^^^", "&&&",
];
pub const UNARY: u8 = 3;
/// [`takes`]: the operator takes a `float`, a `bigint`, a `string`.
pub const FLOAT: u8 = 1;
pub const BIGINT: u8 = 2;
pub const STRING: u8 = 4;
/// By operator, the types it takes besides `int` (`specialization`,
/// compiler/ml/unified_ops.ml:73-275).
const TAKES: [u8; OPERATORS.len()] = [
    FLOAT | BIGINT,          // ~+
    FLOAT | BIGINT,          // ~-
    BIGINT,                  // ~~~
    FLOAT | BIGINT | STRING, // +
    FLOAT | BIGINT,          // -
    FLOAT | BIGINT,          // *
    FLOAT | BIGINT,          // /
    FLOAT | BIGINT,          // %
    FLOAT | BIGINT,          // mod
    FLOAT | BIGINT,          // **
    BIGINT,                  // <<
    BIGINT,                  // >>
    0,                       // >>>
    BIGINT,                  // |||
    BIGINT,                  // ^^^
    BIGINT,                  // &&&
];
/// `%raise`: a call is not expansive when its argument is not
/// (compiler/ml/typecore.ml:2119-2130).
pub const RAISE: u8 = 17;
/// `%component_identity`: the same (2068).
pub const COMPONENT_IDENTITY: u8 = 18;
/// `%ignore`: the argument may not be a function at the end of the unit
/// (4494-4507).
pub const IGNORE: u8 = 19;
/// `Primitive_promise.unsafe_async`: the result is unified with the expected type
/// before the argument is typed (2534, 2816).
pub const UNSAFE_ASYNC: u8 = 20;
/// `%makeref` with one parameter: an ordinary call, but `Rec_check` knows that it
/// makes a `ref` of its argument (compiler/ml/rec_check.ml:156-162). Only an
/// external of the unit has it as a rule; [`makes_ref`] asks one of another unit.
pub const MAKE_REF: u8 = 21;
/// A primitive that the lowering applies by the syntax of its call
/// (`raw_lambda::convert::primitive_reads_syntax`): an ordinary call to the checker,
/// but nothing for a derived item, which has no syntax.
pub const READS_SYNTAX: u8 = 22;

/// The rule of row `value` of the values of `unit`, found as `name`, or 0.
///
/// An operator and `unsafe_async` have theirs by the path they are found under
/// (`Path.name`, compiler/ml/typecore.ml:4373, 2518), so not through an alias of
/// their module (`own_path` says that it is none). The others have it by their
/// primitive, whatever the value is called. `%identity` has none: 4522 asks for it
/// at a callee whose type is a variable, and its declaration must be a function.
///
/// O(1) for a value that is no primitive, else its texts are compared: once a
/// value and unit.
pub fn rule_of(scopes: &Scopes, unit: u32, value: u32, name: Name, own_path: bool) -> u8 {
    let slot = &scopes.units[unit as usize];
    let primitive = slot.segment.signature.values[value as usize].primitive;
    if primitive == NONE {
        return 0;
    }
    let primitive = slot.segment.signature.primitives[primitive as usize].name;
    let rule = of_primitive(slot.segment.text(primitive));
    if rule != 0 || !own_path {
        return rule;
    }
    let name = scopes.names.text(name);
    match scopes.names.text(slot.name) {
        "Pervasives" => match OPERATORS.iter().position(|operator| *operator == name) {
            Some(at) => at as u8 + 1,
            None => 0,
        },
        "Primitive_promise" if name == "unsafe_async" => UNSAFE_ASYNC,
        _ => 0,
    }
}

/// Whether `rule` is that of an operator. O(1).
#[inline]
pub fn is_operator(rule: u8) -> bool {
    (1..=OPERATORS.len() as u8).contains(&rule)
}

/// The types the operator `rule` takes besides `int`. O(1).
#[inline]
pub fn takes(rule: u8) -> u8 {
    TAKES[rule as usize - 1]
}

/// The rule of an external by its primitive alone, or 0: all that one of the unit
/// itself has. O(1).
pub fn of_primitive(primitive: &str) -> u8 {
    match primitive {
        "%raise" => RAISE,
        "%component_identity" => COMPONENT_IDENTITY,
        "%ignore" => IGNORE,
        name if primitive_reads_syntax(name) => READS_SYNTAX,
        _ => 0,
    }
}

/// Whether row `value` of the values of a unit is an external `%makeref` of one
/// parameter. One comparison.
pub fn makes_ref(segment: &Segment, value: u32) -> bool {
    let primitive = segment.signature.values[value as usize].primitive;
    primitive != NONE && {
        let row = segment.signature.primitives[primitive as usize];
        row.arity == 1 && segment.text(row.name) == "%makeref"
    }
}

/// `rule` as bits of `Typed::flags`.
#[inline]
pub fn flags(rule: u8) -> u32 {
    u32::from(rule) << 8
}

/// The rule in `Typed::flags`, or 0.
#[inline]
pub fn of(flags: u32) -> u8 {
    (flags >> 8) as u8
}

/// Whether a call with `args` of a value with `rule` goes by it. A label does not
/// matter to an operator, and neither does a partial application. O(1).
pub fn applies(rule: u8, args: &[(ArgLabel, ExprIdx)]) -> bool {
    match rule {
        0 => false,
        MAKE_REF | READS_SYNTAX => false,
        COMPONENT_IDENTITY => true,
        RAISE | IGNORE | UNSAFE_ASYNC => matches!(args, [(ArgLabel::Nolabel, _)]),
        operator => args.len() == if operator <= UNARY { 1 } else { 2 },
    }
}
