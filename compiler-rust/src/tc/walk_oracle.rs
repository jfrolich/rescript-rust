//! The oracle of generated units with values (CHECKER_REWRITE.md 10.22): a seed
//! gives the text of a unit, today's checker and the new one get it, and they
//! agree when both refuse it or both accept it with the same types of its
//! values and the same declarations. OCaml judges the same texts through the
//! files that `write_units_for_ocaml` leaves (`walk_tests`).
//!
//! A slice adds its constructs to [`E`] and to [`expression`].

use super::Stop;
use super::decl_oracle::{
    NewSide, Rng, Verdict, parsed, todays_answer_opened, unit_of, without_positions,
};
use super::nested_values::{nested_values, values_of_unit};
use super::unit::{Opens, Unit};
use crate::cmi::persistent_env::ModuleRegistry;
use crate::driver::{CompilerOptions, compile_source_in_process};
use std::fmt::Write;

/// A pattern of a generated unit: a name or `_`, and its annotation. Its `let` is
/// `let rec` when the first one says so.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct P {
    name: Option<u8>,
    of: Option<&'static str>,
    recursive: bool,
    /// A pattern of [`SHAPES`] with the name in it.
    shape: Option<&'static str>,
}

/// The types of the patterns with a shape, in two orders: the last one of a
/// field or a constructor is what it is taken for without an expected type.
const RECORDS: [&str; 2] = [
    "int\ntype rb = {p: int, q: string}\ntype ra = {p: int}\ntype u = A | B\ntype w = A | C\n\
     type o<'a> = {v: 'a}",
    "int\ntype o<'a> = {v: 'a}\ntype w = A | C\ntype u = A | B\ntype ra = {p: int}\n\
     type rb = {p: int, q: string}",
];

/// The patterns over [`RECORDS`]. `@` is the name, or `_`. A local `let` of one is a
/// `switch` (compiler/frontend/bs_builtin_ppx.ml:373-400), and not one at the top of
/// the unit or beside another. None can fail: at the top of a unit the
/// lowering refuses that (compiler/ml/translmod.ml:534), and no checker.
const SHAPES: [&str; 9] = [
    "{p: @}", "{p: @, q: _}", "{p: _, q: @}", "{v: @}", "{v: {p: @}}", "{p: _} as @",
    "{v: B | A} as @", "{v: A | C} as @", "{v: A | B} as @",
];

/// Values for them.
const RECORD_VALUES: [&str; 9] = [
    "{p: 1, q: \"s\"}", "{p: 1}", "{v: A}", "{v: B}", "{v: C}", "{v: {p: 1}}", "{v: {p: 1, q: \"s\"}}",
    "{v: x => x}", "{{p: 1, q: \"s\"}}",
];

/// A pattern without annotation.
const fn bare(name: Option<u8>) -> P {
    P {
        name,
        of: None,
        recursive: false,
        shape: None,
    }
}

/// An expression of a generated unit. `x<i>` are the names of values.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum E {
    /// A constant as written.
    Constant(&'static str),
    Name(u8),
    /// `{let p0 = e0 and p1 = e1; below}`. `None` is `_`.
    Let(Vec<(P, E)>, Box<E>),
    Function(Vec<P>, Box<E>),
    /// The same with labels. An optional parameter has a default, or is written `=?`.
    Labelled(Vec<(L, P, Option<E>)>, Box<E>),
    /// `(e: t)`.
    Typed(Box<E>, &'static str),
    /// The callee, the arguments, and whether the call is partial (`f(1, ...)`).
    Call(Box<E>, Vec<(L, E)>, bool),
    Braces(Box<E>),
    /// The condition and both branches in a form of [`CONDITIONALS`].
    If(usize, Box<[E; 3]>),
    /// `if c {a}`.
    When(Box<[E; 2]>),
    /// A row of [`SMALL`], the name it is given, and its parts.
    Small(usize, u8, Vec<E>),
    /// `{Vals.f2: Vals.mk(a, b)}`: a field of polymorphic type, whose value is
    /// typed twice (compiler/ml/typecore.ml:4327-4357).
    Field(Box<[E; 2]>),
    /// A value of another unit, as written: a row of [`OUTSIDE`].
    Outside(&'static str),
}

/// The other units of a generated unit, in the order to compile them. `Vals`
/// has each way a published type is made of nodes: closed and generic, with
/// types of its own, of a module in it, abbreviations, a type shared with
/// another item because that item gave it (`later`), and such a type in a generic
/// one: in a list (`near`, `far`), a parameter (`hold`) and a result (`fetch`).
/// `Via` names them through aliases, and publishes types that do.
pub(crate) const LIBRARY: [(&str, &str); 2] = [
    (
        "Vals",
        "type num = int\ntype shape = A | B(int)\ntype box<'a> = {it: 'a}\n\
         type cell<'a> = {mutable at: 'a}\ntype opt<'a> = Nil | One('a)\n\
         type pair<'a, 'b> = ('a, 'b)\ntype both<'a> = pair<'a, box<'a>>\n\
         let num: num = 2\nlet yes = true\nlet shape = A\nlet unit = ()\n\
         let same = x => x\nlet pick = (c, x, y) => c ? x : y\n\
         let app = (f, x) => f(x)\nlet put = x => {it: x}\nlet take = b => b.it\n\
         let pair: ('a, 'b) => pair<'a, 'b> = (x, y) => (x, y)\n\
         let both: 'a => both<'a> = x => (x, {it: x})\n\
         let first: pair<'a, 'b> => 'a = ((x, _)) => x\n\
         type of_array<'a> = list<'b> constraint 'a = array<'b>\n\
         type field = {f2: 'b. of_array<array<'b>>}\n\
         let mk = (x, y) => list{}\nlet nil = () => []\n\
         let eq = (x, y) => pick(yes, x, y)\nlet two = (x, y) => x\n\
         let later = {at: Nil}\nlet given = later.at = One(shape)\n\
         let other = {at: Nil}\nlet near = x => (x, later)\nlet far = x => (x, other)\n\
         let hold = (x, v) => {let _ = other.at = v; x}\n\
         let fetch = x => {let _ = x; other}\nlet gave = other.at = One(yes)\n\
         let nested = x => put(put(x))\n\
         module Sub = {\n  type t = string\n  type s<'a> = array<('a, t)>\n\
         \x20 let text: t = \"s\"\n  let many: 'a => s<'a> = x => [(x, text)]\n\
         \x20 let shape = B(1)\n  let is = (s: shape) => {let _ = s; yes}\n\
         \x20 module Deep = {\n    type d<'a> = D('a, t)\n    let make = x => D(x, text)\n  }\n}\n",
    ),
    (
        "Via",
        "module V = Vals\nmodule S = Vals.Sub\nmodule Deep = S.Deep\n\
         let num = V.num\nlet put: 'a => V.box<'a> = V.put\n\
         let many = x => S.many(V.put(x))\nlet deep = Deep.make\n",
    ),
];

/// The paths to them that a generated unit uses, and how many arguments each
/// takes. The last ones name nothing.
const OUTSIDE: [(&str, Option<usize>); 40] = [
    ("Vals.num", None),
    ("Vals.yes", None),
    ("Vals.shape", None),
    ("Vals.unit", None),
    ("Vals.same", Some(1)),
    ("Vals.pick", Some(3)),
    ("Vals.app", Some(2)),
    ("Vals.put", Some(1)),
    ("Vals.take", Some(1)),
    ("Vals.pair", Some(2)),
    ("Vals.both", Some(1)),
    ("Vals.first", Some(1)),
    ("Vals.later", None),
    ("Vals.other", None),
    ("Vals.near", Some(1)),
    ("Vals.far", Some(1)),
    ("Vals.hold", Some(2)),
    ("Vals.fetch", Some(1)),
    ("Vals.nested", Some(1)),
    ("Vals.Sub.text", None),
    ("Vals.Sub.many", Some(1)),
    ("Vals.Sub.shape", None),
    ("Vals.Sub.is", Some(1)),
    ("Vals.Sub.Deep.make", Some(1)),
    ("Via.num", None),
    ("Via.put", Some(1)),
    ("Via.many", Some(1)),
    ("Via.deep", Some(1)),
    ("Via.V.yes", None),
    ("Via.V.put", Some(1)),
    ("Via.V.take", Some(1)),
    ("Via.V.both", Some(1)),
    ("Via.V.first", Some(1)),
    ("Via.V.later", None),
    ("Via.V.Sub.many", Some(1)),
    ("Via.S.many", Some(1)),
    ("Via.S.is", Some(1)),
    ("Via.S.Deep.make", Some(1)),
    ("Via.Deep.make", Some(1)),
    ("Vals.Sub.missing", None),
];

/// Those a unit names that is compiled with `-open Vals -open Via`: `num`,
/// `put` and `many` are `Via`'s.
const OPENED: [(&str, Option<usize>); 18] = [
    ("num", None),
    ("put", Some(1)),
    ("many", Some(1)),
    ("deep", Some(1)),
    ("yes", None),
    ("same", Some(1)),
    ("take", Some(1)),
    ("pick", Some(3)),
    ("later", None),
    ("far", Some(1)),
    ("fetch", Some(1)),
    ("nested", Some(1)),
    ("Sub.many", Some(1)),
    ("V.put", Some(1)),
    ("V.take", Some(1)),
    ("S.text", None),
    ("Deep.make", Some(1)),
    ("Vals.put", Some(1)),
];

/// The unit of [`Around::Operators`] besides `Pervasives`: abbreviations of the
/// base types, and primitives with a rule under other names.
pub(crate) const KINDS: &str = "type num = int\ntype real = float\ntype text = string\n\
     type big = bigint\ntype far = real\nlet num: num = 1\nlet real: real = 1.5\n\
     let text: text = \"s\"\nlet big: big = 1n\nlet far: far = 2.5\nlet yes = true\n\
     let of_num = (x: num) => x\nlet of_real = (x: real) => x\nlet of_text = (x: text) => x\n\
     let of_big = (x: big) => x\nlet of_far = (x: far) => x\nlet same = x => x\n\
     let less = (a: 'a, b: 'a) => {let _ = (a, b); yes}\n\
     external keep: 'a => 'a = \"%component_identity\"\nexternal drop: 'a => unit = \"%ignore\"\n\
     external drop_too: (~k: int=?, 'a) => unit = \"%ignore\"\n\
     external drop_both: ('a, int) => unit = \"%ignore\"\n";

const OPERATED: [(&str, Option<usize>); 40] = [
    ("\\\"+\"", Some(2)),
    ("\\\"+\"", Some(2)),
    ("\\\"+\"", Some(2)),
    ("\\\"+\"", Some(2)),
    ("\\\"-\"", Some(2)),
    ("\\\"-\"", Some(2)),
    ("\\\"*\"", Some(2)),
    ("\\\"/\"", Some(2)),
    ("\\\"%\"", Some(2)),
    ("\\\"mod\"", Some(2)),
    ("\\\"**\"", Some(2)),
    ("\\\"<<\"", Some(2)),
    ("\\\">>\"", Some(2)),
    ("\\\">>>\"", Some(2)),
    ("\\\"|||\"", Some(2)),
    ("\\\"^^^\"", Some(2)),
    ("\\\"&&&\"", Some(2)),
    ("\\\"~-\"", Some(1)),
    ("\\\"~+\"", Some(1)),
    ("\\\"~~~\"", Some(1)),
    ("Pervasives.\\\"+\"", Some(2)),
    ("ignore", Some(1)),
    ("throw", Some(1)),
    ("Kinds.keep", Some(1)),
    ("Kinds.drop", Some(1)),
    ("Kinds.num", None),
    ("Kinds.real", None),
    ("Kinds.real", None),
    ("Kinds.text", None),
    ("Kinds.big", None),
    ("Kinds.far", None),
    ("Kinds.yes", None),
    ("Kinds.of_num", Some(1)),
    ("Kinds.of_real", Some(1)),
    ("Kinds.of_text", Some(1)),
    ("Kinds.of_big", Some(1)),
    ("Kinds.of_far", Some(1)),
    ("Kinds.same", Some(1)),
    ("Kinds.less", Some(2)),
    ("missing", None),
];

/// What a generated unit can name besides its own values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Around {
    Nothing,
    /// The units of [`LIBRARY`].
    Library,
    /// The same, compiled with [`OPENS`].
    Opened,
    /// `Pervasives`, opened, and [`KINDS`].
    Operators,
}

/// The modules a unit [`Around::Opened`] is compiled with an `-open` of.
pub(crate) const OPENS: [&str; 2] = ["Vals", "Via"];

impl Around {
    fn values(self) -> &'static [(&'static str, Option<usize>)] {
        match self {
            Around::Nothing => &[],
            Around::Library => &OUTSIDE,
            Around::Opened => &OPENED,
            Around::Operators => &OPERATED,
        }
    }

    pub fn opens(self) -> Vec<String> {
        match self {
            Around::Opened => OPENS.map(str::to_string).to_vec(),
            Around::Operators => vec!["Pervasives".to_string()],
            Around::Nothing | Around::Library => Vec::new(),
        }
    }
}

/// A small construct: its text around and between its parts, where `@` is a name.
struct Small {
    text: &'static [&'static str],
    name: SmallName,
}

/// What the name in a [`Small`] is.
#[derive(Clone, Copy, PartialEq)]
enum SmallName {
    None,
    /// A value in scope.
    Used,
    /// Bound in the last part.
    Bound,
}

const fn small(name: SmallName, text: &'static [&'static str]) -> Small {
    Small { text, name }
}

const SMALL: [Small; 26] = [
    small(SmallName::None, &["{", "; ", "}"]),
    small(SmallName::None, &["{", "; ", "; ", "}"]),
    small(SmallName::None, &["(while ", " {", "})"]),
    small(
        SmallName::None,
        &["(while ", " {", "; if ", " {break}; ", "})"],
    ),
    small(SmallName::None, &["(while ", " {continue; ", "})"]),
    small(SmallName::Bound, &["(for @ in ", " to ", " {", "})"]),
    small(SmallName::Bound, &["(for @ of ", " {", "})"]),
    small(SmallName::Bound, &["(for @ of [", ", ", "] {", "})"]),
    small(SmallName::None, &["`a${", "}`"]),
    small(SmallName::None, &["`a${", "}b${", "}`"]),
    small(SmallName::Used, &["(@`a${", "}`)"]),
    small(SmallName::Used, &["(@`a${", "}b${", "}`)"]),
    small(SmallName::None, &["assert(", ")"]),
    small(SmallName::None, &["{assert(false); ", "}"]),
    small(SmallName::None, &["(try ", " catch {| _ => ", "})"]),
    small(SmallName::None, &["(try ", " finally {", "})"]),
    small(
        SmallName::Bound,
        &["(switch ", " {| exception _ => ", " | @ => ", "})"],
    ),
    small(
        SmallName::Bound,
        &["(try ", " catch {| Failure(@) => ", "})"],
    ),
    small(
        SmallName::None,
        &["{exception E(int); try ", " catch {| E(_) => ", "}}"],
    ),
    small(SmallName::None, &["dict{\"a\": ", ", \"b\": ", "}"]),
    small(SmallName::None, &["dict{...", ", \"b\": ", "}"]),
    small(SmallName::None, &["[", ", ...", "]"]),
    small(SmallName::None, &["list{...", ", ", "}"]),
    small(
        SmallName::Bound,
        &["(switch ", " {| dict{\"a\": @} => ", "})"],
    ),
    small(
        SmallName::Bound,
        &["(switch ", " {| dict{\"a\": ?@, \"b\": 1} => ", "})"],
    ),
    small(SmallName::None, &["{break; ", "}"]),
];

/// The label of an argument.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum L {
    Plain,
    /// `~a<i>=e`.
    Named(u8),
    /// `~a<i>=?e`.
    Optional(u8),
    /// Of a function that is seen to have the optional parameter: a call may give it
    /// either way, or leave it out. In no call.
    Declared(u8),
}

/// An item of a generated unit.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Item {
    Let(Vec<(P, E)>),
    /// `type t<n> = body`, `n` its place in the unit.
    Type(&'static str),
    /// An expression alone.
    Evaluated(E),
}

/// What the generator knows of each name in scope, the labels of its parameters
/// (those of a parameter are what its first call says), and the values around the
/// unit.
struct Known {
    rows: Vec<(u8, Option<Vec<L>>)>,
    outside: &'static [(&'static str, Option<usize>)],
    /// The unit has [`RECORDS`].
    records: bool,
}

impl std::ops::Deref for Known {
    type Target = Vec<(u8, Option<Vec<L>>)>;
    fn deref(&self) -> &Self::Target {
        &self.rows
    }
}

impl std::ops::DerefMut for Known {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.rows
    }
}

const NAMES: u64 = 8;

/// What stands before each part of a conditional, and after the last. The last two
/// are one too (compiler/frontend/bs_builtin_ppx.ml:210-243), the parts of the last in the
/// other order.
const CONDITIONALS: [([&str; 3], &str); 4] = [
    (["((", ") ? (", ") : ("], "))"),
    (["(if ", " {", "} else {"], "})"),
    (["(switch {", "} { | true => ", " | false => "], "})"),
    (["(switch {", "} { | false => ", " | true => "], "})"),
];

/// The annotations. `'a` and `'b` are the same type in the whole item.
const ANNOTATIONS: [&str; 20] = [
    "int", "string", "'a", "'a", "'b", "_", "'a => 'a", "'a => 'b", "int => int", "int => 'a",
    "(int, 'a) => 'b", "(_, _) => _", "array<'a>", "option<int>", "('a, 'b)", "('a => 'b) => 'a",
    "int as 'a", "bool", "missing", "array<int, int>",
];

/// The polymorphic ones, of a `let` only.
const POLYMORPHIC: [&str; 9] = [
    "'a. 'a => 'a", "'a. 'a => int", "'a. 'a => 'b", "'a 'b. ('a, 'b) => 'a", "'c. int",
    "'a 'b. ('a => 'b, 'a) => 'b", "'a. ('a, 'a) => 'a", "'c. 'c => _", "'a. ('a => 'a) => 'a => 'a",
];

/// The last two of [`ANNOTATIONS`], which are errors, are rare.
fn annotation(rng: &mut Rng) -> &'static str {
    let count = if rng.below(12) == 0 { 20 } else { 18 };
    ANNOTATIONS[rng.below(count) as usize]
}

/// The patterns of one `let` or function: `_`, or a name none of the others has,
/// but for one time in 200. One in eight has an annotation.
fn patterns(rng: &mut Rng, count: usize) -> Vec<P> {
    let mut out: Vec<Option<u8>> = Vec::new();
    while out.len() < count {
        let name = (rng.below(12) != 0).then(|| rng.below(NAMES) as u8);
        if name.is_none() || !out.contains(&name) || rng.below(200) == 0 {
            out.push(name);
        }
    }
    let annotated = |name| P {
        name,
        of: (rng.below(8) == 0).then(|| annotation(rng)),
        recursive: false,
        shape: None,
    };
    out.into_iter().map(annotated).collect()
}

/// The parameters of the value of `e`, when its form says it.
fn arity(e: &E, known: &Known) -> Option<Vec<L>> {
    match e {
        E::Function(params, _) => Some(vec![L::Plain; params.len()]),
        E::Labelled(params, _) => {
            let labels = params.iter().map(|(label, ..)| match *label {
                L::Optional(name) => L::Declared(name),
                label => label,
            });
            Some(labels.collect())
        }
        E::Name(name) => known.iter().rev().find(|row| row.0 == *name)?.1.clone(),
        E::Let(_, below) | E::Braces(below) | E::Typed(below, _) => arity(below, known),
        E::If(_, parts) => arity(&parts[1], known),
        E::Outside(path) => {
            let count = known.outside.iter().find(|row| row.0 == *path)?.1?;
            Some(vec![L::Plain; count])
        }
        E::Constant(_) | E::Call(..) | E::When(_) | E::Small(..) | E::Field(_) => None,
    }
}

fn expression(rng: &mut Rng, known: &mut Known, depth: u32) -> E {
    let kind = if depth == 0 {
        rng.below(5)
    } else {
        rng.below(26)
    };
    let outside = known.outside;
    if !outside.is_empty() && kind <= 4 && rng.below(3) == 0 {
        return E::Outside(outside[rng.below(outside.len() as u64) as usize].0);
    }
    match kind {
        0 => E::Constant(["1", "\"s\"", "2.5", "'c'", "3n"][rng.below(5) as usize]),
        1..=4 if known.is_empty() || rng.below(100) == 0 => E::Name(rng.below(NAMES) as u8),
        1..=4 => E::Name(known[rng.below(known.len() as u64) as usize].0),
        5..=7 => {
            let bindings = bindings(rng, known, depth - 1);
            let mark = known.len();
            enter(known, &bindings);
            let below = expression(rng, known, depth - 1);
            known.truncate(mark);
            E::Let(bindings, Box::new(below))
        }
        8..=10 => {
            if rng.below(3) == 0 {
                return labelled(rng, known, depth);
            }
            let count = 1 + rng.below(3) as usize;
            let mut params = patterns(rng, count);
            if known.records && rng.below(6) == 0 {
                shaped(rng, &mut params[0]);
            }
            let mark = known.len();
            known.extend(params.iter().filter_map(|param| Some((param.name?, None))));
            let body = expression(rng, known, depth - 1);
            known.truncate(mark);
            E::Function(params, Box::new(body))
        }
        11 => E::Braces(Box::new(expression(rng, known, depth - 1))),
        12..=13 => {
            let condition = condition(rng, known, depth - 1);
            let first = expression(rng, known, depth - 1);
            // Two branches of one type are rare by chance.
            let second = match rng.below(2) {
                0 => first.clone(),
                _ => expression(rng, known, depth - 1),
            };
            let parts = [condition, first, second];
            E::If(rng.below(4) as usize, Box::new(parts))
        }
        14 if rng.below(3) == 0 => E::When(Box::new([
            condition(rng, known, depth - 1),
            condition(rng, known, depth - 1),
        ])),
        19 => {
            let inner = expression(rng, known, depth - 1);
            E::Typed(Box::new(inner), annotation(rng))
        }
        20..=24 => {
            // One in 20 has a `break` that no loop need be around.
            let form = match rng.below(20) {
                0 => SMALL.len() - 1,
                _ => rng.below(SMALL.len() as u64 - 1) as usize,
            };
            let name = match known.len() as u64 {
                count if SMALL[form].name == SmallName::Used && count != 0 => {
                    known[rng.below(count) as usize].0
                }
                _ => rng.below(NAMES) as u8,
            };
            let count = SMALL[form].text.len() - 1;
            let mark = known.len();
            let mut parts = Vec::new();
            for at in 0..count {
                if at + 1 == count && SMALL[form].name == SmallName::Bound {
                    known.push((name, None));
                }
                // The parts that are `bool`, `unit`, a collection or a `string` are
                // mostly parameters.
                parts.push(condition(rng, known, depth - 1));
            }
            known.truncate(mark);
            E::Small(form, name, parts)
        }
        _ => {
            let functions: Vec<_> = known.iter().filter(|row| row.1.is_some()).collect();
            let callee = match functions.len() as u64 {
                _ if !outside.is_empty() && rng.below(2) == 0 => {
                    let functions: Vec<_> = outside.iter().filter(|row| row.1.is_some()).collect();
                    E::Outside(functions[rng.below(functions.len() as u64) as usize].0)
                }
                0 => expression(rng, known, depth - 1),
                _ if rng.below(4) == 0 => expression(rng, known, depth - 1),
                count => E::Name(functions[rng.below(count) as usize].0),
            };
            let (labels, partial) = match arity(&callee, known) {
                Some(params) if rng.below(40) != 0 => arguments(rng, &params),
                other => {
                    let labels: Vec<_> = (0..1 + rng.below(3)).map(|_| label(rng)).collect();
                    if let (E::Name(name), None) = (&callee, other)
                        && let Some(row) = known.iter_mut().rev().find(|row| row.0 == *name)
                    {
                        row.1 = Some(labels.clone());
                    }
                    (labels, false)
                }
            };
            let operator = matches!(callee, E::Outside(path) if path.contains('"'));
            let kind = ["1", "2.5", "\"s\"", "3n"][rng.below(if operator { 4 } else { 1 }) as usize];
            let args = labels
                .into_iter()
                .map(|label| match if operator { rng.below(4) } else { 0 } {
                    0 | 1 => (label, expression(rng, known, depth - 1)),
                    2 => (label, E::Constant(kind)),
                    _ => (label, condition(rng, known, 0)),
                })
                .collect();
            E::Call(Box::new(callee), args, partial)
        }
    }
}

/// A function with labels, each parameter in the scope of those before it. A call
/// that leaves out the optional ones needs one that is not, mostly the last.
fn labelled(rng: &mut Rng, known: &mut Known, depth: u32) -> E {
    let count = 1 + rng.below(3) as usize;
    let mark = known.len();
    let mut params = Vec::new();
    for mut pattern in patterns(rng, count) {
        if known.records && rng.below(4) == 0 {
            shaped(rng, &mut pattern);
        }
        let label = label(rng);
        let default = match label {
            L::Optional(_) if rng.below(4) != 0 => Some(match pattern.shape {
                Some(_) => E::Constant(RECORD_VALUES[rng.below(RECORD_VALUES.len() as u64) as usize]),
                None => expression(rng, known, depth - 1),
            }),
            _ => None,
        };
        known.extend(pattern.name.map(|name| (name, None)));
        params.push((label, pattern, default));
    }
    if rng.below(3) != 0 {
        params.push((L::Plain, bare(None), None));
    }
    let body = expression(rng, known, depth - 1);
    known.truncate(mark);
    E::Labelled(params, Box::new(body))
}

/// An expression that may be a `bool`, or a `unit`: no constant is one, so
/// mostly the name of a value that no form says anything of, a parameter.
fn condition(rng: &mut Rng, known: &mut Known, depth: u32) -> E {
    let free: Vec<_> = known.iter().filter(|row| row.1.is_none()).collect();
    match free.len() as u64 {
        0 => expression(rng, known, depth),
        _ if rng.below(8) == 0 => expression(rng, known, depth),
        count => E::Name(free[rng.below(count) as usize].0),
    }
}

/// The names of optional labels are their own: today's checker takes an argument
/// without `?` for such a parameter also where OCaml stops with an assertion
/// (`Walker::option_part`; CHECKER_DEPARTURES.md, N-1).
fn label(rng: &mut Rng) -> L {
    match rng.below(6) {
        0..=2 => L::Plain,
        3 | 4 => L::Named(rng.below(3) as u8),
        _ => L::Optional(3 + rng.below(3) as u8),
    }
}

/// The labels of a call of a function with these parameters, and whether it is
/// partial: some left out, others exchanged, sometimes one too many or a wrong one.
fn arguments(rng: &mut Rng, params: &[L]) -> (Vec<L>, bool) {
    let partial = rng.below(4) == 0;
    let mut labels: Vec<L> = params.to_vec();
    labels.retain(|label| match label {
        L::Optional(_) | L::Declared(_) => rng.below(2) == 0,
        _ => !partial || rng.below(2) == 0,
    });
    for at in 1..labels.len() {
        if labels[at] != labels[at - 1] && rng.below(3) == 0 {
            labels.swap(at, at - 1);
        }
    }
    if rng.below(40) == 0 {
        let at = rng.below(labels.len() as u64 + 1) as usize;
        labels.insert(at, L::Named(rng.below(3) as u8));
    }
    if let Some(L::Named(name)) = labels.first().copied()
        && rng.below(20) == 0
    {
        labels[0] = L::Optional(name);
    }
    if labels.is_empty() {
        labels.push(L::Plain);
    }
    for label in &mut labels {
        if let L::Declared(name) = *label {
            *label = match rng.below(3) {
                0 => L::Optional(name),
                _ => L::Named(name),
            };
        }
    }
    (labels, partial)
}

/// `(x1, x2) => {let _ = x1(..); let x3 = x1(..); x3(..)}`: a function whose type
/// the first call says, called again with its arguments exchanged, left out or
/// not all given, and what that leaves called with the others. One argument in 30
/// has another type than its parameter. `x2` is what stands behind a `?`.
fn protocol(rng: &mut Rng) -> E {
    const CONSTANTS: [&str; 4] = ["1", "\"s\"", "2.5", "3n"];
    let value = |rng: &mut Rng, (label, constant): (L, usize)| {
        let argument = match label {
            L::Optional(_) => E::Name(2),
            _ if rng.below(30) == 0 => E::Constant(CONSTANTS[rng.below(4) as usize]),
            _ => E::Constant(CONSTANTS[constant]),
        };
        (label, argument)
    };
    let params: Vec<(L, usize)> = (0..2 + rng.below(4))
        .map(|_| (label(rng), rng.below(4) as usize))
        .collect();
    let all = params.iter().map(|&param| value(rng, param)).collect();
    let call = |name, args: Vec<(L, E)>, partial| E::Call(Box::new(E::Name(name)), args, partial);
    let first = call(1, all, false);
    let partial = rng.below(3) != 0;
    // A plain argument keeps its place among the plain ones, so those left out are
    // the last ones.
    let plain = params.iter().filter(|param| param.0 == L::Plain).count() as u64;
    let mut plain = if partial { rng.below(plain + 1) } else { plain };
    let some_plain = plain != 0;
    let (mut given, mut left) = (Vec::new(), Vec::new());
    for &param in &params {
        let now = match param.0 {
            L::Plain => {
                let now = plain != 0;
                plain = plain.saturating_sub(1);
                now
            }
            L::Named(_) => !partial || rng.below(2) == 0,
            L::Optional(_) | L::Declared(_) => rng.below(2) == 0,
        };
        if now {
            given.push(value(rng, param));
        } else if !matches!(param.0, L::Optional(_)) || (partial && plain == 0 && rng.below(2) == 0) {
            left.push(value(rng, param));
        }
    }
    for args in [&mut given, &mut left] {
        // Two of one label, and two without, keep their order.
        for at in 1..args.len() {
            if args[at].0 != args[at - 1].0 && rng.below(2) == 0 {
                args.swap(at, at - 1);
            }
        }
    }
    if given.is_empty() || (!some_plain && rng.below(20) == 0) {
        given.push((L::Plain, E::Constant("1")));
    }
    let below = match left.is_empty() {
        true => E::Name(3),
        false => call(3, left, rng.below(4) == 0),
    };
    let second = vec![(bare(Some(3)), call(1, given, partial))];
    let below = E::Let(vec![(bare(None), first)], Box::new(E::Let(second, Box::new(below))));
    E::Function(vec![bare(Some(1)), bare(Some(2))], Box::new(below))
}

/// `x1 => {let x2 = x3 => Vals.two(x1, x3); ..}`: `x2` has a generic part and one
/// of the function around it. It is used before a field of polymorphic type, in it
/// and after it, none to twice each, among uses that say what `x1` is.
fn around_a_field(rng: &mut Rng) -> E {
    let call = |name, args: Vec<E>| {
        let args = args.into_iter().map(|arg| (L::Plain, arg));
        E::Call(Box::new(name), args.collect(), false)
    };
    let constant = |rng: &mut Rng| {
        E::Constant(["1", "\"s\"", "[1]", "[\"s\"]", "[[2.5]]"][rng.below(5) as usize])
    };
    let used = |rng: &mut Rng| call(E::Name(2), vec![constant(rng)]);
    let part = |rng: &mut Rng| {
        let left = if rng.below(2) == 0 { E::Name(1) } else { used(rng) };
        let right = match rng.below(3) {
            0 => constant(rng),
            1 => return used(rng),
            _ => call(E::Outside("Vals.nil"), vec![E::Constant("()")]),
        };
        call(E::Outside("Vals.eq"), vec![left, right])
    };
    let two = call(E::Outside("Vals.two"), vec![E::Name(1), E::Name(3)]);
    let mut lets = vec![(Some(2), E::Function(vec![bare(Some(3))], Box::new(two)))];
    lets.extend((0..rng.below(3)).map(|_| (None, used(rng))));
    let field = E::Field(Box::new([part(rng), part(rng)]));
    lets.push((Some(4), field));
    lets.extend((0..rng.below(3)).map(|_| (None, part(rng))));
    let mut below = used(rng);
    for (name, body) in lets.into_iter().rev() {
        below = E::Let(vec![(bare(name), body)], Box::new(below));
    }
    E::Function(vec![bare(Some(1))], Box::new(below))
}

fn bindings(rng: &mut Rng, known: &mut Known, depth: u32) -> Vec<(P, E)> {
    let count = 1 + usize::from(rng.below(4) == 0);
    let mut names = patterns(rng, count);
    for name in &mut names {
        if rng.below(12) == 0 {
            name.of = Some(POLYMORPHIC[rng.below(9) as usize]);
        }
    }
    if known.records && rng.below(3) == 0 {
        shaped(rng, &mut names[0]);
        let bodies = names.into_iter().map(|name| {
            let body = match name.shape {
                Some(_) if rng.below(6) != 0 => {
                    E::Constant(RECORD_VALUES[rng.below(RECORD_VALUES.len() as u64) as usize])
                }
                _ => expression(rng, known, depth),
            };
            (name, body)
        });
        return bodies.collect();
    }
    if rng.below(4) != 0 {
        return names
            .into_iter()
            .map(|name| (name, expression(rng, known, depth)))
            .collect();
    }
    // Most bodies are functions, which know each other's parameters.
    names[0].recursive = true;
    let counts: Vec<_> = names
        .iter()
        .map(|_| (rng.below(5) != 0).then(|| 1 + rng.below(2) as usize))
        .collect();
    let mark = known.len();
    for (name, count) in names.iter().zip(&counts) {
        let labels = count.map(|count| vec![L::Plain; count]);
        known.extend(name.name.map(|name| (name, labels)));
    }
    let bodies = names.into_iter().zip(counts).map(|(name, count)| {
        let Some(count) = count else {
            return (name, expression(rng, known, depth));
        };
        let params = patterns(rng, count);
        let mark = known.len();
        known.extend(params.iter().filter_map(|param| Some((param.name?, None))));
        let body = expression(rng, known, depth);
        known.truncate(mark);
        (name, E::Function(params, Box::new(body)))
    });
    let bodies = bodies.collect();
    known.truncate(mark);
    bodies
}

/// `pattern` with a shape, and no annotation but sometimes a record's.
fn shaped(rng: &mut Rng, pattern: &mut P) {
    pattern.shape = Some(SHAPES[rng.below(SHAPES.len() as u64) as usize]);
    pattern.of = match rng.below(12) {
        0 => Some("ra"),
        1 => Some("rb"),
        _ => None,
    };
}

fn enter(known: &mut Known, bindings: &[(P, E)]) {
    let new: Vec<_> = bindings
        .iter()
        .filter_map(|(pattern, body)| {
            let labels = match pattern.shape {
                Some(_) => None,
                None => arity(body, known),
            };
            Some((pattern.name?, labels))
        })
        .collect();
    known.extend(new);
}

/// The unit of a seed: 1 to 8 items.
pub(crate) fn generate(seed: u64, around: Around) -> Vec<Item> {
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    // Unifications without an instance between them come first: half of the
    // units start with a function to apply.
    let mut known = Known {
        rows: Vec::new(),
        outside: around.values(),
        records: rng.below(3) == 0,
    };
    let mut items = Vec::new();
    if known.records {
        items.push(Item::Type(RECORDS[rng.below(2) as usize]));
    }
    if rng.below(2) == 0 {
        let identity = E::Function(vec![bare(Some(1))], Box::new(E::Name(1)));
        items.push(Item::Let(vec![(bare(Some(0)), identity)]));
        known.push((0, Some(vec![L::Plain])));
    }
    for _ in 0..1 + rng.below(7) {
        if rng.below(6) == 0 {
            let body = ["int", "array<string>", "A | B(int)", "{f: int}"];
            items.push(Item::Type(body[rng.below(4) as usize]));
            continue;
        }
        if rng.below(4) == 0 {
            let body = match around {
                Around::Library | Around::Opened if rng.below(2) == 0 => around_a_field(&mut rng),
                _ => protocol(&mut rng),
            };
            items.push(Item::Let(vec![(bare(Some(5)), body)]));
            known.push((5, None));
            continue;
        }
        if rng.below(10) == 0 {
            let depth = rng.below(3) as u32;
            items.push(Item::Evaluated(expression(&mut rng, &mut known, depth)));
            continue;
        }
        let depth = 1 + rng.below(4) as u32;
        let new = bindings(&mut rng, &mut known, depth);
        enter(&mut known, &new);
        items.push(Item::Let(new));
    }
    items
}

fn write_pattern(out: &mut String, pattern: P) {
    let name = pattern.name.map(|name| format!("x{name}"));
    let _ = match (pattern.shape, &name) {
        (Some(shape), Some(name)) => write!(out, "{}", shape.replace('@', name)),
        (Some(shape), None) => write!(out, "{}", shape.replace(" as @", "").replace('@', "_")),
        (None, name) => write!(out, "{}", name.as_deref().unwrap_or("_")),
    };
    if let Some(of) = pattern.of {
        let _ = write!(out, ": {of}");
    }
}

fn write_bindings(out: &mut String, bindings: &[(P, E)]) {
    for (at, (name, body)) in bindings.iter().enumerate() {
        out.push_str(match at {
            0 if name.recursive => "let rec ",
            0 => "let ",
            _ => " and ",
        });
        write_pattern(out, *name);
        out.push_str(" = ");
        write_expression(out, body);
    }
}

fn write_expression(out: &mut String, e: &E) {
    match e {
        E::Constant(text) | E::Outside(text) => out.push_str(text),
        E::Name(name) => write_pattern(out, bare(Some(*name))),
        E::Let(bindings, below) => {
            out.push('{');
            write_bindings(out, bindings);
            out.push_str("; ");
            write_expression(out, below);
            out.push('}');
        }
        E::Function(params, body) => {
            out.push('(');
            for (at, &param) in params.iter().enumerate() {
                out.push_str(if at == 0 { "(" } else { ", " });
                write_pattern(out, param);
            }
            out.push_str(") => ");
            write_expression(out, body);
            out.push(')');
        }
        E::Labelled(params, body) => {
            out.push('(');
            for (at, (label, pattern, default)) in params.iter().enumerate() {
                out.push_str(if at == 0 { "(" } else { ", " });
                if let L::Named(name) | L::Optional(name) = label {
                    let _ = write!(out, "~a{name} as ");
                }
                write_pattern(out, *pattern);
                match default {
                    Some(default) => {
                        out.push('=');
                        write_expression(out, default);
                    }
                    None if matches!(label, L::Optional(_)) => out.push_str("=?"),
                    None => {}
                }
            }
            out.push_str(") => ");
            write_expression(out, body);
            out.push(')');
        }
        E::Call(callee, args, partial) => {
            write_expression(out, callee);
            for (at, (label, arg)) in args.iter().enumerate() {
                out.push_str(if at == 0 { "(" } else { ", " });
                let _ = match label {
                    L::Plain | L::Declared(_) => Ok(()),
                    L::Named(name) => write!(out, "~a{name}="),
                    L::Optional(name) => write!(out, "~a{name}=?"),
                };
                write_expression(out, arg);
            }
            out.push_str(if *partial { ", ...)" } else { ")" });
        }
        E::Typed(inner, of) => {
            // What is written in parentheses of its own cannot stand here:
            // `((e: t): t)` is no syntax.
            let braces = match &**inner {
                E::Function(..) | E::Labelled(..) | E::Typed(..) | E::If(..) | E::When(_) => true,
                E::Call(callee, ..) => !matches!(**callee, E::Name(_) | E::Outside(_)),
                E::Constant(_) | E::Name(_) | E::Outside(_) => false,
                E::Let(..) | E::Braces(_) | E::Field(_) => false,
                E::Small(form, ..) => !SMALL[*form].text[0].starts_with('{'),
            };
            out.push_str(if braces { "({" } else { "(" });
            write_expression(out, inner);
            let _ = write!(out, "{}: {of})", if braces { "}" } else { "" });
        }
        E::Field(parts) => {
            for (before, part) in ["{Vals.f2: Vals.mk(", ", "].into_iter().zip(&**parts) {
                out.push_str(before);
                write_expression(out, part);
            }
            out.push_str(")}");
        }
        E::Braces(inner) => {
            out.push('{');
            write_expression(out, inner);
            out.push('}');
        }
        E::If(form, parts) => {
            let (before, end) = CONDITIONALS[*form];
            for (before, part) in before.into_iter().zip(&**parts) {
                out.push_str(before);
                write_expression(out, part);
            }
            out.push_str(end);
        }
        E::When(parts) => {
            for (before, part) in ["(if ", " {"].into_iter().zip(&**parts) {
                out.push_str(before);
                write_expression(out, part);
            }
            out.push_str("})");
        }
        E::Small(form, name, parts) => {
            for (at, text) in SMALL[*form].text.iter().enumerate() {
                out.push_str(&text.replace('@', &format!("x{name}")));
                if let Some(part) = parts.get(at) {
                    write_expression(out, part);
                }
            }
        }
    }
}

/// The text of a unit, one item a line.
pub(crate) fn source(items: &[Item]) -> String {
    let mut out = String::new();
    for (at, item) in items.iter().enumerate() {
        match item {
            Item::Let(bindings) => write_bindings(&mut out, bindings),
            Item::Evaluated(e) => write_expression(&mut out, e),
            Item::Type(body) => {
                // Ended, or `int` takes the parenthesis of the next item for its
                // arguments.
                let _ = write!(out, "type t{at} = {body};");
            }
        }
        out.push('\n');
    }
    out
}

/// Every expression one step smaller than `e`: a part in its place, or a
/// smaller part.
fn smaller(e: &E) -> Vec<E> {
    let mut out = vec![];
    if *e != E::Constant("1") {
        out.push(E::Constant("1"));
    }
    let boxed = |e: &E, make: &dyn Fn(Box<E>) -> E| -> Vec<E> {
        let mut out = vec![e.clone()];
        out.extend(smaller(e).into_iter().map(|e| make(Box::new(e))));
        out
    };
    match e {
        E::Constant(_) | E::Name(_) | E::Outside(_) => {}
        E::Braces(inner) => out.extend(boxed(inner, &E::Braces)),
        E::Typed(inner, of) => out.extend(boxed(inner, &|inner| E::Typed(inner, of))),
        E::If(form, parts) => {
            out.extend(parts.iter().cloned());
            for at in 0..parts.len() {
                for part in smaller(&parts[at]) {
                    let mut parts = parts.clone();
                    parts[at] = part;
                    out.push(E::If(*form, parts));
                }
            }
        }
        E::Field(parts) => {
            out.extend(parts.iter().cloned());
            for at in 0..parts.len() {
                for part in smaller(&parts[at]) {
                    let mut parts = parts.clone();
                    parts[at] = part;
                    out.push(E::Field(parts));
                }
            }
        }
        E::When(parts) => {
            out.extend(parts.iter().cloned());
            for at in 0..parts.len() {
                for part in smaller(&parts[at]) {
                    let mut parts = parts.clone();
                    parts[at] = part;
                    out.push(E::When(parts));
                }
            }
        }
        E::Small(form, name, parts) => {
            out.extend(parts.iter().cloned());
            for at in 0..parts.len() {
                for part in smaller(&parts[at]) {
                    let mut parts = parts.clone();
                    parts[at] = part;
                    out.push(E::Small(*form, *name, parts));
                }
            }
        }
        E::Function(params, body) => {
            out.extend(boxed(body, &|body| E::Function(params.clone(), body)));
            for at in 0..params.len() * usize::from(params.len() > 1) {
                let mut params = params.clone();
                params.remove(at);
                out.push(E::Function(params, body.clone()));
            }
            for at in 0..params.len() {
                if params[at].of.is_some() {
                    let mut params = params.clone();
                    params[at].of = None;
                    out.push(E::Function(params, body.clone()));
                }
            }
        }
        E::Labelled(params, body) => {
            out.extend(boxed(body, &|body| E::Labelled(params.clone(), body)));
            for at in 0..params.len() {
                if params.len() > 1 {
                    let mut params = params.clone();
                    params.remove(at);
                    out.push(E::Labelled(params, body.clone()));
                }
                if params[at].1.of.is_some() || params[at].1.shape.is_some() {
                    let mut params = params.clone();
                    params[at].1 = bare(params[at].1.name);
                    out.push(E::Labelled(params, body.clone()));
                }
                if let Some(default) = &params[at].2 {
                    out.push(default.clone());
                    for default in smaller(default) {
                        let mut params = params.clone();
                        params[at].2 = Some(default);
                        out.push(E::Labelled(params, body.clone()));
                    }
                }
            }
        }
        E::Let(bindings, below) => {
            out.extend(boxed(below, &|below| E::Let(bindings.clone(), below)));
            out.extend(bindings.iter().map(|(_, body)| body.clone()));
            for bindings in smaller_bindings(bindings) {
                out.push(E::Let(bindings, below.clone()));
            }
        }
        E::Call(callee, args, partial) => {
            out.extend(boxed(callee, &|callee| E::Call(callee, args.clone(), *partial)));
            out.extend(args.iter().map(|(_, arg)| arg.clone()));
            for at in 0..args.len() {
                for arg in smaller(&args[at].1) {
                    let mut args = args.clone();
                    args[at].1 = arg;
                    out.push(E::Call(callee.clone(), args, *partial));
                }
                if args.len() > 1 {
                    let mut args = args.clone();
                    args.remove(at);
                    out.push(E::Call(callee.clone(), args, *partial));
                }
            }
        }
    }
    out
}

fn smaller_bindings(bindings: &[(P, E)]) -> Vec<Vec<(P, E)>> {
    let mut out = Vec::new();
    for at in 0..bindings.len() {
        if bindings.len() > 1 {
            let mut bindings = bindings.to_vec();
            bindings.remove(at);
            out.push(bindings);
        }
        if bindings[at].0.recursive {
            let mut bindings = bindings.to_vec();
            bindings[at].0.recursive = false;
            out.push(bindings);
        }
        if bindings[at].0.shape.is_some() {
            let mut bindings = bindings.to_vec();
            bindings[at].0.shape = None;
            out.push(bindings);
        }
        if bindings[at].0.of.is_some() {
            let mut bindings = bindings.to_vec();
            bindings[at].0.of = None;
            out.push(bindings);
        }
        for body in smaller(&bindings[at].1) {
            let mut bindings = bindings.to_vec();
            bindings[at].1 = body;
            out.push(bindings);
        }
    }
    out
}

/// The smallest unit, one step after another, that still `differs`.
pub(crate) fn shrink(items: &[Item], differs: &dyn Fn(&[Item]) -> bool) -> Vec<Item> {
    let mut items = items.to_vec();
    'again: loop {
        for at in 0..items.len() {
            let mut fewer = items.clone();
            fewer.remove(at);
            if differs(&fewer) {
                items = fewer;
                continue 'again;
            }
            let smaller_items: Vec<Item> = match &items[at] {
                Item::Let(bindings) => {
                    let smaller = smaller_bindings(bindings);
                    smaller.into_iter().map(Item::Let).collect()
                }
                Item::Evaluated(e) => smaller(e).into_iter().map(Item::Evaluated).collect(),
                Item::Type(_) => continue,
            };
            for item in smaller_items {
                let mut smaller = items.clone();
                smaller[at] = item;
                if differs(&smaller) {
                    items = smaller;
                    continue 'again;
                }
            }
        }
        return items;
    }
}

/// The items of a unit that today's checker takes, each after those before it; all of them
/// when it takes the whole. One refused item refuses its unit, so most generated units
/// compile nothing, and this is for a test of what is compiled. It leaves out an item that
/// only a later one makes right, as a weak variable alone.
pub(crate) fn accepted(registry: &ModuleRegistry, opens: &[String], items: &[Item]) -> Vec<Item> {
    let options = CompilerOptions {
        nopervasives: true,
        check_only: true,
        open_modules: opens.to_vec(),
        warning_specs: vec!["-a".to_string()],
        ..Default::default()
    };
    let takes = |items: &[Item]| {
        let text = source(items);
        compile_source_in_process(&text, "Case.res", "Case", &options, registry, false, None)
            .is_ok()
    };
    if takes(items) {
        return items.to_vec();
    }
    let mut kept = Vec::new();
    for item in items {
        kept.push(item.clone());
        if !takes(&kept) {
            kept.pop();
        }
    }
    kept
}

/// Whether a unit has a value.
pub(crate) fn has_a_value(items: &[Item]) -> bool {
    items.iter().any(|item| matches!(item, Item::Let(_)))
}

/// How the new checker is driven, besides as a build does.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Ways {
    /// A variable for every expected type that is not known (decision 79).
    pub always_expect: bool,
}

/// Every way.
pub(crate) const WAYS: [Ways; 2] = [
    Ways {
        always_expect: false,
    },
    Ways {
        always_expect: true,
    },
];

/// The new checker on a text: the types of its values, a line each and
/// sorted, as today's canonical signature writes them.
pub(crate) fn new_values(side: &mut NewSide, text: &str, ways: Ways) -> Verdict {
    new_values_opening(side, &[], text, ways)
}

/// [`new_values`] of a unit compiled with an `-open` of each of `opens`.
pub(crate) fn new_values_opening(
    side: &mut NewSide,
    opens: &[String],
    text: &str,
    ways: Ways,
) -> Verdict {
    let (arena, structure) = parsed(text);
    let unit = Unit {
        opens: Opens {
            nopervasives: true,
            modules: opens,
        },
        ..unit_of(&arena, &structure)
    };
    new_values_of(side, &unit, ways)
}

/// The same of a unit, which the worker has forgotten afterwards but for
/// `WalkState::error`.
pub(crate) fn new_values_of(side: &mut NewSide, unit: &Unit<'_>, ways: Ways) -> Verdict {
    // `Walker::refuse` keeps the first error, and that of the unit before is still here.
    side.worker.w.error = None;
    side.worker.w.always_expect = ways.always_expect;
    let result = side.worker.walk(unit, &mut side.units);
    let verdict = match result {
        Ok(()) => {
            // The canonical text has no mark before a path of the unit.
            Verdict::Accepted(values_of_unit(&mut side.worker).replace('^', ""))
        }
        Err(Stop::Error) => Verdict::Rejected,
        Err(Stop::Declined(reason)) => Verdict::Declined(reason),
        Err(Stop::General) => unreachable!("a plan is tried by `derived_tests`"),
    };
    let error = side.worker.w.error.or(side.worker.decls.refused);
    side.worker.reset();
    side.worker.w.error = error;
    verdict
}

/// The same from today's checker.
pub(crate) fn old_values(text: &str) -> Verdict {
    old_values_in(&ModuleRegistry::new(), &[], text)
}

/// [`old_values`] of a unit that can name the units of `registry`, compiled
/// with an `-open` of each of `opens`.
pub(crate) fn old_values_in(registry: &ModuleRegistry, opens: &[String], text: &str) -> Verdict {
    match todays_answer_opened(registry, opens, text) {
        Ok(signature) => Verdict::Accepted(values_of(&without_positions(&signature))),
        Err(_) => Verdict::Rejected,
    }
}

/// The values of a canonical signature and of the modules in it, a line each and
/// sorted.
pub(crate) fn values_of(signature: &str) -> String {
    nested_values(signature)
}
