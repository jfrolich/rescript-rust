//! The oracle of generated units with values (CHECKER_REWRITE.md 10.22): a seed
//! gives the text of a unit, today's checker and the new one get it, and they
//! agree when both refuse it or both accept it with the same types of its
//! values and the same declarations. OCaml judges the same texts through the
//! files that `write_units_for_ocaml` leaves (`walk_tests`).
//!
//! A slice adds its constructs to [`E`] and to [`expression`].

use super::Stop;
use super::decl_oracle::{
    NewSide, Nodes, Rng, Verdict, parsed, todays_answer_opened, unit_of, without_positions,
};
use super::graph::Ty;
use super::scope::Key;
use super::unit::{Opens, Unit};
use crate::cmi::persistent_env::ModuleRegistry;
use std::fmt::Write;

/// An expression of a generated unit. `x<i>` are the names of values.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum E {
    /// A constant as written.
    Constant(&'static str),
    Name(u8),
    /// `{let p0 = e0 and p1 = e1; below}`. `None` is `_`.
    Let(Vec<(Option<u8>, E)>, Box<E>),
    Function(Vec<Option<u8>>, Box<E>),
    Call(Box<E>, Vec<E>),
    Braces(Box<E>),
    /// `(c ? a : b)`, or `if c {a} else {b}` when the flag is set.
    If(bool, Box<[E; 3]>),
    /// `if c {a}`.
    When(Box<[E; 2]>),
    /// A value of another unit, as written: a row of [`OUTSIDE`].
    Outside(&'static str),
}

/// The other units of a generated unit, in the order to compile them. `Vals`
/// has each way a published type is made of nodes: closed and generic, with
/// types of its own, of a module in it, abbreviations, a type shared with
/// another item because that item gave it (`later`). `Via` names them through
/// aliases, and publishes types that do.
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
         let later = {at: Nil}\nlet given = later.at = One(shape)\n\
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
const OUTSIDE: [(&str, Option<usize>); 35] = [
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
const OPENED: [(&str, Option<usize>); 16] = [
    ("num", None),
    ("put", Some(1)),
    ("many", Some(1)),
    ("deep", Some(1)),
    ("yes", None),
    ("same", Some(1)),
    ("take", Some(1)),
    ("pick", Some(3)),
    ("later", None),
    ("nested", Some(1)),
    ("Sub.many", Some(1)),
    ("V.put", Some(1)),
    ("V.take", Some(1)),
    ("S.text", None),
    ("Deep.make", Some(1)),
    ("Vals.put", Some(1)),
];

/// What a generated unit can name besides its own values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Around {
    Nothing,
    /// The units of [`LIBRARY`].
    Library,
    /// The same, compiled with [`OPENS`].
    Opened,
}

/// The modules a unit [`Around::Opened`] is compiled with an `-open` of.
pub(crate) const OPENS: [&str; 2] = ["Vals", "Via"];

impl Around {
    fn values(self) -> &'static [(&'static str, Option<usize>)] {
        match self {
            Around::Nothing => &[],
            Around::Library => &OUTSIDE,
            Around::Opened => &OPENED,
        }
    }

    pub fn opens(self) -> Vec<String> {
        match self {
            Around::Opened => OPENS.map(str::to_string).to_vec(),
            Around::Nothing | Around::Library => Vec::new(),
        }
    }
}

/// An item of a generated unit.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Item {
    Let(Vec<(Option<u8>, E)>),
    /// `type t<n> = body`, `n` its place in the unit.
    Type(&'static str),
}

/// What the generator knows of each name in scope: how many arguments it takes;
/// and the values around the unit.
struct Known {
    rows: Vec<(u8, Option<usize>)>,
    outside: &'static [(&'static str, Option<usize>)],
}

impl std::ops::Deref for Known {
    type Target = Vec<(u8, Option<usize>)>;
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

/// The names of the patterns of one `let` or function: `_`, or a name none of
/// the others has, but for one time in 200.
fn patterns(rng: &mut Rng, count: usize) -> Vec<Option<u8>> {
    let mut out: Vec<Option<u8>> = Vec::new();
    while out.len() < count {
        let name = (rng.below(12) != 0).then(|| rng.below(NAMES) as u8);
        if name.is_none() || !out.contains(&name) || rng.below(200) == 0 {
            out.push(name);
        }
    }
    out
}

/// How many arguments the value of `e` takes, when its form says it.
fn arity(e: &E, known: &Known) -> Option<usize> {
    match e {
        E::Function(params, _) => Some(params.len()),
        E::Name(name) => known.iter().rev().find(|row| row.0 == *name)?.1,
        E::Let(_, below) | E::Braces(below) => arity(below, known),
        E::If(_, parts) => arity(&parts[1], known),
        E::Outside(path) => known.outside.iter().find(|row| row.0 == *path)?.1,
        E::Constant(_) | E::Call(..) | E::When(_) => None,
    }
}

fn expression(rng: &mut Rng, known: &mut Known, depth: u32) -> E {
    let kind = if depth == 0 {
        rng.below(5)
    } else {
        rng.below(19)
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
            let count = 1 + rng.below(3) as usize;
            let params = patterns(rng, count);
            let mark = known.len();
            known.extend(params.iter().flatten().map(|&name| (name, None)));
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
            E::If(rng.below(2) == 0, Box::new(parts))
        }
        14 if rng.below(3) == 0 => E::When(Box::new([
            condition(rng, known, depth - 1),
            condition(rng, known, depth - 1),
        ])),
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
            let count = match arity(&callee, known) {
                Some(count) if rng.below(40) != 0 => count,
                _ => 1 + rng.below(2) as usize,
            };
            let args = (0..count).map(|_| expression(rng, known, depth - 1));
            E::Call(Box::new(callee), args.collect())
        }
    }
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

fn bindings(rng: &mut Rng, known: &mut Known, depth: u32) -> Vec<(Option<u8>, E)> {
    let count = 1 + usize::from(rng.below(4) == 0);
    let names = patterns(rng, count);
    names
        .into_iter()
        .map(|name| (name, expression(rng, known, depth)))
        .collect()
}

fn enter(known: &mut Known, bindings: &[(Option<u8>, E)]) {
    let new: Vec<_> = bindings
        .iter()
        .filter_map(|(name, body)| Some(((*name)?, arity(body, known))))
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
    };
    let mut items = Vec::new();
    if rng.below(2) == 0 {
        let identity = E::Function(vec![Some(1)], Box::new(E::Name(1)));
        items.push(Item::Let(vec![(Some(0), identity)]));
        known.push((0, Some(1)));
    }
    for _ in 0..1 + rng.below(7) {
        if rng.below(6) == 0 {
            let body = ["int", "array<string>", "A | B(int)", "{f: int}"];
            items.push(Item::Type(body[rng.below(4) as usize]));
            continue;
        }
        let depth = 1 + rng.below(4) as u32;
        let new = bindings(&mut rng, &mut known, depth);
        enter(&mut known, &new);
        items.push(Item::Let(new));
    }
    items
}

fn write_pattern(out: &mut String, name: Option<u8>) {
    match name {
        Some(name) => {
            let _ = write!(out, "x{name}");
        }
        None => out.push('_'),
    }
}

fn write_bindings(out: &mut String, bindings: &[(Option<u8>, E)]) {
    for (at, (name, body)) in bindings.iter().enumerate() {
        out.push_str(if at == 0 { "let " } else { " and " });
        write_pattern(out, *name);
        out.push_str(" = ");
        write_expression(out, body);
    }
}

fn write_expression(out: &mut String, e: &E) {
    match e {
        E::Constant(text) | E::Outside(text) => out.push_str(text),
        E::Name(name) => write_pattern(out, Some(*name)),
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
        E::Call(callee, args) => {
            write_expression(out, callee);
            for (at, arg) in args.iter().enumerate() {
                out.push_str(if at == 0 { "(" } else { ", " });
                write_expression(out, arg);
            }
            out.push(')');
        }
        E::Braces(inner) => {
            out.push('{');
            write_expression(out, inner);
            out.push('}');
        }
        E::If(false, parts) => {
            for (before, part) in ["((", ") ? (", ") : ("].into_iter().zip(&**parts) {
                out.push_str(before);
                write_expression(out, part);
            }
            out.push_str("))");
        }
        E::If(true, parts) => {
            for (before, part) in ["(if ", " {", "} else {"].into_iter().zip(&**parts) {
                out.push_str(before);
                write_expression(out, part);
            }
            out.push_str("})");
        }
        E::When(parts) => {
            for (before, part) in ["(if ", " {"].into_iter().zip(&**parts) {
                out.push_str(before);
                write_expression(out, part);
            }
            out.push_str("})");
        }
    }
}

/// The text of a unit, one item a line.
pub(crate) fn source(items: &[Item]) -> String {
    let mut out = String::new();
    for (at, item) in items.iter().enumerate() {
        match item {
            Item::Let(bindings) => write_bindings(&mut out, bindings),
            Item::Type(body) => {
                let _ = write!(out, "type t{at} = {body}");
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
        E::Function(params, body) => {
            out.extend(boxed(body, &|body| E::Function(params.clone(), body)));
            for at in 0..params.len() * usize::from(params.len() > 1) {
                let mut params = params.clone();
                params.remove(at);
                out.push(E::Function(params, body.clone()));
            }
        }
        E::Let(bindings, below) => {
            out.extend(boxed(below, &|below| E::Let(bindings.clone(), below)));
            out.extend(bindings.iter().map(|(_, body)| body.clone()));
            for bindings in smaller_bindings(bindings) {
                out.push(E::Let(bindings, below.clone()));
            }
        }
        E::Call(callee, args) => {
            out.extend(boxed(callee, &|callee| E::Call(callee, args.clone())));
            out.extend(args.iter().cloned());
            for at in 0..args.len() {
                for arg in smaller(&args[at]) {
                    let mut args = args.clone();
                    args[at] = arg;
                    out.push(E::Call(callee.clone(), args));
                }
                if args.len() > 1 {
                    let mut args = args.clone();
                    args.remove(at);
                    out.push(E::Call(callee.clone(), args));
                }
            }
        }
    }
    out
}

fn smaller_bindings(bindings: &[(Option<u8>, E)]) -> Vec<Vec<(Option<u8>, E)>> {
    let mut out = Vec::new();
    for at in 0..bindings.len() {
        if bindings.len() > 1 {
            let mut bindings = bindings.to_vec();
            bindings.remove(at);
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
            let Item::Let(bindings) = &items[at] else {
                continue;
            };
            for bindings in smaller_bindings(bindings) {
                let mut smaller = items.clone();
                smaller[at] = Item::Let(bindings);
                if differs(&smaller) {
                    items = smaller;
                    continue 'again;
                }
            }
        }
        return items;
    }
}

/// How the new checker is driven, besides as a build does.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Ways {
    /// A variable for every expected type that is not known (decision 79).
    pub always_expect: bool,
    /// A new environment at every value (decision 81).
    pub number_values: bool,
}

/// Every way.
pub(crate) const WAYS: [Ways; 4] = [
    Ways {
        always_expect: false,
        number_values: false,
    },
    Ways {
        always_expect: true,
        number_values: false,
    },
    Ways {
        always_expect: false,
        number_values: true,
    },
    Ways {
        always_expect: true,
        number_values: true,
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
    side.worker.w.always_expect = ways.always_expect;
    side.worker.w.assume_total = true;
    side.worker.scopes.number_values = ways.number_values;
    let result = side.worker.walk(unit, &mut side.units);
    let verdict = match result {
        Ok(()) => {
            let mut lines = Vec::new();
            for at in 0..side.worker.w.exports.len() {
                let Some(binder) = side.worker.exported(at) else {
                    continue;
                };
                let binders = &side.worker.scopes.binders;
                let scheme = binders.payload[binder.0 as usize];
                let name = Key(binders.key[binder.0 as usize]).name();
                let name = side.worker.scopes.names.text(name).to_string();
                let ty: Ty = side.worker.w.schemes[scheme as usize].ty;
                lines.push(format!(
                    "value {name}: {}",
                    side.print(&[ty], Nodes::Value)[0]
                ));
            }
            Verdict::Accepted(sorted(lines))
        }
        Err(Stop::Error) => Verdict::Rejected,
        Err(Stop::Declined(reason)) => Verdict::Declined(reason),
    };
    let error = side.worker.w.error;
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

/// The values of a canonical signature, a line each and sorted.
pub(crate) fn values_of(signature: &str) -> String {
    let items = signature.split("== items\n").nth(1).unwrap_or(signature);
    let lines = items.lines().filter(|line| line.starts_with("value "));
    sorted(lines.map(str::to_string).collect())
}

fn sorted(mut lines: Vec<String>) -> String {
    lines.sort();
    lines.join("\n")
}
