//! Matches over records with a `...rest`: the warnings are those of today's checker and
//! say what a full enumeration of the values says (CHECKER_REWRITE.md 10.22, decision
//! 345). OCaml is no oracle here (CHECKER_DEPARTURES.md, K-1 and K-3).

use super::Stop;
use super::decl_oracle::{Library, NewSide, Rng, parsed, unit_of};
use super::exhaust::check::Found;
use super::report_tests::{self, place, said};
use super::scope::WarningKind;
use super::unit::{Opens, Unit};
use crate::diagnostics::{Warning, WarningConfig};
use crate::driver::CompilerOptions;
use std::collections::BTreeSet;
use std::fmt::Write;

/// The warnings that are compared.
const COMPARED: [i32; 8] = [4, 8, 11, 12, 25, 56, 57, 112];

// ----- Types, values and patterns -----

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Ty {
    V,
    Bool,
    K,
    OptV,
    OptBool,
    E,
    Src,
    W,
    WithV,
    Twice,
}

/// A field: its name, whether it is optional, and the type of its value, an option when
/// it is optional.
type Field = (&'static str, bool, Ty);

const E_FIELDS: &[Field] = &[
    ("p", false, Ty::Bool),
    ("q", true, Ty::OptV),
    ("o", false, Ty::V),
];
const SRC_FIELDS: &[Field] = &[
    ("a", true, Ty::OptV),
    ("b", false, Ty::Bool),
    ("c", false, Ty::V),
    ("d", false, Ty::OptBool),
    ("e", false, Ty::E),
    ("k", false, Ty::K),
];

impl Ty {
    fn text(self) -> &'static str {
        match self {
            Ty::V => "v",
            Ty::Bool => "bool",
            Ty::K => "k",
            Ty::OptV => "option<v>",
            Ty::OptBool => "option<bool>",
            Ty::E => "e",
            Ty::Src => "src",
            Ty::W => "w",
            Ty::WithV => "(src, v)",
            Ty::Twice => "(src, src)",
        }
    }

    /// The constructors, `None` for a record or a tuple.
    fn constructors(self) -> Option<&'static [(&'static str, &'static [Ty])]> {
        Some(match self {
            Ty::V => &[("A", &[]), ("B", &[])],
            Ty::Bool => &[("false", &[]), ("true", &[])],
            Ty::K => &[("X", &[Ty::V]), ("Y", &[])],
            Ty::OptV => &[("None", &[]), ("Some", &[Ty::V])],
            Ty::OptBool => &[("None", &[]), ("Some", &[Ty::Bool])],
            Ty::W => &[("W", &[Ty::Src]), ("U", &[])],
            Ty::E | Ty::Src | Ty::WithV | Ty::Twice => return None,
        })
    }

    fn parts(self) -> Option<[Ty; 2]> {
        match self {
            Ty::WithV => Some([Ty::Src, Ty::V]),
            Ty::Twice => Some([Ty::Src, Ty::Src]),
            _ => None,
        }
    }
}

/// A constructor with its arguments; of a record or a tuple the parts.
#[derive(Clone, Debug)]
struct Value(usize, Vec<Value>);

#[derive(Clone, Debug)]
enum Pat {
    Any,
    Construct(usize, Vec<Pat>),
    Tuple(Vec<Pat>),
    /// The fields as they are written: which, whether with `?`, and the pattern; and the
    /// fields of the type of the rest, a bit each, with the name it binds.
    Record(Ty, Vec<(usize, bool, Pat)>, Option<(u32, usize)>),
    Or(Box<[Pat; 2]>),
}

struct Case {
    pat: Pat,
    guard: bool,
}

struct Generator {
    rng: Rng,
    /// The fields of `src`.
    src: Vec<Field>,
    /// The types of rests that are used.
    rests: BTreeSet<(Ty, u32)>,
    names: usize,
    /// A field that is not optional can be both written and in the rest.
    refused: bool,
}

impl Generator {
    fn one_in(&mut self, n: u64) -> bool {
        self.rng.below(n) == 0
    }

    fn fields(&self, ty: Ty) -> &[Field] {
        if ty == Ty::E { E_FIELDS } else { &self.src }
    }

    fn values(&self, ty: Ty) -> Vec<Value> {
        let product = |parts: Vec<Ty>| {
            let mut all = vec![vec![]];
            for part in parts {
                let values = self.values(part);
                all = all
                    .iter()
                    .flat_map(|before: &Vec<Value>| {
                        values.iter().map(move |value| {
                            let mut parts = before.clone();
                            parts.push(value.clone());
                            parts
                        })
                    })
                    .collect();
            }
            all
        };
        if let Some(constructors) = ty.constructors() {
            let of = constructors.iter().enumerate().flat_map(|(at, (_, args))| {
                let all = product(args.to_vec()).into_iter();
                all.map(move |args| Value(at, args))
            });
            return of.collect();
        }
        let parts = match ty.parts() {
            Some(parts) => parts.to_vec(),
            None => self.fields(ty).iter().map(|field| field.2).collect(),
        };
        let all = product(parts).into_iter();
        all.map(|parts| Value(0, parts)).collect()
    }

    fn pattern(&mut self, ty: Ty) -> Pat {
        if let Some(constructors) = ty.constructors() {
            if self.one_in(3) {
                return Pat::Any;
            }
            let mut one = || {
                let at = self.rng.below(constructors.len() as u64) as usize;
                let args = constructors[at].1.iter().map(|&ty| self.pattern(ty));
                Pat::Construct(at, args.collect())
            };
            let first = one();
            // The two sides of an or-pattern bind the same.
            if ty != Ty::W && self.one_in(6) {
                let second = self.pattern(ty);
                if !matches!(second, Pat::Or(_)) {
                    return Pat::Or(Box::new([first, second]));
                }
            }
            return first;
        }
        let pat = match ty.parts() {
            Some(parts) => Pat::Tuple(parts.map(|ty| self.pattern(ty)).into()),
            None => self.record(ty),
        };
        if self.one_in(10) {
            let other = self.like(&pat, ty);
            return Pat::Or(Box::new([pat, other]));
        }
        pat
    }

    fn record(&mut self, ty: Ty) -> Pat {
        let fields = self.fields(ty).to_vec();
        let (mut written, mut rest) = (vec![], 0u32);
        for (at, &(_, optional, of)) in fields.iter().enumerate() {
            if self.one_in(2) {
                rest |= 1 << at;
                continue;
            }
            let asked = optional && self.one_in(2);
            let inner = match (asked || !optional, of) {
                (false, Ty::OptV) => Ty::V,
                _ => of,
            };
            written.push((at, asked, self.pattern(inner)));
            if asked && self.one_in(2) || self.refused && !asked && self.one_in(4) {
                rest |= 1 << at;
            }
        }
        if self.one_in(3) {
            written.reverse();
        }
        let rest = if rest != 0 && !self.one_in(4) {
            self.rests.insert((ty, rest));
            self.names += 1;
            Some((rest, self.names))
        } else {
            None
        };
        if written.is_empty() && rest.is_none() {
            return Pat::Any;
        }
        Pat::Record(ty, written, rest)
    }

    /// A pattern that binds what `pat` does, with other constants.
    fn like(&mut self, pat: &Pat, ty: Ty) -> Pat {
        match pat {
            Pat::Record(of, fields, rest) => {
                let types = self.fields(*of).to_vec();
                let fields = fields.iter().map(|(at, asked, pat)| {
                    let (_, optional, ty) = types[*at];
                    let ty = if optional && !asked { Ty::V } else { ty };
                    (*at, *asked, self.like(pat, ty))
                });
                Pat::Record(*of, fields.collect(), *rest)
            }
            Pat::Tuple(parts) => {
                let types = ty.parts().expect("a tuple");
                let parts = parts.iter().zip(types);
                Pat::Tuple(parts.map(|(pat, ty)| self.like(pat, ty)).collect())
            }
            Pat::Or(sides) => Pat::Or(Box::new([
                self.like(&sides[0], ty),
                self.like(&sides[1], ty),
            ])),
            Pat::Construct(at, args) if ty == Ty::W => {
                let args = args.iter().map(|pat| self.like(pat, Ty::Src));
                Pat::Construct(*at, args.collect())
            }
            Pat::Any if ty.constructors().is_none() => Pat::Any,
            Pat::Any | Pat::Construct(..) => loop {
                let pat = self.pattern(ty);
                if ty != Ty::W && !matches!(pat, Pat::Or(_)) || matches!(pat, Pat::Any) {
                    return pat;
                }
            },
        }
    }

    /// `text` with `pat` behind it. `sides`: where the sides of its or-patterns are, in
    /// the order in which [`Generator::matches`] numbers them.
    fn write(&self, pat: &Pat, ty: Ty, text: &mut String, sides: &mut Vec<(usize, usize)>) {
        match pat {
            Pat::Any => text.push('_'),
            Pat::Construct(at, args) => {
                let (name, types) = ty.constructors().expect("constructors")[*at];
                text.push_str(name);
                for (pat, &ty) in args.iter().zip(types) {
                    text.push('(');
                    self.write(pat, ty, text, sides);
                    text.push(')');
                }
            }
            Pat::Tuple(parts) => {
                let types = ty.parts().expect("a tuple");
                text.push('(');
                self.write(&parts[0], types[0], text, sides);
                text.push_str(", ");
                self.write(&parts[1], types[1], text, sides);
                text.push(')');
            }
            Pat::Record(_, written, rest) => {
                let fields = self.fields(ty);
                text.push('{');
                for (at, asked, pat) in written {
                    let (name, optional, ty) = fields[*at];
                    let ty = if optional && !asked { Ty::V } else { ty };
                    write!(text, "{name}: {}", if *asked { "?" } else { "" }).unwrap();
                    self.write(pat, ty, text, sides);
                    text.push_str(", ");
                }
                match rest {
                    Some((of, name)) => write!(text, "...{}{of} as z{name}}}", rest_name(ty)),
                    None => write!(text, "_}}"),
                }
                .unwrap();
            }
            Pat::Or(parts) => {
                text.push('(');
                for (at, pat) in parts.iter().enumerate() {
                    if at == 1 {
                        text.push_str(" | ");
                    }
                    let side = sides.len();
                    sides.push((text.len(), 0));
                    self.write(pat, ty, text, sides);
                    sides[side].1 = text.len();
                }
                text.push(')');
            }
        }
    }

    /// Whether `pat` takes `value`, of an or-pattern the left side first. `next`: the
    /// number of the next side; `taken`: the sides that take it.
    fn matches(&self, pat: &Pat, value: &Value, next: &mut usize, taken: &mut Vec<usize>) -> bool {
        // No part is left out, so that every side gets its number.
        match pat {
            Pat::Any => true,
            Pat::Construct(at, args) => {
                let same = *at == value.0;
                let mut all = same;
                for (part, pat) in args.iter().enumerate() {
                    match value.1.get(part).filter(|_| same) {
                        Some(value) => all &= self.matches(pat, value, next, taken),
                        None => self.skip(pat, next),
                    }
                }
                all
            }
            Pat::Tuple(parts) => {
                let parts = parts.iter().zip(&value.1);
                parts.fold(true, |all, (pat, value)| {
                    self.matches(pat, value, next, taken) && all
                })
            }
            Pat::Record(ty, written, _) => {
                let mut all = true;
                for (at, asked, pat) in written {
                    let value = &value.1[*at];
                    if self.fields(*ty)[*at].1 && !asked {
                        // `Some` of what is written.
                        match value.1.first() {
                            Some(value) => all &= self.matches(pat, value, next, taken),
                            None => {
                                all = false;
                                self.skip(pat, next);
                            }
                        }
                    } else {
                        all &= self.matches(pat, value, next, taken);
                    }
                }
                all
            }
            Pat::Or(sides) => {
                let mut any = false;
                for pat in sides.iter() {
                    let (side, before) = (*next, taken.len());
                    *next += 1;
                    if self.matches(pat, value, next, taken) && !any {
                        any = true;
                        taken.push(side);
                    } else {
                        taken.truncate(before);
                    }
                }
                any
            }
        }
    }

    fn skip(&self, pat: &Pat, next: &mut usize) {
        match pat {
            Pat::Any => {}
            Pat::Construct(_, parts) | Pat::Tuple(parts) => {
                parts.iter().for_each(|pat| self.skip(pat, next));
            }
            Pat::Record(_, written, _) => {
                written.iter().for_each(|field| self.skip(&field.2, next));
            }
            Pat::Or(sides) => {
                for pat in sides.iter() {
                    *next += 1;
                    self.skip(pat, next);
                }
            }
        }
    }

    /// The declarations of all types but the predefined ones.
    fn types(&self) -> String {
        let record = |name: &str, fields: &[Field], with: u32| {
            let fields = fields.iter().enumerate();
            let fields = fields.filter(|(at, _)| with >> at & 1 == 1);
            let fields = fields.map(|(_, &(name, optional, ty))| match optional {
                true => format!("{name}?: v"),
                false => format!("{name}: {}", ty.text()),
            });
            format!(
                "type {name} = {{{}}}\n",
                fields.collect::<Vec<_>>().join(", ")
            )
        };
        let mut out = "type v = A | B\ntype k = X(v) | Y\n".to_string();
        out += &record("e", E_FIELDS, !0);
        for &(ty, with) in &self.rests {
            let name = format!("{}{with}", rest_name(ty));
            out += &record(&name, self.fields(ty), with);
        }
        out += &record("src", &self.src, !0);
        out + "type w = W(src) | U\n"
    }
}

fn rest_name(ty: Ty) -> &'static str {
    if ty == Ty::E { "re" } else { "rs" }
}

/// `value` as JavaScript.
fn javascript(of: &Generator, ty: Ty, value: &Value) -> String {
    if let Some(constructors) = ty.constructors() {
        let (name, types) = constructors[value.0];
        let argument = value.1.first().zip(types.first());
        return match (ty, argument) {
            (Ty::Bool, _) => name.to_string(),
            (Ty::OptV | Ty::OptBool, None) => "undefined".to_string(),
            (Ty::OptV | Ty::OptBool, Some((value, &ty))) => javascript(of, ty, value),
            (_, None) => format!("\"{name}\""),
            (_, Some((value, &ty))) => {
                format!("{{TAG: \"{name}\", _0: {}}}", javascript(of, ty, value))
            }
        };
    }
    if let Some(types) = ty.parts() {
        let parts = value.1.iter().zip(types);
        let parts = parts.map(|(value, ty)| javascript(of, ty, value));
        return format!("[{}]", parts.collect::<Vec<_>>().join(", "));
    }
    let fields = value.1.iter().zip(of.fields(ty));
    let fields = fields.map(|(value, field)| {
        let value = javascript(of, field.2, value);
        format!("{}: {value}", field.0)
    });
    format!("{{{}}}", fields.collect::<Vec<_>>().join(", "))
}

// ----- Both checkers -----

/// Where the types of a unit are.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Place {
    Here,
    /// In another unit, which is opened.
    There,
    /// In a module that is opened, whose name another module hides at the match.
    Hidden,
}

fn new_answer(side: &mut NewSide, opens: &[String], text: &str) -> Result<Vec<String>, Stop> {
    // The path of a type in warning 4 is not written by `report` when it is of another
    // unit.
    const WITH: WarningConfig = WarningConfig::all_but(&[41]);
    const WITHOUT: WarningConfig = WarningConfig::all_but(&[4, 41]);
    let (arena, structure) = parsed(text);
    let unit = Unit {
        opens: Opens {
            nopervasives: true,
            modules: opens,
        },
        warnings: if opens.is_empty() { &WITH } else { &WITHOUT },
        ..unit_of(&arena, &structure)
    };
    let line = |loc: u32, warning: &Warning| {
        let message = warning.message();
        let (place, message) = (place(&arena, loc), said(message.lines()));
        format!("{} {place} {message}", warning.number())
    };
    let mut out: Vec<String> = {
        // Dropped before the worker is used again.
        let checked = side.worker.check_unit(&unit, &mut side.units)?;
        let reports = checked.report(&unit).map_err(Stop::Declined)?;
        reports
            .iter()
            .filter(|report| COMPARED.contains(&report.warning.number()))
            .map(|report| line(report.loc, &report.warning))
            .collect()
    };
    if !opens.is_empty() {
        let unit = Unit {
            warnings: &WITH,
            ..unit
        };
        side.worker.reset();
        side.worker.walk(&unit, &mut side.units)?;
        let worker = &side.worker;
        for row in &worker.scopes.warnings {
            if row.kind == WarningKind::Match
                && let Found::Fragile(owner, _) = worker.w.found[row.a as usize]
            {
                let typ = side.foreign_path(owner);
                out.push(line(row.loc, &Warning::FragileMatch { typ }));
            }
        }
        side.worker.reset();
    }
    Ok(out)
}

fn todays_answer(library: &Library, opens: &[String], text: &str) -> Result<Vec<String>, ()> {
    let options = CompilerOptions {
        check_only: true,
        nopervasives: true,
        open_modules: opens.to_vec(),
        warning_specs: vec!["-a+4+8+11+12+25+56+57+112".to_string()],
        ..Default::default()
    };
    let reports = report_tests::todays_answer(library, &options, text).map_err(|_error| ())?;
    let reports = reports.into_iter();
    Ok(reports
        .map(|(number, text)| format!("{number} {text}"))
        .collect())
}

/// The two answers: the same warnings, the same places and texts, in the same order.
/// Those of today's.
fn agreed(place: Place, types: &str, matches: &str) -> Result<Vec<String>, ()> {
    let both = |library: Library, opens: &[String], text: &str| {
        let mut today = todays_answer(&library, opens, text);
        if place == Place::Hidden {
            // `report` does not write the module of a type in warning 4 yet: `M.v`.
            for line in today.iter_mut().flatten() {
                if line.starts_with("4 ") {
                    *line = line.replace("to type M.", "to type ");
                }
            }
        }
        let mut side = library.worker();
        let new = new_answer(&mut side, opens, text);
        match (&today, &new) {
            (Err(()), Err(Stop::Error)) => {}
            (Ok(today), Ok(new)) if opens.is_empty() => assert_eq!(new, today, "{types}{text}"),
            (Ok(today), Ok(new)) => {
                // Warning 4 is asked for apart.
                let (fragile, mut all): (Vec<_>, Vec<_>) = today
                    .iter()
                    .cloned()
                    .partition(|line| line.starts_with("4 "));
                all.extend(fragile);
                assert_eq!(new, &all, "{types}{text}");
            }
            _ => panic!("{types}{text}\ntoday {today:?}\nnew {new:?}"),
        }
        today
    };
    match place {
        Place::Here => both(Library::new(&[]), &[], &format!("{types}{matches}")),
        Place::There => both(
            Library::new(&[("Lib", types)]),
            &["Lib".to_string()],
            matches,
        ),
        Place::Hidden => both(
            Library::new(&[]),
            &[],
            &format!("module M = {{\n{types}}}\nopen M\n{matches}"),
        ),
    }
}

// ----- The tests -----

/// What OCaml gets wrong (K-1, K-3) and what it gets right. The last word is the number
/// of the warnings.
#[test]
fn matches_with_a_rest_have_todays_warnings() {
    const TYPES: &str = "type v = A | B
type w = {v: v, b: bool}
type wb = {b: bool}
type wv = {v: v}
type ow = {a?: v, v: v, b: bool}
type owr = {a?: v, b: bool}
type t = {a: int, b: bool, c: int}
type bc = {b: bool, c: int}
type u = {b: bool}
type o = {n: int, r: w}
type ro = {r: w}
";
    let mut wrong = Vec::new();
    for (text, expected) in [
        (
            "(x: t) => switch x { | {a: 1, ...bc as r} => r.c | {b: true, a: _, c} => c }",
            "8",
        ),
        (
            "(x: w) => switch x { | {v: A, ...wb as r} => r.b | {b: true, v: _} => true }",
            "8",
        ),
        (
            "(x: w) => switch x { | {v: A, ...wb as r} => r.b | {v: B, ...wb as r} => r.b }",
            "",
        ),
        (
            "(x: w) => switch x { | {v: A, ...wb as r} => r.b | {b: true, ...wv as _r} => true }",
            "8",
        ),
        (
            "(x: ow) => switch x { | {a: ?_, v: A, ...owr as r} => r.b }",
            "112 8",
        ),
        (
            "(x: ow) => switch x { | {a: ?_, v: A, ...owr as r} => r.b | {a: ?_, v: B, ...owr as r} => r.b }",
            "112 112",
        ),
        (
            "(x: ow) => switch x { | {a: ?Some(A), v: A, ...owr as r} => r.b | {v: B, a: ?_, b} => b }",
            "112 8",
        ),
        (
            "(x: (ow, v)) => switch x { | ({a: ?_, v: A, ...owr as r}, A) => r.b | (_, B) => true }",
            "112 8",
        ),
        (
            "(x: w) => switch x { | {b: true, v: _} => true | {v: A, ...wb as r} => r.b }",
            "8",
        ),
        (
            "(x: ow) => switch x { | {a: ?_, v: A, ...owr as r} | {a: ?_, v: B, ...owr as r} => r.b }",
            "112 112",
        ),
        ("({v: A, ...wb as r}: w) => r", "8"),
        (
            "(x: ow) => switch x { | {v: A, ...owr as r} => r.b | {a: ?Some(A), v: B, ...owr as r} => r.b | {v: B, b, _} => b}",
            "112",
        ),
        (
            "(x: ow) => switch x { | {v: A, ...owr as r} if r.b => r.b | {a: ?_, v: A, ...owr as r} => r.b | {v: B, b, _} => b}",
            "112 57",
        ),
        // A rest and no field: the example is one of the other column.
        ("(x: (w, v)) => switch x { | ({...w as r}, A) => r.b }", "8"),
        // What the last case is tried with is a record like the one before, which names no
        // field; its fields are of the first case.
        (
            "(x: (w, v)) => switch x { | ({b: true, v: _}, A) => true | ({...w as z}, B) => z.b | ({b: false, v: _}, _) => false }",
            "",
        ),
        (
            "(x: (w, v)) => switch x { | ({b: true, v: _}, A) => true | ({_}, B) => true | ({b: false, v: _}, _) => false }",
            "",
        ),
        // Two rests of one name, rests of cases with other lengths, and one below another.
        (
            "(x: (w, w)) => switch x { | ({v: A, ...wb as z}, _) => z.b | (_, {v: A, ...wb as z}) => z.b }",
            "8",
        ),
        (
            "(x: array<w>) => switch x { | [{v: A, ...wb as z}, _] => z.b | [_, {v: B, ...wb as y}] => y.b }",
            "8",
        ),
        (
            "(x: o) => switch x { | {n: 1, ...ro as z} => z.r.b | {r: {v: A, ...wb as y}, n: _} => y.b }",
            "8",
        ),
    ] {
        let text = format!("let f = {text}\n");
        for place in [Place::Here, Place::There, Place::Hidden] {
            let text = match place {
                Place::Hidden => {
                    text.replacen("=> ", "=> { module M = {}\n", 1)
                        .trim_end()
                        .to_string()
                        + " }\n"
                }
                _ => text.clone(),
            };
            let got = agreed(place, TYPES, &text).expect(&text);
            let numbers = got.iter().map(|line| line.split(' ').next().unwrap());
            let numbers = numbers.collect::<Vec<_>>().join(" ");
            if numbers != expected {
                wrong.push(format!("{place:?} {text}{got:#?}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Units of four matches each. Warning 8 is given exactly when a value reaches no case,
/// and 11, 12 and 56 only for a case or a side that no value reaches. A case with a guard
/// takes nothing from those after it. `REST_MATCHES`: a directory to write the units to,
/// each with the case that every value reaches.
#[test]
fn generated_matches_with_a_rest_mean_what_is_said() {
    let count: u64 = std::env::var("TC_COUNT").map_or(750, |count| count.parse().unwrap());
    let from: u64 = std::env::var("TC_FROM").map_or(0, |seed| seed.parse().unwrap());
    let mut seen = std::collections::BTreeMap::new();
    let (mut refused, mut wrong, mut unsaid) = (0, Vec::new(), 0);
    for seed in from..from + count {
        let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x77);
        let mut src = SRC_FIELDS.to_vec();
        while src.len() > 3 || src.len() == 3 && rng.below(4) == 0 {
            src.remove(rng.below(src.len() as u64) as usize);
        }
        let place = [Place::Here, Place::There, Place::Here, Place::Hidden][seed as usize % 4];
        let mut of = Generator {
            refused: rng.below(12) == 0,
            rng,
            src,
            rests: BTreeSet::new(),
            names: 0,
        };
        let mut matches = String::new();
        let mut made = Vec::new();
        for at in 0..4 {
            let small = of.values(Ty::Src).len() <= 24;
            let ty = match of.rng.below(8) {
                0 => Ty::WithV,
                1 if small => Ty::Twice,
                2 => Ty::W,
                _ => Ty::Src,
            };
            let hides = if place == Place::Hidden {
                "module M = {}; "
            } else {
                ""
            };
            writeln!(
                matches,
                "let f{at} = (x: {}, k: bool) => {{ {hides}switch x {{",
                ty.text()
            )
            .unwrap();
            let mut cases = Vec::new();
            for case in 0..1 + of.rng.below(5) {
                of.names = 0;
                let pat = of.pattern(ty);
                let guard = of.one_in(6);
                let (mut text, mut sides) = ("| ".to_string(), Vec::new());
                of.write(&pat, ty, &mut text, &mut sides);
                writeln!(
                    matches,
                    "{text}{} => {case}",
                    if guard { " if k" } else { "" }
                )
                .unwrap();
                cases.push((Case { pat, guard }, matches.lines().count(), sides));
            }
            matches.push_str("}}\n");
            made.push((ty, cases));
        }
        let types = of.types();
        let got = agreed(place, &types, &matches);
        let Ok(got) = got else {
            assert!(of.refused, "{types}{matches}");
            refused += 1;
            continue;
        };
        let before = match place {
            Place::Here => types.lines().count(),
            Place::There => 0,
            Place::Hidden => types.lines().count() + 3,
        };
        // By line: the numbers of the warnings and their columns.
        let said: Vec<(&str, usize, &str)> = got
            .iter()
            .map(|line| {
                let mut words = line.splitn(3, ' ');
                let (number, place) = (words.next().unwrap(), words.next().unwrap());
                let (line, columns) = place.split_once(':').expect("a place");
                *seen.entry(number.to_string()).or_insert(0) += 1;
                (number, line.parse::<usize>().unwrap() - before, columns)
            })
            .collect();
        let mut table = String::new();
        for (at, (ty, cases)) in made.iter().enumerate() {
            let mut reached = vec![false; cases.len()];
            let mut sides: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); cases.len()];
            let mut missed = None;
            for value in of.values(*ty) {
                let mut first = [None, None];
                for (case, (Case { pat, guard }, ..)) in cases.iter().enumerate() {
                    let mut taken = Vec::new();
                    if !of.matches(pat, &value, &mut 0, &mut taken) {
                        continue;
                    }
                    reached[case] = true;
                    sides[case].extend(taken);
                    first[1].get_or_insert(case);
                    if !guard {
                        first[0] = Some(case);
                        break;
                    }
                }
                if first[0].is_none() {
                    missed.get_or_insert(value.clone());
                }
                let show = |case: Option<usize>| case.map_or(-1, |case| case as i64);
                let text = javascript(&of, *ty, &value);
                writeln!(
                    table,
                    "[{at}, {text}, {}, {}],",
                    show(first[0]),
                    show(first[1])
                )
                .unwrap();
            }
            let head = cases[0].1 - 1;
            let partial = said.iter().any(|&(number, line, _)| {
                line == head && number == "8" || line == head && number == "25"
            });
            if partial != missed.is_some() {
                wrong.push(format!(
                    "{place:?} f{at}: missed {missed:?}\n{types}{matches}{got:#?}"
                ));
            }
            for (case, (_, line, spans)) in cases.iter().enumerate() {
                let mut told = false;
                for &(number, _, columns) in said.iter().filter(|said| said.1 == *line) {
                    told |= number == "11" || number == "56";
                    let lies = match number {
                        "11" | "56" => reached[case],
                        "12" => {
                            let is = |&(from, to): &(usize, usize)| match to - from {
                                1 => columns == format!("{to}"),
                                _ => columns == format!("{}-{to}", from + 1),
                            };
                            let side = spans.iter().position(is).expect("a side");
                            sides[case].contains(&side)
                        }
                        _ => false,
                    };
                    if lies {
                        wrong.push(format!("{place:?} f{at} case {case}: {number} at {columns}\n{types}{matches}{got:#?}"));
                    }
                }
                unsaid += usize::from(!told && !reached[case]);
            }
        }
        if let Ok(directory) = std::env::var("REST_MATCHES") {
            let unit = match place {
                Place::Here => format!("{types}{matches}"),
                Place::There => {
                    std::fs::write(format!("{directory}/L{seed:05}.res"), &types).unwrap();
                    format!("open L{seed:05}\n{matches}")
                }
                Place::Hidden => format!("module M = {{\n{types}}}\nopen M\n{matches}"),
            };
            std::fs::write(format!("{directory}/M{seed:05}.res"), unit).unwrap();
            let table = format!("export default [\n{table}];\n");
            std::fs::write(format!("{directory}/M{seed:05}.table.mjs"), table).unwrap();
        }
    }
    println!(
        "{} matches, {refused} units refused, warnings {seen:?}, {unsaid} cases no value reaches without a warning",
        4 * (count - refused)
    );
    let shown: Vec<_> = wrong.iter().take(3).map(String::as_str).collect();
    assert!(
        wrong.is_empty(),
        "{} wrong\n{}",
        wrong.len(),
        shown.join("\n\n")
    );
    assert_eq!(unsaid, 0, "cases no value reaches without a warning");
    // Every value of these types exists, so what is left for a case is never impossible.
    // OCaml says 56 for some of these cases, as it types the rest again (K-1).
    assert!(!seen.contains_key("56"), "a warning 56");
    for number in ["4", "8", "11", "12", "112"] {
        assert!(
            count < 750 || seen.contains_key(number),
            "no warning {number}"
        );
    }
    assert!(count < 750 || refused > 0);
}
