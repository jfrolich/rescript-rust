//! Tests of `{a, ...T as rest}` in a pattern (`rest.rs`; CHECKER_REWRITE.md 10.22,
//! decisions 340 to 347).

use super::decl_oracle::{Library, Rng};
use super::member_tests::{Answer, Both, every_warning, join, linear, parse, walk_warnings};
use super::steps;
use super::walk_oracle::WAYS;
use super::{Declined, Stop};

const TYPES: &str = "type t = {b: int, c: int}
type n = {c: int}
type s<'a> = {a?: int, b: option<int>, c: 'a}
type g<'a> = {c: 'a}
type w<'a> = {c: int}
type l<'a> = {b: int, c: array<'a>}
type h<'a> = {c: array<'a>}
type m = {b: int, mutable c: int}
type v = A | B
type p = {b: int, c: 'a. 'a => 'a}
type q = {c: 'a. 'a => 'a}
type i = {c: int => int}
type k<'a> = g<array<'a>>
";

/// Where a unit is refused, or that it is accepted.
fn place_of(answer: &Answer, text: &str) -> String {
    match answer {
        Answer::Values(_) => "accepted".to_string(),
        Answer::Refused(report) => report.place.clone(),
        other => panic!("{text}: {other:?}"),
    }
}

/// Both checkers give `expected`, a place or "accepted", and the same types.
fn both_say(both: &mut Both, text: &str, expected: &str) {
    let today = both.today(text, &[]);
    for ways in WAYS {
        let new = both.new_answer(text, &[], ways);
        assert_eq!(place_of(&new, text), expected, "{text} {ways:?}");
        match (&today, &new) {
            // Of an annotation today's report has no place or no word.
            (Answer::Refused(report), Answer::Refused(_))
                if ["declaration", "other"].contains(&report.kind) => {}
            _ => assert_eq!(today, new, "{text} {ways:?}"),
        }
    }
}

/// The answer, and the place of the first error in OCaml's order
/// (compiler/ml/typecore_record_rest.ml:113-240). OCaml was asked for each.
#[test]
fn programs_have_ocamls_answer() {
    let mut both = Both::over(&[]);
    for (text, expected) in [
        ("let f = ({b, ...n as r}: t) => (b, r.c)", "accepted"),
        ("let f = ({...t as r}: t) => r.c", "accepted"),
        ("let f = x => {let {...n as r} = x; r.c}", "accepted"),
        (
            "let f = ({b: _, a: _, ...g<'x> as r}: s<'x>) => r",
            "accepted",
        ),
        (
            "let f = ({b: _, a: _, ...k<'x> as r}: s<array<'x>>) => r",
            "accepted",
        ),
        (
            "let f = ({b: _, a: _, ...k<'x> as r}: s<int>) => r",
            "14:26",
        ),
        (
            "let f = ({b: _, a: _, ...g<string> as r}: s<int>) => r",
            "14:26",
        ),
        (
            "let {b, ...n as r}: t = {b: 1, c: 2}\nlet z = r.c",
            "accepted",
        ),
        (
            "let f = (g, {b, ...n as r}: t) => (g(r), g(r), b)",
            "accepted",
        ),
        (
            "let f = ({b, ...g as r}: t) => (b, r.c, (r: g<string>))",
            "14:42",
        ),
        (
            "let f = ({b, ...g<_> as r}: t) => (b, (r: g<int>))",
            "accepted",
        ),
        ("let f = ({b, ..._ as r}: t) => b", "14:14-22"),
        ("let f = ({b, ...r}: t) => b", "14:14-17"),
        ("let f = ({b, ...v as r}: t) => b", "14:17"),
        ("let f = ({b, ...int as r}: t) => b", "14:17-19"),
        ("let f = ({b, ...nowhere as r}: t) => b", "14:17-23"),
        ("let f = ({b, ...n<int> as r}: t) => b", "14:17"),
        ("let f = ({b, ...g<int, int> as r}: t) => b", "14:17"),
        ("let f = ({b, ...t as r}: t) => b", "14:14-22"),
        ("let f = ({...n as r}: t) => r", "14:11-19"),
        ("let f = ({b, c, ...n as r}: t) => b", "14:17-25"),
        ("let f = ({...s<int> as r}: t) => r", "14:14"),
        ("let f = ({b, ...n as r}: m) => b", "14:10-23"),
        ("let f = x => {let {...m as r} = x; r}", "14:23"),
        ("let f = ({b, ...q as r}: p) => r.c(b)", "accepted"),
        ("let f = ({b, ...i as r}: p) => r.c(b)", "14:17"),
        ("let f = ({b: r, ...n as r}: t) => r", "14:17-25"),
        ("let f = ((x, {b, ...n as x}): (int, t)) => b", "14:18-26"),
        (
            "let f = (x: t) => switch x { | {b: 1, ...n as r} | {b: _, ...n as r} => r.c }",
            "accepted",
        ),
        (
            "let f = ({b, ...n as r} as whole: t) => (b, r, whole.c)",
            "accepted",
        ),
        ("let f = ({...n as r}: (int, int)) => r", "14:14"),
        (
            "type z<'a> = {c: 'a} constraint 'a = array<'b>\nlet f = ({b: _, a: _, ...z<int> as r}: s<_>) => r",
            "15:26",
        ),
        (
            "type z<'a> = {c: 'a} constraint 'a = array<'b>\nlet f = ({b: _, a: _, ...z<_> as r}: s<_>) => r.c",
            "accepted",
        ),
        // The parameters are compared before the fields, one of which (`a`) is missing.
        (
            "type z<'a> = {c: int} constraint 'a = array<'b>\nlet f = ({b: _, ...z<int> as r}: s<_>) => r",
            "15:20",
        ),
        (
            "type z<'a> = {c: 'a} constraint 'a = array<'b>\nlet f = ({b: _, a: _, ...z as r}: s<int>) => r.c",
            "15:26",
        ),
        // Both an overlap and a missing field.
        (
            "type z = {b: int, c: int, d: int}\nlet f = ({b, ...t as r}: z) => b",
            "15:14-22",
        ),
        // OCaml stops with an assertion (87).
        ("let f = ({...n as r}: v) => r", "14:10-20"),
        ("let f = ({?a, b, ...s<int> as r}: s<int>) => a", "14:18-31"),
        (
            "let f = ({?a, b: _, c: _, ...s<int> as r}: s<int>) => a",
            "14:27-40",
        ),
    ] {
        both_say(&mut both, &format!("{TYPES}{text}"), expected);
    }
}

/// Each use of the rest copies its type (`newgenty`, 136), whose arguments it shares: the
/// first program needs the one, the others the other.
#[test]
fn the_type_of_a_rest_is_generic_and_its_arguments_are_not() {
    let mut both = Both::over(&[]);
    for (text, expected) in [
        (
            "let {b: _, a: _, ...g as r} = {b: None, c: None}
let x: g<option<int>> = r
let y: g<option<string>> = r",
            "accepted",
        ),
        (
            "let {b: _, ...h as r}: l<'x> = {b: 1, c: []}
let x: h<int> = r
let y: h<string> = r",
            "16:20",
        ),
        // No field uses the parameter, and nothing gives it a type.
        (
            "let {b: _, ...w as r}: t = {b: 1, c: 2}\nlet z = r.c",
            "14:12-20",
        ),
        (
            "let {b: _, ...w as r}: t = {b: 1, c: 2}\nlet z: w<int> = r",
            "accepted",
        ),
        (
            "let f = (x: t) => {let {b: _, ...w as r} = x; let a: w<int> = r; let b: w<string> = r; (a, b)}",
            "14:85",
        ),
    ] {
        both_say(&mut both, &format!("{TYPES}{text}"), expected);
    }
}

/// What a rest leaves with a variable is as good as weak for the items after it, and is
/// generalized by a `let` after it in a function: each item starts at a higher level
/// (`init_def`, compiler/ml/typemod.ml:1696). Wrong body: the variable stays above the
/// level of the items.
#[test]
fn a_later_item_does_not_generalize_a_rest() {
    let mut both = Both::over(&[]);
    for (text, expected) in [
        (
            "let {b: _, ...w as r}: t = {b: 1, c: 2}\nlet x = r",
            "14:12-20",
        ),
        (
            "let {b: _, ...w as r}: t = {b: 1, c: 2}\nlet x = r\nlet y: w<int> = r",
            "accepted",
        ),
        (
            "let {b: _, ...w as r}: t = {b: 1, c: 2}\nlet x = r\nlet y: w<int> = x\nlet z: w<string> = x",
            "17:20",
        ),
        (
            "module M = {\nlet {b: _, ...w as r}: t = {b: 1, c: 2}\nlet x = r\n}\nlet y: w<int> = M.r",
            "accepted",
        ),
        (
            "module M = {\nlet {b: _, ...w as r}: t = {b: 1, c: 2}\nlet x = r\n}",
            "14:8-17:1",
        ),
        (
            "let f = (a: t) => {let {b: _, ...w as r} = a; let x = r; let y: w<int> = x; let z: w<string> = x; (y, z)}",
            "accepted",
        ),
        (
            "let f = (a: t) => {let {b: _, ...w as r} = a; let y: w<int> = r; let z: w<string> = r; (y, z)}",
            "14:85",
        ),
        (
            "let f = (a: t) => {let {b: _, ...w as r} = a; r}",
            "accepted",
        ),
        (
            "let {b: _, ...w as r}: t = {b: 1, c: 2} and x = 1",
            "14:12-20",
        ),
    ] {
        both_say(&mut both, &format!("{TYPES}{text}"), expected);
    }
}

/// The names of an annotation are unified before those in its pattern, of which the last
/// one goes first (compiler/ml/typecore.ml:1874), so the error is in the pattern. Wrong
/// body: in the order they are read.
#[test]
fn the_names_of_an_annotation_go_before_those_in_its_pattern() {
    let mut both = Both::over(&[]);
    for (text, expected) in [
        (
            "let f = ({c: (c: int), a: (a: option<'x>)}: y<string, 'x>) => c",
            "16:39",
        ),
        (
            "let f = (({b: _, ...u<int, 'x> as r} as w, z): (y<string, 'x>, int)) => r",
            "16:21",
        ),
        (
            "let f = (({b: _, ...u<string, 'x> as r} as w, z): (y<string, 'x>, 'x)) => r",
            "accepted",
        ),
    ] {
        let types = "type y<'a, 'b> = {a: option<'a>, c: 'b, b: int}
type u<'a, 'b> = {a: option<'a>, c: 'b}";
        both_say(&mut both, &format!("{TYPES}{types}\n{text}"), expected);
    }
}

/// Warning 112 at the whole rest, with the fields in the order of the rest, after which
/// the unit declines (decision 345); none of 9.
#[test]
fn warnings_are_ocamls() {
    let mut side = Library::new(&[]).worker();
    for (text, expected, names) in [
        (
            "let f = ({?a, b: _, ...{TYPE} as r}: s<int>) => (a, r.c)",
            "112 15:21-34",
            vec!["a"],
        ),
        ("let f = ({b, ...n as r}: t) => (b, r.c)", "", vec![]),
        ("let f = ({b}: t) => b", "9 15:10-12", vec![]),
    ] {
        let text = text.replace("{TYPE}", "o<int>");
        let text = format!("{TYPES}type o<'a> = {{a?: int, c: 'a}}\n{text}");
        let (arena, structure) = parse(&text).expect("a program");
        let worker = &mut side.worker;
        let result = worker.walk(&every_warning(&arena, &structure), &mut side.units);
        let declines = Err(Stop::Declined(Declined::RestOverlap));
        let ends = if names.is_empty() { Ok(()) } else { declines };
        assert_eq!(result, ends, "{text}");
        assert_eq!(
            walk_warnings(&arena, &worker.scopes.warnings),
            expected,
            "{text}"
        );
        let overlaps = worker.w.pats.overlaps.get(1..).unwrap_or_default();
        let said = overlaps.iter().map(|&name| {
            let name = super::name_table::Name(name);
            worker.scopes.names.text(name).to_string()
        });
        assert_eq!(said.collect::<Vec<_>>(), names, "{text}");
        worker.reset();
    }
}

/// `@as`, `@unboxed` and a record stored as an array, in this unit.
#[test]
fn annotated_records_have_ocamls_answer() {
    const ANNOTATED: &str = "type src = {a: int, b: string, c: bool}
type rst = {b: string, c: bool}
@unboxed type one = {b: string}
type arr = {@as(\"0\") b: string, @as(\"1\") c: bool}
type ren = {@as(\"bb\") b: string, c: bool}
type rensrc = {a: int, @as(\"bb\") b: string, c: bool}
type arrsrc = {a: int, @as(\"0\") b: string, @as(\"1\") c: bool}
type allarr = {@as(\"0\") a: int, @as(\"1\") b: string, @as(\"2\") c: bool}";
    let mut both = Both::over(&[]);
    for (text, expected) in [
        ("({a, ...ren as r}: src) => (a, r)", "9:17-19"),
        ("({a, ...rst as r}: rensrc) => (a, r)", "9:17-19"),
        ("({a, ...ren as r}: rensrc) => (a, r.b)", "accepted"),
        ("({a, ...arr as r}: arrsrc) => (a, r)", "9:17-19"),
        ("({a, ...arr as r}: src) => (a, r)", "9:17-19"),
        ("({a, ...rst as r}: arrsrc) => (a, r)", "9:17-19"),
        ("({a, ...one as r}: src) => (a, r)", "9:17-19"),
        ("({...one as r}: one) => r", "9:14-16"),
        ("({b, ...one as r}: one) => r", "9:17-19"),
        ("({a, ...rst as r}: allarr) => (a, r)", "9:17-19"),
    ] {
        both_say(&mut both, &format!("{ANNOTATED}\nlet f = {text}"), expected);
    }
}

/// The same of another unit, with what still declines in this one: private records and
/// re-exports.
#[test]
fn records_of_another_unit_have_ocamls_answer() {
    let mut both = Both::over(&[
        (
            "Lib",
            "type src = {a: int, b: string, c: bool}
type rst = {b: string, c: bool}
type gen<'a> = {b: 'a, c: bool}
type priv = private {b: string, c: bool}
type mut = {a: int, mutable b: string, c: bool}
@unboxed type one = {b: string}
type arr = {@as(\"0\") b: string, @as(\"1\") c: bool}
type ren = {@as(\"bb\") b: string, c: bool}
type rensrc = {a: int, @as(\"bb\") b: string, c: bool}
type hid = private rst
type arrsrc = {a: int, @as(\"0\") b: string, @as(\"1\") c: bool}
module Sub = {
  type again = rst = {b: string, c: bool}
  type whole = src = {a: int, b: string, c: bool}
}",
        ),
        ("Via", "module L = Lib\ntype far = L.rst"),
    ]);
    for (text, expected) in [
        (
            "let f = ({a, ...Lib.rst as r}: Lib.src) => (a, r.b)",
            "accepted",
        ),
        ("let f = ({Lib.a: a, ...Lib.rst as r}) => (a, r)", "1:24-30"),
        (
            "let f = ({a, ...Lib.gen<_> as r}: Lib.src) => (a, r)",
            "accepted",
        ),
        (
            "let f = ({a, ...Lib.gen<int> as r}: Lib.src) => (a, r)",
            "1:17-23",
        ),
        (
            "let f = ({a, ...Via.L.rst as r}: Via.L.src) => (a, r.c)",
            "accepted",
        ),
        (
            "let f = ({a, ...Via.far as r}: Lib.src) => (a, r.c)",
            "accepted",
        ),
        (
            "let f = ({a, ...Lib.Sub.again as r}: Lib.src) => (a, r.c)",
            "accepted",
        ),
        ("let f = ({a, ...Lib.priv as r}: Lib.src) => a", "1:17-24"),
        ("let f = ({a, ...Lib.hid as r}: Lib.src) => a", "1:17-23"),
        ("let f = ({a, ...Lib.one as r}: Lib.src) => a", "1:17-23"),
        ("let f = ({a, ...Lib.arr as r}: Lib.src) => a", "1:17-23"),
        ("let f = ({a, ...Lib.ren as r}: Lib.src) => a", "1:17-23"),
        ("let f = ({a, ...Lib.rst as r}: Lib.rensrc) => a", "1:17-23"),
        (
            "let f = ({a, ...Lib.ren as r}: Lib.rensrc) => (a, r.b)",
            "accepted",
        ),
        ("let f = ({a, ...Lib.rst as r}: Lib.mut) => a", "1:10-29"),
        ("let f = ({...Lib.rst as r}: Lib.one) => r", "1:10-26"),
        ("let f = ({...Lib.rst as r}: Lib.priv) => r", "accepted"),
        (
            "type mine = {b: string, c: bool}\nlet f = ({a, ...mine as r}: Lib.src) => (a, r)",
            "accepted",
        ),
        (
            "type mine = {a: int, b: string, c: bool}\nlet f = ({a, ...Lib.rst as r}: mine) => (a, r)",
            "accepted",
        ),
        ("let f = ({a, ...Lib.arr as r}: Lib.arrsrc) => a", "1:17-23"),
        (
            "let f = ({Lib.Sub.a: a, ...Lib.rst as r}: Lib.src) => (a, r)",
            "accepted",
        ),
        (
            "let f = ({Lib.Sub.b: b, ...Lib.rst as r}: Lib.src) => b",
            "1:25-39",
        ),
        // Written with one spelling of the type, expected with another.
        (
            "let f = ({Via.L.a: a, ...Lib.rst as r}: Lib.src) => (a, r)",
            "accepted",
        ),
        (
            "let f = ({Via.L.b: b, ...Lib.rst as r}: Lib.src) => b",
            "1:23-37",
        ),
    ] {
        both_say(&mut both, text, expected);
    }
}

/// The unit of a seed: a record, types for a part of it, and patterns that split it. With
/// `other` the types are of a unit `Lib`, given first; a private record and one declared
/// again decline in this unit yet.
fn generated(seed: u64, other: bool) -> (String, String) {
    let of_unit = if other { "Lib." } else { "" };
    const LABELS: [(&str, &str, &str); 8] = [
        ("a", "int", "1"),
        ("b", "'p", "None"),
        ("c", "'q", "None"),
        ("d", "list<'p>", "list{}"),
        ("e", "('q, int)", "(None, 1)"),
        ("f", "'z. 'z => 'z", "x => x"),
        ("g", "option<'p>", "None"),
        ("h", "string", "\"s\""),
    ];
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x51);
    let mut one_in = |n: u64| rng.below(n) == 0;
    let (mut source, mut rest, mut written, mut value) = (vec![], vec![], vec![], vec![]);
    let mut names = vec![];
    for (name, ty, example) in LABELS {
        if one_in(3) {
            continue;
        }
        let optional = !ty.contains('.') && one_in(5);
        let (mark, mutable) = (
            if optional { "?" } else { "" },
            if one_in(60) { "mutable " } else { "" },
        );
        source.push(format!("{mutable}{name}{mark}: {ty}"));
        if !optional {
            value.push(format!("{name}: {example}"));
        }
        let matched = one_in(2);
        if matched {
            let asked = optional && one_in(2);
            written.push(match (asked, one_in(3)) {
                (true, _) => format!("{of_unit}{name}: ?{name}"),
                (false, true) => format!("{of_unit}{name}: _"),
                (false, false) => format!("{of_unit}{name}: {name}"),
            });
            if !written.last().expect("pushed").contains('_') {
                names.push(name);
            }
            // Both written and in the rest: a warning or an error.
            if !(asked && one_in(3) || one_in(40)) {
                continue;
            }
        } else if one_in(40) {
            continue;
        }
        let ty = if one_in(40) { "int" } else { ty };
        rest.push(format!("{name}{mark}: {ty}"));
    }
    if one_in(40) {
        rest.push("j: int".to_string());
    }
    if one_in(4) {
        rest.reverse();
    }
    if source.is_empty() || rest.is_empty() {
        return ("type none = int\n".to_string(), "let none = 1".to_string());
    }
    let params = if one_in(4) { "'q, 'p" } else { "'p, 'q" };
    let private = if other && one_in(10) { "private " } else { "" };
    let mut text = format!(
        "type src<'p, 'q> = {{{}}}\ntype part<{params}> = {private}{{{}}}\n",
        source.join(", "),
        rest.join(", ")
    );
    text += "type same<'p> = part<'p, 'p>\ntype swap<'p, 'q> = part<'q, 'p>\n";
    if other {
        text += &format!(
            "type again<{params}> = part<{params}> = {private}{{{}}}\n",
            rest.join(", ")
        );
    }
    let mut arguments = |count: usize| {
        let given = ["int", "'x", "_", "string", "option<'y>"];
        let given = (0..count).map(|_| given[rng.below(5) as usize]);
        format!("<{}>", given.collect::<Vec<_>>().join(", "))
    };
    let kinds = if other { 4 } else { 3 };
    let mut items = vec![];
    for at in 0..3 {
        let (name, arity) =
            [("part", 2), ("same", 1), ("swap", 2), ("again", 2)][(seed as usize + at) % kinds];
        let of = if (seed >> 3) % 2 == at as u64 % 2 {
            String::new()
        } else {
            arguments(arity)
        };
        let mut fields = written.clone();
        fields.push(format!("...{of_unit}{name}{of} as r"));
        let pattern = format!("{{{}}}", fields.join(", "));
        let mut all = names.clone();
        all.push("r");
        let all = all.join(", ");
        let on = arguments(2);
        items.push(match (seed as usize / 4 + at) % 6 {
            0 => format!("let f{at} = ({pattern}: {of_unit}src{on}) => ({all}, 0)"),
            1 => format!("let f{at} = ({pattern}) => ({all}, 0)"),
            2 => format!("let f{at} = (x: {of_unit}src{on}) => switch x {{ | {pattern} => ({all}, 0) }}"),
            3 => format!(
                "let f{at} = (x: option<{of_unit}src{on}>) => switch x {{ | Some({pattern}) => Some(r) | None => None }}"
            ),
            4 => format!("let f{at} = (({pattern} as whole, y): ({of_unit}src{on}, int)) => (whole, y, {all})"),
            _ => {
                let (one, two) = (arguments(arity), arguments(arity));
                format!(
                    "let v{at}: {of_unit}src<_, _> = {{{}}}\nlet {pattern} = v{at}\nlet x{at}: {of_unit}{name}{one} = r\nlet y{at}: {of_unit}{name}{two} = r",
                    value.join(", ")
                )
            }
        });
    }
    (text, items.join("\n"))
}

/// Every seed alike by today's checker and by the new one: the verdict, the types of the
/// values, the kind and the place of the first error. `REST_UNITS` names a directory
/// to write them and the answers to, for a run of OCaml.
#[test]
fn generated_units_agree() {
    let mut same = Both::over(&[]);
    agree("T", 800, |seed| {
        let (types, items) = generated(seed, false);
        let text = types + &items;
        let answers = answers(&mut same, &text);
        (vec![text], answers)
    });
}

/// The same with the types in another unit.
#[test]
fn generated_units_over_another_agree() {
    agree("U", 300, |seed| {
        let (types, items) = generated(seed, true);
        let answers = answers(&mut Both::over(&[("Lib", &types)]), &items);
        (vec![types, items], answers)
    });
}

/// Today's answer, and the first one that differs from it.
fn answers(both: &mut Both, text: &str) -> (Answer, Option<Answer>) {
    let mut differ = WAYS
        .into_iter()
        .filter_map(|ways| both.differ(text, &[], ways))
        // Of an annotation today's report has no word.
        .filter(|answers| {
            !matches!(answers, (Answer::Refused(old), Answer::Refused(new))
                if old.kind == "other" && new.kind == "annotation" && old.place == new.place)
        });
    let other = differ.next().map(|(_, new)| new);
    drop(differ);
    (both.today(text, &[]), other)
}

fn agree(
    name: &str,
    count: u64,
    mut of: impl FnMut(u64) -> (Vec<String>, (Answer, Option<Answer>)),
) {
    let count: u64 = std::env::var("TC_COUNT").map_or(count, |count| count.parse().unwrap());
    let from: u64 = std::env::var("TC_FROM").map_or(0, |seed| seed.parse().unwrap());
    let (mut accepted, mut declined, mut differ) = (0, 0, 0);
    let mut refused = std::collections::BTreeMap::new();
    for seed in from..from + count {
        let (texts, (today, other)) = of(seed);
        if let Ok(directory) = std::env::var("REST_UNITS") {
            for (at, text) in texts.iter().enumerate() {
                std::fs::write(format!("{directory}/{name}{seed:05}_{at}.res"), text).unwrap();
            }
            let answer = place_of(&today, "a unit");
            std::fs::write(format!("{directory}/{name}{seed:05}.txt"), answer).unwrap();
        }
        // Warning 112 (decision 345).
        if matches!(&other, Some(Answer::Declined(reason)) if reason == "RestOverlap") {
            declined += 1;
            continue;
        }
        if let Some(new) = other {
            differ += 1;
            if differ < 4 {
                println!("---- seed {seed}\n{}\n{today:?}\n{new:?}", texts.join("\n"));
            }
        }
        match today {
            Answer::Refused(report) => *refused.entry(report.kind).or_insert(0) += 1,
            Answer::Values(_) => accepted += 1,
            other => panic!("seed {seed}: {other:?}\n{}", texts.join("\n")),
        }
    }
    println!(
        "{name}: {accepted} of {count} accepted, {declined} declined, {differ} differ, refused {refused:?}"
    );
    assert_eq!(differ, 0);
    assert!(declined * 10 < count, "{declined}");
    assert!(
        accepted * 5 > count && accepted * 10 < count * 9,
        "{accepted}"
    );
}

/// n fields, half of them written, in this unit and of another one.
#[test]
fn a_rest_is_linear() {
    fn types(n: usize) -> String {
        let all = join(n, |at| format!("f{at}: int"), ", ");
        let rest = join(n - n / 2, |at| format!("f{}: int", n / 2 + at), ", ");
        format!("type part = {{{rest}}}\ntype whole = {{{all}}}\n")
    }
    fn here(n: usize) -> String {
        let written = join(n / 2, |at| format!("f{at}: _"), ", ");
        format!(
            "{}let f = ({{{written}, ...part as r}}: whole) => r",
            types(n)
        )
    }
    fn there(n: usize) -> String {
        let written = join(n / 2, |at| format!("Big.f{at}: _"), ", ");
        format!("let f = ({{{written}, ...Big.part as r}}: Big.whole) => r")
    }
    linear("n fields and a rest", |_| String::new(), here, 75);
    linear("n fields and a rest of another unit", types, there, 75);
}

/// The steps of a record pattern without a rest above those of `_`, to which `rest.rs`
/// adds none. A field costs its `_` and a search by name.
#[test]
fn a_record_without_a_rest_costs_nothing_more() {
    let mut side = Library::new(&[]).worker();
    let mut steps_of = |fields: usize| {
        let names = ["a", "b", "c", "d", "e", "f"];
        let labels = names.map(|name| format!("{name}: int")).join(", ");
        let written = names[..fields].iter().map(|name| format!("{name}: _, "));
        let pattern = match fields {
            0 => "_".to_string(),
            _ => format!("{{{}_}}", written.collect::<String>()),
        };
        let text = format!("type t = {{{labels}}}\nlet f = ({pattern}: t) => 1");
        let (arena, structure) = parse(&text).expect("a program");
        let unit = super::decl_oracle::unit_of(&arena, &structure);
        let mut result = Ok(());
        let steps = steps::scope(|| result = side.worker.walk(&unit, &mut side.units));
        assert_eq!(result, Ok(()), "{text}");
        side.worker.reset();
        steps
    };
    let any = steps_of(0);
    let steps = [1, 2, 3, 4, 5].map(|fields| steps_of(fields) - any);
    println!("{steps:?} steps with 1 to 5 fields");
    assert_eq!(steps, [53, 80, 108, 137, 167]);
}
