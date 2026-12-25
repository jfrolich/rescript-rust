//! Tests of slice R5a-4 (CHECKER_REWRITE 10.14): records. The judge of
//! generated units is today's checker (`decl_oracle`); the fixed programs
//! and warning 30 carry the answers of the released OCaml-built compiler,
//! each file alone.

use super::Declined;
use super::decl::{DeclWarning, LABEL_WARNING, RECORD};
use super::decl_oracle::*;
use super::expand::DATATYPE;
use super::graph::NONE;
use super::name_table::Name;
use super::r4_tests::{Program, old_checker};
use super::r5a3_tests::{STAGE, linear, run};
use super::scope::{DEPRECATED, WarningKind};
use crate::parse_arena::{LocIdx, ParseArena};

// ---------------------------------------------------------------------------
// Generated units.
// ---------------------------------------------------------------------------

/// Units of abbreviations and records (mutable fields, binders, labelled
/// arrows, a label twice in a record and across a group). What declines is
/// an alias of a variable of a binder and nothing else (CHECKER_REWRITE
/// 10.12, decision 16). The seeds are fixed, so the tallies are pinned.
#[test]
fn generated_records_agree_with_todays_checker() {
    let tally = run(0..800, &generate_records, Refusals::OfAnySlice);
    println!("records: {tally:?} judged {}", tally.judged());
    assert_eq!(
        tally,
        Tally {
            accepted: 428,
            refused: 321,
            refused_later: 0,
            tied: 0,
            shared: 0,
            spelled: 0,
            declined: 51,
            mutual: 18,
            mutual_accepted: 6,
        }
    );
    let mut side = NewSide::new();
    for seed in 0..800 {
        let text = source(&generate_records(seed));
        if let Verdict::Declined(reason) = side.judge(&text) {
            assert_eq!(reason, Declined::PolyType, "{text}");
        }
    }
}

/// The same units with optional fields (R5b-2). They decline for what the
/// units above decline for, and an option of a binder's variable is judged.
#[test]
fn generated_optional_fields_agree_with_todays_checker() {
    let tally = run(0..2_000, &generate_optional, Refusals::OfAnySlice);
    println!("optional: {tally:?} judged {}", tally.judged());
    assert!(tally.accepted >= 1_000 && tally.refused >= 500, "{tally:?}");
    let mut side = NewSide::new();
    for seed in 0..2_000 {
        let text = source(&generate_optional(seed));
        if let Verdict::Declined(reason) = side.judge(&text) {
            assert_eq!(reason, Declined::PolyType, "{text}");
        }
    }
}

/// An abbreviation and a record that name each other (CHECKER_REWRITE 10.7:
/// at least 200 judged and 100 accepted by both).
#[test]
fn an_abbreviation_and_a_record_that_name_each_other() {
    let tally = run(0..500, &generate_mutual, Refusals::OfAnySlice);
    println!("mutual: {tally:?} judged {}", tally.judged());
    assert_eq!(tally.mutual, tally.judged());
    assert_eq!(
        tally,
        Tally {
            accepted: 170,
            refused: 297,
            refused_later: 0,
            tied: 0,
            shared: 0,
            spelled: 0,
            declined: 33,
            mutual: 467,
            mutual_accepted: 170,
        }
    );
}

/// What the generator draws: of the first 800 units of `generate_records`,
/// how many have each feature of the slice. A generator that stops drawing
/// one fails here.
#[test]
fn the_generator_draws_every_feature() {
    let mut counts = [0; 5];
    let mut side = NewSide::new();
    for seed in 0..800 {
        let text = source(&generate_records(seed));
        let accepted = matches!(side.judge(&text), Verdict::Accepted(_));
        let inside = text.lines().any(|line| {
            let names: Vec<&str> = line.split([' ', '{', ':']).collect();
            (0..7).any(|name| {
                let name = format!("m{name}");
                names.iter().filter(|other| **other == name).count() > 1
            })
        });
        let _ = side.check(&text);
        let warned = !side.decls.warnings.is_empty();
        side.reset();
        for (count, drawn) in counts.iter_mut().zip([
            accepted && text.contains("mutable "),
            accepted && text.contains("'u0. ") && text.contains("'u0,"),
            accepted && text.contains("~l"),
            inside,
            accepted && warned,
        ]) {
            *count += u32::from(drawn);
        }
    }
    println!("mutable, binder, labelled, a label twice in a record, across a group: {counts:?}");
    assert!(counts.iter().all(|&count| count >= 10), "{counts:?}");
}

// ---------------------------------------------------------------------------
// Fixed programs with OCaml's answers.
// ---------------------------------------------------------------------------

/// What OCaml answers for a program.
pub(super) enum Ocaml {
    /// Accepted, with the declarations as [`compact`] writes them, read off
    /// OCaml's printed signature.
    Accepts(&'static [&'static str]),
    Refuses,
}
use Ocaml::{Accepts, Refuses};

const PROGRAMS: &[(&str, Ocaml)] = &[
    (
        "type t = {x: int, mutable y: string}",
        Accepts(&[" | record; x: &0(int); mutable y: &1(string)"]),
    ),
    ("type t = {}", Accepts(&[" | record"])),
    (
        "type t = {\\\"0\": int, mutable \\\"1\": string}",
        Accepts(&[" | array; 0: &0(int); mutable 1: &1(string)"]),
    ),
    (
        "type t = {\\\"1\": int, \\\"0\": int}",
        Accepts(&[" | record; 1: &0(int); 0: &1(int)"]),
    ),
    (
        "type t = {\\\"0\": int, \\\"2\": int}",
        Accepts(&[" | record; 0: &0(int); 2: &1(int)"]),
    ),
    (
        "type t = {\\\"0\": int, \\\"01\": int}",
        Accepts(&[" | record; 0: &0(int); 01: &1(int)"]),
    ),
    (
        "type t = {\\\"0\": int, x: int}",
        Accepts(&[" | record; 0: &0(int); x: &1(int)"]),
    ),
    // An optional field: the `option` in scope, by its name
    // (compiler/ml/typedecl.ml:648-665).
    (
        "type t = {x?: int, mutable y?: string}",
        Accepts(&[" | record; x?: &0(option<&1(int)>); mutable y?: &2(option<&3(string)>)"]),
    ),
    (
        "type t = {\\\"0\": int, \\\"1\"?: int}",
        Accepts(&[" | array; 0: &0(int); 1?: &1(option<&2(int)>)"]),
    ),
    ("type t = {x?: 'a}", Refuses),
    ("type t = {x?: _}", Refuses),
    ("type t = {x?: int, x: int}", Refuses),
    ("type option = int\ntype t = {x?: int}", Refuses),
    (
        "type option<'a, 'b> = ('a, 'b)\ntype t = {x?: int}",
        Refuses,
    ),
    (
        "type option<'a> = array<'a> constraint 'a = string\ntype t = {x?: int}",
        Refuses,
    ),
    ("type t = {x: int, y: missing, x: int}", Refuses),
    (
        "type t<'a> = {f: 'a => 'a, g: array<'a>}",
        Accepts(&["'0:a | record; f: &0(('0:a) => '0:a); g: &1(array<'0:a>)"]),
    ),
    (
        "type t<'a, 'b> = {f: ('b, 'a), g: 'b}",
        Accepts(&["'0:a, '1:b | record; f: &0(tuple('1:b, '0:a)); g: '1:b"]),
    ),
    ("type t = {x: 'a}", Refuses),
    ("type t = {x: _}", Refuses),
    (
        "type t = {m: 'a. 'a => 'a}",
        Accepts(&[" | record; m: &0(poly[!0:a] &1((!0:a) => !0:a))"]),
    ),
    (
        "type t = {m: 'a. int, n: 'a 'b. 'b => int}",
        Accepts(&[" | record; m: &0(int); n: &1(poly[!0:b] &2((!0:b) => &3(int)))"]),
    ),
    ("type t = {m: 'a. (int as 'a) => int}", Refuses),
    (
        "type t<'a> = {m: 'a. 'a => 'a, x: 'a}",
        Accepts(&["'0:a | record; m: &0(poly[!1:a] &1((!1:a) => !1:a)); x: '0:a"]),
    ),
    (
        "type t<'p> = {m: 'a. ('a, 'p) => array<'a>, n: 'a. 'a => 'p}",
        Accepts(&[
            "'0:p | record; m: &0(poly[!1:a] &1((!1:a, '0:p) => &2(array<!1:a>))); n: &3(poly[!2:a] &4((!2:a) => '0:p))",
        ]),
    ),
    (
        "type t = {m: 'a. ('a, int as 'c), y: 'c}",
        Accepts(&[" | record; m: &0(poly[!0:a] &1(tuple(!0:a, &2(int)))); y: @2"]),
    ),
    (
        "type t<'a> = {x: int as 'a, y: 'a}",
        Accepts(&["&0(int) | record; x: @0; y: @0"]),
    ),
    ("type t<'a> = {x: int as 'a, y: string as 'a}", Refuses),
    (
        "type t = {x: (int as 'c), y: ('c, 'c)}",
        Accepts(&[" | record; x: &0(int); y: &1(tuple(@0, @0))"]),
    ),
    ("type t = {x: 'c, y: (int as 'c)}", Refuses),
    ("type t = {x: (int as 'c), y: (string as 'c)}", Refuses),
    (
        "type t<'b, 'a> = {x: ('a as 'b), y: 'b}",
        Accepts(&["'0:a, '0:a | record; x: '0:a; y: '0:a"]),
    ),
    (
        "type t = {f: (~a: int, ~b: string=?, int) => int}",
        Accepts(&[" | record; f: &0((~a:&1(int), ?b:&2(option<&3(string)>), &4(int)) => &5(int))"]),
    ),
    (
        "type rec t = {next: option<t>}",
        Accepts(&[" | record; next: &0(option<&1(t)>)"]),
    ),
    ("type t = {x: t}", Refuses),
    ("type rec t<'a> = {x: t}", Refuses),
    (
        "type rec t<'a> = {x: array<t<int>>}",
        Accepts(&["'0:a | record; x: &0(array<&1(t<&2(int)>)>)"]),
    ),
    (
        "type rec a = array<r> and r = {x: a}",
        Accepts(&[" | &0(array<&1(r)>)", " | record; x: &0(a)"]),
    ),
    (
        "type rec a<'p> = (r<'p>, int) and r<'q> = {x: a<'q>, mutable y: 'q}",
        Accepts(&[
            "'0:p | &0(tuple(&1(r<'0:p>), &2(int)))",
            "'0:q | record; x: &0(a<'0:q>); mutable y: '0:q",
        ]),
    ),
    (
        "type rec a = r and r = {x: a}",
        Accepts(&[" | &0(r)", " | record; x: &0(a)"]),
    ),
    (
        "type rec a = {x: (int as 'x, b as 'x)} and b = int",
        Accepts(&[" | record; x: &0(tuple(&1(b), &2(b)))", " | &0(int)"]),
    ),
    (
        "type rec a = {x: (int as 'x, b as 'x)} and b = string",
        Refuses,
    ),
    (
        "type rec a<'p> = {x: (list<'p> as 'x), y: (b<'p> as 'x)} and b<'q> = list<'q>",
        Accepts(&[
            "'0:q | record; x: &0(b<'0:q>); y: &1(b<'0:q>)",
            "'0:q | &0(list<'0:q>)",
        ]),
    ),
    (
        "type rec b<'q> = array<'q> and a<'p> = {x: (b<int> as 'x, array<int> as 'x)}",
        Accepts(&[
            "&0(int) | &1(array<@0>)",
            "'0:p | record; x: &0(tuple(&1(b<&2(int)>), &3(b<&4(int)>)))",
        ]),
    ),
    (
        "type rec r<'q> = {x: 'q} and a<'p> = (r<int> as 'x, r<'p> as 'x)",
        Accepts(&[
            "'0:q | record; x: '0:q",
            "&0(int) | &1(tuple(&2(r<@0>), @2))",
        ]),
    ),
    (
        "type rec r<'q> = {x: 'q} and a = (r<int> as 'x, int as 'x)",
        Refuses,
    ),
    (
        "type a = {x: int} and b = {x: string, y: int}",
        Accepts(&[
            " | record; x: &0(int)",
            " | record; x: &0(string); y: &1(int)",
        ]),
    ),
    (
        "type t1<'a> = int\ntype t0<'p0> = {x: t1<'p0> as 'x, y: ('p0 as 'x)}",
        Accepts(&["'0:a | &0(int)", "&0(t1<@0>) | record; x: @0; y: @0"]),
    ),
    (
        "type rec t0<'p0> = {x: t1<'p0> as 'x, y: (('p0 as 'x), int) as 'x} and t1<'a> = 'a",
        Refuses,
    ),
    (
        "type r<'a> = {x: 'a, y: 'a}\ntype u<'b> = r<list<'b>>\ntype v = {u: u<int>}",
        Accepts(&[
            "'0:a | record; x: '0:a; y: '0:a",
            "'0:b | &0(r<&1(list<'0:b>)>)",
            " | record; u: &0(u<&1(int)>)",
        ]),
    ),
    ("type rec r<'a> = {x: 'a} and s = r<int, int>", Refuses),
    ("type t = {x: int}\ntype u = t<int>", Refuses),
    (
        "type rec a<'p> = {x: b<'p>} and b<'p> = {y: a<array<'p>>}",
        Accepts(&[
            "'0:p | record; x: &0(b<'0:p>)",
            "'0:p | record; y: &0(a<&1(array<'0:p>)>)",
        ]),
    ),
    (
        "type rec a<'p> = {x: b<int>} and b<'q> = array<a<'q>>",
        Accepts(&[
            "'0:p | record; x: &0(b<&1(int)>)",
            "'0:q | &0(array<&1(a<'0:q>)>)",
        ]),
    ),
    ("type rec a = array<a> and r = {x: a}", Refuses),
    (
        "type rec b<'q> = array<'q> and a<'p> = {x: (b<int> as 'x, array<int> as 'x), y: b<string>}",
        Refuses,
    ),
    (
        "type a = {x: int, y: string, x: string} and b = {x: int}",
        Refuses,
    ),
    (
        "type rec a<'p> = {x: 'p, y: b<'p>} and b<'q> = (a<'q>, a<int>)",
        Accepts(&[
            "'0:p | record; x: '0:p; y: &0(b<'0:p>)",
            "'0:q | &0(tuple(&1(a<'0:q>), &2(a<&3(int)>)))",
        ]),
    ),
];

/// The programs of [`PROGRAMS`] that OCaml accepts and today's checker
/// refuses: it unifies no stub (`r5a3_tests::old_differs_from_ocaml`).
const OLD_DIFFERS_FROM_OCAML: &[&str] = &[
    "type rec a = {x: (int as 'x, b as 'x)} and b = int",
    "type rec a<'p> = {x: (list<'p> as 'x), y: (b<'p> as 'x)} and b<'q> = list<'q>",
    "type rec b<'q> = array<'q> and a<'p> = {x: (b<int> as 'x, array<int> as 'x)}",
];

/// One line a declaration of a canonical signature: `parameters | manifest`,
/// or the members in braces.
pub(super) fn compact(signature: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for line in signature.lines() {
        let line = line.trim_start();
        let last = out.last_mut();
        if line.starts_with("type ") {
            out.push(String::new());
        } else if let Some(rest) = line.strip_prefix("params [") {
            *last.unwrap() = format!("{} |", rest.split("] arity").next().unwrap());
        } else if let Some(manifest) = line.strip_prefix("manifest ") {
            *last.unwrap() += &format!(" {manifest}");
        } else if let Some(representation) = line.strip_prefix("record Record") {
            *last.unwrap() += if representation == "Array" {
                " array"
            } else {
                " record"
            };
        } else if let Some(label) = line.strip_prefix("label ") {
            let (name, rest) = label.split_once(" runtime=None ").unwrap();
            let (mutability, rest) = rest.split_once(" optional=").unwrap();
            let (optional, ty) = rest.split_once(": ").unwrap();
            let optional = if optional == "true" { "?" } else { "" };
            let mutable = if mutability == "Mutable" {
                "mutable "
            } else {
                ""
            };
            *last.unwrap() += &format!("; {mutable}{name}{optional}: {ty}");
        } else if line.starts_with("variant ") {
            *last.unwrap() += " variant";
        } else if let Some(constructor) = line.strip_prefix("constructor ") {
            let name = constructor.strip_suffix(" tag=None").unwrap();
            *last.unwrap() += &format!("; {name}");
        } else if let Some(args) = line.strip_prefix("args ") {
            *last.unwrap() += args;
        }
    }
    out
}

/// Every program of `programs` gets OCaml's answer from the new checker,
/// alone on a new worker and in turn on one worker; today's checker gives
/// the same, but for the programs of `old_differs`, where it gives the other.
pub(super) fn answers(programs: &[(&str, Ocaml)], old_differs: &[&str]) {
    let mut worker = NewSide::new();
    let mut differ = 0;
    for (text, ocaml) in programs {
        let new = worker.judge(text);
        assert_eq!(new, NewSide::new().judge(text), "{text}");
        let old = old_judge(text);
        match (ocaml, &new) {
            (Accepts(lines), Verdict::Accepted(signature)) => {
                assert_eq!(compact(signature), *lines, "{text}");
                if old_differs.contains(text) {
                    differ += 1;
                    assert_eq!(old, Verdict::Rejected, "{text}");
                } else {
                    assert_eq!(
                        agree(STAGE, Refusals::OfTheSlice, &old, &new),
                        Agreement::Same,
                        "{text}"
                    );
                }
            }
            (Refuses, Verdict::Rejected) => {
                let accepted = matches!(old, Verdict::Accepted(_));
                assert_eq!(accepted, old_differs.contains(text), "{text}");
                differ += usize::from(accepted);
            }
            (_, new) => panic!("{text}: {new:?}"),
        }
    }
    assert_eq!(differ, old_differs.len());
}

#[test]
fn fixed_programs_have_ocamls_answers() {
    answers(PROGRAMS, OLD_DIFFERS_FROM_OCAML);
}

/// What declines, each with its own reason (CHECKER_REWRITE 10.5), in a
/// record that is otherwise fine and in the second declaration of a group.
#[test]
fn what_is_not_built_declines_under_its_name() {
    use Declined::*;
    let mut side = NewSide::new();
    for (body, reason) in [
        ("{x: int, @as(\"z\") y: int}", RecordAttribute),
        ("{x: int, @as(\"z\") @as(\"w\") y: int}", RecordAttribute),
        ("{x: int, @foo @warning(\"-30\") y: int}", WarningAttribute),
        ("{...k, x: int}", RecordSpread),
        ("{x: int, ...k}", RecordSpread),
        ("private {x: int}", PrivateType),
        ("k = {x: int}", Reexport),
        ("{x: int, y: 'a. ('a as 'b) => 'b}", PolyType),
        ("{x: int, y: {\"z\": int}}", ObjectType),
        ("{x: int, y: @warning(\"-3\") int}", WarningAttribute),
    ] {
        for text in [
            format!("type k = {{x: int}}\ntype t = {body}\n"),
            format!("type k = {{x: int}}\ntype rec s = {{t: t}} and t = {body}\n"),
        ] {
            assert_eq!(side.judge(&text), Verdict::Declined(reason), "{text}");
        }
    }
    for (text, reason) in [
        ("@unboxed type t = {x: int}", Unboxed),
        ("@foo @unboxed type t = {x: int}", Unboxed),
        (
            "@foo @instanceOf(\"X\") type t = {x: int}",
            RuntimeAnnotation,
        ),
        ("type t = {x: int, y: {z: int}}", InlineRecord),
        ("type rec t = {x: int, y: {z: t}}", InlineRecord),
    ] {
        assert_eq!(side.judge(text), Verdict::Declined(reason), "{text}");
    }
}

/// Every name is read before any type (compiler/ml/typedecl.ml:173-176): a
/// label met twice is refused where the first type of the record declines.
#[test]
fn a_label_met_twice_is_refused_before_any_type_is_read() {
    let mut side = NewSide::new();
    assert_eq!(
        side.judge("type t = {x: {\"o\": int}, x: int}"),
        Verdict::Rejected
    );
    assert_eq!(
        side.judge("type t = {x: {\"o\": int}, y: int}"),
        Verdict::Declined(Declined::ObjectType)
    );
}

/// `install` marks a record as a type with a definition, one without fields
/// too, and an abstract type and an abbreviation not.
#[test]
fn an_installed_record_is_a_datatype() {
    let mut side = NewSide::new();
    side.check("type rec r = {x: a} and e = {} and a and b = array<r>")
        .unwrap();
    let first = side.decls.group;
    let marked = [0, 1, 2, 3].map(|at| side.c.types.info(first + at).flags & DATATYPE != 0);
    assert_eq!(marked, [true, true, false, false]);
}

// ---------------------------------------------------------------------------
// Warning 30.
// ---------------------------------------------------------------------------

/// `line:column` or `line:first-last` as a report writes a location.
fn span(arena: &ParseArena, loc: u32) -> String {
    let (start, end) = (arena.loc_start(LocIdx(loc)), arena.loc_end(LocIdx(loc)));
    let column = |at: &crate::location::Position| at.cnum - at.bol;
    let (first, last) = (column(start) + 1, column(end));
    assert_eq!(start.line, end.line);
    match first == last {
        true => format!("{}:{first}", start.line),
        false => format!("{}:{first}-{last}", start.line),
    }
}

/// The warnings of the unit the worker has checked, in the order raised:
/// the rows of `Scopes::warnings` with those of `Decls::warnings` put in at
/// their places, as OCaml prints them.
fn reports(side: &NewSide, arena: &ParseArena) -> Vec<String> {
    let member = |loc: u32, row: &DeclWarning| {
        let name = |name: Name| side.scopes.names.text(name);
        let owner = |index: u32| name(side.decls.row_of(index).name);
        let kind = match row.second & LABEL_WARNING {
            0 => "constructor",
            _ => "label",
        };
        format!(
            "{} the {kind} {} is defined in both types {} and {}.",
            span(arena, loc),
            name(row.name),
            owner(row.first),
            owner(row.second & !LABEL_WARNING)
        )
    };
    let mut out = Vec::new();
    for warning in &side.scopes.warnings {
        if warning.kind == WarningKind::DuplicateMember {
            out.push(member(
                warning.loc,
                &side.decls.warnings[warning.a as usize],
            ));
            continue;
        }
        assert_eq!(warning.kind, WarningKind::Deprecated);
        out.push(format!("{} deprecated: old", span(arena, warning.loc)));
    }
    out
}

/// The reports of a build in the text both compilers print, in order, as
/// [`reports`] writes them.
fn printed_reports(text: &str) -> Vec<String> {
    let mut plain = String::new();
    let mut parts = text.split('\u{1b}');
    plain.push_str(parts.next().unwrap());
    for part in parts {
        plain.push_str(part.split_once('m').unwrap().1);
    }
    plain
        .split("Warning number")
        .skip(1)
        .map(|report| {
            let place = report.split("Case.res:").nth(1).unwrap();
            let place = place.lines().next().unwrap();
            let line = report
                .lines()
                .map(str::trim)
                .find(|line| line.starts_with("the ") || line.starts_with("deprecated: "));
            format!("{place} {}", line.unwrap())
        })
        .collect()
}

/// Units after a first line that is `@deprecated type old = int` to both
/// compilers, with OCaml's reports (warnings 3 and 30 switched on).
const WARNINGS: &[(&str, &[&str])] = &[
    (
        "type rec a = {x: int} and b = {x: int}",
        &["2:32-37 the label x is defined in both types a and b."],
    ),
    (
        "type a = {x: old, y: old} and b = {y: old, x: int, z: int} and c = {z: int, x: old}",
        &[
            "2:14-16 deprecated: old",
            "2:22-24 deprecated: old",
            "2:39-41 deprecated: old",
            "2:80-82 deprecated: old",
            "2:36-41 the label y is defined in both types a and b.",
            "2:44-49 the label x is defined in both types a and b.",
            "2:69-74 the label z is defined in both types b and c.",
            "2:77-82 the label x is defined in both types a and c.",
        ],
    ),
    (
        "type rec a = {x: old} and b = {x: b} and c = {y: old, x: a, z: old}\ntype rec d = {x: old} and e = {z: d}\ntype rec f = {z: old} and g = {x: f, z: old}",
        &[
            "2:18-20 deprecated: old",
            "2:50-52 deprecated: old",
            "2:64-66 deprecated: old",
            "2:32-35 the label x is defined in both types a and b.",
            "2:55-58 the label x is defined in both types a and c.",
            "3:18-20 deprecated: old",
            "4:18-20 deprecated: old",
            "4:41-43 deprecated: old",
            "4:38-43 the label z is defined in both types f and g.",
        ],
    ),
    ("type a = {x: int}\ntype b = {x: int}", &[]),
    (
        "type a = {x: old} and b = array<old> and c = {mutable x: 'a. 'a => old} and d",
        &[
            "2:14-16 deprecated: old",
            "2:33-35 deprecated: old",
            "2:68-70 deprecated: old",
            "2:47-70 the label x is defined in both types a and c.",
        ],
    ),
    (
        "type a = {x: old, \\\"0\": int} and b = {\\\"0\": old}\ntype c = array<old>",
        &[
            "2:14-16 deprecated: old",
            "2:45-47 deprecated: old",
            "2:39-47 the label 0 is defined in both types a and b.",
            "3:16-18 deprecated: old",
        ],
    ),
];

/// The rows of warning 30, their members, their declarations and their
/// places among the warnings the translation raised are what OCaml prints.
#[test]
fn a_label_of_two_types_is_reported_as_ocaml_does() {
    reports_are_ocamls(WARNINGS);
}

/// Both checkers report for every unit what OCaml does, in its order, and
/// the new one leaves the first-name tables empty.
pub(super) fn reports_are_ocamls(units: &[(&str, &[&str])]) {
    let mut side = NewSide::new();
    for (unit, expected) in units {
        // The new checker declines the attribute: the type gets the bit.
        side.check("type old = int").unwrap();
        side.groups.clear();
        let old = side.scopes.binders.len() as usize - 1;
        side.scopes.binders.used[old] |= DEPRECATED;
        // The rest of the unit is another arena to this test.
        side.st.strs.reset();
        let (result, arena) = side.check_with_arena(&format!("\n{unit}"));
        result.expect(unit);
        assert_eq!(reports(&side, &arena), *expected, "{unit}");
        for table in [&side.decls.first_label, &side.decls.first_constructor] {
            assert!(table.iter().all(|&first| first == NONE), "{unit}");
        }
        side.reset();
        let text = format!("@deprecated type old = int\n{unit}\n");
        let old = old_checker(&Program {
            deps: &[],
            source: Box::leak(text.into_boxed_str()),
            lines: &[],
            warnings: &[],
        });
        assert_eq!(printed_reports(&old.warnings), *expected, "{unit}");
    }
}

// ---------------------------------------------------------------------------
// Cost.
// ---------------------------------------------------------------------------

/// `n` parts joined.
pub(super) fn list(n: usize, separator: &str, part: impl Fn(usize) -> String) -> String {
    (0..n).map(part).collect::<Vec<_>>().join(separator)
}

/// A record of n fields costs a fixed number of steps a field, with n
/// parameters too: they are captured once, not once a field.
#[test]
fn records_are_linear() {
    linear(
        "a record",
        |n| {
            format!(
                "type t = {{{}}}\n",
                list(n, ", ", |at| format!("f{at}: int"))
            )
        },
        true,
        20,
    );
    linear(
        "a record with parameters",
        |n| {
            format!(
                "type t<{}> = {{{}}}\n",
                list(n, ", ", |at| format!("'p{at}")),
                list(n, ", ", |at| format!("f{at}: 'p{at}"))
            )
        },
        true,
        30,
    );
    linear(
        "a record with binders",
        |n| {
            format!(
                "type t<'p> = {{{}}}\n",
                list(n, ", ", |at| format!("mutable f{at}: 'a. ('a, 'p) => 'a"))
            )
        },
        true,
        80,
    );
}

/// A group of n records with one label of one name: n - 1 warnings, each
/// against the first; and of n names.
#[test]
fn groups_of_records_are_linear() {
    let group = |n: usize, field: &dyn Fn(usize) -> String| {
        list(n, "", |at| {
            let word = if at == 0 { "type rec" } else { "and" };
            format!("{word} t{at} = {{{}: t{}}}\n", field(at), (at + 1) % n)
        })
    };
    linear(
        "records with one label",
        |n| group(n, &|_| "x".to_string()),
        true,
        // 3 of them the end of the unit: the type and its use marked, the type asked.
        30 + 3,
    );
    linear(
        "records with a label each",
        |n| group(n, &|at| format!("f{at}")),
        true,
        30,
    );
    let mut side = NewSide::new();
    side.check(&group(1_000, &|_| "x".to_string())).unwrap();
    let first = side.decls.group;
    let pairs: Vec<(u32, u32)> = side
        .decls
        .warnings
        .iter()
        .map(|row| (row.first, row.second))
        .collect();
    let expected: Vec<(u32, u32)> = (first + 1..first + 1_000)
        .map(|second| (first, second | LABEL_WARNING))
        .collect();
    assert_eq!(pairs, expected);
}

/// Steps of using every member of the last declaration of `text` once
/// (`Checker::instance_label`, `Checker::instance_constructor`), at 1,000
/// and at 10,000 members: linear, at most `per_member` a member. A use that copies more of the declaration
/// than its member is quadratic and fails.
pub(super) fn uses_are_linear(shape: &str, make: impl Fn(usize) -> String, per_member: u64) {
    let steps_at = |n: usize| {
        let mut side = NewSide::new();
        side.check_only(&make(n));
        let row = side.decls.row_of(side.decls.group);
        assert_eq!(row.member_len as usize, n);
        let members = row.members as usize..row.members as usize + n;
        let members = side.decls.members[members].to_vec();
        let mut vars = Vec::new();
        super::steps::scope(|| {
            for member in &members {
                let types = side.decls.types[member.types()].to_vec();
                let types = &types[..];
                if row.kind == RECORD {
                    side.c
                        .instance_label(false, types[0], member.result, &mut vars);
                } else {
                    side.c.instance_constructor(types, member.result, &mut vars);
                }
            }
        })
    };
    let (small, large) = (steps_at(1_000), steps_at(10_000));
    println!("{shape}: {small} steps at 1,000, {large} at 10,000");
    assert!(small <= per_member * 1_000 + 100, "{shape}: {small}");
    assert!(large <= small * 11, "{shape}: {small}, {large}");
}

/// A use of a label costs its field and the record's parameters, whatever
/// the number of labels.
#[test]
fn a_use_of_each_label_is_linear() {
    let record = |n: usize, field: &str| {
        let fields = list(n, ", ", |at| format!("f{at}: {field}"));
        format!("type t<'p> = {{{fields}}}\n")
    };
    uses_are_linear("a use of each label", |n| record(n, "'p"), 5);
    uses_are_linear(
        "a use of each polymorphic label",
        |n| record(n, "'a. ('a, 'p) => 'a"),
        25,
    );
}
