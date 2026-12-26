//! Tests of slice R5a-3 (CHECKER_REWRITE 10.13): the life of a group of
//! abstract types and abbreviations, from `Decls::enter` to
//! `Decls::install`, and `Decls::reset`.
//!
//! The judge of generated groups is `decl_oracle`; the fixed programs here
//! carry OCaml's own answers (the released OCaml-built compiler, each file
//! alone).

use super::decl::{DeclErrorKind, PREDEFINED, STUB};
use super::decl_oracle::*;
use super::expand::{ABBREV, ExpandMode, PLAIN_PARAMS};
use super::graph::{CONSTR, Mode, NONE, Node, Ty, VAR};
use super::name_table::Name;
use super::r4_tests::{Program, old_checker};
use super::scope::{Key, WarningKind};
use super::steps;
use super::walk::typetexp::TypeVars;
use super::{Declined, Stop};
use crate::cmi::persistent_env::ModuleRegistry;
use crate::parse_arena::{LocIdx, ParseArena};
use crate::parser::ast::{RecFlag, StructureItemDesc};
use crate::parser::{Parser, module};
use std::cell::RefCell;

// ---------------------------------------------------------------------------
// Generated groups against today's checker.
// ---------------------------------------------------------------------------

/// What the slices built so far are judged by.
pub(super) const STAGE: Stage = Stage::Properties;

/// Both checkers on the units of `seeds` at [`STAGE`], the new one as
/// one worker reset between units; panics with the first difference.
pub(super) fn run(
    seeds: std::ops::Range<u64>,
    make: &dyn Fn(u64) -> Group,
    refusals: Refusals,
) -> Tally {
    let side = RefCell::new(NewSide::new());
    let judge = |text: &str| side.borrow_mut().judge(text);
    match first_difference(seeds, make, refusals, STAGE, &judge) {
        Ok(tally) => tally,
        Err(found) => panic!(
            "seed {}\n{}today: {:?}\nnew: {:?}",
            found.seed,
            source(&found.group),
            found.old,
            found.new
        ),
    }
}

/// The seeds of `generate_abbreviations`: no difference, no decline, and
/// both answers judged often. The seeds are fixed.
#[test]
fn generated_abbreviations_agree_with_todays_checker() {
    let tally = run(0..2000, &generate_abbreviations, Refusals::OfAnySlice);
    println!("abbreviations: {tally:?}");
    assert_eq!(
        tally,
        Tally {
            accepted: 880,
            refused: 1120,
            ..Tally::default()
        }
    );
}

/// The uniform seeds, most of which have a record or a variant: every one
/// is judged, and none differs (CHECKER_REWRITE 10.7: `not_built` is 0, and
/// at least 110 units have an abbreviation and a record or a variant that
/// name each other, 75 of them accepted by both). The tally is pinned, so
/// that a body which declines more, or accepts what it should refuse, fails
/// here.
#[test]
fn generated_groups_agree_with_todays_checker() {
    let tally = run(0..2000, &generate, Refusals::OfAnySlice);
    println!("uniform: {tally:?} judged {}", tally.judged());
    assert_eq!(
        tally,
        Tally {
            accepted: 1642,
            refused: 358,
            refused_later: 0,
            shared: 0,
            spelled: 0,
            declined: 0,
            mutual: 129,
            mutual_accepted: 87,
        }
    );
}

/// The classes built to be refused in the steps of this slice: every seed
/// is refused by both, so the number judged is the number of seeds.
#[test]
fn generated_faults_and_one_member_cycles_are_refused() {
    for (seeds, make) in [
        (0..500, &generate_fault as &dyn Fn(u64) -> Group),
        (0..108, &generate_one_member_cycle),
    ] {
        let count = seeds.end as u32;
        let tally = run(seeds, make, Refusals::OfTheSlice);
        assert_eq!(
            tally,
            Tally {
                refused: count,
                ..Tally::default()
            }
        );
    }
}

/// Which error OCaml has for a cycle, at which declaration, and the type it
/// names. Those without an error OCaml accepts.
const CYCLES: &[(&str, u32, &str)] = &[
    ("type rec t = t", 1, "The type abbreviation t is cyclic"),
    (
        "type rec t = array<t>",
        1,
        "The type abbreviation t is cyclic",
    ),
    (
        "type rec t = array<option<array<t>>>",
        1,
        "The type abbreviation t is cyclic",
    ),
    (
        "type rec t = int => t",
        1,
        "The type abbreviation t is cyclic",
    ),
    (
        "type rec t<'a> = t<array<'a>>",
        1,
        "The type abbreviation t is cyclic",
    ),
    (
        "type rec t<'a> = array<t<array<'a>>>",
        1,
        "The type abbreviation t is cyclic",
    ),
    (
        "type rec t = u and u = t",
        1,
        "The definition of t contains a cycle: u",
    ),
    (
        "type rec t = array<u> and u = option<t>",
        1,
        "The definition of t contains a cycle: u",
    ),
    (
        "type rec a = int and t = u and u = (int, t)",
        18,
        "The definition of t contains a cycle: u",
    ),
    (
        "type rec t<'a> = u<'a> and u<'a> = ('a, t<int>)",
        1,
        "The definition of t contains a cycle: u",
    ),
    (
        "type rec t<'a> = (u<t<'a>>, int) and u<'a> = array<'a>",
        1,
        "The type abbreviation t is cyclic",
    ),
    // Every manifest is walked before any member.
    (
        "type rec r = {x: t} and t = array<t>",
        21,
        "The type abbreviation t is cyclic",
    ),
    (
        "type rec r = {x: array<t>} and t = u and u = array<t>",
        1,
        "The definition of r contains a cycle: t",
    ),
    (
        "type rec v = A(u) | B(array<u>) and u = array<w> and w = u",
        1,
        "The definition of v contains a cycle: w",
    ),
    (
        "type rec t = {x: int => u} and u = v and v = u",
        1,
        "The definition of t contains a cycle: =>",
    ),
    // Nothing is above what is below a row.
    (
        "type rec g0 = {\"x\": g0}\nand g1 = int => g1",
        25,
        "The type abbreviation g1 is cyclic",
    ),
    (
        "type rec g0 = [#A(g0)]\nand g1 = int => g1",
        24,
        "The type abbreviation g1 is cyclic",
    ),
    (
        "type rec t = [#A(u)] and u = array<u>",
        22,
        "The type abbreviation u is cyclic",
    ),
    (
        "type rec t = {\"x\": u} and u = array<v> and v = u",
        1,
        "The definition of t contains a cycle: v",
    ),
    (
        "type rec t = [#A(array<u>)] and u = v and v = array<u>",
        1,
        "The definition of t contains a cycle: u",
    ),
    // A private abbreviation is walked like another.
    (
        "type rec t = private t",
        1,
        "The type abbreviation t is cyclic",
    ),
    (
        "type rec t = private array<t>",
        1,
        "The type abbreviation t is cyclic",
    ),
    (
        "type rec t = private u and u = private t",
        1,
        "The definition of t contains a cycle: u",
    ),
    (
        "type rec t = private array<u> and u = option<t>",
        1,
        "The definition of t contains a cycle: u",
    ),
    (
        "type rec r = {x: t} and t = private array<t>",
        21,
        "The type abbreviation t is cyclic",
    ),
    (
        "type rec r = {x: array<t>} and t = private u and u = private array<t>",
        1,
        "The definition of r contains a cycle: t",
    ),
    (
        "type rec v = private A(u) and u = array<w> and w = private u",
        1,
        "The definition of v contains a cycle: w",
    ),
    (
        "type rec t<'a> = private array<t<array<'a>>>",
        1,
        "The type abbreviation t is cyclic",
    ),
    (
        "type rec t<'a> = private {x: t<array<'a>>}",
        0,
        "",
    ),
    (
        "type rec t<'a> = private array<u<'a>> and u<'a> = {x: t<array<'a>>}",
        0,
        "",
    ),
    ("type rec t = [#A(t)]", 0, ""),
];

/// A type used with other parameters where private abbreviations are, as in
/// [`CYCLES`]: a way back can start at one, and does not lead through one
/// (compiler/ml/env.ml:1032-1044), and an argument is not a parameter through one.
const PRIVATE_WAYS: &[(&str, u32, &str)] = &[
    (
        "type g<'a> = int\ntype rec b<'a> = private {\"x\": a<'a>} and a<'a> = {\"y\": b<int>}",
        18,
        "In the definition of a, type",
    ),
    (
        "type g<'a> = int\ntype rec d<'a> = private g<p<'a, int>> and p<'a, 'b> = g<d<'a>>",
        0,
        "",
    ),
    (
        "type g<'a> = int\ntype rec d<'a> = private g<(p<'a, int>, p<'a, string>)> and p<'a, 'b> = g<d<'a>>",
        0,
        "",
    ),
    (
        "type g<'a> = int\ntype rec d<'a> = private g<p<'a, 'a>> and p<'a, 'b> = g<d<'b>>",
        0,
        "",
    ),
    (
        "type g<'a> = int\ntype rec d<'a, 'b> = private g<p<'a, 'b>> and p<'a, 'b> = g<d<'b, 'a>>",
        18,
        "In the definition of p, type",
    ),
    (
        "type g<'a> = int\ntype rec d<'a> = private g<d<array<'a>>>",
        18,
        "In the definition of d, type",
    ),
    (
        "type g<'a> = int\ntype rec d<'a> = private g<p<'a, int>> and p<'a, 'b> = g<q<'a>> and q<'a> = g<d<'a>>",
        0,
        "",
    ),
    (
        "type g<'a> = int\ntype rec d<'a> = private g<p<'a, int>> and p<'a, 'b> = g<q<'b>> and q<'a> = g<d<'a>>",
        18,
        "In the definition of q, type",
    ),
    (
        "type g<'a> = int\ntype rec d<'a> = private g<e<'a>> and e<'a> = private g<d<array<'a>>>",
        0,
        "",
    ),
    (
        "type g<'a> = int\ntype rec d<'a> = private g<e<'a>> and e<'a> = private g<p<'a>> and p<'a> = g<e<int>>",
        52,
        "In the definition of p, type",
    ),
    (
        "type g<'a> = int\ntype h<'a> = private 'a\ntype rec t<'a> = g<t<h<'a>>>",
        42,
        "In the definition of t, type",
    ),
    (
        "type g<'a> = int\ntype h<'a> = private 'a\ntype rec t<'a> = private g<t<h<'a>>>",
        42,
        "In the definition of t, type",
    ),
    (
        "type g<'a> = int\ntype rec t<'a> = g<t<h<'a>>> and h<'a> = private 'a",
        18,
        "In the definition of t, type",
    ),
    (
        "type g<'a> = int\ntype h<'a> = 'a\ntype rec t<'a> = private g<t<h<'a>>>",
        0,
        "",
    ),
    (
        "type g<'a> = int\ntype h<'a> = private g<'a>\ntype rec t<'a> = g<h<t<int>>>",
        45,
        "In the definition of t, type",
    ),
    (
        "type h<'a> = private int\ntype rec t<'a> = h<t<int>>",
        26,
        "In the definition of t, type",
    ),
    (
        "type g<'a> = int\ntype rec d<'a> = private g<(p<'a>, p<int>)> and p<'a> = int",
        0,
        "",
    ),
    (
        "type g<'a> = int\ntype rec d<'a> = private g<(p<'a>, p<int>)> and p<'a> = g<d<string>>",
        18,
        "In the definition of p, type",
    ),
    (
        "type g<'a> = int\ntype rec d = private g<p<int>> and p<'a> = g<d>",
        0,
        "",
    ),
    (
        "type g<'a> = int\ntype rec d = private g<p<int>> and p<'a> = g<(d, p<'a>)>",
        0,
        "",
    ),
    (
        "type g<'a> = int\ntype rec x<'a> = g<d<int>> and d<'a> = private g<p<'a>> and p<'a> = g<(d<'a>, x<'a>)>",
        45,
        "In the definition of x, type",
    ),
    (
        "type rec a<'a> = {\"x\": b, \"y\": 'a}\nand b = private array<a<int>>",
        0,
        "",
    ),
    (
        "type rec a<'a> = {\"x\": b, \"y\": 'a}\nand b = {z: a<int>}",
        0,
        "",
    ),
    (
        "type rec a<'a> = private {\"x\": b, \"y\": 'a}\nand b = array<a<int>>",
        1,
        "In the definition of b, type",
    ),
    (
        "type rec a<'a> = [#A(b) | #B('a)]\nand b = private a<int>",
        0,
        "",
    ),
    (
        "type rec a<'a> = {\"x\": b<'a>}\nand b<'a> = private array<a<array<'a>>>",
        31,
        "In the definition of a, type",
    ),
    // The private type is behind another name.
    (
        "type g<'a> = int\ntype rec h<'a> = private 'a\nand k<'a> = h<'a>\nand t<'a> = g<t<k<'a>>>",
        64,
        "In the definition of t, type",
    ),
    (
        "type g<'a> = int\ntype h<'a> = private 'a\ntype rec k<'a> = h<'a>\nand t<'a> = g<t<k<'a>>>",
        65,
        "In the definition of t, type",
    ),
];

/// The error of the unit just refused in the words of the compiler, a type by
/// its head: a cycle, or "In the definition of".
fn said(side: &NewSide) -> String {
    let Some(error) = side.decls.error else {
        return "nothing".to_string();
    };
    // A predefined type has no declaration to take the name from.
    let named = |row: u32| match PREDEFINED.get(row as usize) {
        Some(predefined) => predefined.name,
        None => side.scopes.names.text(side.decls.rows[row as usize].name),
    };
    let node = side.c.g.nodes[error.left.0 as usize];
    let head = |node: Node| match node.tag() {
        CONSTR => named(node.a).to_string(),
        super::graph::TUPLE => "(".to_string(),
        super::graph::ARROW => "=>".to_string(),
        tag => panic!("tag {tag}"),
    };
    match error.kind {
        DeclErrorKind::RecursiveAbbrev => format!("The type abbreviation {} is cyclic", head(node)),
        DeclErrorKind::CycleInDefinition => format!(
            "The definition of {} contains a cycle: {}",
            named(error.definition),
            head(node)
        ),
        DeclErrorKind::ParametersDiffer => {
            format!("In the definition of {}, type", named(error.definition))
        }
        kind => format!("{kind:?}"),
    }
}

#[test]
fn cycles_have_ocamls_errors() {
    let mut side = NewSide::as_built();
    for &(text, column, ocaml) in CYCLES.iter().chain(PRIVATE_WAYS) {
        let (result, arena) = side.check_with_arena(text);
        if ocaml.is_empty() {
            assert!(result.is_ok(), "{text}: {result:?}");
        } else {
            assert_eq!(result, Err(Stop::Error), "{text}");
            assert_eq!(said(&side), ocaml, "{text}");
            let loc = side.decls.error.expect(text).loc;
            assert_eq!(
                arena.loc_start(LocIdx(loc)).cnum as u32 + 1,
                column,
                "{text}"
            );
        }
        side.reset();
    }
}

/// The error of `text`, which was just refused, is that of today's checker: its
/// kind, the declaration it names and where it is. Which kind it is: cyclic, a
/// cycle in a definition, other parameters, or another error, not compared.
fn same_error(side: &NewSide, arena: &ParseArena, text: &str, today: &str) -> usize {
    let words = today.split_whitespace().collect::<Vec<_>>().join(" ");
    let forms = [" is cyclic", " contains a cycle: ", "In the definition of "];
    let form = forms.iter().position(|form| words.contains(form));
    if form.is_some() {
        let new = said(side);
        // Of the type that is named, its head.
        let (error, head) = match new.split_once("cycle: ") {
            Some((_, head)) => (&new[..new.len() - head.len()], head),
            None => (new.as_str(), ""),
        };
        let named = words.split_once(error).map(|(_, named)| named);
        let same = named.is_some_and(|named| match head {
            "=>" => named.contains("=>"),
            head => named
                .strip_prefix(head)
                .is_some_and(|rest| head == "(" || !rest.starts_with(char::is_alphanumeric)),
        });
        assert!(same, "{text}\nnew: {new}\ntoday: {words}");
        let loc = side.decls.error.expect(text).loc;
        let start = arena.loc_start(LocIdx(loc));
        let place = format!("Case.res:{}:{}", start.line, start.cnum - start.bol + 1);
        assert!(
            words.contains(&place),
            "{text}\nnew: {place}\ntoday: {words}"
        );
    }
    form.unwrap_or(3)
}

/// The errors of generated groups with a cycle or with a use that has other
/// parameters are those of today's checker. A group with tied parameters is
/// declined.
#[test]
fn generated_cycles_have_todays_errors() {
    let registry = ModuleRegistry::new();
    let mut side = NewSide::as_built();
    let mut counts = [0; 4];
    let generators: [&dyn Fn(u64) -> Group; 6] = [
        &generate,
        &generate_ring,
        &generate_hidden_ring,
        &generate_mutual,
        &generate_abbreviations,
        &generate_head_cycle,
    ];
    for make in generators {
        for seed in 0..1_000 {
            let text = source(&make(seed));
            let (result, arena) = side.check_with_arena(&text);
            if result == Err(Stop::Error) {
                let today = todays_answer(&registry, &text).expect_err(&text);
                counts[same_error(&side, &arena, &text, &today)] += 1;
            }
            side.reset();
        }
    }
    println!("cyclic, in a definition, parameters, other: {counts:?}");
    assert!(counts[..3].iter().all(|&count| count >= 100), "{counts:?}");
}

/// Generated groups with about half of their abbreviations private: the verdict
/// and the error of today's checker. A cycle has no error when the walk that names
/// it runs out of steps, which expansions inside each other double: 1 in 100 at most.
#[test]
fn generated_private_abbreviations_have_todays_answers() {
    let registry = ModuleRegistry::new();
    let mut side = NewSide::as_built();
    let (mut accepted, mut unnamed, mut counts) = (0, 0, [0; 4]);
    let generators: [&dyn Fn(u64) -> Group; 3] = [
        &generate_ring,
        &generate_hidden_ring,
        &generate_abbreviations,
    ];
    for make in generators {
        for seed in 0..2_000 {
            let mut rng = Rng(seed);
            let mut changed = false;
            let private = |line: &str| match line.split_once(" = ") {
                Some((head, body)) if !body.starts_with(['{', '|', '[']) && rng.below(2) == 0 => {
                    changed = true;
                    format!("{head} = private {body}\n")
                }
                _ => format!("{line}\n"),
            };
            let text: String = source(&make(seed)).lines().map(private).collect();
            if !changed {
                continue;
            }
            let (result, arena) = side.check_with_arena(&text);
            match (&result, todays_answer(&registry, &text)) {
                (Ok(_), Ok(_)) => accepted += 1,
                (Err(Stop::Error), Err(today))
                    if side.decls.error.is_none()
                        && [" is cyclic", " contains a cycle:"]
                            .iter()
                            .any(|cycle| today.contains(cycle)) =>
                {
                    unnamed += 1;
                }
                (Err(Stop::Error), Err(today)) => {
                    counts[same_error(&side, &arena, &text, &today)] += 1;
                }
                (Err(Stop::Declined(_)), _) => {}
                (new, today) => panic!("{text}\nnew: {new:?}\ntoday: {today:?}"),
            }
            side.reset();
        }
    }
    println!("accepted {accepted}, without an error {unnamed}, cyclic, in a definition, parameters, other: {counts:?}");
    assert!(accepted >= 500 && counts[2] >= 100, "{accepted} {counts:?}");
    assert!(unnamed * 100 <= counts.iter().sum::<usize>(), "{unnamed} {counts:?}");
}

/// To name a cycle takes linear steps: behind n declarations that lead to it or
/// not, in one of n members, and in a type n deep.
#[test]
fn naming_a_cycle_is_linear() {
    type Shape<'a> = (&'a str, usize, &'a dyn Fn(usize) -> String);
    let shapes: [Shape<'_>; 4] = [
        ("a chain before it", 1_000, &|n| {
            let chain: String = (0..n)
                .map(|at| format!("and a{at} = a{}\n", at + 1))
                .collect();
            format!("type rec z = int\n{chain}and a{n} = int\nand b = c\nand c = b\n")
        }),
        ("a ring", 1_000, &|n| {
            let ring: String = (1..n)
                .map(|at| format!("and a{at} = a{}\n", (at + 1) % n))
                .collect();
            format!("type rec a0 = a1\n{ring}")
        }),
        ("the last member", 1_000, &|n| {
            let fields: String = (0..n).map(|at| format!("f{at}: array<int>, ")).collect();
            format!("type rec r = {{{fields}g: b}} and b = c and c = b\n")
        }),
        // Not deeper: the parser is recursive.
        ("below arrows", 100, &|n| {
            format!("type rec t = {}u and u = t\n", "int => ".repeat(n))
        }),
    ];
    for (name, small, shape) in shapes {
        let [small, large] = [small, 10 * small].map(|n| {
            let mut side = NewSide::as_built();
            let text = shape(n);
            let steps = steps::scope(|| assert_eq!(side.check(&text), Err(Stop::Error)));
            assert!(
                said(&side).contains("contains a cycle"),
                "{name}: {}",
                said(&side)
            );
            steps
        });
        println!("{name}: {small} {large}");
        assert!(large <= small * 21 / 2, "{name}: {small} {large}");
    }
}

/// The head cycles of 1 to 40 members: `cyclic_abbrev` refuses the
/// one-member cycles (two of the 80 seeds), `Decls::check_recursion` the
/// rest.
#[test]
fn head_cycles_are_refused() {
    let tally = run(0..80, &generate_head_cycle, Refusals::OfAnySlice);
    assert_eq!(
        tally,
        Tally {
            refused: 80,
            ..Tally::default()
        }
    );
}

/// A type of a group tied to its own expansion (`generate_expansion`),
/// which binds the variable of its stub. Today's checker is no judge. OCaml
/// was asked once, 1,500 programs: it refuses the 898 refused here (and
/// overflows its stack on 4 of them), 769 for an unbound variable, 69 for a
/// cycle and 27 because an argument does not satisfy a constraint; it accepts
/// the other 602, and 306 of those compared in print are the same type.
#[test]
fn a_type_tied_to_its_own_expansion() {
    let mut side = NewSide::new();
    let (mut accepted, mut refused) = (0, 0);
    for seed in 0..1500 {
        match side.judge(&source(&generate_expansion(seed))) {
            Verdict::Accepted(_) => accepted += 1,
            Verdict::Rejected => refused += 1,
            Verdict::Declined(reason) => panic!("seed {seed}: {reason:?}"),
        }
    }
    assert_eq!((accepted, refused), (602, 898));
}

/// Every unit ends, also when abbreviations come back to themselves while
/// aliases are unified with them (`expand::Checker::expand_long`). OCaml
/// overflows its stack on the first program and on some of the seeds;
/// today's checker refuses the first at once. OCaml's verdicts on units of
/// this kind are in [`TANGLED`]. A body of the expansion loops without the cycle test
/// does not end on the first program.
#[test]
fn expansions_that_come_back_end() {
    let mut side = NewSide::new();
    for text in [
        "type rec b = c and c = b and a = (b as 'x, c as 'x)\n",
        "type rec b<'p> = c<'p> and c<'p> = b<'p> and a<'p> = (b<'p> as 'x, c<'p> as 'x)\n",
    ] {
        assert_eq!(side.judge(text), Verdict::Rejected, "{text}");
    }
    let (mut accepted, mut declined) = (0, 0);
    for seed in 0..5000 {
        match side.judge(&source(&generate_wild(seed))) {
            Verdict::Accepted(_) => accepted += 1,
            Verdict::Rejected => {}
            // Parts without end: today's checker answers (10.21, decision 74).
            Verdict::Declined(Declined::ExpansionLimit) => {
                assert_eq!(
                    old_judge(&source(&generate_wild(seed))),
                    Verdict::Rejected,
                    "seed {seed}"
                );
                declined += 1;
            }
            Verdict::Declined(reason) => panic!("seed {seed}: {reason:?}"),
        }
    }
    assert!(declined < 50, "{declined}");
    assert!((1000..4000).contains(&accepted), "{accepted}");
}

// ---------------------------------------------------------------------------
// Fixed programs with OCaml's answers.
// ---------------------------------------------------------------------------

/// What OCaml answers for a program.
enum Ocaml {
    /// Accepted; per declaration `parameters | manifest` as [`NewSide`]
    /// prints them, read off OCaml's printed declarations.
    Accepts(&'static [&'static str]),
    /// Refused in a step this slice builds.
    Refuses,
}
use Ocaml::{Accepts, Refuses};

const PROGRAMS: &[(&str, Ocaml)] = &[
    // Parameters (typetexp.ml:233-264). "A type parameter occurs several
    // times"; `_` twice is two parameters; `'_a` is not allowed; a name
    // that is no identifier is dropped (224-231).
    ("type t<'a, 'a> = int", Refuses),
    ("type t<_, _> = int", Accepts(&["'0:_, '1:_ | &0(int)"])),
    ("type t<'_a> = int", Refuses),
    (
        "type t<'\\\"1a\"> = array<'\\\"1a\">",
        Accepts(&["'0 | &0(array<'0>)"]),
    ),
    // The fixed policy: "Unbound type parameter".
    ("type t<'a> = 'b", Refuses),
    ("type t<'a> = _", Refuses),
    // A parameter an alias binds.
    ("type t<'a> = int as 'a", Accepts(&["&0(int) | @0"])),
    ("type t<'a, 'b> = ('a, 'b) as 'a", Refuses),
    // The second loop of `globalize_used_variables` goes from the last
    // name to the first (typetexp.ml:727-733), so of parameters that become
    // one variable the first name in the order of their bytes stays:
    // `type t<'a, 'b> = ('a, 'a, 'a) constraint 'b = 'a`.
    (
        "type t<'b, 'a> = (('a as 'b), 'b, 'a)",
        Accepts(&["'0:a, '0:a | &0(tuple('0:a, '0:a, '0:a))"]),
    ),
    (
        "type t<'z, 'a, 'm> = (('z as 'm), ('a as 'm))",
        Accepts(&["'0:a, '0:a, '0:a | &0(tuple('0:a, '0:a))"]),
    ),
    // Its use: `t1<int, int>` is one type at both parameters.
    (
        "type t<'a, 'b> = ('a as 'b)\ntype u<'c> = t<'c, array<'c>>",
        Refuses,
    ),
    // A group that is not recursive finds none of its own names.
    ("type t = t", Refuses),
    ("type t = int\ntype t2 = t and u = t2", Refuses),
    // `Recursive_abbrev` of `cyclic_abbrev` (typedecl.ml:773-778).
    ("type rec t = t", Refuses),
    ("type id<'a> = 'a\ntype rec t = id<t>", Refuses),
    // The same through a member of the group is `check_well_founded`'s.
    ("type rec t = id<t> and id<'a> = 'a", Refuses),
    ("type rec t0 = t1 and t1 = t0", Refuses),
    ("type rec t<'a> = array<t<'a>>", Refuses),
    // The arity of a member of the group, translated or not.
    ("type rec a = b<int, string> and b<'x> = 'x", Refuses),
    // A use of a stub: distinct parameters, its variable inside.
    (
        "type rec a<'x> = b<'x, int> and b<'x, 'y> = ('x, 'y) and c",
        Accepts(&[
            "'0:x | &0(b<'0:x, &1(int)>)",
            "'0:x, '1:y | &0(tuple('0:x, '1:y))",
            " | ",
        ]),
    ),
    (
        "type rec a<'p> = (b<'p> as 'x, array<'x>) and b<'q>",
        Accepts(&["'0:p | &0(tuple(&1(b<'0:p>), &2(array<@1>)))", "'0:q | "]),
    ),
    (
        "type ph<'a> = int\ntype t = ph<'b> as 'b",
        Accepts(&["'0:a | &0(int)", " | &0(ph<@0>)"]),
    ),
    // Step 10 (`update_type`): the variable of `b`'s stub was bound inside
    // the group and is unified with `b`. `Type_clash` when `b` is another
    // type ("expands to type b = string but is used here with type int").
    ("type rec a = (int as 'x, b as 'x) and b = string", Refuses),
    (
        "type rec a = array<(b as 'x, int as 'x)> and b = c and c = string",
        Refuses,
    ),
    ("type rec a = (a as 'x, int as 'x)", Refuses),
    (
        "type rec a = array<b> and b = (int as 'x, b as 'x)",
        Refuses,
    ),
    (
        "type rec a = (int as 'x, b as 'x) and b = int",
        Accepts(&[" | &0(tuple(&1(b), &2(b)))", " | &0(int)"]),
    ),
    // It unifies the declarations' own parameters: `a<'q> = (b<'q>,
    // b<'q>)`, `a<'q> = (b<'q>, b<int>)`, `a<'r, 'q> = (b<'r, 'q>, b<'q,
    // 'r>)`.
    (
        "type rec a<'p> = (list<'p> as 'x, b<'p> as 'x) and b<'q> = list<'q>",
        Accepts(&[
            "'0:q | &0(tuple(&1(b<'0:q>), &2(b<'0:q>)))",
            "'0:q | &0(list<'0:q>)",
        ]),
    ),
    (
        "type rec a<'p> = (list<'p> as 'x, b<int> as 'x) and b<'q> = list<'q>",
        Accepts(&[
            "'0:q | &0(tuple(&1(b<'0:q>), &2(b<&3(int)>)))",
            "'0:q | &0(list<'0:q>)",
        ]),
    ),
    (
        "type rec b<'q, 'r> = ('q, 'r) and a<'p, 's> = (b<'p, 's> as 'x, ('s, 'p) as 'x)",
        Accepts(&[
            "'0:q, '1:r | &0(tuple('0:q, '1:r))",
            "'0:r, '1:q | &0(tuple(&1(b<'0:r, '1:q>), &2(b<'1:q, '0:r>)))",
        ]),
    ),
    // `b` gets `constraint 'a = int` without having one written, and a
    // later group's `b<string>` is refused where it stands.
    (
        "type rec b<'q> = array<'q> and a<'p> = (b<int> as 'x, array<int> as 'x)",
        Accepts(&[
            "&0(int) | &1(array<@0>)",
            "'0:p | &0(tuple(&1(b<&2(int)>), &3(b<&4(int)>)))",
        ]),
    ),
    (
        "type rec b<'q> = array<'q> and a<'p> = (b<int> as 'x, array<int> as 'x)\ntype c = b<string>",
        Refuses,
    ),
    // `b<string>` inside the group: "Constraints are not satisfied in this
    // type". "A type variable is unbound".
    (
        "type rec b<'q> = array<'q> and a<'p> = (b<int> as 'x, array<int> as 'x) and c = b<string>",
        Refuses,
    ),
    (
        "type rec a<'p> = (b<'p, int> as 'x, array<'p> as 'x) and b<'q, 'r> = array<'q>",
        Refuses,
    ),
    // Through an abbreviation of an abbreviation: `a = (b, c)`, `a =
    // array<(b, b)>`, `c = (a, a)`.
    (
        "type rec b = c and a = (b as 'x, c as 'x) and c = int",
        Accepts(&[" | &0(c)", " | &0(tuple(&1(b), &2(c)))", " | &0(int)"]),
    ),
    (
        "type rec a = array<(b as 'x, int as 'x)> and b = c and c = int",
        Accepts(&[
            " | &0(array<&1(tuple(&2(b), &3(b)))>)",
            " | &0(c)",
            " | &0(int)",
        ]),
    ),
    (
        "type rec a = b and b = array<int> and c = (a as 'x, array<int> as 'x)",
        Accepts(&[
            " | &0(b)",
            " | &0(array<&1(int)>)",
            " | &0(tuple(&1(a), &2(a)))",
        ]),
    ),
    // An unfinished cycle under an alias.
    (
        "type rec a = (b as 'x, c as 'x) and b = c and c = b",
        Refuses,
    ),
    ("type rec a = (b as 'x) and b = a", Refuses),
    (
        "type rec a<'p> = array<('p as 'x, b<'p> as 'x)> and b<'q> = 'q",
        Refuses,
    ),
    // A constructor that is its own argument (`'p0` is bound to `t1<'p0>`,
    // whose expansion is the variable of a stub): "The type variable 'b
    // occurs inside ..", found by `occur_rec` only because it expands a
    // constructor it meets again (ctype.ml:1393-1402). `t0 = t3<t0>` and
    // `t1 = t0<t2<t1>>` need the variable `subst` memorizes (1118-1129).
    (
        "type rec t0<'p0> = (t1<'p0> as 'x, (('p0 as 'x), int) as 'x) and t1<'a> = 'a",
        Refuses,
    ),
    (
        "type rec t0<'p0> = (t1<list<'p0>> as 'x, (int, ('p0 as 'x)) as 'x) and t1<'a> = 'a",
        Refuses,
    ),
    (
        "type rec t0<'p0, 'p1> = (t1<list<'p0>> as 'x, ((int) => 'p0, ('p0 as 'x)) as 'x) and t1<'p0> = 'p0",
        Refuses,
    ),
    (
        "type rec t0<'p0> = (t0<('p0 as 'x)> as 'x, 'p0 as 'x) and t1 = t0<t2<t1>> and t2<'p0> = ((t1 as 'p0) as 'x, t0<t2<'p0>> as 'x)",
        Refuses,
    ),
    (
        "type t0 = array<array<string>>\ntype rec t1<'p0, 'p1> = 'p0 and t2<'p0> = (array<t1<int, 'p0>> as 'x, t1<('p0 as 'x), t1<int, 'p0>> as 'x)",
        Refuses,
    ),
    (
        "type t0 = list<int>\ntype rec t1<'p0, 'p1> = (list<t2<int, 'p1>> as 'x, (t3<'p1, 'p0> as 'p1) as 'x) and t2<'p0, 'p1> and t3<'p0, 'p1> = 'p0",
        Refuses,
    ),
    (
        "type t0<'p0> = (array<(int, 'p0)>, array<('p0, int)>)\ntype rec t1<'p0> = (t2<t2<'p0>> as 'x, (('p0 as 'x), t2<'p0>) as 'x) and t2<'p0> = 'p0",
        Refuses,
    ),
    (
        "type rec t0 = t3<t0> and t1 = ((t2<int, int> as 'x) as 'x, t0 as 'x) and t2<'p0, 'p1> = t0 and t3<'p0> = ((t2<int, 'p0> as 'x) as 'x, 'p0 as 'x)",
        Refuses,
    ),
    (
        "type rec t0<'p0, 'p1> = 'p1 and t1<'p0> = (t0<'p0, list<'p0>> as 'x, 'p0 as 'x) and t2<'p0> = (t0<('p0, 'p0), ('p0 as 'x)> as 'x, list<t0<int, 'p0>> as 'x)",
        Refuses,
    ),
    (
        "type t0<'p0, 'p1> = int\ntype t1<'p0> = (t0<t0<'p0, 'p0>, (string, 'p0)> as 'x, int as 'x)\ntype rec t2<'p0> = (t3<('p0 as 'x)> as 'x, ('x, array<string>) as 'x) and t3<'p0> = 'p0",
        Refuses,
    ),
    (
        "type rec t0<'p0, 'p1> = (t3<('p0 as 'x), 'x> as 'x, array<t3<'p0, 'p0>> as 'x) and t1<'p0, 'p1> = (t0<('p1, 'p0), t3<'p1, int>> as 'x, t0<t0<'p1, 'p1>, array<'p0>> as 'x) and t2<'p0, 'p1> = list<list<array<'p1>>> and t3<'p0, 'p1> = 'p0",
        Refuses,
    ),
    (
        "type rec t0<'p0, 'p1> = ((t2<'p0> as 'x) as 'x, t2<int> as 'x) and t1<'p0> = (t2<('p0 as 'x)> as 'x, ((string, 'p0)) => t3<'p0> as 'x) and t2<'p0> = 'p0 and t3<'p0> = (string) => (t2<'p0>) => t2<int> and t4<'p0, 'p1> = t2<t2<list<int>>>",
        Refuses,
    ),
    (
        "type rec t0<'p0, 'p1> = (t2<t1, list<'p0>> as 'y) and t1 = t2<(t2<string, string>, (string as 'y)), list<list<int>>> and t2<'p0, 'p1> = 'p1 and t3<'p0, 'p1> = (t2<t2<'p0, string>, ('p1, string)> as 'x, (('p0 as 'x)) => t0<'p0, 'p1> as 'x)",
        Refuses,
    ),
    // The same found when a variable is bound: `t1`'s variable is bound to
    // `list<'q>`, and `'q` to a type that has the cycle and not `'q`; to a
    // structure, and to a constructor, for which `deep_occur` is asked
    // first (ctype.ml:2240).
    (
        "type rec t0<'p, 'q> = (t1<'p> as 'x, 'p as 'x, t1<'p> as 'y, list<'q> as 'y, ('p, int) as 'q) and t1<'a> = 'a",
        Refuses,
    ),
    (
        "type rec t0<'p, 'q> = (t1<'p> as 'x, 'p as 'x, t1<int> as 'y, list<'q> as 'y, array<'p> as 'q) and t1<'a> = list<'a>",
        Refuses,
    ),
    (
        "type rec t0<'p, 'q> = (t1<'p> as 'x, 'p as 'x, t1<int> as 'y, list<'q> as 'y, ('p, int)) and t1<'a> = list<'a>",
        Refuses,
    ),
    // The same cycle outside a recursive group, through an expansion that
    // drops the argument, is a type; no expansion has a node of its own
    // there, so the walk over the arguments decides alone.
    (
        "type t1<'a> = int\ntype t0<'p0> = (t1<'p0> as 'x, 'p0 as 'x)",
        Accepts(&["'0:a | &0(int)", "&0(t1<@0>) | &1(tuple(@0, @0))"]),
    ),
    (
        "type t1<'a, 'b> = int\ntype t0<'p0, 'q> = (t1<'p0, 'q> as 'x, 'p0 as 'x, ('p0, int) as 'q)",
        Accepts(&[
            "'0:a, '1:b | &0(int)",
            "&0(t1<@0, &1(tuple(@0, &2(int)))>), @1 | &3(tuple(@0, @0, @1))",
        ]),
    ),
    (
        "type t1<'a, 'b> = array<'b>\ntype t0<'p0, 'q> = (t1<'p0, 'q> as 'x, 'p0 as 'x, ('p0, int) as 'q)",
        Refuses,
    ),
    // In a recursive group it is refused all the same: "The definition of
    // t0 contains a cycle: (t1<'a> as 'a)".
    (
        "type rec t0<'p0> = (t1<'p0> as 'x, 'p0 as 'x) and t1<'a> = int",
        Refuses,
    ),
    (
        "type rec t0<'p0> = (t1<'p0> as 'x, 'p0 as 'x) and t1<'a> = array<'a>",
        Refuses,
    ),
];

/// Units that have both a cycle and an alias, which today's checker does
/// not judge (it overflows its stack on some), with OCaml's verdicts:
/// whether it refuses in a step up to 11, what it says, and the units. The
/// shortest of each kind among 12,000 units of the review of this slice and
/// the seeds of [`generate_wild`]; OCaml was the compiler of this
/// repository's `compiler/`, stopped after step 11, and the released one
/// for what comes later.
const TANGLED: &[(bool, &str, &[&str])] = &[
    (
        true,
        "This alias is bound to type .. but is used as an instance of type ..",
        &[
            "type rec t0 = (t0 as 'x, t1<(int as 'x)> as 'x) and t1<'p0>",
            "type rec t0 = (t0, t1) and t1 = (int as 'x, list<int> as 'x)",
            "type t0\ntype rec t1<'p0> = (array<t1<'p0>> as 'x, int as 'x)",
            "type t0<'p0> = int\ntype rec t1 = (array<t1> as 'x, int as 'x)",
        ],
    ),
    (
        true,
        "the same, and the type variable occurs inside",
        &[
            "type rec t0 = t1<t0> and t1<'p0> = (list<('p0 as 'x)> as 'x, t0 as 'x)",
            "type t0<'p0> = (list<array<'p0>> as 'x, 'p0 as 'x)\ntype rec t1 = t1",
            "type t0<'p0, 'p1> = (list<('p0 as 'x)> as 'x)\ntype rec t1 = (t1 as 'x)",
        ],
    ),
    (
        true,
        "This type .. should be an instance of type ..",
        &[
            "type t0<'p0> = ('p0 as 'x, list<list<string>> as 'x)\ntype rec t1<'p0> = t1<t0<t0<int>>> and t2<'p0> = (array<t1<string>> as 'x)",
            "type t0<'p0> = (string as 'x, 'p0 as 'x)\ntype t1 = (t0<(string, string)> as 'x, (int) => t0<int> as 'x)\ntype rec t2 = (t2 as 'x)",
        ],
    ),
    (
        true,
        "the same, and the type variable occurs inside",
        &[
            "type t0<'p0, 'p1> = ((list<'p1> as 'x) as 'x, list<array<'p0>> as 'x)\ntype rec t1<'p0> and t2<'p0> = (t4<t2<int>, t0<'p0, 'p0>> as 'x, t3<list<string>, t3<'p0, string>> as 'x) and t3<'p0, 'p1> and t4<'p0, 'p1> = (t0<list<'p1>, t2<'p1>> as 'x, 'p0 as 'x)",
        ],
    ),
    (
        true,
        "The type abbreviation .. is cyclic (`cyclic_abbrev`)",
        &[
            "type rec t0 = (t0 as 'x0)",
            "type t0\ntype rec t1 = (t1 as 'y)",
        ],
    ),
    (
        true,
        "Unbound type parameter",
        &[
            "type rec t0<'p0> = 'x0 and t1<'p0> = (option<t1<int>> as 'x0)",
            "type rec t0 = array<int> and t1<'p0> = t1<('p0 as 'y)>",
            "type t0<'p0> = ('x as 'x)\ntype rec t1 = (t1 as 'x, t1 as 'x)",
        ],
    ),
    (
        true,
        "This type constructor expands to type .. but is used here with type .. (step 10)",
        &[
            "type rec t0 = t1 and t1 = (t1 as 'x, int as 'x)",
            "type rec t0 = (int as 'x, t0 as 'x) and t1 = t0",
            "type rec t0 = (int as 'x, t0 as 'x) and t1<'p0>",
        ],
    ),
    (
        true,
        "the same, and the type variable occurs inside",
        &[
            "type rec t0 = list<t0> and t1<'p0> and t2<'p0> = (t0 as 'x, t2<t1<'p0>> as 'x)",
            "type rec t0<'p0> = ((t0<'p0> as 'p0) as 'x, int as 'x) and t1 = int and t2 = string",
            "type rec t0 = string and t1<'p0, 'p1> = (t0 as 'x, t1<('p0, 'p0), ('p1, 'p0)> as 'x)",
        ],
    ),
    (
        true,
        "a stack overflow",
        &["type rec t0 = t2 and t1 = (t1 as 'x, t2 as 'x) and t2 = t0"],
    ),
    (
        false,
        "accepted",
        &[
            "type rec t0<'p0> = (t0<(bool as 'p0)> as 'p0)",
            "type t0<'p0> = array<list<array<string>>>\ntype rec t1 = t0<((string as 'x), t1)>",
            "type t0<'p0, 'p1> = (int as 'x, int as 'x)\ntype t1<'p0, 'p1> = 'p0\ntype rec t2 = t0<int, (t2 as 'x)>",
            "type t0<'p0, 'p1> = int\ntype t1<'p0> = list<int>\ntype rec t2<'p0> = t0<t0<t2<'p0>, (string as 'p0)>, int>",
            "type t0<'p0> = array<list<(int as 'x)>>\ntype t1<'p0> = t0<t0<t0<'p0>>>\ntype rec t2 = (t1<int> as 'x, t1<t2> as 'x)",
        ],
    ),
    (
        true,
        "The type abbreviation .. is cyclic, The definition of .. contains a cycle (R5a-6)",
        &[
            "type t0<'p0>\ntype rec t1 = (t0<t1> as 'x)",
            "type rec t0 = (list<t1> as 'x) and t1 = t0",
            "type rec t0 = (t1 as 'x, t1 as 'x) and t1 = t0",
            "type rec t0 = ((t1<int> as 'x) as 'y) and t1<'p0> = t0",
            "type rec t0<'p0> = (t2<t1<'p0, 'p0>> as 'x, t0<t2<'p0>> as 'x) and t1<'p0, 'p1> = t0<t0<list<int>>> and t2<'p0> = 'p0",
            "type rec t0<'p0> = t1<t0<t2<'p0>>> and t1<'p0> = t2<t2<t1<'p0>>> and t2<'p0> = (t2<t2<string>> as 'x, t1<list<'p0>> as 'x)",
        ],
    ),
];

/// The new checker refuses a unit of [`TANGLED`] when OCaml refuses it in a
/// step of this slice, and accepts it when OCaml accepts it or refuses it
/// later; in both modes of the kernel.
#[test]
fn units_with_a_cycle_and_an_alias_have_ocamls_verdicts() {
    for mode in [Mode::Success, Mode::Explain] {
        let mut worker = NewSide::new();
        worker.c.g.mode = mode;
        for (refused, says, units) in TANGLED {
            for text in *units {
                let verdict = worker.judge(text);
                let agrees = match verdict {
                    Verdict::Rejected => *refused,
                    Verdict::Accepted(_) => !*refused,
                    // Parts without end: today's checker answers (10.21,
                    // decision 74).
                    Verdict::Declined(Declined::ExpansionLimit) => {
                        *refused && old_judge(text) == Verdict::Rejected
                    }
                    Verdict::Declined(_) => false,
                };
                assert!(agrees, "{mode:?} {text}\nOCaml: {says}\nnew: {verdict:?}");
            }
        }
    }
}

/// Every program of [`PROGRAMS`] gets OCaml's answer from the new checker,
/// alone on a new worker and in turn on one worker, and from a worker that
/// explains; today's checker is asked too and gives the same.
///
/// Wrong bodies seen to fail here: the second loop of `globalize` in
/// forward order (the two programs of three uses); `close_stubs` that
/// unifies the stub's variable with the manifest instead of the type; no
/// `close_stubs`; `make_params` without the test of a repeated name.
#[test]
fn fixed_programs_have_ocamls_answers() {
    let mut worker = NewSide::new();
    let mut explaining = NewSide::new();
    explaining.c.g.mode = Mode::Explain;
    for (text, ocaml) in PROGRAMS {
        let new = worker.judge(text);
        assert_eq!(new, NewSide::new().judge(text), "{text}");
        assert_eq!(new, explaining.judge(text), "{text}");
        let old = old_judge(text);
        match (ocaml, &new) {
            (Accepts(lines), Verdict::Accepted(signature)) => {
                let printed: Vec<String> = signature
                    .split("type ")
                    .skip(1)
                    .map(|item| {
                        let params = item
                            .split("params [")
                            .nth(1)
                            .unwrap()
                            .split("] arity")
                            .next()
                            .unwrap();
                        let manifest = item
                            .split("  manifest ")
                            .nth(1)
                            .map_or("", |rest| rest.lines().next().unwrap());
                        format!("{params} | {manifest}")
                    })
                    .collect();
                assert_eq!(printed, *lines, "{text}");
                assert_eq!(
                    agree(STAGE, Refusals::OfTheSlice, &old, &new),
                    Agreement::Same,
                    "{text}"
                );
            }
            (Refuses, Verdict::Rejected) => {
                assert_eq!(old, Verdict::Rejected, "{text}");
            }
            (_, new) => panic!("{text}: {new:?}"),
        }
    }
}

// ---------------------------------------------------------------------------
// The predefined types.
// ---------------------------------------------------------------------------

/// Every predefined type has the arity, the kind, the manifest, the
/// variance and the immediacy of today's initial environment, in the table
/// and in the rows an expansion and the later checks read; an abbreviation
/// of `char` expands to `int` (compiler/ml/predef.ml:443-445).
#[test]
fn predefined_types_agree_with_todays_checker() {
    let ctx = crate::types::context::TypeContext::new(std::sync::Arc::new(
        crate::context::IdGenerator::new(),
    ));
    let env = crate::types::initial_env(&ctx);
    let mut side = NewSide::new();
    for (index, declared) in PREDEFINED.iter().enumerate() {
        let name = declared.name;
        let old = env.find_type(name).expect(name);
        let index = index as u32;
        let info = side.c.types.info(index);
        assert_eq!(usize::from(info.arity), old.type_params.len(), "{name}");
        assert_eq!(
            declared.datatype,
            !matches!(old.type_kind, crate::types::decl::TypeKind::TypeAbstract),
            "{name}"
        );
        assert_eq!(
            info.flags & super::expand::DATATYPE != 0,
            declared.datatype,
            "{name}"
        );
        assert_eq!(declared.immediate, old.type_immediate, "{name}");
        assert_eq!(
            info.reserved & super::expand::IMMEDIATE_TYPE != 0,
            declared.immediate,
            "{name}"
        );
        let variance: Vec<u8> = old
            .type_variance
            .iter()
            .map(|variance| variance.bits())
            .collect();
        assert_eq!(declared.variance, variance, "{name}");
        for (at, variance) in old.type_variance.iter().enumerate() {
            let at = at as u32;
            assert_eq!(
                side.c.types.upper(index, at),
                Some(variance.get_upper()),
                "{name}"
            );
            assert_eq!(
                side.c.types.injective(index, at),
                variance.bits() & 8 != 0,
                "{name}"
            );
        }
        assert_eq!(
            declared.manifest.is_some(),
            old.type_manifest.is_some(),
            "{name}"
        );
        assert_eq!(
            info.flags & ABBREV != 0,
            declared.manifest.is_some(),
            "{name}"
        );
        if let Some(manifest) = old.type_manifest {
            let crate::types::TypeDesc::Tconstr { path, .. } =
                ctx.get_desc(ctx.repr(manifest)).into_desc()
            else {
                panic!("{name}: a constructor")
            };
            assert_eq!(declared.manifest, Some(path.last()), "{name}");
        }
    }
    let (char, int) = (1, 0);
    assert_eq!((PREDEFINED[1].name, PREDEFINED[0].name), ("char", "int"));
    let b = side.c.g.lists.len() as u32;
    side.c.g.lists.push(Ty(NONE));
    let node = side.c.g.push(Node {
        head: CONSTR,
        level: 1,
        a: char,
        b,
    });
    let head = side.c.expand_head(node, ExpandMode::Safe).unwrap();
    assert_eq!(side.c.g.nodes[head.0 as usize].a, int);
}

// ---------------------------------------------------------------------------
// The rows of a group being translated, and the usage of its types.
// ---------------------------------------------------------------------------

/// Parse a unit of one group and hand it to `body` with its arena.
pub(super) fn with_group<R>(
    text: &str,
    body: impl FnOnce(&crate::parse_arena::ParseArena, &[crate::parser::ast::TypeDeclaration]) -> R,
) -> R {
    let mut parser = Parser::new("Case.res", text);
    let structure = module::parse_structure(&mut parser);
    let arena = parser.into_arena();
    let StructureItemDesc::Pstr_type(types) = &structure[0].pstr_desc else {
        panic!("a type declaration")
    };
    body(&arena, &types.1)
}

/// `Decls::enter` of a recursive group (compiler/ml/typedecl.ml:67-103):
/// every row has `PLAIN_PARAMS`, so a use inside the group does not decline
/// (CHECKER_REWRITE 10.11, item 2); a declaration with a manifest is an
/// abbreviation whose expansion is its stub's variable, the same node at
/// every use whatever the arguments; one without is abstract. A group that
/// is not recursive binds no name yet.
#[test]
fn a_stub_expands_to_its_variable() {
    let mut side = NewSide::new();
    side.scopes.enter();
    with_group(
        "type rec a<'p, 'q> = array<b> and b and c = int",
        |arena, group| {
            let (decls, mut annot) = side.parts(arena);
            decls.enter(&mut annot, true, group).unwrap();
            assert!(annot.c.types.open_group);
            assert_eq!(annot.c.g.level, 2);
            let first = decls.group;
            assert_eq!((first, decls.group_len), (PREDEFINED.len() as u32, 3));
            for (at, manifest) in [(0, true), (1, false), (2, true)] {
                let info = annot.c.types.info(first + at);
                assert_eq!(info.reserved, PLAIN_PARAMS, "{at}");
                assert_eq!(info.flags & ABBREV != 0, manifest, "{at}");
                assert_eq!(decls.row_of(first + at).flags & STUB, STUB, "{at}");
                assert_eq!(decls.stubs[at as usize].0 != NONE, manifest, "{at}");
            }
            for arguments in [[0, 14], [14, 0]] {
                let arguments = arguments.map(|type_index| {
                    let b = annot.c.g.lists.len() as u32;
                    annot.c.g.lists.push(Ty(NONE));
                    annot.c.g.push(Node {
                        head: CONSTR,
                        level: 2,
                        a: type_index,
                        b,
                    })
                });
                let b = annot.c.g.lists.len() as u32;
                annot
                    .c
                    .g
                    .lists
                    .extend([Ty(NONE), arguments[0], arguments[1]]);
                let node = annot.c.g.push(Node {
                    head: CONSTR | 2 << 8,
                    level: 2,
                    a: first,
                    b,
                });
                assert_eq!(
                    annot.c.expand_once(node, ExpandMode::Unif),
                    Ok(decls.stubs[0])
                );
            }
            assert_eq!(annot.c.g.nodes[decls.stubs[0].0 as usize].tag(), VAR);
        },
    );
    let mut side = NewSide::new();
    side.scopes.enter();
    with_group("type a = int and b = string", |arena, group| {
        let (decls, mut annot) = side.parts(arena);
        let bound = annot.scopes.log.len();
        decls.enter(&mut annot, false, group).unwrap();
        assert!(!annot.c.types.open_group);
        assert_eq!(annot.scopes.log.len(), bound);
        assert!(decls.stubs.is_empty() && annot.scopes.armed.is_empty());
    });
}

/// Warning 34 of the types of a unit (compiler/ml/typedecl.ml:1528-1548,
/// compiler/ml/env.ml:1774-1788): the declarations, and OCaml's reports in
/// its order.
const USAGE: [(&str, &[&str]); 12] = [
    // All unused: every member.
    (
        "type rec a = array<b> and b = array<c> and c",
        &["a", "b", "c"],
    ),
    // Used only by itself.
    ("type rec a = {x: array<a>}", &["a"]),
    (
        "type rec a = {x: array<b>} and b = {y: array<a>}",
        &["a", "b"],
    ),
    // Used from outside: the type and what its declaration names.
    (
        "type rec a = array<b> and b = array<c> and c\ntype _u = a",
        &[],
    ),
    (
        "type rec a = array<b> and b = array<c> and c\ntype _u = b",
        &["a"],
    ),
    ("type rec a = array<b> and b\ntype u = b", &["a", "u"]),
    // A cycle marked from outside ends.
    (
        "type rec a = {x: array<c>} and b = {y: array<a>} and c = {z: array<b>}\ntype _u = b",
        &[],
    ),
    // `_u` inside the group is no use from outside, and never reported.
    ("type rec a = array<b> and b and _u = a", &["a", "b"]),
    // A later group that is itself unused still uses.
    (
        "type rec a = array<b> and b = array<c> and c\ntype a2 = a and d = int",
        &["d", "a2"],
    ),
    // Not recursive: the later declaration is reported first.
    ("type a = int and b = string", &["b", "a"]),
    ("type z = int\ntype rec a = array<z>", &["a"]),
    // Two uses from outside, two uses of one type inside.
    ("type rec a = (b, b) and b\ntype _u = a\ntype _v = a", &[]),
];

#[test]
fn unused_types_are_reported_as_ocaml_does() {
    let mut side = NewSide::new();
    for (text, expected) in USAGE {
        // Not by `Worker::walk`, which marks what the unit exports.
        let (arena, structure) = parsed(text);
        side.scopes.enter();
        for item in &structure {
            let StructureItemDesc::Pstr_type(types) = &item.pstr_desc else {
                unreachable!("{text}");
            };
            let (decls, mut annot) = side.parts(&arena);
            let recursive = types.0 == RecFlag::Recursive;
            decls
                .check_group(&mut annot, recursive, &types.1)
                .expect(text);
        }
        side.scopes.finish();
        let reported: Vec<&str> = side
            .scopes
            .warnings
            .iter()
            .map(|warning| {
                assert_eq!(warning.kind, WarningKind::Unused);
                side.scopes
                    .names
                    .text(Key(side.scopes.binders.key[warning.a as usize]).name())
            })
            .collect();
        assert_eq!(reported, expected, "{text}");
        side.reset();
        // Today's checker, in a module whose types nothing exports.
        let source = format!(
            "module M: {{\n  let x: int\n}} = {{\n{}\nlet x = 1\n}}\n",
            text
        );
        let old = old_checker(&Program {
            deps: &[],
            source: Box::leak(source.into_boxed_str()),
            lines: &[],
            warnings: &[],
        });
        let old: Vec<&str> = old
            .warnings
            .split("unused type ")
            .skip(1)
            .map(|rest| rest.split('.').next().unwrap())
            .collect();
        assert_eq!(old, expected, "{text}");
    }
}

// ---------------------------------------------------------------------------
// The reset.
// ---------------------------------------------------------------------------

/// Everything a worker holds that the check of a unit can read or gives:
/// names as text, since a worker keeps the names of the units before.
pub(super) fn state(side: &NewSide) -> Vec<String> {
    let name = |name: u32| match name {
        NONE => "-",
        name => side.scopes.names.text(Name(name)),
    };
    let c = &side.c;
    let nodes = c.g.nodes.iter().map(|node| match node.tag() {
        VAR => format!("{} {} {}", node.level, name(node.a), node.b),
        _ => format!("{node:?}"),
    });
    let nodes: Vec<String> = nodes.collect();
    let templates = c.g.template_nodes.iter().map(|node| match node.tag() {
        VAR => format!("{} {}", name(node.level), node.b),
        _ => format!("{node:?}"),
    });
    let templates: Vec<String> = templates.collect();
    vec![
        nodes.join(";"),
        templates.join(";"),
        format!(
            "{:?} {:?} {:?}",
            c.g.lists, c.g.template_lists, c.g.template_pools
        ),
        format!(
            "{} {} {}",
            c.g.level,
            c.g.trail.len(),
            c.g.speculation_depth
        ),
        format!(
            "{:?} {:?} {:?} {}",
            c.types.rows, c.types.manifests, c.types.roots, c.types.open_group
        ),
        format!(
            "{:?} {:?} {:?} {:?}",
            c.types.variances, c.types.occurs, c.types.injective_bits, c.types.constrained_bits
        ),
        side.decls.properties.contents(),
        format!(
            "{} {} {}",
            c.memo.live,
            c.memo.memorized.len(),
            c.memo.chains.rows.len()
        ),
        format!("{} {} {}", c.unexplained_failure, c.depth, c.trace.len()),
        format!(
            "{:?}",
            side.decls
                .rows
                .iter()
                .map(|row| (row.kind, row.flags, row.params, row.manifest, row.loc))
                .collect::<Vec<_>>()
        ),
        format!("{:?} {:?}", side.decls.params, side.decls.prefix),
        format!("{:?}", side.decls.types),
        side.decls.checks.contents(),
        side.decls.constraints.contents(),
        format!("{:?} {:?}", side.decls.written, side.decls.error),
        side.decls
            .members
            .iter()
            .map(|row| {
                let name = side.scopes.names.text(row.name);
                format!("{name} {:?} {} {}", row.result, row.types, row.flags)
            })
            .collect(),
        side.decls
            .warnings
            .iter()
            .map(|row| {
                let name = side.scopes.names.text(row.name);
                format!("{name} {} {}", row.first, row.second)
            })
            .collect(),
        format!(
            "{} {} {}",
            side.scopes.binders.len(),
            side.scopes.log.len(),
            side.scopes.entered.len()
        ),
        format!(
            "{:?} {:?} {:?}",
            side.scopes.armed, side.scopes.warnings, side.scopes.group_uses
        ),
        format!(
            "{} {} {}",
            side.scopes.group, side.scopes.declaring, side.st.vars.global_level
        ),
        format!("{:?} {:?}", side.st.declared.of, side.st.declared.nodes),
        format!(
            "{:?}",
            (
                &side.st.frames,
                &side.st.values,
                side.st.rows.len(),
                side.st.vars.used.len()
            )
        ),
    ]
}

/// The first unit stops at each step of a group, or does not stop; the
/// worker is reset; and the second unit gives a worker in the state a new
/// worker is in after the same unit: the same signature, the same warnings,
/// the same nodes at the same places. In both modes of the kernel.
///
/// Wrong bodies seen to fail here: a reset that leaves the level, the
/// flag of an unexplained failure, the memos, `AnnotState::params_of` or
/// the use rows of a group; an error that leaves the group open for
/// `Scopes::mark_type`.
#[test]
fn a_unit_after_any_other_is_checked_as_by_a_new_worker() {
    use Declined::{ExtensionItem, PackageType, PolyType};
    let first: [(&str, Option<Stop>); 39] = [
        (
            "type rec a<'p> = array<b<'p>> and b<'p> = (int as 'x, 'x)\ntype c = b<int>",
            None,
        ),
        // `enter`, before a row is made, in a second group.
        (
            "type rec k<'a> = array<k2<'a>> and k2<'a>\ntype rec a = int and b = @as(\"b\") B",
            None,
        ),
        // Parameters of the second declaration.
        (
            "type rec a = b<int, int> and b<'p, 'p> = int",
            Some(Stop::Error),
        ),
        // The manifest: declined with a stub's variable bound, at the end of
        // a declaration and in the middle of one.
        (
            "type rec a = (b as 'x, int as 'x) and b = module(S)",
            Some(Stop::Declined(PackageType)),
        ),
        (
            "type rec a<'p> = (b<'p>, array<module(S)>) and b<'p> = 'p",
            Some(Stop::Declined(PackageType)),
        ),
        (
            "type rec a<'p> = (array<(int, list<missing>)>, 'p)",
            Some(Stop::Error),
        ),
        // A clash outside a speculation, of an alias and of an argument.
        ("type t = (int as 'x, string as 'x)", Some(Stop::Error)),
        (
            "type t<'a, 'b> = ('a as 'b)\ntype u = t<int, string>",
            Some(Stop::Error),
        ),
        // `globalize`: the fixed policy, with rows sorted.
        ("type t<'z> = ('z, 'q, 'b)", Some(Stop::Error)),
        // `cyclic_abbrev`, at once and after expansions that are memorized.
        ("type rec a = a", Some(Stop::Error)),
        (
            "type id<'a> = 'a\ntype id2<'a> = id<'a>\ntype rec a = id2<id<a>>",
            Some(Stop::Error),
        ),
        // `close_stubs`: a clash, and a chain that comes back.
        (
            "type rec a = (int as 'x, b as 'x) and b = string",
            Some(Stop::Error),
        ),
        (
            "type rec b = c and c = b and a = (b as 'x, c as 'x)",
            Some(Stop::Error),
        ),
        // Labels: a name met twice, in the second record of a group whose
        // first has it too; an error, and two declines, of a field after
        // others were translated, one of them inside an open binder.
        (
            "type rec a = {x: int, y: b} and b = {y: a, x: int, y: int}",
            Some(Stop::Error),
        ),
        (
            "type rec a<'p> = {x: 'p, mutable y: b<'p>} and b<'p> = {x: a<'p>, z: missing}",
            Some(Stop::Error),
        ),
        (
            "type rec a<'p> = {x: 'p, y: 'q. ('q, module(S)), z: b} and b = {x: int}",
            Some(Stop::Declined(PackageType)),
        ),
        (
            "type rec a = {x: (c as 'x, int as 'x)} and b = {x: int, y: 'q. ('q as 'y) => 'y} and c = int",
            Some(Stop::Declined(PolyType)),
        ),
        (
            "type rec k = {x: int} and l = {y: k, x: k}\ntype rec a = {x: int} and b = {x: int, @as(\"k\") y: a}",
            None,
        ),
        // Constructors: a name met twice, in the second variant of a group
        // whose first has it too; an error and two declines, of an argument
        // after others were translated; a clash of two arguments.
        (
            "type rec a = X(int) | Y(b) and b = Y(a) | X | Y",
            Some(Stop::Error),
        ),
        (
            "type rec a<'p> = X('p) | Y(b<'p>) and b<'p> = X(a<'p>, int) | Z(int, missing)",
            Some(Stop::Error),
        ),
        (
            "type rec a<'p> = X('p, b, module(S)) | Z and b = X(int)",
            Some(Stop::Declined(PackageType)),
        ),
        (
            "type rec k = X(int) and l = Y(k) | X\ntype rec a = X(int) and b = X | W(a, module(S))",
            Some(Stop::Declined(PackageType)),
        ),
        (
            "type rec a = X(b as 'x) | Y(string as 'x, 'x) and b = int",
            Some(Stop::Error),
        ),
        // After its labels: the manifest of a later declaration.
        (
            "type rec a = {x: int, y: b} and b = (int as 'x, string as 'x)",
            Some(Stop::Error),
        ),
        // The checks of an installed group: a cycle inside a declaration,
        // with types above it, and one in a dropped argument; one through
        // the group, met with declarations under way; a use with other
        // arguments, in the last declaration of a set; an unbound variable.
        (
            "type g<'a> = int\ntype rec a<'p> = (int, array<(a<'p>, 'p)>) and b = g<a<b>>",
            Some(Stop::Error),
        ),
        (
            "type g<'a> = int\ntype rec a<'p> = (int, g<(list<array<list<c>>>, 'p)>) and b = int and c = {x: a<b>}\ntype rec z = (g<array<w>>, z2) and w = list<w> and z2 = int",
            Some(Stop::Error),
        ),
        (
            "type rec a<'p> = (b<'p>, c) and b<'p> = (c, array<d<'p>>) and c = int and d<'p> = (c, a<'p>)",
            Some(Stop::Error),
        ),
        (
            "type g<'a> = int\ntype rec a<'p, 'q> = g<(b<'q, 'p>, d<'p>)> and b<'p, 'q> = (int, c<'p, 'q>) and c<'p, 'q> = g<(b<'p, 'q>, a<'p, 'q>)> and d<'p> = g<'p>",
            Some(Stop::Error),
        ),
        (
            "type rec c<'p> = array<'p> and a<'p> = (b<'p, int> as 'x, array<'p> as 'x) and b<'q, 'r> = array<'q>",
            Some(Stop::Error),
        ),
        // The properties of a checked group: a sign that is not satisfied,
        // of the second declaration, after others were written; a type that
        // is not immediate, of a group with one that is.
        (
            "type rec a<+'p> = {x: b<'p>} and b<+'q> = {mutable y: 'q, z: a<'q>}",
            Some(Stop::Error),
        ),
        (
            "type a = A | B\ntype rec b<-'p> = {x: array<b<'p>>} and c<+'p> = (b<'p>) => 'p",
            Some(Stop::Error),
        ),
        (
            "@immediate type a\ntype rec c = a\n@immediate and b = A | B(c)",
            Some(Stop::Error),
        ),
        // After installed groups, one with a parameter that is no variable.
        (
            "type c<'a> = int as 'a\ntype rec l<'p> = array<'p> and m = l<int>\ntype w = m\ntype rec z = z",
            Some(Stop::Error),
        ),
        // A constraint that clashes, after one that does not and the uses of
        // an earlier type; a use that is no instance, after uses that are;
        // a variable that is not deduced, after one that is; a parameter
        // whose parts need themselves; and a use with a universal variable
        // outside its binder.
        (
            "type e<'a> = 'b constraint 'a = array<'b>\ntype rec a<'p> = {x: e<'p>} constraint 'p = array<int> and b<'q> = int constraint 'q = array<'r> constraint 'q = int",
            Some(Stop::Error),
        ),
        (
            "type e<'a> = 'b constraint 'a = array<'b>\ntype rec a = {x: c<array<e<array<int>>>>, y: c<int>} and c<'p> = {z: 'p} constraint 'p = array<'q>",
            Some(Stop::Error),
        ),
        (
            "type rec a<'p> = {x: 'q} constraint 'p = array<'q> and b<'p> = {y: 'q} constraint 'p = d<'q> and d<'p> = int",
            Some(Stop::Error),
        ),
        (
            "type rec t<'a, 'b> = array<'b> constraint 'a = t<'x, int>\ntype rec z = z",
            Some(Stop::Error),
        ),
        (
            "type t0<'p> = A\ntype t1 = {m3: 'u. (t0<'u> as 'x), m1: 'x}",
            Some(Stop::Error),
        ),
        (
            "type c<'a> = int as 'a\n%%ext",
            Some(Stop::Declined(ExtensionItem)),
        ),
    ];
    let second = "type rec a<'p> = (list<'p> as 'x, b<'p> as 'x) and b<'q> = list<'q> and u = a<int>\n\
                  type s<'a, 'b> = ('b as 'a, u, char)\ntype v<'q> = s<'q, 'q> and w<_, 'z> = array<'z>\n\
                  type rec g<'p> = array<h<'p>> and h<'p> = {f: (g<int>) => 'p}\ntype y = h<string>\n\
                  type rec i<'p> = {x: 'p, y: j<int>, mutable z: 'q. 'q => 'p} and j<'p> = {y: i<'p>, w: (int as 'p)}\n\
                  type rec k<'p> = A('p, l) | B | C(array<l> as 'x, 'x) and l = B(k<int>) | D\n";
    for mode in [Mode::Success, Mode::Explain] {
        let fresh = |side: &mut NewSide| {
            let signature = side.check(second).unwrap();
            (signature, state(side))
        };
        let mut new = NewSide::new();
        new.c.g.mode = mode;
        let start = state(&new);
        let expected = fresh(&mut new);
        assert!(expected.0.contains("type y TrecNot"));
        assert!(!new.scopes.warnings.is_empty());
        let mut worker = NewSide::new();
        worker.c.g.mode = mode;
        let mut unexplained = 0;
        for (text, stop) in &first {
            assert_eq!(worker.check(text).err(), *stop, "{text}");
            // A group gives the level back and is closed on every way out.
            assert_eq!(worker.c.g.level, 1, "{text}");
            assert!(!worker.c.types.open_group, "{text}");
            assert_eq!(
                (worker.scopes.group, worker.scopes.declaring),
                (NONE, NONE),
                "{text}"
            );
            unexplained += u32::from(worker.c.unexplained_failure);
            // An item of a later slice may stop with its level raised.
            worker.c.g.begin_def();
            worker.c.types.open_group = true;
            worker.reset();
            assert_eq!(state(&worker), start, "{text}");
            let found = fresh(&mut worker);
            assert_eq!(found.0, expected.0, "{text}");
            for (found, expected) in found.1.iter().zip(&expected.1) {
                assert_eq!(found, expected, "{text}");
            }
            worker.reset();
        }
        // Only a mode that keeps no trace sets the flag.
        assert_eq!(unexplained > 0, mode == Mode::Success, "{mode:?}");
    }
}

/// A new item starts where a unit starts: the default of `TypeVars` is what
/// a reset at level 0 leaves (CHECKER_REWRITE 10.13, decision 25).
#[test]
fn new_type_variables_are_reset_ones() {
    let mut vars = TypeVars::default();
    assert_eq!(vars.global_level, 1);
    vars.reset(0);
    assert_eq!(vars.global_level, TypeVars::default().global_level);
}

/// The type index of `string`.
fn string_index() -> u32 {
    PREDEFINED
        .iter()
        .position(|row| row.name == "string")
        .unwrap() as u32
}

/// A clash an expansion swallows takes its trace with it (CHECKER_REWRITE
/// 8.6, decision 25): `b<string>` where `b`'s parameter is an array does
/// not expand, leaves nothing on `Checker::trace` in the explaining mode,
/// and clashes with its trace in `Unif`.
#[test]
fn a_swallowed_clash_leaves_no_trace() {
    let mut side = NewSide::new();
    side.c.g.mode = Mode::Explain;
    side.check("type b<'q> = array<'y> constraint 'q = array<'y>")
        .unwrap();
    let string = string_index();
    let b = side.c.g.lists.len() as u32;
    side.c.g.lists.push(Ty(NONE));
    let string = side.c.g.push(Node {
        head: CONSTR,
        level: 1,
        a: string,
        b,
    });
    let b = side.c.g.lists.len() as u32;
    side.c.g.lists.extend([Ty(NONE), string]);
    let worker = &mut side.worker;
    let node = worker.c.g.push(Node {
        head: CONSTR | 1 << 8,
        level: 1,
        a: worker.decls.group,
        b,
    });
    side.c.trace.clear();
    for mode in [ExpandMode::Safe, ExpandMode::Opt] {
        assert_eq!(side.c.expand_head(node, mode), Ok(node), "{mode:?}");
        assert!(side.c.trace.is_empty(), "{mode:?}");
    }
    assert!(side.c.expand_head(node, ExpandMode::Unif).is_err());
    assert!(!side.c.trace.is_empty());

    // At the end of a chain longer than `LONG_CHAIN`, so in
    // `Checker::expand_long`: `Opt` gives back the type it was given
    // (compiler/ml/ctype.ml:1323-1329), `Safe` the last one that expanded
    // to (1259-1264, 1271-1276).
    let mut side = NewSide::new();
    side.c.g.mode = Mode::Explain;
    let links: String = (0..40)
        .map(|at| {
            let next = match at {
                39 => "'p".to_string(),
                _ => format!("c{}<'p>", at + 1),
            };
            format!("and c{at}<'p> = {next} ")
        })
        .collect();
    side.check(&format!(
        "type rec b<'q> = array<'y> constraint 'q = array<'y> and a = int {links}"
    ))
    .unwrap();
    let b = side.decls.group;
    let mut node = |type_index: u32, argument: Option<Ty>| {
        let slot = side.c.g.lists.len() as u32;
        side.c.g.lists.push(Ty(NONE));
        side.c.g.lists.extend(argument);
        side.c.g.push(Node {
            head: CONSTR | u32::from(argument.is_some()) << 8,
            level: 1,
            a: type_index,
            b: slot,
        })
    };
    let string = node(string_index(), None);
    let end = node(b, Some(string));
    let first = node(b + 2, Some(end));
    side.c.trace.clear();
    assert_eq!(side.c.expand_head(first, ExpandMode::Opt), Ok(first));
    assert!(side.c.trace.is_empty());
    let last = side.c.expand_head(first, ExpandMode::Safe).unwrap();
    assert_eq!(side.c.g.nodes[last.0 as usize].a, b);
    assert!(side.c.trace.is_empty());
    assert!(side.c.expand_head(first, ExpandMode::Unif).is_err());
    assert!(!side.c.trace.is_empty());

    // The same two answers for a chain that comes back, in a group that is
    // refused only after its rows were made (OCaml has no answer: its stack
    // overflows): `Safe` ends on the cycle, past the type it was given.
    let mut side = NewSide::new();
    assert!(side.check("type rec b = c and c = b and a = b").is_err());
    let slot = side.c.g.lists.len() as u32;
    side.c.g.lists.push(Ty(NONE));
    let b = side.decls.group;
    let first = side.c.g.push(Node {
        head: CONSTR,
        level: 1,
        a: b + 2,
        b: slot,
    });
    assert_eq!(side.c.expand_head(first, ExpandMode::Opt), Ok(first));
    let end = side.c.expand_head(first, ExpandMode::Safe).unwrap();
    assert!([b, b + 1].contains(&side.c.g.nodes[end.0 as usize].a));

    // The same for an argument that may not be lowered to the node's level
    // (a type of an inner scope, as a later slice makes them): that clash
    // is met without a speculation.
    let mut side = NewSide::new();
    side.c.g.mode = Mode::Explain;
    side.check("type rec id<'a> = array<'a> and inner").unwrap();
    let id = side.decls.group;
    side.c.types.rows[id as usize + 1].scope = 5;
    side.c.types.scoped = 1;
    let b = side.c.g.lists.len() as u32;
    side.c.g.lists.push(Ty(NONE));
    let inner = side.c.g.push(Node {
        head: CONSTR,
        level: 5,
        a: id + 1,
        b,
    });
    let b = side.c.g.lists.len() as u32;
    side.c.g.lists.extend([Ty(NONE), inner]);
    let node = side.c.g.push(Node {
        head: CONSTR | 1 << 8,
        level: 1,
        a: id,
        b,
    });
    assert_eq!(side.c.expand_head(node, ExpandMode::Opt), Ok(node));
    assert!(side.c.trace.is_empty());
}

/// What `Decls::install` leaves beside the templates: `INHERITS` on an
/// abbreviation whose manifest has a constructor with arguments that is an
/// abbreviation, of the same group or not; `PLAIN_PARAMS` and the
/// parameter nodes for the annotation walk, a bit for each parameter that
/// is no variable; and no memo.
#[test]
fn an_installed_group_has_its_final_rows() {
    let mut side = NewSide::new();
    side.check("type rec a<'p> = array<b<'p>> and b<'p> = list<'p> and c = b<int> and d = b2 and b2 = int and e").unwrap();
    let first = side.decls.group;
    let inherits: Vec<bool> = (first..first + 6)
        .map(|index| side.c.types.info(index).flags & super::expand::INHERITS != 0)
        .collect();
    assert_eq!(inherits, [true, false, true, false, false, false]);
    assert!((first..first + 6).all(|index| side.decls.row_of(index).flags & STUB == 0));

    let mut side = NewSide::new();
    // Refused after its rows were made: a copy of `'r` is no parameter of
    // `a` (`Unbound_type_var`).
    assert!(side.check("type rec b<'q, 'r> = array<'q> and a<'s, 't> = (b<int, 's> as 'x, array<int> as 'x, 's as 't)").is_err());
    let (b, a) = (side.decls.group, side.decls.group + 1);
    for index in [b, a] {
        assert_eq!(side.c.types.info(index).reserved & PLAIN_PARAMS, 0);
        let start = side.st.declared.of[index as usize] as usize;
        let row = side.decls.row_of(index);
        assert_eq!(
            side.st.declared.nodes[start..start + 2],
            side.decls.params[row.params as usize..][..2]
        );
    }
    // `'q` is `int`; `'s` and `'t` are one variable, and variables.
    let constrained = |index, at| side.c.types.constrained(index, at);
    assert_eq!(
        [
            constrained(b, 0),
            constrained(b, 1),
            constrained(a, 0),
            constrained(a, 1)
        ],
        [true, false, false, false]
    );
    assert_eq!((side.c.memo.live, side.c.memo.memorized.len()), (0, 0));
    assert!(!side.c.types.open_group);

    // Any position counts: the row has bits for 32 parameters and says
    // "constrained" for every later one, so it is made for those too.
    for (arity, last, expected) in [
        (32, &[31][..], [false, true, false, false]),
        (33, &[32], [false, false, true, true]),
        (40, &[39], [false, false, true, true]),
        (40, &[3, 36], [true, false, true, true]),
        (40, &[], [false; 4]),
    ] {
        let mut side = NewSide::new();
        let params: Vec<String> = (0..arity).map(|at| format!("'p{at}")).collect();
        let body: Vec<String> = last.iter().map(|at| format!("int as 'p{at}")).collect();
        side.check(&format!(
            "type t<{}> = ({}, int)",
            params.join(", "),
            ["int".to_string()]
                .into_iter()
                .chain(body)
                .collect::<Vec<_>>()
                .join(", ")
        ))
        .unwrap();
        let t = side.decls.group;
        let found = [3, 31, 32, 39].map(|at| at < arity && side.c.types.constrained(t, at));
        let expected = [3, 31, 32, 39]
            .map(|at| at < arity)
            .into_iter()
            .zip(expected)
            .map(|(there, expected)| there && expected);
        assert_eq!(
            found.to_vec(),
            expected.collect::<Vec<_>>(),
            "{arity} {last:?}"
        );
        assert_eq!(
            side.c.types.info(t).reserved & PLAIN_PARAMS != 0,
            last.is_empty()
        );
    }
}

// ---------------------------------------------------------------------------
// Cost.
// ---------------------------------------------------------------------------

/// The steps of a unit of `n` elements at 1,000 and 10,000, and its
/// verdict: linear, counted, and at most `per_element` an element.
pub(super) fn linear(
    shape: &str,
    make: impl Fn(usize) -> String,
    accepted: bool,
    per_element: u64,
) {
    let steps_at = |n: usize| {
        let mut side = NewSide::new();
        let text = make(n);
        // The parser is recursive, and not what is measured.
        let (arena, structure) = std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn(move || {
                let mut parser = Parser::new("Case.res", &text);
                let structure = module::parse_structure(&mut parser);
                (parser.into_arena(), structure)
            })
            .unwrap()
            .join()
            .unwrap();
        steps::scope(|| {
            let result = side
                .worker
                .walk(&unit_of(&arena, &structure), &mut side.units);
            assert_eq!(result.is_ok(), accepted, "{shape}: {result:?}");
        })
    };
    let (small, large) = (steps_at(1_000), steps_at(10_000));
    println!("{shape}: {small} steps at 1,000, {large} at 10,000");
    assert!(small >= 1_000, "{shape}: {small} steps at 1,000");
    assert!(
        large <= 11 * small,
        "{shape}: {small} at 1,000, {large} at 10,000"
    );
    assert!(
        large <= per_element * 10_000 + 200,
        "{shape}: {large} steps at 10,000"
    );
}

fn group(n: usize, last: &str, manifest: impl Fn(usize) -> String) -> String {
    (0..n)
        .map(|at| {
            let word = if at == 0 { "type rec" } else { "and" };
            let manifest = if at + 1 == n {
                last.to_string()
            } else {
                manifest(at)
            };
            format!("{word} t{at} = {manifest}\n")
        })
        .collect()
}

#[test]
fn groups_are_linear() {
    let body = |at: usize| format!("array<t{}>", at + 1);
    linear("a group", |n| group(n, "int", body), true, 100);
    // Each names the next at its head: the expansion of a member is its
    // stub's variable, so `cyclic_abbrev` stops there.
    let head = |at: usize| format!("t{}", at + 1);
    linear("a chain", |n| group(n, "int", head), true, 100);
    linear("a head cycle", |n| group(n, "t0", head), false, 100);
    // n groups, each an alias of the one before.
    let chain = |n: usize| {
        (0..n).fold("type t0 = int\n".to_string(), |text, at| {
            text + &format!("type t{} = t{at}\n", at + 1)
        })
    };
    linear("a chain of groups", chain, true, 100);
}

/// The chain and the cycle under an alias: `update_type` expands a chain of
/// n abbreviations, and a cycle of n until `Checker::expand_long` meets a
/// node again.
#[test]
fn chains_under_an_alias_are_linear() {
    let head = |at: usize| format!("t{}", at + 1);
    let tied = |n: usize, last: &str, other: &str| {
        group(n, last, head) + &format!("and z = (t0 as 'x, {other} as 'x)\n")
    };
    linear("a tied chain", |n| tied(n, "int", "int"), true, 100);
    linear(
        "a tied chain that clashes",
        |n| tied(n, "string", "int"),
        false,
        100,
    );
    linear(
        "a tied cycle",
        |n| tied(n, "t0", &format!("t{}", n / 2)),
        false,
        100,
    );
}

#[test]
fn parameters_are_linear() {
    let list = |n: usize, of: &str| {
        (0..n)
            .map(|at| format!("{of}{at}"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    linear(
        "parameters",
        |n| format!("type t<{}> = int\n", list(n, "'p")),
        true,
        100,
    );
    linear(
        "a stub's parameters",
        |n| format!("type rec t<{}> = ({})\n", list(n, "'p"), list(n, "'p")),
        true,
        100,
    );
    // One variable for all of them, and a use that instantiates them.
    let shared = |n: usize| {
        let aliases = (0..n)
            .map(|at| format!("'p{at} as 'p0"))
            .collect::<Vec<_>>()
            .join(", ");
        format!(
            "type t<{}> = ({aliases})\ntype u = t<{}>\n",
            list(n, "'p"),
            vec!["int"; n].join(", ")
        )
    };
    linear("parameters that are one variable", shared, true, 100);
}

/// A type that is its own argument inside an open group: every later walk
/// that meets it twice is done again by `Checker::occur_expanding`, which
/// expands it where it is met and remembers nothing below it.
#[test]
fn a_cyclic_type_in_a_group_is_linear() {
    let unit = |n: usize| {
        format!(
            "type rec t<'a, 'b> = (d<'a> as 'x, 'a as 'x, ({}) as 'b) and d<'c> = int\n",
            vec!["array<'a>"; n].join(", ")
        )
    };
    linear("a cyclic type in a group", unit, false, 100);
}

/// A use from outside marks each use recorded in the group once
/// (`Scopes::mark_type`): a chain of n, and n uses of a group already used.
#[test]
fn uses_of_a_group_are_linear() {
    let body = |at: usize| format!("{{x: t{}, y: t0}}", at + 1);
    linear(
        "a used group",
        |n| group(n, "int", body) + "type u = t0\n",
        true,
        100,
    );
    let uses =
        |n: usize| group(n, "int", body) + &format!("type u = ({})\n", vec!["t0"; n].join(", "));
    linear("a group used often", uses, true, 100);
}

/// The structs a walk hands down or a pool holds a row of.
#[test]
fn sizes() {
    assert_eq!(std::mem::size_of::<super::unify::Prefix>(), 60);
    assert_eq!(std::mem::size_of::<super::scope::GroupUse>(), 8);
    assert_eq!(std::mem::size_of::<super::expand::Manifest>(), 24);
    assert_eq!(std::mem::size_of::<super::expand::TypeInfo>(), 16);
}
