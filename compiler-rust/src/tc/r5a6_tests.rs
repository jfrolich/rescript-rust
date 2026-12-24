//! Tests of slice R5a-6 (CHECKER_REWRITE 10.16): the checks of a generalized
//! group. The judge of generated units is today's checker (`decl_oracle`),
//! which now has to refuse what the new one refuses and nothing more; the
//! fixed programs carry the answers of an OCaml built from `compiler/`.

use super::Declined;
use super::decl_oracle::*;
use super::r5a3_tests::{linear, run};
use super::r5a4_tests::{
    Ocaml::{self, Accepts, Declines, Refuses, RefusesLater},
    answers,
};

/// Cycles of 1 to 40 members and rings that are none, whose records,
/// variants and dropped arguments the new checker and today's see alike;
/// `mutual` counts the units in which an abbreviation and a record or a
/// variant name each other. OCaml, asked once, gives every one of these
/// seeds, wrapped (below) or not, the same answer. The seeds are fixed.
#[test]
fn generated_rings_agree_with_todays_checker() {
    let tally = run(0..2500, &generate_ring, Refusals::OfAnySlice);
    println!("rings: {tally:?}");
    assert_eq!(
        tally,
        Tally {
            accepted: 1152,
            refused: 1254,
            tied: 94,
            mutual: 826,
            mutual_accepted: 719,
            ..Tally::default()
        }
    );
}

/// Recursion that no expansion follows, with its own arguments and with
/// others (`Parameters_differ`); as above.
#[test]
fn generated_hidden_rings_agree_with_todays_checker() {
    let tally = run(0..2500, &generate_hidden_ring, Refusals::OfAnySlice);
    println!("hidden rings: {tally:?}");
    assert_eq!(
        tally,
        Tally {
            accepted: 2030,
            refused: 377,
            tied: 93,
            mutual: 879,
            mutual_accepted: 824,
            ..Tally::default()
        }
    );
}

/// Parameters passed on through an abbreviation that is its argument: the
/// answer is that of the unit without, by today's checker.
#[test]
fn a_parameter_passed_through_an_abbreviation_is_that_parameter() {
    let mut side = NewSide::new();
    let (mut accepted, mut refused, mut tied, mut later) = (0, 0, 0, 0);
    for hidden in [false, true] {
        for seed in 0..2500 {
            let [wrapped, plain] = generate_wrapped_ring(seed, hidden);
            if wrapped == plain {
                continue;
            }
            let (text, plain) = (source(&wrapped), source(&plain));
            match (side.judge(&text), old_judge(&plain)) {
                (Verdict::Accepted(_), Verdict::Accepted(_)) => accepted += 1,
                (Verdict::Rejected, Verdict::Rejected) => refused += 1,
                (Verdict::Declined(Declined::TiedRecursion), _) => tied += 1,
                (Verdict::Accepted(_), _) if waits_for_constraints(&plain) => later += 1,
                (new, old) => panic!("{text}new: {new:?}\ntoday, unwrapped: {old:?}"),
            }
        }
    }
    println!("wrapped: accepted {accepted} refused {refused} tied {tied} later {later}");
    assert_eq!((accepted, refused, tied, later), (1297, 677, 95, 0));
}

// ---------------------------------------------------------------------------
// Fixed programs with OCaml's answers.
// ---------------------------------------------------------------------------

/// What OCaml answers: accepted, with its printed declarations in the form
/// of `r5a4_tests::compact`, or refused, with the message of the group of
/// programs.
const PROGRAMS: &[(&str, Ocaml)] = &[
    // "The type abbreviation t is cyclic" and "The definition of t
    // contains a cycle" (typedecl.ml:933-986): whatever a manifest is made
    // of, but not through a record or a variant.
    ("type rec t = id<t> and id<'a> = 'a", Refuses),
    ("type rec a = b and b = c and c = a", Refuses),
    ("type rec t = (t) => int", Refuses),
    ("type rec t = (int, u) and u = array<t>", Refuses),
    ("type k<'a>\ntype rec t = k<t>", Refuses),
    ("type r<'a> = {x: int}\ntype rec t = r<t>", Refuses),
    (
        "type rec t = {x: array<t>}",
        Accepts(&[" | record; x: &0(array<&1(t)>)"]),
    ),
    (
        "type rec a = array<r> and r = {x: a}",
        Accepts(&[" | &0(array<&1(r)>)", " | record; x: &0(a)"]),
    ),
    (
        "type rec a = array<v> and v = A(a) | B",
        Accepts(&[" | &0(array<&1(v)>)", " | variant; A(&0(a)); B"]),
    ),
    ("type rec r = {x: a} and a = array<a>", Refuses),
    // An argument that an abbreviation of an earlier group drops is not
    // below the use, and one that a member of the group drops is; a cycle
    // inside a dropped argument is found.
    (
        "type g<'a> = int\ntype rec t = g<t>",
        Accepts(&["'0:a | &0(int)", " | &0(g<&1(t)>)"]),
    ),
    ("type rec g<'a> = int and t = g<t>", Refuses),
    (
        "type g<'a> = int\ntype rec t = g<u> and u = array<u>",
        Refuses,
    ),
    (
        "type g<'a, 'b> = 'b\ntype rec t = g<t, int>",
        Accepts(&["'0:a, '1:b | '1:b", " | &0(g<&1(t), &2(int)>)"]),
    ),
    ("type g<'a, 'b> = 'b\ntype rec t = g<int, t>", Refuses),
    (
        "type g<'a> = int\ntype h<'a> = g<array<'a>>\ntype rec t = array<h<t>>",
        Accepts(&[
            "'0:a | &0(int)",
            "'0:a | &0(g<&1(array<'0:a>)>)",
            " | &0(array<&1(h<&2(t)>)>)",
        ]),
    ),
    ("type s<'a, 'b> = ('b, 'a)\ntype rec t = s<int, t>", Refuses),
    // A type that is its own argument, under an alias: the same.
    (
        "type g<'a> = int\ntype rec r<'p> = {x: (g<'y> as 'y), y: 'p}",
        Accepts(&["'0:a | &0(int)", "'0:p | record; x: &0(g<@0>); y: '0:p"]),
    ),
    (
        "type rec g<'a> = int and r<'p> = {x: (g<'p> as 'p), y: 'p}",
        Refuses,
    ),
    // "In the definition of t, type .. should be .." (1006-1078): the
    // arguments of a use of itself are the parameters, in order, on every
    // way through the group.
    (
        "type g<'a> = int\ntype rec t<'a> = g<t<'a>>",
        Accepts(&["'0:a | &0(int)", "'0:a | &0(g<&1(t<'0:a>)>)"]),
    ),
    ("type g<'a> = int\ntype rec t<'a> = g<t<list<'a>>>", Refuses),
    ("type g<'a> = int\ntype rec t<'a> = g<t<int>>", Refuses),
    (
        "type g<'a> = int\ntype rec t<'a, 'b> = g<t<'b, 'a>>",
        Refuses,
    ),
    (
        "type g<'a> = int\ntype rec t<'a, 'b> = g<t<'a, 'a>>",
        Refuses,
    ),
    (
        "type g<'a> = int\ntype rec t<'a> = g<u<'a>> and u<'b> = g<t<'b>>",
        Accepts(&[
            "'0:a | &0(int)",
            "'0:a | &0(g<&1(u<'0:a>)>)",
            "'0:b | &0(g<&1(t<'0:b>)>)",
        ]),
    ),
    (
        "type g<'a> = int\ntype rec t<'a> = g<u<'a>> and u<'b> = g<t<array<'b>>>",
        Refuses,
    ),
    (
        "type g<'a> = int\ntype rec t<'a, 'b> = g<u<'b, 'a>> and u<'c, 'd> = g<t<'d, 'c>>",
        Accepts(&[
            "'0:a | &0(int)",
            "'0:a, '1:b | &0(g<&1(u<'1:b, '0:a>)>)",
            "'0:c, '1:d | &0(g<&1(t<'1:d, '0:c>)>)",
        ]),
    ),
    (
        "type g<'a> = int\ntype rec t<'a, 'b> = g<u<'b, 'a>> and u<'c, 'd> = g<t<'c, 'd>>",
        Refuses,
    ),
    (
        "type g<'a> = int\ntype rec t<'a, 'b> = g<u<'a>> and u<'c> = g<t<'c, 'c>>",
        Refuses,
    ),
    (
        "type g<'a> = int\ntype rec t<'a> = g<u<'a, 'a>> and u<'c, 'd> = g<t<'c>>",
        Refuses,
    ),
    (
        "type g<'a> = int\ntype rec t<'a> = g<u<int>> and u<'b> = int",
        Accepts(&[
            "'0:a | &0(int)",
            "'0:a | &0(g<&1(u<&2(int)>)>)",
            "'0:b | &0(int)",
        ]),
    ),
    (
        "type g<'a> = int\ntype rec t<'a> = g<u<int>> and u<'b> = g<t<'b>>",
        Refuses,
    ),
    (
        "type g<'a> = int\ntype rec t = g<u<int>> and u<'b> = g<t>",
        Refuses,
    ),
    (
        "type g<'a> = int\ntype rec t<'a> = u<'a> and u<'b> = g<(u<'b>, t<int>)>",
        Refuses,
    ),
    (
        "type g<'a> = int\ntype rec a<'p> = g<(b<'p>, c<'p>)> and b<'p> = g<c<'p>> and c<'p> = g<(a<'p>, b<'p>)>",
        Accepts(&[
            "'0:a | &0(int)",
            "'0:p | &0(g<&1(tuple(&2(b<'0:p>), &3(c<'0:p>)))>)",
            "'0:p | &0(g<&1(c<'0:p>)>)",
            "'0:p | &0(g<&1(tuple(&2(a<'0:p>), &3(b<'0:p>)))>)",
        ]),
    ),
    (
        "type g<'a> = int\ntype rec a<'p> = g<(b<'p>, c<'p>)> and b<'p> = g<c<'p>> and c<'p> = g<(a<'p>, b<int>)>",
        Refuses,
    ),
    // No way leads through a record.
    (
        "type rec t<'a> = {x: array<t<int>>}",
        Accepts(&["'0:a | record; x: &0(array<&1(t<&2(int)>)>)"]),
    ),
    (
        "type g<'a> = int\ntype rec t<'a> = g<r<'a>> and r<'b> = {x: t<int>}",
        Accepts(&[
            "'0:a | &0(int)",
            "'0:a | &0(g<&1(r<'0:a>)>)",
            "'0:b | record; x: &0(t<&1(int)>)",
        ]),
    ),
    // Parameters that are no variables, or are one.
    (
        "type g<'a> = int\ntype rec t<'a> = (int as 'a, g<t<int>>)",
        Accepts(&[
            "'0:a | &0(int)",
            "&0(int) | &1(tuple(@0, &2(g<&3(t<&4(int)>)>)))",
        ]),
    ),
    (
        "type g<'a> = int\ntype rec t<'a, 'b> = (array<'b> as 'a, g<t<array<'b>, 'b>>)",
        Accepts(&[
            "'0:a | &0(int)",
            "&0(array<'0:b>), '0:b | &1(tuple(@0, &2(g<&3(t<&4(array<'0:b>), '0:b>)>)))",
        ]),
    ),
    (
        "type g<'a> = int\ntype rec t<'a, 'b> = (array<'b> as 'a, g<t<array<int>, int>>)",
        Refuses,
    ),
    (
        "type g<'a> = int\ntype rec t<'c, 'd> = ('c as 'd, g<u<'c>>) and u<'a> = g<t<'a, 'a>>",
        Accepts(&[
            "'0:a | &0(int)",
            "'0:c, '0:c | &0(tuple('0:c, &1(g<&2(u<'0:c>)>)))",
            "'0:a | &0(g<&1(t<'0:a, '0:a>)>)",
        ]),
    ),
    (
        "type g<'a> = int\ntype rec t<'c, 'd> = ('c as 'd, g<u<'c, 'd>>) and u<'a, 'b> = g<t<'a, 'a>>",
        Refuses,
    ),
    // `t<'a, 'b>` is no instance of `t`. OCaml says so ("Constraints are not
    // satisfied in this type"); here the arguments of `u` differ already.
    (
        "type g<'a> = int\ntype rec u<'a, 'b> = g<t<'a, 'b>> and t<'c, 'd> = ('c as 'd, g<u<'c, 'd>>)",
        Refuses,
    ),
    (
        "type g<'a> = int\ntype rec t<'a, 'b> = ('a as 'b, g<t<'b, 'a>>)",
        Accepts(&[
            "'0:a | &0(int)",
            "'0:a, '0:a | &0(tuple('0:a, &1(g<&2(t<'0:a, '0:a>)>)))",
        ]),
    ),
    // "A type variable is unbound in this type declaration" (1623): the
    // variable is a copy of `'r`, made when `b<'p, int>` was expanded.
    (
        "type rec a<'p> = (b<'p, int> as 'x, array<'p> as 'x) and b<'q, 'r> = array<'q>",
        Refuses,
    ),
    (
        "type rec a<'p> = {x: (b<'p, int> as 'x, array<'p> as 'x)} and b<'q, 'r> = array<'q>",
        Refuses,
    ),
    (
        "type rec a<'p> = A(b<'p, int> as 'x, array<'p> as 'x) and b<'q, 'r> = array<'q>",
        Refuses,
    ),
    (
        "type g<'a> = int\ntype rec a<'p> = g<(b<'p, int> as 'x, array<'p> as 'x)> and b<'q, 'r> = array<'q>",
        Refuses,
    ),
    (
        "type g<'a> = int\ntype rec a<'p> = {f: g<(b<'p, int> as 'x, array<'p> as 'x)>} and b<'q, 'r> = array<'q>",
        Refuses,
    ),
    // Arguments are compared after expansion (`Ctype.equal`).
    (
        "type g<'a> = int\ntype i<'a> = 'a\ntype rec t<'a> = g<t<i<'a>>>",
        Accepts(&[
            "'0:a | &0(int)",
            "'0:a | '0:a",
            "'0:a | &0(g<&1(t<&2(i<'0:a>)>)>)",
        ]),
    ),
    (
        "type g<'a> = int\ntype l<'a, 'b> = 'b\ntype rec t<'a> = g<t<l<int, 'a>>>",
        Accepts(&[
            "'0:a | &0(int)",
            "'0:a, '1:b | '1:b",
            "'0:a | &0(g<&1(t<&2(l<&3(int), '0:a>)>)>)",
        ]),
    ),
    (
        "type g<'a> = int\ntype i<'a> = 'a\ntype rec t<'a> = g<u<i<'a>>> and u<'b> = g<t<'b>>",
        Accepts(&[
            "'0:a | &0(int)",
            "'0:a | '0:a",
            "'0:a | &0(g<&1(u<&2(i<'0:a>)>)>)",
            "'0:b | &0(g<&1(t<'0:b>)>)",
        ]),
    ),
    (
        "type g<'a> = int\ntype rec i<'a> = 'a and t<'a> = g<t<i<'a>>>",
        Accepts(&[
            "'0:a | &0(int)",
            "'0:a | '0:a",
            "'0:a | &0(g<&1(t<&2(i<'0:a>)>)>)",
        ]),
    ),
    // The parameter is a type, and the argument another: "In the definition of
    // t, type t<string> should be t<int>". `t<string>` is no instance of `t`,
    // which is step 18's to find.
    (
        "type g<'a> = int\ntype rec t<'a> = (int as 'a, g<t<string>>)",
        RefusesLater,
    ),
    // A member of the group given to an earlier abbreviation whose parameters
    // are one variable, or of which one is a type. "The definition of t
    // contains a cycle", twice; accepted; "The type abbreviation t is
    // cyclic"; and "This type constructor expands to type .. but is used here
    // with type ..", of step 10.
    (
        "type g<'a> = int\ntype m<'a, 'b> = g<('a as 'b)>\ntype rec t<'a> = (m<t<'a>, g<'a>> as 'a)",
        TIED,
    ),
    (
        "type g<'a> = int\ntype i<'a> = 'a\ntype m<'a, 'b> = g<('a as 'b)>\ntype rec t<'a> = m<m<t<'a>, i<'a>>, t<'a>>",
        TIED,
    ),
    (
        "type un<'a, 'b> = ('a as 'b)\ntype s = int\ntype rec t = un<s, t>",
        Declines(Declined::TiedRecursion, true),
    ),
    (
        "type un<'a, 'b> = ('a as 'b)\ntype s = int\ntype rec t = un<t, s>",
        TIED,
    ),
    (
        "type g<'a> = int\ntype p<'a, 'b> = 'a\ntype m<'a, 'b> = g<(array<'b> as 'a)>\ntype rec t<'a> = 'a and u<'a> = (g<m<t<'a>, p<int, 'a>>> as 'a)",
        TIED,
    ),
    // Such an abbreviation without a member of the group, or in a group that
    // is not recursive; and a record, which is not expanded.
    (
        "type g<'a> = int\ntype m<'a, 'b> = g<('a as 'b)>\ntype rec t = {x: m<int, int>, y: t}",
        Accepts(&[
            "'0:a | &0(int)",
            "'0:a, '0:a | &0(g<'0:a>)",
            " | record; x: &0(m<&1(int), @1>); y: &2(t)",
        ]),
    ),
    (
        "type g<'a> = int\ntype m<'a, 'b> = g<('a as 'b)>\ntype s = int\ntype t = m<s, s>",
        Accepts(&[
            "'0:a | &0(int)",
            "'0:a, '0:a | &0(g<'0:a>)",
            " | &0(int)",
            " | &0(m<&1(s), @1>)",
        ]),
    ),
    (
        "type r<'a, 'b> = {x: ('a as 'b)}\ntype s = int\ntype rec t = {y: r<u, s>} and u = s",
        Accepts(&[
            "'0:a, '0:a | record; x: '0:a",
            " | &0(int)",
            " | record; y: &0(r<&1(u), &2(s)>)",
            " | &0(s)",
        ]),
    ),
    (
        "type r<'a, 'b> = {x: ('a as 'b)}\ntype g<'a> = int\ntype rec t = g<r<t, int>>",
        Accepts(&[
            "'0:a, '0:a | record; x: '0:a",
            "'0:a | &0(int)",
            " | &0(g<&1(r<&2(t), &3(t)>)>)",
        ]),
    ),
    (
        "type r<'a, 'b> = {x: ('a as 'b)}\ntype s = int\ntype rec t = {y: r<u, s>} and u = string",
        Refuses,
    ),
];

/// OCaml and today's checker refuse it.
const TIED: Ocaml = Declines(Declined::TiedRecursion, false);

/// Today's checker compares the arguments without expanding them; it calls
/// `un<s, t>` a cycle (CHECKER_DEPARTURES, G); and it unifies no stub
/// (`r5a3_tests`), which the last two need.
const OLD_DIFFERS_FROM_OCAML: &[&str] = &[
    "type g<'a> = int\ntype i<'a> = 'a\ntype rec t<'a> = g<t<i<'a>>>",
    "type g<'a> = int\ntype l<'a, 'b> = 'b\ntype rec t<'a> = g<t<l<int, 'a>>>",
    "type g<'a> = int\ntype i<'a> = 'a\ntype rec t<'a> = g<u<i<'a>>> and u<'b> = g<t<'b>>",
    "type g<'a> = int\ntype rec i<'a> = 'a and t<'a> = g<t<i<'a>>>",
    "type un<'a, 'b> = ('a as 'b)\ntype s = int\ntype rec t = un<s, t>",
    "type r<'a, 'b> = {x: ('a as 'b)}\ntype s = int\ntype rec t = {y: r<u, s>} and u = s",
    "type r<'a, 'b> = {x: ('a as 'b)}\ntype g<'a> = int\ntype rec t = g<r<t, int>>",
];

#[test]
fn fixed_programs_have_ocamls_answers() {
    answers(PROGRAMS, OLD_DIFFERS_FROM_OCAML);
}

// ---------------------------------------------------------------------------
// Cost.
// ---------------------------------------------------------------------------

/// A group of `n` declarations after `g`, which drops its argument.
fn group(n: usize, declaration: impl Fn(usize) -> String) -> String {
    (0..n).fold("type g<'a> = int\n".to_string(), |text, at| {
        let word = if at == 0 { "type rec" } else { "and" };
        text + word + " " + &declaration(at) + "\n"
    })
}

/// Groups of n declarations. OCaml needs 5 seconds for the first two at 800
/// and 4 for the third at 200, and doubles its time with every member of
/// the fourth and the fifth.
#[test]
fn checks_of_a_group_are_linear() {
    let next = |n: usize, at: usize| (at + 1) % n;
    linear(
        "a chain, the last first",
        |n| {
            group(n, |at| match at {
                0 => "t0 = int".to_string(),
                _ => format!("t{at} = t{}", at - 1),
            })
        },
        true,
        60,
    );
    linear(
        "a chain with a parameter",
        |n| {
            group(n + 1, |at| match at {
                _ if at == n => format!("t{at}<'a> = array<'a>"),
                _ => format!("t{at}<'a> = t{}<'a>", at + 1),
            })
        },
        true,
        100,
    );
    linear(
        "a ring of dropped uses",
        |n| group(n, |at| format!("t{at}<'a> = g<t{}<'a>>", next(n, at))),
        true,
        150,
    );
    for (shape, dropped) in [("each used twice", false), ("each dropped twice", true)] {
        linear(
            shape,
            |n| {
                group(n + 1, |at| {
                    let uses = format!("(t{0}<'a>, t{0}<'a>)", at + 1);
                    match dropped {
                        _ if at == n => format!("t{at}<'a> = array<'a>"),
                        true => format!("t{at}<'a> = g<{uses}>"),
                        false => format!("t{at}<'a> = {uses}"),
                    }
                })
            },
            true,
            200,
        );
    }
    linear(
        "a cycle",
        |n| group(n, |at| format!("t{at}<'a> = array<t{}<'a>>", next(n, at))),
        false,
        150,
    );
    // The first of n cycles ends the check, so the last is the only one of
    // the second shape; in the third none is one.
    let pairs = |n: usize, link: &dyn Fn(usize, usize) -> String| {
        group(2 * n, |at| format!("t{at}<'a> = {}", link(at, at ^ 1)))
    };
    linear(
        "cycles of 2",
        |n| pairs(n, &|_, to| format!("array<t{to}<'a>>")),
        false,
        300,
    );
    linear(
        "a cycle of 2 after others",
        |n| {
            pairs(n, &|at, to| match at / 2 + 1 == n {
                true => format!("array<t{to}<'a>>"),
                false => format!("g<t{to}<'a>>"),
            })
        },
        false,
        300,
    );
    linear(
        "dropped cycles of 2",
        |n| pairs(n, &|_, to| format!("g<t{to}<'a>>")),
        true,
        300,
    );
    // Each reads its own use of `m`, and no earlier one.
    linear(
        "groups with a tied abbreviation",
        |n| {
            (0..n).fold("type m<'a, 'b> = ('a as 'b)\n".to_string(), |text, at| {
                text + &format!("type rec t{at} = {{x: m<int, int>, y: t{at}}}\n")
            })
        },
        true,
        100,
    );
}

/// One declaration with n of something: uses of another member, kept or
/// dropped; levels of a nested type, kept or dropped; parameters; and uses
/// of itself that share one argument nested n deep in an abbreviation that
/// is its argument, which has to be followed once and not for each.
#[test]
fn checks_of_a_declaration_are_linear() {
    let unit = |of: &str| {
        format!("type g<'a> = int\ntype i<'a> = 'a\ntype rec t<'a> = {of}\nand u<'b> = g<t<'b>>\n")
    };
    let uses = |n: usize| format!("({})", vec!["u<'a>"; n].join(", "));
    linear("uses", |n| unit(&uses(n)), true, 60);
    linear(
        "dropped uses",
        |n| unit(&format!("g<{}>", uses(n))),
        true,
        60,
    );
    let nested = |n: usize, by: &str, of: &str| format!("{}{of}{}", by.repeat(n), ">".repeat(n));
    linear(
        "a nested type",
        |n| unit(&nested(n, "array<", "u<'a>")),
        true,
        60,
    );
    linear(
        "a nested dropped type",
        |n| unit(&nested(n, "g<", "u<'a>")),
        true,
        60,
    );
    linear(
        "a result nested right",
        |n| unit(&format!("{}u<'a>", "int => ".repeat(n))),
        true,
        60,
    );
    linear(
        "a parameter nested left",
        |n| unit(&format!("{}u<'a>{}", "(".repeat(n), ") => int".repeat(n))),
        true,
        60,
    );
    linear(
        "one long argument",
        |n| {
            let argument = nested(n, "i<", "'a");
            unit(&format!(
                "g<({argument} as 'x, {})>",
                vec!["t<'x>"; n].join(", ")
            ))
        },
        true,
        100,
    );
    linear(
        "parameters",
        |n| {
            let params: Vec<String> = (0..n).map(|at| format!("'p{at}")).collect();
            let params = params.join(", ");
            format!("type g<'a> = int\ntype rec t<{params}> = g<t<{params}>>\n")
        },
        true,
        100,
    );
}

/// A row for each use of a member of the group.
#[test]
fn sizes() {
    assert_eq!(std::mem::size_of::<super::decl_checks::Use>(), 8);
}
