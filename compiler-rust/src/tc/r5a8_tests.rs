//! Tests of slice R5a-8 (CHECKER_REWRITE 10.19): constraints on type
//! parameters. The fixed programs carry the answers of an OCaml built from
//! `compiler/`: its verdict and, for an error, the text at its location and
//! the types it names.

use super::decl::DeclErrorKind;
use super::decl_oracle::*;
use super::graph::{ARROW, CONSTR, NONE, TUPLE, Ty, VAR};
use super::name_table::Name;
use super::r5a3_tests::linear;
use super::{Stop, decl::PREDEFINED};
use crate::parse_arena::LocIdx;

/// What OCaml answers for a program.
#[derive(Clone, Copy, Debug)]
enum Answer {
    Accepts,
    /// "Type _ should be an instance of _" (`Constraint_failed`): the text at
    /// the location and the two types.
    Fails(&'static str, &'static str, &'static str),
    /// "The type constraints are not consistent": the text at the location.
    Inconsistent(&'static str),
    /// Any other error, which the new checker does not describe.
    Refuses,
}
use Answer::{Accepts, Fails, Inconsistent, Refuses};

/// Types as OCaml prints them: a named variable by its name, the others by
/// the letters it has left.
fn printed(side: &mut NewSide, types: [Ty; 2]) -> [String; 2] {
    let mut names = Vec::new();
    types.map(|ty| print(side, ty, &mut names))
}

fn print(side: &mut NewSide, ty: Ty, names: &mut Vec<Ty>) -> String {
    let ty = side.c.g.repr(ty);
    let node = side.c.g.nodes[ty.0 as usize];
    if node.tag() == VAR {
        if node.a != NONE {
            return format!("'{}", side.scopes.names.text(Name(node.a)));
        }
        let at = names.iter().position(|&other| other == ty);
        let at = at.unwrap_or_else(|| {
            names.push(ty);
            names.len() - 1
        });
        return format!("'{}", (b'a' + at as u8) as char);
    }
    let mut parts = Vec::new();
    while let Some(part) = side.c.child(node, parts.len() as u32) {
        parts.push(print(side, part, names));
    }
    match node.tag() {
        CONSTR => {
            let name = match PREDEFINED.get(node.a as usize) {
                Some(declared) => declared.name,
                None => side.scopes.names.text(side.decls.row_of(node.a).name),
            };
            match parts.as_slice() {
                [] => name.to_string(),
                _ => format!("{name}<{}>", parts.join(", ")),
            }
        }
        TUPLE => format!("({})", parts.join(", ")),
        ARROW => {
            let result = parts.pop().unwrap();
            format!("({}) => {result}", parts.join(", "))
        }
        other => panic!("tag {other}"),
    }
}

/// The new checker, and today's, answer each program as OCaml does; the new
/// one with OCaml's error.
fn answers(programs: &[(&str, Answer)]) {
    for &(text, answer) in programs {
        let mut side = NewSide::new();
        let (result, arena) = side.check_with_arena(text);
        let old = old_judge(text);
        match answer {
            Accepts => {
                let signature = result.unwrap_or_else(|stop| panic!("{text}: {stop:?}"));
                let new = Verdict::Accepted(signature);
                assert_eq!(
                    agree(Stage::WellFounded, Refusals::OfTheSlice, &old, &new),
                    Agreement::Same,
                    "{text}\n{old:?}\n{new:?}"
                );
            }
            Refuses => {
                assert_eq!(result, Err(Stop::Error), "{text}");
                assert_eq!(old, Verdict::Rejected, "{text}");
                assert_eq!(side.decls.error, None, "{text}");
            }
            Fails(at, ..) | Inconsistent(at) => {
                assert_eq!(result, Err(Stop::Error), "{text}");
                assert_eq!(old, Verdict::Rejected, "{text}");
                let error = side.decls.error.expect(text);
                let loc = LocIdx(error.loc);
                let range = arena.loc_start(loc).cnum as usize..arena.loc_end(loc).cnum as usize;
                assert_eq!(&text[range], at, "{text}");
                if let Fails(_, left, right) = answer {
                    assert_eq!(error.kind, DeclErrorKind::ConstraintFailed, "{text}");
                    assert_eq!(
                        printed(&mut side, [error.left, error.right]),
                        [left, right],
                        "{text}"
                    );
                } else {
                    assert_eq!(error.kind, DeclErrorKind::InconsistentConstraint, "{text}");
                }
            }
        }
    }
}

/// Constraints of a declaration on itself, and uses of a constrained type
/// inside its own group.
const PROGRAMS: &[(&str, Answer)] = &[
    (
        "type rec v<'p> = A(int, c<'p>) | B(c<string>)\nand c<'a> = 'a constraint 'a = array<'b>",
        Fails("c<'p>", "c<'p>", "c<array<'a>>"),
    ),
    (
        "type rec r = {a: int, b: option<(int, c<int>)>}\nand c<'a> = {x: 'a} constraint 'a = array<'b>",
        Fails("option<(int, c<int>)>", "c<int>", "c<array<'a>>"),
    ),
    (
        "type rec r = (int, c<int>)\nand c<'a> = {x: 'a} constraint 'a = array<'b>",
        Fails("(int, c<int>)", "c<int>", "c<array<'a>>"),
    ),
    (
        "type rec r = {a: c<array<int>>, b: c<string>}\nand c<'a> = {x: 'a} constraint 'a = array<'b>",
        Fails("c<string>", "c<string>", "c<array<'a>>"),
    ),
    (
        "type rec r<'p> = {a: c<'p>}\nand c<'a> = {x: 'a} constraint 'a = array<'b>",
        Fails("c<'p>", "c<'p>", "c<array<'a>>"),
    ),
    (
        "type rec r<'p, 'q> = {a: c<'p, 'q>}\nand c<'a, 'b> = {x: 'a} constraint 'a = 'b",
        Fails("c<'p, 'q>", "c<'p, 'q>", "c<'a, 'a>"),
    ),
    (
        "type rec r<'p> = {a: c<'p, 'p>}\nand c<'a, 'b> = {x: 'a} constraint 'a = 'b",
        Accepts,
    ),
    (
        "type rec r<'p, 'q> = {a: c<'p, 'p>, b: c<'p, 'q>}\nand c<'a, 'b> = {x: 'a} constraint 'a = 'b",
        Fails("c<'p, 'q>", "c<'p, 'q>", "c<'a, 'a>"),
    ),
    (
        "type g<'a> = int\ntype rec r = {a: g<c<int>>}\nand c<'a> = {x: 'a} constraint 'a = array<'b>",
        Fails("g<c<int>>", "c<int>", "c<array<'a>>"),
    ),
    (
        "type rec r = {a: c<c<int>>}\nand c<'a> = {x: 'a} constraint 'a = array<'b>",
        Fails("c<c<int>>", "c<c<int>>", "c<array<'a>>"),
    ),
    (
        "type rec r = {a: c<array<c<int>>>}\nand c<'a> = {x: 'a} constraint 'a = array<'b>",
        Fails("c<array<c<int>>>", "c<int>", "c<array<'a>>"),
    ),
    (
        "type rec r = {a: d<c<int>>}\nand d<'a> = {y: 'a} constraint 'a = array<'b>\nand c<'a> = 'a constraint 'a = array<'b>",
        Fails("d<c<int>>", "d<c<int>>", "d<array<'a>>"),
    ),
    (
        "type rec r = {a: (c<int>, c<string>)}\nand c<'a> = {x: 'a} constraint 'a = array<'b>",
        Fails("(c<int>, c<string>)", "c<int>", "c<array<'a>>"),
    ),
    (
        "type rec r = {a: 'u. c<'u> => 'u}\nand c<'a> = {x: 'a} constraint 'a = array<'b>",
        Fails("'u. c<'u> => 'u", "c<'a>", "c<array<'b>>"),
    ),
    (
        "type rec r = {a: 'u. c<'u, 'u> => 'u}\nand c<'a, 'b> = {x: 'a} constraint 'a = 'b",
        Accepts,
    ),
    (
        "type rec r = {a: 'u 'v. c<'u, 'v> => 'u}\nand c<'a, 'b> = {x: 'a} constraint 'a = 'b",
        Fails("'u 'v. c<'u, 'v> => 'u", "c<'a, 'b>", "c<'c, 'c>"),
    ),
    (
        "type rec r<'p> = {a: 'u. c<'u, 'p> => 'u}\nand c<'a, 'b> = {x: 'a} constraint 'a = 'b",
        Fails("'u. c<'u, 'p> => 'u", "c<'a, 'b>", "c<'c, 'c>"),
    ),
    (
        "type rec v = A(c<int>) | B(c<string>)\nand c<'a> = {x: 'a} constraint 'a = array<'b>",
        Fails("c<int>", "c<int>", "c<array<'a>>"),
    ),
    (
        "type rec c<'a> = {x: c<int>} constraint 'a = array<'b>",
        Fails("c<int>", "c<int>", "c<array<'a>>"),
    ),
    (
        "type rec c<'a> = {x: c<'a>} constraint 'a = array<'b>",
        Accepts,
    ),
    (
        "type t<'a> = {x: 'a}\nconstraint 'a = int\nconstraint 'a = string",
        Inconsistent("constraint 'a = string"),
    ),
    (
        "type t<'a, 'b> = {x: 'a} constraint 'a = array<'b> constraint 'b = int constraint 'a = array<string>",
        Inconsistent("constraint 'a = array<string>"),
    ),
    (
        "type t<'a> = array<'a> constraint 'a = (int, 'a)",
        Inconsistent("constraint 'a = (int, 'a)"),
    ),
    (
        "type t<'a> = {x: ('a as 'q, int as 'q)} constraint 'a = string",
        Inconsistent("constraint 'a = string"),
    ),
    (
        "type t<'a, 'b> = {x: 'a, y: 'b} constraint 'a = ('b, 'c) constraint 'b = array<'c>",
        Accepts,
    ),
    (
        "type t<'a, 'b, 'c> = {x: 'a} constraint 'a = ('b, 'c) constraint 'b = 'c",
        Accepts,
    ),
    (
        "type i<'a> = 'a\ntype rec r = {a: c<i<array<int>>>, b: c<i<int>>}\nand c<'a> = {x: 'a} constraint 'a = array<'b>",
        Fails("c<i<int>>", "c<i<int>>", "c<array<'a>>"),
    ),
    (
        "type rec r = {a: c<u>, b: c<w>}\nand u = array<int>\nand w = int\nand c<'a> = {x: 'a} constraint 'a = array<'b>",
        Fails("c<w>", "c<w>", "c<array<'a>>"),
    ),
    (
        "type rec r = {a: (int, ~l: c<int>) => int}\nand c<'a> = {x: 'a} constraint 'a = array<'b>",
        Fails("(int, ~l: c<int>) => int", "c<int>", "c<array<'a>>"),
    ),
    (
        "type c<'a> = {x: 'a} constraint 'a = array<'b>\ntype d<'p> = {y: c<'p>}\ntype rec e = {z: d<int>}",
        Refuses,
    ),
    (
        "type c<'a> = {x: 'a} constraint 'a = array<'b>\ntype d<'p> = {y: c<'p>}\ntype e = {z: d<array<int>>}",
        Accepts,
    ),
    (
        "type rec t<'a> = {x: 'a} constraint 'a = u\nand u = array<int>\nand s = {f: t<array<int>>, g: t<array<string>>}",
        Fails("t<array<string>>", "t<array<string>>", "t<u>"),
    ),
];

#[test]
fn constraints_and_uses_have_ocamls_answers() {
    answers(PROGRAMS);
}

/// OCaml refuses each at `t2<int..>`; today's checker accepts all of them
/// (docs/CHECKER_DEPARTURES.md, "A constraint that is an abbreviation").
/// When it is fixed, this list goes to [`PROGRAMS`] and `Tally::excluded`
/// goes away.
const OLD_ACCEPTS: &[(&str, &str, &str, &str)] = &[
    (
        "type rec t1 = {x: t2<int>}\nand t2<'p0> = array<'p0> constraint 'p0 = t0\nand t0 = bool",
        "t2<int>",
        "t2<int>",
        "t2<t0>",
    ),
    (
        "type rec t0 = bool\nand t1 = t2<int, unit>\nand t2<'p0, 'p1> = ('p1, (t0 as 'p0))",
        "t2<int, unit>",
        "t2<int, unit>",
        "t2<t0, 'a>",
    ),
];

#[test]
fn todays_checker_accepts_a_constraint_that_is_an_abbreviation() {
    for &(text, at, left, right) in OLD_ACCEPTS {
        let mut side = NewSide::new();
        fails(&mut side, text, at, left, right);
        assert!(matches!(old_judge(text), Verdict::Accepted(_)), "{text}");
    }
}

/// The new checker refuses `text` with `Constraint_failed` at `at` and with
/// these two types.
fn fails(side: &mut NewSide, text: &str, at: &str, left: &str, right: &str) {
    let (result, arena) = side.check_with_arena(text);
    assert_eq!(result, Err(Stop::Error), "{text}");
    let error = side.decls.error.expect(text);
    let loc = LocIdx(error.loc);
    let range = arena.loc_start(loc).cnum as usize..arena.loc_end(loc).cnum as usize;
    assert_eq!(&text[range], at, "{text}");
    assert_eq!(error.kind, DeclErrorKind::ConstraintFailed, "{text}");
    let types = printed(side, [error.left, error.right]);
    assert_eq!(types, [left, right], "{text}");
}

/// n parameters each with a constraint; n uses, in one member and in n;
/// a use that fails after n that do not; n declarations that use one.
#[test]
fn constraints_are_linear() {
    const C: &str = "c<'a> = {x: 'a} constraint 'a = array<'b>";
    let join = |n: usize, element: &dyn Fn(usize) -> String, between: &str| {
        (0..n).map(element).collect::<Vec<_>>().join(between)
    };
    linear(
        "n constraints",
        |n| {
            let params = join(n, &|at| format!("'p{at}"), ", ");
            let written = join(n, &|at| format!("constraint 'p{at} = array<'q{at}>"), " ");
            format!("type t<{params}> = {{x: int}} {written}")
        },
        true,
        60,
    );
    linear(
        "n constraints on one parameter",
        |n| {
            format!(
                "type t<'a> = {{x: 'a}} {}",
                "constraint 'a = array<int> ".repeat(n)
            )
        },
        true,
        60,
    );
    linear(
        "n uses in one type",
        |n| {
            format!(
                "type rec r = {{f: ({})}} and {C}",
                vec!["c<array<int>>"; n].join(", ")
            )
        },
        true,
        80,
    );
    linear(
        "n uses in n fields",
        |n| {
            let fields = join(n, &|at| format!("f{at}: c<array<int>>"), ", ");
            format!("type rec r = {{{fields}}} and {C}")
        },
        true,
        80,
    );
    linear(
        "n uses and one that fails",
        |n| {
            let fields = join(n, &|at| format!("f{at}: c<array<int>>"), ", ");
            format!("type rec r = {{{fields}, last: c<int>}} and {C}")
        },
        false,
        120,
    );
    linear(
        "n variables, each in a use",
        |n| {
            let params = join(n, &|at| format!("'p{at}"), ", ");
            let uses = join(n, &|at| format!("c<array<'p{at}>>"), ", ");
            format!("type rec r<{params}> = {{f: ({uses})}} and {C}")
        },
        true,
        120,
    );
    linear(
        "uses nested n deep",
        |n| {
            format!(
                "type rec r = {{f: {}int{}}} and {C}",
                "c<array<".repeat(n),
                ">>".repeat(n)
            )
        },
        true,
        80,
    );
    linear(
        "a group each using the next",
        |n| {
            let each = |at: usize| {
                format!(
                    "t{at}<'a> = {{x: t{}<'a>}} constraint 'a = array<'b>",
                    (at + 1) % n
                )
            };
            format!("type rec {}", join(n, &each, " and "))
        },
        true,
        150,
    );
    linear(
        "n later declarations",
        |n| {
            format!(
                "type {C}\n{}",
                join(
                    n,
                    &|at| format!("type u{at}<'q> = {{x: c<array<'q>>}}"),
                    "\n"
                )
            )
        },
        true,
        150,
    );
}
