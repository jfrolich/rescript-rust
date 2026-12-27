//! Tests of slice R5a-8 (CHECKER_REWRITE 10.21): constraints on type
//! parameters. The fixed programs carry the answers of an OCaml built from
//! `compiler/`: its verdict and, for an error, the text at its location and
//! the types it names.

use super::outside::NoOutside;
use super::decl::DeclErrorKind;
use super::decl_oracle::*;
use super::expand::{ExpandMode, PLAIN_PARAMS, PROJECTS};
use super::graph::{ARROW, CONSTR, NONE, Node, TUPLE, Ty, VAR};
use super::name_table::Name;
use super::r5a3_tests::{linear, run};
use super::{Stop, decl::PREDEFINED};
use crate::parse_arena::LocIdx;

/// What OCaml answers for a program.
#[derive(Clone, Copy, Debug)]
enum Answer {
    Accepts,
    /// "Type _ should be an instance of _" (`Constraint_failed`): the text at
    /// the location and the two types.
    Fails(&'static str, &'static str, &'static str),
    /// "In the definition of _, type _ should be _" (`Parameters_differ`):
    /// the text at the location and the three names.
    Differs(&'static str, &'static str, &'static str, &'static str),
    /// "The type constraints are not consistent": the text at the location.
    Inconsistent(&'static str),
    /// Any other error, which the new checker does not describe.
    Refuses,
}
use Answer::{Accepts, Differs, Fails, Inconsistent, Refuses};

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
            Fails(at, ..) | Differs(at, ..) | Inconsistent(at) => {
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
                } else if let Differs(_, definition, left, right) = answer {
                    assert_eq!(error.kind, DeclErrorKind::ParametersDiffer, "{text}");
                    let name = side.decls.rows[error.definition as usize].name;
                    assert_eq!(side.scopes.names.text(name), definition, "{text}");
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
    (
        "type rec t1 = {x: t2<int>}\nand t2<'p0> = array<'p0> constraint 'p0 = t0\nand t0 = bool",
        Fails("t2<int>", "t2<int>", "t2<t0>"),
    ),
    (
        "type rec t0 = bool\nand t1 = t2<int, unit>\nand t2<'p0, 'p1> = ('p1, (t0 as 'p0))",
        Fails("t2<int, unit>", "t2<int, unit>", "t2<t0, 'a>"),
    ),
    (
        "type rec t0 = {x: t1<string>} and t1<'p0> = int constraint 'p0 = int",
        Fails("t1<string>", "t1<string>", "t1<int>"),
    ),
    (
        "type rec t0 = C(t1<string>) and t1<'p0> = int constraint 'p0 = int",
        Fails("t1<string>", "t1<string>", "t1<int>"),
    ),
    (
        "type rec t0 = array<t1<string>> and t1<'p0> = int constraint 'p0 = int",
        Fails("array<t1<string>>", "t1<string>", "t1<int>"),
    ),
    (
        "type rec t1<'p0> = int constraint 'p0 = int and t0 = {x: t1<string>}",
        Fails("t1<string>", "t1<string>", "t1<int>"),
    ),
];

/// A constraint over a use of a constrained abbreviation: of the type itself,
/// which leaves an argument no expansion reads, and of another of the group,
/// whose own constraint then holds for the variables of this one
/// (`Decls::settle_parameters`).
const USES_IN_CONSTRAINTS: &[(&str, Answer)] = &[
    (
        "type rec t0<'a, 'b> = int constraint 'a = t0<'b, 'x>\ntype u = t0<int, string>",
        Refuses,
    ),
    (
        "type rec t0<'a, 'b> = int constraint 'a = t0<'b, 'x>\ntype u = t0<int, int>",
        Refuses,
    ),
    (
        "type rec t0<'a, 'b> = array<'b> constraint 'a = t0<'b, 'x>\ntype u = t0<array<string>, string>",
        Refuses,
    ),
    (
        "type rec t0<'a, 'b> = array<'b> constraint 'a = t0<'x, 'b>\ntype u = t0<array<string>, string>",
        Accepts,
    ),
    (
        "type rec t0<'a, 'b> = int constraint 'a = t0<array<'b>, 'x>\ntype u = t0<int, string>",
        Refuses,
    ),
    (
        "type rec t0<'a> = array<'x> constraint 'a = t0<'x>",
        Refuses,
    ),
    // The body names a variable that no parameter gives.
    (
        "type rec t0<'a> = option<'x> constraint 'a = t0<'x>",
        Refuses,
    ),
    (
        "type rec t0<'a> = array<'x> constraint 'a = array<t0<'x>>",
        Refuses,
    ),
    (
        "type rec t0<'a> = {x: 'x} constraint 'a = t0<'x>",
        Accepts,
    ),
    (
        "type rec t1<'a> = int constraint 'a = ('x, 'y) and t2 = t1<t2>",
        Refuses,
    ),
    // Expansions while a group is open.
    (
        "type p1<'a, 'b> = 'a\ntype un<'a, 'b> = p1<'a, (int as 'a)>\ntype m<'a, 'b> = int constraint 'a = 'b\ntype rec t0<'a> = (un<'a, int> as 'a)",
        Accepts,
    ),
    (
        "type p1<'a, 'b> = 'a\ntype un<'a, 'b> = p1<'a, (int as 'a)>\ntype m<'a, 'b> = int constraint 'a = 'b\ntype rec t0<'a> = (un<'a, t0<'a>> as 'a)",
        Accepts,
    ),
    (
        "type p1<'a, 'b> = 'a\ntype un<'a, 'b> = p1<'a, (int as 'a)>\ntype m<'a, 'b> = int constraint 'a = 'b\ntype rec t0<'a> = array<(un<'a, 'a> as 'a)>",
        Accepts,
    ),
    (
        "type p1<'a, 'b> = 'a\ntype un<'a, 'b> = p1<'a, (int as 'a)>\ntype m<'a, 'b> = int constraint 'a = 'b\ntype rec t0<'a> = m<'a, int>",
        Accepts,
    ),
    (
        "type p1<'a, 'b> = 'a\ntype un<'a, 'b> = p1<'a, (int as 'a)>\ntype m<'a, 'b> = int constraint 'a = 'b\ntype rec t0<'a> = m<'a, 'a>",
        Accepts,
    ),
    (
        "type rec t<'a, 'b> = array<'b> constraint 'a = t<'x, int>\ntype u<'q> = {a: t<array<'q>, 'q>}",
        Accepts,
    ),
    // The argument is `array<int>`, as `t<'x, int>` is, but not the use.
    (
        "type rec t<'a, 'b> = array<'b> constraint 'a = t<'x, int>\ntype u = t<array<int>, string>",
        Refuses,
    ),
    (
        "type rec t<'a, 'b> = array<'b> constraint 'a = t<'x, 'b>\ntype u<'q> = {a: t<array<'q>, 'q>}",
        Accepts,
    ),
    (
        "type rec t<'a, 'b> = array<'b> constraint 'a = t<'x, 'b>\ntype u<'q> = {a: t<'q, 'q>}",
        Refuses,
    ),
    (
        "type rec t<'a, 'b> = array<'b> constraint 'a = t<'x, 'b>\ntype u<'q, 'r> = {a: t<'q, 'r>}",
        Accepts,
    ),
    (
        "type rec t<'a> = int constraint 'a = t<'x>\ntype u = {a: t<int>}",
        Accepts,
    ),
    (
        "type rec t<'a> = int constraint 'a = t<'x>\ntype u = array<t<int>>",
        Accepts,
    ),
    (
        "type rec t<'a> = int constraint 'a = t<'x>\ntype u = {a: t<t<int>>}",
        Accepts,
    ),
    (
        "type p<'a, 'b> = ('a as 'b)\ntype u = p<array<p<int, int>>, array<p<int, int>>>",
        Accepts,
    ),
    (
        "type p<'a, 'b> = ('a as 'b)\ntype u = p<array<int>, array<int>>",
        Accepts,
    ),
    (
        "type rec t0<'p0, 'q> = int constraint 'p0 = t1<'q> and t1<'p0> = int constraint 'p0 = int and r = {x: t0<int, string>}",
        Refuses,
    ),
    (
        "type rec t0<'p0, 'q> = {a: 'q} constraint 'p0 = t1<'q> and t1<'p0> = int constraint 'p0 = int",
        Accepts,
    ),
    (
        "type rec t0<'p0, 'q> = array<'q> constraint 'p0 = t1<'q> and t1<'p0> = int constraint 'p0 = int and r = {x: t0<int, int>}",
        Accepts,
    ),
    (
        "type rec t0<'p0, 'q> = array<'p0> constraint 'p0 = t1<'q> and t1<'p0> = int constraint 'p0 = int",
        Refuses,
    ),
    (
        "type t1<'p0> = int constraint 'p0 = int\ntype rec t0<'p0> = C1_0(int, 'p0) constraint 'p0 = t1<'x1>",
        Accepts,
    ),
    (
        "type rec t<'a> = int constraint 'a = t<'x>\ntype u<'q> = {a: t<int>, b: 'q}",
        Accepts,
    ),
    (
        "type rec t<'a> = int constraint 'a = t<'x>\ntype rec u = {a: t<int>, b: v} and v = array<t<int>>",
        Accepts,
    ),
    (
        "type rec t0<'p0> = int constraint 'p0 = int and t1<'p0> = C1_0(int, 'p0) constraint 'p0 = t0<'x1>",
        Refuses,
    ),
    (
        "type rec t<'a> = int constraint 'a = t<'x>\ntype u = t<int>",
        Accepts,
    ),
    (
        "type rec t<'a> = int constraint 'a = t<'x>\ntype u = t<t<t<int>>>",
        Accepts,
    ),
    (
        "type rec t<'a> = int constraint 'a = t<'x>\ntype rec u = t<t<int>> and v = {a: t<u>}",
        Accepts,
    ),
    (
        "type rec t<'a> = int constraint 'a = t<array<'x>>\ntype u = t<int>",
        Refuses,
    ),
    (
        "type rec t<'a> = int constraint 'a = t<'x>\ntype u = t<string>",
        Refuses,
    ),
    (
        "type rec t<'a, 'b> = array<'b> constraint 'a = t<'x, 'b>\ntype u = t<array<string>, string>",
        Accepts,
    ),
    (
        "type rec t<'a, 'b> = array<'b> constraint 'a = t<'x, 'b>\ntype u = t<array<int>, string>",
        Refuses,
    ),
    (
        "type rec t<'a> = {x: int} constraint 'a = t<'x>\ntype u = t<t<int>>",
        Refuses,
    ),
    (
        "type rec t<'a> = int constraint 'a = s<'x> and s<'a> = int constraint 'a = t<'x>\ntype u = t<int>",
        Refuses,
    ),
    (
        "type rec t0<'p0> = int constraint 'p0 = t1<'x0>\nand t1<'p0> = int constraint 'p0 = int\ntype u = t0<int>",
        Accepts,
    ),
    (
        "type rec t0<'p0> = 'p0 constraint 'p0 = int constraint 'p0 = t0<'x0>",
        Accepts,
    ),
    (
        "type rec t0<'p0, 'q> = int constraint 'p0 = t1<'q> and t1<'p0> = int constraint 'p0 = int\ntype u = t0<int, string>",
        Refuses,
    ),
    (
        "type rec t0<'p0, 'q> = array<'q> constraint 'p0 = t1<'q> and t1<'p0> = int constraint 'p0 = int\ntype u = t0<int, string>",
        Refuses,
    ),
    (
        "type rec t0<'p0> = {a: int} constraint 'p0 = t1<'x> and t1<'p0> = int constraint 'p0 = int\ntype u = t0<int>",
        Accepts,
    ),
    (
        "type rec t0<'p0> = {a: int} constraint 'p0 = t1<'x> and t1<'p0> = int constraint 'p0 = int\ntype u = t0<string>",
        Refuses,
    ),
    (
        "type rec t0<'p0> constraint 'p0 = array<t1<'x>> and t1<'p0> = int constraint 'p0 = array<'y>\ntype u = t0<string>",
        Refuses,
    ),
    (
        "type rec t0<'p0> = int constraint 'p0 = t1<'x> and t1<'p0> = int constraint 'p0 = array<'y>\ntype u = t0<int>",
        Refuses,
    ),
    (
        "type rec t1<'p0> = int constraint 'p0 = int and t0<'p0> = int constraint 'p0 = t1<'x>\ntype u = t0<int>",
        Accepts,
    ),
    (
        "type rec t0<'p0, 'q> = array<'q> constraint 'p0 = t1<'q> and t1<'p0> = {a: int} constraint 'p0 = int\ntype u = t0<t1<int>, string>",
        Refuses,
    ),
    (
        "type rec t0<'p0> = int constraint 'p0 = t1<array<'x>> and t1<'p0> = int constraint 'p0 = array<int>\ntype u = t0<string>",
        Refuses,
    ),
    (
        "type rec t0<'p0> = int constraint 'p0 = t1<string> and t1<'p0> = int constraint 'p0 = int\ntype u = t0<string>",
        Refuses,
    ),
    // The variable of the body is all an abbreviation leaves of the parameter.
    (
        "type s<'p> = 'p\ntype t<'p> = 'y constraint 'p = s<'y>\ntype u = (t<int> as 'k, bool as 'k)",
        Refuses,
    ),
    (
        "type s<'p> = 'p\ntype t<'p> = 'y constraint 'p = s<'y>\ntype u = (t<int> as 'k, int as 'k)",
        Accepts,
    ),
    (
        "type s<'p> = 'p\ntype t<'p> = array<'y> constraint 'p = s<s<'y>>\ntype u = (t<int> as 'k, array<bool> as 'k)",
        Refuses,
    ),
    (
        "type fst<'p, 'q> = 'p\ntype t<'p> = 'y constraint 'p = array<fst<'y, int>>\ntype u = (t<array<int>> as 'k, bool as 'k)",
        Refuses,
    ),
    // A variable of the body that a use in a parameter binds is one while the
    // body is checked, and what it was bound to afterwards.
    (
        "type rec t<'p> = 'y constraint 'p = s<'y> and s<'p> = string constraint 'p = int",
        Refuses,
    ),
    (
        "type rec t<'p> = array<'y> constraint 'p = s<'y> and s<'p> = string constraint 'p = int",
        Refuses,
    ),
    (
        "type rec t<'p> = {q: 'y} constraint 'p = s<'y> and s<'p> = string constraint 'p = int",
        Refuses,
    ),
    (
        "type rec t<'p> = 'y constraint 'p = s<'y> and s<'p> = {m: int} constraint 'p = int",
        Accepts,
    ),
    (
        "type rec t<'p> = array<'y> constraint 'p = s<'y> and s<'p> = {m: int} constraint 'p = int",
        Accepts,
    ),
    (
        "type rec t<'p> = {q: 'y} constraint 'p = s<'y> and s<'p> = {m: int} constraint 'p = int",
        Accepts,
    ),
    (
        "type rec t<'p> = 'y constraint 'p = s<'y> and s<'p> = int constraint 'p = int",
        Accepts,
    ),
    (
        "type rec t<'p> = array<'y> constraint 'p = s<'y> and s<'p> = int constraint 'p = int",
        Accepts,
    ),
    (
        "type rec t<'p> = {q: 'y} constraint 'p = s<'y> and s<'p> = int constraint 'p = int",
        Accepts,
    ),
    (
        "type rec s<'p> = string constraint 'p = int and t<'p> = array<'y> constraint 'p = s<'y>",
        Refuses,
    ),
    (
        "type rec t<'p> = array<'y> constraint 'p = (s<'y>, int) and s<'p> = string constraint 'p = int",
        Refuses,
    ),
    (
        "type rec t<'p, 'q> = 'y constraint 'p = s<'y> constraint 'q = int and s<'p> = string constraint 'p = int",
        Refuses,
    ),
    (
        "type rec t<'p> = 'y constraint 'p = s<'y> and s<'p> = int constraint 'p = t<'z>",
        Refuses,
    ),
    (
        "type rec t<'p> = array<'y> constraint 'p = s<'y> and s<'p> = int constraint 'p = int\ntype u = (t<int> as 'k, array<int> as 'k)",
        Accepts,
    ),
    (
        "type rec t<'p> = array<'y> constraint 'p = s<'y> and s<'p> = int constraint 'p = int\ntype u = (t<int> as 'k, array<bool> as 'k)",
        Refuses,
    ),
    (
        "type rec t<'p> = array<'y> constraint 'p = (s<'y>, 'y) and s<'p> = string constraint 'p = int\ntype u = (t<(string, int)> as 'k, array<int> as 'k)",
        Accepts,
    ),
    (
        "type rec t<'p> = array<'y> constraint 'p = (s<'y>, 'y) and s<'p> = string constraint 'p = int\ntype u = (t<(string, int)> as 'k, array<bool> as 'k)",
        Refuses,
    ),
    // A type that names itself in its constraint wants a type there.
    (
        "type rec t<'p> = {m: int} constraint 'p = t<'x>\ntype u<'q> = {a: t<'q>}",
        Refuses,
    ),
];

#[test]
fn uses_in_constraints_have_ocamls_answers() {
    for &(text, answer) in USES_IN_CONSTRAINTS {
        let new = NewSide::new().judge(text);
        let accepted = matches!(answer, Accepts);
        assert_eq!(matches!(new, Verdict::Accepted(_)), accepted, "{text}: {new:?}");
    }
}

#[test]
fn constraints_and_uses_have_ocamls_answers() {
    answers(PROGRAMS);
}

/// Abbreviations that double their argument: a type is a part once, however
/// many ways lead to it.
#[test]
fn a_constraint_through_doubling_abbreviations() {
    let chain = |n: usize, each: &dyn Fn(usize) -> String| {
        let mut out = "type p0<'a> = ('a, 'a)\n".to_string();
        for at in 1..n {
            out.push_str(&format!("type p{at}<'a> = {}\n", each(at - 1)));
        }
        out + &format!("type t<'a> = 'x constraint 'a = p{}<'x>", n - 1)
    };
    let shared = chain(40, &|below| format!("p{below}<('a, 'a)>"));
    let judged = NewSide::new().judge(&shared);
    assert!(matches!(judged, Verdict::Accepted(_)), "{judged:?}");
    // Two uses are two types, in OCaml too: 2 to the n. Below the limit the
    // unit is accepted; above it today's checker answers, which accepts it.
    let twice = |below: usize| format!("(p{below}<'a>, p{below}<'a>)");
    let judged = NewSide::new().judge(&chain(10, &twice));
    assert!(matches!(judged, Verdict::Accepted(_)), "{judged:?}");
    let judged = NewSide::new().judge(&chain(24, &twice));
    assert_eq!(judged, Verdict::Declined(super::Declined::ExpansionLimit));
}

/// "The type abbreviation t2 is cyclic", at its declaration
/// (docs/CHECKER_DEPARTURES.md, I). The first is OCaml's answer. On the
/// second OCaml overflows its stack, and the text is chosen: that of the
/// first. Today's checker refuses both, the second as a cycle in `t1`.
#[test]
fn a_constraint_that_leads_back_is_cyclic() {
    for argument in ["t2", "int"] {
        let text = format!("type rec t1<'p0> = 'p0 constraint 'p0 = t2 and t2 = t1<{argument}>");
        let mut side = NewSide::new();
        let (result, arena) = side.check_with_arena(&text);
        assert_eq!(result, Err(Stop::Error), "{text}");
        assert_eq!(old_judge(&text), Verdict::Rejected, "{text}");
        let error = side.decls.error.expect(&text);
        assert_eq!(error.kind, DeclErrorKind::RecursiveAbbrev, "{text}");
        let loc = LocIdx(error.loc);
        let range = arena.loc_start(loc).cnum as usize..arena.loc_end(loc).cnum as usize;
        assert_eq!(text[range], format!("and t2 = t1<{argument}>"));
        assert_eq!(print(&mut side, error.left, &mut Vec::new()), "t2");
    }
}

/// Generated groups with written constraints (`generate_constrained`):
/// today's checker gives the same signature or refuses too, but for the
/// classes the tally counts. OCaml has judged all of these seeds.
#[test]
fn generated_constraints_agree_with_todays_checker() {
    let tally = run(0..5000, &generate_constrained, Refusals::OfAnySlice);
    println!("constraints: {tally:?}");
    assert_eq!(
        tally,
        Tally {
            accepted: 1983,
            refused: 2986,
            refused_later: 0,
            shared: 0,
            spelled: 3,
            // A parameter that holds itself, with new arguments each time:
            // parts without end (10.21, decision 74). OCaml and today's checker
            // refuse all of them.
            declined: 28,
            mutual: 54,
            mutual_accepted: 18
        }
    );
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
        26,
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
        // 1 of them the end of the unit: the use marked with the type `r`.
        43 + 1,
    );
    linear(
        "n uses in n fields",
        |n| {
            let fields = join(n, &|at| format!("f{at}: c<array<int>>"), ", ");
            format!("type rec r = {{{fields}}} and {C}")
        },
        true,
        // Two of them bind the label (`Decls::bind_members`).
        // 3 of them the end of the unit: the use, and the label twice.
        50 + 3,
    );
    linear(
        "n uses and one that fails",
        |n| {
            let fields = join(n, &|at| format!("f{at}: c<array<int>>"), ", ");
            format!("type rec r = {{{fields}, last: c<int>}} and {C}")
        },
        false,
        42,
    );
    linear(
        "n variables, each in a use",
        |n| {
            let params = join(n, &|at| format!("'p{at}"), ", ");
            let uses = join(n, &|at| format!("c<array<'p{at}>>"), ", ");
            format!("type rec r<{params}> = {{f: ({uses})}} and {C}")
        },
        true,
        // 1 of them the end of the unit: the use.
        56 + 1,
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
        33,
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
        // 5 of them the end of the unit: the type and its use marked, the type asked,
        // and it and the label for a name in JavaScript.
        134 + 5,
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
        // One asks `Decls::leads_back`, 4 are the end of the unit and 1 the item.
        78 + 5,
    );
    // The two walks for the error of a refused group: for a cycle, then for a
    // use with other parameters.
    linear(
        "an irregular chain of n",
        |n| {
            let each = |at: usize| match at + 1 == n {
                true => format!("t{at}<'a> = g<t0<array<'a>>>"),
                false => format!("t{at}<'a> = g<t{}<'a>>", at + 1),
            };
            format!("type g<'a> = int\ntype rec {}", join(n, &each, " and "))
        },
        false,
        160,
    );
    linear(
        "an irregular group whose expansions double",
        |n| {
            let each = |at: usize| match at + 1 == n {
                true => format!("t{at}<'a> = g<t0<array<'a>>>"),
                false => format!("t{at}<'a> = g<(t{next}<'a>, t{next}<'a>)>", next = at + 1),
            };
            format!("type g<'a> = int\ntype rec {}", join(n, &each, " and "))
        },
        false,
        230,
    );
    const E: &str = "type e<'a> = 'b constraint 'a = array<'b>";
    linear(
        "expansions of n uses",
        |n| {
            let fields = join(n, &|at| format!("f{at}: (e<array<int>> as 'x{at}, int as 'x{at})"), ", ");
            format!("{E}\ntype r = {{{fields}}}")
        },
        true,
        // 1 of them the end of the unit.
        156 + 1,
    );
    linear(
        "expansions nested n deep",
        |n| {
            let nested = format!("{}int{}", "e<array<".repeat(n), ">>".repeat(n));
            format!("{E}\ntype r = {{f: ({nested} as 'x, int as 'x)}}")
        },
        true,
        78,
    );
    linear(
        "expansions nested n deep, in a group",
        |n| {
            let nested = format!("{}int{}", "e<array<".repeat(n), ">>".repeat(n));
            format!("{E}\ntype rec r = {{f: ({nested} as 'x, s as 'x)}} and s = int")
        },
        true,
        166,
    );
    linear(
        "n abbreviations each using the next",
        |n| {
            let each = |at: usize| match at + 1 == n {
                true => format!("t{at}<'a> = 'b constraint 'a = array<'b>"),
                false => format!("t{at}<'a> = t{}<'a> constraint 'a = array<'b>", at + 1),
            };
            format!("type rec {}", join(n, &each, " and "))
        },
        true,
        // 5 of them the end of the unit, as for a group.
        215 + 5,
    );
    const S: &str = "s<'q> = int constraint 'q = array<'r>";
    linear(
        "n uses in the parameters",
        |n| {
            let uses = join(n, &|at| format!("s<array<'x{at}>>"), ", ");
            format!("type rec t<'p> = {{x: int}} constraint 'p = ({uses}) and {S}")
        },
        true,
        100,
    );
    linear(
        "n uses in the parameters that bind a variable",
        |n| {
            let uses = join(n, &|at| format!("s<'x{at}>"), ", ");
            format!("type rec t<'p> = {{x: int}} constraint 'p = ({uses}) and {S}")
        },
        true,
        100,
    );
    linear(
        "uses in a parameter nested n deep",
        |n| {
            let nested = format!("{}'x{}", "s<array<".repeat(n), ">>".repeat(n));
            format!("type rec t<'p> = {{x: int}} constraint 'p = {nested} and {S}")
        },
        true,
        100,
    );
    linear(
        "n variables below a parameter",
        |n| {
            let variables = join(n, &|at| format!("'q{at}"), ", ");
            format!("type t<'a> = {{x: ({variables})}} constraint 'a = ({variables})\ntype u = t<({})>", vec!["int"; n].join(", "))
        },
        true,
        63,
    );
    linear(
        "a parameter n deep",
        |n| {
            let nested = format!("{}'b{}", "array<".repeat(n), ">".repeat(n));
            format!("type t<'a> = 'b constraint 'a = {nested}\ntype u = t<{}>", nested.replace("'b", "int"))
        },
        true,
        59,
    );
}

/// A variable of the body that a use in a parameter binds: the types of the
/// body are compared with each type of the parameters that has such a use.
/// One type in the body: linear in the uses, as OCaml. A type for each use:
/// the product, as OCaml, whose `check` compares each (typedecl.ml:1217-1221).
#[test]
fn variables_bound_in_parameters_are_compared_with_the_body_alone() {
    let steps = |n: usize, fields: usize| {
        let field = (0..fields)
            .map(|at| format!("m{at}: 'x{at}"))
            .collect::<Vec<_>>()
            .join(", ");
        let uses = (0..n)
            .map(|at| format!("s<'x{at}>"))
            .collect::<Vec<_>>()
            .join(", ");
        let text = format!(
            "type rec t<'p> = {{{field}}} constraint 'p = ({uses}) and s<'q> = int constraint 'q = int"
        );
        let mut side = NewSide::new();
        let count = super::steps::scope(|| _ = side.check(&text).unwrap());
        println!("{n} uses, {fields} fields: {count}");
        count
    };
    let (small, large) = (steps(1_000, 1), steps(10_000, 1));
    assert!(
        large <= 11 * small && small <= 200 * 1_000,
        "{small} {large}"
    );
    let (small, large) = (steps(100, 100), steps(300, 300));
    assert!(
        large <= 10 * small && small <= 100 * 100 * 100,
        "{small} {large}"
    );
}

/// `type e<'a> = 'b constraint 'a = array<'b>` and others, from source, and
/// a node of the last declaration's type over the arguments `make` gives.
fn applied(
    text: &str,
    make: impl FnOnce(&mut NewSide) -> Vec<Ty>,
) -> (NewSide, u32, Ty) {
    let mut side = NewSide::new();
    side.check(text).unwrap();
    let arguments = make(&mut side);
    let type_index = side.decls.group;
    let ty = constructor(&mut side, type_index, &arguments);
    (side, type_index, ty)
}

fn constructor(side: &mut NewSide, type_index: u32, arguments: &[Ty]) -> Ty {
    let b = side.c.g.lists.len() as u32;
    side.c.g.lists.push(Ty(NONE));
    side.c.g.lists.extend_from_slice(arguments);
    let level = side.c.g.level;
    side.c.g.push(Node {
        head: CONSTR | (arguments.len() as u32) << 8,
        level,
        a: type_index,
        b,
    })
}

fn predefined(side: &mut NewSide, name: &str, arguments: &[Ty]) -> Ty {
    let at = PREDEFINED.iter().position(|row| row.name == name).unwrap();
    constructor(side, at as u32, arguments)
}

fn array_of(side: &mut NewSide, name: &str) -> Ty {
    let element = predefined(side, name, &[]);
    predefined(side, "array", &[element])
}

const ELEMENT: &str = "type e<'a> = 'b constraint 'a = array<'b>";

/// `expand.rs`: the expansion of a use is the part of its argument, that
/// node; two uses share nothing.
#[test]
fn an_expansion_takes_the_part_of_the_argument() {
    let (mut side, type_index, int) = applied(ELEMENT, |side| vec![array_of(side, "int")]);
    assert_eq!(side.c.types.info(type_index).reserved & (PLAIN_PARAMS | PROJECTS), PROJECTS);
    let string = array_of(&mut side, "string");
    let string = constructor(&mut side, type_index, &[string]);
    for (use_, name) in [(int, "int"), (string, "string")] {
        let argument = side.c.child(side.c.g.nodes[use_.0 as usize], 0).unwrap();
        let element = side.c.child(side.c.g.nodes[argument.0 as usize], 0).unwrap();
        let head = side.c.expand_head(use_, ExpandMode::Unif).unwrap();
        assert_eq!(side.c.g.repr(head), element, "{name}");
        assert_eq!(print(&mut side, head, &mut Vec::new()), name);
    }
}

/// An argument that no annotation made fit is unified as OCaml does it: a
/// variable is bound to an instance of the parameter, another type clashes.
#[test]
fn an_expansion_of_no_instance_unifies() {
    let mut variable = Ty(NONE);
    let (mut side, type_index, use_) = applied(ELEMENT, |side| {
        variable = super::decl::variable(&mut side.c.g);
        vec![variable]
    });
    side.c.expand_head(use_, ExpandMode::Unif).unwrap();
    assert_eq!(print(&mut side, use_, &mut Vec::new()), "e<array<'a>>");
    let int = predefined(&mut side, "int", &[]);
    let clash = constructor(&mut side, type_index, &[int]);
    assert_eq!(side.c.expand_head(clash, ExpandMode::Safe), Ok(clash));
    assert!(side.c.expand_head(clash, ExpandMode::Unif).is_err());
}

/// `relate.rs`: `equal`, `moregeneral` and `matches` read a use through its
/// expansion.
#[test]
fn relations_read_a_constrained_use() {
    let (mut side, _, use_) = applied(ELEMENT, |side| vec![array_of(side, "int")]);
    let int = predefined(&mut side, "int", &[]);
    let string = predefined(&mut side, "string", &[]);
    assert!(side.c.equal(&mut NoOutside, false, &[use_], &[int]));
    assert!(!side.c.equal(&mut NoOutside, false, &[use_], &[string]));
    assert!(side.c.matches(&mut NoOutside, use_, int));
    assert!(!side.c.matches(&mut NoOutside, use_, string));
    assert!(side.c.moregeneral(&mut NoOutside, false, int, use_));
    assert!(!side.c.moregeneral(&mut NoOutside, false, string, use_));
}

/// `rows.rs`: the parameter that is a type makes the occurrence walk of an
/// equation strict below it (compiler/ml/ctype.ml:1517-1523), the one that is
/// a variable does not.
#[test]
fn a_constrained_parameter_is_entered_strictly() {
    let text = "type own\ntype k<'a, 'b> constraint 'a = (int, 'c)";
    let (mut side, k, _) = applied(text, |side| {
        let int = predefined(side, "int", &[]);
        vec![int, int]
    });
    assert!(side.c.types.constrained(k, 0));
    assert!(!side.c.types.constrained(k, 1));
    let own = k - 1;
    let pair = |side: &mut NewSide| {
        let (int, own) = (predefined(side, "int", &[]), constructor(side, own, &[]));
        let b = side.c.g.lists.len() as u32;
        side.c.g.lists.extend([int, own]);
        let level = side.c.g.level;
        side.c.g.push(Node { head: TUPLE | 2 << 8, level, a: 0, b })
    };
    let int = predefined(&mut side, "int", &[]);
    for (at, free) in [(0, false), (1, true)] {
        let pair = pair(&mut side);
        let mut arguments = [int, int];
        arguments[at] = pair;
        let use_ = constructor(&mut side, k, &arguments);
        assert_eq!(side.c.non_recursive_abbrev(own, use_), Ok(free), "{at}");
    }
}

/// `template.rs`: the instance of a declaration whose parameter has a
/// structure shares the parts of it with the body.
#[test]
fn an_instance_shares_the_parts_of_a_parameter() {
    let text = "type r<'a> = {x: 'b, y: 'a} constraint 'a = array<'b>";
    let mut side = NewSide::new();
    side.check(text).unwrap();
    let row = side.decls.row_of(side.decls.group);
    let members = side.decls.members[row.members as usize..][..2].to_vec();
    let mut copies = Vec::new();
    let mut elements = Vec::new();
    for _ in 0..2 {
        let ty = side.decls.types[members[0].types().start];
        let (x, result) = side.c.instance_label(false, ty, members[0].result, &mut copies);
        let result = side.c.g.repr(result);
        let node = side.c.g.nodes[result.0 as usize];
        let param = side.c.child(node, 0).unwrap();
        let param = side.c.g.repr(param);
        let param = side.c.g.nodes[param.0 as usize];
        let element = side.c.child(param, 0).unwrap();
        assert_eq!(side.c.g.repr(element), side.c.g.repr(x));
        elements.push(side.c.g.repr(x));
    }
    assert_ne!(elements[0], elements[1]);
}

/// The occurrence test (`expand.rs`, `unify.rs`) goes through the expansion:
/// a variable below an argument the abbreviation drops does not occur.
#[test]
fn a_dropped_argument_holds_nothing() {
    for (body, occurs) in [("int", false), ("array<'b>", true)] {
        let text = format!("type d<'a> = {body} constraint 'a = array<'b>");
        let mut variable = Ty(NONE);
        let (mut side, _, use_) = applied(&text, |side| {
            variable = super::decl::variable(&mut side.c.g);
            vec![predefined(side, "array", &[variable])]
        });
        assert_eq!(
            side.c.unify(&mut NoOutside, variable, use_).is_err(),
            occurs,
            "{body}"
        );
    }
}

/// The variance and injectivity of a parameter that is a type.
#[test]
fn the_properties_of_a_constrained_parameter() {
    let text = "type rec a<'a> = {x: 'b} constraint 'a = array<'b> and b<'a> = int constraint 'a = array<'b> and c<'a, 'b> = array<'b> constraint 'a = int";
    let mut side = NewSide::new();
    side.check(text).unwrap();
    let group = side.decls.group;
    let types = &side.c.types;
    for (at, plain) in [(0, false), (1, false), (2, false)] {
        assert_eq!(types.info(group + at).reserved & PLAIN_PARAMS != 0, plain);
    }
    let constrained = |at| [types.constrained(group + at, 0), types.constrained(group + at, 1)];
    assert_eq!(constrained(2), [true, false]);
    assert!(types.injective(group, 0));
    assert!(types.may_occur(group, 0));
    assert!(types.injective(group + 2, 1));
}

/// The kind of the error of a group whose recursion is not regular: OCaml
/// finds it before step 18, which refuses the same groups.
const IRREGULAR: &[(&str, Answer)] = &[
    (
        "type g<'a> = int\ntype rec t<'a> = (int as 'a, g<t<string>>)",
        Differs("type rec t<'a> = (int as 'a, g<t<string>>)", "t", "t<string>", "t<int>"),
    ),
    (
        "type g<'a> = int\ntype m<'a, 'b> = g<('a as 'b)>\ntype rec t<'a> = {f: m<g<u<'a>>, u<'a>>} and u<'a> = 'a",
        Differs("and u<'a> = 'a", "u", "u<'a>", "u<g<u<'a>>>"),
    ),
    (
        "type g<'a> = int\ntype rec t<'a> = g<u<t<int>>> and u<'b> = g<'b>",
        Differs("type rec t<'a> = g<u<t<int>>>", "u", "t<int>", "t<'a>"),
    ),
    (
        "type g<'a> = int\ntype rec t<'a> = g<u<'a>> and u<'b> = g<t<array<'b>>>",
        Differs("type rec t<'a> = g<u<'a>>", "u", "t<array<'a>>", "t<'a>"),
    ),
    (
        "type g<'a> = int\ntype c<'a> = int constraint 'a = array<'b>\ntype rec t<'a> = g<t<string>> constraint 'a = int",
        Differs("type rec t<'a> = g<t<string>> constraint 'a = int", "t", "t<string>", "t<int>"),
    ),
    (
        "type g<'a> = int\ntype rec t<'a, 'b> = g<t<'b, 'a>>",
        Differs("type rec t<'a, 'b> = g<t<'b, 'a>>", "t", "t<'b, 'a>", "t<'a, 'b>"),
    ),
    (
        "type g<'a> = int\ntype rec t<'a> = g<u<int>> and u<'b> = int constraint 'b = array<'c>",
        Fails("type rec t<'a> = g<u<int>>", "u<int>", "u<array<'c>>"),
    ),
    (
        "type g<'a> = int\ntype rec t<'a> = {x: t<string>} constraint 'a = int",
        Fails("t<string>", "t<string>", "t<int>"),
    ),
    // The use closes no cycle: its expansion has a clash.
    (
        "type rec t0<'p> = int and t2<'p> = t0<t2<int>> constraint 'p = array<'x>",
        Differs(
            "and t2<'p> = t0<t2<int>> constraint 'p = array<'x>",
            "t2",
            "t2<int>",
            "t2<array<'x>>",
        ),
    ),
];

#[test]
fn irregular_groups_have_ocamls_errors() {
    answers(IRREGULAR);
}

/// A use of a type whose constraint names the type, in its group and one
/// declaration later, with OCaml's answers. With the body `int` both sides are
/// `int` in the group, whatever the arguments, unless the use in the constraint
/// has a clash itself: the last, where `t<string, _>` asks `string` to be
/// `int`. Later the annotation unifies the arguments.
#[test]
fn uses_of_a_type_that_names_itself_have_ocamls_answers() {
    for (body, own, used, group, later) in [
        ("int", "t<'b, 'x>", "int, string", true, false),
        (
            "array<'b>",
            "t<'b, 'x>",
            "array<string>, string",
            false,
            false,
        ),
        ("array<'b>", "t<'b, 'x>", "array<int>, string", false, false),
        (
            "array<'b>",
            "t<'x, int>",
            "array<array<int>>, array<int>",
            false,
            false,
        ),
        (
            "int",
            "t<string, array<'x>>",
            "int, array<int>",
            false,
            false,
        ),
        ("int", "t<option<'x>, option<'x>>", "int, int", false, false),
        ("int", "t<'x, 'x>", "int, string", true, true),
        // The use in the constraint expands to a variable.
        ("'b", "t<option<'b>, 'x>", "int, int", false, false),
        ("'b", "t<string, 'x>", "int, int", false, false),
        ("'b", "t<string, 'x>", "string, string", true, true),
        ("'b", "t<array<'x>, 'x>", "array<int>, int", false, false),
        ("'b", "t<'x, 'y>", "int, string", false, false),
        ("'b", "t<'x, 'y>", "int, int", true, true),
    ] {
        for (between, accepted) in [(" and r = ", group), ("\ntype r = ", later)] {
            for used in [format!("t<{used}>"), format!("{{x: t<{used}>}}")] {
                let text =
                    format!("type rec t<'a, 'b> = {body} constraint 'a = {own}{between}{used}");
                let answer = NewSide::new().judge(&text);
                assert_eq!(
                    matches!(answer, Verdict::Accepted(_)),
                    accepted,
                    "{text}: {answer:?}"
                );
            }
        }
    }
}

/// OCaml refuses these ("contains a cycle", "is cyclic", the last with the
/// text at it) and the new checker
/// accepts them: the expansion of each is finite, and what OCaml meets is the
/// type its own unification left (docs/CHECKER_DEPARTURES.md, "Accepted
/// here"). Each has a use that shows its expansion.
#[test]
fn finite_expansions_ocaml_calls_a_cycle() {
    const BEFORE: &str = "type g<'a> = int\ntype i<'a> = 'a\ntype m<'a, 'b> = g<('a as 'b)>\ntype un<'a, 'b> = ('a as 'b)\ntype f<'a, 'b> = 'b constraint 'a = ('b, option<'c>)\n";
    for (group, use_, same) in [
        ("type rec t<'a> = (m<t<'a>, g<'a>> as 'a)", "t<int>", "int"),
        ("type rec t<'a> = m<m<t<'a>, i<'a>>, t<'a>>", "t<int>", "int"),
        ("type rec t = un<int, t>", "t", "int"),
        ("type rec t<'a> = un<array<'a>, t<'a>>", "t<int>", "array<int>"),
        ("type rec t = un<int, u> and u = un<int, t>", "u", "int"),
        ("type rec t<'a> = f<(int, option<int>), t<'a>>", "t<int>", "int"),
        // "Constraints are not satisfied in this type."
        ("type rec t<'a> = m<un<int, 'a>, u<'a>> and u<'a> = int", "t<int>", "int"),
    ] {
        for (same, accepted) in [(same, true), ("string", false)] {
            let text = format!("{BEFORE}{group}\ntype shown = ({use_} as 'x, {same} as 'x)");
            let answer = NewSide::new().judge(&text);
            assert_eq!(matches!(answer, Verdict::Accepted(_)), accepted, "{text}: {answer:?}");
        }
    }
}

/// The variables of a type whose name starts with `#` need not be deduced
/// (compiler/ml/typedecl.ml:1427-1431). OCaml accepts the first text only.
#[test]
fn a_type_with_a_hash_deduces_nothing() {
    let own = |name: &str| format!("type g<'a> = int\ntype {name}<'p> = array<'x> constraint 'p = g<'x>");
    for (name, accepted) in [("\\\"#t\"", true), ("t", false)] {
        let text = own(name);
        let answer = NewSide::new().judge(&text);
        assert_eq!(matches!(answer, Verdict::Accepted(_)), accepted, "{text}: {answer:?}");
    }
}

/// A variable that only a constraint on the own type names: refused, and not
/// as a cyclic type.
#[test]
fn a_constraint_on_the_own_type_is_no_cyclic_type() {
    for text in [
        "type rec t<'p> = array<'x> constraint 'p = t<'x>",
        "type rec t<'p> = array<'x> constraint 'p = array<t<'x>>",
    ] {
        let mut side = NewSide::new();
        assert_eq!(side.check(text), Err(Stop::Error), "{text}");
        assert_eq!(side.decls.error, None, "{text}");
    }
}

/// A use whose arguments give a variable to itself binds nothing: what an
/// earlier parameter was unified with can hold the variable of a later one
/// (`unify_var`, compiler/ml/ctype.ml:2757). OCaml's answers; the variable of the
/// body cannot be deduced.
#[test]
fn a_use_that_gives_a_variable_to_itself_ends() {
    for (text, accepted) in [
        ("type rec t<'p> = option<'y> constraint 'p = s<'y, 'y>\nand s<'p, 'q> = string constraint 'p = option<'q>", false),
        ("type rec s<'p, 'q> = string constraint 'p = option<'q>\nand t<'p> = {m: 'y} constraint 'p = s<'y, 'y>", false),
        ("type rec s<'p, 'q> = string constraint 'p = array<'q>\nand t<'p> = V(array<'y>) constraint 'p = s<'y, 'y>", false),
        ("type rec t<'p> = int constraint 'p = s<'y, 'y>\nand s<'p, 'q> = string constraint 'p = option<'q>", true),
    ] {
        let answer = NewSide::new().judge(text);
        assert_eq!(matches!(answer, Verdict::Accepted(_)), accepted, "{text}: {answer:?}");
    }
}

/// Two types of a polymorphic field that a constraint made one node are two in
/// its copy when a bound variable is below: still equal.
#[test]
fn a_polymorphic_field_with_a_shared_type() {
    let text = "type un<'a, 'b> = ('a as 'b)\ntype r = {m: 'u. un<array<'u>, array<'u>>}\ntype s<'x> = {f: 'u. un<('u, 'x) => option<'u>, ('u, 'x) => option<'u>>, g: 'x}";
    let answer = NewSide::new().judge(text);
    assert!(matches!(answer, Verdict::Accepted(_)), "{answer:?}");
}

/// Two arguments that are one constructor become one node also where the
/// parameters are settled, when every node is generic. OCaml's answers.
#[test]
fn settled_arguments_of_one_type() {
    for (text, accepted) in [
        ("type rec s<'p, 'q> = option<'q> constraint 'p = array<('z, 'z)>\nand t<'p, 'q> = 'y => 'y constraint 'p = s<array<(int, int)>, ('y, int)>", true),
        ("type rec s<'p> = string constraint 'p = 'z => 'z\nand t<'p> = array<int> => int constraint 'p = s<int => int>\ntype u = (t<string> as 'k, array<int> => int as 'k)", true),
        ("type rec s<'p> = int constraint 'p = 'z => 'z\nand t<'p> = {m: int} constraint 'p = s<bool => int>", true),
    ] {
        let answer = NewSide::new().judge(text);
        assert_eq!(matches!(answer, Verdict::Accepted(_)), accepted, "{text}: {answer:?}");
    }
}

/// Types whose constraints name each other: each can be read once another says
/// where it has a variable, which its other parameter does. OCaml's answers.
#[test]
fn constraints_that_name_each_other_in_a_ring() {
    let pair = "constraint 'p = ('x, 'x)";
    let array = "constraint 'p = array<'x>";
    let two = format!(
        "type rec t0<'p, 'q> = 'x {pair} constraint 'q = t1<'x, int>\nand t1<'p, 'q> = 'p {array} constraint 'q = t0<int, 'x>"
    );
    let bodies = format!(
        "type rec t0<'p, 'q> = 'x {pair} constraint 'q = t1<(int, int), 'z>\nand t1<'p, 'q> = 'x {pair} constraint 'q = t0<(string, string), 'z>"
    );
    for (text, accepted) in [
        (two.clone(), true),
        (
            format!(
                "type rec t0<'p, 'q> = 'x {array} constraint 'q = t1<'x, 'x>\nand t1<'p, 'q> = 'p {array} constraint 'q = t0<'x, 'x>"
            ),
            true,
        ),
        (
            format!(
                "type rec t0<'p, 'q> = 'x {pair} constraint 'q = t1<'x, int>\nand t1<'p, 'q> = 'p {array} constraint 'q = t2<'x, int>\nand t2<'p, 'q> = 'x {pair} constraint 'q = t0<int, 'x>"
            ),
            true,
        ),
        (
            format!(
                "type rec t0<'p, 'q> = 'x {pair} constraint 'q = t1<'x, int>\nand t1<'p, 'q> = 'x {pair} constraint 'q = t2<'x, int>\nand t2<'p, 'q> = 'x {pair} constraint 'q = t0<'x, int>"
            ),
            true,
        ),
        (
            format!(
                "type rec t0<'p, 'q> = 'x {pair} constraint 'q = t1<('x, 'x), int>\nand t1<'p, 'q> = 'x {pair} constraint 'q = t0<int, 'x>"
            ),
            true,
        ),
        (
            format!(
                "type rec t0<'q, 'p> = 'x {pair} constraint 'q = t1<int, 'x>\nand t1<'q, 'p> = 'p {array} constraint 'q = t0<'x, int>"
            ),
            true,
        ),
        // Nothing says where either has its variable.
        (
            "type rec t0<'q> = 'x constraint 'q = t1<'x>\nand t1<'p> = 'y constraint 'p = t0<'y>"
                .to_string(),
            false,
        ),
        (
            format!("{bodies}\ntype u = (t0<(bool, bool), int> as 'k, int as 'k)"),
            false,
        ),
        (
            format!("{two}\ntype u = {{z: t0<(int, int), array<int>>}}"),
            false,
        ),
    ] {
        let answer = NewSide::new().judge(&text);
        assert_eq!(
            matches!(answer, Verdict::Accepted(_)),
            accepted,
            "{text}: {answer:?}"
        );
    }
}

/// n types whose constraint uses the next, the last a type without one, in
/// both orders: linear, on the native stack of a test thread.
#[test]
fn a_chain_of_constraints_is_linear() {
    let each = |at: usize, n: usize| match at + 1 == n {
        true => format!("t{at}<'p, 'q> = 'x constraint 'p = ('x, 'x)"),
        false => format!(
            "t{at}<'p, 'q> = 'x constraint 'p = ('x, 'x) constraint 'q = t{}<'x, int>",
            at + 1
        ),
    };
    for backwards in [false, true] {
        let make = |n: usize| {
            let mut types: Vec<_> = (0..n).map(|at| each(at, n)).collect();
            if backwards {
                types.reverse();
            }
            format!("type rec {}", types.join("\nand "))
        };
        linear(
            &format!("a chain of constraints, backwards {backwards}"),
            make,
            true,
            700,
        );
    }
}

/// A ring of n such types ends, without native recursion. The walk of each
/// type (`Decls::holds_itself`) expands all of them, one inside the other: n n
/// steps where the uses clash, n n n where they fit, as OCaml, which takes 2 s
/// for 100 types of the second shape and 15 s for 200. It accepts the first
/// with 5 types, takes 4 s with 10 and does not end in a minute with 14.
#[test]
fn a_ring_of_constraints_ends() {
    // The last two numbers are the steps per n n and per n n n.
    for (shape, largest, square, cube) in [
        (
            "'p, 'q> = 'x constraint 'p = ('x, 'x) constraint 'q = @<'x, int>",
            1_000,
            200,
            0,
        ),
        ("'q> = int constraint 'q = @<int>", 100, 700, 5),
        (
            "'q> = 'x constraint 'q = ('x, @<(int, int)>)",
            100,
            1_000,
            10,
        ),
        ("'q> = int constraint 'q = array<@<'x>>", 1_000, 220, 0),
    ] {
        for n in [5, 10, 100, 1_000].into_iter().filter(|&n| n <= largest) {
            let ring = (0..n)
                .map(|at| {
                    format!(
                        "t{at}<{}",
                        shape.replace('@', &format!("t{}", (at + 1) % n))
                    )
                })
                .collect::<Vec<_>>()
                .join("\nand ");
            let text = format!("type rec {ring}");
            let mut side = NewSide::new();
            let steps = super::steps::scope(|| _ = side.check(&text).unwrap());
            println!("ring of {n}, {shape}: {steps}");
            assert!(
                steps < (square * n * n + cube * n * n * n) as u64,
                "{n}, {shape}: {steps}"
            );
        }
    }
}

/// `(option<s<'y>>, int)` holds a use that binds `'y`, below a type met after
/// it: `Decls::binding_seeds` finds that in its second round. OCaml accepts.
#[test]
fn a_binding_use_below_a_type_that_was_met_before() {
    let text = "type rec s<'q> = string constraint 'q = int\nand t<'p> = (option<string>, 'y) constraint 'p = ((option<s<'y>> as 'k), ('k, int))";
    let answer = NewSide::new().judge(text);
    assert!(matches!(answer, Verdict::Accepted(_)), "{answer:?}");
}

/// The use of `t` in its own constraint is no instance of `t`: to expand it
/// binds `'f` to an `array`, whose element the second part of the body is.
/// OCaml's answers (2:12-33, "should be an instance of").
#[test]
fn a_use_that_is_no_instance_ties_the_body_to_its_arguments() {
    let judge = |own: &str, used: &str| {
        let group = format!(
            "type rec t<'a, 'e> = ('e, 'g) constraint 'a = option<t<'c, {own}>> constraint 'e = array<'g>"
        );
        let answer = NewSide::new().judge(&format!(
            "{group}\ntype v = t<option<{used}>, array<string>>"
        ));
        matches!(answer, Verdict::Accepted(_))
    };
    assert!(judge("'f", "(array<string>, string)"));
    assert!(judge(
        "'f",
        "t<option<(array<string>, string)>, array<string>>"
    ));
    // The last two are uses of `t`, but not the one they stand in.
    for used in [
        "(array<string>, bool)",
        "(string, bool)",
        "(array<int>, int)",
        "t<option<(array<int>, int)>, array<int>>",
    ] {
        assert!(!judge("'f", used), "{used}");
    }
    for used in ["(array<string>, string)", "(int, string)"] {
        assert!(!judge("int", used), "{used}");
    }
    // A type before it, whose rows (`Projected`) have linked `'e` when `'b` is
    // still a variable: the array it becomes has the `'g` of the body.
    for (used, accepted) in [
        ("(array<string>, string)", true),
        ("(array<string>, bool)", false),
    ] {
        let text = format!(
            "type rec t<'a, 'b> = int constraint 'a = (t<'x, 'b>, u<'b>) and u<'e> = ('e, 'g) constraint 'e = array<'g>\ntype v = t<(int, {used}), array<string>>"
        );
        let answer = NewSide::new().judge(&text);
        assert_eq!(
            matches!(answer, Verdict::Accepted(_)),
            accepted,
            "{text}: {answer:?}"
        );
    }
}

/// Groups whose constraints lead to each other: an expansion in the question
/// which variable can be deduced binds a type into itself
/// (`Decls::class_of`). OCaml refuses all, some as a cycle, some with "a type
/// variable cannot be deduced".
#[test]
fn constraints_that_lead_to_each_other_end() {
    for group in [
        "type rec t<'a, 'b> = array<int> constraint 'a = u<'b, ('b, 'x)> and u<'a, 'b> = ('b, 'x) constraint 'a = t<'x, (int, 'x)>",
        "type rec t<'a, 'b> = array<'b> constraint 'a = option<u<array<'x>, u<int, 'x>>> and u<'a, 'b> = ('b, 'x) constraint 'a = t<'x, t<int, 'b>>",
        "type rec t<'a, 'b> = ('b, 'x) constraint 'a = u<int, u<'x, 'x>> and u<'a, 'b> = int constraint 'a = t<'b, option<'b>>",
        "type rec t<'a, 'b> = ('b, 'x) constraint 'a = option<u<'x, t<'b, 'b>>> and u<'a, 'b> = array<'b> constraint 'b = array<'x>",
        "type rec t<'a, 'b> = int constraint 'a = u<t<'b, 'x>, t<int, string>> and u<'a, 'b> = t<'a, 'b> constraint 'a = t<'x, t<'b, 'x>>",
        "type rec t<'a, 'b> = ('b, 'x) constraint 'a = u<option<'x>, 'b> and u<'a, 'b> = 'b constraint 'a = t<array<'b>, 'b>",
    ] {
        assert_eq!(NewSide::new().judge(group), Verdict::Rejected, "{group}");
    }
}

/// A type whose constraint leads back to it: valid ones and a use of them, then
/// types that hold themselves once expanded (`Decls::holds_itself`), with
/// OCaml's answers. A variable that the constraint of another type leaves in a
/// use is unbound; one that its own leaves is none.
#[test]
fn constraints_that_lead_back_have_ocamls_answers() {
    const RING: &str =
        "type rec t<'a> = int constraint 'a = s<'x> and s<'a> = int constraint 'a = t<'x>";
    for (group, later, accepted) in [
        (
            "type rec t<'a, 'b> = array<int> constraint 'a = u<t<'b, 'x>, int> and u<'a, 'b> = int constraint 'a = array<'x> and r = t<int, array<int>>",
            "",
            true,
        ),
        (
            "type rec u<'a, 'b> = array<'b> constraint 'a = w<u<'b, string>, string> and w<'a, 'b> = 'b constraint 'a = array<'x>",
            "",
            true,
        ),
        (
            "type rec u<'a, 'b> = array<'b> constraint 'a = w<u<'b, string>> and w<'a> = string constraint 'a = array<'x>",
            "",
            true,
        ),
        (
            "type rec u<'a, 'b> = array<'b> constraint 'a = w<u<'b, 'b>> and w<'a> = string constraint 'a = array<'x>",
            "",
            false,
        ),
        (
            "type rec t<'a, 'b> = int constraint 'a = u<t<'b, 'x>, t<int, string>> and u<'a, 'b> = t<'a, 'b> constraint 'a = t<'x, t<'b, 'x>>",
            "",
            false,
        ),
        (
            "type rec t<'a> = int constraint 'a = u<u<string>> and u<'a> = array<int> constraint 'a = array<'x>",
            "",
            true,
        ),
        (
            "type rec t<'a> = int constraint 'a = u<u<string>> and u<'a> = array<int> constraint 'a = array<'x>",
            "type r = t<u<array<string>>>",
            false,
        ),
        (
            "type rec t<'a> = int constraint 'a = (t<'x>, s<'y>) and s<'a> = int constraint 'a = int",
            "type u = t<(int, int)>",
            false,
        ),
        (
            "type rec t<'a, 'b> = int constraint 'a = (t<'x, 'b>, 'b)",
            "type u = t<(int, string), string>",
            true,
        ),
        (
            "type rec t<'a, 'b> = int constraint 'a = (t<'x, 'b>, 'z)",
            "type u = t<(int, string), string>",
            false,
        ),
        (RING, "", true),
        (RING, "type u = t<int>", false),
        (RING, "type u = t<string>", false),
        (
            "type rec t<'a> = int constraint 'a = s<t<'x>> and s<'a> = int constraint 'a = t<'x>",
            "type u = t<int>",
            true,
        ),
        (
            "type rec t<'a, 'b> = int constraint 'a = t<'x, 'x>",
            "",
            true,
        ),
        (
            "type rec t<'a, 'b> = 'b constraint 'a = t<'x, 'x>",
            "",
            false,
        ),
        (
            "type rec t<'a, 'b> = array<int> constraint 'a = t<'b, option<'b>>",
            "",
            false,
        ),
        (
            "type rec t<'a, 'b> = 'b constraint 'a = u<'b, t<'x, 'x>> and u<'a, 'b> = 'b constraint 'b = array<'x>",
            "",
            false,
        ),
        (
            "type rec t<'a, 'b> = array<int> constraint 'a = option<u<string, t<'b, 'b>>> and u<'a, 'b> = ('b, 'x) constraint 'b = array<'x>",
            "",
            false,
        ),
        (
            "type rec u<'a, 'b> = 'b constraint 'a = w<u<'x, 'x>, 'b> and w<'a, 'b> = array<int> constraint 'b = array<'x>",
            "",
            false,
        ),
        // Below an object or a variant of the manifest.
        (
            "type rec t<'a> = d<{\"x\": array<int>}> constraint 'a = array<t<'b>> and d<'a> = int",
            "",
            true,
        ),
        (
            "type rec t<'a> = d<{\"x\": u<'a>}> constraint 'a = array<t<'b>> and d<'a> = int and u<'a> = array<u<'a>>",
            "",
            false,
        ),
        (
            "type rec t<'a> = d<[#A(u<'a>) | #B]> constraint 'a = array<t<'b>> and d<'a> = int and u<'a> = option<u<'a>>",
            "",
            false,
        ),
    ] {
        let text = format!("{group}\n{later}");
        let answer = NewSide::new().judge(&text);
        assert!(
            !matches!(answer, Verdict::Declined(_)),
            "{text}: {answer:?}"
        );
        assert_eq!(
            matches!(answer, Verdict::Accepted(_)),
            accepted,
            "{text}: {answer:?}"
        );
    }
}

/// The head of `fst<u>` is that of `snd<u>`, so `u` is expanded twice, the
/// second time for another part: no cycle, since the first part was found in
/// between (`Repeats::answered`). OCaml accepts each.
#[test]
fn a_type_expanded_again_for_another_part_is_no_cycle() {
    const PARTS: &str =
        "type fst<'p> = 'a constraint 'p = ('a, 'b)\ntype snd<'p> = 'b constraint 'p = ('a, 'b)\n";
    for group in [
        "type rec u = (snd<u>, int) and t = fst<u>",
        "type rec u = (snd<u>, int) and t<'q> = option<'q> constraint 'q = fst<u>",
        "type rec t<'q> = option<'q> constraint 'q = fst<u> and u = (snd<u>, int)",
        "type rec u = {a: int, b: fst<v>} and v = (snd<v>, array<u>)",
        "type rec v<'a> = (snd<v<'a>>, 'a) and t<'q> = 'q constraint 'q = fst<v<int>>",
    ] {
        let answer = NewSide::new().judge(&format!("{PARTS}{group}"));
        assert!(
            matches!(answer, Verdict::Accepted(_)),
            "{group}: {answer:?}"
        );
    }
}

/// Sound groups that OCaml refuses; CHECKER_DEPARTURES has each in its table.
#[test]
fn sound_groups_that_ocaml_refuses() {
    for text in [
        "type i<'a> = 'a\ntype rec t0<'p> = 'x constraint 'p = i<'x>\nand t1<'p> = i<'x> constraint 'p = t0<'x>",
        "type rec t0<'p> = t2<int>\nand t2<'p> = int constraint 'p = t0<bool>",
        "type rec s<'q> = string constraint 'q = int\nand t<'p> = ('y, string) constraint 'p = (int, s<'y>)",
    ] {
        let answer = NewSide::new().judge(text);
        assert!(matches!(answer, Verdict::Accepted(_)), "{text}: {answer:?}");
    }
}

/// A recursive group in which a constraint is written is declined, wherever
/// the declaration with it stands, inside a module too, and whatever is wrong
/// with it; and one that names or declares a type whose parameters are no
/// distinct variables. Any other group is decided.
#[test]
fn a_constraint_in_a_recursive_group_is_declined() {
    use super::Declined::ConstrainedRecursion;
    let mut side = NewSide::as_built();
    for text in [
        "type rec t<'a> = int constraint 'a = int",
        "type rec t<'a> = array<'b> constraint 'a = array<'b> and u = t<array<int>>",
        "type rec u = t<array<int>> and t<'a> = array<'b> constraint 'a = array<'b>",
        "module M = {type rec u = t<int> and t<'a> = {x: 'a} constraint 'a = int}",
        "type rec t<'a> = 'a constraint 'a = option<t<'x>>",
        "type rec t<'a> = int constraint 'a = int constraint 'a = string",
        // OCaml does not end on it.
        "type rec t<'b, 'c> = int constraint 'b = t<'q, array<'c>> and v<'v> = 'v constraint 'v = ('x, t<'x, 's>)",
        // "The type abbreviation t is cyclic", and here the parameters differ.
        "type u<'a, 'b> = int constraint 'a = array<'b>\ntype rec t<'x, 'y, 'z> = ('x, array<t<u<'y, array<'x>>, 'x, 'z>>)",
        "type u<'a> = int constraint 'a = array<'b>\ntype rec t = {x: u<array<int>>}",
        "type t<'a> = array<'b> constraint 'a = array<'b>\ntype rec u = {next: u, x: t<array<int>>}",
        // Refused by the translation already.
        "type u<'a> = int constraint 'a = array<'b>\ntype rec t = A(u<int>)",
        // Tied by an alias. OCaml refuses the first two.
        "type un<'a, 'b> = ('a as 'b)\ntype rec t = un<int, t>",
        "type g<'a> = int\ntype m<'a, 'b> = g<('a as 'b)>\ntype rec t<'a> = (m<int, int> as 'a)",
        "type rec t<'a> = (int as 'a)",
    ] {
        assert_eq!(
            side.judge(text),
            Verdict::Declined(ConstrainedRecursion),
            "{text}"
        );
    }
    for text in [
        "type t<'a> = int constraint 'a = int",
        "module M = {type t<'a> = {x: 'a} constraint 'a = int}",
        // The arguments of `w` are nothing the constraint of `u` can refuse.
        "type u<'a, 'b> = int constraint 'a = array<'b>\ntype w<'a> = u<array<'a>, 'a>\ntype rec t = {x: w<t>}",
        "type u<'a> = int constraint 'a = int\ntype t = u<int>\ntype rec v = {x: t}",
    ] {
        side.check_only(text);
        side.reset();
    }
    let text = "type t<'a> = int constraint 'a = int constraint 'a = string";
    assert_eq!(side.judge(text), Verdict::Rejected);
}
