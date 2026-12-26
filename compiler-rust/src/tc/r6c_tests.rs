//! Tests of R6c (CHECKER_REWRITE 10.29). Slice 1: constructors that state their
//! result, declared and built. Slice 2: locally abstract types. Under `both` the driver compares the verdicts of the
//! two checkers and what they publish, whole; the answers written here are OCaml's.

use super::decl::DeclErrorKind;
use super::decl_oracle::{Library, NewSide, Rng, Verdict};
use super::member_oracle::PROMISES;
use super::r6b_tests::{as_ocaml, as_ocaml_in};
use super::r6e_tests::{Says, compiled};
use super::scope::WarningKind;
use super::walk::ErrorKind;
use super::walk_oracle::{WAYS, new_values, old_values};
use super::walk_tests::linear;
use super::{Declined, Stop, steps};
use crate::cmi::persistent_env::ModuleRegistry;
use crate::parse_arena::LocIdx;

/// What OCaml says of a program.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ocaml {
    Accepts,
    Refuses,
}
use Ocaml::{Accepts, Refuses};

const G: &str = "type rec g<_> = I(int): g<int> | S(string): g<string>\n";

/// Each after [`G`].
const PROGRAMS: &[(&str, Ocaml)] = &[
    ("type rec eq<_, _> = Refl: eq<'a, 'a>", Accepts),
    ("type rec e = E('a, 'a => int): e | N: e", Accepts),
    ("type rec t<'a> = A('b): t<'a>", Accepts),
    ("type rec t<'a> = A(array<'b>): t<'b> | B('a)", Accepts),
    (
        "type rec t<'a> = A('a) | B: t<array<'a>>\nlet x: t<array<int>> = B",
        Accepts,
    ),
    (
        "type rec t<_> = A(u<'a>): t<'a> and u<'b> = {t: t<'b>}",
        Accepts,
    ),
    // The names of the declaration are not those of the constructor, before and
    // after it.
    ("type rec t<'a> = A('a) | B('a): t<int> | C('a)", Accepts),
    ("type rec t<'a> = B('b): t<'b> | C('b)", Refuses),
    // 73-77, 322-330, 1305.
    ("type t = A: t", Refuses),
    ("type t<'a> = A | B(int): t<'a>", Refuses),
    ("type rec t<'a> = C(int): array<int>", Refuses),
    ("type rec t<'a> = C(int): t", Refuses),
    (
        "type rec t<'a> = C(int): t<'b> and u<'a> = D: t<int>",
        Refuses,
    ),
    ("type rec t<+'a> = V('a): t<option<'a>>", Refuses),
    ("type rec t<+'a, 'b> = V('a, 'b): t<'a, 'a>", Refuses),
    ("type rec t<+'a, 'b> = V('a, 'b): t<'a, array<'a>>", Refuses),
    ("type rec t<+'a, 'b> = V('a, 'b): t<'a, array<'b>>", Accepts),
    ("type rec t<+'a> = V('a): t<'a>", Accepts),
    // Also inside a polymorphic variant and an object.
    ("type rec t<+'p, 'q> = C('a): t<'a, [#A('a)]>", Refuses),
    ("type rec t<'p, 'q> = C('a): t<'a, [#A('a)]>", Accepts),
    ("type rec t<+'p, 'q> = C('a): t<'a, {\"x\": 'a}>", Refuses),
    ("type rec t<-'a> = V('a): t<'a>", Refuses),
    ("type rec t<-'a> = V('a => int): t<'a>", Accepts),
    // A variable below an abstract type cannot be deduced (1187-1234), an
    // existential need not be.
    ("type m<'a>\ntype rec t<_> = C('b): t<m<'b>>", Refuses),
    ("type m<'a>\ntype rec t<_> = C('b): t<m<'c>>", Accepts),
    ("type rec t<_> = C('b): t<array<'c>>", Accepts),
    ("type d<'a> = int\ntype rec t<_> = C('b): t<d<'b>>", Refuses),
    // A constraint is asked of a result and of an argument.
    (
        "type rec c<'a> = C(int): c<int> constraint 'a = int",
        Accepts,
    ),
    (
        "type rec c<'a> = C(int): c<string> constraint 'a = int",
        Refuses,
    ),
    ("type rec c<'a> = C('a): c<'a> constraint 'a = int", Refuses),
    // Immediate: no constructor has an argument.
    (
        "@immediate type rec i<_> = P: i<int> | Q: i<string>",
        Accepts,
    ),
    (
        "@immediate type rec i<_> = P(int): i<int> | Q: i<string>",
        Refuses,
    ),
    // Built.
    ("let a = I(1)\nlet b = S(\"\")\nlet c: g<int> = a", Accepts),
    ("let c: g<string> = I(1)", Refuses),
    ("let c = I(\"\")", Refuses),
    ("let c = [I(1), S(\"\")]", Refuses),
    ("type rec k<_> = K: k<int>\nlet c: k<string> = K", Refuses),
    ("type rec k<_> = K: k<int>\nlet c: k<int> = K", Accepts),
    (
        "type rec e = E('a, 'a => int): e\nlet c = [E(1, x => x), E(\"\", _ => 1)]",
        Accepts,
    ),
    (
        "type rec e = E('a, 'a => int): e\nlet c = E(1, (x: string) => 1)",
        Refuses,
    ),
    (
        "type rec eq<_, _> = Refl: eq<'a, 'a>\nlet r = Refl\nlet a: eq<int, int> = r\nlet b: eq<string, string> = r",
        Accepts,
    ),
    (
        "type rec eq<_, _> = Refl: eq<'a, 'a>\nlet a: eq<int, string> = Refl",
        Refuses,
    ),
];

fn matches(registry: &ModuleRegistry, text: &str, ocaml: Ocaml) {
    let says = compiled(registry, text);
    let same = match ocaml {
        Accepts => matches!(says, Says::Accepted(_)),
        Refuses => matches!(says, Says::Refused(_)),
    };
    assert!(same, "OCaml {ocaml:?}: {text}\n{says:?}");
}

#[test]
fn stated_results_have_ocamls_answers() {
    let registry = ModuleRegistry::new();
    for (text, ocaml) in PROGRAMS {
        matches(&registry, &format!("{G}{text}\n"), *ocaml);
    }
}

/// A pattern that names one declines, and one that names another constructor of the
/// same name does not; but a `let` with such a name is a match of its own.
#[test]
fn a_match_on_one_declines() {
    let registry = ModuleRegistry::new();
    for (text, declines) in [
        (
            "let f = (x: g<int>) => switch x { | I(_) => 1 | _ => 2 }",
            true,
        ),
        (
            "let f = (x, y) => switch (x, y) { | (_, 1) => 1 | _ => 2 }",
            false,
        ),
        ("let f = (I(x)) => x", true),
        (
            "type n = I(int) | O\nlet f = x => switch x { | I(n) => n | O => 2 }",
            false,
        ),
        (
            "type n = Unknown(int) | O\nlet f = x => switch x { | Unknown(n) => n | O => 2 }",
            false,
        ),
        (
            "type n = Unknown(int)\nlet f = x => { let Unknown(n) = x\n n }",
            true,
        ),
        ("type n = I(int)\nlet f = x => { let I(n) = x\n n }", true),
        (
            "type n = Other(int)\nlet f = x => { let Other(n) = x\n n }",
            false,
        ),
        (
            "let f = (x: unknown) => switch x { | Unknown(_) => 1 }",
            true,
        ),
    ] {
        let says = compiled(&registry, &format!("{G}{text}\n"));
        match declines {
            true => assert!(
                matches!(says, Says::Declined(Declined::GadtMatch)),
                "{text}\n{says:?}"
            ),
            false => assert!(matches!(says, Says::Accepted(_)), "{text}\n{says:?}"),
        }
    }
}

/// Whether a `let` is a match of its own is asked of the names in scope, those of
/// another unit and of a module in it too; one that is not in scope says nothing.
#[test]
fn a_name_of_another_unit_makes_a_let_a_match() {
    let library = Library::new(&[(
        "Dep",
        "type rec g<_> = I(int): g<int>\nmodule M = {type rec h<_> = H(int): h<int>}\ntype p = P(int)",
    )]);
    let one = |open: &str, name: &str| {
        format!("{open}type n = {name}(int)\nlet f = x => {{ let {name}(n) = x\n n }}")
    };
    for (open, name, declines) in [
        ("open Dep\n", "I", true),
        ("open Dep.M\n", "H", true),
        ("open Dep\n", "H", false),
        ("open Dep\n", "P", false),
        // The unit is read, and its names are not in scope.
        ("type d = Dep.p\n", "I", false),
    ] {
        let text = one(open, name);
        let says = compiled(&library.registry, &text);
        match declines {
            true => assert!(
                matches!(says, Says::Declined(Declined::GadtMatch)),
                "{text}\n{says:?}"
            ),
            false => assert!(matches!(says, Says::Accepted(_)), "{text}\n{says:?}"),
        }
    }
}

/// A name that no constructor states a result under is not looked for: a `let` costs
/// the same with 10 and with 1,000 other constructors of its name in scope.
#[test]
fn a_let_does_not_ask_for_a_name_without_a_stated_result() {
    let count = |others: usize| {
        let types = |last: &str| {
            let others = (0..others).map(|at| format!("type t{at} = C(int)\n"));
            others.collect::<String>() + last
        };
        let steps_of = |text: String| {
            let mut side = NewSide::new();
            steps::scope(|| side.check_only(&text))
        };
        steps_of(types("let f = x => { let C(n) = x\n n }")) - steps_of(types("let f = x => x"))
    };
    let (few, many) = (count(10), count(1_000));
    assert_eq!(few, many);
}

/// Kind and place of the errors of a declaration, and warning 62 at the first
/// constraint.
#[test]
fn errors_and_warning_62_stand_where_ocaml_has_them() {
    use DeclErrorKind::*;
    let mut side = NewSide::new();
    let column = |arena: &crate::parse_arena::ParseArena, loc: u32| {
        let start = arena.to_location(LocIdx(loc)).loc_start;
        start.cnum - start.bol + 1
    };
    for (text, kind, place) in [
        ("type e = N | E('a): e", NonrecGadt, 12),
        ("type t<'a, 'a> = A: t<int, int>", NonrecGadt, 18),
        ("type rec c<'a> = C(int): array<int>", ConstraintFailed, 26),
        (
            "type rec c<'a> = C(int): c<string> constraint 'a = int",
            ConstraintFailed,
            26,
        ),
        (
            "type rec v<+'a> = V('a): v<option<'a>>",
            VaryingAnonymous,
            1,
        ),
    ] {
        let (checked, arena) = side.check_with_arena(text);
        assert_eq!(checked, Err(Stop::Error), "{text}");
        let error = side.worker.decls.error.expect(text);
        assert_eq!(
            (error.kind, column(&arena, error.loc)),
            (kind, place),
            "{text}"
        );
        side.reset();
    }
    let text = "type rec c<'a, 'b> = C(int): c<int, int> constraint 'a = int constraint 'b = int";
    let (checked, arena) = side.check_with_arena(text);
    checked.expect(text);
    let rows = &side.worker.scopes.warnings;
    let rows: Vec<_> = rows
        .iter()
        .filter(|row| row.kind == WarningKind::ConstraintOnGadt)
        .collect();
    assert_eq!(rows.len(), 1);
    assert_eq!(column(&arena, rows[0].loc), 42);
    side.reset();
}

/// A type over `'v0` to `'v2`; the group's types have two parameters. The first of
/// `t2` is constrained.
fn ty(rng: &mut Rng, depth: u32) -> String {
    let below = |rng: &mut Rng| ty(rng, depth.saturating_sub(1));
    match rng.below(if depth == 0 { 6 } else { 15 }) {
        0..=3 => format!("'v{}", rng.below(3)),
        4 => "int".to_string(),
        5 => "string".to_string(),
        6 | 7 => format!("array<{}>", below(rng)),
        8 => format!("({}, {})", below(rng), below(rng)),
        9 | 10 => format!("({} => {})", below(rng), below(rng)),
        11 => format!("abstract<{}>", below(rng)),
        12 => format!("drops<{}>", below(rng)),
        13 => match rng.below(3) {
            2 => format!("t2<array<{}>, {}>", below(rng), below(rng)),
            index => format!("t{index}<{}, {}>", below(rng), below(rng)),
        },
        _ => format!("elements<array<{}>>", below(rng)),
    }
}

fn unit(rng: &mut Rng) -> String {
    let mut text = String::from(
        "type abstract<'a>\n\
         type drops<'a> = int\n\
         type elements<'a> = ('b, 'b) constraint 'a = array<'b>\n",
    );
    let count = 1 + rng.below(2);
    for index in 0..2 {
        text += if index == 0 { "type rec" } else { "and" };
        let signs: Vec<&str> = (0..2)
            .map(|_| ["", "", "", "", "+", "-"][rng.below(6) as usize])
            .collect();
        text += &format!(" t{index}<{}'v0, {}'v1> =", signs[0], signs[1]);
        for at in 0..1 + rng.below(3) {
            let args: Vec<String> = (0..rng.below(3)).map(|_| ty(rng, 2)).collect();
            text += &format!(" | C{index}{at}");
            if !args.is_empty() {
                text += &format!("({})", args.join(", "));
            }
            if index < count && rng.below(4) != 0 {
                let depth = u32::from(rng.below(3) == 0);
                text += &format!(": t{index}<{}, {}>", ty(rng, depth), ty(rng, depth));
            }
        }
        text.push('\n');
    }
    // No result stated, and a constrained parameter that is used both ways, one way
    // or not at all, with each sign (compiler/ml/typedecl.ml:1251-1265 without
    // 1347-1351).
    let sign = ["", "+", "-"][rng.below(3) as usize];
    let uses = ["'v0", "'v0 => int", "'v2", "'v2 => int", "array<'v0>"];
    let uses: Vec<&str> = (0..rng.below(3))
        .map(|_| uses[rng.below(5) as usize])
        .collect();
    text += &match rng.below(2) {
        0 => {
            let fields: Vec<String> = uses
                .iter()
                .enumerate()
                .map(|(at, ty)| format!(", f{at}: {ty}"))
                .collect();
            format!(
                "and t2<{sign}'v0, 'v1> = {{f: {}{}}}",
                ty(rng, 1).replace("'v2", "'v1"),
                fields.concat()
            )
        }
        _ => {
            let args: Vec<String> = uses.iter().map(|ty| format!(", {ty}")).collect();
            format!("and t2<{sign}'v0, 'v1> = C20('v1{}) | C21", args.concat())
        }
    };
    text + " constraint 'v0 = array<'v2>\n"
}

/// 2,000 groups of two types, against today's checker: the verdict, and all that is
/// published (variances, immediacy, arguments and results).
#[test]
fn generated_groups_agree_with_todays_checker() {
    let registry = ModuleRegistry::new();
    let (mut accepted, mut refused) = (0, 0);
    for seed in 0..2_000 {
        let text = unit(&mut Rng(seed));
        match compiled(&registry, &text) {
            Says::Accepted(_) => accepted += 1,
            Says::Refused(_) => refused += 1,
            says => panic!("{text}\n{says:?}"),
        }
    }
    println!("accepted {accepted}, refused {refused}");
    assert!(accepted >= 300 && refused >= 300, "{accepted} {refused}");
}

/// Constructors, arguments of a result, existentials, and a sign with as many other
/// parameters: linear.
#[test]
fn declaring_is_linear() {
    let list = |n: usize, sep: &str, one: &dyn Fn(usize) -> String| {
        (0..n).map(one).collect::<Vec<_>>().join(sep)
    };
    let shapes: [&dyn Fn(usize) -> String; 4] = [
        &|n| {
            format!(
                "type rec t<_> = {}",
                list(n, " | ", &|at| format!("C{at}('a): t<array<'a>>"))
            )
        },
        &|n| {
            let params = list(n, ", ", &|at| format!("'p{at}"));
            format!(
                "type rec t<{params}> = C: t<{}>",
                list(n, ", ", &|at| format!("array<'q{at}>"))
            )
        },
        &|n| {
            format!(
                "type rec t = C({}): t",
                list(n, ", ", &|at| format!("'p{at}"))
            )
        },
        &|n| {
            let params = list(n, ", ", &|at| format!("+'p{at}"));
            format!(
                "type rec t<{params}, 'z> = C: t<{}, int>",
                list(n, ", ", &|at| format!("'q{at}"))
            )
        },
    ];
    for shape in shapes {
        let count = |n: usize| {
            let mut side = NewSide::new();
            let text = shape(n);
            steps::scope(|| side.check_only(&text))
        };
        let (small, large) = (count(1_000), count(10_000));
        println!("{} {small} {large}", shape(1));
        assert!(large <= small * 21 / 2, "{small} {large}: {}", shape(1));
    }
}

const CLASH: ErrorKind = ErrorKind::ExprTypeClash;

/// OCaml's error and its place.
const NEWTYPES: &[(&str, Option<(ErrorKind, &str)>)] = &[
    (
        "let f = (type a, x: a) => x\nlet y = (f(1), f(\"s\"))",
        None,
    ),
    (
        "let f = (type a b, x: a, y: b) => (y, x)\nlet z = f(1, \"s\")",
        None,
    ),
    (
        "let f = (type a, x: a, y: a) => [x, y]\nlet z = f(1, \"s\")",
        Some((CLASH, "2:14-16")),
    ),
    ("let f = (type a, x: a): a => x", None),
    ("let f = (type a, x: a): int => x", Some((CLASH, "1:32"))),
    (
        "let f: type a. a => a = x => x\nlet y = (f(1), f(\"s\"))",
        None,
    ),
    ("let f: type a. a => int = x => x", Some((CLASH, "1:32"))),
    (
        "let f: type a b. (a, b) => (b, a) = (x, y) => (y, x)\nlet z = f(1, \"s\")",
        None,
    ),
    (
        "let rec f: type a. (a, int) => a = (x, n) => { let _ = f(\"s\", n); f(x, n) }",
        None,
    ),
    (
        "let rec f: type a. a => int = x => g(x) and g: type b. b => int = y => f(y)",
        None,
    ),
    ("let rec x: type a. a => a = y => x(y)", None),
    ("let rec f = (type a, x: a) => f(x)", Some((CLASH, "1:33"))),
    // The function has the type of the caller only outside the names.
    (
        "let g = (type a, h: a => a, x: a) => h(x)\nlet z = g(x => x, 2)",
        None,
    ),
    ("let g: (int => int) = (type a, x: a) => x", None),
    (
        "let g: (int => string) = (type a, x: a) => x",
        Some((CLASH, "1:26-44")),
    ),
    (
        "let ap = (f, x) => f(x)\nlet z = ap((type a, x: a) => x, 1)",
        None,
    ),
    // Names in names: beside, below, the same.
    (
        "let f = (type a, x: a) => (type b, y: b) => (x, y)\nlet z = f(1)(\"s\")",
        None,
    ),
    (
        "let f = (type a, x: a) => (type a, y: a) => (x, y)\nlet z = f(1)(\"s\")",
        None,
    ),
    ("let f = (type a a, x: a) => x\nlet z = f(1)", None),
    ("let f: type a a. a => a = x => x", None),
    (
        "type a = int\nlet f = (type a, x: a) => x\nlet z: a = f(1)",
        None,
    ),
    ("let f: type a. a => a = (type b, x: b) => x", None),
    (
        "let f = (type a, x: a) => { let k: type b. b => (a, b) = y => (x, y); (k(1), k(\"\")) }",
        None,
    ),
    // A variable from outside.
    (
        "let h = x => { let f = (type a, y: a) => (x, y); (f(1), f(\"s\")) }",
        None,
    ),
    (
        "let h = x => { let f = (type a, y: a) => { let _ = [x, y]; y }; f(1) }",
        Some((CLASH, "1:56")),
    ),
    (
        "let f = (type a, x: a, y: 'b) => { let _ = [y, x]; y }",
        Some((CLASH, "1:48")),
    ),
    ("let f = (type a, x: a, g: 'b => a) => (x, g)", None),
    (
        "let f = x => { let g: type a. a => 'c = _ => x; g(1) }",
        None,
    ),
    // Below other types.
    (
        "let f = (type a, x: option<a>) => switch x { | Some(y) => [y] | None => [] }\nlet z = f(Some(1))",
        None,
    ),
    (
        "let f = (type a, x: a, y: [#A(a) | #B]) => switch y { | #A(z) => z | #B => x }\nlet z = f(1, #A(2))",
        None,
    ),
    (
        "let f = (type a, x: {\"p\": a}) => x[\"p\"]\nlet z = f({\"p\": 1})",
        None,
    ),
    (
        "type t<'a> = {x: 'a}\nlet f: type a. t<a> => a = r => r.x\nlet z = (f({x: 1}), f({x: \"\"}))",
        None,
    ),
    (
        "let f = (type a, x: a) => { let g = y => (y, x); (g(1), g(\"s\")) }",
        None,
    ),
    // Parameters that may be left out.
    (
        "let f = (type a, ~x: a, ~y: option<a>=?) => (x, y)\nlet z = f(~x=1)",
        None,
    ),
    (
        "let f = (type a, ~x: a, ~y=x) => (x, y)\nlet z = f(~x=1, ~y=2)",
        None,
    ),
    // The bindings.
    (
        "let f: type a. a => a = x => x and g: type b. b => b = y => y\nlet z = (f(1), g(\"s\"))",
        None,
    ),
    (
        "let v: type a. option<a> = None\nlet z: (option<int>, option<string>) = (v, v)",
        None,
    ),
    (
        "let v: type a. array<a> = []",
        Some((ErrorKind::LessGeneral, "1:1-28")),
    ),
    (
        "module M = { let f: type a. a => a = x => x }\nlet z = (M.f(1), M.f(\"s\"))",
        None,
    ),
    ("let _ = (type a, x: a) => x", None),
    // A function starts outside of every loop, with names too; a `let` with names is
    // inside the loop it stands in.
    (
        "let f = () => while true { let g = (type a, x: a) => {break\nx}\nlet _ = g }",
        Some((ErrorKind::BreakOutsideLoop, "1:55-59")),
    ),
    (
        "let f = () => while true { let g = (type a, x: a) => {while true { break }\nx}\nlet _ = g }",
        None,
    ),
    (
        "let f = () => while true { let g: type a. unit = {break}\nlet _ = g }",
        None,
    ),
    (
        "let f = () => {let g: type a. unit = {break}\ng}",
        Some((ErrorKind::BreakOutsideLoop, "1:39-43")),
    ),
    (
        "let f = () => while true { let g: type a. a => a = x => {break\nx}\nlet _ = g }",
        Some((ErrorKind::BreakOutsideLoop, "1:58-62")),
    ),
];

/// `async` applies inside the names of a function.
const ASYNC_NEWTYPES: &[(&str, Option<(ErrorKind, &str)>)] = &[
    (
        "let f = async (type a, x: a): a => x\nlet y = (f(1), f(\"\"))",
        None,
    ),
    (
        "let f = async (type a, x: a): int => x",
        Some((CLASH, "1:38")),
    ),
    ("let f = async (type a, x: promise<a>): a => await x", None),
    ("let f: type a. a => promise<a> = async x => x", None),
    (
        "let f = async (type a, x: a): a => x\nlet y: string = f(1)",
        Some((CLASH, "2:17-20")),
    ),
];

#[test]
fn newtypes_have_ocamls_verdict_and_todays_types() {
    as_ocaml(NEWTYPES);
    let promises = Library::new(&[("Primitive_promise", PROMISES)]);
    as_ocaml_in(&promises, ASYNC_NEWTYPES);
}

/// Warning 34 at the function or at the binding; one for a name given twice.
#[test]
fn an_unused_newtype_warns() {
    let mut side = NewSide::new();
    for (text, places) in [
        ("let f = (type a, x: int) => x", &["1:9"][..]),
        ("let g: type b. int => int = x => x", &["1:1"]),
        ("let h = (type c d, x: c) => x", &["1:9"]),
        ("let h = (type a b a, x: b) => x", &["1:9"]),
        ("let h = (type a b, x: int) => x", &["1:9", "1:9"]),
        ("let f = (type a a, x: a) => x", &[]),
        ("let f: type _a. int => int = x => x", &[]),
        ("let f: type a. a => a = x => x", &[]),
    ] {
        let (checked, arena) = side.check_with_arena(text);
        checked.expect(text);
        let scopes = &side.worker.scopes;
        let found = scopes.warnings.iter().map(|warning| {
            let number = scopes.warning_number(warning.kind, warning.a, warning.b);
            assert_eq!(number, 34, "{text}");
            let start = arena.to_location(LocIdx(warning.loc)).loc_start;
            format!("{}:{}", start.line, start.cnum - start.bol + 1)
        });
        let found: Vec<String> = found.collect();
        assert_eq!(found, places, "{text}");
        side.reset();
    }
}

/// A type whose parts are the names `a` to `c` in scope, variables and constants.
fn part(rng: &mut Rng, names: &[&str], depth: u32) -> String {
    let below = |rng: &mut Rng| part(rng, names, depth.saturating_sub(1));
    match rng.below(if depth == 0 { 6 } else { 12 }) {
        at @ 0..=3 if !names.is_empty() => names[at as usize % names.len()].to_string(),
        0..=3 => "'v".to_string(),
        4 => "int".to_string(),
        5 => "'v".to_string(),
        6 => format!("array<{}>", below(rng)),
        7 => format!("({}, {})", below(rng), below(rng)),
        8 => format!("({} => {})", below(rng), below(rng)),
        9 => format!("option<{}>", below(rng)),
        10 => format!("{{\"p\": {}}}", below(rng)),
        _ => format!("[#A({}) | #B]", below(rng)),
    }
}

/// An expression over the `count` variables `x0`, ...
fn body(rng: &mut Rng, names: &mut Vec<&'static str>, count: usize, depth: u32) -> String {
    let var = |rng: &mut Rng| format!("x{}", rng.below(count as u64));
    if depth == 0 {
        return var(rng);
    }
    match rng.below(9) {
        0 | 1 => var(rng),
        2 => format!("({}, {})", body(rng, names, count, depth - 1), var(rng)),
        3 => format!("[{}, {}]", var(rng), body(rng, names, count, depth - 1)),
        4 => format!("({}: {})", var(rng), part(rng, names, 1)),
        5 => format!("{}({})", var(rng), var(rng)),
        6 => {
            let inner = function(rng, names, count, depth - 1);
            format!(
                "{{let x{count} = {inner}; {}}}",
                body(rng, names, count + 1, depth - 1)
            )
        }
        7 => {
            names.push("c");
            let ty = format!("c => {}", part(rng, names, 1));
            let made = body(rng, names, count + 1, depth - 1);
            names.pop();
            let rest = body(rng, names, count + 1, depth - 1);
            format!("{{let x{count}: type c. {ty} = x{count} => {made}; {rest}}}")
        }
        _ => function(rng, names, count, depth - 1),
    }
}

/// `(type .., x: t) => e`, whose parameter is `x<count>`.
fn function(rng: &mut Rng, names: &mut Vec<&'static str>, count: usize, depth: u32) -> String {
    let before = names.len();
    names.extend([&["a", "b"][..], &["a"], &["b"], &[]][rng.below(4) as usize]);
    let list = match names[before..].join(" ") {
        list if list.is_empty() => list,
        list => format!("type {list}, "),
    };
    let ty = part(rng, names, 1);
    let made = body(rng, names, count + 1, depth);
    names.truncate(before);
    format!("({list}x{count}: {ty}) => {made}")
}

/// Generated functions and bindings with names, names in names and variables of
/// outside in them, against today's checker: the verdict and the type.
#[test]
fn generated_newtypes_agree_with_todays_checker() {
    let mut worker = NewSide::new();
    let (mut accepted, mut refused) = (0, 0);
    for seed in 0..6_000 {
        let rng = &mut Rng(seed);
        let made = function(rng, &mut Vec::new(), 0, 3);
        let text = format!("let f = {made}\nlet g = f\n");
        let today = old_values(&text);
        for ways in WAYS {
            let new = new_values(&mut worker, &text, ways);
            assert_eq!(new, today, "{text}");
        }
        match today {
            Verdict::Accepted(_) => accepted += 1,
            _ => refused += 1,
        }
    }
    println!("accepted {accepted}, refused {refused}");
    assert!(
        accepted >= 1_000 && refused >= 1_000,
        "{accepted} {refused}"
    );
}

/// Names of one list, which one copy takes out of the type, and of a `let`; a type
/// with one name in many places; functions beside one another.
#[test]
fn newtypes_are_linear() {
    let list = |n: usize, sep: &str, one: &dyn Fn(usize) -> String| {
        (0..n).map(one).collect::<Vec<_>>().join(sep)
    };
    linear(
        "names of a function",
        |n| {
            let names = list(n, " ", &|at| format!("a{at}"));
            let params = list(n, ", ", &|at| format!("x{at}: a{at}"));
            format!("let f = (type {names}, {params}) => x0")
        },
        60,
    );
    linear(
        "names of a let",
        |n| {
            let names = list(n, " ", &|at| format!("a{at}"));
            let types = list(n, ", ", &|at| format!("a{at}"));
            format!("let f: type {names}. (({types})) => int = _ => 1")
        },
        80,
    );
    linear(
        "uses of a name",
        |n| {
            let types = list(n, ", ", &|_| "a".to_string());
            format!("let f = (type a, x: ({types})) => x")
        },
        60,
    );
    linear(
        "functions with names",
        |n| list(n, "\n", &|at| format!("let f{at} = (type a, x: a) => x")),
        80,
    );
}
