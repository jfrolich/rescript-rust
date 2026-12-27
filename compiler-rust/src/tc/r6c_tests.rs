//! Tests of R6c (CHECKER_REWRITE 10.29). Slice 1: constructors that state their
//! result, declared and built. Slice 2: locally abstract types. Under `both` the driver compares the verdicts of the
//! two checkers and what they publish, whole; the answers written here are OCaml's.

use super::arms::ArmId;
use super::decl::DeclErrorKind;
use super::decl_oracle::{Library, NewSide, Rng, Verdict, old_judge, parsed, unit_of};
use super::member_oracle::PROMISES;
use super::r6b_tests::{as_ocaml, as_ocaml_in};
use super::r6e_tests::{Says, compiled};
use super::scope::WarningKind;
use super::walk::ErrorKind;
use super::walk_oracle::{WAYS, new_values, old_values, old_values_in};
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

/// A constraint is asked of a result and of an argument. A build declines each
/// ([`Declined::ConstrainedRecursion`]); the answer is that of the checks.
#[test]
fn a_constraint_is_asked_of_a_result() {
    let registry = ModuleRegistry::new();
    let mut side = NewSide::new();
    for (text, ocaml) in [
        (
            "type rec c<'a> = C(int): c<int> constraint 'a = int",
            Accepts,
        ),
        (
            "type rec c<'a> = C(int): c<string> constraint 'a = int",
            Refuses,
        ),
        ("type rec c<'a> = C('a): c<'a> constraint 'a = int", Refuses),
    ] {
        let says = compiled(&registry, text);
        assert!(
            matches!(says, Says::Declined(Declined::ConstrainedRecursion)),
            "{text}\n{says:?}"
        );
        let (checked, _) = side.check_with_arena(text);
        side.reset();
        match ocaml {
            Accepts => assert!(checked.is_ok(), "{text}\n{checked:?}"),
            Refuses => assert_eq!(checked, Err(Stop::Error), "{text}"),
        }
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

/// The type a function with a locally abstract type is given has rows whose variables
/// are generic, also where a match closed a row in two parts.
#[test]
fn a_row_beside_an_abstract_type_is_generic() {
    let registry = ModuleRegistry::new();
    for text in [
        "let f = (type a, x: a, y) => switch y { | #A => 1 | #B => 2 }",
        "let f = (type a, x: a, y) => switch y { | #A => 1 | #B => 2 | _ => 3 }",
        "let f = (type a, x: a, y) => switch y { | #A(_) => 1 | #B(z) => z }",
        "let f = (type a, x: a, #A) => 1",
    ] {
        let says = compiled(&registry, &format!("{text}\n"));
        assert!(matches!(says, Says::Accepted(_)), "{text}\n{says:?}");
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

/// A type over `'v0` to `'v2`; the types `t0` to `t2` have two parameters. The
/// first of `t2` is constrained, but in [`Place::Plain`].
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

/// Where `t2` stands, whose parameter has a constraint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Place {
    /// In the group of `t0` and `t1`: a build declines it.
    Group,
    /// Not constrained in the group, which names a type with a constraint: a build
    /// declines it when the translation comes to that use.
    Used,
    /// In the group, without its constraint.
    Plain,
    /// Before the group, which it does not name.
    Before,
}

fn unit(rng: &mut Rng) -> (String, Place) {
    const PARTS: &str = "type abstract<'a>\n\
         type drops<'a> = int\n\
         type elements<'a> = ('b, 'b) constraint 'a = array<'b>\n\
         type both<'a, 'b> = {both: ('a, 'b)}\n";
    let mut text = String::new();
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
    let constrained = match rng.below(2) {
        0 => {
            let fields: Vec<String> = uses
                .iter()
                .enumerate()
                .map(|(at, ty)| format!(", f{at}: {ty}"))
                .collect();
            format!(
                " t2<{sign}'v0, 'v1> = {{f: {}{}}}",
                ty(rng, 1).replace("'v2", "'v1"),
                fields.concat()
            )
        }
        _ => {
            let args: Vec<String> = uses.iter().map(|ty| format!(", {ty}")).collect();
            format!(" t2<{sign}'v0, 'v1> = C20('v1{}) | C21", args.concat())
        }
    };
    const CONSTRAINT: &str = " constraint 'v0 = array<'v2>\n";
    // Whether `group`, without a constraint of its own, names a type with one.
    let or_declined = |group: &str, place| {
        let constrained: &[&str] = match place {
            Place::Before => &["elements<", "t2<"],
            _ => &["elements<"],
        };
        match constrained.iter().any(|used| group.contains(used)) {
            true => Place::Used,
            false => place,
        }
    };
    match rng.below(8) {
        0 => (
            format!("{PARTS}{text}and{constrained}{CONSTRAINT}"),
            Place::Group,
        ),
        1..=3 => {
            let group = format!("{text}and{}\n", constrained.replace("'v2", "'v1"));
            let place = or_declined(&group, Place::Plain);
            (format!("{PARTS}{group}"), place)
        }
        _ => {
            let (name, body) = constrained.split_once(" = ").expect("a declaration");
            let body = ["t0<", "t1<", "t2<"]
                .iter()
                .fold(body.to_string(), |body, used| body.replace(used, "both<"));
            let text = match rng.below(4) {
                0 => text,
                _ => text.replace("t2<", "both<"),
            };
            (
                format!("{PARTS}type{name} = {body}{CONSTRAINT}{text}"),
                or_declined(&text, Place::Before),
            )
        }
    }
}

/// 3,000 groups, against today's checker: the verdict, and all that is published
/// (variances, immediacy, arguments and results). A build declines exactly the groups
/// that have a constraint or name a type with one, but for an error before that, and the verdict of the checks, which
/// tests alone ask for, is compared.
#[test]
fn generated_groups_agree_with_todays_checker() {
    let registry = ModuleRegistry::new();
    let mut side = NewSide::new();
    // By place of the constrained type, and there: accepted, refused.
    let mut verdicts = [[0; 2]; 4];
    for seed in 0..3_000 {
        let (text, place) = unit(&mut Rng(seed));
        let accepted = match (place, compiled(&registry, &text)) {
            (Place::Group | Place::Used, Says::Declined(Declined::ConstrainedRecursion)) => {
                let new = side.check(&text);
                side.reset();
                let old = old_judge(&text);
                match (new, old) {
                    (Ok(_), Verdict::Accepted(_)) => true,
                    (Err(Stop::Error), Verdict::Rejected) => false,
                    (new, old) => panic!("{text}\nnew: {new:?}\ntoday: {old:?}"),
                }
            }
            (Place::Plain | Place::Before, Says::Accepted(_)) => true,
            (Place::Used | Place::Plain | Place::Before, Says::Refused(_)) => false,
            (place, says) => panic!("{place:?}\n{text}\n{says:?}"),
        };
        verdicts[place as usize][usize::from(!accepted)] += 1;
    }
    println!("by place, accepted and refused: {verdicts:?}");
    let [_, _, plain, before] = verdicts;
    for compared in [plain, before] {
        assert!(compared.iter().all(|&count| count >= 100), "{verdicts:?}");
    }
    assert!(
        (0..2).all(|at| plain[at] + before[at] >= 300),
        "{verdicts:?}"
    );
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

/// A type of a module in the function names it: it has no parameter whose variance is read.
#[test]
fn a_type_of_a_local_module_names_a_newtype() {
    let types = [
        "type t = a",
        "type t = array<a>",
        "type t = T(a)",
        "type t = {x: a}",
        "@unboxed type t = T(a)",
        "type t = a => int",
        "type t<'b> = ('b, a)",
        "type t = drop<a>",
        "type t = [#A(a)]",
        "exception E(a)",
    ];
    let programs = types.map(|item| {
        format!("type drop<'a> = int\nlet f = (type a, x: a) => {{ module M = {{ {item} }}\n 1 }}")
    });
    as_ocaml(&programs.each_ref().map(|program| (program.as_str(), None)));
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

/// The types of [`MATCHES`].
const MATCHED: &str = "type rec g<_> = I(int): g<int> | S(string): g<string>\n\
    type rec eq<_, _> = Refl: eq<'a, 'a>\n\
    type rec k = K('v, 'v => int): k\n\
    type rec ex<_> = P('a, 'b): ex<('a, 'b)> | O(int): ex<int>\n\
    type box<'b> = {mutable c: 'b}\n\
    external add: (int, int) => int = \"%addint\"\n\
    external cat: (string, string) => string = \"%string_concat\"\n\
    external eq: ('a, 'a) => bool = \"%equal\"\n\
    ";

/// Matches with GADTs, each after [`MATCHED`], and whether OCaml types them. Without the
/// checks for missing and unused cases, which refuse nothing.
const MATCHES: &[(&str, Ocaml)] = &[
    (
        "let f = (type a, x: g<a>): a => switch x { | I(n) => n | S(s) => s }",
        Accepts,
    ),
    (
        "let f = (type a, x: g<a>): a => switch x { | I(n) => n | S(_) => 1 }",
        Refuses,
    ),
    (
        "let f = (type a, x: g<a>, y: a): int => switch x { | I(_) => y | S(_) => 2 }",
        Accepts,
    ),
    (
        "let f = (type a, x: g<a>, y: a): int => switch x { | I(_) => 1 | S(_) => y }",
        Refuses,
    ),
    ("let f = x => switch x { | I(n) => n | S(_) => 1 }", Refuses),
    ("let f = (x: g<int>) => switch x { | I(n) => n }", Accepts),
    (
        "let f = (x: g<int>) => switch x { | I(n) => n | S(_) => 1 }",
        Refuses,
    ),
    ("let f = x => switch x { | I(n) => n }", Accepts),
    (
        "let f = (type a, e: eq<a, int>, x: a): int => switch e { | Refl => x }",
        Accepts,
    ),
    (
        "let f = (type a, e: eq<a, int>, x: a): int => switch e { | _ => x }",
        Refuses,
    ),
    (
        "let f = (type a b, e: eq<a, b>, x: a): b => switch e { | Refl => x }",
        Accepts,
    ),
    (
        "let f = (type a b, e: eq<a, b>, x: array<a>): array<b> => switch e { | Refl => x }",
        Accepts,
    ),
    (
        "let f = (type a b, e: eq<a, b>, x: a): eq<b, a> => switch e { | Refl => Refl }",
        Accepts,
    ),
    (
        "let f = (type a b c, e: eq<a, b>, d: eq<b, c>, x: a): c => switch (e, d) { | (Refl, Refl) => x }",
        Accepts,
    ),
    (
        "let f = (type a b c, e: eq<a, b>, d: eq<b, c>, x: a): c => switch e { | Refl => switch d { | Refl => x } }",
        Accepts,
    ),
    (
        "let f = (type a b c, e: eq<a, b>, d: eq<b, c>, x: a): c => { let y = switch e { | Refl => 1 }\n switch d { | Refl => x } }",
        Refuses,
    ),
    ("let f = x => switch x { | K(v, h) => h(v) }", Accepts),
    ("let f = x => switch x { | K(v, _) => v }", Refuses),
    ("let f = x => switch x { | K(v, _) => [v] }", Refuses),
    ("let f = x => switch x { | K(v, _) => {c: v} }", Refuses),
    (
        "let f = (x, y) => switch (x, y) { | (K(v, _), K(_, h)) => h(v) }",
        Refuses,
    ),
    (
        "let f = (x, y) => switch (x, y) { | (K(v, h), K(w, i)) => add(h(v), i(w)) }",
        Accepts,
    ),
    (
        "let r = {c: None}\nlet f = x => switch x { | K(v, _) => { r.c = Some(v)\n 1 } }",
        Refuses,
    ),
    (
        "let f = (type a, x: ex<a>): a => switch x { | P(a, b) => (a, b) | O(n) => n }",
        Accepts,
    ),
    (
        "let f = (type a, x: ex<a>): a => switch x { | P(a, b) => (b, a) | O(n) => n }",
        Refuses,
    ),
    (
        "let f = (type a, x: g<a>): a => switch x { | I(_) as y => switch y { | I(n) => n } | S(s) => s }",
        Accepts,
    ),
    (
        "let f = (type a, x: g<a>): string => switch x { | I(_) | S(_) => \"\" }",
        Refuses,
    ),
    (
        "let f = (type a, x: g<a>, y: a): int => switch x { | I(_) | I(_) => y | S(_) => 1 }",
        Refuses,
    ),
    (
        "let f = (type a, x: g<a>, z: a) => switch x { | I(n) => eq(n, z) | S(s) => eq(s, z) }",
        Accepts,
    ),
    (
        "let f = (type a, x: g<a>) => switch x { | I(n) => n | S(s) => s }",
        Refuses,
    ),
    (
        "let f = (type a, x: a) => switch x { | I(n) => n }",
        Refuses,
    ),
    (
        "let f = (type a, x: g<a>): a => switch x { | I(n) if eq(n, 1) => n | I(_) => 2 | S(s) => s }",
        Accepts,
    ),
    (
        "let f = (type a, x: g<a>, y: a): a => switch (x, y) { | (I(n), m) => add(n, m) | (S(s), t) => cat(s, t) }",
        Accepts,
    ),
    (
        "let f = (type a, x: g<a>, y: a): a => switch (y, x) { | (m, I(n)) => add(n, m) | (t, S(s)) => cat(s, t) }",
        Accepts,
    ),
    (
        "let f = (type a, x: g<a>, y: a): int => switch (y, x) { | (3, I(n)) => n | _ => 1 }",
        Refuses,
    ),
    (
        "let f = (type a, x: g<a>, y: a): int => switch (x, y) { | (I(n), 3) => n | _ => 1 }",
        Accepts,
    ),
    (
        "let f = (type a, x: option<g<a>>, d: a): a => switch x { | Some(I(n)) => n | Some(S(s)) => s | None => d }",
        Accepts,
    ),
    (
        "let f = (type a, x: g<a>): a => switch x { | I(n) => { let h = m => add(m, n)\n h(1) } | S(s) => s }",
        Accepts,
    ),
    (
        "let f = (type a, x: g<a>): (a => a) => switch x { | I(n) => m => add(m, n) | S(s) => t => cat(t, s) }",
        Accepts,
    ),
    (
        "let f = (type a, x: g<a>): (a => a) => switch x { | I(n) => m => add(m, n) | S(s) => t => add(t, s) }",
        Refuses,
    ),
    (
        "let f = (type a, x: g<a>): a => switch x { | I(n) => switch x { | I(m) => add(n, m) | S(_) => n } | S(s) => s }",
        Refuses,
    ),
    (
        "type t\nlet f = (e: eq<t, int>, x: t): int => switch e { | Refl => x }",
        Refuses,
    ),
    (
        "type t<'a>\nlet f = (e: eq<t<int>, t<string>>) => switch e { | Refl => 1 }",
        Refuses,
    ),
    (
        "let f = (e: eq<int, string>) => switch e { | Refl => 1 }",
        Refuses,
    ),
    (
        "let f = (type a, e: eq<array<a>, array<int>>, x: a): int => switch e { | Refl => x }",
        Accepts,
    ),
    (
        "let f = (type a, e: eq<a, a => int>) => switch e { | Refl => 1 }",
        Accepts,
    ),
    (
        "let f = (type a, e: eq<a, array<a>>) => switch e { | Refl => 1 }",
        Accepts,
    ),
    (
        "type r<'a> = {g: g<'a>, v: 'a}\nlet f = (type a, r: r<a>): int => switch r { | {g: I(_), v} => v | {g: S(s)} => 1 }",
        Accepts,
    ),
    (
        "type r<'a> = {g: g<'a>, v: 'a}\nlet f = (type a, r: r<a>): int => switch r { | {g: I(_), v} => v | {g: S(_), v} => v }",
        Refuses,
    ),
    (
        "let f = (type a, x: g<a>, l: array<a>): int => switch x { | I(_) => switch l { | [a] => a | _ => 0 } | S(_) => 0 }",
        Accepts,
    ),
    (
        "let f = (type a, x: g<a>): a => switch x { | I(n) => (n: a) | S(s) => (s: a) }",
        Accepts,
    ),
    (
        "let f = (type a, x: g<a>): a => switch x { | I(n) => (n: int) | S(s) => (s: string) }",
        Accepts,
    ),
    (
        "let f = (type a, x: g<a>, y: a) => switch x { | I(_) => (y: int) | S(_) => 3 }",
        Accepts,
    ),
    (
        "let f = (type a, x: g<a>, y: a) => switch x { | I(_) => y | S(_) => y }",
        Accepts,
    ),
    (
        "let f = (type a, x: g<a>, y: a) => switch x { | I(_) => [y, 1] | S(_) => [] }",
        Refuses,
    ),
    (
        "let f = (type a, x: g<a>) => switch x { | I(n) => Some(n) | S(_) => None }",
        Accepts,
    ),
    (
        "type rec w<_> = W(g<'a>, 'a => 'b): w<'b>\nlet f = (type b, w: w<b>): b => switch w { | W(I(n), h) => h(n) | W(S(s), h) => h(s) }",
        Accepts,
    ),
    (
        "type rec w<_> = W(g<'a>, 'a => 'b): w<'b>\nlet f = (type b, w: w<b>): b => switch w { | W(I(_), h) => h(\"\") | W(S(s), h) => h(s) }",
        Refuses,
    ),
    (
        "type rec c<'a> = C('b): c<array<'b>> constraint 'a = array<'b>\nlet f = x => switch x { | C(v) => v }",
        Accepts,
    ),
    (
        "type rec c<'a> = C('b): c<array<'b>> constraint 'a = array<'b>\nlet f = (x: c<array<string>>) => switch x { | C(v) => (v: int) }",
        Refuses,
    ),
    (
        "module N = {type rec h<_> = H(int): h<int>}\nlet f = (x: N.h<int>) => switch x { | H(n) => n }",
        Refuses,
    ),
    (
        "let f = (type a, x: g<a>, y: a): a => switch x { | I(n) => add(y, n) | S(s) => cat(y, s) }",
        Accepts,
    ),
    (
        "let f = (type a, x: g<a>, y: a): a => switch x { | I(n) => cat(y, n) | S(s) => cat(y, s) }",
        Refuses,
    ),
    (
        "let f = (type a, x: g<a>, h: a => a): a => switch x { | I(n) => h(n) | S(s) => h(s) }",
        Accepts,
    ),
    (
        "let f = (type a, x: g<a>, h: a => a): a => switch x { | I(n) => h(n) | S(_) => h(1) }",
        Refuses,
    ),
    (
        "let f = (type a, x: g<a>): a => switch x { | I(n) => if eq(n, 1) { 2 } else { n } | S(s) => s }",
        Accepts,
    ),
    (
        "let f = (type a, x: g<a>, y) => switch x { | I(_) => eq(y, 1) | S(_) => eq(y, \"\") }",
        Refuses,
    ),
    (
        "let rec f = (type a, x: g<a>): a => switch x { | I(n) => n | S(_) => \"\" }",
        Accepts,
    ),
    (
        "type n = I(bool)\nlet f = (x: g<int>) => switch x { | I(n) => n }",
        Accepts,
    ),
    (
        "type n = I(bool)\nlet f = x => switch x { | I(n) => n }",
        Accepts,
    ),
    (
        "type t\nlet f = (e: eq<t, int>, x: t): string => switch e { | Refl => x }",
        Refuses,
    ),
    (
        "type t = private int\nlet f = (e: eq<t, int>) => switch e { | Refl => 1 }",
        Accepts,
    ),
    (
        "type a1 = {x: int}\ntype b1 = {x: int}\nlet f = (e: eq<a1, b1>) => switch e { | Refl => 1 }",
        Refuses,
    ),
    (
        "type a1 = {x: int}\ntype b1 = {y: int}\nlet f = (e: eq<a1, b1>) => switch e { | Refl => 1 }",
        Refuses,
    ),
    (
        "let f = (type a, x: g<a>) => switch x { | (I(_): g<a>) => 1 | S(_) => 2 }",
        Accepts,
    ),
    (
        "let f = (type a, x: g<a>) => switch x { | (I(_): g<int>) => 1 | S(_) => 2 }",
        Refuses,
    ),
    (
        "let f = (type a, x: array<g<a>>): option<a> => switch x { | [I(n), I(m)] => Some(add(n, m)) | [S(s)] => Some(s) | _ => None }",
        Accepts,
    ),
    (
        "let f = x => switch x { | (K(v, h) as k) => { let _ = k\n h(v) } }",
        Accepts,
    ),
    (
        "let f = x => switch x { | K(v, h) as k => switch k { | K(w, _) => h(w) } }",
        Refuses,
    ),
    ("let f = x => try x() catch { | _ => 1 }", Accepts),
    (
        "let f = (type a, x: g<a>, y: a): a => { let z = switch x { | I(n) => add(n, y) | S(_) => 1 }\n switch x { | I(_) => z | S(s) => s } }",
        Accepts,
    ),
    (
        "let f = (type a, x: g<a>): a => switch x { | I(n, m) => n | S(s) => s }",
        Refuses,
    ),
    (
        "let f = (type a b, x: g<a>, y: g<b>, e: eq<a, b>): b => switch (e, x, y) { | (Refl, I(n), I(m)) => add(n, m) | (Refl, S(s), S(_)) => s }",
        Accepts,
    ),
    (
        "let f = (type a b, x: g<a>, y: g<b>, e: eq<a, b>): b => switch (e, x, y) { | (Refl, I(n), S(m)) => n | _ => assert(false) }",
        Refuses,
    ),
    (
        "let f = (type a b, q: eq<a, b>, y: b, x) => switch q { | Refl if eq(x, y) => switch q { | Refl => (x: a) } | _ => (x: b) }",
        Refuses,
    ),
    (
        "let f = (type a b, q: eq<a, b>, y: b, x) => switch q { | Refl if eq(x, y) => (x: a) | _ => (x: b) }",
        Refuses,
    ),
    (
        "let f = (type a b, q: eq<a, b>, y: b, x) => switch q { | Refl => { let _ = eq(x, y)\n switch q { | _ => { let _ = (x: a)\n 1 } } } }",
        Refuses,
    ),
    (
        "let f = (type a, q: g<a>) => switch q { | I(_) as w => w | S(_) as w => w }",
        Refuses,
    ),
    (
        "let f = q => switch q { | (I(_), y) => y | (_, z) => z }",
        Accepts,
    ),
    (
        "let f = q => switch q { | (I(_), (1, _)) => 1 | (I(_), (_, \"\")) => 2 }",
        Accepts,
    ),
    (
        "let f = q => switch q { | [I(_)] => q | [I(_), I(m)] => [I(m)] | _ => [] }",
        Accepts,
    ),
    (
        "let f = q => switch q { | (I(_) as w, _) => w | (_, w) => w }",
        Accepts,
    ),
    (
        "let f = q => switch q { | (I(_), w) => w | (_, w) => w(1) }",
        Refuses,
    ),
    (
        "let f = x => { let r = switch x { | K(_, _) => {c: None} }\n r.c = Some(1)\n r }",
        Accepts,
    ),
    (
        "let f = (type a, x: ex<a>) => switch x { | P(_, _) as w => (w: ex<a>) | O(_) as w => w }",
        Accepts,
    ),
    ("let f = x => switch x { | P(_, _) as w => w }", Accepts),
    ("let f = x => switch x { | K(_, _) as k => k }", Accepts),
    ("let f = q => switch q { | Refl => q }", Accepts),
    (
        "let f = (type a, q: g<a>, d) => switch q { | I(_) => d | S(_) => d }",
        Accepts,
    ),
    (
        "let f = (type a, q: g<a>, d, e) => switch q { | I(_) => d(e) | S(_) => e }",
        Accepts,
    ),
];

/// The same with the constructors of a unit `Dep`, which has the types of [`MATCHED`] and
/// those of [`MORE`], and of modules: where OCaml's error starts, or `None`.
const PATHS: &[(&str, Option<&str>)] = &[
    (
        "let f = (type a, x: Dep.g<a>): a => switch x { | Dep.I(n) => n | Dep.S(s) => s }",
        None,
    ),
    (
        "let f = (type a, x: Dep.g<a>): a => switch x { | Dep.I(n) => n | S(s) => s }",
        Some("1:66"),
    ),
    ("let f = x => switch x { | Dep.I(n) => n }", None),
    (
        "let f = x => switch x { | Dep.I(n) => n | Dep.S(_) => 1 }",
        Some("1:43"),
    ),
    (
        "open Dep\nlet f = (type a, x: g<a>): a => switch x { | I(n) => n | S(s) => s }",
        None,
    ),
    (
        "open Dep\nlet f = (type a, x: M.h<a>): a => switch x { | M.H(n) => n | M.T(s) => s }",
        None,
    ),
    (
        "let f = (type a, x: Dep.M.h<a>): a => switch x { | Dep.M.H(n) => n | Dep.M.T(s) => s }",
        None,
    ),
    (
        "let f = (type a, x: Dep.M.h<a>): a => switch x { | Dep.M.H(n) => n | Dep.M.T(_) => 2 }",
        Some("1:84"),
    ),
    (
        "let f = (type a, x: Dep.M.h<a>): a => switch x { | Dep.H(n) => n }",
        Some("1:52"),
    ),
    ("let f = x => switch x { | Nope.I(n) => n }", Some("1:27")),
    ("let f = x => switch x { | Dep.Q(n) => n }", None),
    ("let f = x => switch x { | Dep.K(v, h) => h(v) }", None),
    ("let f = x => switch x { | Dep.K(v, _) => v }", Some("1:42")),
    (
        "let f = (type a, e: Dep.eq<a, int>, x: a): int => switch e { | Dep.Refl => x }",
        None,
    ),
    (
        "let f = (type a, x: Dep.ex<a>): a => switch x { | Dep.P(a, b) => (a, b) | Dep.O(n) => n }",
        None,
    ),
    (
        "type rec g<_> = I(int): g<int>\nlet f = (type a, x: Dep.g<a>): a => switch x { | Dep.I(n) => n | Dep.S(s) => s }",
        None,
    ),
    (
        "type rec g<_> = I(int): g<int>\nlet f = (x: Dep.g<int>, y: g<int>) => switch (x, y) { | (Dep.I(n), I(_)) => n }",
        None,
    ),
    (
        "module N = {type rec g<_> = Int(int): g<int> | Str(string): g<string>}\nlet f = (type a, x: N.g<a>): a => switch x { | N.Int(n) => n | N.Str(s) => s }",
        None,
    ),
    (
        "module N = {type rec g<_> = Int(int): g<int> | Str(string): g<string>}\nlet f = (type a, x: N.g<a>): a => switch x { | N.Int(n) => n | N.Str(_) => 1 }",
        Some("2:76"),
    ),
    (
        "module N = Dep.M\nlet f = (type a, x: N.h<a>): a => switch x { | N.H(n) => n | Dep.M.T(s) => s }",
        None,
    ),
    (
        "module N = Dep\nlet f = (type a, x: N.g<a>): a => switch x { | N.I(n) => n | Dep.S(s) => s }",
        None,
    ),
    (
        "let f = (x: unknown) => switch x { | Unknown(_) => 1 }",
        None,
    ),
    (
        "let f = (x: unknown) => switch x { | Unknown(v) => v }",
        Some("1:52"),
    ),
    (
        "type n = Unknown(int) | Z\nlet f = x => switch x { | Unknown(n) => n | Z => 2 }",
        None,
    ),
];

const MORE: &str =
    "module M = {type rec h<_> = H(int): h<int> | T(string): h<string>}\ntype p = Q(int)\n";

/// Through an alias of a module of the unit. (R6d)
const ALIASED: &[(&str, Option<&str>)] = &[
    (
        "module N = {type rec g<_> = Int(int): g<int> | Str(string): g<string>}\nmodule O = N\nlet f = (type a, x: O.g<a>): a => switch x { | O.Int(n) => n | N.Str(s) => s }",
        None,
    ),
    (
        "module N = {type rec d<_, _> = D('a, 'b): d<'a, 'b>}\nmodule O = N\nlet f = (type a b, x: O.d<a, b>): (a, b) => switch x { | O.D(p, q) => (p, q) }",
        None,
    ),
    (
        "module M = {type rec g<_> = Int(int): g<int> | Str(string): g<string>}\nmodule N = M\nlet f = (type a, x: N.g<a>): a => switch x { | N.Int(n) => n | N.Str(s) => s }",
        None,
    ),
    (
        "module M = {type rec g<_> = Int(int): g<int> | Str(string): g<string>}\nmodule N = M\nlet f = (type a, x: N.g<a>): a => switch x { | N.Int(n) => n | N.Str(_) => 1 }",
        Some("3:76"),
    ),
    (
        "module M = {type rec g<_> = Int(int): g<int> | Str(string): g<string>}\nmodule N = M\nlet f = (type a, x: M.g<a>): a => switch x { | N.Int(n) => n | M.Str(s) => s }",
        None,
    ),
    (
        "module M = {type rec g<_> = Int(int): g<int> | Str(string): g<string>}\nmodule N = M\nlet f = (type a, x: N.g<a>, y: M.g<a>): a => switch (x, y) { | (N.Int(n), M.Int(_)) => n | (N.Str(s), M.Str(_)) => s }",
        None,
    ),
    (
        "module M = {type rec g<_> = Int(int): g<int> | Str(string): g<string>}\nmodule N = M\nlet f = (x: N.g<int>) => switch x { | N.Int(n) => n }",
        None,
    ),
    (
        "module M = {type d<'a> = D('a) constraint 'a = array<'b>}\nmodule N = M\ntype rec eq<_, _> = Refl: eq<'a, 'a>\nlet f = (type a b, e: eq<N.d<array<a>>, N.d<array<b>>>, x: a): b => switch e { | Refl => x }",
        None,
    ),
    (
        "module M = {type d<'a> = D('a) constraint 'a = array<'b>}\nmodule N = M\ntype rec eq<_, _> = Refl: eq<'a, 'a>\nlet f = (type a b, e: eq<N.d<array<a>>, M.d<array<b>>>, x: a): b => switch e { | Refl => x }",
        None,
    ),
    (
        "module M = {type d<'a> = D('a) constraint 'a = array<'b>}\nmodule N = M\ntype rec eq<_, _> = Refl: eq<'a, 'a>\nlet f = (type a, e: eq<N.d<array<a>>, M.d<array<int>>>, x: a): string => switch e { | Refl => x }",
        Some("4:95"),
    ),
    (
        "module M = {type rec d<'a> = D('b): d<array<'b>> constraint 'a = array<'b>}\nmodule N = M\nlet f = (type a, x: N.d<array<a>>): a => switch x { | N.D(y) => y }",
        None,
    ),
];

/// What the new checker says of a match on a GADT: where its error starts. The types of an
/// accepted program are today's, and the unit ends in no arm.
fn match_says(library: &Library, side: &mut NewSide, text: &str) -> Result<Option<String>, String> {
    let (arena, structure) = parsed(text);
    let unit = unit_of(&arena, &structure);
    let checked = side.worker.walk(&unit, &mut side.units);
    let error = side.worker.w.error;
    let arm = side.worker.c.arms.current;
    side.reset();
    match checked {
        Ok(_) => {
            let todays = old_values_in(&library.registry, &[], text);
            for ways in WAYS {
                let own = new_values(side, text, ways);
                // A type of a module of the unit is printed here without the module.
                let same = match (&own, &todays) {
                    (Verdict::Accepted(own), Verdict::Accepted(todays)) => {
                        own.replace("N.g<", "g<") == todays.replace("N.g<", "g<")
                    }
                    _ => false,
                };
                if !same {
                    return Err(format!("{own:?}, today {todays:?}"));
                }
            }
            (arm == ArmId::UNIT)
                .then_some(None)
                .ok_or(format!("ends in {arm:?}"))
        }
        // Not for want of the standard library.
        Err(Stop::Error)
            if let Some(error) = error
                && !matches!(
                    error.kind,
                    ErrorKind::UnboundValue | ErrorKind::UnboundLabel
                ) =>
        {
            let start = arena.to_location(LocIdx(error.loc)).loc_start;
            Ok(Some(format!(
                "{}:{}",
                start.line,
                start.cnum - start.bol + 1
            )))
        }
        Err(stop) => Err(format!("{stop:?} {error:?}")),
    }
}

#[test]
fn matches_have_ocamls_verdict_and_todays_types() {
    let library = Library::new(&[]);
    let mut side = library.worker();
    side.worker.w.stated_matches = true;
    let mut wrong = Vec::new();
    for &(text, ocaml) in MATCHES {
        let says = match_says(&library, &mut side, &format!("{MATCHED}{text}\n"));
        let same = says
            .as_ref()
            .is_ok_and(|error| error.is_none() == (ocaml == Accepts));
        if !same {
            wrong.push(format!("OCaml {ocaml:?}, here {says:?}: {text}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The module of a constructor is found, used and refused as OCaml does.
#[test]
fn matches_through_a_path_have_ocamls_verdict() {
    let dep = format!("{MATCHED}{MORE}");
    let library = Library::new(&[("Dep", &dep)]);
    let mut wrong = Vec::new();
    for &(text, ocaml) in PATHS.iter().chain(ALIASED) {
        // A new worker: `Dep` is read by this unit.
        let mut side = library.worker();
        side.worker.w.stated_matches = true;
        let says = match_says(&library, &mut side, &format!("{text}\n"));
        if says.as_ref().map(|error| error.as_deref()) != Ok(ocaml) {
            wrong.push(format!("OCaml {ocaml:?}, here {says:?}: {text}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Patterns of a `let` and of parameters, each after [`MATCHED`]: where OCaml's error
/// starts, or `None`.
const BINDINGS: &[(&str, Option<&str>)] = &[
    ("let f = x => { let I(n) = x\n n }", None),
    (
        "let f = (type a, x: g<a>): int => { let I(n) = x\n n }",
        None,
    ),
    ("let f = (type a, x: g<a>): a => { let I(n) = x\n n }", None),
    (
        "let f = (type a, x: g<a>, y: a): int => { let I(_) = x\n y }",
        None,
    ),
    ("let f = x => { let K(v, h) = x\n h(v) }", None),
    ("let f = x => { let K(v, _) = x\n v }", Some("2:2")),
    (
        "let f = x => { let K(v, h) = x and y = 1\n h(v) }",
        Some("1:20"),
    ),
    ("let f = x => { let rec K(v, h) = x\n h(v) }", Some("1:24")),
    (
        "let f = (type a b, e: eq<a, b>, x: a): b => { let Refl = e\n x }",
        None,
    ),
    (
        "let f = (type a b, e: eq<a, b>, x: a): b => { let Refl = e and y = x\n y }",
        Some("1:58"),
    ),
    (
        "let f = (type a b, e: eq<a, b>, x: a): b => { let Refl: eq<a, b> = e\n x }",
        None,
    ),
    (
        "let f = (type a b, e: eq<a, b>, x: a): b => { let Refl: type c. eq<c, c> = Refl\n x }",
        Some("1:51"),
    ),
    (
        "let f = (type a b, e: eq<a, b>, x: a) => { let Refl = e\n (x: b) }",
        None,
    ),
    (
        "let f = (type a b, e: eq<a, b>, x: a) => { let y = { let Refl = e\n (x: b) }\n y }",
        None,
    ),
    ("let Refl = (Refl: eq<int, int>)", None),
    ("let r: eq<int, int> = Refl\nlet Refl = r\nlet y = 1", None),
    ("let r = Refl\nlet Refl = r", None),
    ("let k = K(1, x => x)\nlet K(v, h) = k", Some("2:5")),
    ("let k = K(1, x => x)\nlet K(_, _) = k", Some("2:5")),
    (
        "let k = K(1, x => x)\nlet y = { let K(v, h) = k\n h(v) }",
        None,
    ),
    (
        "let f = (x: ex<(int, string)>) => { let P(a, b) = x\n (a, b) }",
        None,
    ),
    ("let f = (Refl) => 1", None),
    ("let f = (I(n)) => n", None),
    ("let f = (type a b, Refl: eq<a, b>, x: a): b => x", None),
    ("let f = (type a b, x: a, Refl: eq<a, b>): b => x", None),
    ("let f = (type a b, Refl: eq<a, b>, x: a) => x", None),
    ("let f = (type a b, Refl: eq<a, b>, x: a) => (x: b)", None),
    (
        "let f = (type a b c, Refl: eq<a, b>, Refl: eq<b, c>, x: a): c => x",
        None,
    ),
    ("let f = (type a, I(n): g<a>, x: a): a => add(n, x)", None),
    (
        "let f = (type a, I(n): g<a>, S(s): g<a>): a => n",
        Some("1:30"),
    ),
    ("let f = (K(v, h)) => h(v)", None),
    ("let f = (K(v, _)) => v", Some("1:22")),
    ("let f = (K(v, _), K(_, h)) => h(v)", Some("1:33")),
    ("let f = (type a, I(_): g<a>, 3: a) => 1", None),
    ("let f = (type a, 3: a, I(_): g<a>) => 1", Some("1:18")),
    ("let f = (type a, I(_): g<a>, ~d: a=3) => d", Some("1:36")),
    (
        "let f = (type a, I(_): g<a>, x: a, ~d=add(x, 1)) => d",
        None,
    ),
    (
        "let f = (type a, x: a, ~d=add(x, 1), I(_): g<a>) => d",
        Some("1:31"),
    ),
    (
        "let f = (type a b, Refl: eq<a, b>, x: a, ~d: b=x) => 1",
        Some("1:48"),
    ),
    (
        "let f = (type a b, Refl: eq<a, b>) => (x: a) => (x: b)",
        None,
    ),
    (
        "let f: (eq<int, string>, int) => int = (Refl, x) => x",
        Some("1:41"),
    ),
    ("let f: (g<int>, int) => int = (I(n), x) => add(n, x)", None),
    ("let f: (k => int) = (K(v, h)) => h(v)", None),
    (
        "let h = (g: (g<int>, int) => int) => g(I(1), 2)\nlet y = h((I(n), x) => add(n, x))",
        None,
    ),
    ("let f = (type a, (I(_), y): (g<a>, a)): int => y", None),
    ("let f = (type a, (I(_), y): (g<a>, a)) => y", None),
    ("let f = (type a, (y, I(_)): (a, g<a>)): int => y", None),
    ("let f = (type a, I(_) as x: g<a>) => x", None),
    (
        "let f = (type a, q: g<a>, I(_): g<a>, y: a): int => switch q { | I(n) => add(n, y) | S(_) => 1 }",
        Some("1:86"),
    ),
    (
        "let f = (type a b, Refl: eq<a, b>, q: g<a>, y: b): int => switch q { | I(n) => add(n, y) | S(_) => 1 }",
        None,
    ),
    (
        "let f = (type a b, x: a, ~d={ let g = (Refl: eq<a, b>) => (x: b)\n g }) => 1",
        None,
    ),
    (
        "let f = (type a b, Refl: eq<a, b>, y: b, x) => eq(x, y)",
        None,
    ),
    (
        "let rec f = (type a, I(n): g<a>, x: a): int => add(n, x)",
        None,
    ),
    ("let f = (type a, I(_) | S(_): g<a>) => 1", Some("1:18")),
    (
        "let f = (K(v, h): k) => { let K(w, i) = K(v, h)\n i(w) }",
        None,
    ),
    (
        "let f = (K(v, h): k, x) => { let K(w, _) = K(v, h)\n eq(x, w) }",
        Some("2:8"),
    ),
    (
        "let f = (type a b, y: b, x) => { let _ = eq(x, y); (Refl: eq<a, b>) => (x: a) }",
        None,
    ),
    (
        "let f = (type a b, y: b, x) => { let _ = eq(x, y); (Refl: eq<a, b>, z: int) => { let _ = (x: a); z } }",
        None,
    ),
    (
        "let f = (type a b, q: eq<a, b>, y: b, x) => switch q { | Refl if eq(x, y) => (Refl: eq<a, b>) => (x: a) | _ => (_) => y }",
        Some("1:119"),
    ),
    (
        "let f = (type a b, q: eq<a, b>, y: b, x) => switch q { | Refl if eq(x, y) => { let g = (Refl: eq<a, b>) => { let _ = (x: a); 1 }; g(q) } | _ => 1 }",
        None,
    ),
    (
        "let f = (type a b, q: eq<a, b>, y: b, x) => switch q { | Refl if eq(x, y) => { let g = (_: eq<a, b>) => { let _ = (x: a); 1 }; g(q) } | _ => 1 }",
        Some("1:116"),
    ),
];

/// Rows and objects in a match, each after [`MATCHED`], as [`BINDINGS`].
const ROWS: &[(&str, Option<&str>)] = &[
    (
        "type rec v<_> = A: v<[#a]> | B: v<[#a | #b]>\nlet f = (type t, x: v<t>, y: t): int => switch x { | A => switch y { | #a => 1 } | B => switch y { | #a => 1 | #b => 2 } }",
        None,
    ),
    (
        "type rec v<_> = A: v<[#a]> | B: v<[#a | #b]>\nlet f = (type t, x: v<t>): t => switch x { | A => #a | B => #b }",
        None,
    ),
    (
        "type rec v<_> = A: v<[#a]> | B: v<[#a | #b]>\nlet f = (type t, x: v<t>): t => switch x { | A => #b | B => #b }",
        Some("2:51"),
    ),
    (
        "type rec v<_> = A: v<[#a]> | B: v<[#a | #b]>\nlet f = (type t, x: v<t>, y: t): int => switch (x, y) { | (A, #a) => 1 | (B, #b) => 2 | (B, #a) => 3 }",
        None,
    ),
    (
        "type rec v<_> = A: v<[#a]> | B: v<[#a | #b]>\nlet f = (type t, x: v<t>, y: t): int => switch (x, y) { | (A, #b) => 1 | _ => 2 }",
        Some("2:63"),
    ),
    (
        "let f = (e: eq<[#a], [#a | #b]>) => switch e { | Refl => 1 }",
        Some("1:50"),
    ),
    (
        "let f = (e: eq<[#a], [#b]>) => switch e { | Refl => 1 }",
        Some("1:45"),
    ),
    (
        "let f = (e: eq<[> #a], [#a | #b]>) => switch e { | Refl => 1 }",
        None,
    ),
    (
        "let f = (e: eq<[> #a], [> #b]>) => switch e { | Refl => 1 }",
        None,
    ),
    (
        "let f = (e: eq<[< #a | #b], [#a | #b]>) => switch e { | Refl => 1 }",
        None,
    ),
    (
        "let f = (type a, e: eq<[#x(a)], [#x(int)]>, y: a): int => switch e { | Refl => y }",
        None,
    ),
    (
        "let f = (type a, e: eq<[#x(a) | #y], [#x(int) | #y]>, y: a): int => switch e { | Refl => y }",
        None,
    ),
    (
        "let f = (type a, e: eq<[#x(a)], [#x(int) | #y]>, y: a): int => switch e { | Refl => y }",
        Some("1:77"),
    ),
    (
        "let f = (type a, e: eq<[> #x(a)], [> #x(int)]>, y: a): int => switch e { | Refl => y }",
        None,
    ),
    (
        "let f = (type a, e: eq<a, [#a | #b]>, y: a) => switch e { | Refl => switch y { | #a => 1 | #b => 2 } }",
        None,
    ),
    (
        "let f = (type a, e: eq<a, [#a | #b]>, y: a) => switch e { | Refl => switch y { | #a => 1 | _ => 2 } }",
        None,
    ),
    (
        "let f = (type a, e: eq<a, [> #a]>, y: a) => switch e { | Refl => switch y { | #a => 1 | _ => 2 } }",
        Some("1:58"),
    ),
    (
        "let f = (type a, e: eq<a, [< #a | #b]>, y: a) => switch e { | Refl => 1 }",
        Some("1:63"),
    ),
    (
        "let f = (type a, e: eq<a, {\"x\": int}>, y: a) => switch e { | Refl => y[\"x\"] }",
        None,
    ),
    (
        "let f = (type a, e: eq<{\"x\": a}, {\"x\": int}>, y: a): int => switch e { | Refl => y }",
        None,
    ),
    (
        "let f = (e: eq<{\"x\": int}, {\"x\": string}>) => switch e { | Refl => 1 }",
        Some("1:60"),
    ),
    (
        "let f = (e: eq<{\"x\": int}, {\"y\": int}>) => switch e { | Refl => 1 }",
        Some("1:57"),
    ),
    (
        "let f = (e: eq<{\"x\": int}, {\"x\": int, \"y\": int}>) => switch e { | Refl => 1 }",
        Some("1:67"),
    ),
    (
        "let f = (e: eq<{.. \"x\": int}, {\"x\": int, \"y\": int}>) => switch e { | Refl => 1 }",
        None,
    ),
    (
        "let f = (x, y) => switch (x, y) { | (I(_), #a) => 1 | (I(_), #b) => 2 }",
        None,
    ),
    (
        "let f = (type a, x: g<a>, y) => switch (x, y) { | (I(_), #a) => 1 | (S(_), #b) => 2 }",
        None,
    ),
    (
        "let f = (type a, x: g<a>, y) => switch (x, y) { | (I(_), #a) => 1 | (S(_), #b) => 2 | (_, _) => 3 }",
        None,
    ),
    (
        "let f = (type a, x: g<a>, y) => switch (x, y) { | (I(_), #a(1)) => 1 | (S(_), #a(_)) => 2 | (_, #b) => 3 }",
        None,
    ),
    (
        "let f = (type a, x: g<a>, y: a) => switch (x, #p(y)) { | (I(_), #p(1)) => 1 | (S(_), #p(\"\")) => 2 | _ => 3 }",
        None,
    ),
    (
        "let f = (type a, x: g<a>) => switch x { | I(_) => #a | S(_) => #b }",
        None,
    ),
    (
        "let f = (type a, x: g<a>): [> #a] => switch x { | I(_) => #a | S(_) => #b }",
        None,
    ),
    (
        "let f = (type a, x: g<a>, y: a) => switch x { | I(_) => #i(y) | S(_) => #o }",
        None,
    ),
    (
        "let f = (type a, x: g<a>, y: a) => switch x { | I(n) => #i(n) | S(_) => #o }",
        None,
    ),
    (
        "type rec o<_> = O('a, [#t('a)]): o<int>\nlet f = x => switch x { | O(_, #t(_)) => 1 }",
        None,
    ),
    (
        "type rec o<_> = O('a, [#t('a)]): o<int>\nlet f = x => switch x { | O(_, #t(v)) => v }",
        Some("2:42"),
    ),
    (
        "type rec o<_> = O([> #a] as 'r): o<'r>\nlet f = x => switch x { | O(v) => v }",
        None,
    ),
    (
        "type rec o<_> = O([> #a] as 'r): o<int>\nlet f = x => switch x { | O(#a) => 1 | O(_) => 2 }",
        None,
    ),
    (
        "type rec o<_> = O([> #a] as 'r): o<int>\nlet f = x => switch x { | O(v) => v }",
        Some("2:35"),
    ),
    (
        "type rec o<_> = O([> #a] as 'r, 'r => int): o<int>\nlet f = x => switch x { | O(v, h) => h(v) }",
        None,
    ),
    (
        "type rec o<_> = O([> #a] as 'r, 'r => int): o<int>\nlet f = x => switch x { | O(_, h) => h(#a) }",
        None,
    ),
    (
        "type rec o<_> = O([> #a] as 'r, 'r => int): o<int>\nlet f = x => switch x { | O(_, h) => h(#b) }",
        Some("2:40"),
    ),
    (
        "type rec o<_> = O({.. \"x\": int}): o<int>\nlet f = x => switch x { | O(v) => v[\"x\"] }",
        None,
    ),
    (
        "type rec o<_> = O({.. \"x\": int}): o<int>\nlet f = x => switch x { | O(v) => v }",
        Some("2:35"),
    ),
    (
        "type rec o<_> = O({.. \"x\": int}): o<{\"x\": int}>\nlet f = (x: o<{\"x\": int, \"y\": int}>) => switch x { | O(v) => v[\"y\"] }",
        Some("2:54"),
    ),
    (
        "type p = private [> #a]\nlet f = (e: eq<p, [#a | #b]>) => switch e { | Refl => 1 }",
        None,
    ),
    (
        "type p = private [> #a]\nlet f = (e: eq<p, [#b]>) => switch e { | Refl => 1 }",
        Some("2:42"),
    ),
    (
        "type t2<'a> = [#p('a) | #q('a)]\nlet f = (type a, x: g<a>, y: t2<a>) => switch (x, y) { | (I(_), #p(1)) => 1 | (S(_), #q(\"\")) => 2 | _ => 3 }",
        None,
    ),
    (
        "let f = (type a b, e: eq<a, b>, y: [#t(a)]): [#t(b)] => switch e { | Refl => y }",
        None,
    ),
    (
        "let f = (type a b, e: eq<a, b>, y: {\"x\": a}): {\"x\": b} => switch e { | Refl => y }",
        None,
    ),
    (
        "let f = (type a b, e: eq<[#t(a)], [#t(b)]>, y: a): b => switch e { | Refl => y }",
        None,
    ),
    (
        "let f = (type a, e: eq<a, [#t(a)]>) => switch e { | Refl => 1 }",
        None,
    ),
    (
        "let f = (x: g<int>, y: [> #a]) => switch (x, y) { | (I(_), #a) => 1 | (I(_), _) => 2 }",
        None,
    ),
    ("let f = (#a, I(n)) => n", None),
    ("let f = (I(n), #a | #b) => n", None),
    (
        "let f = (type a, I(_): g<a>, #a(y): [#a(a)]): int => y",
        None,
    ),
];

/// `async` functions with a parameter of a GADT.
const ASYNC: &[(&str, Option<&str>)] = &[
    ("let f = async (type a, I(n): g<a>): a => n", None),
    (
        "let f = async (type a, I(n): g<a>): promise<a> => n",
        Some("1:51"),
    ),
    (
        "let f = async (type a, I(n): g<a>): promise<a> => { let y = n; y }",
        Some("1:64"),
    ),
    ("let f = async (type a, I(_): g<a>, x: a) => x", None),
    (
        "let f = async (type a, I(_): g<a>, x: a): promise<int> => x",
        Some("1:59"),
    ),
    (
        "let f = async (type a, I(_): g<a>, x: a): promise<int> => \"\"",
        Some("1:59"),
    ),
    ("let f = async (K(v, h)) => h(v)", None),
    ("let f = async (K(v, _)) => v", Some("1:28")),
    (
        "let f = async (type a b, Refl: eq<a, b>, x: a): promise<b> => x",
        Some("1:63"),
    ),
    (
        "let f = async (type a b, Refl: eq<a, promise<b>>, x: b): a => x",
        Some("1:63"),
    ),
    (
        "let f = async (type a, Refl: eq<a, promise<int>>): a => 1",
        Some("1:57"),
    ),
    (
        "let f = async (type a, Refl: eq<a, promise<int>>): a => \"\"",
        Some("1:57"),
    ),
    (
        "let f = async (type a, Refl: eq<a, promise<int>>, x: a): promise<a> => await x",
        Some("1:78"),
    ),
    ("let f = async (type a, Refl: eq<a, int>): a => 1", None),
    ("let f: g<int> => promise<int> = async (I(n)) => n", None),
    ("let f: g<int> => int = async (I(n)) => n", Some("1:31")),
    (
        "let f: g<int> => promise<string> = async (I(n)) => n",
        Some("1:52"),
    ),
    ("let f = async (~d=1, I(n)) => add(d, n)", None),
    (
        "let f = async (type a, I(n): g<a>) => async (x: a) => add(x, n)",
        None,
    ),
    (
        "let f = async (type a, x: g<a>): promise<a> => switch x { | I(n) => n | S(s) => s }",
        Some("1:69"),
    ),
    (
        "let y = { let f = async (type a, I(n): g<a>, x: a): promise<a> => x; let z: promise<string> = f(I(1), 2); z }",
        Some("1:67"),
    ),
];

/// The types of [`COPIES`].
const PAIRS: &str = "type two<'x, 'y> = {l: 'x, r: 'y}\n\
    type pair<'x> = {p: 'x, q: 'x}\n\
    type u<'x> = U('x, 'x) | N\n\
    let app = (h, x) => h(x)\n\
    ";

/// Values whose expected type has one variable twice, under an equation (`separate`,
/// compiler/ml/typecore.ml:3987, 4305, 4706): each part meets a copy of its own.
const COPIES: &[(&str, Option<&str>)] = &[
    (
        "let f = (type a, e: eq<a, int>, x: a, z) => switch e { | Refl => { let t = (U(z, 1): u<a>); 1 } }",
        None,
    ),
    (
        "let f = (type a, e: eq<a, int>, x: a, z) => switch e { | Refl => { let t = Some((U(z, 1): u<a>)); 1 } }",
        None,
    ),
    (
        "let f = (type a, e: eq<a, int>, z) => switch e { | Refl => { let t: u<a> = U(z, 1); (t: u<a>) } }",
        Some("1:81"),
    ),
    (
        "let f = (type a b, e: eq<b, a>, x: a, y: a, z) => switch e { | Refl => { (U(z, x): u<b>) } }",
        Some("1:80"),
    ),
    (
        "let f = (type a b, e: eq<b, a>, x: a, y: a, z) => switch e { | Refl => { ({c: U(x, z)}: box<u<b>>) } }",
        Some("1:84"),
    ),
    (
        "let f = (type a b, e: eq<int, a>, x: a, y: int, z) => switch e { | Refl => { app(w => (U(1, z): u<a>), z) } }",
        Some("1:93"),
    ),
    (
        "let f = (type a b, e: eq<a, b>, x: a, y: a, z): u<u<b>> => switch e { | Refl => { U(U(z, x), (U(1, (y: b)): u<b>)) } }",
        Some("1:90"),
    ),
    (
        "let f = (type a b, e: eq<int, a>, x: a, y: b, z) => switch e { | Refl => { (U(U(1, z), U((x: a), (x: a))): u<u<a>>) } }",
        Some("1:84"),
    ),
    (
        "let f = async (type a b, Refl: eq<(a, b), (int, int)>, x: a, y: int, z) => { app(w => (U(U((1: a), x), U(z, 1)): u<u<a>>), y) }",
        None,
    ),
    (
        "let f = (type a b, e: eq<int, a>, x: a, y: b, z): u<u<a>> => switch e { | Refl => { (U((U(z, 1): u<a>), U((1: a), x)): u<u<a>>) } }",
        None,
    ),
    (
        "let f = (type a b, e: eq<(a, b), (int, int)>, x: a, y: a, z) => switch e { | Refl => { (U([y, z], ([(y: int), (x: int)]: array<int>)): u<array<int>>) } }",
        None,
    ),
    (
        "let f = (type a b, e: eq<a, int>, x: a, y: b, z) => switch e { | Refl => { let t1 = [(1: a), (1: a)]; app(w => (U(U(z, x), U((z: a), 1)): u<u<a>>), y) } }",
        None,
    ),
    (
        "let f = (type a b, e: eq<u<a>, u<int>>, x: a, y: int, z): u<a> => switch e { | Refl => { let t1 = U((1: a), 1); if eq(y, x) { t1 } else { U(z, (x: a)) } } }",
        Some("1:139"),
    ),
    (
        "let f = (type a b, e: eq<a, int>, x: a, y: a, z) => switch e { | Refl => { let t1 = (U(z, 1): u<a>); if eq(1, y) { app(w => U(1, (x: a)), 1) } else { U((x: a), 1) } } }",
        Some("1:116"),
    ),
    (
        "let f = (type a b, e: eq<u<a>, u<int>>, x: a, y: a, z): (int => a) => switch e { | Refl => { let t1 = (U(U((x: a), (z: a)), (U(z, 1): u<a>)): u<u<a>>); (p2 => (x: a)) } }",
        None,
    ),
    (
        "let f = (type a b, e: eq<(a, b), (int, int)>, x: a, y: b, z) => switch e { | Refl => { let t1 = U(U(x, (y: int)), (U(x, x): u<int>)); (U(U(1, z), U(1, x)): u<u<int>>) } }",
        Some("1:147"),
    ),
    (
        "let f = (type a b, Refl: eq<u<a>, u<int>>, x: a, y: a, z): u<u<int>> => { if eq(1, 1) { U(if eq(1, 1) { U(z, (1: int)) } else { U(x, (y: int)) }, U((1: int), x)) } else { U((U((z: int), z): u<int>), (U(1, (1: int)): u<int>)) } }",
        Some("1:129"),
    ),
    (
        "let f = (type a, e: eq<a, int>, x: a, z): (int => array<a>) => switch e { | Refl => p => [z, 1] }",
        Some("1:94"),
    ),
    (
        "let f = (type a, e: eq<a, int>, x: a, z) => switch e { | Refl => { let t: int => array<a> = p => [z, 1]; 1 } }",
        Some("1:102"),
    ),
    (
        "let f = (type a, e: eq<a, int>, x: a, z): (int => a) => switch e { | Refl => p => if eq(1, 1) { z } else { 1 } }",
        Some("1:108"),
    ),
    (
        "let f = (type a, e: eq<a, int>, x: a, z) => switch e { | Refl => { let t: int => a = p => if eq(1, 1) { z } else { 1 }; 1 } }",
        Some("1:116"),
    ),
    (
        "let f = (type a, e: eq<a, int>, x: a, z): (int => (a, a)) => switch e { | Refl => p => (z, 1) }",
        None,
    ),
    (
        "let f = (type a, e: eq<a, int>, x: a, z) => switch e { | Refl => { let t: int => (a, a) = p => (z, 1); 1 } }",
        None,
    ),
    (
        "let f = (type a, e: eq<a, int>, x: a, z): (a => int) => switch e { | Refl => p => { let _ = [z, p]; let _ = [p, 1]; 1 } }",
        Some("1:113"),
    ),
    (
        "let f = (type a, e: eq<a, int>, x: a, z) => switch e { | Refl => { let t: a => int = p => { let _ = [z, p]; let _ = [p, 1]; 1 }; 1 } }",
        Some("1:121"),
    ),
    (
        "let f = (type a, e: eq<a, int>, x: a, z): (a => a) => switch e { | Refl => p => { let _ = [z, p]; p } }",
        None,
    ),
    (
        "let f = (type a, e: eq<a, int>, x: a, z) => switch e { | Refl => { let t: a => a = p => { let _ = [z, p]; p }; 1 } }",
        None,
    ),
    (
        "let f = (type a, e: eq<a, int>, x: a, z): (a => a) => switch e { | Refl => p => { let _ = [z, p]; let _ = add(p, 1); p } }",
        Some("1:111"),
    ),
    (
        "let f = (type a, e: eq<a, int>, x: a, z) => switch e { | Refl => { let t: a => a = p => { let _ = [z, p]; let _ = add(p, 1); p }; 1 } }",
        Some("1:119"),
    ),
    (
        "let f = (type a, e: eq<a, int>, x: a, z): ((~p: a=?, int) => array<a>) => switch e { | Refl => (~p=?, q) => switch p { | Some(v) => [v, z, 1] | None => [] } }",
        Some("1:140"),
    ),
    (
        "let f = (type a, e: eq<a, int>, x: a, z) => switch e { | Refl => { let t: (~p: a=?, int) => array<a> = (~p=?, q) => switch p { | Some(v) => [v, z, 1] | None => [] }; 1 } }",
        Some("1:148"),
    ),
    (
        "let f = (type a, e: eq<a, int>, x: a, z): ((~p: a=?, int) => array<a>) => switch e { | Refl => (~p=1, q) => [p, z, 1] }",
        Some("1:113"),
    ),
    (
        "let f = (type a, e: eq<a, int>, x: a, z) => switch e { | Refl => { let t: (~p: a=?, int) => array<a> = (~p=1, q) => [p, z, 1]; 1 } }",
        Some("1:121"),
    ),
    (
        "let f = (type a, e: eq<a, int>, x: a, z): ((~p: a=?, int) => array<a>) => switch e { | Refl => (~p=z, q) => [p, 1] }",
        Some("1:113"),
    ),
    (
        "let f = (type a, e: eq<a, int>, x: a, z) => switch e { | Refl => { let t: (~p: a=?, int) => array<a> = (~p=z, q) => [p, 1]; 1 } }",
        Some("1:121"),
    ),
    (
        "let f = (type a, e: eq<a, int>, x: a, z): (((a, a), int) => array<a>) => switch e { | Refl => ((p, r), q) => [p, r, z, 1] }",
        Some("1:120"),
    ),
    (
        "let f = (type a, e: eq<a, int>, x: a, z) => switch e { | Refl => { let t: ((a, a), int) => array<a> = ((p, r), q) => [p, r, z, 1]; 1 } }",
        Some("1:128"),
    ),
    (
        "let f = (type a, e: eq<a, int>, x: a, z): ((a, a) => int) => switch e { | Refl => (p, r) => { let _ = [z, p]; add(r, 1) } }",
        None,
    ),
    (
        "let f = (type a, e: eq<a, int>, x: a, z) => switch e { | Refl => { let t: (a, a) => int = (p, r) => { let _ = [z, p]; add(r, 1) }; 1 } }",
        None,
    ),
    (
        "let f = (type a, e: eq<a, int>, x: a, z): promise<array<a>> => switch e { | Refl => { let g = async (w): array<a> => [z, 1]; g(1) } }",
        None,
    ),
    (
        "let f = async (type a, Refl: eq<a, int>, x: a, z): promise<array<a>> => [z, 1]",
        Some("1:73"),
    ),
    (
        "let f = (type a, Refl: eq<a, int>, x: a, z): array<a> => [z, 1]",
        None,
    ),
    (
        "let f = async (type a, Refl: eq<a, int>, x: a, z): promise<a> => if eq(1, 1) { z } else { 1 }",
        Some("1:91"),
    ),
    (
        "let f = (type a, e: eq<a, int>, z) => switch e { | Refl => { let g: int => promise<array<a>> = async w => [z, 1]; 1 } }",
        Some("1:111"),
    ),
    (
        "let f = (type a, e: eq<a, int>, z) => switch e { | Refl => { let g: g<int> => promise<array<a>> = async (I(n)) => [z, 1]; 1 } }",
        Some("1:119"),
    ),
    (
        "let f = (type a, e: eq<a, int>, z) => switch e { | Refl => { let g: g<int> => array<a> = (I(n)) => [z, 1]; 1 } }",
        None,
    ),
    (
        "let f = (type a b, Refl: eq<(a, b), (int, int)>, x: a, y: int, z) => { let t1 = (p2 => { let _ = add(p2, 1); (U((1: a), (x: a)): u<a>) }); let t3 = ({l: if eq(1, 1) { 1 } else { if eq(1, 1) { x } else { z } }, r: (y: b)}: two<a, b>); app(w => t3, x) }",
        Some("1:179"),
    ),
    (
        "let f = (type a b, e: eq<a, b>, x: a, y: b, z) => switch e { | Refl => { let t1 = ({p: [y, if eq(1, 1) { z } else { x }], q: ([(x: a), (1: a)]: array<a>)}: pair<array<a>>); ({p: if eq(1, 1) { [1, (if eq(1, 1) { x } else { 1 }: a)] } else { [x, (1: a)] }, q: [x, (x: a)]}: pair<array<a>>) } }",
        Some("1:137"),
    ),
    (
        "let f = (type a b, e: eq<(a, b), (int, int)>, x: a, y: int, z): u<(int => int)> => switch e { | Refl => { let t1 = ({l: (x: b), r: if eq(1, 1) { 1 } else { if eq(1, 1) { z } else { if eq(1, 1) { x } else { 1 } } }}: two<b, int>); let t2 = U((p3: a => z), (p4 => (1: int))); U((p5 => { let _ = add(p5, 1); z }), if eq(1, 1) { (p6 => { let _ = add(p6, 1); (y: int) }) } else { (p7 => (1: int)) }) } }",
        Some("1:182"),
    ),
];

/// The types of [`SPREADS`].
const PLAIN: &str = "type rec m = M('v, 'v => int): m | Q(int): m\n\
    type rec one = One('v, 'v => int): one\n\
    type rec n = Z: n | W(int): n\n\
    type rec i<_> = J(int): i<int> | L(int): i<int>\n\
    ";

/// `...t` for a type whose constructors state their results. It does not make a match one on
/// a GADT: with several bindings an existential is refused, and in a match it is not.
const SPREADS: &[(&str, Option<&str>)] = &[
    ("let f = (x: m) => switch x { | ...m => 1 }", None),
    ("let f = (x: m) => switch x { | ...m as y => y }", None),
    ("let f = x => switch x { | ...m => 1 }", None),
    (
        "let f = (x: m) => switch x { | Q(n) => n | ...m => 1 }",
        None,
    ),
    (
        "let f = (x: m) => switch x { | M(v, h) => h(v) | ...m => 1 }",
        None,
    ),
    (
        "let f = (x: m) => switch x { | M(v, h) => v | ...m => 1 }",
        Some("1:43"),
    ),
    ("let f = (x: n) => switch x { | ...n => 1 }", None),
    ("let f = (x: n) => switch x { | ...n as y => y }", None),
    ("let f = (x: n) => switch x { | Z => 1 | ...n => 2 }", None),
    ("let f = (x: one) => switch x { | ...one => 1 }", None),
    ("let f = (x: one) => switch x { | ...one as y => y }", None),
    (
        "let f = (type a, x: (g<a>, m), y: a): int => switch x { | (I(n), ...m) => add(n, y) | (S(_), _) => 1 }",
        None,
    ),
    (
        "let f = (type a, x: (m, g<a>), y: a): int => switch x { | (...m, I(n)) => add(n, y) | (_, S(_)) => 1 }",
        None,
    ),
    (
        "let f = (type a, x: (m, g<a>), y: a): int => switch x { | (...m, I(n)) => y | (_, S(_)) => y }",
        Some("1:92"),
    ),
    (
        "let f = (type a, x: (one, g<a>), y: a) => switch x { | (...one as z, I(n)) => z | (z, S(_)) => z }",
        None,
    ),
    (
        "let f = (x: g<int>) => switch x { | ...g => 1 }",
        Some("1:40"),
    ),
    (
        "let f = (x: i<int>) => switch x { | ...i => 1 }",
        Some("1:40"),
    ),
    ("let f = (x: m) => { let ...m as y = x; y }", Some("1:28")),
    ("let f = (x: n) => { let ...n as y = x; y }", None),
    (
        "let f = (x: m) => { let ...m as y = x and z = 1; y }",
        Some("1:28"),
    ),
    ("let f = (x: n) => { let ...n as y = x and z = 1; y }", None),
    (
        "let f = (x: one) => { let ...one as y = x and z = 1; y }",
        Some("1:27"),
    ),
    ("let f = (...m as x) => x", None),
    ("let f = (...n as x) => x", None),
    ("let f = (...n as x: n) => x", None),
    (
        "let f = (type a b, e: eq<a, m>, x: a) => switch e { | Refl => switch x { | ...m => 1 } }",
        None,
    ),
    (
        "let f = (type a b, e: eq<a, m>, x: a) => switch e { | Refl => switch x { | ...m as y => y } }",
        None,
    ),
    (
        "let f = (type a b, e: eq<a, m>, x: a): a => switch e { | Refl => switch x { | ...m as y => y } }",
        None,
    ),
    ("let f = (x: m) => switch x { | Q(1) | ...m => 1 }", None),
    (
        "let f = (x: (one, one)) => switch x { | (One(v, h), ...one) => h(v) }",
        None,
    ),
    (
        "let f = (x: (one, one)) => switch x { | (One(v, _), ...one) => v }",
        Some("1:64"),
    ),
];

/// Before [`EXPECTED`].
const STOP: &str = "external stop: int => 'x = \"%raise\"\nexternal same: ('x, 'x) => bool = \"%equal\"\ntype rec pr<_> = Pr(eq<'a, 'a>, eq<'b, 'b>): pr<('a, 'b)>\n";

/// The expected type is one that an equation opens, of an outer level or annotated.
const EXPECTED: &[(&str, Option<&str>)] = &[
    (
        "let f = (type a, Refl: eq<a, (int, int)>, x: a) => (true ? x : (stop(1), stop(2)), 1)",
        Some("1:64"),
    ),
    (
        "let f = (type a, Refl: eq<a, array<int>>, x: a) => (true ? x : [], 1)",
        Some("1:64"),
    ),
    (
        "let f = (type a, Refl: eq<a, array<int>>, x: a) => (true ? x : [stop(1)], 1)",
        Some("1:64"),
    ),
    (
        "let f = (type a, Refl: eq<a, dict<int>>, x: a) => (true ? x : dict{\"a\": stop(1)}, 1)",
        Some("1:63"),
    ),
    (
        "let f = (type a, Refl: eq<a, [#A]>, x: a) => (true ? x : #A, 1)",
        Some("1:58"),
    ),
    (
        "let f = (type a, Refl: eq<a, [#A(int)]>, x: a) => (true ? x : #A(stop(1)), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, [#A(int, int)]>, x: a) => (true ? x : #A(stop(1), stop(2)), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, x: a) => (true ? x : _ => stop(1), 1)",
        Some("1:64"),
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int=?) => int>, x: a) => (true ? x : (~l=?) => stop(1), 1)",
        Some("1:72"),
    ),
    (
        "let f = (type a, Refl: eq<a, int>, x: a) => (true ? x : 1, 1)",
        Some("1:57"),
    ),
    (
        "let f = (type a, Pr(_, _): pr<a>, x: a) => true ? x : (stop(1), stop(2))",
        Some("1:55"),
    ),
    (
        "let f = (type a, Refl: eq<a, array<int>>, x: a) => (true ? x : { let _ = add(1, 2); [] }, 1)",
        Some("1:85"),
    ),
    (
        "let f = (type a, Refl: eq<a, (int, int)>, x: a) => try x catch { | _ => (stop(1), stop(2)) }",
        Some("1:73"),
    ),
    (
        "let f = (type a, Refl: eq<a, array<int>>, x: a) => [x, []]",
        Some("1:56"),
    ),
    (
        "let f = (type a, Refl: eq<a, (int, int)>, x: a, u) => { let _ = same(u, x); switch u { | (_, _) => 1 } }",
        Some("1:90"),
    ),
    (
        "let f = (type a, Refl: eq<a, array<int>>, x: a, u) => { let _ = same(u, x); switch u { | [_] => 1 | _ => 2 } }",
        Some("1:90"),
    ),
    (
        "let f = (type a, Refl: eq<a, (int, int)>, x: a, u) => { let _ = same(u, x); let (p, _) = u; p }",
        Some("1:90"),
    ),
    (
        "let f = (type a, Refl: eq<a, (int, int)>, x: a, u) => { let _ = same(u, x); ((p, _)) => same(p, u) }",
        None,
    ),
    (
        "let f = (type a, w: eq<a, array<int>>, x: a) => switch w { | Refl => true ? x : [] }",
        Some("1:81"),
    ),
    (
        "let f = (type a, Refl: eq<a, (int, int)>, x: a): a => true ? x : (stop(1), stop(2))",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, array<int>>, x: a): (a, int) => (true ? x : [], 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>): a => n => add(n, 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>): array<a> => [n => add(n, 1), n => n]",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, x: a): a => true ? x : n => n",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>): a => (n, ~l=?) => n",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>): a => (n, ~l=3) => add(n, l)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>): a => (n, m) => n",
        Some("1:49"),
    ),
    ("let f = (type a, Refl: eq<a, [#A]>): a => #A", None),
    ("let f = (type a, Refl: eq<a, [#A]>): a => #B", Some("1:43")),
    (
        "let f = (type a, Refl: eq<a, (int, int)>, x: a) => { let (p, q) = (x: a); add(p, q) }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, array<(int, int)>>, x: a) => switch x { | [(p, q)] => add(p, q) | _ => 1 }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, array<int>>, x: a) => { let r: a = [1]; same(r, [2]) }",
        None,
    ),
    (
        "let f = (type a, w: eq<a, int => int>) => { let r: a = switch w { | Refl => n => n }; r }",
        None,
    ),
    (
        "let f = (type a, w: eq<a, int => int>, u) => switch w { | Refl => { let r: a = n => n; same(r, u) } }",
        None,
    ),
    (
        "let f = (type a b, Refl: eq<a, b => int>, Refl: eq<b, (int, int)>): a => ((n, m)) => add(n, m)",
        None,
    ),
];

/// Each program after [`MATCHED`] has OCaml's verdict, the place of its error and, when it
/// is accepted, today's types ([`match_says`]).
fn programs_have_ocamls_places(types: &str, programs: &[(&str, Option<&str>)]) -> NewSide {
    let library = Library::new(&[("Primitive_promise", PROMISES)]);
    let mut side = library.worker();
    side.worker.w.stated_matches = true;
    let mut wrong = Vec::new();
    let types = format!("{MATCHED}{types}");
    let before = types.matches('\n').count() as i32;
    for &(text, ocaml) in programs {
        let says = match_says(&library, &mut side, &format!("{types}{text}\n"));
        let says = says.map(|error| {
            error.map(|place| {
                let (line, column) = place.split_once(':').expect("a line and a column");
                format!("{}:{column}", line.parse::<i32>().expect("a line") - before)
            })
        });
        if says.as_ref().map(|error| error.as_deref()) != Ok(ocaml) {
            wrong.push(format!("OCaml {ocaml:?}, here {says:?}: {text}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    side
}

#[test]
fn rows_and_objects_have_ocamls_verdict() {
    programs_have_ocamls_places("", ROWS);
}

/// A function whose expected type is an arrow through an equation, or in one of its parts.
const FUNCTIONS: &[(&str, Option<&str>)] = &[
    (
        "let f = (type a, Refl: eq<a, int => int>): a => n => add(n, 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>): a => n => n",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>): a => _ => 1",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>): a => (n: int) => n",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>): a => (n): int => n",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int => int>): a => switch q { | Refl => n => add(n, 1) }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int => int>): a => switch q { | Refl => n => n }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int => int>): a => switch q { | Refl => _ => 1 }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int => int>): a => switch q { | Refl => (n: int) => n }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int => int>): a => switch q { | Refl => (n): int => n }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>) => { let r: a = n => add(n, 1); r }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>) => { let r: a = n => n; r }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>) => { let r: a = _ => 1; r }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>) => { let r: a = (n: int) => n; r }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>) => { let r: a = (n): int => n; r }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>) => ((n => add(n, 1): a), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>) => ((n => n: a), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>) => ((_ => 1: a), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>) => (((n: int) => n: a), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>) => (((n): int => n: a), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, x: a) => (true ? (n => add(n, 1): int => int) : (x: int => int), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, x: a) => (true ? (n => n: int => int) : (x: int => int), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, x: a) => (true ? (_ => 1: int => int) : (x: int => int), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, x: a) => (true ? ((n: int) => n: int => int) : (x: int => int), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, x: a) => (true ? ((n): int => n: int => int) : (x: int => int), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, x: a): a => true ? x : n => add(n, 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, x: a): a => true ? x : n => n",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, x: a): a => true ? x : _ => 1",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, x: a): a => true ? x : (n: int) => n",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, x: a): a => true ? x : (n): int => n",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, x: a): array<a> => [x, n => add(n, 1)]",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, x: a): array<a> => [x, n => n]",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, x: a): array<a> => [x, _ => 1]",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, x: a): array<a> => [x, (n: int) => n]",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, x: a): array<a> => [x, (n): int => n]",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>): held<a> => {it: n => add(n, 1)}",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>): held<a> => {it: n => n}",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>): held<a> => {it: _ => 1}",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>): held<a> => {it: (n: int) => n}",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>): held<a> => {it: (n): int => n}",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, k: a => int) => k(n => add(n, 1))",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, k: a => int) => k(n => n)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, k: a => int) => k(_ => 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, k: a => int) => k((n: int) => n)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, k: a => int) => k((n): int => n)",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int>, x: a) => switch q { | Refl => { let r: int => int = n => add(n, 1); (r, add(x, 1)) } }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int>, x: a) => switch q { | Refl => { let r: int => int = n => n; (r, add(x, 1)) } }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int>, x: a) => switch q { | Refl => { let r: int => int = _ => 1; (r, add(x, 1)) } }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int>, x: a) => switch q { | Refl => { let r: int => int = (n: int) => n; (r, add(x, 1)) } }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int>, x: a) => switch q { | Refl => { let r: int => int = (n): int => n; (r, add(x, 1)) } }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, x: a) => (true ? x : n => add(n, 1), 1)",
        Some("1:64"),
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, x: a) => (true ? x : n => n, 1)",
        Some("1:64"),
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, x: a) => (true ? x : _ => 1, 1)",
        Some("1:64"),
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, x: a) => (true ? x : (n: int) => n, 1)",
        Some("1:64"),
    ),
    (
        "let f = (type a, Refl: eq<a, int => int>, x: a) => (true ? x : (n): int => n, 1)",
        Some("1:64"),
    ),
    (
        "let f = (type a, Refl: eq<a, int>, x: a): (int => a) => n => true ? n : x",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int>, x: a): (a => int => a) => n => m => add(n, m)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, int) => int>): a => (n, m) => add(n, m)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, int) => int>): a => (_, m) => m",
        None,
    ),
    (
        "let f = (type a, q: eq<a, (int, int) => int>): a => switch q { | Refl => (n, m) => add(n, m) }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, (int, int) => int>): a => switch q { | Refl => (_, m) => m }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, int) => int>) => { let r: a = (n, m) => add(n, m); r }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, int) => int>) => { let r: a = (_, m) => m; r }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, int) => int>) => (((n, m) => add(n, m): a), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, int) => int>) => (((_, m) => m: a), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, int) => int>, x: a) => (true ? ((n, m) => add(n, m): (int, int) => int) : (x: (int, int) => int), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, int) => int>, x: a) => (true ? ((_, m) => m: (int, int) => int) : (x: (int, int) => int), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, int) => int>, x: a): a => true ? x : (n, m) => add(n, m)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, int) => int>, x: a): a => true ? x : (_, m) => m",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, int) => int>, x: a): array<a> => [x, (n, m) => add(n, m)]",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, int) => int>, x: a): array<a> => [x, (_, m) => m]",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, int) => int>): held<a> => {it: (n, m) => add(n, m)}",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, int) => int>): held<a> => {it: (_, m) => m}",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, int) => int>, k: a => int) => k((n, m) => add(n, m))",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, int) => int>, k: a => int) => k((_, m) => m)",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int>, x: a) => switch q { | Refl => { let r: (int, int) => int = (n, m) => add(n, m); (r, add(x, 1)) } }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int>, x: a) => switch q { | Refl => { let r: (int, int) => int = (_, m) => m; (r, add(x, 1)) } }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, int) => int>, x: a) => (true ? x : (n, m) => add(n, m), 1)",
        Some("1:71"),
    ),
    (
        "let f = (type a, Refl: eq<a, (int, int) => int>, x: a) => (true ? x : (_, m) => m, 1)",
        Some("1:71"),
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>): a => (~l) => l",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>): a => (~l as k) => k",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>): a => (~l: int) => l",
        None,
    ),
    (
        "let f = (type a, q: eq<a, (~l: int) => int>): a => switch q { | Refl => (~l) => l }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, (~l: int) => int>): a => switch q { | Refl => (~l as k) => k }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, (~l: int) => int>): a => switch q { | Refl => (~l: int) => l }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>) => { let r: a = (~l) => l; r }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>) => { let r: a = (~l as k) => k; r }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>) => { let r: a = (~l: int) => l; r }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>) => (((~l) => l: a), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>) => (((~l as k) => k: a), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>) => (((~l: int) => l: a), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>, x: a) => (true ? ((~l) => l: (~l: int) => int) : (x: (~l: int) => int), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>, x: a) => (true ? ((~l as k) => k: (~l: int) => int) : (x: (~l: int) => int), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>, x: a) => (true ? ((~l: int) => l: (~l: int) => int) : (x: (~l: int) => int), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>, x: a): a => true ? x : (~l) => l",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>, x: a): a => true ? x : (~l as k) => k",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>, x: a): a => true ? x : (~l: int) => l",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>, x: a): array<a> => [x, (~l) => l]",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>, x: a): array<a> => [x, (~l as k) => k]",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>, x: a): array<a> => [x, (~l: int) => l]",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>): held<a> => {it: (~l) => l}",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>): held<a> => {it: (~l as k) => k}",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>): held<a> => {it: (~l: int) => l}",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>, k: a => int) => k((~l) => l)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>, k: a => int) => k((~l as k) => k)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>, k: a => int) => k((~l: int) => l)",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int>, x: a) => switch q { | Refl => { let r: (~l: int) => int = (~l) => l; (r, add(x, 1)) } }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int>, x: a) => switch q { | Refl => { let r: (~l: int) => int = (~l as k) => k; (r, add(x, 1)) } }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int>, x: a) => switch q { | Refl => { let r: (~l: int) => int = (~l: int) => l; (r, add(x, 1)) } }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>, x: a) => (true ? x : (~l) => l, 1)",
        Some("1:70"),
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>, x: a) => (true ? x : (~l as k) => k, 1)",
        Some("1:70"),
    ),
    (
        "let f = (type a, Refl: eq<a, (~l: int) => int>, x: a) => (true ? x : (~l: int) => l, 1)",
        Some("1:70"),
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>): a => (n, ~l=?) => n",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>): a => (n, ~l=1) => add(n, l)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>): a => (n, ~l as k=?) => switch k { | Some(v) => v | None => n }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>): a => (n, ~l: option<int>=?) => n",
        None,
    ),
    (
        "let f = (type a, q: eq<a, (int, ~l: int=?) => int>): a => switch q { | Refl => (n, ~l=?) => n }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, (int, ~l: int=?) => int>): a => switch q { | Refl => (n, ~l=1) => add(n, l) }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, (int, ~l: int=?) => int>): a => switch q { | Refl => (n, ~l as k=?) => switch k { | Some(v) => v | None => n } }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, (int, ~l: int=?) => int>): a => switch q { | Refl => (n, ~l: option<int>=?) => n }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>) => { let r: a = (n, ~l=?) => n; r }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>) => { let r: a = (n, ~l=1) => add(n, l); r }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>) => { let r: a = (n, ~l as k=?) => switch k { | Some(v) => v | None => n }; r }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>) => { let r: a = (n, ~l: option<int>=?) => n; r }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>) => (((n, ~l=?) => n: a), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>) => (((n, ~l=1) => add(n, l): a), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>) => (((n, ~l as k=?) => switch k { | Some(v) => v | None => n }: a), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>) => (((n, ~l: option<int>=?) => n: a), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>, x: a) => (true ? ((n, ~l=?) => n: (int, ~l: int=?) => int) : (x: (int, ~l: int=?) => int), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>, x: a) => (true ? ((n, ~l=1) => add(n, l): (int, ~l: int=?) => int) : (x: (int, ~l: int=?) => int), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>, x: a) => (true ? ((n, ~l as k=?) => switch k { | Some(v) => v | None => n }: (int, ~l: int=?) => int) : (x: (int, ~l: int=?) => int), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>, x: a) => (true ? ((n, ~l: option<int>=?) => n: (int, ~l: int=?) => int) : (x: (int, ~l: int=?) => int), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>, x: a): a => true ? x : (n, ~l=?) => n",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>, x: a): a => true ? x : (n, ~l=1) => add(n, l)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>, x: a): a => true ? x : (n, ~l as k=?) => switch k { | Some(v) => v | None => n }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>, x: a): a => true ? x : (n, ~l: option<int>=?) => n",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>, x: a): array<a> => [x, (n, ~l=?) => n]",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>, x: a): array<a> => [x, (n, ~l=1) => add(n, l)]",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>, x: a): array<a> => [x, (n, ~l as k=?) => switch k { | Some(v) => v | None => n }]",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>, x: a): array<a> => [x, (n, ~l: option<int>=?) => n]",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>): held<a> => {it: (n, ~l=?) => n}",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>): held<a> => {it: (n, ~l=1) => add(n, l)}",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>): held<a> => {it: (n, ~l as k=?) => switch k { | Some(v) => v | None => n }}",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>): held<a> => {it: (n, ~l: option<int>=?) => n}",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>, k: a => int) => k((n, ~l=?) => n)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>, k: a => int) => k((n, ~l=1) => add(n, l))",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>, k: a => int) => k((n, ~l as k=?) => switch k { | Some(v) => v | None => n })",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>, k: a => int) => k((n, ~l: option<int>=?) => n)",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int>, x: a) => switch q { | Refl => { let r: (int, ~l: int=?) => int = (n, ~l=?) => n; (r, add(x, 1)) } }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int>, x: a) => switch q { | Refl => { let r: (int, ~l: int=?) => int = (n, ~l=1) => add(n, l); (r, add(x, 1)) } }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int>, x: a) => switch q { | Refl => { let r: (int, ~l: int=?) => int = (n, ~l as k=?) => switch k { | Some(v) => v | None => n }; (r, add(x, 1)) } }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int>, x: a) => switch q { | Refl => { let r: (int, ~l: int=?) => int = (n, ~l: option<int>=?) => n; (r, add(x, 1)) } }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>, x: a) => (true ? x : (n, ~l=?) => n, 1)",
        Some("1:77"),
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>, x: a) => (true ? x : (n, ~l=1) => add(n, l), 1)",
        Some("1:77"),
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>, x: a) => (true ? x : (n, ~l as k=?) => switch k { | Some(v) => v | None => n }, 1)",
        Some("1:77"),
    ),
    (
        "let f = (type a, Refl: eq<a, (int, ~l: int=?) => int>, x: a) => (true ? x : (n, ~l: option<int>=?) => n, 1)",
        Some("1:77"),
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>): a => n => m => add(n, m)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>): a => _ => n => n",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>): a => n => { let k = add(n, 1); m => add(m, k) }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int => int => int>): a => switch q { | Refl => n => m => add(n, m) }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int => int => int>): a => switch q { | Refl => _ => n => n }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int => int => int>): a => switch q { | Refl => n => { let k = add(n, 1); m => add(m, k) } }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>) => { let r: a = n => m => add(n, m); r }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>) => { let r: a = _ => n => n; r }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>) => { let r: a = n => { let k = add(n, 1); m => add(m, k) }; r }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>) => ((n => m => add(n, m): a), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>) => ((_ => n => n: a), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>) => ((n => { let k = add(n, 1); m => add(m, k) }: a), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>, x: a) => (true ? (n => m => add(n, m): int => int => int) : (x: int => int => int), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>, x: a) => (true ? (_ => n => n: int => int => int) : (x: int => int => int), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>, x: a) => (true ? (n => { let k = add(n, 1); m => add(m, k) }: int => int => int) : (x: int => int => int), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>, x: a): a => true ? x : n => m => add(n, m)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>, x: a): a => true ? x : _ => n => n",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>, x: a): a => true ? x : n => { let k = add(n, 1); m => add(m, k) }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>, x: a): array<a> => [x, n => m => add(n, m)]",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>, x: a): array<a> => [x, _ => n => n]",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>, x: a): array<a> => [x, n => { let k = add(n, 1); m => add(m, k) }]",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>): held<a> => {it: n => m => add(n, m)}",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>): held<a> => {it: _ => n => n}",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>): held<a> => {it: n => { let k = add(n, 1); m => add(m, k) }}",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>, k: a => int) => k(n => m => add(n, m))",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>, k: a => int) => k(_ => n => n)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>, k: a => int) => k(n => { let k = add(n, 1); m => add(m, k) })",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int>, x: a) => switch q { | Refl => { let r: int => int => int = n => m => add(n, m); (r, add(x, 1)) } }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int>, x: a) => switch q { | Refl => { let r: int => int => int = _ => n => n; (r, add(x, 1)) } }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int>, x: a) => switch q { | Refl => { let r: int => int => int = n => { let k = add(n, 1); m => add(m, k) }; (r, add(x, 1)) } }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>, x: a) => (true ? x : n => m => add(n, m), 1)",
        Some("1:71"),
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>, x: a) => (true ? x : _ => n => n, 1)",
        Some("1:71"),
    ),
    (
        "let f = (type a, Refl: eq<a, int => int => int>, x: a) => (true ? x : n => { let k = add(n, 1); m => add(m, k) }, 1)",
        Some("1:71"),
    ),
    (
        "let f = (type a, Refl: eq<a, int => (~l: int=?) => int>): a => n => (~l=?) => n",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => (~l: int=?) => int>): a => n => (~l=2) => add(n, l)",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int => (~l: int=?) => int>): a => switch q { | Refl => n => (~l=?) => n }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int => (~l: int=?) => int>): a => switch q { | Refl => n => (~l=2) => add(n, l) }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => (~l: int=?) => int>) => { let r: a = n => (~l=?) => n; r }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => (~l: int=?) => int>) => { let r: a = n => (~l=2) => add(n, l); r }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => (~l: int=?) => int>) => ((n => (~l=?) => n: a), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => (~l: int=?) => int>) => ((n => (~l=2) => add(n, l): a), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => (~l: int=?) => int>, x: a) => (true ? (n => (~l=?) => n: int => (~l: int=?) => int) : (x: int => (~l: int=?) => int), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => (~l: int=?) => int>, x: a) => (true ? (n => (~l=2) => add(n, l): int => (~l: int=?) => int) : (x: int => (~l: int=?) => int), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => (~l: int=?) => int>, x: a): a => true ? x : n => (~l=?) => n",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => (~l: int=?) => int>, x: a): a => true ? x : n => (~l=2) => add(n, l)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => (~l: int=?) => int>, x: a): array<a> => [x, n => (~l=?) => n]",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => (~l: int=?) => int>, x: a): array<a> => [x, n => (~l=2) => add(n, l)]",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => (~l: int=?) => int>): held<a> => {it: n => (~l=?) => n}",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => (~l: int=?) => int>): held<a> => {it: n => (~l=2) => add(n, l)}",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => (~l: int=?) => int>, k: a => int) => k(n => (~l=?) => n)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => (~l: int=?) => int>, k: a => int) => k(n => (~l=2) => add(n, l))",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int>, x: a) => switch q { | Refl => { let r: int => (~l: int=?) => int = n => (~l=?) => n; (r, add(x, 1)) } }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int>, x: a) => switch q { | Refl => { let r: int => (~l: int=?) => int = n => (~l=2) => add(n, l); (r, add(x, 1)) } }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int => (~l: int=?) => int>, x: a) => (true ? x : n => (~l=?) => n, 1)",
        Some("1:79"),
    ),
    (
        "let f = (type a, Refl: eq<a, int => (~l: int=?) => int>, x: a) => (true ? x : n => (~l=2) => add(n, l), 1)",
        Some("1:79"),
    ),
    (
        "let f = (type a, Refl: eq<a, ((int, int)) => int>): a => ((n, m)) => add(n, m)",
        None,
    ),
    (
        "let f = (type a, q: eq<a, ((int, int)) => int>): a => switch q { | Refl => ((n, m)) => add(n, m) }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, ((int, int)) => int>) => { let r: a = ((n, m)) => add(n, m); r }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, ((int, int)) => int>) => ((((n, m)) => add(n, m): a), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, ((int, int)) => int>, x: a) => (true ? (((n, m)) => add(n, m): ((int, int)) => int) : (x: ((int, int)) => int), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, ((int, int)) => int>, x: a): a => true ? x : ((n, m)) => add(n, m)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, ((int, int)) => int>, x: a): array<a> => [x, ((n, m)) => add(n, m)]",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, ((int, int)) => int>): held<a> => {it: ((n, m)) => add(n, m)}",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, ((int, int)) => int>, k: a => int) => k(((n, m)) => add(n, m))",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int>, x: a) => switch q { | Refl => { let r: ((int, int)) => int = ((n, m)) => add(n, m); (r, add(x, 1)) } }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, ((int, int)) => int>, x: a) => (true ? x : ((n, m)) => add(n, m), 1)",
        Some("1:73"),
    ),
    (
        "let f = (type a, Refl: eq<a, array<int> => array<int>>): a => n => n",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, array<int> => array<int>>): a => _ => []",
        None,
    ),
    (
        "let f = (type a, q: eq<a, array<int> => array<int>>): a => switch q { | Refl => n => n }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, array<int> => array<int>>): a => switch q { | Refl => _ => [] }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, array<int> => array<int>>) => { let r: a = n => n; r }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, array<int> => array<int>>) => { let r: a = _ => []; r }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, array<int> => array<int>>) => ((n => n: a), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, array<int> => array<int>>) => ((_ => []: a), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, array<int> => array<int>>, x: a) => (true ? (n => n: array<int> => array<int>) : (x: array<int> => array<int>), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, array<int> => array<int>>, x: a) => (true ? (_ => []: array<int> => array<int>) : (x: array<int> => array<int>), 1)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, array<int> => array<int>>, x: a): a => true ? x : n => n",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, array<int> => array<int>>, x: a): a => true ? x : _ => []",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, array<int> => array<int>>, x: a): array<a> => [x, n => n]",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, array<int> => array<int>>, x: a): array<a> => [x, _ => []]",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, array<int> => array<int>>): held<a> => {it: n => n}",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, array<int> => array<int>>): held<a> => {it: _ => []}",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, array<int> => array<int>>, k: a => int) => k(n => n)",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, array<int> => array<int>>, k: a => int) => k(_ => [])",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int>, x: a) => switch q { | Refl => { let r: array<int> => array<int> = n => n; (r, add(x, 1)) } }",
        None,
    ),
    (
        "let f = (type a, q: eq<a, int>, x: a) => switch q { | Refl => { let r: array<int> => array<int> = _ => []; (r, add(x, 1)) } }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, array<int> => array<int>>, x: a) => (true ? x : n => n, 1)",
        Some("1:78"),
    ),
    (
        "let f = (type a, Refl: eq<a, array<int> => array<int>>, x: a) => (true ? x : _ => [], 1)",
        Some("1:78"),
    ),
];

/// A literal does not take its parts from an expected type that is only one through an
/// equation: that is a unification, which refuses a type of an outer level.
#[test]
fn an_expected_type_opened_by_an_equation_has_ocamls_verdict() {
    programs_have_ocamls_places(STOP, EXPECTED);
}

#[test]
fn functions_under_an_equation_have_ocamls_verdict() {
    let types = format!("{STOP}type held<'x> = {{it: 'x}}\n");
    programs_have_ocamls_places(&types, FUNCTIONS);
}

/// A literal in the body of a function, and the cases of exceptions beside those with an
/// equation, which are typed against what is expected of the match itself.
const BODIES: &[(&str, Option<&str>)] = &[
    // The body has a copy of the expected result (compiler/ml/typecore.ml:4192).
    (
        "let f = (type a, y: a): (eq<a, int> => (a => a)) => (Refl) => (v: int) => v",
        None,
    ),
    (
        "let f = (type a, y: a): (eq<a, int> => (a => a)) => (Refl) => (v: a) => v",
        None,
    ),
    (
        "let f = (type a, y: a): (eq<a, int> => (a => a)) => (Refl) => (v: string) => v",
        Some("1:64"),
    ),
    (
        "let f = (type a b, w: eq<b, (a, a)>, x: a): (int => b) => switch w { | Refl => _ => (x, x) | _ => _ => stop(1) }",
        Some("1:59"),
    ),
    (
        "let f = (type a b, w: eq<b, array<a>>, x: a): (int => b) => switch w { | Refl => _ => [x] | _ => _ => stop(1) }",
        Some("1:61"),
    ),
    (
        "let f = (type a b, w: eq<b, array<a>>, x: a): (int => b) => switch w { | Refl => _ => [] | _ => _ => stop(1) }",
        Some("1:61"),
    ),
    (
        "let f = (type a b, w: eq<b, (a, a)>, x: (a, a)): (int => b) => switch w { | Refl => _ => x | _ => _ => stop(1) }",
        Some("1:64"),
    ),
    (
        "let f = (type a b, w: rowg<b>, x: a): (int => b) => switch w { | RB => _ => #A | _ => _ => stop(1) }",
        Some("1:53"),
    ),
    (
        "let f = (type a b, w: rowg<b>, x: a): (int => b) => switch w { | RC => _ => #B(1) | _ => _ => stop(1) }",
        None,
    ),
    (
        "let f = (type a b, w: rowg<b>, x: [#A]): (int => b) => switch w { | RB => _ => x | _ => _ => stop(1) }",
        Some("1:56"),
    ),
    (
        "let f = (type a b, w: g<b>, x: a): (int => b) => switch w { | I(_) => _ => 1 | _ => _ => stop(1) }",
        Some("1:50"),
    ),
    (
        "let f = (type a b, w: eq<b, (a, a)>, x: a): (int => b) => switch w { | Refl => _ => { let _ = add(1, 2); (x, x) } | _ => _ => { let _ = add(1, 2); stop(1) } }",
        Some("1:59"),
    ),
    (
        "let f = (type a b, w: eq<b, array<a>>, x: a): (int => b) => switch w { | Refl => _ => { let _ = add(1, 2); [x] } | _ => _ => { let _ = add(1, 2); stop(1) } }",
        Some("1:61"),
    ),
    (
        "let f = (type a b, w: eq<b, array<a>>, x: a): (int => b) => switch w { | Refl => _ => { let _ = add(1, 2); [] } | _ => _ => { let _ = add(1, 2); stop(1) } }",
        Some("1:61"),
    ),
    (
        "let f = (type a b, w: eq<b, (a, a)>, x: (a, a)): (int => b) => switch w { | Refl => _ => { let _ = add(1, 2); x } | _ => _ => { let _ = add(1, 2); stop(1) } }",
        Some("1:64"),
    ),
    (
        "let f = (type a b, w: rowg<b>, x: a): (int => b) => switch w { | RB => _ => { let _ = add(1, 2); #A } | _ => _ => { let _ = add(1, 2); stop(1) } }",
        Some("1:53"),
    ),
    (
        "let f = (type a b, w: rowg<b>, x: a): (int => b) => switch w { | RC => _ => { let _ = add(1, 2); #B(1) } | _ => _ => { let _ = add(1, 2); stop(1) } }",
        None,
    ),
    (
        "let f = (type a b, w: rowg<b>, x: [#A]): (int => b) => switch w { | RB => _ => { let _ = add(1, 2); x } | _ => _ => { let _ = add(1, 2); stop(1) } }",
        Some("1:56"),
    ),
    (
        "let f = (type a b, w: g<b>, x: a): (int => b) => switch w { | I(_) => _ => { let _ = add(1, 2); 1 } | _ => _ => { let _ = add(1, 2); stop(1) } }",
        Some("1:50"),
    ),
    (
        "let f = (type a, w: g<a>): (a => string) => switch w { | I(_) => switch w { | I(_) => stop(1) | exception _ => (v: int) => \"\" } | _ => (v: a) => stop(1) }",
        Some("1:45"),
    ),
    (
        "let f = (type a, w: g<a>): (a => string) => switch w { | I(_) => switch w { | I(_) => (v: int) => \"\" | exception _ => stop(1) } | _ => (v: a) => stop(1) }",
        None,
    ),
    (
        "let f = (type a, w: g<a>): (a => string) => switch w { | I(_) => switch w { | I(_) => stop(1) | exception _ => _ => \"\" } | _ => (v: a) => stop(1) }",
        None,
    ),
    (
        "let f = (type a, w: g<a>): (a => string) => switch w { | I(_) => switch w { | I(_) => stop(1) | _ => (v: int) => \"\" } | _ => (v: a) => stop(1) }",
        None,
    ),
    (
        "let f = (type a, w: g<a>): (a => string) => switch w { | I(_) => switch w { | exception _ => (v: int) => \"\" | I(_) => stop(1) } | _ => (v: a) => stop(1) }",
        Some("1:45"),
    ),
    (
        "let f = (type a, w: g<a>): (a => string) => switch w { | I(_) => switch w { | I(_) => stop(1) | exception _ => { let _ = add(1, 2); (v: int) => \"\" } } | _ => { let _ = add(1, 2); (v: a) => stop(1) } }",
        Some("1:45"),
    ),
    (
        "let f = (type a, w: g<a>): (a => string) => switch w { | I(_) => switch w { | I(_) => { let _ = add(1, 2); (v: int) => \"\" } | exception _ => stop(1) } | _ => { let _ = add(1, 2); (v: a) => stop(1) } }",
        None,
    ),
    (
        "let f = (type a, w: g<a>): (a => string) => switch w { | I(_) => switch w { | I(_) => stop(1) | exception _ => _ => \"\" } | _ => { let _ = add(1, 2); (v: a) => stop(1) } }",
        None,
    ),
    (
        "let f = (type a, w: g<a>): (a => string) => switch w { | I(_) => switch w { | I(_) => stop(1) | _ => { let _ = add(1, 2); (v: int) => \"\" } } | _ => { let _ = add(1, 2); (v: a) => stop(1) } }",
        None,
    ),
    (
        "let f = (type a, w: g<a>): (a => string) => switch w { | I(_) => switch w { | exception _ => { let _ = add(1, 2); (v: int) => \"\" } | I(_) => stop(1) } | _ => { let _ = add(1, 2); (v: a) => stop(1) } }",
        Some("1:45"),
    ),
    (
        "let f = (type a, w: g<a>, x: a): a => switch w { | I(n) => n | S(s) => s | exception _ => x }",
        None,
    ),
    (
        "let f = (type a, w: g<a>): a => switch w { | I(n) => n | S(s) => s | exception _ => 1 }",
        Some("1:85"),
    ),
    (
        "let f = (type a, w: g<a>) => switch w { | I(n) => n | S(_) => 2 | exception _ => 3 }",
        None,
    ),
    (
        "let f = (type a, w: g<a>) => switch w { | I(n) => n | S(_) => 2 | exception _ => \"\" }",
        Some("1:82"),
    ),
    (
        "let f = (type a, w: g<a>, x: a) => switch w { | I(_) => [x] | S(_) => [] | exception _ => [x] }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int>, w: g<a>, x: a) => (switch w { | I(_) => x | exception _ => 1 }, 1)",
        Some("1:95"),
    ),
    (
        "let f = (type a, Refl: eq<a, int>, w: g<a>, x: a): a => switch w { | I(_) => x | exception _ => 1 }",
        None,
    ),
    (
        "let f = (type a, Refl: eq<a, int>, w: g<a>, x: a) => (switch w { | I(n) => n | exception _ => x }, 1)",
        Some("1:95"),
    ),
    (
        "let f = (type a, w: g<a>): (a => a) => switch w { | I(_) => n => add(n, 1) | S(_) => s => s | exception _ => s => s }",
        None,
    ),
];

/// The patterns of a match are unified twice (compiler/ml/typecore.ml:4860, 4869). The
/// first makes one row of `B(#A)` and `B(#B)` before it is closed; the second finds the
/// `int` of a tag that may be absent, which the copy for the patterns leaves out.
const PASSES: &[(&str, Option<&str>)] = &[
    (
        "type b<'a> = B('a) | N\nlet f = switch (Refl, N) { | (Refl, B(1)) => 1 | (Refl, B(\"s\")) => 2 | _ => 3 }",
        Some("2:50"),
    ),
    (
        "type b<'a> = B('a) | N\nlet f = switch (Refl, N) { | (Refl, B(1)) => 1 | (Refl, B(2)) => 2 | _ => 3 }",
        None,
    ),
    (
        "type b<'a> = B('a) | N\nlet f = (type a, w: g<a>) => switch (w, N) { | (I(_), B(1)) => 1 | (S(_), B(\"s\")) => 2 | _ => 3 }",
        Some("2:68"),
    ),
    (
        "let f = (type a, w: g<a>, u) => switch (w, u) { | (I(_), #A) => 1 | (S(_), #B) => 2 }",
        None,
    ),
    (
        "let f = (type a, w: g<a>, u) => { let _ = [u, #C]; switch (w, u) { | (I(_), #A) => 1 | (S(_), #B) => 2 } }",
        None,
    ),
    (
        "let f = (type a, w: g<a>, u) => switch (w, u) { | (I(_), #A(1)) => 1 | (S(_), #A(\"s\")) => 2 }",
        Some("1:82"),
    ),
    (
        "let f = (type a, w: g<a>, u) => { let _ = [u, #A(1)]; switch (w, u) { | (I(_), #A(\"s\")) => 1 | _ => 2 } }",
        Some("1:83"),
    ),
    (
        "let f = (type a, w: g<a>, u) => { let _ = [u, #A(1)]; switch (w, u) { | (I(_), #A(2)) => 1 | _ => 2 } }",
        None,
    ),
    (
        "type b<'a> = B('a) | N\nlet f = switch (Refl, N) { | (Refl, B(#A)) => 1 | (Refl, B(#B)) => 2 | (Refl, N) => 3 }",
        None,
    ),
    (
        "type b<'a> = B('a) | N\nlet f = switch (Refl, N) { | (Refl, B(#A(1))) => 1 | (Refl, B(#B)) => 2 | (Refl, N) => 3 }",
        None,
    ),
    (
        "type b<'a> = B('a) | N\nlet f = (type a, w: g<a>) => switch (w, N) { | (I(_), B(#A)) => 1 | (S(_), B(#B)) => 2 | (_, N) => 3 }",
        None,
    ),
    (
        "let f = (type a, w: g<a>, u: [< #A(int) | #B]) => switch (w, u) { | (I(_), #A(\"s\")) => 1 | _ => 2 }",
        Some("1:69"),
    ),
    (
        "let f = (type a, w: g<a>, u: [< #A(int) | #B]) => switch (w, u) { | (I(_), #A(1)) => 1 | _ => 2 }",
        None,
    ),
    (
        "let f = (type a, w: g<a>, u: [< #A(int) | #B]) => switch (w, u) { | (I(_), #A(x)) => cat(x, \"\") | _ => 2 }",
        Some("1:90"),
    ),
    (
        "let f = (u: [< #A(int) | #B]) => switch (Refl, u) { | (Refl, #A(\"s\")) => 1 | _ => 2 }",
        Some("1:55"),
    ),
];

#[test]
fn the_patterns_of_a_match_are_unified_twice() {
    programs_have_ocamls_places("", PASSES);
}

#[test]
fn function_bodies_and_exception_cases_have_ocamls_verdict() {
    let types = "type rec rowg<_> = RB: rowg<[#A]> | RC: rowg<[#B(int)]> | RO: rowg<int>";
    programs_have_ocamls_places(&format!("{STOP}{types}\n"), BODIES);
}

#[test]
fn async_functions_have_ocamls_verdict() {
    programs_have_ocamls_places("", ASYNC);
}

#[test]
fn values_under_an_equation_have_ocamls_verdict() {
    programs_have_ocamls_places(PAIRS, COPIES);
}

#[test]
fn spreads_of_gadts_have_ocamls_verdict() {
    programs_have_ocamls_places(PLAIN, SPREADS);
}

/// A `let` of one binding is a match, any other refuses an existential; the parameters of
/// a function share a scope, and each sees the equations of those before it.
#[test]
fn bindings_and_parameters_have_ocamls_verdict() {
    let mut side = programs_have_ocamls_places("", BINDINGS);
    // OCaml accepts it, and today's checker stops with an internal error (`lower_args`).
    let text = "let f = (~d=1, K(v, h)) => add(h(v), d)";
    let checked = side.check(&format!("{MATCHED}{text}\n"));
    assert!(checked.is_ok(), "{text}: {checked:?}");
}

/// The root of what `...t` stands for is where the spread is written, the constructors
/// below it at the name (compiler/ml/typecore.ml:763-769): of a type with one
/// constructor, that is the root.
#[test]
fn a_spread_of_one_constructor_is_where_it_is_written() {
    let types = "type one = | @deprecated(\"no\") One\ntype two = | @deprecated(\"no\") A | B\n";
    let mut side = NewSide::new();
    for (text, column) in [
        ("let f = (x: one) => switch x { | ...one => 1 }", 34),
        ("let f = (x: one) => switch x { | ...one as y => y }", 34),
        ("let f = (x: two) => switch x { | ...two => 1 }", 37),
    ] {
        let (checked, arena) = side.check_with_arena(&format!("{types}{text}"));
        checked.expect(text);
        let scopes = &side.worker.scopes;
        let found = scopes.warnings.iter().map(|warning| {
            let start = arena.to_location(LocIdx(warning.loc)).loc_start;
            let number = scopes.warning_number(warning.kind, warning.a, warning.b);
            (number, start.line, start.cnum - start.bol + 1)
        });
        assert_eq!(found.collect::<Vec<_>>(), [(3, 3, column)], "{text}");
        side.reset();
    }
}

/// The costs of 10.29 (docs/CHECKER_REWRITE.md) for matches on GADTs: steps at 1,000 and
/// 10,000 are linear, and at most `per_element` each.
#[test]
fn matches_on_gadts_are_linear() {
    let list = |n: usize, sep: &str, one: &dyn Fn(usize) -> String| {
        (0..n).map(one).collect::<Vec<_>>().join(sep)
    };
    /// Its name, the unit of a size, and the most steps an element.
    type Shape<'a> = (&'a str, &'a dyn Fn(usize) -> String, u64);
    let shapes: &[Shape<'_>] = &[
        (
            "cases with an equation each",
            &|n| {
                let cases = list(n, " ", &|_| "| I(_) => add(y, 1)".into());
                format!("let f = (type a, x: g<a>, y: a) => switch x {{ {cases} }}")
            },
            400,
        ),
        (
            "cases in a case",
            &|n| {
                let cases = list(n, " ", &|_| "| I(_) => add(y, 1)".into());
                format!(
                    "let f = (type a b, x: g<a>, z: g<b>, y: a) => switch z {{ | I(_) => switch x {{ {cases} }} {} }}",
                    list(n, " ", &|_| "| S(_) => 2".into())
                )
            },
            700,
        ),
        (
            "a match in each case",
            &|n| {
                let cases = list(n, " ", &|_| {
                    "| I(_) => switch z { | I(_) => add(y, 1) | S(_) => 2 }".into()
                });
                format!("let f = (type a b, x: g<a>, z: g<b>, y: a) => switch x {{ {cases} }}")
            },
            1_200,
        ),
        (
            "uses under one equation",
            &|n| {
                let uses = list(n, ", ", &|_| "add(y, 1)".into());
                format!("let f = (type a, x: g<a>, y: a) => switch x {{ | I(_) => ({uses}) }}")
            },
            200,
        ),
        (
            "existentials of one pattern",
            &|n| {
                let parts = list(n, ", ", &|at| format!("'a{at}"));
                let names = list(n, ", ", &|at| format!("x{at}"));
                format!("type rec many = Many({parts}): many\nlet f = (Many({names})) => 1")
            },
            400,
        ),
        (
            "an existential in each case",
            &|n| {
                let cases = list(n, " ", &|_| "| K(v, h) => h(v)".into());
                format!("let f = x => switch x {{ {cases} }}")
            },
            600,
        ),
        (
            "variables that meet one member",
            &|n| {
                let names = list(n, ", ", &|at| format!("z{at}"));
                format!(
                    "let f = (type a, x: g<a>, y: a, {names}) => switch x {{ | I(_) => {{ let _ = [y, {names}]; 1 }} | S(_) => 2 }}"
                )
            },
            400,
        ),
        (
            "delayed matches in one case",
            &|n| {
                let inner = list(n, ", ", &|_| "switch y { | 1 => 1 | _ => 2 }".into());
                format!("let f = (type a, x: g<a>, y: int) => switch x {{ | I(_) => ({inner}) }}")
            },
            400,
        ),
        (
            "a delayed match in each case",
            &|n| {
                let cases = list(n, " ", &|_| {
                    "| I(_) => switch y { | 1 => 1 | _ => 2 }".into()
                });
                format!("let f = (type a, x: g<a>, y: int) => switch x {{ {cases} }}")
            },
            800,
        ),
    ];
    let mut wrong = Vec::new();
    for (shape, make, per_element) in shapes {
        let (small, large) = (match_steps(&make(1_000)), match_steps(&make(10_000)));
        println!("{shape}: {small} steps at 1,000, {large} at 10,000");
        if small < 1_000 || large > 11 * small || large > per_element * 10_000 {
            wrong.push(format!("{shape}: {small} {large}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Steps of an accepted unit that starts with [`MATCHED`].
fn match_steps(text: &str) -> u64 {
    let text = format!("{MATCHED}{text}\n");
    let check = move || {
        let mut side = NewSide::new();
        side.worker.w.stated_matches = true;
        steps::scope(|| side.check_only(&text))
    };
    let thread = std::thread::Builder::new().stack_size(1 << 30);
    thread.spawn(check).unwrap().join().unwrap()
}

/// `n` matches in one another read the names of the innermost body `n` times, as OCaml
/// does, and a type that is a member of `n` sets is merged in `n` steps: n*n, not more.
#[test]
fn nested_matches_on_gadts_are_quadratic() {
    let count = |n: usize| {
        let (open, close) = ("switch x { | I(_) => ".repeat(n), " }".repeat(n));
        match_steps(&format!(
            "let f = (type a, x: g<a>, y: a) => {open}add(y, 1){close}"
        ))
    };
    let (small, large) = (count(50), count(200));
    println!("{small} steps at 50, {large} at 200");
    assert!(small >= 50 && large <= 17 * small, "{small} {large}");
}

/// What it costs a unit without a GADT that matches on them are taken: its patterns are
/// searched for a name that states a result. At most 4 steps a pattern, and linear.
#[test]
fn asking_for_gadts_costs_a_walk_over_the_patterns() {
    // 14 patterns that are no variable or are below another.
    let matches = "x => switch x { | A(y) => y | B => 1 | C(_) => 2 }, \
                   (x, y) => switch (x, y) { | (A(1), #P) => 1 | (_, #Q(z)) => z | _ => 2 },";
    let more = |n: usize| {
        let matches = matches.repeat(n);
        let text = format!("type t<'a> = A('a) | B | C(string)\nlet f = ({matches})");
        let count = |stated: bool| {
            let mut side = NewSide::new();
            side.worker.w.stated_matches = stated;
            steps::scope(|| side.check_only(&text))
        };
        count(true) - count(false)
    };
    let (small, large) = (more(100), more(1_000));
    println!("{small} steps more at 100, {large} at 1,000");
    assert!(small > 0 && large <= 11 * small, "{small} {large}");
    assert!(large <= 4 * 14 * 1_000, "{large}");
}

/// OCaml's verdict on these hangs on a memo (K-4 of docs/CHECKER_DEPARTURES.md): it
/// refuses each but the second, which is the first with an expansion in the last body.
#[test]
fn a_leftover_expansion_refuses_nothing() {
    let before = "type rec w<_> = Int: w<int> | Str: w<string>\n";
    let programs = [
        "let f = (type b, w: w<b>, u): (int => b) => switch w { | Int => _ => 1 | _ => _ => u }",
        "let f = (type b, w: w<b>, u): (int => b) => switch w { | Int => _ => 1 | _ => _ => { let _ = ([1]: array<int>); u } }",
        "let f = (type b, w: w<b>, u): (int => b) => switch w { | _ if false => _ => u | Int => _ => 1 | Str => _ => \"\" }",
        "let f = (type b, w: w<b>, u): (int => int => b) => switch w { | Int => _ => _ => 1 | _ => _ => _ => u }",
    ];
    let mut side = NewSide::new();
    side.worker.w.stated_matches = true;
    for text in programs {
        let checked = side.check(&format!("{before}{text}\n"));
        assert!(checked.is_ok(), "{text}: {checked:?}");
        side.reset();
    }
    // OCaml refuses these with an empty cache too: without and with the expansion.
    let refused = [
        "let f = (type b, w: w<b>, u: b): (int => b) => switch w { | Int => _ => 1 | _ => _ => u }",
        "let f = (type b, w: w<b>, u: b): (int => b) => switch w { | Int => _ => 1 | _ => _ => { let _ = ([1]: array<int>); u } }",
        "let f = (type b, w: w<b>, x: b) => switch w { | Int => x | _ => 1 }",
    ];
    for text in refused {
        let checked = side.check(&format!("{before}{text}\n"));
        assert!(matches!(checked, Err(Stop::Error)), "{text}: {checked:?}");
        side.reset();
    }
}
