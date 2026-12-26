//! Tests of R6c (CHECKER_REWRITE 10.29). Slice 1: constructors that state their
//! result, declared and built. Under `both` the driver compares the verdicts of the
//! two checkers and what they publish, whole; the answers written here are OCaml's.

use super::decl::DeclErrorKind;
use super::decl_oracle::{NewSide, Rng, Verdict, old_judge};
use super::r6e_tests::{Says, compiled};
use super::scope::WarningKind;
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
