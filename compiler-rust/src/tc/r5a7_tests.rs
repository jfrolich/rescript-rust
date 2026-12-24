//! Tests of slice R5a-7 (CHECKER_REWRITE 10.17): the variance and the
//! immediacy of a group. The judge of generated units is today's checker
//! (`decl_oracle`) on the whole text of a declaration; the fixed programs
//! carry the answers of an OCaml built from `compiler/`.

use super::Declined;
use super::decl::{ABSTRACT, PREDEFINED, PRIVATE, PredefinedArg};
use super::decl_oracle::*;
use super::decl_properties::*;
use super::expand::{MAY_NEG, MAY_POS};
use super::r5a3_tests::{linear, run, with_group};
use super::r5a4_tests::{
    Ocaml::{self, Accepts, Refuses},
    answers,
};
use crate::cmi::persistent_env::ModuleRegistry;
use crate::parser::ast::Variance;

// ---------------------------------------------------------------------------
// Generated units.
// ---------------------------------------------------------------------------

/// Units with signs. The seeds are fixed.
#[test]
fn generated_signs_agree_with_todays_checker() {
    let tally = run(0..2500, &generate_signs, Refusals::OfAnySlice);
    println!("signs: {tally:?}");
    assert_eq!(
        tally,
        Tally {
            accepted: 1294,
            refused: 1148,
            refused_later: 0,
            tied: 0,
            shared: 0,
            spelled: 0,
            unasked: 0,
            not_built: 0,
            declined: 58,
            mutual: 64,
            mutual_accepted: 20
        }
    );
}

/// Groups that OCaml computes in several rounds.
#[test]
fn generated_rounds_agree_with_todays_checker() {
    let tally = run(0..2500, &generate_rounds, Refusals::OfAnySlice);
    println!("rounds: {tally:?}");
    assert_eq!(
        tally,
        Tally {
            accepted: 1917,
            refused: 583,
            refused_later: 0,
            tied: 0,
            shared: 0,
            spelled: 0,
            unasked: 0,
            not_built: 0,
            declined: 0,
            mutual: 750,
            mutual_accepted: 560
        }
    );
}

/// Today's checker refuses the text for a constraint.
fn unsatisfied(text: &str) -> bool {
    todays_answer(&ModuleRegistry::new(), text)
        .is_err_and(|error| error.contains("Constraints are not satisfied"))
}

/// A private type, which declines before R6f (`Declined::PrivateType`), is
/// marked by hand in a group that is installed: its written signs count
/// (compiler/ml/typedecl.ml:1244-1247), for itself and for what uses it.
/// The judge is today's checker on the same group with every definition
/// private.
#[test]
fn the_signs_of_a_private_type_count() {
    let mut side = NewSide::new();
    let (mut accepted, mut refused) = (0, 0);
    for seed in 0..1500 {
        let mut signed = if seed % 2 == 0 {
            generate_signs(seed)
        } else {
            generate_rounds(seed)
        };
        for (at, decl) in signed.0.iter_mut().enumerate() {
            decl.starts = if at == 0 { Starts::Rec } else { Starts::And };
        }
        let mut plain = signed.clone();
        for decl in &mut plain.0 {
            decl.signs = [Sign::None; 2];
        }
        if !matches!(side.judge(&source(&plain)), Verdict::Accepted(_)) {
            continue;
        }
        let private: String = source(&signed)
            .lines()
            .map(|line| line.replacen(" = ", " = private ", 1) + "\n")
            .collect();
        let old = match old_judge(&private) {
            Verdict::Accepted(signature) => Some(variance_lines(&signature)),
            // A private abbreviation is not expanded to match a use.
            _ if unsatisfied(&private) => continue,
            _ => None,
        };
        side.check(&source(&plain)).unwrap();
        let group = side.decls.group as usize..(side.decls.group + side.decls.group_len) as usize;
        for row in &mut side.decls.rows[group.clone()] {
            if row.kind != ABSTRACT || row.manifest.0 != super::graph::NONE {
                row.flags |= PRIVATE;
            }
        }
        let types = &mut side.c.types;
        types.occurs.truncate(types.variances[group.start] as usize);
        types.variances.truncate(group.start);
        types.injective_bits.truncate(group.start);
        let result = with_group(&source(&signed), |arena, declarations| {
            side.decls.properties(&mut side.c, arena, declarations)
        });
        let new = result.ok().map(|()| {
            let types = &side.c.types;
            let lines = group.map(|at| {
                let start = types.variances[at] as usize;
                let bits = &types.occurs[start..start + usize::from(types.info(at as u32).arity)];
                let bits = bits.iter().map(|&bits| format!("Variance({bits})"));
                format!("[{}]", bits.collect::<Vec<_>>().join(", "))
            });
            lines.collect::<Vec<_>>()
        });
        assert_eq!(new, old, "{private}");
        *if new.is_some() {
            &mut accepted
        } else {
            &mut refused
        } += 1;
        side.decls
            .reset(&mut side.c, &mut side.scopes, &mut side.st);
    }
    println!("private: accepted {accepted} refused {refused}");
    assert_eq!((accepted, refused), (916, 254));
}

fn variance_lines(signature: &str) -> Vec<String> {
    let lines = signature.lines().map(str::trim_start);
    let lines = lines.filter_map(|line| line.strip_prefix("variance "));
    lines.map(str::to_string).collect()
}

// ---------------------------------------------------------------------------
// The rules.
// ---------------------------------------------------------------------------

/// Every rule keeps the order of the variances, which is why the order of
/// the reads and OCaml's rounds come to one solution: more in gives no less
/// out, for each of the 128 variances, one bit at a time.
#[test]
fn every_rule_is_monotone() {
    let grows = |rule: &dyn Fn(u8) -> u8, what: &str| {
        for v in 0..128u8 {
            for bit in 0..7 {
                let more = v | 1 << bit;
                assert_eq!(rule(v) & !rule(more), 0, "{what}: {v} and {more}");
            }
        }
    };
    grows(&conjugate, "conjugate");
    grows(&turned, "an arrow");
    for other in 0..128 {
        grows(&|v| argument(v, other), "the occurrence of a constructor");
        grows(&|v| argument(other, v), "the parameter of a constructor");
    }
    for written in [
        Variance::Covariant,
        Variance::Contravariant,
        Variance::Invariant,
    ] {
        for definition in [Definition::None, Definition::Manifest, Definition::Datatype] {
            for (variable, private) in [(true, false), (true, true), (false, false), (false, true)]
            {
                let stated = Stated {
                    written,
                    definition,
                    variable,
                    private,
                };
                grows(&|v| of_parameter(v, stated), "a parameter");
            }
        }
    }
}

/// `Variance.conjugate` is its own inverse, and the constants are those of
/// `types/variance.rs`.
#[test]
fn the_constants_are_todays() {
    use crate::types::Variance as Old;
    assert_eq!(FULL, Old::full().bits());
    assert_eq!(COVARIANT, Old::covariant().bits());
    assert_eq!(CONTRAVARIANT, Old::contravariant().bits());
    for v in 0..128 {
        assert_eq!(conjugate(v), Old::from_bits(v).conjugate().bits());
        assert_eq!(conjugate(conjugate(v)), v);
    }
}

/// The predefined variants, declared by a unit with the constructors
/// `Predef` gives them, get the variances and the immediacy it states
/// (compiler/ml/predef.ml:215-365).
#[test]
fn predefined_variants_have_the_variance_of_their_constructors() {
    let mut side = NewSide::new();
    let mut judged = 0;
    for declared in PREDEFINED {
        if declared.constructors.is_empty() || declared.name == "unknown" {
            continue;
        }
        judged += 1;
        let params: Vec<String> = (0..declared.variance.len())
            .map(|at| format!("'p{at}"))
            .collect();
        let own = match params.len() {
            0 => "own".to_string(),
            _ => format!("own<{}>", params.join(", ")),
        };
        let constructors = declared
            .constructors
            .iter()
            .enumerate()
            .map(|(at, (_, args))| {
                let args = args.iter().map(|arg| match arg {
                    PredefinedArg::Param(at) => params[usize::from(*at)].clone(),
                    PredefinedArg::Itself => own.clone(),
                    PredefinedArg::Existential => panic!("`unknown` only"),
                });
                let args = args.collect::<Vec<_>>().join(", ");
                if args.is_empty() {
                    format!("| C{at}")
                } else {
                    format!("| C{at}({args})")
                }
            });
        let text = format!(
            "type rec {own} = {}",
            constructors.collect::<Vec<_>>().join(" ")
        );
        let signature = side.check(&text).unwrap();
        let expected: Vec<String> = declared
            .variance
            .iter()
            .map(|v| format!("Variance({v})"))
            .collect();
        assert_eq!(
            variance_lines(&signature),
            [format!("[{}]", expected.join(", "))],
            "{text}"
        );
        assert!(
            signature.contains(&format!("immediate={}", declared.immediate)),
            "{text}"
        );
        side.decls
            .reset(&mut side.c, &mut side.scopes, &mut side.st);
    }
    assert_eq!(judged, 5);
}

/// A type of more than 32 parameters, of which the 33rd and later are read
/// by nobody as injective (`TypeTable::injective`), has all its variances.
#[test]
fn every_parameter_has_its_variance() {
    let mut side = NewSide::new();
    let params: Vec<String> = (0..40).map(|at| format!("'p{at}")).collect();
    let text = format!("type t<{}> = ('p39, 'p38) => 'p37", params.join(", "));
    let signature = side.check(&text).unwrap();
    let Verdict::Accepted(old) = old_judge(&text) else {
        panic!("accepted")
    };
    assert_eq!(variance_lines(&signature), variance_lines(&old)[..]);
}

/// `TypeTable::injective`, which unification reads and no text prints, says
/// of each parameter what today's checker has in its variance, and "no" from
/// the 33rd on (CHECKER_REWRITE 8.9, decision 66).
#[test]
fn the_kernel_reads_which_parameters_are_injective() {
    let names: Vec<String> = (0..40).map(|at| format!("'p{at}")).collect();
    let (params, late) = (names.join(", "), names[8..].join(", "));
    let text = format!(
        "type drop<'a, 'b> = array<'b>\ntype box<'a, 'b> = {{b: 'b}}\ntype hidden<'a>\n\
         type rec x<'a, 'b> = (drop<'a, 'b>, y<'b>) and y<'a> = Y(drop<'a, int>)\n\
         type wide<{params}> = {{all: ({params})}}\ntype alias<{params}> = ({params})\n\
         type late<{params}> = ({late})\n"
    );
    let mut side = NewSide::new();
    side.check_only(&text);
    let Verdict::Accepted(old) = old_judge(&text) else {
        panic!("accepted")
    };
    let mut lines = variance_lines(&old).into_iter();
    let (mut yes, mut no) = (0, 0);
    for at in side.decls.first..side.decls.rows.len() as u32 {
        let line = lines.next().expect("a line a declaration");
        let bits = line
            .split(|c: char| !c.is_ascii_digit())
            .filter(|number| !number.is_empty())
            .map(|number| number.parse::<u8>().unwrap() & INJECTIVE != 0);
        let todays: Vec<bool> = bits.enumerate().map(|(at, bit)| bit && at < 32).collect();
        let arity = u32::from(side.decls.rows[at as usize].arity);
        let new: Vec<bool> = (0..arity).map(|p| side.c.types.injective(at, p)).collect();
        assert_eq!(new, todays, "declaration {at}: {line}");
        yes += new.iter().filter(|bit| **bit).count();
        no += new.iter().filter(|bit| !**bit).count();
    }
    assert_eq!(lines.next(), None);
    assert!(yes > 88 && no > 32, "{yes} injective, {no} not");
}

/// The same of a type of another unit, by its path and through an alias. An
/// abbreviation that gives a type its own parameters is injective in those
/// that the type is, in today's checker too.
#[test]
fn the_kernel_reads_which_parameters_of_another_unit_are_injective() {
    let library = Library::new(&[
        (
            "Dep",
            "type sink<-'a, 'b>\ntype drop<'a, 'b> = int\ntype half<'a, 'b> = array<'b>\n\
             type other<'a, 'b> = array<'a>\ntype box<'a, 'b> = {b: 'b}\n",
        ),
        ("Way", "module D = Dep\n"),
    ]);
    let of = ["sink", "drop", "half", "other", "box"];
    let mut met = [0; 4];
    for way in ["Dep", "Way.D"] {
        // One group, so its rows follow each other.
        let text = of.map(|name| format!("{name}<'a, 'b> = {way}.{name}<'a, 'b>"));
        let text = format!("type rec {}\n", text.join("\nand "));
        let Verdict::Accepted(old) = old_judge_in(&library.registry, &text) else {
            panic!("accepted")
        };
        let mut side = library.worker();
        side.scopes.enter();
        side.check_only(&text);
        let mut lines = variance_lines(&old).into_iter();
        for at in side.decls.first..side.decls.first + of.len() as u32 {
            let line = lines.next().expect("a line a declaration");
            let todays: Vec<bool> = line
                .split(|c: char| !c.is_ascii_digit())
                .filter(|number| !number.is_empty())
                .map(|number| number.parse::<u8>().unwrap() & INJECTIVE != 0)
                .collect();
            let manifest = side.c.g.repr(side.decls.rows[at as usize].manifest);
            let foreign = side.c.g.nodes[manifest.0 as usize].a;
            assert_ne!(foreign, at);
            for index in [at, foreign] {
                let new = [0, 1].map(|param| side.c.types.injective(index, param));
                assert_eq!(new[..], todays, "{way}, {line}");
            }
            met[usize::from(todays[0]) * 2 + usize::from(todays[1])] += 1;
        }
    }
    assert_eq!(met, [4, 2, 2, 2]);
}

/// `Declined::Arity`: the arity of a type and of a constructor is 16 bits.
#[test]
fn a_type_of_more_than_sixteen_bits_of_parameters_declines() {
    let mut side = NewSide::new();
    let params = |n: usize| {
        (0..n)
            .map(|at| format!("'p{at}"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    assert!(
        side.judge(&format!("type t<{}>\n", params(65_536))) == Verdict::Declined(Declined::Arity)
    );
    side.check_only(&format!("type t<{}>\n", params(65_535)));
    let start = side.c.types.variances[side.decls.group as usize] as usize;
    assert_eq!(
        side.c.types.occurs[start..],
        [MAY_POS | MAY_NEG | MAY_WEAK; 65_535]
    );
}

// ---------------------------------------------------------------------------
// Fixed programs with OCaml's answers.
// ---------------------------------------------------------------------------

/// Programs that today's checker answers wrongly (CHECKER_DEPARTURES, H).
const OLD_DIFFERS_FROM_OCAML: &[&str] = &[
    "type a<+'p, -'q> = {x: ('p as 'q)}",
    "type \\\"#foo\"<+'p> = 'p => int",
    "type \\\"#foo\"<+'p> = {mutable x: 'p}",
];

const PROGRAMS: &[(&str, Ocaml)] = &[
    // Two parameters that are one variable: "The 2nd type parameter was
    // expected to be contravariant, but it is injective covariant".
    ("type a<+'p, -'q> = {x: ('p as 'q)}", Refuses),
    // The signs of a type whose name starts with `#` are not checked
    // (typedecl.ml:1360, 1425), its `@immediate` is.
    (
        "type \\\"#foo\"<+'p> = 'p => int",
        Accepts(&["'0:p | &0(('0:p) => &1(int))"]),
    ),
    (
        "type \\\"#foo\"<+'p> = {mutable x: 'p}",
        Accepts(&["'0:p | record; mutable x: '0:p"]),
    ),
    ("type \\\"foo bar\"<+'p> = 'p => int", Refuses),
    ("@immediate type \\\"#foo\" = string", Refuses),
    // What is written on an abstract type is its variance.
    ("type t<+'a>", Accepts(&["'0:a |"])),
    ("type t<-'a>", Accepts(&["'0:a |"])),
    // "In this definition, expected parameter variances are not satisfied"
    // (typedecl.ml:1174-1186), one round and two away.
    (
        "type rec t<+'a> = {x: u<'a>} and u<'b> = {y: 'b => int}",
        Refuses,
    ),
    (
        "type rec t<-'a> = {x: u<'a>} and u<'b> = {y: 'b => int}",
        Accepts(&[
            "'0:a | record; x: &0(u<'0:a>)",
            "'0:b | record; y: &0(('0:b) => &1(int))",
        ]),
    ),
    (
        "type rec t<+'a> = {x: u<'a>} and u<'b> = {y: v<'b>} and v<'c> = {mutable z: 'c}",
        Refuses,
    ),
    (
        "type rec t<+'a> = {x: u<'a>} and u<'b> = {y: v<'b> => int} and v<'c> = {z: 'c => int}",
        Accepts(&[
            "'0:a | record; x: &0(u<'0:a>)",
            "'0:b | record; y: &0((&1(v<'0:b>)) => &2(int))",
            "'0:c | record; z: &0(('0:c) => &1(int))",
        ]),
    ),
    ("type t<+'a> = array<'a>", Refuses),
    (
        "type t<+'a> = list<'a>",
        Accepts(&["'0:a | &0(list<'0:a>)"]),
    ),
    ("type t<+'a> = int", Accepts(&["'0:a | &0(int)"])),
    (
        "type t<-'a> = {x: int}",
        Accepts(&["'0:a | record; x: &0(int)"]),
    ),
    // Through what another type states.
    (
        "type p<+'a>\ntype t<+'a> = p<'a>",
        Accepts(&["'0:a |", "'0:a | &0(p<'0:a>)"]),
    ),
    ("type p<+'a>\ntype t<-'a> = p<'a>", Refuses),
    ("type p<+'a>\ntype t<+'a> = p<'a> => int", Refuses),
    (
        "type p<+'a>\ntype t<-'a> = p<'a> => int",
        Accepts(&["'0:a |", "'0:a | &0((&1(p<'0:a>)) => &2(int))"]),
    ),
    ("type p<'a>\ntype t<+'a> = p<'a>", Refuses),
    (
        "type p<+'a> = {x: int}\ntype t<-'a> = p<'a>",
        Accepts(&["'0:a | record; x: &0(int)", "'0:a | &0(p<'0:a>)"]),
    ),
    (
        "type rec t<+'a> = A(t<'a>) | B(('a => int) => int)",
        Accepts(&["'0:a | variant; A(&0(t<'0:a>)); B(&1((&2(('0:a) => &3(int))) => &4(int)))"]),
    ),
    ("type rec t<+'a> = A(t<'a> => int) | B('a)", Refuses),
    (
        "type t<+'a> = promise<'a>",
        Accepts(&["'0:a | &0(promise<'0:a>)"]),
    ),
    (
        "type t<+'a, -'b> = 'b => 'a",
        Accepts(&["'0:a, '1:b | &0(('1:b) => '0:a)"]),
    ),
    ("type t<+'a, -'b> = 'a => 'b", Refuses),
    ("type t<+'a> = (array<'b> as 'a, 'b)", Refuses),
    // A parameter that is no variable is not checked, two that are one
    // variable are.
    (
        "type t<-'a> = {x: (int as 'a)}",
        Accepts(&["&0(int) | record; x: @0"]),
    ),
    ("type t<+'a, 'b> = {x: ('b as 'a) => int}", Refuses),
    (
        "type t<+'a, +'b> = ('a as 'b)",
        Accepts(&["'0:a, '0:a | '0:a"]),
    ),
    // "Types marked with the immediate attribute must be non-pointer types
    // like int or bool" (1420-1426).
    (
        "type rec a = b and b = c and c = A | B",
        Accepts(&[" | &0(b)", " | &0(c)", " | variant; A; B"]),
    ),
    ("@immediate type t = int", Accepts(&[" | &0(int)"])),
    (
        "type e = A | B\n@immediate type t = e",
        Accepts(&[" | variant; A; B", " | &0(e)"]),
    ),
    (
        "type rec e = A | B and t = e",
        Accepts(&[" | variant; A; B", " | &0(e)"]),
    ),
    ("@immediate type t = string", Refuses),
    ("@immediate type rec t = e and e = A(int)", Refuses),
    (
        "@immediate type t\n@immediate type u = t",
        Accepts(&[" |", " | &0(t)"]),
    ),
    ("@immediate type t<'a> = 'a", Refuses),
    ("@immediate type t = {x: int}", Refuses),
    ("@immediate type t = char", Refuses),
    ("@immediate type t = unknown", Refuses),
    // A universal variable leaves its binder through a parameter that an
    // earlier type drops (ctype.ml:1595-1602): an abbreviation is expanded in
    // the check of the constraints, a variant is not.
    (
        "type t0<'p> = int\ntype t1 = {m3: 'u. (t0<'u> as 'x), m1: 'x}",
        Accepts(&[
            "'0:p | &0(int)",
            " | record; m3: &0(poly[!0:u] &1(t0<!0:u>)); m1: @1",
        ]),
    ),
    (
        "type t0<'p> = A\ntype t1 = {m3: 'u. (t0<'u> as 'x), m1: 'x}",
        Refuses,
    ),
];

#[test]
fn fixed_programs_have_ocamls_answers() {
    answers(PROGRAMS, OLD_DIFFERS_FROM_OCAML);
}

/// What declines: any other attribute beside `@immediate`, and a payload.
#[test]
fn an_attribute_that_is_not_kept_declines() {
    let mut side = NewSide::new();
    for text in [
        "@immediate(\"x\") type t = int",
        "@immediate @immediate type t = int",
        "@immediate @foo type t = int",
        "type a = int\n@deprecated and b = int",
    ] {
        assert_eq!(
            side.judge(text),
            Verdict::Declined(Declined::RecordAttribute),
            "{text}"
        );
    }
}

/// The units a group is the first to name a type of: their variances are
/// written while the group is translated, in rows behind the group's own.
const DEP: [(&str, &str); 2] = [
    (
        "Dep",
        "type sink<-'a>\ntype source<+'a>\ntype cell<'a> = {mutable it: 'a}\n\
         type drop<'a> = int\ntype call<'a, 'b> = 'a => 'b\n@immediate type tag\n\
         type eat<'a> = {eat: 'a => int}\n",
    ),
    ("Way", "module D = Dep\n"),
];

/// A type of another unit has its whole variance in the group that names it
/// first and in every later one, by its path and through an alias. OCaml
/// gives each sign the same verdict.
#[test]
fn types_of_other_units_have_their_variance() {
    let library = Library::new(&DEP);
    let mut worker = library.worker();
    let sides = |worker: &mut NewSide, text: &str| {
        let old = match old_judge_in(&library.registry, text) {
            Verdict::Accepted(old) => {
                Verdict::Accepted(stage_text(&without_positions(&old), Stage::Properties))
            }
            other => other,
        };
        let new = worker.judge(text);
        assert_eq!(old, new, "{text}");
        new
    };
    for way in ["Dep", "Way.D"] {
        let body = format!("{{x: {way}.eat<'a>, y: {way}.cell<'b>, z: {way}.tag}}");
        for word in ["type", "type rec"] {
            // The group that names them first, one that names them again, and
            // one that reads the first.
            let text = format!(
                "{word} t<'a, 'b> = {body}\ntype u<'a, 'b> = {body}\ntype v<'a, 'b> = t<'b, 'a>\ntype w = {way}.tag"
            );
            let Verdict::Accepted(signature) = sides(&mut worker, &text) else {
                panic!("{text}");
            };
            // `Pos`, `Neg`, `Inv` and `Inj` too.
            let lines = variance_lines(&signature);
            assert_eq!(lines[0], "[Variance(46), Variance(127)]", "{text}");
            assert_eq!(lines[0], lines[1], "{text}");
        }
        for (of, minus, plus) in [
            ("sink<'a>", true, false),
            ("source<'a>", false, true),
            ("cell<'a>", false, false),
            ("drop<'a>", true, true),
            ("sink<Dep.sink<'a>>", false, true),
            ("call<'a, int>", true, false),
            ("call<Dep.sink<'a>, 'a>", false, true),
        ] {
            for (sign, accepted) in [("-", minus), ("+", plus)] {
                let one = format!("type t<{sign}'a> = {way}.{of}\n");
                let two = format!("type rec s<'a> = {{x: {way}.{of}, y: s<int>}}\n{one}");
                for text in [one, two] {
                    let verdict = sides(&mut worker, &text);
                    assert_eq!(matches!(verdict, Verdict::Accepted(_)), accepted, "{text}");
                }
            }
        }
    }
}

/// A parameter can hold a variable that is no parameter without a written
/// constraint: the use of `b` leaves a new one (step 10), below a parameter it
/// is not unbound, and OCaml checks what it is used with in the parameters
/// (typedecl.ml:1187-1234). It refuses the second program ("a type variable
/// cannot be deduced from the type parameters") and accepts the others.
#[test]
fn a_variable_that_is_no_parameter_is_deduced_from_one() {
    let mut side = NewSide::new();
    let b = "and b<'r, 't> = g<(list<'t> as 'r)>";
    let a = "(list<b<list<string>, string>> as 'p, list<int> as 'p)";
    for (text, accepted) in [
        (format!("type g<'z> = int\ntype rec a<'p> = {{x: {a}}} {b}"), true),
        (format!("type g<'z> = int\ntype rec a<-'p> = {{x: {a}}} {b}"), false),
        (format!("type g<'z> = int\ntype rec a<+'p> = {{x: {a}}} {b}"), true),
        ("type rec a<'p, 's> = {x: (array<b<'s, int>> as 'p, array<list<'s>> as 'p)} and b<'q, 'r> = list<'q>".to_string(), true),
    ] {
        let answer = side.judge(&text);
        assert_eq!(matches!(answer, Verdict::Accepted(_)), accepted, "{text}");
        assert_ne!(matches!(answer, Verdict::Rejected), accepted, "{text}");
    }
    // One that is a parameter does not matter.
    assert!(matches!(
        side.judge("type t<'a, 'b> = {x: (list<'b> as 'a)}"),
        Verdict::Accepted(_)
    ));
}

// ---------------------------------------------------------------------------
// Cost.
// ---------------------------------------------------------------------------

/// A recursive group of `n` declarations.
fn group(n: usize, declaration: impl Fn(usize) -> String) -> String {
    (0..n).fold(String::new(), |text, at| {
        let word = if at == 0 { "type rec" } else { "and" };
        text + word + " " + &declaration(at) + "\n"
    })
}

/// Groups of n declarations whose variances come from the other end, in
/// both orders; OCaml needs n rounds for the first two and the cycle, each
/// over the whole group.
#[test]
fn variances_of_a_group_are_linear() {
    let turned = |to: usize| format!("{{x: t{to}<'b, 'a>, y: t{to}<'a, 'b> => int}}");
    linear(
        "a chain, the last known first",
        |n| {
            group(n + 1, |at| match at {
                _ if at == n => format!("t{at}<'a, 'b> = {{x: 'a => 'b}}"),
                _ => format!("t{at}<'a, 'b> = {}", turned(at + 1)),
            })
        },
        true,
        400,
    );
    linear(
        "a chain, the first known first",
        |n| {
            group(n + 1, |at| match at {
                0 => "t0<'a, 'b> = {x: 'a => 'b}".to_string(),
                _ => format!("t{at}<'a, 'b> = {}", turned(at - 1)),
            })
        },
        true,
        400,
    );
    linear(
        "a cycle with a mutable field",
        |n| {
            group(n, |at| {
                let own = if at == n / 2 { "mutable " } else { "" };
                format!(
                    "t{at}<'a, 'b> = {{x: t{}<'b, 'a>, {own}y: 'a}}",
                    (at + 1) % n
                )
            })
        },
        true,
        400,
    );
    linear(
        "groups of two rounds",
        |n| {
            (0..n)
                .map(|at| {
                    format!(
                        "type rec a{at}<'p> = {{x: b{at}<'p>}} and b{at}<'q> = {{mutable y: 'q}}\n"
                    )
                })
                .collect()
        },
        true,
        300,
    );
    linear(
        "immediate abbreviations",
        |n| {
            group(n + 1, |at| match at {
                _ if at == n => format!("t{at} = A | B"),
                _ => format!("t{at} = t{}", at + 1),
            })
        },
        true,
        100,
    );
}

/// One declaration with n parameters and a few that use it; one with a few
/// that n others use; n uses in one declaration; one use below n arrows.
#[test]
fn variances_of_a_declaration_are_linear() {
    let params = |n: usize| {
        (0..n)
            .map(|at| format!("'p{at}"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    linear(
        "n parameters used by three others",
        |n| {
            let params = params(n);
            group(4, |at| match at {
                3 => format!("t3<{params}> = {{x: ({params}) => int}}"),
                _ => format!("t{at}<{params}> = {{x: t{}<{params}> => int}}", at + 1),
            })
        },
        true,
        800,
    );
    linear(
        "n others use one",
        |n| {
            group(n + 1, |at| match at {
                0 => "t0<'a, 'b> = {mutable x: 'a, y: 'b => int}".to_string(),
                _ => format!("t{at}<'a, 'b> = {{x: t0<'b, 'a>}}"),
            })
        },
        true,
        300,
    );
    linear(
        "n uses in a declaration",
        |n| {
            let uses = vec!["u<'a>"; n].join(", ");
            format!("type rec t<'a> = {{x: ({uses})}} and u<'b> = {{mutable y: 'b, z: t<'b>}}\n")
        },
        true,
        100,
    );
    linear(
        "a parameter below n arrows",
        |n| format!("type t<'a> = {}'a{}\n", "(".repeat(n), ") => int".repeat(n)),
        true,
        100,
    );
}

/// A row a type, a part and a parameter of the group.
#[test]
fn sizes() {
    assert_eq!(std::mem::size_of::<Flow>(), 16);
    assert_eq!(std::mem::size_of::<Part>(), 16);
    assert_eq!(std::mem::size_of::<Param>(), 16);
}
