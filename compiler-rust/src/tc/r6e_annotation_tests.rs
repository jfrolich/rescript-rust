//! Tests of slice R6e (CHECKER_REWRITE 10.25): what a declaration states about
//! its values. The programs were put to the OCaml compiler.

use super::decl::Decls;
use super::decl_oracle::{NewSide, Rng, parsed, unit_of};
use super::{Declined, Stop, steps};
use crate::cmi::persistent_env::{InMemoryModuleInfo, ModuleRegistry};
use crate::driver::checker_probe::last;
use crate::driver::{CheckerChoice, CompilerOptions, compile_source_in_process};
use crate::types::typemod::TypeModError;

/// What OCaml says of a program.
enum Ocaml {
    Takes,
    /// An error that is not of an annotation.
    Refuses,
    /// An error of an annotation: the line, and the columns.
    At(&'static str),
}
use Ocaml::{At, Refuses, Takes};

const PROGRAMS: &[(&str, Ocaml)] = &[
    ("@notUndefined type t", Takes),
    ("@notUndefined type t = int", Takes),
    ("@notUndefined type t = option<int>", At("1:15-34")),
    ("@notUndefined type t = unit", At("1:15-27")),
    ("@notUndefined type t = {x: int}", At("1:15-31")),
    ("@notUndefined type t = A | B", At("1:15-28")),
    ("@notUndefined type t<'a> = 'a", At("1:15-29")),
    ("@notUndefined type t = (int, int)", Takes),
    ("@notUndefined type t = int => int", Takes),
    ("type v = A | B(int)\n@notUndefined type t = v", Takes),
    (
        "type v = None | Some(int)\n@notUndefined type t = v",
        At("2:15-24"),
    ),
    (
        "type v = Some(int, int) | None\n@notUndefined type t = v",
        Takes,
    ),
    (
        "type v = Some(int) | None\n@notUndefined type t = v",
        At("2:15-24"),
    ),
    ("@notUndefined type t = unknown", At("1:15-30")),
    ("@notUndefined type t = taggedTemplate<int, int>", Takes),
    ("@notUndefined type t = exn", Takes),
    ("@notUndefined type t = list<int>", Takes),
    ("type o\n@notUndefined type t = o", Takes),
    ("@instanceOf(\"X\") type t", Takes),
    ("@instanceOf type t", At("1:1-11")),
    ("@instanceOf(\"a-b\") type t", At("1:1-11")),
    ("@instanceOf(\"Array\") type t", At("1:1-11")),
    ("@instanceOf(\"String\") type t", At("1:1-11")),
    ("@instanceOf(\"globalThis.X\") type t", At("1:1-11")),
    ("@instanceOf(\"Math\") type t", At("1:1-11")),
    ("@instanceOf(\"A.B\") type t", Takes),
    ("@instanceOf(\"X\") type t = {x: int}", At("1:18-34")),
    ("@instanceOf(\"X\") type t = int", At("1:18-29")),
    ("@instanceOf(\"X\") type t = array<int>", At("1:18-36")),
    ("@instanceOf(\"X\") type t = dict<int>", At("1:18-35")),
    ("type o\n@instanceOf(\"X\") type t = o", At("2:18-27")),
    (
        "@instanceOf(\"X\") type o\n@instanceOf(\"X\") type t = o",
        Takes,
    ),
    (
        "@instanceOf(\"X\") type o\n@instanceOf(\"Y\") type t = o",
        At("2:18-27"),
    ),
    ("@instanceOf(\"X\") type o\n@notUndefined type t = o", Takes),
    (
        "@instanceOf(\"X\") type o\n@typeOf(\"object\") type t = o",
        At("2:19-28"),
    ),
    ("@instanceOf(\"Promise\") type t = promise<int>", Takes),
    ("@instanceOf(\"X\") type t<'a> = 'a", At("1:18-32")),
    ("@typeOf(\"string\") type t", Takes),
    ("@typeOf(\"string\") type t = string", Takes),
    ("@typeOf(\"number\") type t = float", Takes),
    ("@typeOf(\"number\") type t = char", Takes),
    ("@typeOf(\"string\") type t = int", At("1:19-30")),
    ("@typeOf(\"undefined\") type t", At("1:1-7")),
    ("@typeOf type t", At("1:1-7")),
    ("@typeOf(\"function\") type t = int => int", Takes),
    ("@typeOf(\"object\") type t = {x: int}", At("1:19-35")),
    ("type r = {x: int}\n@typeOf(\"object\") type t = r", Takes),
    ("@typeOf(\"object\") type t = (int, int)", At("1:19-37")),
    ("@typeOf(\"string\") type t = A | B", At("1:19-32")),
    (
        "type v = A | B\n@typeOf(\"string\") type t = v",
        At("2:19-28"),
    ),
    ("type o\n@typeOf(\"symbol\") type t = o", Takes),
    ("@typeOf(\"string\") @notUndefined type t", At("1:33-38")),
    ("@notUndefined @notUndefined type t", At("1:29-34")),
    (
        "@instanceOf(\"X\") @instanceOf(\"Y\") type t",
        At("1:35-40"),
    ),
    ("@module(\"m\") @instanceOf(\"default\") type t", Takes),
    (
        "@module(\"m\") @instanceOf(\"X\") type o\n@module(\"m\") @instanceOf(\"X\") type t = o",
        Takes,
    ),
    (
        "@module(\"m\") @instanceOf(\"X\") type o\n@instanceOf(\"X\") type t = o",
        At("2:18-27"),
    ),
    ("@module(\"m\") type t", At("1:1-7")),
    ("@module(\"m\") type t = int", At("1:1-7")),
    ("@module(\"m\") type t = {x: int}", At("1:1-7")),
    ("@module(\"m\") @notUndefined type t", At("1:1-7")),
    ("@module(\"\") @instanceOf(\"X\") type t", At("1:1-7")),
    ("@module(\"m\") @instanceOf(\"a-b\") type t", At("1:14-24")),
    (
        "@module(\"m\") @module(\"n\") @instanceOf(\"X\") type t",
        At("1:14-20"),
    ),
    ("@scope(\"S\") @instanceOf(\"X\") type t", Takes),
    ("@scope((\"S\", \"T\")) @instanceOf(\"X\") type t", Takes),
    ("@scope(\"S.T\") @instanceOf(\"X\") type t", At("1:1-6")),
    (
        "@scope(\"globalThis\") @instanceOf(\"X\") type t",
        At("1:1-6"),
    ),
    ("@scope(\"class\") @instanceOf(\"X\") type t", At("1:1-6")),
    ("@scope(\"S\") type t", At("1:1-6")),
    (
        "@instanceOf(\"X\") type rec t = u\n@instanceOf(\"X\") and u",
        Takes,
    ),
    ("type rec t = @foo u\n@notUndefined and u", Takes),
    (
        "@notUndefined type rec a = b\n@notUndefined and b = c\n@instanceOf(\"X\") and c",
        Takes,
    ),
    (
        "@typeOf(\"string\") type rec a = b and b = c\n@typeOf(\"string\") and c",
        Takes,
    ),
    (
        "@typeOf(\"string\") type rec a = b and b = c\n@typeOf(\"number\") and c",
        At("1:19-32"),
    ),
    ("@notUndefined type rec a = b and b = a", Refuses),
    ("@notUndefined type rec a = b and b = option<a>", Refuses),
    ("@instanceOf(\"a-b\") type t = missing", At("1:1-11")),
    ("@instanceOf(\"a-b\") type t<'a, 'a> = int", At("1:1-11")),
    ("type rec u = missing\n@instanceOf(\"a-b\") and t", Refuses),
    ("@typeOf(\"string\") type t = missing", Refuses),
    (
        "@typeOf(\"string\") type rec t = int and u = {x: 'a}",
        Refuses,
    ),
    (
        "type c<'a> = array<'a> constraint 'a = int\n@typeOf(\"string\") type rec t = int and u = c<string>",
        Refuses,
    ),
    (
        "@typeOf(\"string\") type rec t<'a> = array<u<array<'a>>> and u<'a> = t<'a>",
        Refuses,
    ),
    (
        "type c<'a> = array<'a> constraint 'a = int\n@notUndefined type t = c<int>",
        Takes,
    ),
    (
        "@instanceOf(\"X\") type rec t = u\n@instanceOf(\"Y\") and u",
        At("1:18-31"),
    ),
    (
        "@notUndefined type rec t = u\n@instanceOf(\"Y\") and u",
        Takes,
    ),
    (
        "@notUndefined type rec a = b\n@instanceOf(\"X\") and b = c\n@notUndefined and c = d\n@instanceOf(\"X\") and d",
        Takes,
    ),
    (
        "@typeOf(\"string\") type rec t = int\n@typeOf(\"string\") and u = int",
        At("1:19-34"),
    ),
    (
        "type rec u = c<string>\n@typeOf(\"string\") and t = int\nand c<'a> = array<'a> constraint 'a = int",
        At("2:1-29"),
    ),
];

fn options() -> CompilerOptions {
    CompilerOptions {
        checker: CheckerChoice::Both,
        check_only: true,
        nopervasives: true,
        warning_specs: vec!["-a".to_string()],
        ..Default::default()
    }
}

/// Whether both checkers take a unit; `both` compares what they publish.
/// `None`: the new one declines.
fn taken(registry: &ModuleRegistry, text: &str) -> Option<Result<(), String>> {
    let _ = last();
    let compiled =
        compile_source_in_process(text, "Case.res", "Case", &options(), registry, false, None);
    let compiled = compiled.map(|_| ()).map_err(|error| error.to_string());
    match (last(), compiled) {
        (Some(Ok(Err(Stop::Declined(reason)))), _) => {
            assert!(
                [Declined::Unboxed, Declined::VariantRuntime].contains(&reason),
                "{text}: {reason:?}"
            );
            None
        }
        (Some(Ok(Ok(()))), Ok(())) => Some(Ok(())),
        (Some(Ok(Err(Stop::Error))), Err(error)) => Some(Err(error)),
        (new, old) => panic!("{text}\nnew: {new:?}\ntoday: {old:?}"),
    }
}

/// `line:column-column` of an error, as the compiler prints it, and its text.
fn annotation_error(side: &mut NewSide, text: &str) -> Option<(String, String)> {
    let (arena, structure) = parsed(text);
    let checked = side
        .worker
        .check_unit_error(&unit_of(&arena, &structure), &mut side.units);
    let (loc, message) = match *checked? {
        TypeModError::AstUntaggedVariantError { loc, error } => (loc, error.message_text()),
        TypeModError::InvalidStringEscape { loc } => (loc, String::new()),
        other => panic!("{text}: {other:?}"),
    };
    let (start, end) = (loc.loc_start, loc.loc_end);
    let column = start.cnum - start.bol + 1;
    assert_eq!(start.line, end.line, "{text}");
    let place = format!("{}:{column}-{}", start.line, end.cnum - end.bol);
    Some((place, message))
}

fn words(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

#[test]
fn annotations_have_ocamls_answers() {
    let registry = ModuleRegistry::new();
    let mut side = NewSide::new();
    for (text, ocaml) in PROGRAMS {
        let today = taken(&registry, text).expect("nothing declines");
        let new = annotation_error(&mut side, text);
        match ocaml {
            Takes => assert_eq!((&today, &new), (&Ok(()), &None), "{text}"),
            Refuses => assert!(today.is_err() && new.is_none(), "{text}: {new:?}"),
            At(place) => {
                let today = words(&today.expect_err(text));
                let (at, message) = new.expect(text);
                assert_eq!(at, *place, "{text}: {message}");
                assert!(
                    today.contains(&words(&message)),
                    "{text}: {message}\n{today}"
                );
                assert!(
                    today.contains(&format!("Case.res:{place}")),
                    "{text}: {today}"
                );
            }
        }
    }
}

/// A unit with every kind of type an annotation can be on an abbreviation of.
const DEP: &str = r#"
@instanceOf("X") type x
@instanceOf("Y") type y = private x
@typeOf("string") type s
@notUndefined type n
type o
type alias = x
type hidden = private int
type record = {x: int}
type array_ = {@as("0") x: int, @as("1") y: int}
type plain = A | B(int)
type undef = | @as(undefined) Nothing | Just(int)
type some = None | Some(int)
@module("m") @instanceOf("default") type m
module Sub = {
  @instanceOf("X") type x
  type o
}
module Alias = Sub
@unboxed type boxed = Box(int)
@unboxed type untagged = | Text(string) | Number(int)
"#;

/// For each type of [`DEP`], whether OCaml takes an abbreviation of it with
/// each of [`ANNOTATIONS`]. `?`: it does, and the new checker declines.
const FOREIGN: &[(&str, &str)] = &[
    ("Dep.x", "yynnn"),
    ("Dep.y", "ynnnn"),
    ("Dep.s", "ynnyn"),
    ("Dep.n", "ynyyy"),
    ("Dep.o", "ynyyy"),
    ("Dep.alias", "yynnn"),
    ("Dep.hidden", "ynnny"),
    ("Dep.record", "ynynn"),
    ("Dep.array_", "ynnnn"),
    ("Dep.plain", "ynnnn"),
    ("Dep.undef", "nnnnn"),
    ("Dep.some", "nnnnn"),
    ("Dep.m", "ynnnn"),
    ("Dep.Sub.x", "yynnn"),
    ("Dep.Alias.x", "yynnn"),
    ("Dep.Alias.o", "ynyyy"),
    // Until step 4 asks their payloads.
    ("Dep.boxed", "?nnnn"),
    ("Dep.untagged", "?nnnn"),
];

const ANNOTATIONS: [&str; 5] = [
    "@notUndefined",
    "@instanceOf(\"X\")",
    "@typeOf(\"object\")",
    "@typeOf(\"string\")",
    "@typeOf(\"number\")",
];

#[test]
fn a_type_of_another_unit_has_the_shape_it_states() {
    let mut registry = ModuleRegistry::new();
    let compiled =
        compile_source_in_process(DEP, "Dep.res", "Dep", &options(), &registry, false, None);
    let unit = compiled.expect("compiles").pers_struct.expect("published");
    let info = InMemoryModuleInfo::new("Dep.res".into(), true, Default::default(), false);
    registry.register_module_arc("Dep", unit, info);
    for (ty, answers) in FOREIGN {
        for (annotation, answer) in ANNOTATIONS.iter().zip(answers.chars()) {
            // Directly, and through an abbreviation of this unit.
            for text in [
                format!("{annotation} type t = {ty}"),
                format!("{annotation} type rec t = u and u = {ty}"),
            ] {
                let said = match taken(&registry, &text) {
                    Some(Ok(())) => 'y',
                    Some(Err(_)) => 'n',
                    None => '?',
                };
                assert_eq!(said, answer, "{text}");
            }
        }
    }
}

const BODIES: &[&str] = &[
    "int",
    "string",
    "float",
    "char",
    "bool",
    "bigint",
    "unit",
    "exn",
    "unknown",
    "array<int>",
    "list<int>",
    "option<int>",
    "dict<int>",
    "promise<int>",
    "iterable<int>",
    "(int, int)",
    "int => int",
    "'a",
    "taggedTemplate<int, int>",
    "result<int, int>",
];
const STATES: &[&str] = &[
    "@notUndefined",
    "@instanceOf(\"X\")",
    "@instanceOf(\"X\")",
    "@instanceOf(\"Y\")",
    "@module(\"m\") @instanceOf(\"X\")",
    "@scope(\"s\") @instanceOf(\"X\")",
    "@instanceOf(\"Promise\")",
    "@typeOf(\"string\")",
    "@typeOf(\"number\")",
    "@typeOf(\"object\")",
    "@typeOf(\"function\")",
    "@typeOf(\"boolean\")",
    "@typeOf(\"bigint\")",
    "@module(\"m\")",
    "@notUndefined @typeOf(\"string\")",
    "@instanceOf(\"Array\")",
];

/// Up to three groups of up to five types, most of them abbreviations of each
/// other. In a recursive group one can name a later one.
fn unit(seed: u64) -> String {
    let rng = &mut Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    rng.below(2);
    let mut text = String::new();
    let mut made = 0;
    for _ in 0..1 + rng.below(3) {
        let count = 1 + rng.below(5);
        let recursive = rng.below(3) != 0;
        for at in 0..count {
            let own = made + at;
            if rng.below(2) == 0 {
                // One that fits what it is on is rare, so most are plain.
                let state = match rng.below(3) {
                    0 => STATES[rng.below(STATES.len() as u64) as usize],
                    1 => STATES[0],
                    _ => STATES[1],
                };
                text += state;
                text.push(' ');
            }
            text += match (at, recursive) {
                (0, true) => "type rec ",
                (0, false) => "type ",
                _ => "and ",
            };
            text += &format!("t{own}");
            // A type of a group before, or of this one after it.
            let other = |rng: &mut Rng| match recursive && own + 1 < made + count {
                true => Some(own + 1 + rng.below(made + count - own - 1)),
                false if made > 0 => Some(rng.below(made)),
                false => None,
            };
            let body = match rng.below(9) {
                0..4 => other(rng).map(|other| format!(" = t{other}")),
                4 => Some(format!(
                    " = {}",
                    BODIES[rng.below(BODIES.len() as u64) as usize]
                )),
                5 => Some(format!(" = {{x{own}: int}}")),
                6 => Some(format!(" = A{own} | B{own}(int)")),
                _ => None,
            };
            let body = body.unwrap_or_default();
            text += &body.replace("= 'a", "= int");
            text.push('\n');
        }
        made += count;
    }
    text
}

#[test]
fn generated_annotations_are_todays() {
    let registry = ModuleRegistry::new();
    let mut side = NewSide::new();
    let (mut accepted, mut refused, mut of_annotation) = (0, 0, 0);
    for seed in 0..20_000 {
        let text = unit(seed);
        match taken(&registry, &text).expect("nothing declines") {
            Ok(()) => accepted += 1,
            Err(today) => {
                refused += 1;
                if let Some((place, message)) = annotation_error(&mut side, &text) {
                    of_annotation += 1;
                    let today = words(&today);
                    assert!(today.contains(&words(&message)), "{text}{message}\n{today}");
                    assert!(
                        today.contains(&format!("Case.res:{place}")),
                        "{text}{today}"
                    );
                }
            }
        }
    }
    println!("accepted {accepted}, refused {refused}, for an annotation {of_annotation}");
    assert!(accepted > 3_000 && of_annotation > 3_000);
}

/// The units of the test above in files, for the OCaml compiler.
#[test]
#[ignore = "writes to R6E_UNITS"]
fn write_generated_annotations() {
    let directory = std::env::var("R6E_UNITS").expect("R6E_UNITS");
    let registry = ModuleRegistry::new();
    for seed in 0..2_000 {
        let text = unit(seed);
        let says = match taken(&registry, &text).expect("nothing declines") {
            Ok(()) => "accepted".to_string(),
            Err(error) => format!("refused\n{error}"),
        };
        std::fs::write(format!("{directory}/U{seed}.res"), text).unwrap();
        std::fs::write(format!("{directory}/U{seed}.says"), says).unwrap();
    }
}

/// `n` types of a group that each state something: each on its own, a chain, and
/// all on one chain that states nothing, of which each walks 100 at most.
#[test]
fn annotations_are_linear() {
    let mut side = NewSide::new();
    let mut count = |text: &str| {
        let (arena, structure) = parsed(text);
        let unit = unit_of(&arena, &structure);
        steps::scope(|| {
            let checked = side.worker.check_unit(&unit, &mut side.units);
            checked.expect("accepted").publish(&unit, None);
        })
    };
    let own = |n: usize| -> String {
        (0..n)
            .map(|at| format!("@instanceOf(\"X\") type t{at}\n"))
            .collect()
    };
    let chain = |n: usize| -> String {
        let mut text = "@instanceOf(\"X\") type rec t0\n".to_string();
        for at in 1..n {
            text += &format!("@instanceOf(\"X\") and t{at} = t{}\n", at - 1);
        }
        text
    };
    let backwards = |n: usize| -> String {
        let mut text = String::new();
        for at in 0..n - 1 {
            let word = if at == 0 { "type rec" } else { "and" };
            text += &format!("@notUndefined {word} t{at} = t{}\n", at + 1);
        }
        text + &format!("@instanceOf(\"X\") and t{}\n", n - 1)
    };
    let plain = |n: usize| -> String {
        (0..n)
            .map(|at| format!("@foo type t{at} = int\n"))
            .collect()
    };
    for (what, most, make) in [
        ("alone", 40, &own as &dyn Fn(usize) -> String),
        ("a chain", 80, &chain),
        ("a chain the other way", 80, &backwards),
        ("without one", 40, &plain),
    ] {
        let (small, large) = (count(&make(1_000)), count(&make(10_000)));
        println!("{what}: {small} {large}");
        assert!(large <= 11 * small, "{what}: {small} {large}");
        assert!(small <= most * 1_000, "{what}: {small}");
    }
}

/// The table by declaration does not grow for what states nothing.
#[test]
fn a_plain_declaration_has_no_row() {
    let mut side = NewSide::new();
    let (arena, structure) = parsed("type t = int\n@notUndefined type u\n@foo type v");
    let checked = side
        .worker
        .check_unit(&unit_of(&arena, &structure), &mut side.units);
    let decls: &Decls = &checked.expect("accepted").decls;
    assert_eq!(decls.stated.len(), 1);
    assert_eq!(size_of::<super::decl::DeclRow>(), 28);
}
