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
pub(super) fn taken(registry: &ModuleRegistry, text: &str) -> Result<(), String> {
    asked(registry, text).1
}

/// [`taken`], and whether a checker was asked: the frontend refuses some units
/// before.
fn asked(registry: &ModuleRegistry, text: &str) -> (bool, Result<(), String>) {
    let _ = last();
    let compiled =
        compile_source_in_process(text, "Case.res", "Case", &options(), registry, false, None);
    let compiled = compiled.map(|_| ()).map_err(|error| error.to_string());
    match (last(), compiled) {
        (Some(Ok(Ok(()))), Ok(())) => (true, Ok(())),
        (Some(Ok(Err(Stop::Error))), Err(error)) => (true, Err(error)),
        (None, Err(error)) => (false, Err(error)),
        // Today's checker decides; what the new one says is asked beside this.
        (Some(Ok(Err(Stop::Declined(Declined::ConstrainedRecursion)))), today) => (true, today),
        (new, old) => panic!("{text}\nnew: {new:?}\ntoday: {old:?}"),
    }
}

/// `line:column-column` of an error, as the compiler prints it, and its text:
/// of an attribute that says what values are.
fn annotation_error(side: &mut NewSide, text: &str) -> Option<(String, String)> {
    let (arena, structure) = parsed(text);
    let checked = side
        .worker
        .check_unit_error(&unit_of(&arena, &structure), &mut side.units);
    let (loc, message) = match *checked? {
        TypeModError::AstUntaggedVariantError { loc, error } => (loc, error.message_text()),
        TypeModError::InvalidStringEscape { loc } => (loc, String::new()),
        TypeModError::BadUnboxedAttribute { loc, message } => (arena.to_location(loc), message),
        TypeModError::InvalidUntaggedVariantDefinition { loc, reason } => (loc, reason),
        other => panic!("{text}: {other:?}"),
    };
    let (start, end) = (loc.loc_start, loc.loc_end);
    let column = start.cnum - start.bol + 1;
    assert_eq!(start.line, end.line, "{text}");
    let place = match end.cnum - end.bol {
        last if last == column => format!("{}:{column}", start.line),
        last => format!("{}:{column}-{last}", start.line),
    };
    Some((place, message))
}

fn words(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

#[test]
fn annotations_have_ocamls_answers() {
    ocamls_answers(PROGRAMS, &ModuleRegistry::new(), &mut NewSide::new());
}

/// Both checkers against OCaml, and the text of today's error is the new one's.
fn ocamls_answers(programs: &[(&str, Ocaml)], registry: &ModuleRegistry, side: &mut NewSide) {
    for (text, ocaml) in programs {
        let today = taken(registry, text);
        let new = annotation_error(side, text);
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
@unboxed type around<'a> = Around('a)
@unboxed type nothing = | @as(undefined) Nothing | Text(string)
@unboxed type deep = Deep(nothing)
@unboxed type maybe = Inner(option<int>) | @as(null) Null
@unboxed type filled = Inner(array<int>) | @as(null) Null
@unboxed type held<'a> = {held: 'a}
@unboxed type listed<'a> = Listed(array<'a>) | Unlisted
"#;

/// For each type of [`DEP`], whether OCaml takes an abbreviation of it with
/// each of [`ANNOTATIONS`].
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
    ("Dep.boxed", "ynnnn"),
    ("Dep.untagged", "ynnnn"),
    ("Dep.around<int>", "ynnnn"),
    ("Dep.around<option<int>>", "nnnnn"),
    ("Dep.nothing", "nnnnn"),
    ("Dep.deep", "nnnnn"),
    ("Dep.maybe", "nnnnn"),
    ("Dep.filled", "ynnnn"),
];

const ANNOTATIONS: [&str; 5] = [
    "@notUndefined",
    "@instanceOf(\"X\")",
    "@typeOf(\"object\")",
    "@typeOf(\"string\")",
    "@typeOf(\"number\")",
];

/// A registry with [`DEP`].
fn with_dep() -> ModuleRegistry {
    let mut registry = ModuleRegistry::new();
    let compiled =
        compile_source_in_process(DEP, "Dep.res", "Dep", &options(), &registry, false, None);
    let unit = compiled.expect("compiles").pers_struct.expect("published");
    let info = InMemoryModuleInfo::new("Dep.res".into(), true, Default::default(), false);
    registry.register_module_arc("Dep", unit, info);
    registry
}

#[test]
fn a_type_of_another_unit_has_the_shape_it_states() {
    let registry = with_dep();
    for (ty, answers) in FOREIGN {
        for (annotation, answer) in ANNOTATIONS.iter().zip(answers.chars()) {
            // Directly, and through an abbreviation of this unit.
            for text in [
                format!("{annotation} type t = {ty}"),
                format!("{annotation} type rec t = u and u = {ty}"),
            ] {
                let said = match taken(&registry, &text) {
                    Ok(()) => 'y',
                    Err(_) => 'n',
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
        match taken(&registry, &text) {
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

/// The units of the two generators in files, for the OCaml compiler.
#[test]
#[ignore = "writes to R6E_UNITS"]
fn write_generated_annotations() {
    let directory = std::env::var("R6E_UNITS").expect("R6E_UNITS");
    let registry = ModuleRegistry::new();
    let annotated = (0..2_000).map(|seed| (format!("U{seed}"), unit(seed)));
    let represented = (0..4_000).map(|seed| (format!("V{seed}"), represented_unit(seed)));
    for (name, text) in annotated.chain(represented) {
        let says = match taken(&registry, &text) {
            Ok(()) => "accepted".to_string(),
            Err(error) => format!("refused\n{error}"),
        };
        std::fs::write(format!("{directory}/{name}.res"), text).unwrap();
        std::fs::write(format!("{directory}/{name}.says"), says).unwrap();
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
            let published = checked.expect("accepted").publish(&unit, None);
            drop(published.expect("published"));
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
    let renamed = |n: usize| -> String {
        let fields: Vec<String> = (0..n)
            .map(|at| format!("@as(\"r{at}\") f{at}: int"))
            .collect();
        format!("type t = {{{}}}", fields.join(", "))
    };
    for (what, most, make) in [
        ("renamed fields", 40, &renamed as &dyn Fn(usize) -> String),
        ("alone", 40, &own),
        ("a chain", 80, &chain),
        ("a chain the other way", 80, &backwards),
        // 3 of them the end of the unit: the type marked, asked, and asked for a name
        // in JavaScript; 1 the item.
        ("without one", 40 + 4, &plain),
    ] {
        let (small, large) = (count(&make(1_000)), count(&make(10_000)));
        println!("{what}: {small} {large}");
        assert!(large <= 11 * small, "{what}: {small} {large}");
        // And a few of the unit itself.
        assert!(small <= most * 1_000 + 10, "{what}: {small}");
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

/// `@as` on a field, and whether OCaml takes it. Under `both` the names at run
/// time are compared, and whether the record is an array.
const RENAMED: &[(&str, bool)] = &[
    ("type t = {@as(\"b\") a: int}", true),
    ("type t = {@as(\"a\") a: int}", true),
    ("type t = {@as(\"a\") x: int, a: int}", false),
    ("type t = {a: int, @as(\"a\") x: int}", false),
    ("type t = {@as(\"k\") a: int, @as(\"k\") b: int}", false),
    ("type t = {@as(\"b\") a: int, @as(\"a\") b: int}", false),
    ("type t = {@as(\"b\") a: int, @as(\"c\") b: int}", false),
    ("type t = {@as(\"x\") @as(\"y\") a: int}", false),
    ("type t = {@as(\"x\") @as a: int}", true),
    ("type t = {@as a: int}", true),
    ("type t = {@as(3) a: int}", true),
    ("type t = {@as(\"x\") @as(3) a: int}", true),
    ("type t = {@as(3) @as(\"x\") a: int}", true),
    ("type t = {@as(\"0\") a: int, @as(\"1\") b: string}", true),
    ("type t = {@as(\"0\") a: int, @as(\"1\") b?: string}", true),
    ("type t = {@as(\"1\") a: int, @as(\"0\") b: string}", true),
    ("type t = {@as(\"0\") a: int, @as(\"01\") b: string}", true),
    ("type t = {@as(\"0\") a: int, b: string}", true),
    ("type t = {@as(\"\") a: int}", true),
    ("type t = {@as(\"a-b\") mutable a: int}", true),
    ("type t = {@as(`x`) a: int}", true),
    ("type t = {@as(\"\\u0061\") x: int, a: int}", false),
    ("type t = {@as(\"k\") a: missing, b: int, b: int}", false),
    ("type t = {@as(\"x\") @as(\"y\") a: missing}", false),
    (
        "type rec t = {@as(\"k\") a: u} and u = {@as(\"k\") a: t}",
        true,
    ),
    (
        "type t = {@as(\"b\") a: int}\nlet f = r => r.a\nlet g = {a: 1}",
        true,
    ),
    (
        "type t = {@as(\"0\") a: int, @as(\"1\") b: string}\n@typeOf(\"object\") type u = t",
        false,
    ),
    (
        "type t = {@as(\"0\") a: int, @as(\"1\") b: string}\n@notUndefined type u = t",
        true,
    ),
    (
        "type t = {@as(\"x\") a: int}\n@typeOf(\"object\") type u = t",
        true,
    ),
];

#[test]
fn renamed_fields_have_ocamls_answers() {
    let registry = ModuleRegistry::new();
    for &(text, accepted) in RENAMED {
        let says = taken(&registry, text);
        assert_eq!(says.is_ok(), accepted, "{text}: {says:?}");
    }
}

#[test]
fn generated_renamed_fields_are_todays() {
    const NAMES: [&str; 6] = ["a", "b", "c", "\\\"0", "\\\"1", "\\\"2"];
    const RUNTIME: [&str; 9] = ["a", "b", "c", "0", "1", "2", "", "01", "x-y"];
    let registry = ModuleRegistry::new();
    let (mut accepted, mut refused) = (0, 0);
    for seed in 0..10_000u64 {
        let rng = &mut Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        rng.below(2);
        let count = 1 + rng.below(3);
        // Half of them in the order of an array.
        let array = rng.below(2) == 0;
        let fields: Vec<String> = (0..count)
            .map(|at| {
                let name = match rng.below(8) {
                    0 => NAMES[rng.below(6) as usize],
                    _ => NAMES[at as usize],
                };
                let name = match name.strip_prefix("\\\"") {
                    Some(digit) => format!("\\\"{digit}\""),
                    None => name.to_string(),
                };
                let runtime = match array {
                    true if rng.below(8) != 0 => RUNTIME[3 + at as usize],
                    _ => RUNTIME[rng.below(9) as usize],
                };
                let renames = match rng.below(12) {
                    0 | 1 => String::new(),
                    2 => format!("@as(\"{runtime}\") @as(\"other\") "),
                    3 => format!("@as(\"{runtime}\") @as(3) "),
                    _ => format!("@as(\"{runtime}\") "),
                };
                let optional = if rng.below(4) == 0 { "?" } else { "" };
                format!("{renames}{name}{optional}: int")
            })
            .collect();
        let fields = fields.join(", ");
        let text = format!("type t = {{{fields}}}\n@notUndefined type u = t\n");
        match taken(&registry, &text) {
            Ok(()) => accepted += 1,
            Err(_) => refused += 1,
        }
    }
    println!("accepted {accepted}, refused {refused}");
    assert!(accepted > 2_000 && refused > 1_000);
}

/// `@unboxed`, `@tag` and `@as` of a constructor.
const REPRESENTED: &[(&str, Ocaml)] = &[
    ("@unboxed type t = int", At("1:10-21")),
    ("@unboxed type t", At("1:10-15")),
    ("@unboxed type t = {x: int}", Takes),
    ("@unboxed type t = {mutable x: int}", At("1:10-34")),
    ("@unboxed type t = {x: int, y: int}", At("1:10-34")),
    ("@unboxed type t = {x?: int}", Takes),
    ("@unboxed type t = {@as(\"0\") x: int}", Takes),
    ("@unboxed type t = A(int)", Takes),
    ("@unboxed type t = A(int, int)", At("1:19-29")),
    ("@unboxed type t = A(int, missing)", Refuses),
    ("@unboxed type t = A", Takes),
    ("@unboxed type t = A | B", Takes),
    ("@unboxed type t = A(int) | B(string) | C", Takes),
    ("@unboxed type t = A(int) | B(float)", At("1:26-35")),
    ("@unboxed type t = A(missing) | B(int, int)", Refuses),
    ("@unboxed type t<'a> = A('a)", Takes),
    ("@unboxed type t<'a> = A('a) | B", Takes),
    ("@unboxed type t<'a> = A('a) | B(int)", At("1:23-27")),
    (
        "@unboxed type t = A(array<int>) | B((int, int))",
        At("1:33-47"),
    ),
    (
        "@unboxed type t = A(int => int) | B(array<int>) | C(dict<int>) | D(bool) | E(bigint) | F(string)",
        Takes,
    ),
    (
        "type r = {a: int}\n@unboxed type t = A(r) | B(dict<int>)",
        At("2:24-37"),
    ),
    (
        "type r = {@as(\"0\") a: int}\n@unboxed type t = A(r) | B(array<int>)",
        At("2:24-38"),
    ),
    ("@unboxed type r = {a: int}\n@unboxed type t = A(r)", Takes),
    (
        "@unboxed type r = {a: int}\n@unboxed type t = A(r) | B(string)",
        At("2:19-22"),
    ),
    (
        "@unboxed type t = A(bool) | @as(true) B | @as(false) C",
        At("1:19-25"),
    ),
    ("@unboxed type t = A(bool) | @as(true) B", Takes),
    (
        "@unboxed type t = A(string) | @as(\"x\") B | @as(\"x\") C",
        At("1:42-53"),
    ),
    ("type t = | @as(\"x\") B | @as(\"x\") C", At("1:23-34")),
    ("type t = | @as(\"C\") B | C", At("1:23-25")),
    (
        "type t = | @as(\"x\") B(int) | @as(\"x\") C(int)",
        At("1:28-44"),
    ),
    ("type t = | @as(\"x\") B(int) | @as(\"x\") C", Takes),
    ("type t = | @as(1) B | @as(1.0) C", At("1:21-32")),
    ("type t = | @as(1) B | @as(1) C", At("1:21-30")),
    ("type t = | @as(1.5) B | @as(1.50) C", At("1:23-35")),
    ("type t = | @as(1n) B | @as(1n) C | @as(1) D", At("1:22-32")),
    ("type t = | @as(null) B | @as(null) C", At("1:24-36")),
    (
        "type t = | @as(undefined) B | @as(null) C | @as(true) D | @as(false) E",
        Takes,
    ),
    (
        "type t = | @as(undefined) B | @as(undefined) C",
        At("1:29-46"),
    ),
    ("type t = | @as([1]) B", At("1:12-14")),
    ("type t = | @as B", At("1:12-14")),
    ("type t = | @as(\"a\") @as(\"b\") B", At("1:21-23")),
    ("type t = | @as(\"a\") @as([1]) B", At("1:21-23")),
    ("type t = | @as(99999999999999999999) B", At("1:12-14")),
    ("type t = | @as(3000000000) B", Takes),
    ("type t = | @unboxed A(int) | B", At("1:12-19")),
    ("type t = | @unboxed A", At("1:12-19")),
    ("type t = | @foo @unboxed A(missing) | A", Refuses),
    ("type t = | @unboxed A(missing) | A", Refuses),
    ("@tag(\"k\") type t = A(int) | B", Takes),
    ("@tag type t = A(int)", At("1:1-4")),
    ("@tag(1) type t = A(int)", At("1:1-4")),
    ("@tag(\"a\") @tag(\"b\") type t = A(int)", At("1:11-14")),
    ("@tag(\"a\") type t = | @tag(\"b\") A(int)", At("1:22-25")),
    ("type t = | @tag(\"b\") A(int) | @tag(\"c\") B(int)", Takes),
    ("type t = | @tag A(int)", At("1:12-15")),
    ("@tag(\"a\") type t = | @tag B | C", At("1:22-25")),
    ("@tag(1) type t = {x: int}", Takes),
    ("@tag(\"a\") type t", Takes),
    ("@unboxed @tag(\"a\") type t = A(int) | B(string)", Takes),
    (
        "@tag(\"k\") type t = | @as(\"a\") A(int) | @as(1) B(int)",
        Takes,
    ),
    ("@unboxed type rec t = A(t)", Takes),
    ("@unboxed type rec t = A(t) | B", Takes),
    ("@unboxed type rec t = A(array<t>) | B(string)", Takes),
    ("@unboxed type rec t = {x: t}", Takes),
    ("@unboxed type rec t = A(u) and u = {x: t}", Takes),
    (
        "@unboxed type rec t = A(u) | B(string) and u = array<t>",
        Takes,
    ),
    ("@unboxed type rec t = A(u) and u = t", Takes),
    ("@unboxed type t = A(unit) | B(int)", At("1:19-25")),
    ("@unboxed type t = A(unit)", Takes),
    (
        "@typeOf(\"boolean\") type b\n@unboxed type t = A(b) | @as(true) B",
        Takes,
    ),
    (
        "@instanceOf(\"X\") type x\n@instanceOf(\"X\") type y\n@unboxed type t = A(x) | B(y)",
        At("3:24-29"),
    ),
    (
        "@instanceOf(\"X\") type x\n@instanceOf(\"Y\") type y\n@unboxed type t = A(x) | B(y) | C(promise<int>)",
        Takes,
    ),
    ("@instanceOf(\"X\") type rec x and t2 = | @as(1) Q", Takes),
    ("@unboxed @immediate type t = A(int)", Takes),
    ("@unboxed @immediate type t = A(string)", Refuses),
    ("@unboxed @immediate type t = {x: int}", Takes),
    ("type e = A | B\n@unboxed @immediate type t = {x: e}", Takes),
    (
        "type e = A | B\n@unboxed type t = {x: e}\n@immediate type u = t",
        Takes,
    ),
    (
        "type e = A | B\n@unboxed type t<'a> = {x: 'a}\n@immediate type u = t<e>",
        Refuses,
    ),
    (
        "type e = A | B\n@unboxed type t<'a> = {x: 'a}\n@unboxed @immediate type u = {y: t<e>}",
        Takes,
    ),
    ("@unboxed @immediate type t = {x: [#a | #b]}", Takes),
    ("@unboxed @immediate type t = A([#a | #b])", Takes),
    ("@unboxed @immediate type t = {x: [#a | #b(int)]}", Refuses),
    (
        "@unboxed @immediate type t<'r> = {x: [> #a] as 'r}",
        Refuses,
    ),
    (
        "@unboxed @immediate type rec t = {x: u} and u = [#a | #b]",
        Takes,
    ),
    (
        "@unboxed type t = {x: [#a | #b]}\n@immediate type u = t",
        Takes,
    ),
    ("@unboxed @immediate type t = {x: {\"a\": int}}", Refuses),
    ("@unboxed type t = A({\"a\": int}) | B(string)", Takes),
    (
        "@unboxed type t = A({\"a\": int}) | B({\"b\": int})",
        At("1:33-47"),
    ),
    ("@unboxed type t = A([#a]) | B", Takes),
    ("@notUndefined type t = [#a | #b]", Takes),
    ("@notUndefined type t = {\"a\": int}", Takes),
    ("@unboxed @immediate type rec t = {x: t}", Refuses),
    (
        "@immediate type a\n@unboxed @immediate type rec t = {x: u} and u = v and v = a",
        Takes,
    ),
    ("@unboxed type t = A(int)\n@notUndefined type u = t", Takes),
    (
        "@unboxed type t = A(unit)\n@notUndefined type u = t",
        At("2:15-24"),
    ),
    (
        "@unboxed type t<'a> = A('a)\n@notUndefined type u = t<int>",
        Takes,
    ),
    (
        "@unboxed type t<'a> = A('a)\n@notUndefined type u = t<option<int>>",
        At("2:15-37"),
    ),
    (
        "@unboxed type t<'a> = A('a) | B\n@notUndefined type u = t<int>",
        At("2:15-29"),
    ),
    (
        "@unboxed type t = A(string) | B(int)\n@notUndefined type u = t",
        Takes,
    ),
    (
        "@unboxed type t = A(string) | @as(undefined) B\n@notUndefined type u = t",
        At("2:15-24"),
    ),
    (
        "type t = | @as(undefined) B | C\n@notUndefined type u = t",
        At("2:15-24"),
    ),
    (
        "type t = | @as(undefined) B(int) | C\n@notUndefined type u = t",
        At("2:15-24"),
    ),
    (
        "@unboxed type rec t = A(array<t>) | B(u) and u = t\n@notUndefined type v = t",
        At("1:35-40"),
    ),
    (
        "@unboxed type rec t = A(u) and u = {x: t}\n@notUndefined type v = t",
        Takes,
    ),
    (
        "@unboxed type rec t = A(t)\n@notUndefined type v = t",
        Takes,
    ),
    (
        "@unboxed type rec t = A(t) | B\n@notUndefined type v = t",
        Takes,
    ),
    (
        "@unboxed type rec t = {x: t}\n@notUndefined type v = t",
        Takes,
    ),
    (
        "@typeOf(\"string\") type s\n@unboxed type t = A(s)\n@typeOf(\"string\") type v = t",
        At("3:19-28"),
    ),
    (
        "@unboxed type t = A(string)\n@typeOf(\"string\") type v = t",
        At("2:19-28"),
    ),
    (
        "@unboxed type t = {x: string}\n@typeOf(\"object\") type v = t",
        At("2:19-28"),
    ),
    (
        "@unboxed type t = {x: string}\n@notUndefined type rec v = t and w = missing",
        Refuses,
    ),
    (
        "@unboxed type rec a = A(int, int) and b = a and c<'a> = array<c<array<'a>>>",
        Refuses,
    ),
    ("@unboxed type t = A(int, int)\ntype u = t", At("1:19-29")),
    (
        "@typeOf(\"string\") @unboxed type t = A(int)",
        At("1:28-42"),
    ),
    ("@unboxed @tag type t = A(int, int)", At("1:10-13")),
    (
        "@unboxed type rec t = A(int) | B(int) and u = | @tag A(int)",
        At("1:30-37"),
    ),
    ("@unboxed type rec t = {mutable x: missing}", At("1:10-42")),
    (
        "@unboxed type t<'a> = {mutable x: int} constraint 'a = missing",
        Refuses,
    ),
    (
        "@unboxed type t<'a> = {mutable x: int} constraint 'a = int",
        At("1:10-58"),
    ),
    (
        "@unboxed type t = A(int, int) constraint 'a = int",
        At("1:19-29"),
    ),
    (
        "@unboxed type rec t = A(int, int) and u = array<'z>",
        Refuses,
    ),
];

/// The same around a type of [`DEP`].
const AROUND_ANOTHER: &[(&str, Ocaml)] = &[
    ("@unboxed type t = A(Dep.boxed) | B", Takes),
    ("@unboxed type t = A(Dep.untagged) | B(int)", At("1:19-33")),
    ("@unboxed type t = A(Dep.untagged)", Takes),
    ("@unboxed type t = A(Dep.around<string>) | B", Takes),
    ("@unboxed @immediate type t = {x: Dep.boxed}", Takes),
    (
        "@unboxed @immediate type t = {x: Dep.around<string>}",
        Refuses,
    ),
    ("@unboxed @immediate type t = {x: Dep.around<int>}", Takes),
    (
        "@unboxed type t = A(Dep.x) | B(Dep.y) | C(Dep.s) | D(Dep.array_)",
        Takes,
    ),
    ("@unboxed type t = A(Dep.x) | B(Dep.alias)", At("1:28-41")),
];

/// Where constructors state their results. (R6c, R6e)
const STATED_RESULTS: &[(&str, Ocaml)] = &[
    ("@unboxed type rec t<_> = R(int): t<int>", Takes),
    (
        "@unboxed type rec t<_> = R(int): t<int>\nlet a = R(1)\nlet b: t<int> = a",
        Takes,
    ),
    (
        "@unboxed @immediate type rec t<_> = R(int): t<string>",
        Takes,
    ),
    (
        "@unboxed @immediate type rec t<_> = R(string): t<int>",
        Refuses,
    ),
    (
        "@unboxed type rec t<'a> = R('a): t<'a>\n@immediate type u = t<int>",
        Refuses,
    ),
    (
        "@unboxed type rec t<'a> = R('a)\n@immediate type u = t<int>",
        Refuses,
    ),
    ("@unboxed type rec e = R('a): e", Takes),
    ("@unboxed type rec e = R('a, 'b): e", At("1:23-34")),
    ("@unboxed type rec e = R: e", Takes),
    (
        "@unboxed type rec t<_> = I(int): t<int> | S(string): t<string>\nlet a = I(1)\nlet b = S(\"\")",
        Takes,
    ),
    (
        "@unboxed type rec t<_> = I(int): t<int> | J(float): t<float>",
        At("1:41-60"),
    ),
    ("@unboxed type rec t<'a> = I('a): t<'a> | N: t<int>", Takes),
    (
        "@unboxed type rec t<_> = I(int): t<int> | @as(null) N: t<string>\nlet a = N",
        Takes,
    ),
    (
        "@tag(\"k\") type rec t<_> = I(int): t<int> | S(string): t<string>\nlet a = I(1)\nlet b = S(\"\")",
        Takes,
    ),
    (
        "type rec t<_> = | @as(1) A: t<int> | @as(\"b\") B(int): t<string>\nlet a = A\nlet b = B(2)",
        Takes,
    ),
    (
        "type rec t<_> = | @as(1) A: t<int> | @as(1) B: t<string>",
        At("1:36-56"),
    ),
    ("@tag(\"k\") type t<_> = I(int): t<int>", Refuses),
    ("@unboxed type rec t<_> = R(int): array<int>", Refuses),
    (
        "@notUndefined type rec t<_> = I(int): t<int> | S(string): t<string>",
        At("1:15-67"),
    ),
    (
        "@unboxed @notUndefined type rec t<_> = R(int): t<string>",
        At("1:24-56"),
    ),
    (
        "@unboxed type rec t<_> = R(option<int>): t<string>\n@notUndefined type u = t<string>",
        At("2:15-32"),
    ),
    (
        "@unboxed type rec t<_> = R(int): t<string>\n@notUndefined type u = t<string>\n@immediate type v = t<int>",
        Takes,
    ),
    (
        "@unboxed type rec t<'a> = R(array<'b>): t<'b>\n@notUndefined type u = t<int>",
        Takes,
    ),
    ("@unboxed type rec t = R('a): t | N", Takes),
    (
        "@unboxed type rec t = R('a): t\n@notUndefined type u = t",
        At("2:15-24"),
    ),
];

#[test]
fn representations_have_ocamls_answers() {
    ocamls_answers(REPRESENTED, &ModuleRegistry::new(), &mut NewSide::new());
    ocamls_answers(STATED_RESULTS, &ModuleRegistry::new(), &mut NewSide::new());
    let registry = with_dep();
    for (text, ocaml) in AROUND_ANOTHER {
        let today = taken(&registry, text);
        match ocaml {
            Takes => assert_eq!(today, Ok(()), "{text}"),
            Refuses | At(_) => assert!(today.is_err(), "{text}"),
        }
    }
}

/// The argument of an unboxed constructor or record is the value, so in a
/// `let rec` its uses are not guarded (compiler/ml/rec_check.ml:282-301).
#[test]
fn the_argument_of_an_unboxed_value_is_not_guarded() {
    const KNOT: &str = "type rec t = {next: u}\n";
    let own = [
        (
            "@unboxed and u = U(t)",
            "x = U(y) and y = {next: x}",
            Some("3:13-16"),
        ),
        (
            "@unboxed and u = {t: t}",
            "x = {t: y} and y = {next: x}",
            Some("3:13-18"),
        ),
        ("and u = U(t)", "x = U(y) and y = {next: x}", None),
        ("and u = {t: t}", "x = {t: y} and y = {next: x}", None),
        (
            "@unboxed and u = U(t) | N",
            "x = U(y) and y = {next: x}",
            None,
        ),
        ("@unboxed and u = U(t)", "y = {next: U(y)}", None),
        ("@unboxed and u = {t: t}", "y = {next: {t: y}}", None),
        (
            "@unboxed and u = {f: int => t}",
            "x = {f: _ => y} and y = {next: x}",
            None,
        ),
    ]
    .map(|(ty, values, at)| (format!("{KNOT}{ty}\nlet rec {values}"), at));
    let of_dep = [
        (
            "Dep.around",
            "x = Dep.Around(y) and y = {next: x}",
            Some("2:13-25"),
        ),
        (
            "Dep.held",
            "x = {Dep.held: y} and y = {next: x}",
            Some("2:13-25"),
        ),
        ("Dep.listed", "x = Dep.Listed([y]) and y = {next: x}", None),
        ("Dep.around", "y = {next: Dep.Around(y)}", None),
    ]
    .map(|(ty, values, at)| {
        (
            format!("type rec t = {{next: {ty}<t>}}\nlet rec {values}"),
            at,
        )
    });
    let registry = with_dep();
    for (text, at) in own.iter().chain(&of_dep) {
        // Both checkers, and neither declines.
        let today = taken(&registry, text);
        match at {
            None => assert_eq!(today, Ok(()), "{text}"),
            Some(at) => {
                let today = today.expect_err(text);
                assert!(today.contains(&format!("Case.res:{at}")), "{text}: {today}");
                assert!(
                    today.contains("right-hand side of `let rec`"),
                    "{text}: {today}"
                );
            }
        }
    }
}

/// What a type of a module of the unit states is asked as one of the unit itself.
#[test]
fn a_type_in_a_module_states_its_values() {
    super::structure_tests::judged(
        &[
            (
                "module M = {@unboxed type t = A(int)}\n@immediate type u = M.t",
                true,
            ),
            (
                "module M = {@unboxed type t = A(string)}\n@immediate type u = M.t",
                false,
            ),
            (
                "module M = {type t = | @as(undefined) A(int) | B(int)}\n@notUndefined type u = M.t",
                false,
            ),
            (
                "module M = {@instanceOf(\"X\") type x}\n@unboxed type t = A(M.x) | B(string)",
                true,
            ),
            ("module M = {@unboxed type t = A(int) | B(float)}", false),
            (
                "module M = {type e = A | B}\n@unboxed @immediate type t = {x: M.e}",
                true,
            ),
            (
                "type e = A | B\nmodule M = {@unboxed @immediate type t = {x: e}}\n@unboxed @immediate type u = {y: M.t}",
                true,
            ),
            (
                "module M = {@unboxed type u<'a> = U('a)}\nopen M\ntype rec t = {next: u<t>}\nlet rec x = U(y) and y = {next: x}",
                false,
            ),
            (
                "module M = {type r = {@as(\"b\") a: int}}\nlet f = (x: M.r) => x.a",
                true,
            ),
            (
                "module M = {module I = {@unboxed type t = S(string) | N(int)}}\nlet f = (x: M.I.t) => switch x {| S(_) => 1 | N(_) => 2}",
                true,
            ),
            (
                "let f = () => {module M = {@unboxed @immediate type t = A(int)}\n let g = (x: M.t) => switch x {| A(y) => y}\n g(M.A(1))}",
                true,
            ),
        ],
        "",
    );
}

/// Up to four types, most of them a variant with `@as`, `@tag` or `@unboxed`, or
/// a record of one field; some around one of the others.
fn represented_unit(seed: u64) -> String {
    const PAYLOADS: [&str; 14] = [
        "int",
        "float",
        "string",
        "bool",
        "bigint",
        "unit",
        "array<int>",
        "(int, int)",
        "int => int",
        "dict<int>",
        "promise<int>",
        "option<int>",
        "x",
        "b",
    ];
    const TAGS: [&str; 16] = [
        "\"a\"",
        "\"b\"",
        "\"C0\"",
        "1",
        "1.0",
        "2",
        "1.5",
        "1n",
        "2n",
        "true",
        "false",
        "null",
        "undefined",
        "[1]",
        "\"\"",
        "-0",
    ];
    let rng = &mut Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    rng.below(2);
    let mut text = String::from("@instanceOf(\"X\") type x\n@typeOf(\"boolean\") type b\n");
    let count = 1 + rng.below(4);
    let recursive = rng.below(2) == 0;
    for at in 0..count {
        let payload = |rng: &mut Rng| match rng.below(4) {
            0 if recursive => format!("t{}", rng.below(count)),
            0 if at > 0 => format!("t{}", rng.below(at)),
            _ => PAYLOADS[rng.below(14) as usize].to_string(),
        };
        let shape = rng.below(8);
        let unboxed = rng.below(5) < if shape == 0 { 2 } else { 3 };
        text += if unboxed { "@unboxed " } else { "" };
        text += match rng.below(24) {
            0 => "@tag(\"k\") @tag(\"l\") ",
            1..5 => "@tag(\"k\") ",
            5 => "@immediate ",
            _ => "",
        };
        text += match (at, recursive) {
            (0, true) => "type rec ",
            (_, true) => "and ",
            (_, false) => "type ",
        };
        text += &match shape {
            0 => format!("t{at} = {}\n", payload(rng)).replace("@", ""),
            1 => {
                let mutable = if rng.below(8) == 0 { "mutable " } else { "" };
                let name = if rng.below(4) == 0 { "@as(\"0\") " } else { "" };
                let more = if rng.below(8) == 0 { ", g: int" } else { "" };
                format!("t{at} = {{{mutable}{name}f{at}: {}{more}}}\n", payload(rng))
                    .replace("mutable @as(\"0\")", "@as(\"0\") mutable")
            }
            _ => {
                let mut cases = String::new();
                for case in 0..1 + rng.below(4) {
                    cases += " | ";
                    if rng.below(3) == 0 {
                        cases += &format!("@as({}) ", TAGS[rng.below(16) as usize]);
                    }
                    cases += match rng.below(40) {
                        0 => "@as(\"z\") ",
                        1 => "@unboxed ",
                        2 => "@tag(\"m\") ",
                        _ => "",
                    };
                    cases += &format!("C{case}");
                    match rng.below(12) {
                        0..5 => {}
                        5 => cases += &format!("({}, {})", payload(rng), payload(rng)),
                        _ => cases += &format!("({})", payload(rng)),
                    }
                }
                format!("t{at} ={cases}\n")
            }
        };
    }
    for at in 0..count {
        if rng.below(2) == 0 {
            let state = [
                "@notUndefined",
                "@notUndefined",
                "@typeOf(\"object\")",
                "@immediate",
            ];
            text += &format!("{} type u{at} = t{at}\n", state[rng.below(4) as usize]);
        }
    }
    text
}

#[test]
fn generated_representations_are_todays() {
    let registry = ModuleRegistry::new();
    let mut side = NewSide::new();
    let (mut accepted, mut refused, mut of_annotation) = (0, 0, 0);
    for seed in 0..40_000 {
        let text = represented_unit(seed);
        match asked(&registry, &text) {
            (_, Ok(())) => accepted += 1,
            (false, Err(_)) => {}
            (true, Err(today)) => {
                refused += 1;
                if let Some((place, message)) = annotation_error(&mut side, &text) {
                    of_annotation += 1;
                    let today = words(&today);
                    assert!(today.contains(&words(&message)), "{text}{message}\n{today}");
                    let place = format!("Case.res:{place}");
                    assert!(today.contains(&place), "{text}{today}");
                }
            }
        }
    }
    println!("accepted {accepted}, refused {refused}, for an annotation {of_annotation}");
    assert!(accepted > 4_000 && of_annotation > 10_000);
}

/// `n` constructors of a layout; `n` unboxed types, each around the next, of which
/// every one is followed 100 at most; and `n` untagged ones of which the first is
/// asked whether it holds `undefined`, by `n` annotations.
#[test]
fn representations_are_linear() {
    let mut side = NewSide::new();
    let mut count = |text: &str| {
        let (arena, structure) = parsed(text);
        let unit = unit_of(&arena, &structure);
        steps::scope(|| {
            let checked = side.worker.check_unit(&unit, &mut side.units);
            let published = checked.expect("accepted").publish(&unit, None);
            drop(published.expect("published"));
        })
    };
    let cases = |n: usize| -> String {
        let cases = (0..n).map(|at| format!(" | @as({at}) C{at}"));
        format!("@tag(\"k\") type t = {}", cases.collect::<String>())
    };
    let classes = |n: usize| -> String {
        let types = (0..n).map(|at| format!("@instanceOf(\"X{at}\") type x{at}\n"));
        let cases = (0..n).map(|at| format!(" | C{at}(x{at})"));
        let (types, cases) = (types.collect::<String>(), cases.collect::<String>());
        format!("{types}@unboxed type t = {cases}")
    };
    let group = |n: usize, one: &dyn Fn(usize) -> String, last: &str| -> String {
        let types = (0..n).map(|at| match at {
            0 => format!("@unboxed type rec t0 = {}\n", one(1)),
            _ if at == n - 1 => format!("and t{at} = {last}\n"),
            _ => format!("@unboxed and t{at} = {}\n", one(at + 1)),
        });
        types.collect()
    };
    let around = |n: usize| group(n, &|next| format!("{{f{next}: t{next}}}"), "int");
    let untagged = |n: usize| -> String {
        let types = group(n, &|next| format!("A{next}(t{next}) | B{next}"), "int");
        let asked = (0..n).map(|at| format!("@notUndefined type u{at} = t{at}\n"));
        types + &asked.collect::<String>()
    };
    for (what, most, make) in [
        ("cases", 40, &cases as &dyn Fn(usize) -> String),
        ("classes", 80, &classes),
        // 12 of them the end of the unit: two types and two constructors, each
        // marked, asked, and asked for a name in JavaScript; 1 the item.
        ("untagged around untagged", 113 + 13, &untagged),
        ("unboxed around unboxed", 3_000, &around),
    ] {
        let (small, large) = (count(&make(1_000)), count(&make(10_000)));
        println!("{what}: {small} {large}");
        assert!(large <= 11 * small, "{what}: {small} {large}");
        // And a few of the unit itself.
        assert!(small <= most * 1_000 + 10, "{what}: {small}");
    }
}
