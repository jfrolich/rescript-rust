//! Tests of slice R6e (CHECKER_REWRITE 10.25): externals. A unit goes the way of
//! an ordinary compile, through the frontend, which resolves its externals. Under
//! `both` the driver compares what the two checkers publish, whole.

use super::decl_oracle::{NewSide, Rng};
use super::scope::WarningKind;
use super::segment::PrimitiveKindRow;
use super::unit::{Items, Opens, Unit};
use super::warnings::UNSET;
use super::{Declined, Stop, steps};
use crate::binary_ast::ppx;
use crate::cmi::persistent_env::ModuleRegistry;
use crate::driver::checker_probe::last;
use crate::driver::{CheckerChoice, CompilerOptions, compile_source_in_process};
use crate::parse_arena::{LocIdx, ParseArena};
use crate::parser::ast::{SignatureItem, StructureItem};
use crate::parser::{Parser, module};
use std::collections::BTreeMap;

/// A unit as the driver gives it to the checkers.
enum File {
    Implementation(Vec<StructureItem>),
    Interface(Vec<SignatureItem>),
}

fn resolved(text: &str, interface: bool) -> (ParseArena, File) {
    let mut parser = Parser::new("Case.res", text);
    if interface {
        let items = module::parse_signature(&mut parser);
        assert!(!parser.has_errors(), "{text}");
        let mut arena = parser.into_arena();
        let items = ppx::rewrite_signature(&items, &mut arena, true).expect(text);
        (arena, File::Interface(items))
    } else {
        let items = module::parse_structure(&mut parser);
        assert!(!parser.has_errors(), "{text}");
        let mut arena = parser.into_arena();
        let items = ppx::rewrite_structure(&items, &mut arena, true).expect(text);
        (arena, File::Implementation(items))
    }
}

impl File {
    fn unit<'a>(&'a self, arena: &'a ParseArena) -> Unit<'a> {
        Unit {
            name: "Case",
            arena,
            items: match self {
                File::Implementation(items) => Items::from(items),
                File::Interface(items) => Items::from(items),
            },
            has_interface: false,
            keep_locations: true,
            transparent_modules: false,
            warnings: &UNSET,
            opens: Opens {
                nopervasives: true,
                modules: &[],
            },
        }
    }
}

/// What a compile under `both` says of a unit.
#[derive(Debug)]
pub(super) enum Says {
    /// Both accept it: today's warnings.
    Accepted(String),
    /// Both refuse it: today's error.
    Refused(String),
    /// The frontend refuses it, and no checker is asked.
    Frontend,
    Declined(Declined),
}

pub(super) fn compiled(registry: &ModuleRegistry, text: &str) -> Says {
    let options = CompilerOptions {
        checker: CheckerChoice::Both,
        check_only: true,
        nopervasives: true,
        warning_specs: vec!["-a+101".to_string()],
        warning_error_specs: vec!["-a".to_string()],
        ..Default::default()
    };
    let _ = last();
    let compiled =
        compile_source_in_process(text, "Case.res", "Case", &options, registry, false, None);
    let compiled = compiled
        .map(|compiled| compiled.warnings)
        .map_err(|error| error.to_string());
    match (last(), compiled) {
        (Some(Ok(Err(Stop::Declined(reason)))), _) => Says::Declined(reason),
        (Some(Ok(Ok(()))), Ok(warnings)) => Says::Accepted(warnings),
        (Some(Ok(Err(Stop::Error))), Err(error)) => Says::Refused(error),
        (None, Err(_)) => Says::Frontend,
        (new, old) => panic!("{text}\nnew: {new:?}\ntoday: {old:?}"),
    }
}

/// `line:column` of each warning of an external, in order, by the new checker,
/// which reports each with a text of `todays`.
fn places(side: &mut NewSide, text: &str, todays: &str) -> Vec<String> {
    let (arena, file) = resolved(text, false);
    let unit = file.unit(&arena);
    let checked = side.worker.check_unit(&unit, &mut side.units);
    let checked = checked.expect(text);
    for report in checked.report(&unit).expect(text) {
        let message = report.warning.message();
        let first = message.lines().next().expect("a text");
        assert!(todays.contains(first.trim()), "{text}\n{first}\n{todays}");
    }
    let rows = checked.scopes.warnings.iter();
    rows.filter(|row| row.kind == WarningKind::External)
        .map(|row| {
            let said = &checked.w.external[row.a as usize];
            assert_eq!(said.loc.0, row.loc);
            let start = arena.to_location(LocIdx(row.loc)).loc_start;
            format!("{}:{}", start.line, start.cnum - start.bol + 1)
        })
        .collect()
}

/// The same of today's text: a warning's place is a line of its own.
fn todays_places(warnings: &str) -> Vec<String> {
    warnings
        .lines()
        .filter_map(|line| line.trim().strip_prefix("Case.res:"))
        .map(|place| place.split('-').next().expect("a place").to_string())
        .collect()
}

/// Warning 103 of a redundant `@string`, which the frontend finds, where OCaml
/// has it. Its argument is a polymorphic variant.
#[test]
fn a_warning_of_the_frontend_is_kept() {
    for (text, column) in [
        (
            "@val external a: (@foo int, @string [#a | #b]) => int = \"a\"",
            37,
        ),
        (
            "@val external a: (@string [#a | #b], @foo int) => int = \"a\"",
            27,
        ),
    ] {
        let mut side = NewSide::new();
        let (arena, file) = resolved(text, false);
        let walked = side.worker.walk(&file.unit(&arena), &mut side.units);
        assert!(walked.is_ok(), "{walked:?}");
        let rows = side.worker.scopes.warnings.iter();
        let columns: Vec<_> = rows
            .filter(|row| row.kind == WarningKind::External)
            .map(|row| {
                let start = arena.to_location(LocIdx(row.loc)).loc_start;
                (
                    side.worker.w.external[row.a as usize].warning.number(),
                    start.cnum - start.bol + 1,
                )
            })
            .collect();
        assert_eq!(columns, [(103, column)], "{text}");
        side.worker.reset();
    }
}

/// Programs put to the OCaml compiler, and whether it takes them.
const PROGRAMS: &[(&str, bool)] = &[
    ("@val external a: int => int = \"a\"", true),
    ("external a: int = \"\"", false),
    ("@val external a: int = \"a\"", true),
    // An arity through an abbreviation, and a type that is no function.
    (
        "type f = (int, int) => int\n@val external a: f = \"a\"",
        true,
    ),
    (
        "type f<'a> = 'a => 'a\n@val external a: f<int> = \"a\"",
        true,
    ),
    ("@val external a: 'a = \"a\"", true),
    (
        "@inline let a = 3\n@inline let b = \"x\"\n@inline let c = 1.5\n@inline let d = 12n\n@inline let e = true",
        true,
    ),
    ("external a: int = \"?a\"", false),
    ("external a: int => int = \"#rescript-inline\"", false),
    // The name before the attributes, whatever these say.
    ("@send external a: int => int = \"#rescript-inline\"", false),
    ("@module external a: int = \"#rescript-inline\"", false),
    ("@get @set external a: int = \"#rescript-inline\"", false),
    // `@taggedTemplate` makes no external of an intrinsic; it is refused on one
    // (compiler/frontend/ast_attributes.ml:36).
    (
        "@taggedTemplate external a: int => option<int> = \"%identity\"",
        true,
    ),
    ("@taggedTemplate external a: int => int = \"a\"", false),
    // `@gentype.import` does, in both spellings.
    (
        "@gentype.import(\"./x\") external a: int => int = \"%identity\"",
        false,
    ),
    (
        "@genType.import(\"./x\") external a: int => int = \"%identity\"",
        false,
    ),
    // An attribute that no external may have.
    (
        "@val @ocaml.deprecated(\"d\") external a: int => int = \"a\"",
        false,
    ),
    // The rule of `%raise` is by the name, also with an attribute
    // (compiler/ml/typecore.ml:2020): what it gives is generalized.
    (
        "@get external a: 'a => array<'b> = \"%raise\"\nlet r = a(1)\nlet b: array<int> = r\nlet c: array<string> = r",
        true,
    ),
    (
        "@get external a: 'a => array<'b> = \"a\"\nlet r = a(1)\nlet b: array<int> = r\nlet c: array<string> = r",
        false,
    ),
    // The name before the type.
    ("@val external a: int => int = \"1x\"", false),
    (
        "@module(\"./x\") external a: int => int = \"%ignore\"",
        false,
    ),
    ("@send external a: int = \"a\"", false),
    (
        "@val external a: (@ignore @string int) => int = \"a\"",
        false,
    ),
    ("@val external a: (@unwrap int) => int = \"a\"", false),
    // Nothing is unused of these.
    (
        "@val @deprecated(\"no\") external a: int => int = \"a\"",
        true,
    ),
    ("@val external a: (~a: int=?, int) => int = \"a\"", true),
    (
        "@module(\"./x.js\") external a: int => int = \"a\"\n@module(\"./x.js\") external b: int = \"b\"",
        true,
    ),
    // A value of its unit: two of one JavaScript name clash.
    (
        "@module(\"./x.js\") external a: int => int = \"a\"\n@module(\"./x.js\") external a: int => int = \"b\"",
        true,
    ),
];

#[test]
fn externals_have_the_verdict_of_ocaml() {
    let registry = ModuleRegistry::new();
    for &(text, accepted) in PROGRAMS {
        let says = compiled(&registry, text);
        match says {
            Says::Accepted(_) if accepted => {}
            Says::Refused(_) if !accepted => {}
            _ => panic!("{text}: {says:?}"),
        }
    }
}

/// A deprecated external warns where it is used, also one with a relative path,
/// which is a value to the items after it.
#[test]
fn a_deprecated_external_warns_at_its_uses() {
    for path in ["m", "./m"] {
        let text = format!(
            "@deprecated(\"gone\") @module(\"{path}\") external a: int => int = \"a\"\nlet b = a(1)"
        );
        let mut side = NewSide::new();
        let (arena, file) = resolved(&text, false);
        let unit = file.unit(&arena);
        let checked = side.worker.check_unit(&unit, &mut side.units).expect(&text);
        let reports = checked.report(&unit).expect(&text);
        let said: Vec<_> = reports
            .iter()
            .map(|report| {
                let line = arena.to_location(LocIdx(report.loc)).loc_start.line;
                (line, report.warning.number(), report.warning.message())
            })
            .collect();
        let [(2, 3, message)] = &said[..] else {
            panic!("{text}: {said:?}");
        };
        assert!(message.contains("gone"), "{message}");
    }
}

/// An external that a later value of its name replaces is unused, but not one with
/// a relative path: the inclusion that makes a value of it uses it
/// (compiler/ml/includemod.ml:61).
#[test]
fn a_relative_external_is_never_unused() {
    for (path, unused) in [("m", 1), ("./m", 0)] {
        let text = format!("@module(\"{path}\") external a: int => int = \"a\"\nlet a = 1");
        let mut side = NewSide::new();
        let (arena, file) = resolved(&text, false);
        let unit = file.unit(&arena);
        let checked = side.worker.check_unit(&unit, &mut side.units);
        let reports = checked.expect(&text).report(&unit).expect(&text);
        let numbers: Vec<_> = reports.iter().map(|row| row.warning.number()).collect();
        assert_eq!(numbers, vec![32; unused], "{text}");
    }
}

/// A unit's published values by name, with the kind of the primitive.
fn kinds(text: &str, interface: bool) -> Vec<(String, Option<PrimitiveKindRow>, i32)> {
    let mut side = NewSide::new();
    let (arena, file) = resolved(text, interface);
    let unit = file.unit(&arena);
    let mut checked = side.worker.check_unit(&unit, &mut side.units).expect(text);
    let segment = checked.publish(&unit, None).expect(text);
    let rows = &segment.signature;
    let values = rows.values.iter().zip(rows.ordered_items.iter());
    values
        .map(|(value, item)| {
            let name = segment
                .text(rows.identifiers[item.ident as usize].name)
                .to_string();
            match rows.primitives.get(value.primitive as usize) {
                Some(primitive) => (name, Some(primitive.kind), primitive.arity),
                None => (name, None, 0),
            }
        })
        .collect()
}

/// Decision 182: with a relative path it is a value to others, in an
/// implementation and in an interface, whatever its arity.
#[test]
fn an_external_with_a_relative_path_is_a_value() {
    let text = "@module(\"./x\") external a: int => int = \"a\"\n\
                @module(\"x\") external b: (int, int) => int = \"b\"\n\
                external c: int => int = \"%raw\"\n\
                @module external d: int => int = \"../d\"\n\
                @module(\"./x\") @new external e: int => int = \"e\"\n\
                @send external f: int => int = \"./f\"\n";
    for interface in [false, true] {
        let kinds = kinds(text, interface);
        let external: Vec<(&str, bool, i32)> = kinds
            .iter()
            .map(|(name, kind, arity)| (name.as_str(), kind.is_some(), *arity))
            .collect();
        assert_eq!(
            external,
            [
                ("a", false, 0),
                ("b", true, 2),
                ("c", true, 1),
                ("d", false, 0),
                ("e", false, 0),
                ("f", true, 1)
            ],
            "{interface}"
        );
        assert!(matches!(kinds[1].1, Some(PrimitiveKindRow::External(_))));
        assert_eq!(kinds[2].1, Some(PrimitiveKindRow::Intrinsic));
    }
}

const ATTRIBUTES: &[&str] = &[
    "@val",
    "@module",
    "@module(\"m\")",
    "@module(\"./m\")",
    "@module({from: \"m\", with: {type_: \"json\"}})",
    "@scope(\"s\")",
    "@scope((\"s\", \"t\"))",
    "@send",
    "@get",
    "@set",
    "@new",
    "@get_index",
    "@set_index",
    "@variadic",
    "@return(nullable)",
    "@return(identity)",
    "@return(null_to_opt)",
    "@obj",
    "@taggedTemplate",
    "@deprecated(\"d\")",
    "@as(\"x\")",
    "@unwrap",
    "@string",
    "@int",
    "@ignore",
    "@foo",
    "@uncurry",
    "@this",
    "@optional",
    "@unboxed",
];
const NAMES: &[&str] = &[
    "f",
    "",
    "a.b",
    "1x",
    "%identity",
    "#raw",
    "?q",
    "./f",
    "default",
    "f-g",
    "Math.max",
];
const ARGUMENTS: &[&str] = &[
    "int",
    "string",
    "'a",
    "array<int>",
    "unit",
    "option<int>",
    "t",
    "g<int>",
    "missing",
    "(int, string)",
    "@ignore int",
    "@unwrap int",
    "@string string",
    "@int int",
    "@as(\"k\") _",
    "@as(3) _",
    "@as(json`{}`) _",
    "@this (int => int)",
    "@uncurry (int => int)",
    "@foo int",
    "~a: int",
    "~a: int=?",
    "~b: string=?",
    "~c: @as(\"k\") _",
    "~d: @as(\"dd\") int",
    "~e: option<int>=?",
    "int => int",
];
const RESULTS: &[&str] = &[
    "int",
    "unit",
    "'a",
    "option<int>",
    "option<'a>",
    "t",
    "f",
    "g<int>",
    "_",
    "array<string>",
];

fn pick<'t>(rng: &mut Rng, list: &[&'t str]) -> &'t str {
    list[rng.below(list.len() as u64) as usize]
}

/// One external: up to three attributes, any name, any type.
fn external(rng: &mut Rng, at: u32) -> String {
    let mut text = String::new();
    // Most have one that makes them an external of JavaScript.
    if rng.below(5) != 0 {
        text.push_str(ATTRIBUTES[rng.below(18) as usize]);
        text.push(' ');
    }
    for _ in 0..rng.below(3).saturating_sub(u64::from(rng.below(2) == 0)) {
        text.push_str(pick(rng, ATTRIBUTES));
        text.push(' ');
    }
    let name = match rng.below(3) {
        0 => pick(rng, NAMES),
        _ => "f",
    };
    let result = pick(rng, RESULTS);
    let ty = match rng.below(5) {
        0 => result.to_string(),
        count => {
            let odd = rng.below(3) == 0;
            let arguments: Vec<&str> = (0..count.min(3))
                .map(|_| {
                    if odd {
                        pick(rng, ARGUMENTS)
                    } else {
                        pick(rng, &ARGUMENTS[..8])
                    }
                })
                .collect();
            format!("({}) => {result}", arguments.join(", "))
        }
    };
    text + &format!("external x{at}: {ty} = \"{name}\"\n")
}

fn unit(seed: u64) -> String {
    let rng = &mut Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    rng.below(2);
    let mut text = String::from("type t\ntype f = (int, int) => int\ntype g<'a> = 'a => int\n");
    for at in 0..1 + rng.below(2) as u32 {
        text += &external(rng, at);
    }
    text
}

/// 20,000 units: the verdict, what is published, and the places of the warnings.
#[test]
fn generated_externals_are_todays() {
    let registry = ModuleRegistry::new();
    let mut side = NewSide::new();
    let (mut accepted, mut refused, mut frontend, mut warned) = (0, 0, 0, 0);
    let mut declined: BTreeMap<String, u32> = BTreeMap::new();
    for seed in 0..20_000 {
        let text = unit(seed);
        match compiled(&registry, &text) {
            Says::Declined(reason) => *declined.entry(format!("{reason:?}")).or_default() += 1,
            Says::Refused(_) => refused += 1,
            Says::Frontend => frontend += 1,
            Says::Accepted(warnings) => {
                accepted += 1;
                let todays = todays_places(&warnings);
                warned += todays.len();
                assert_eq!(
                    places(&mut side, &text, &warnings),
                    todays,
                    "{text}\n{warnings}"
                );
            }
        }
    }
    println!(
        "accepted {accepted}, refused {refused}, by the frontend {frontend}, warnings {warned}, declined {declined:?}"
    );
    assert!(accepted > 4_000 && refused > 4_000 && warned > 200);
    let known = ["ObjectType"];
    assert!(
        declined
            .keys()
            .all(|reason| known.contains(&reason.as_str())),
        "{declined:?}"
    );
}

/// The units of the test above in files, for the OCaml compiler.
#[test]
#[ignore = "writes to R6E_UNITS"]
fn write_generated_externals() {
    let directory = std::env::var("R6E_UNITS").expect("R6E_UNITS");
    let registry = ModuleRegistry::new();
    for seed in 0..2_000 {
        let text = unit(seed);
        let says = match compiled(&registry, &text) {
            Says::Declined(_) | Says::Frontend => continue,
            Says::Accepted(warnings) => {
                format!("accepted\n{}", todays_places(&warnings).join("\n"))
            }
            Says::Refused(error) => format!("refused\n{error}"),
        };
        std::fs::write(format!("{directory}/U{seed}.res"), text).unwrap();
        std::fs::write(format!("{directory}/U{seed}.says"), says).unwrap();
    }
}

/// `n` parameters, and `n` externals: a step each and no more.
#[test]
fn externals_are_linear() {
    let mut side = NewSide::new();
    let mut count = |text: &str| {
        let (arena, file) = resolved(text, false);
        let unit = file.unit(&arena);
        steps::scope(|| {
            let checked = side.worker.check_unit(&unit, &mut side.units);
            let published = checked.expect("accepted").publish(&unit, None);
            assert!(published.is_ok());
        })
    };
    let parameters = |n: usize| {
        format!(
            "@val external f: ({}) => int = \"f\"",
            vec!["int"; n].join(", ")
        )
    };
    let items = |n: usize| -> String {
        (0..n)
            .map(|at| format!("@module(\"m\") external x{at}: int => int = \"f\"\n"))
            .collect()
    };
    for (what, make) in [
        ("parameters", &parameters as &dyn Fn(usize) -> String),
        ("externals", &items),
    ] {
        let (small, large) = (count(&make(1_000)), count(&make(10_000)));
        println!("{what}: {small} {large}");
        assert!(large <= 10 * small + 100, "{what}: {small} {large}");
    }
}
