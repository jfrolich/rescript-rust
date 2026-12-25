//! The fork of the driver (R5c, CHECKER_REWRITE.md 10.24, decisions 160 to 165): a unit
//! compiled from what the new checker made of it against the same unit compiled by
//! today's.

use super::decl_oracle::{
    self, Group, Library, generate, generate_abbreviations, generate_mutual,
    generate_mutual_variants, generate_optional, generate_records, generate_ring, generate_signs,
    generate_variants, generate_wild,
};
use super::report_tests::{OLD, PROGRAMS, RAISED};
use super::steps;
use crate::cmi::persistent_env::ModuleRegistry;
use crate::driver::checker_probe::{compiled, last, read};
use crate::driver::{
    CheckerChoice, CompilerOptions, compile_source_in_process,
    typecheck_interface_source_in_process,
};
use std::collections::BTreeSet;

/// What a build reads of a compiled unit.
#[derive(Debug, PartialEq)]
struct Outcome {
    fingerprint: u64,
    javascript: String,
    warnings: String,
    loaded: Vec<String>,
    reads: BTreeSet<String>,
}

/// Compile a unit on one road; the error is the text a user sees.
fn outcome(
    registry: &ModuleRegistry,
    options: &CompilerOptions,
    interface: bool,
    text: &str,
) -> Result<Outcome, String> {
    let (unit, javascript, warnings, loaded, reads) = if interface {
        let done =
            typecheck_interface_source_in_process(text, "Case.resi", "Case", options, registry);
        let done = done.map_err(|error| error.to_string())?;
        let js = String::new();
        (
            done.pers_struct,
            js,
            done.warnings,
            done.loaded_units,
            done.unit_reads,
        )
    } else {
        let done =
            compile_source_in_process(text, "Case.res", "Case", options, registry, false, None);
        let done = done.map_err(|error| error.to_string())?;
        let (loaded, reads) = read();
        (
            done.pers_struct,
            done.js_output,
            done.warnings,
            loaded,
            reads,
        )
    };
    Ok(Outcome {
        fingerprint: unit.expect("published").fingerprint,
        javascript,
        warnings,
        loaded,
        reads: reads.iter().map(|read| format!("{read:?}")).collect(),
    })
}

fn options(checker: CheckerChoice, opens: &[&str], warnings: &str) -> CompilerOptions {
    CompilerOptions {
        checker,
        nopervasives: true,
        collect_unit_reads: true,
        open_modules: opens.iter().map(|name| name.to_string()).collect(),
        warning_specs: vec![warnings.to_string()],
        ..Default::default()
    }
}

/// The unit has one outcome on both roads. Whether the new one was taken.
fn compared(
    registry: &ModuleRegistry,
    opens: &[&str],
    warnings: &str,
    interface: bool,
    text: &str,
) -> bool {
    let old = options(CheckerChoice::Old, opens, warnings);
    let old = outcome(registry, &old, interface, text);
    let _ = (compiled(), last());
    let new = options(CheckerChoice::New, opens, warnings);
    let new = outcome(registry, &new, interface, text);
    assert_eq!(old, new, "{text}");
    compiled()
}

/// Every class of declarations, as a unit and as an interface.
#[test]
fn a_unit_of_declarations_compiles_as_todays() {
    let registry = ModuleRegistry::new();
    let classes: [(&str, &dyn Fn(u64) -> Group); 10] = [
        ("any", &generate),
        ("abbreviations", &generate_abbreviations),
        ("wild", &generate_wild),
        ("records", &generate_records),
        ("optional fields", &generate_optional),
        ("variants", &generate_variants),
        ("mutual", &generate_mutual),
        ("mutual variants", &generate_mutual_variants),
        ("rings", &generate_ring),
        ("signs", &generate_signs),
    ];
    for (class, make) in classes {
        let taken = (0..200).filter(|&seed| {
            let text = decl_oracle::source(&make(seed));
            let interface = seed % 2 == 1;
            compared(&registry, &[], "-a", interface, &text)
        });
        let taken = taken.count();
        println!("{class}: {taken} of 200 by the new road");
        assert!(taken >= 20, "{class}: {taken}");
    }
}

/// Externals, values of an interface, hidden values, types of other units through every
/// spelling, attributes.
const WRITTEN: [&str; 14] = [
    "",
    "type t = int",
    "@@doc(\"x\")\ntype t = Low.t\ntype u = Mid.L.t",
    "external f: Low.t => Mid.K.u = \"%identity\"",
    "external f: int => int = \"%identity\"\nexternal f: Low.M.u => Low.M.u = \"%identity\"",
    "type t<'a> = {x: 'a, mutable y?: Low.M.N.v<'a>}\nexternal get: t<int> => int = \"%identity\"",
    "type rec t = A | B(u, Low.t) and u = {t: t}\ntype v = Mid.K.N.v<t>",
    "external f: (~x: Low.t, ~y: int=?, 'a) => array<'a> = \"%f\"",
    "type e<'a> = array<'a>\ntype p<'a, 'b> = ('a, 'b)\ntype q = e<p<Low.t, Mid.K.u>>",
    "@@config({flags: [\"-open\", \"Low\"]})\ntype a = t\ntype b = M.u",
    "type t = Low.t = A",
    "type low = Low.t\ntype t = option<low>",
    "@deprecated(\"no\") external f: Low.t => int = \"%f\"",
    "type a = int\nexternal a: a = \"%a\"\ntype b = a",
];

/// Every form of an expression and of a pattern the walk types, hidden values, and values
/// of another unit.
const EXPRESSIONS: &[&str] = &[
    "let x = 1\nlet y = x\nlet x = \"a\"\nlet z = (x, y, 'c', 1.5, 12n, -3)",
    "let f = x => x\nlet g = (x, _) => f(x)\nlet h = ((a, b), {contents: c}) => (a, b, c)",
    "let f = (~a, ~b=1, ~c=?, d) => (a, b, c, d)\nlet g = f(~a=1, 2)\nlet h = f(~c=3, ~a=1, 2)\nlet i = (o: option<int>) => f(~b=?o, ~a=1, ~c=?o, 2)",
    "let f = (~a=1, ~b=a, ()) => (a, b)\nlet x = f()\nlet p = f(~b=2, ...)",
    "let f = (~a=?, ~b=?) => (a, b)\nlet x: (option<int>, option<int>) = f()",
    "let f = (~x as (a, b)=(1, 2), ~y as {contents: z}={contents: 3}, w) => (a, b, z, w)",
    "let f = (a, b, c) => (a, b, c)\nlet g = f(1, ...)\nlet h = g(2, 3)",
    "let f = (a: int): int => {\n  let b: int = a\n  let (c, d) = (b, a)\n  if c < d { c } else { d }\n}",
    "let rec f = x => switch x { | list{} => 0 | list{_, ...rest} => f(rest) }",
    "let rec even = x => x ? odd(false) : true and odd = x => x ? even(false) : false",
    "type t = A | B(int) | C(int, string) | D((int, int)) | E({x: int})\nlet a = [A, B(1), C(1, \"a\"), D((1, 2)), D(1, 2)]\nlet f = x => switch x { | A => 0 | B(n) if n > 1 => n | B(1 | 2) => 3 | B(n) => n | C(_, \"a\") => 4 | C(n, _) => n | D((a, _)) => a | E(_) => 5 }",
    "type r<'a> = {a: int, mutable b: 'a, c?: string}\nlet x = {b: 1, a: 2}\nlet y = {...x, b: \"s\"}\nlet z = {a: 1, b: x.b, c: \"c\"}\nlet w = {a: 1, b: 2, c: ?z.c}\nlet f = r => r.b = r.b\nlet g = ({a, c: ?d, _}) => (a, d)",
    "type o = {a?: int, b?: int}\nlet e: o = {}\nlet f = ({?a, ?b}: o) => (a, b)\nlet g = o => switch o { | {a: 1} => 1 | {b} => b | _ => 0 }",
    "let f = r => {\n  let {contents: x} = r\n  let {contents: y} as z = r\n  (x, y, z)\n}",
    "external id: 'a => 'a = \"%identity\"\nexternal add: (int, int) => int = \"%addint\"\nlet f = id\nlet x = add(id(1), 2)\nexternal id: int => int = \"%negint\"\nlet y = id(1)",
    "let x = Low.one\nlet y = Low.M.two(x)\nlet z = Mid.K.two(Mid.L.one)\nlet f = Low.M.two\nlet u: Low.t = A",
    "let f = x => switch x { | Low.A => Low.one }\nlet g = (r: Low.r) => {...r, x: r.x}",
    "let f = x => switch x { | (1 as a | a, 'a' .. 'f') => a | (a, _) as b => {\n  let (c, _) = b\n  c + a\n} }",
    "let f = x => switch x { | true => 1 | false => 2 }\nlet g = x => switch x { | Some(Some(y)) => y | Some(None) | None => 0 }\nlet h = x => { x > 1 }",
    "let f = x => switch x { | [] => 0 | [a] => a | [a, b] if a > b => b | _ => 1 }\nlet g = x => switch x { | \"a\" => 1 | \"b\" | \"c\" => 2 | _ => 3 }\nlet h = (x: float) => switch x { | 1. => 1 | _ => 2 }",
    "let f = () => ()\nlet g = () => f()\nlet _ = g()\nlet () = f()",
    "@inline let f = x => x\nlet g = @inline (x => x)\nlet h = {@inline x => x}",
];

/// [`EXPRESSIONS`] on both roads: the same JavaScript, publication and reads.
#[test]
fn an_expression_compiles_as_todays() {
    let library = Library::new(&[
        (
            "Pervasives",
            "external \\\"+\": ('a, 'a) => 'a = \"%add\"\n\
             external \\\"<\": ('a, 'a) => bool = \"%lessthan\"\n\
             external \\\">\": ('a, 'a) => bool = \"%greaterthan\"",
        ),
        (
            "Low",
            "type t = A\ntype r = {x: int, y: t}\nlet one = 1\nmodule M = {\n  let two = x => x\n}",
        ),
        ("Mid", "module L = Low\nmodule K = Low.M"),
    ]);
    let mut old_road = Vec::new();
    for text in EXPRESSIONS {
        for opens in [&["Pervasives"][..], &["Pervasives", "Low"][..]] {
            if !compared(&library.registry, opens, "-a", false, text) {
                old_road.push(*text);
            }
        }
    }
    println!("{} by the old road: {old_road:#?}", old_road.len());
    assert!(old_road.is_empty());
}

const INTERFACES: [&str; 5] = [
    "let x: Low.t",
    "let x: int\nlet x: Low.M.u\nlet y: Mid.K.N.v<int>",
    "type t = A(Low.t)\nlet f: (~a: t, ~b: int=?) => Mid.L.t",
    "@deprecated(\"no\") let x: int\n@@doc(\"y\")",
    "type t\nlet x: t\nexternal e: t => 'a = \"%e\"",
];

#[test]
fn a_written_unit_compiles_as_todays() {
    let library = Library::new(&[
        (
            "Low",
            "type t = A\nmodule M = {\n  type u = B\n  module N = {\n    type v<'a> = C('a)\n  }\n}",
        ),
        ("Mid", "module L = Low\nmodule K = Low.M"),
    ]);
    let mut old_road = Vec::new();
    let both = WRITTEN
        .iter()
        .flat_map(|text| [(false, text), (true, text)]);
    let units = both.chain(INTERFACES.iter().map(|text| (true, text)));
    for (interface, text) in units {
        for opens in [&[][..], &["Low"][..]] {
            if !compared(&library.registry, opens, "-a", interface, text) {
                old_road.push((interface, *text));
            }
        }
    }
    println!("{old_road:#?}");
    // A repeated manifest is another slice's (`Declined::Reexport`).
    assert!(
        old_road.iter().all(|(_, text)| text.contains("= A")),
        "{old_road:#?}"
    );
}

/// A unit with a warning is today's, and its text is printed once (decision 162).
#[test]
fn a_unit_with_a_warning_takes_the_old_road() {
    let library = Library::new(&[("Old", OLD)]);
    for &(text, count) in PROGRAMS {
        let taken = compared(&library.registry, &["Old"], RAISED, false, text);
        assert!(count == 0 || !taken, "{text}");
    }
}

/// A unit that is refused, and one that is declined: today's text, and nothing before.
#[test]
fn a_unit_that_is_not_accepted_takes_the_old_road() {
    let library = Library::new(&[]);
    for text in [
        "type t = no",
        "type t = int\ntype t = int",
        "module M = {type t = int}",
        "type t = private int",
        "external f: No.t = \"%a\"",
    ] {
        assert!(
            !compared(&library.registry, &[], "-a", false, text),
            "{text}"
        );
    }
}

/// The steps of a whole compile are linear in the unit.
#[test]
fn the_new_road_is_linear() {
    let registry = ModuleRegistry::new();
    let new = options(CheckerChoice::New, &[], "-a");
    let shapes: [(&str, &dyn Fn(usize) -> String); 9] = [
        ("declarations", &|at| format!("type t{at} = array<int>\n")),
        ("members", &|at| match at {
            0 => "type t =\n".to_string(),
            _ => format!("  | A{at}(int, t)\n"),
        }),
        ("externals", &|at| {
            format!("external f{at}: int => int = \"%f\"\n")
        }),
        ("hidden externals", &|_| {
            "external f: int => array<int> = \"%f\"\n".to_string()
        }),
        ("values", &|at| format!("let x{at} = (1, [{at}])\n")),
        ("functions", &|at| {
            format!(
                "let f{at} = (~a, ~b=1, (c, d)) => (a, b, c, d)\nlet y{at} = f{at}(~a=1, (2, 3))\n"
            )
        }),
        ("records", &|at| match at {
            0 => "type r = {a: int, b?: int}\n".to_string(),
            _ => format!("let r{at} = {{b: 1, a: 2}}\nlet s{at} = {{...r{at}, a: r{at}.a}}\n"),
        }),
        ("cases", &|at| match at {
            0 => "let f = x => switch x {\n| _ if false => 0\n".to_string(),
            _ => format!("| {at} => {at}\n"),
        }),
        ("elements", &|at| match at {
            0 => "let a = [0".to_string(),
            _ => format!(", {at}"),
        }),
    ];
    for (shape, line) in shapes {
        let [small, large] = [1_000, 10_000].map(|n| {
            let mut text: String = (0..n).map(line).collect();
            if shape == "members" {
                text = text.replace("type t =", "type rec t =");
            }
            match shape {
                "cases" => text.push_str("| _ => 0\n}\n"),
                "elements" => text.push(']'),
                _ => {}
            }
            steps::scope(|| {
                outcome(&registry, &new, false, &text).unwrap();
                assert!(compiled(), "{shape}");
            })
        });
        println!("{shape}: {small} {large}");
        assert!(large <= 10 * small, "{shape}: {small} {large}");
    }
}
