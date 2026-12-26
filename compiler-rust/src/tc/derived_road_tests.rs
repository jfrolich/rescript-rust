//! A unit with derived items compiled from what the new checker made of them against
//! the same unit compiled by today's (R6g, CHECKER_REWRITE.md 10.26, decisions 221 and
//! 231).

use super::decl_oracle::Library;
use super::derived_tests::{Generator, OWNER, tagged_library};
use super::r5c_fork_tests::{Road, Same, both, options};
use super::{Declined, Stop, steps};
use crate::binary_ast::derive::fixtures::RECORD_LIBRARY;
use crate::driver::checker_probe::{attempts, compiled, read, unmark_general_forms};
use crate::driver::{CheckerChoice, CompilerOptions, compile_source_in_process};
use crate::js_ir::ModuleFormat;

const OPENS: &[&str] = &["Lib", "Owner"];

fn deriving(checker: CheckerChoice) -> CompilerOptions {
    CompilerOptions {
        spice_ppx: true,
        ..options(checker, OPENS, "-a")
    }
}

/// Every shape a codec has: the same JavaScript, publication and reads, by the new road.
const UNITS: &[&str] = &[
    "@spice type t = {x: int}",
    "@spice type t = {label: string, value: array<option<int>>}\nlet x = t_encode({label: \"a\", value: []})",
    "@spice type t = {a: option<string>, b?: int, c: Null.t<float>}",
    "@spice type t = {@spice.default(0) b: int, @spice.default(1.5) c: float, @spice.key(\"k\") d?: bool}",
    "@spice type inner = {value: int}\n@spice.decode type outer = {one: inner}\nlet f = outer_decode",
    "@spice type a = {x: int}\n@spice.encode type b = {x: int, y: string}",
    "@spice type t = A | B(int) | C(string, array<int>)",
    "@spice type a = A(int)\n@spice type b = A(string) | B(a)",
    "@spice type t = {a: JSON.t, b: array<int>}",
    "@spice type j = JSON.t",
    "@spice type s = string\n@spice type rows = option<array<s>>",
    "@spice type rows = array<Owner.n>",
    "@spice type t = {a: Owner.n, b: option<Owner.j>}",
    // A codec nobody can name from outside.
    "@spice type t = int\n@spice type u = array<t>\nlet t_encode = 1",
    // A codec that is an external of the unit.
    "type w = int\nexternal w_encodeJson: w => JSON.t = \"%identity\"\nexternal w_encode: w => JSON.t = \"%identity\"\n@spice.encode type t = {a: w, b: array<w>}\n@spice.encode type u = W(w)",
];

#[test]
fn a_derived_item_compiles_as_todays() {
    let tagged = tagged_library();
    for library in [RECORD_LIBRARY, tagged.as_str()] {
        let library = Library::new(&[("Lib", library), ("Owner", OWNER)]);
        let mut wrong = Vec::new();
        for text in UNITS {
            for format in [ModuleFormat::EsModule, ModuleFormat::CommonJs] {
                let mut options = deriving(CheckerChoice::Old);
                options.output_module_format = Some(format);
                match both(&library.registry, options, false, text) {
                    Ok(Same {
                        road: Road::New,
                        error: None,
                        ..
                    }) => {}
                    Ok(Same { answer, error, .. }) => {
                        wrong.push(format!(
                            "{text}\n--- expected the new road: {answer:?}, {error:?}"
                        ));
                    }
                    Err(difference) => wrong.push(difference),
                }
            }
        }
        assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
    }
}

/// The generated units of `derived_tests`: one outcome on both roads. `TC_COUNT` units
/// from seed `TC_FROM` on, the last half with general forms the new checker accepts.
#[test]
fn a_generated_derived_item_compiles_as_todays() {
    let number = |name, or| std::env::var(name).map_or(or, |text| text.parse().unwrap());
    let (from, count): (u64, u64) = (number("TC_FROM", 0), number("TC_COUNT", 300));
    let library = Library::new(&[("Lib", &tagged_library()), ("Owner", OWNER)]);
    let (mut roads, mut wrong) = (std::collections::BTreeMap::new(), Vec::new());
    for seed in from..from + count {
        if seed == from + count / 2 {
            unmark_general_forms();
        }
        let text = Generator::case(seed).plain;
        let options = deriving(CheckerChoice::Old);
        match both(&library.registry, options, false, &text) {
            Ok(Same {
                answer: Some(Ok(Ok(()))),
                error: Some(error),
                ..
            }) => {
                wrong.push(format!(
                    "seed {seed}\n{text}\n--- accepted, and does not compile\n{error}"
                ));
            }
            Ok(Same { road, answer, .. }) => {
                let fate = format!("{road:?}, {answer:?}");
                *roads.entry(fate).or_insert(0) += 1;
            }
            Err(difference) => wrong.push(format!("seed {seed}\n{difference}")),
        }
    }
    println!("{roads:#?}");
    let differ = wrong.len();
    wrong.truncate(5);
    assert!(differ == 0, "{differ} differ:\n{}", wrong.join("\n\n"));
    let new = roads.iter().filter(|(fate, _)| fate.starts_with("New"));
    let new: u64 = new.map(|(_, count)| count).sum();
    assert!(new * 5 >= count * 2, "{new} of {count} by the new road");
}

/// Units with a plan that does not hold whose general form is accepted.
const FALLING: &[&str] = &[
    "type mine = Some(int) | Bad\n@spice type t = {a?: option<int>, b: int}",
    "type mine = None | Bad\n@spice type t = {a: string, b?: option<int>}\nlet x = t_encode({a: \"\"})",
    "@spice type rows = array<Owner.j>",
    "@spice type rows = option<array<Owner.j>>\n@spice type t = {a: rows, b: int}",
    // Items without a plan, whose codecs the user wrote are in both encoders.
    "@spice type t<'a> = {v: 'a, w: array<'a>}",
    "@spice type rec t = {v: int, next: option<t>}",
    "@spice type t = {a: @spice.codec((Spice.intToJson, Spice.intFromJson)) int}",
    "@spice type t = {a: @spice.codec((x => {\n  let y = x\n  Spice.intToJson(y)\n}, Spice.intFromJson)) int}",
];

/// Offered again, such a unit is compiled from the rows of its general form; and while
/// that is declined, by today's checker from the same.
#[test]
fn a_unit_whose_plan_does_not_hold_compiles_as_todays() {
    let library = Library::new(&[("Lib", &tagged_library()), ("Owner", OWNER)]);
    let both = |text: &str| match both(&library.registry, deriving(CheckerChoice::Old), false, text)
    {
        Ok(Same {
            road,
            answer,
            error,
        }) => (road, answer, error.is_none()),
        Err(difference) => panic!("{difference}"),
    };
    let marked = Some(Ok(Err(Stop::Declined(Declined::WarningAttribute))));
    for text in FALLING {
        assert_eq!(both(text), (Road::Old, marked.clone(), true), "{text}");
    }
    unmark_general_forms();
    for text in FALLING {
        assert_eq!(both(text), (Road::New, Some(Ok(Ok(()))), true), "{text}");
    }
    // Refused by both, with today's text.
    let refused = both("@spice type t = {@spice.default(\"x\") b: int}");
    assert_eq!(refused, (Road::Old, Some(Ok(Err(Stop::Error))), false));
    for text in UNITS.iter().chain(FALLING) {
        let options = deriving(CheckerChoice::Both);
        let done = compile_source_in_process(
            text,
            "Case.res",
            "Case",
            &options,
            &library.registry,
            false,
            None,
        );
        done.unwrap_or_else(|error| panic!("{text}: {error}"));
    }
}

/// The general form that the new checker asked for is given to today's when that one is
/// declined too, so today's checker does not try the plan once more.
#[test]
fn a_plan_that_does_not_hold_is_not_tried_by_todays_checker() {
    let library = Library::new(&[("Lib", &tagged_library()), ("Owner", OWNER)]);
    // The unit has a plan for its one item, which does not hold.
    let text = "@spice type rows = array<Owner.j>";
    for (checker, expected) in [(CheckerChoice::Old, 2), (CheckerChoice::New, 1)] {
        let options = deriving(checker);
        attempts();
        compile_source_in_process(
            text,
            "Case.res",
            "Case",
            &options,
            &library.registry,
            false,
            None,
        )
        .unwrap();
        assert!(!compiled());
        assert_eq!(attempts(), expected, "{checker:?}");
    }
}

/// A type that only the annotation of a codec names, as the values have another path for
/// it, is read by the unit: a build compiles it again when that type changes.
#[test]
fn a_type_that_only_a_plan_names_is_read() {
    let last = "open Lib
        module Spice = {
          type decodeError = Spice.decodeError = {path: string, message: string, value: JSON.t}
          let error = Spice.error
          let intFromJson = Spice.intFromJson
        }";
    let library = Library::new(&[("Lib", RECORD_LIBRARY), ("Last", last)]);
    let options = CompilerOptions {
        open_modules: vec!["Lib".into(), "Last".into()],
        ..deriving(CheckerChoice::Old)
    };
    let text = "@spice.decode type t = {x: int}";
    match both(&library.registry, options.clone(), false, text) {
        Ok(Same {
            road,
            error,
            answer,
        }) => assert_eq!((road, error), (Road::New, None), "{answer:?}"),
        Err(difference) => panic!("{difference}"),
    }
    // `both` compared the reads; here is that this one is among them.
    compile_source_in_process(
        text,
        "Case.res",
        "Case",
        &options,
        &library.registry,
        false,
        None,
    )
    .unwrap();
    let reads = format!("{:?}", read().1);
    assert!(
        reads.contains("Last") && reads.contains("decodeError"),
        "{reads}"
    );
}

/// The steps of a whole compile are linear in the obligations, of a plan that holds and of
/// one that does not, whose last field asks for the general form.
#[test]
fn a_derived_item_is_compiled_in_linear_steps() {
    let run = || {
        let library = Library::new(&[("Lib", &tagged_library()), ("Owner", OWNER)]);
        let new = deriving(CheckerChoice::New);
        unmark_general_forms();
        for last in ["int", "array<Owner.j>"] {
            let [small, large] = [100, 1_000].map(|fields| {
                let mut text = String::from("@spice type t = {");
                for at in 0..fields {
                    text.push_str(&format!("f{at}: int, "));
                }
                text.push_str(&format!("last: {last}}}\n"));
                steps::scope(|| {
                    let done = compile_source_in_process(
                        &text,
                        "Case.res",
                        "Case",
                        &new,
                        &library.registry,
                        false,
                        None,
                    );
                    done.unwrap();
                    assert!(compiled(), "{last}");
                })
            });
            println!("{last}: {small} {large}");
            assert!(large <= 10 * small + 1_000, "{last}: {small} {large}");
        }
    };
    let thread = std::thread::Builder::new().stack_size(1 << 30);
    thread.spawn(run).unwrap().join().unwrap();
}
