//! Derived items through a whole unit (CHECKER_REWRITE.md 10.26): from their
//! plans, against today's checker on their general form.

use super::Stop;
use super::decl_oracle::{Library, NewSide, Verdict, old_options, todays_answer_with, unit_of};
use super::unit::{Opens, Unit};
use super::walk_oracle::{Ways, new_values_of, values_of};
use super::decl_oracle::without_positions;
use crate::binary_ast::derive::fixtures::{DECLARATIONS, FAILING, LIBRARY, RECORD_LIBRARY};
use crate::driver::{CompilerOptions, DerivedPath, run_implementation_frontend};
use crate::parse_arena::ParseArena;
use crate::parser::ast::StructureItem;
use crate::parser::{Parser, module};

/// The options of a unit that derives, with its items as plans or as syntax.
fn options(opens: &[String], plans: bool) -> CompilerOptions {
    CompilerOptions {
        spice_ppx: true,
        derived_path: match plans {
            true => DerivedPath::Plans,
            false => DerivedPath::General,
        },
        derived_census: None,
        open_modules: opens.to_vec(),
        ..old_options()
    }
}

/// `text` after the front end.
fn front(text: &str, plans: bool) -> (ParseArena, Vec<StructureItem>) {
    let mut parser = Parser::new("Case.res", text);
    let structure = module::parse_structure(&mut parser);
    assert!(!parser.has_errors(), "{text}");
    let mut out = String::new();
    let frontend = run_implementation_frontend(
        &mut parser,
        structure,
        text,
        "Case.res",
        &options(&[], plans),
        &mut out,
    );
    let structure = frontend.unwrap_or_else(|error| panic!("{error}\n{text}")).structure;
    (parser.into_arena(), structure)
}

/// A library whose last unit every unit opens.
struct Around {
    library: Library,
    opens: Vec<String>,
}

impl Around {
    fn new(units: &[(&str, &str)]) -> Around {
        Around {
            library: Library::new(units),
            opens: units.iter().map(|(name, _)| name.to_string()).collect(),
        }
    }

    /// The new checker's answer, and how many of the unit's items have a plan.
    fn new_checker(&self, side: &mut NewSide, text: &str, plans: bool) -> (Result<String, Stop>, usize) {
        let (arena, structure) = front(text, plans);
        let unit = Unit {
            opens: Opens {
                nopervasives: true,
                modules: &self.opens,
            },
            ..unit_of(&arena, &structure)
        };
        let answer = match side.worker.check_unit(&unit, &mut side.units) {
            Ok(_) => Ok(()),
            Err(stop) => Err(stop),
        };
        let answer = answer.map(|()| match new_values_of(side, &unit, Ways::default()) {
            Verdict::Accepted(values) => values,
            _ => unreachable!("accepted before"),
        });
        (answer, arena.plans().item_count())
    }

    /// Today's checker on the general form.
    fn today(&self, text: &str) -> Result<String, String> {
        let options = options(&self.opens, false);
        todays_answer_with(&self.library.registry, &options, text)
            .map(|signature| values_of(&without_positions(&signature)))
    }

    /// A unit whose every plan holds: its values have the types of the general form.
    fn agrees(&self, side: &mut NewSide, text: &str) {
        let (new, items) = self.new_checker(side, text, true);
        assert!(items > 0, "{text}: no plan");
        let today = self.today(text).unwrap_or_else(|error| panic!("{text}: {error}"));
        assert_eq!(new, Ok(today.clone()), "{text}");
        // The general form is ordinary syntax to the new checker too.
        match self.new_checker(side, text, false).0 {
            Err(Stop::Declined(reason)) => println!("general form: {reason:?}: {text}"),
            general => assert_eq!(general, Ok(today), "{text}"),
        }
    }
}

#[test]
fn an_application_of_a_constructor_has_the_types_of_its_general_form() {
    let around = Around::new(&[("Lib", LIBRARY)]);
    let mut side = around.library.worker();
    for text in DECLARATIONS {
        around.agrees(&mut side, text);
    }
}

#[test]
fn a_record_and_a_variant_have_the_types_of_their_general_form() {
    let around = Around::new(&[("Lib", RECORD_LIBRARY)]);
    let mut side = around.library.worker();
    for text in [
        "@spice type t = {x: int}",
        "@spice type t = {label: string, value: array<option<int>>}",
        "@spice type t = {a: option<string>, b?: int, c: Null.t<float>}",
        "@spice type t = {@spice.default(0) b: int, @spice.default(1.5) c: float, d?: bool}",
        "@spice type inner = {value: int}\n@spice.decode type outer = {one: inner}",
        "@spice type a = {x: int}\n@spice.encode type b = {x: int, y: string}",
        "@spice type t = A | B(int) | C(string, array<int>)",
        "@spice type a = A(int)\n@spice type b = A(string) | B(a)",
        "@spice type rows = array<JSON.t>",
    ] {
        around.agrees(&mut side, text);
    }
}

/// A plan that does not hold: the unit is not judged by it, and the worker is as
/// before.
#[test]
fn a_plan_that_does_not_hold_asks_for_the_general_form() {
    let plain = Around::new(&[("Lib", LIBRARY)]);
    let curried = "module Spice = {\n  let arrayToJson = (e: 'a => json) => (_: array<'a>) => { let _ = e; Null }\n}";
    let curried = Around::new(&[("Lib", LIBRARY), ("Curried", &format!("open Lib\n{curried}"))]);
    let records = Around::new(&[("Lib", RECORD_LIBRARY)]);
    let mut cases = vec![(&curried, "@spice.encode type t = array<A.t>")];
    cases.extend(FAILING.map(|text| (&plain, text)));
    cases.extend(
        [
            "type mine = Ok(int) | Bad\n@spice type r = {a: int}",
            "@spice type t = {@spice.default(\"x\") b: int}",
            "type plain = {p: int}\n@spice type t = {a: plain}",
            "@spice type j = JSON.t\n@spice type rows = array<j>",
        ]
        .map(|text| (&records, text)),
    );
    for (around, text) in cases {
        let mut side = around.library.worker();
        let (answer, items) = around.new_checker(&mut side, text, true);
        if items == 0 {
            println!("no plan: {text}");
            continue;
        }
        assert_eq!(answer, Err(Stop::General), "{text}");
        let after = "@spice.decode type t = array<string>";
        let expected = around.new_checker(&mut around.library.worker(), after, true).0;
        assert_eq!(around.new_checker(&mut side, after, true).0, expected, "after {text}");
    }
}
