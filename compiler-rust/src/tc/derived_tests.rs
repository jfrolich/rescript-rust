//! Derived items through a whole unit (CHECKER_REWRITE.md 10.26): from their
//! plans, against today's checker on their general form.

use super::decl_oracle::{
    Library, NewSide, Rng, Verdict, old_options, todays_answer_with, unit_of, without_positions,
};
use super::report_tests::{RAISED, reports_of, todays_reports_with};
use super::unit::{Opens, Unit};
use super::walk_oracle::{Ways, new_values_of, values_of};
use super::{Stop, steps};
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

/// Codecs of another unit, after `RECORD_LIBRARY`: of an alias of the JSON type, of an
/// alias that is none, and deprecated ones.
const OWNER: &str = "open Lib
type j = JSON.t
let j_encodeJson = (v: j): JSON.t => v
let j_decode = (v: JSON.t): Spice.result<j> => Ok(v)
type n = int
let n_encodeJson = Spice.intToJson
let n_decode = Spice.intFromJson
type old = int
@deprecated(\"encoder gone\") let old_encodeJson = Spice.intToJson
@deprecated(\"decoder gone\") let old_decode = Spice.intFromJson
";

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
    let structure = frontend
        .unwrap_or_else(|error| panic!("{error}\n{text}"))
        .structure;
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
    fn new_checker(
        &self,
        side: &mut NewSide,
        text: &str,
        plans: bool,
    ) -> (Result<String, Stop>, usize) {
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
        let today = self
            .today(text)
            .unwrap_or_else(|error| panic!("{text}: {error}"));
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
    let around = Around::new(&[("Lib", RECORD_LIBRARY), ("Owner", OWNER)]);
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
        "@spice type t = {a: JSON.t, b: array<int>}",
        "@spice type j = JSON.t",
        "@spice type rows = array<Owner.n>",
        "@spice type t = {a: Owner.n, b: option<Owner.j>}",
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
    let curried = Around::new(&[
        ("Lib", LIBRARY),
        ("Curried", &format!("open Lib\n{curried}")),
    ]);
    let records = Around::new(&[("Lib", RECORD_LIBRARY), ("Owner", OWNER)]);
    let mut cases = vec![(&curried, "@spice.encode type t = array<A.t>")];
    cases.extend(FAILING.map(|text| (&plain, text)));
    cases.extend(
        [
            "type mine = Ok(int) | Bad\n@spice type r = {a: int}",
            "@spice type t = {@spice.default(\"x\") b: int}",
            "type plain = {p: int}\n@spice type t = {a: plain}",
            "@spice type rows = array<Owner.j>",
            "@spice type rows = option<array<Owner.j>>",
        ]
        .map(|text| (&records, text)),
    );
    for (around, text) in cases {
        let mut side = around.library.worker();
        let (answer, items) = around.new_checker(&mut side, text, true);
        assert!(items > 0, "{text}: no plan");
        assert_eq!(answer, Err(Stop::General), "{text}");
        let after = "@spice.decode type t = array<string>";
        let expected = around
            .new_checker(&mut around.library.worker(), after, true)
            .0;
        assert_eq!(
            around.new_checker(&mut side, after, true).0,
            expected,
            "after {text}"
        );
    }
}

/// Something deprecated that only an obligation uses is reported as in the general
/// form.
#[test]
fn an_obligation_reports_what_is_deprecated() {
    let around = Around::new(&[("Lib", RECORD_LIBRARY), ("Owner", OWNER)]);
    let mut side = around.library.worker();
    let options = CompilerOptions {
        warning_specs: vec![RAISED.to_string()],
        ..options(&around.opens, false)
    };
    for text in [
        "@spice type t = array<Owner.old>",
        "@spice type t = {a: Owner.old, b: option<old>}",
        "@spice.decode type t = A(old) | B",
    ] {
        let (arena, structure) = front(text, true);
        assert!(arena.plans().item_count() > 0, "{text}: no plan");
        let unit = Unit {
            opens: Opens {
                nopervasives: true,
                modules: &around.opens,
            },
            ..unit_of(&arena, &structure)
        };
        let new = reports_of(&mut side, &unit, text);
        assert!(!new.is_empty(), "{text}");
        assert_eq!(
            new,
            todays_reports_with(&around.library, &options, text),
            "{text}"
        );
    }
}

/// A type a codec exists for, or now and then one without.
fn some_type(random: &mut Rng, known: &[String], depth: u32) -> String {
    let count = if depth == 0 { 6 } else { 10 };
    match random.below(count) {
        0 => "int".into(),
        1 => "string".into(),
        2 => "bool".into(),
        3 => "float".into(),
        4 | 5 => match known.len() as u64 {
            0 => "int".into(),
            len => known[random.below(len) as usize].clone(),
        },
        6 => match random.below(4) {
            0 => "plain".into(),
            _ => "JSON.t".into(),
        },
        7 => format!("array<{}>", some_type(random, known, depth - 1)),
        8 => format!("option<{}>", some_type(random, known, depth - 1)),
        _ => format!("Null.t<{}>", some_type(random, known, depth - 1)),
    }
}

/// One to four declarations with codecs, each able to name those before it, with
/// something between them that takes a name a body uses.
fn generate(seed: u64) -> String {
    let random = &mut Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let mut text = String::from("type plain = {p: int}\n");
    let mut known: Vec<String> = Vec::new();
    for at in 0..1 + random.below(4) {
        if random.below(12) == 0 {
            text.push_str(match random.below(5) {
                0 => "type mine = Ok(int) | Bad\n",
                1 => "type mine = Some(int) | Bad\n",
                2 => "module Other = Spice\n",
                3 => "let t0_encodeJson = 1\n",
                _ => "type labels = {f0: string, f1: int}\n",
            });
        }
        text.push_str(
            ["@spice ", "@spice ", "@spice.encode ", "@spice.decode "][random.below(4) as usize],
        );
        text.push_str(&format!("type t{at} = "));
        match random.below(3) {
            0 => text.push_str(&some_type(random, &known, 3)),
            1 => {
                let fields: Vec<String> = (0..1 + random.below(4))
                    .map(|at| {
                        let before = ["", "", "@spice.key(\"k\") ", "@spice.default(0) "]
                            [random.below(4) as usize];
                        let optional = if random.below(5) == 0 { "?" } else { "" };
                        format!("{before}f{at}{optional}: {}", some_type(random, &known, 2))
                    })
                    .collect();
                text.push_str(&format!("{{{}}}", fields.join(", ")));
            }
            _ => {
                let constructors: Vec<String> = (0..1 + random.below(4))
                    .map(|at| {
                        let arguments: Vec<String> = (0..random.below(3))
                            .map(|_| some_type(random, &known, 2))
                            .collect();
                        match arguments.is_empty() {
                            true => format!("C{at}"),
                            false => format!("C{at}({})", arguments.join(", ")),
                        }
                    })
                    .collect();
                text.push_str(&constructors.join(" | "));
            }
        }
        text.push('\n');
        known.push(format!("t{at}"));
    }
    text
}

/// What a plan answers is what today's checker answers for the general form; a plan
/// that does not hold hands the unit to its general form, which has today's verdict.
#[test]
fn generated_items_agree_with_their_general_form() {
    let around = Around::new(&[("Lib", RECORD_LIBRARY)]);
    let mut side = around.library.worker();
    let (mut planned, mut fell_back, mut declined, mut refused) = (0, 0, 0, 0);
    for seed in 0..3_000 {
        let text = generate(seed);
        let (new, _) = around.new_checker(&mut side, &text, true);
        let today = around.today(&text);
        match new {
            Ok(values) => {
                assert_eq!(Ok(&values), today.as_ref(), "seed {seed}\n{text}");
                planned += 1;
            }
            Err(Stop::Declined(_)) => declined += 1,
            Err(Stop::Error) => {
                assert!(today.is_err(), "seed {seed}: refused\n{text}");
                refused += 1;
            }
            Err(Stop::General) => {
                fell_back += 1;
                match around.new_checker(&mut side, &text, false).0 {
                    Ok(values) => assert_eq!(Ok(&values), today.as_ref(), "seed {seed}\n{text}"),
                    Err(Stop::Error) => assert!(today.is_err(), "seed {seed}: refused\n{text}"),
                    Err(Stop::Declined(_)) => {}
                    Err(Stop::General) => panic!("seed {seed}: a general form has no plan\n{text}"),
                }
            }
        }
    }
    println!(
        "{planned} by plan, {fell_back} by general form, {declined} declined, {refused} refused"
    );
    assert!(
        planned >= 1_000 && fell_back >= 100,
        "{planned} {fell_back} {declined}"
    );
}

/// The steps of a unit grow with its obligations, by the search among the members of
/// its record beside them, whether the last one holds or not.
#[test]
fn an_item_costs_its_obligations() {
    let around = Around::new(&[("Lib", RECORD_LIBRARY)]);
    for last in ["int", "plain"] {
        let of = |fields: usize| {
            let mut text = String::from("type plain = {p: int}\n@spice type t = {");
            for at in 1..fields {
                text.push_str(&format!("f{at}: int, "));
            }
            text.push_str(&format!("last: {last}}}"));
            let (arena, structure) = front(&text, true);
            let unit = Unit {
                opens: Opens {
                    nopervasives: true,
                    modules: &around.opens,
                },
                ..unit_of(&arena, &structure)
            };
            let mut side = around.library.worker();
            let mut answer = None;
            let count = steps::scope(|| {
                answer = Some(side.worker.check_unit(&unit, &mut side.units).map(|_| ()));
            });
            let expected = if last == "int" {
                Ok(())
            } else {
                Err(Stop::General)
            };
            assert_eq!(answer, Some(expected), "{fields} fields");
            (count, arena.plans().obligation_count() as u64)
        };
        let (small, many) = (of(1_000), of(10_000));
        println!("{last}: {small:?} {many:?}");
        assert!(
            many.0 * small.1 * 10 <= small.0 * many.1 * 13,
            "{small:?} {many:?}"
        );
    }
}
