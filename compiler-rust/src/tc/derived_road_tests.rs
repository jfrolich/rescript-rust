//! A unit with derived items compiled from what the new checker made of them against
//! the same unit compiled by today's (R6g, CHECKER_REWRITE.md 10.26, decisions 221 and
//! 231).

use super::decl_oracle::Library;
use super::derived_tests::{
    Generator, InlineRecords, OWNER, front, tagged_library, without_attributes,
};
use super::r5c_fork_tests::{
    Road, Same, both, declarations_with, interfaced_with, options, outcome,
};
use super::{Declined, Stop, steps};
use crate::binary_ast::derive::fixtures::RECORD_LIBRARY;
use crate::binary_ast::derive::plan::{Obligation, ObligationIdx};
use crate::driver::checker_probe::{
    Answer, Parsed, attempts, compiled, finished, kept, read, unmark_general_forms,
};
use crate::driver::{CheckerChoice, CompilerOptions, compile_source_in_process};
use crate::js_ir::ModuleFormat;
use crate::types::printtyp::Printtyp;
use crate::types::thread_store::begin_build;

const OPENS: &[&str] = &["Lib", "Owner"];

fn deriving(checker: CheckerChoice) -> CompilerOptions {
    CompilerOptions {
        spice_ppx: true,
        ..options(checker, OPENS, "-a")
    }
}

/// Every shape a codec has: the same JavaScript, publication and reads, by the new road.
pub(super) const UNITS: &[&str] = &[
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

/// Variants with inline records: one field and more, optional, with attributes, and in each
/// direction. The new checker declines an inline record still, so today's compiles them.
const INLINE: &[&str] = &[
    "@spice type t = A({x: int})",
    "@spice type t = A({x: int, y?: string}) | B | C({x: array<int>}) | D(int, string)",
    "@spice.encode type t = A({x: int, y: option<string>, z?: array<Owner.n>}) | B(bool)",
    "@spice.decode type t = A({x: int, y: option<string>, z?: array<Owner.n>}) | B(bool)",
    "@spice type t = A({@spice.key(\"k\") x: int, @spice.default(0) y: int, @spice.key(\"l\") z?: float}) | B({x: string})",
    "@spice type r = {x: int, y: string}\n@spice type t = A({y: int, x: r}) | B({x: string, y?: r})\nlet v = t_encode(A({y: 1, x: {x: 2, y: \"\"}}))\nlet w = x => switch x { | A({y}) => y | B({x}) => Array.length([x]) }",
];

/// Whether a unit with an inline record that compiles goes by the new road; the old one is
/// for `Declined::InlineRecord` alone.
fn inline_by_new(road: Road, answer: &Option<Answer>, text: &str) -> bool {
    let declined = Some(Ok(Err(Stop::Declined(Declined::InlineRecord))));
    assert!(
        road == Road::New || *answer == declined,
        "{answer:?}\n{text}"
    );
    road == Road::New
}

#[test]
fn an_inline_record_with_codecs_compiles_as_todays() {
    let tagged = tagged_library();
    for library in [RECORD_LIBRARY, tagged.as_str()] {
        let library = Library::new(&[("Lib", library), ("Owner", OWNER)]);
        for text in INLINE {
            match both(&library.registry, deriving(CheckerChoice::Old), false, text) {
                Ok(Same {
                    road,
                    answer,
                    error,
                }) => {
                    assert_eq!(error, None, "{text}");
                    inline_by_new(road, &answer, text);
                }
                Err(difference) => panic!("{difference}"),
            }
        }
    }
}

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

/// Variants with inline records: the unit, the unit behind an interface with the same
/// declarations and behind one that hides them, and a second unit that reads it as each
/// road published it. `TC_COUNT` units from seed `TC_FROM` on.
#[test]
fn a_generated_inline_record_compiles_as_todays() {
    use CheckerChoice::{New, Old};
    let number = |name, or| std::env::var(name).map_or(or, |text| text.parse().unwrap());
    let (from, count): (u64, u64) = (number("TC_FROM", 0), number("TC_COUNT", 100));
    unmark_general_forms();
    let tagged = tagged_library();
    let library = || Library::new(&[("Lib", &tagged), ("Owner", OWNER)]);
    // Accepted, by the new road, of those with a reader by the new road.
    let (mut accepted, mut by_new, mut readers) = (0u32, 0, 0);
    let mut wrong = Vec::new();
    for seed in from..from + count {
        // The type pool of one build has no room for the libraries of two thousand seeds.
        begin_build();
        let format = match seed % 2 {
            0 => ModuleFormat::EsModule,
            _ => ModuleFormat::CommonJs,
        };
        let deriving = |checker| CompilerOptions {
            output_module_format: Some(format),
            ..deriving(checker)
        };
        let InlineRecords { unit, reader } = Generator::inline_records(seed);
        match both(&library().registry, deriving(Old), false, &unit) {
            Ok(Same { error: Some(_), .. }) => continue,
            Ok(Same { road, answer, .. }) => {
                accepted += 1;
                by_new += u32::from(inline_by_new(road, &answer, &unit));
            }
            Err(difference) => {
                wrong.push(format!("seed {seed}\n{difference}"));
                continue;
            }
        }
        // Behind an interface.
        for interface in [unit.as_str(), "type t"] {
            let texts = [interface, &unit, "let y = 1"];
            let of = |road| interfaced_with(library(), deriving, [road; 2], format, texts).0;
            let (old, new) = (of(Old), of(New));
            if old != new || old.is_err() {
                wrong.push(format!(
                    "seed {seed}, behind {interface}\n{unit}\n--- old\n{old:#?}\n--- new\n{new:#?}"
                ));
            }
        }
        // Read by a second unit.
        let read = [Old, New].map(|road| {
            let mut library = library();
            library.add("Shape", &unit, &deriving(road)).unwrap();
            let same = both(&library.registry, deriving(Old), false, &reader);
            let done = outcome(&library.registry, &deriving(Old), false, &reader);
            (same, done.map(|done| done.0))
        });
        let [(old, old_done), (new, new_done)] = read;
        if old_done != new_done || old_done.is_err() {
            wrong.push(format!(
                "seed {seed}, the reader\n{unit}\n{reader}\n--- old\n{old_done:#?}\n--- new\n{new_done:#?}"
            ));
        }
        for same in [old, new] {
            match same {
                Ok(Same { road, answer, .. }) => {
                    readers += u32::from(inline_by_new(road, &answer, &reader));
                }
                Err(difference) => wrong.push(format!("seed {seed}, the reader\n{difference}")),
            }
        }
    }
    println!(
        "{count} units, {accepted} accepted, {by_new} by the new road, {readers} readers of {}",
        2 * accepted
    );
    let differ = wrong.len();
    wrong.truncate(3);
    assert!(differ == 0, "{differ} differ:\n{}", wrong.join("\n\n"));
    assert!(
        u64::from(accepted) * 4 >= count * 3,
        "{accepted} of {count} accepted"
    );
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
    let libraries = [RECORD_LIBRARY, &tagged_library()]
        .map(|library| Library::new(&[("Lib", library), ("Owner", OWNER)]));
    let both = |library: &Library, text: &str| match both(
        &library.registry,
        deriving(CheckerChoice::Old),
        false,
        text,
    ) {
        Ok(Same {
            road,
            answer,
            error,
        }) => (road, answer, error.is_none()),
        Err(difference) => panic!("{difference}"),
    };
    let marked = Some(Ok(Err(Stop::Declined(Declined::WarningAttribute))));
    for library in &libraries {
        for text in FALLING {
            assert_eq!(
                both(library, text),
                (Road::Old, marked.clone(), true),
                "{text}"
            );
        }
    }
    unmark_general_forms();
    for library in &libraries {
        for text in FALLING {
            assert_eq!(
                both(library, text),
                (Road::New, Some(Ok(Ok(()))), true),
                "{text}"
            );
        }
        // Refused by both, with today's text.
        let refused = both(library, "@spice type t = {@spice.default(\"x\") b: int}");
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
}

/// A unit with derived items and an interface: the codecs have their places in the
/// coercion, whatever the interface hides or puts in another order.
#[test]
fn a_derived_item_behind_an_interface_compiles_as_todays() {
    use CheckerChoice::{New, Old};
    unmark_general_forms();
    let tagged = tagged_library();
    let reader = "let y = Case.t_encode";
    // The interface, the implementation, a reader.
    let pairs = [
        (
            "@spice type t = {x: int}",
            "@spice type t = {x: int}",
            reader,
        ),
        (
            "let last: int\ntype t\nlet t_decode: JSON.t => result<t, Spice.decodeError>\nlet t_encode: t => JSON.t",
            "let first = 0\n@spice type t = {a: string, b?: array<int>}\nlet last = first",
            reader,
        ),
        (
            "let x: int",
            "@spice type t = A | B(int)\nlet x = 1",
            "let y = Case.x",
        ),
        // An external after the codecs, shown as a value.
        (
            "let id: int => int\n@spice type t = int",
            "@spice type t = int\nexternal id: int => int = \"id\"",
            reader,
        ),
        // A plan that does not hold.
        (
            "let x: int\n@spice type t = array<Owner.j>",
            "@spice type t = array<Owner.j>\nlet x = 1",
            reader,
        ),
    ];
    let mut wrong = Vec::new();
    for library in [RECORD_LIBRARY, tagged.as_str()] {
        for (interface, implementation, reader) in pairs {
            let texts = [interface, implementation, reader];
            for format in [ModuleFormat::EsModule, ModuleFormat::CommonJs] {
                let of = |roads| {
                    let library = Library::new(&[("Lib", library), ("Owner", OWNER)]);
                    interfaced_with(library, deriving, roads, format, texts)
                };
                let (old, _) = of([Old, Old]);
                for roads in [[New, New], [Old, New], [New, Old]] {
                    let (pair, new) = of(roads);
                    if new != (roads[1] == New) || pair != old || pair.is_err() {
                        wrong.push(format!(
                            "{texts:?}\n--- old\n{old:#?}\n--- {roads:?}, by the new road: {new}\n{pair:#?}"
                        ));
                    }
                }
            }
        }
    }
    let differ = wrong.len();
    wrong.truncate(2);
    assert!(differ == 0, "{differ} differ:\n{}", wrong.join("\n\n"));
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

/// A name of a type with arguments, as an argument of the type an item follows. Today's
/// checker gives the plan up there (`identity_endpoint` of `types/derived.rs`), and the
/// codecs of the general form have the place of the declaration. The new checker sees that
/// the type is not the JSON type and keeps the plan, whose codecs have no place on either
/// road. Nothing else differs (CHECKER_DEPARTURES.md, X-1).
#[test]
fn a_name_of_an_applied_type_keeps_the_plan_and_no_place() {
    let mut library = Library::new(&[("Lib", RECORD_LIBRARY), ("Owner", OWNER)]);
    let cs = "@spice type c = array<int>";
    library
        .add("Cs", cs, &deriving(CheckerChoice::Old))
        .unwrap();
    for (text, attempts_of_todays, places) in [
        // `u_encode`, `u_encodeJson` and `u_decode`.
        ("@spice type u = array<Cs.c>", 2, 3),
        // The whole unit is checked from its general form, so those of `c` too.
        (
            "@spice type c = Null.t<int>\n@spice type u = array<c>",
            2,
            6,
        ),
        // No name, so both keep the plan and publish no place.
        ("@spice type u = array<array<int>>", 1, 0),
    ] {
        let of = |checker| {
            let _ = (attempts(), compiled());
            let options = CompilerOptions {
                warning_specs: vec!["+a-109".into()],
                ..deriving(checker)
            };
            let done = outcome(&library.registry, &options, false, text).unwrap().0;
            (done, attempts(), compiled())
        };
        let (old, tried, _) = of(CheckerChoice::Old);
        assert_eq!(tried, attempts_of_todays, "{text}");
        let (new, tried, by_new) = of(CheckerChoice::New);
        assert_eq!((tried, by_new), (0, true), "{text}");
        assert_eq!(old.javascript, new.javascript, "{text}");
        assert_eq!(old.warnings, new.warnings, "{text}");
        assert_eq!(old.fingerprint, new.fingerprint, "{text}");
        let (old_types, old_places) = old.signature.split_once("== places\n").unwrap();
        let (new_types, new_places) = new.signature.split_once("== places\n").unwrap();
        assert_eq!(old_types, new_types, "{text}");
        assert_eq!(old_places.lines().count(), new_places.lines().count());
        let pairs = old_places.lines().zip(new_places.lines());
        let differ: Vec<_> = pairs.filter(|(old, new)| old != new).collect();
        assert_eq!(differ.len(), places, "{text}\n{differ:#?}");
        for (old, new) in differ {
            assert!(
                old.starts_with("value ") && old.contains("Case.res"),
                "{old}"
            );
            assert!(new.starts_with("value ") && new.contains("_none_"), "{new}");
        }
    }
}

/// A unit is finished with the syntax its rows were made from: the first, and the general
/// form when a plan of the first does not hold. No program shows the wrong one, as both are
/// made from the same source.
#[test]
fn a_unit_is_finished_with_the_syntax_it_was_checked_from() {
    let library = Library::new(&[("Lib", &tagged_library()), ("Owner", OWNER)]);
    for (text, plan_holds) in [
        ("@spice type rows = array<Owner.n>", true),
        ("@spice type rows = array<Owner.j>", false),
    ] {
        let (first, general) = (front(text, true), general_form(text));
        let first_arena: *const _ = &first.0;
        let _ = compiled();
        let with_first = finished(
            &library.registry,
            &deriving(CheckerChoice::New),
            &first,
            &general,
            |_, arena| std::ptr::eq(arena, first_arena),
        );
        assert!(compiled(), "{text}");
        assert_eq!(with_first, plan_holds, "{text}");
    }
}

/// The general form of `text`, without what the new checker declines it for.
fn general_form(text: &str) -> impl Fn() -> Parsed {
    move || {
        let (arena, mut tree) = front(text, false);
        without_attributes(&arena, &mut tree);
        (arena, tree)
    }
}

/// Every constructor of a plan has the arguments and the result in the tables that today's
/// checker gives it. Of a constructor with more arguments than one the lowering takes the
/// types for its variables alone, so no JavaScript shows a wrong one.
#[test]
fn the_constructors_of_a_plan_have_the_types_of_todays() {
    let library = Library::new(&[("Lib", &tagged_library()), ("Owner", OWNER)]);
    let text = "@spice type t = A | B(int) | C(string, array<int>, option<bool>)";
    let first = front(text, true);
    let types = |checker| {
        let _ = compiled();
        let options = deriving(checker);
        let general = general_form(text);
        let types = finished(
            &library.registry,
            &options,
            &first,
            &general,
            |tctx, arena| {
                let plans = arena.plans();
                let table = &tctx.typed.derived;
                let print = |ty| Printtyp::new(tctx.type_ctx).type_expr(ty);
                let all = (0..plans.obligation_count()).map(|at| ObligationIdx(at as u32));
                all.filter(|&at| matches!(plans.obligation(at), Obligation::Constructor { .. }))
                    .map(|at| {
                        let (_, _, result) = table.constructor(at);
                        let args = table.constructor_args(at).iter().map(|&ty| print(ty));
                        (args.collect::<Vec<_>>(), print(result))
                    })
                    .collect::<Vec<_>>()
            },
        );
        assert_eq!(compiled(), checker == CheckerChoice::New);
        types
    };
    let old = types(CheckerChoice::Old);
    assert_eq!(old, types(CheckerChoice::New));
    let three = ["string", "array<int>", "option<bool>"];
    // In both encoders and in the decoder.
    assert_eq!(
        old.iter().filter(|(args, _)| *args == three).count(),
        3,
        "{old:#?}"
    );
}

/// GenType reads the declarations of a unit without an annotation when an annotated one
/// reaches it: the same of a unit with derived items on both roads, by a plan and by the
/// general form.
#[test]
fn gentype_reads_the_declarations_beside_derived_items() {
    let library = Library::new(&[("Lib", &tagged_library()), ("Owner", OWNER)]);
    unmark_general_forms();
    for (text, holds) in [
        (
            "@spice type props = {name: string, ids?: array<Owner.n>, other: option<Owner.r>}",
            "ids",
        ),
        (
            "@spice type t = A | B(int) | C(string, array<Owner.n>)\ntype u<'k> = ('k, t)",
            "\"k\"",
        ),
        (
            "@spice type rows = array<Owner.n>\ntype props = {rows: rows}",
            "rows",
        ),
        // A plan that does not hold.
        (
            "@spice type rows = array<Owner.j>\ntype props = {rows: rows}",
            "rows",
        ),
    ] {
        let of = |checker| declarations_with(&library.registry, deriving(checker), text);
        let old = of(CheckerChoice::Old);
        let _ = compiled();
        let new = of(CheckerChoice::New);
        assert!(compiled(), "{text}: {:?}", kept());
        assert_eq!(old, new, "{text}");
        assert!(new.contains(holds), "{text}: {new}");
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
