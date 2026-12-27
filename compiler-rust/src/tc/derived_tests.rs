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
use crate::binary_ast::derive::plan::ObligationIdx;
use crate::diagnostics::WarningConfig;
use crate::driver::{CompilerOptions, DerivedPath, run_implementation_frontend};
use crate::parse_arena::ParseArena;
use crate::parser::ast::{StructureItem, StructureItemDesc};
use crate::parser::longident::Longident;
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
pub(super) const OWNER: &str = "open Lib
type j = JSON.t
let j_encodeJson = (v: j): JSON.t => v
let j_encode = j_encodeJson
let j_decode = (v: JSON.t): Spice.result<j> => Ok(v)
type n = int
let n_encodeJson = Spice.intToJson
let n_encode = n_encodeJson
let n_decode = Spice.intFromJson
type old = int
@deprecated(\"encoder gone\") let old_encodeJson = Spice.intToJson
@deprecated(\"decoder gone\") let old_decode = Spice.intFromJson
type r = {base: int}
let r_encodeJson = (_: r): JSON.t => JSON.Null
let r_encode = r_encodeJson
let r_decode = (_: JSON.t): Spice.result<r> => Ok({base: 0})
module A = {
  type t = int
  let t_encodeJson = Spice.intToJson
  let t_encode = t_encodeJson
  let t_decode = Spice.intFromJson
}
module B = {
  type t = r
  let t_encodeJson = r_encodeJson
  let t_encode = t_encodeJson
  let t_decode = r_decode
}
";

/// The codecs of dictionaries, which `RECORD_LIBRARY` does not have, with the types of
/// those in `tests/ppx_spice/src/Spice.res`.
const DICTS: &str = "\
  let dictToJson = (_: 'a => JSON.t, _: dict<'a>): JSON.t => JSON.Null
  let dictOptionalToJson = (_: 'a => option<JSON.t>, _: dict<'a>): JSON.t => JSON.Null
  let dictFromJson = (_: JSON.t => result<'a>, j: JSON.t): result<dict<'a>> =>
    Error({path: \"\", message: \"Not a dict\", value: j})
";

/// `RECORD_LIBRARY` with tagged variants for the JSON type and `Null.t`. A codec has
/// the same types and the same body over it, and the new checker does not know a match
/// on an untagged variant yet, which every body has.
pub(super) fn tagged_library() -> String {
    RECORD_LIBRARY
        .replace("@unboxed", "")
        .replace("@as(null) ", "")
        .replace(
            "  let filterOptional =",
            &format!("{DICTS}  let filterOptional ="),
        )
}

/// A library that takes the arguments of one codec one at a time.
const CURRIED: &str = "open Lib
module Spice = {
  include Spice
  let arrayToJson = (e: 'a => JSON.t) => (v: array<'a>): JSON.t => Spice.arrayToJson(e, v)
}
";

/// `text` after the front end, which accepts it.
pub(super) fn front(text: &str, plans: bool) -> (ParseArena, Vec<StructureItem>) {
    try_front(text, plans).unwrap_or_else(|error| panic!("{error}\n{text}"))
}

/// `text` after the front end, or its error.
fn try_front(text: &str, plans: bool) -> Result<(ParseArena, Vec<StructureItem>), String> {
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
    let structure = frontend.map_err(|error| error.to_string())?.structure;
    Ok((parser.into_arena(), structure))
}

/// The bindings of items without their attributes. The derive puts
/// `@warning("-32")` on each, for which the new checker declines a unit still; it
/// changes no type and no verdict.
pub(crate) fn without_attributes(arena: &ParseArena, structure: &mut [StructureItem]) {
    for item in structure {
        if let StructureItemDesc::Pstr_value((_, list)) = &mut item.pstr_desc {
            let mut bindings = arena.vb_list(*list).to_vec();
            for binding in &mut bindings {
                binding.pvb_attributes = Default::default();
            }
            *list = arena.push_shared_vb_list(&bindings);
        }
    }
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
        let (arena, mut structure) = front(text, plans);
        without_attributes(&arena, &mut structure);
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
    let library = tagged_library();
    let tagged = Around::new(&[("Lib", &library), ("Owner", OWNER)]);
    let mut sides = (around.library.worker(), tagged.library.worker());
    for text in [
        "@spice type t = {x: int}",
        "@spice type t = {label: string, value: array<option<int>>}",
        "@spice type t = {a: option<string>, b?: int, c: Null.t<float>}",
        "@spice type t = {@spice.default(0) b: int, @spice.default(1.5) c: float, d?: bool}",
        "@spice type inner = {value: int}\n@spice.decode type outer = {one: inner}",
        "@spice type a = {x: int}\n@spice.encode type b = {x: int, y: string}",
        "@spice type t = A | B(int) | C(string, array<int>)",
        "@spice type a = A(int)\n@spice type b = A(string) | B(a)",
        // An inline record is one argument, and its labels are found by its type.
        "@spice type t = A({x: int, y?: string}) | B | C({x: array<int>})",
        "@spice type t = {a: JSON.t, b: array<int>}",
        "@spice type j = JSON.t",
        "@spice type rows = array<Owner.n>",
        "@spice type rows = option<array<Owner.n>>",
        "@spice type t = {a: Owner.n, b: option<Owner.j>}",
    ] {
        around.agrees(&mut sides.0, text);
        tagged.agrees(&mut sides.1, text);
        let (general, _) = tagged.new_checker(&mut sides.1, text, false);
        assert!(general.is_ok(), "{text}: {general:?}");
    }
}

/// A derived item is one of its module: a member of it, and no value of the unit
/// around it.
/// The derive leaves a module in an expression as it is, so there is none in one.
#[test]
fn a_derived_item_in_a_module_is_a_member_of_it() {
    let around = Around::new(&[("Lib", RECORD_LIBRARY)]);
    let mut side = around.library.worker();
    let inside = "@spice type t = {x: int}";
    for (text, accepted) in [
        (
            format!("module M = {{\n{inside}\n}}\nlet f = M.t_encode\nlet g = M.t_decode"),
            true,
        ),
        (
            format!("module M = {{\n{inside}\n}}\nlet f = t_encode"),
            false,
        ),
    ] {
        assert_eq!(around.today(&text).is_ok(), accepted, "{text}");
        let (arena, structure) = front(&text, true);
        assert!(arena.plans().item_count() > 0, "{text}: no plan");
        let unit = Unit {
            opens: Opens {
                nopervasives: true,
                modules: &around.opens,
            },
            ..unit_of(&arena, &structure)
        };
        let checked = side.worker.check_unit(&unit, &mut side.units).map(drop);
        let expected = if accepted { Ok(()) } else { Err(Stop::Error) };
        assert_eq!(checked, expected, "{text}");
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
    let shadowed = Around::new(&[
        ("Lib", RECORD_LIBRARY),
        ("Shadow", "type mine = Ok(int) | Bad"),
    ]);
    let mut cases = vec![
        (&curried, "@spice.encode type t = array<A.t>"),
        (&shadowed, "@spice type r = {a: int}"),
    ];
    cases.extend(FAILING.map(|text| (&plain, text)));
    cases.extend(
        [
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

const HOLDS: Result<(), Stop> = Ok(());
const GENERAL: Result<(), Stop> = Err(Stop::General);

/// What a unit declares itself before a derived item, which names the library by its
/// written path: the unit's first lines, the item, and what the new checker answers from
/// its plan. A value of another type is used as it is, by the general form too.
const REPLACED: &[(&str, &str, Result<(), Stop>)] = &[
    // The library's own values, in a module of the unit, by an alias and by an `open`.
    (
        "module Spice = {let intToJson = Spice.intToJson}",
        "@spice.encode type t = int",
        HOLDS,
    ),
    (
        "module Spice = Spice",
        "@spice type t = {x: int, y?: string}",
        HOLDS,
    ),
    (
        "module Spice = Lib.Spice\nmodule JSON = Lib.JSON",
        "@spice type t = A | B(int)",
        HOLDS,
    ),
    ("open Lib", "@spice type t = {x: int}", HOLDS),
    (
        "module Own = {module Spice = Spice}\nopen Own",
        "@spice type t = {x: int}",
        HOLDS,
    ),
    (
        "module Own = {module JSON = JSON\nmodule Array = Array}\nopen Own",
        "@spice type t = A | B(int)",
        HOLDS,
    ),
    // One replaced: another arity, a label, too general, another argument or result, none.
    (
        "module Spice = {let intToJson = (_: int, _: int) => JSON.Null}",
        "@spice.encode type t = int",
        GENERAL,
    ),
    (
        "module Spice = {let intToJson = (~v: int) => {let _ = v\nJSON.Null}}",
        "@spice.encode type t = int",
        GENERAL,
    ),
    (
        "module Spice = {let intToJson = (_: int) => (_: int) => JSON.Null}",
        "@spice.encode type t = int",
        HOLDS,
    ),
    (
        "module Spice = {let intToJson = _ => JSON.Null}",
        "@spice.encode type t = int",
        HOLDS,
    ),
    (
        "module Spice = {let intToJson = (_: string) => JSON.Null}",
        "@spice.encode type t = int",
        HOLDS,
    ),
    (
        "module Spice = {let intToJson = (_: int) => 1}",
        "@spice.encode type t = int",
        HOLDS,
    ),
    (
        "module Spice = {external intToJson: int => JSON.t = \"%raw\"}",
        "@spice.encode type t = int",
        GENERAL,
    ),
    (
        "module Spice = {let stringToJson = 1}",
        "@spice.encode type t = int",
        GENERAL,
    ),
    (
        "module Spice = {let intToJson = Spice.intToJson\nlet arrayToJson = (f: 'a => JSON.t) => (_: array<'a>) => {let _ = f\nJSON.Null}}",
        "@spice.encode type t = array<int>",
        GENERAL,
    ),
    (
        "module Own = {module Spice = {let intToJson = (_: int) => 1}}\nopen Own",
        "@spice.encode type t = int",
        HOLDS,
    ),
    (
        "module Own = {module Spice = {let intToJson = Spice.intToJson}}\nopen Own",
        "@spice.encode type t = int",
        HOLDS,
    ),
    // The JSON type: another one, one with a parameter, without a constructor, private.
    (
        "module JSON = {type rec t = Null | Object(dict<t>) | String(string)}",
        "@spice.encode type t = {x: int}",
        GENERAL,
    ),
    (
        "module JSON = {type t<'a> = Object(dict<'a>)}",
        "@spice.encode type t = {x: int}",
        GENERAL,
    ),
    (
        "module JSON = {type t = JSON.t}",
        "@spice.encode type t = {x: int}",
        GENERAL,
    ),
    (
        "module JSON = {type t = JSON.t}",
        "@spice.encode type t = int",
        HOLDS,
    ),
    (
        "module JSON = {type t = int}",
        "@spice.encode type t = int",
        HOLDS,
    ),
    (
        "module JSON = {type t = int}\nmodule Spice = {let intToJson = (v: int) => v}",
        "@spice.encode type t = int",
        HOLDS,
    ),
    (
        "module JSON = {type rec t = private Object(dict<t>) | Null}",
        "@spice.encode type t = {x: int}",
        GENERAL,
    ),
    // What a record and a variant read.
    (
        "module Array = {let length = 1}",
        "@spice.decode type t = A(int) | B",
        GENERAL,
    ),
    (
        "module Array = {let length = (_: array<int>) => 1}",
        "@spice.decode type t = A(int) | B",
        GENERAL,
    ),
    (
        "module Option = {let map = 1\nlet getOr = 2}",
        "@spice.decode type t = {@spice.default(0) x: int}",
        GENERAL,
    ),
    (
        "module Dict = {let get = (_: int) => 1}",
        "@spice.decode type t = {x: int}",
        GENERAL,
    ),
    // A constructor and a type of the unit itself.
    (
        "type result<'a, 'b> = int",
        "@spice.decode type t = {x: int}",
        HOLDS,
    ),
];

/// A plan that holds in such a unit gives the types and the warnings of the general form
/// in today's checker; one that does not asks for the general form.
#[test]
fn a_unit_that_replaces_a_part_of_the_library() {
    let library = tagged_library();
    let mut wrong = Vec::new();
    for library in [RECORD_LIBRARY, &library] {
        let around = Around::new(&[("Lib", library)]);
        let mut side = around.library.worker();
        for (own, item, expected) in REPLACED {
            let text = format!("{own}\n{item}");
            let today = around.today(&text);
            let (plan, items) = around.new_checker(&mut side, &text, true);
            let (general, _) = around.new_checker(&mut side, &text, false);
            let right = match &plan {
                Ok(values) => today.as_ref() == Ok(values),
                Err(Stop::General | Stop::Declined(_)) => true,
                Err(Stop::Error) => false,
            };
            let same = match &general {
                Err(Stop::Declined(_)) => true,
                Ok(values) => today.as_ref() == Ok(values),
                Err(_) => today.is_err(),
            };
            if items == 0
                || !right
                || !same
                || plan.as_ref().map(|_| ()) != expected.as_ref().map(|_| ())
            {
                wrong.push(format!(
                    "{text}\n  plan {plan:?}\n  general {general:?}\n  today {today:?}"
                ));
            }
            if plan.is_ok() && today.is_ok() {
                let options = CompilerOptions {
                    warning_specs: vec![RAISED.to_string()],
                    ..options(&around.opens, false)
                };
                let (arena, structure) = front(&text, true);
                let unit = Unit {
                    opens: Opens {
                        nopervasives: true,
                        modules: &around.opens,
                    },
                    ..unit_of(&arena, &structure)
                };
                let new = reports_of(&mut side, &unit, &text);
                let old = todays_reports_with(&around.library, &options, &text);
                if new != old {
                    wrong.push(format!("{text}\n  warnings {new:?}\n  today {old:?}"));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// Each condition of an obligation: a unit that is opened last, a unit, and the
/// obligation that does not hold. Without the condition a later one fails, or none.
const CONDITIONS: &[(&str, &str, &str)] = &[
    (
        "module JSON = {type t<'a> = Object(dict<'a>)}",
        "@spice.encode type t = {x: int}",
        "type _.t",
    ),
    (
        "module JSON = {type rec t = Object(dict<t>): t | Null: t}",
        "@spice.encode type t = {x: int}",
        "constructor _.Object",
    ),
    (
        "module JSON = {type rec t = private Object(dict<t>) | Null}",
        "@spice.encode type t = {x: int}",
        "constructor _.Object",
    ),
    (
        "module Spice = {include Spice; external intToJson: int => JSON.t = \"%raw\"}",
        "@spice.encode type t = array<int>",
        "value _.intToJson",
    ),
    (
        "module Spice = {
          include Spice
          external error: (~path: string=?, string, JSON.t) => result<'a> = \"%array_unsafe_set\"
        }",
        "@spice.decode type t = {x: int}",
        "value _.error",
    ),
    // A value of any type: inference makes the arrow where it is applied.
    (
        "module Spice = {include Spice; let intToJson = %raw(`1`)}",
        "@spice.encode type t = int",
        "value _.intToJson",
    ),
    (
        // An error of another type, which every value of the body agrees on.
        "module Spice = {
          include Spice
          let intFromJson = (_: JSON.t) => Error(1)
          let error = (~path=?, _: string, _: JSON.t) => {
            let _: option<string> = path
            Error(1)
          }
        }",
        "@spice.decode type t = {x: int}",
        "type _.decodeError",
    ),
    // `Ok` of another type, where nothing else says that the result is `result`.
    (
        "type mine<'a, 'b> = Ok('a) | Error('b)
        module Spice = {
          include Spice
          let rec error = (~path=?, message: string, value: JSON.t) => error(~path?, message, value)
        }",
        "@spice.decode type t = A | B",
        "constructor Ok",
    ),
    // A codec of another type than the field's.
    (
        "",
        "type w = int
let w_encodeJson = Spice.stringToJson
let w_encode = Spice.stringToJson
let w_decode = Spice.stringFromJson
@spice.encode type t = {a: w}",
        "label a",
    ),
    (
        "",
        "type w = int
let w_decode = Spice.stringFromJson
@spice.decode type t = {a: w}",
        "label a",
    ),
];

#[test]
fn every_condition_of_an_obligation_is_asked() {
    let mut wrong = Vec::new();
    for &(unit, text, expected) in CONDITIONS {
        let unit = format!("open Lib\n{unit}");
        let around = Around::new(&[("Lib", RECORD_LIBRARY), ("Last", &unit)]);
        let mut side = around.library.worker();
        let (answer, _) = around.new_checker(&mut side, text, true);
        let last = side.worker.w.derived.last;
        let at = last.map_or("nothing".into(), |last| named(&front(text, true).0, last));
        if answer != Err(Stop::General) || at != expected {
            wrong.push(format!(
                "{unit}\n{text}\n  {expected}, not {at}: {answer:?}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// The labels of a planned record are asked to be all of one record, in order. The derive
/// plans no group that shares a label, so here another record is put between the
/// declaration and its item.
#[test]
fn the_labels_of_a_planned_record_are_all_of_one() {
    let around = Around::new(&[("Lib", RECORD_LIBRARY)]);
    for (own, other, expected) in [
        ("{x: int}", "{x: int}", None),
        ("{x: int, y: int}", "{x: int, y: int}", None),
        ("{x: int}", "{z: int}", None),
        ("{x: int}", "{x: int, y: int}", Some("label x")),
        ("{x: int}", "{y: int, x: int}", Some("label x")),
        ("{y: int}", "{x: int, y: int, z: int}", Some("label y")),
        ("{x: int, y: int}", "{y: int, x: int}", Some("label x")),
        ("{x: int, y: int}", "{x: int}", Some("label y")),
    ] {
        let text = format!("@spice.decode type a = {own}\ntype b = {other}");
        let (arena, mut structure) = front(&text, true);
        assert_eq!((structure.len(), arena.plans().item_count()), (3, 1));
        structure.swap(1, 2);
        let unit = Unit {
            opens: Opens {
                nopervasives: true,
                modules: &around.opens,
            },
            ..unit_of(&arena, &structure)
        };
        let mut side = around.library.worker();
        let answer = side.worker.check_unit(&unit, &mut side.units).map(|_| ());
        match expected {
            None => assert_eq!(answer, Ok(()), "{text}"),
            Some(expected) => {
                assert_eq!(answer, Err(Stop::General), "{text}");
                let last = side.worker.w.derived.last.unwrap();
                assert_eq!(named(&arena, last), expected, "{text}");
            }
        }
    }
}

/// In a group without `rec` the codecs take a label or a constructor from the first
/// declaration that has it. Such a group has no plan, so today's checker gives the same
/// answer whether plans are on or off, and the new checker the same.
#[test]
fn a_group_that_shares_a_name_is_checked_from_its_general_form() {
    let library = tagged_library();
    let around = Around::new(&[("Lib", &library)]);
    let mut side = around.library.worker();
    // The owner of the codec's type, or none for a unit that is refused.
    for (text, owner) in [
        ("type b = {x: int}\nMARK and a = {x: int}", Some("b")),
        ("MARK type a = {x: int}\nand b = {x: int}", Some("a")),
        (
            "type b = {x: int}\nand c = {x: int}\nMARK and a = {x: int}",
            Some("b"),
        ),
        (
            "type b = {x: int}\nMARK and a = {x: int}\nand c = {x: int}",
            Some("b"),
        ),
        (
            "type b = {x: int}\nand k = {z: int}\nMARK and a = {x: int}",
            Some("b"),
        ),
        (
            "type b = {x: int, y: int}\nMARK and a = {x: int}",
            Some("a"),
        ),
        ("type b = {x?: int}\nMARK and a = {x: option<int>}", None),
        ("type b = {x: option<int>}\nMARK and a = {x?: int}", None),
    ] {
        let text = text.replace("MARK", "@spice.decode");
        let today = around.today(&text);
        let with_plans = todays_answer_with(
            &around.library.registry,
            &options(&around.opens, true),
            &text,
        );
        let with_plans = with_plans.map(|signature| values_of(&without_positions(&signature)));
        assert_eq!(with_plans, today, "{text}");
        let (new, items) = around.new_checker(&mut side, &text, true);
        assert_eq!(items, 0, "{text}");
        match (owner, &today) {
            (Some(owner), Ok(values)) => {
                assert!(values.contains(&format!("({owner})")), "{text}\n{values}");
                assert_eq!(new.as_ref(), Ok(values), "{text}");
            }
            (None, Err(_)) => assert_eq!(new, Err(Stop::Error), "{text}"),
            _ => panic!("{text}: {today:?}"),
        }
    }
}

/// A private type of the unit is matched on by its encoder and built by its decoder, so
/// the first is accepted and the second falls back to its general form, which is refused.
#[test]
fn a_private_type_is_encoded_and_not_decoded() {
    let around = Around::new(&[("Lib", RECORD_LIBRARY)]);
    let mut side = around.library.worker();
    for body in ["A(int) | B", "{a: int}"] {
        for (derive, accepted) in [("@spice.encode", true), ("@spice.decode", false)] {
            let text = format!("{derive} type t = private {body}");
            assert_eq!(around.today(&text).is_ok(), accepted, "{text}");
            let (answer, items) = around.new_checker(&mut side, &text, true);
            assert_eq!(items, 1, "{text}");
            let expected = if accepted { Ok(()) } else { Err(Stop::General) };
            assert_eq!(answer.map(drop), expected, "{text}");
        }
    }
}

/// Two candidates of a name are a warning when 41 is on, which only the general form
/// says; when it is off the plan holds.
#[test]
fn two_candidates_fall_back_when_they_are_a_warning() {
    let around = Around::new(&[("Lib", RECORD_LIBRARY)]);
    let text = "type other = {x: int}\n@spice.decode type t = {x: int}";
    let (arena, structure) = front(text, true);
    let mut on = WarningConfig::new();
    on.parse("+41").unwrap();
    let mut off = WarningConfig::new();
    off.parse("-41").unwrap();
    for (warnings, expected) in [(&on, Err(Stop::General)), (&off, Ok(()))] {
        let unit = Unit {
            opens: Opens {
                nopervasives: true,
                modules: &around.opens,
            },
            warnings,
            ..unit_of(&arena, &structure)
        };
        let mut side = around.library.worker();
        let answer = side.worker.check_unit(&unit, &mut side.units).map(|_| ());
        assert_eq!(answer, expected);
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

/// A type of a generated unit that has codecs: its name and which.
#[derive(Clone)]
struct Coded {
    name: String,
    encoder: bool,
    decoder: bool,
    parameter: bool,
}

/// A generated unit. The new checker does not know `@as` yet, which changes no type
/// of a codec: `plain` is `text` without it, what the new checker is given when it
/// declines `text`.
pub(super) struct Case {
    text: String,
    pub(super) plain: String,
}

/// The `@as` of the member at a position of its declaration: two of one name are an
/// error.
fn renamed(at: u64) -> String {
    format!("@as(\"other{at}\") ")
}

const SPREAD: &str = "...Owner.r, ";

pub(super) struct Generator {
    random: Rng,
    known: Vec<Coded>,
    /// Which codecs the declaration being written derives.
    encoder: bool,
    decoder: bool,
}

impl Generator {
    fn one_in(&mut self, n: u64) -> bool {
        self.random.below(n) == 0
    }

    /// A type that has the codecs asked for, or now and then one that does not.
    fn ty(&mut self, depth: u32) -> String {
        if self.one_in(60) {
            return "plain".into();
        }
        let inner = |this: &mut Self| this.ty(depth - 1);
        match self.random.below(if depth == 0 { 10 } else { 16 }) {
            0 => "int".into(),
            1 => "string".into(),
            2 => "bool".into(),
            3 => "float".into(),
            4 => "JSON.t".into(),
            5 | 6 => {
                let of = ["Owner.n", "Owner.r", "Owner.A.t", "Owner.B.t", "Owner.j"];
                of[self.random.below(5) as usize].into()
            }
            7..=9 => {
                let any = self.one_in(30);
                let fits: Vec<Coded> = self
                    .known
                    .iter()
                    .filter(|ty| any || ty.encoder >= self.encoder && ty.decoder >= self.decoder)
                    .cloned()
                    .collect();
                if fits.is_empty() {
                    return "int".into();
                }
                let ty = &fits[self.random.below(fits.len() as u64) as usize];
                match ty.parameter {
                    true if depth > 0 => format!("{}<{}>", ty.name, inner(self)),
                    true => format!("{}<int>", ty.name),
                    false => ty.name.clone(),
                }
            }
            10 | 11 => format!("array<{}>", inner(self)),
            12 | 13 => format!("option<{}>", inner(self)),
            14 => format!("dict<{}>", inner(self)),
            _ => format!("Null.t<{}>", inner(self)),
        }
    }

    fn fields(&mut self, spread: bool) -> String {
        let mut text = String::from("{");
        if spread {
            text.push_str(SPREAD);
        }
        for at in 0..1 + self.random.below(4) {
            if self.one_in(12) {
                text.push_str(&renamed(at));
            }
            let field = match self.random.below(8) {
                0 => format!("@spice.key(\"k{at}\") f{at}: {}", self.ty(1)),
                1 => format!("@spice.default(0) f{at}: int"),
                2 => format!("@spice.default(\"d\") f{at}: string"),
                3 if self.one_in(6) => format!("@spice.default(\"d\") f{at}: int"),
                3 | 4 => format!("f{at}?: {}", self.ty(1)),
                _ => format!("f{at}: {}", self.ty(2)),
            };
            text.push_str(&field);
            text.push_str(", ");
        }
        text.truncate(text.len() - 2);
        text.push('}');
        text
    }

    fn constructors(&mut self, prefix: &str) -> String {
        let count = 1 + self.random.below(4);
        let mut all = Vec::new();
        for at in 0..count {
            let renamed = match self.one_in(12) {
                true => renamed(at),
                false => String::new(),
            };
            let arguments: Vec<String> = (0..self.random.below(3)).map(|_| self.ty(2)).collect();
            let arguments = match arguments.is_empty() {
                true => String::new(),
                false => format!("({})", arguments.join(", ")),
            };
            all.push(format!("| {renamed}{prefix}{at}{arguments}"));
        }
        all.join(" ")
    }

    /// One to four declarations with codecs, which can name those before them, with
    /// something between them that takes a name a body uses.
    pub(super) fn case(seed: u64) -> Case {
        let mut this = Generator {
            random: Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1),
            known: Vec::new(),
            encoder: true,
            decoder: true,
        };
        let mut text = String::from("type plain = {p: int}\n");
        for at in 0..1 + this.random.below(4) {
            if this.one_in(12) {
                text.push_str(match this.random.below(5) {
                    0 => "type mine = Ok(int) | Bad\n",
                    1 => "type mine = Some(int) | Bad\n",
                    2 => "type mine = None | Bad\n",
                    3 => "let t0_encodeJson = 1\n",
                    _ => "type labels = {f0: string, f1: int}\n",
                });
            }
            (this.encoder, this.decoder) = match this.random.below(6) {
                0 => (true, false),
                1 => (false, true),
                _ => (true, true),
            };
            let mark = match (this.encoder, this.decoder) {
                (true, false) => "@spice.encode ",
                (false, true) => "@spice.decode ",
                _ => "@spice ",
            };
            let shape = this.random.below(18);
            // The first declaration of the group of these two derives nothing.
            if shape < 16 {
                text.push_str(mark);
            }
            let coded = |name: String, parameter: bool, this: &Generator| Coded {
                name,
                encoder: this.encoder,
                decoder: this.decoder,
                parameter,
            };
            let parameter = shape == 0;
            match shape {
                0 => {
                    let rest = this.ty(1);
                    text.push_str(&format!(
                        "type t{at}<'a> = {{v: 'a, w: array<'a>, x: {rest}}}\n"
                    ));
                }
                1 => {
                    let rest = this.ty(1);
                    text.push_str(&format!(
                        "type rec t{at} = {{v: {rest}, next: option<t{at}>}}\n"
                    ));
                }
                2 => {
                    let rest = this.ty(1);
                    let body = format!("type rec t{at} = Leaf{at} | Node{at}(u{at}, {rest})");
                    text.push_str(&format!(
                        "{body}\n{mark}and u{at} = {{all: array<t{at}>}}\n"
                    ));
                    let other = coded(format!("u{at}"), false, &this);
                    this.known.push(other);
                }
                // Rare: both compilers refuse the codec of a record with a spread, and
                // the new checker declines the spread, so nothing is compared.
                3 => {
                    let spread = this.one_in(60);
                    let fields = this.fields(spread);
                    text.push_str(&format!("type t{at} = {fields}\n"));
                }
                4..=7 => {
                    let ty = this.ty(3);
                    text.push_str(&format!("type t{at} = {ty}\n"));
                }
                8..=11 => {
                    let fields = this.fields(false);
                    text.push_str(&format!("type t{at} = {fields}\n"));
                }
                // No `rec`: a label both have is the first one's, which can have more.
                16..=17 => {
                    let mut fields = this.fields(false);
                    let own = fields.trim_matches(['{', '}']).to_string();
                    let before = match this.random.below(6) {
                        // Both are of type `option<int>`, and only one is optional.
                        4 => {
                            fields = format!("{{same?: int, {own}}}");
                            format!("{{same: option<int>, {own}}}")
                        }
                        5 => {
                            fields = format!("{{same: option<int>, {own}}}");
                            format!("{{same?: int, {own}}}")
                        }
                        0 => format!("{{{own}, more: int}}"),
                        1 => format!("{{more: int, {own}}}"),
                        2 => fields.clone(),
                        _ => this.fields(false),
                    };
                    text.push_str(&format!(
                        "type g{at} = {before}\n{mark}and t{at} = {fields}\n"
                    ));
                }
                _ => {
                    let constructors = this.constructors(&format!("C{at}"));
                    text.push_str(&format!("type t{at} = {constructors}\n"));
                }
            }
            let own = coded(format!("t{at}"), parameter, &this);
            this.known.push(own);
        }
        let plain = without_renames(&text);
        Case { text, plain }
    }

    /// A variant `t` with codecs of which one constructor at least has an inline record,
    /// after a declaration its fields can name.
    pub(super) fn inline_records(seed: u64) -> InlineRecords {
        let mut this = Generator {
            random: Rng(seed.wrapping_mul(0xd1b5_4a32_d192_ed03) | 1),
            known: Vec::new(),
            encoder: true,
            decoder: true,
        };
        (this.encoder, this.decoder) = match this.random.below(5) {
            0 => (true, false),
            1 => (false, true),
            _ => (true, true),
        };
        let mark = match (this.encoder, this.decoder) {
            (true, false) => "@spice.encode",
            (false, true) => "@spice.decode",
            _ => "@spice",
        };
        let before = this.fields(false);
        let mut unit = format!("type plain = {{p: int}}\n{mark} type before = {before}\n");
        this.known.push(Coded {
            name: "before".into(),
            encoder: this.encoder,
            decoder: this.decoder,
            parameter: false,
        });
        let count = 1 + this.random.below(4);
        let with_record = this.random.below(count);
        let mut reader = format!(
            "{mark} type all = {{one: Shape.t, more?: array<Shape.t>}}\n\
             {mark} type own = Own({{shape: Shape.t, before?: Shape.before}}) | Not\n"
        );
        unit.push_str(&format!("{mark} type t ="));
        for at in 0..count {
            let arguments = if at == with_record || !this.one_in(3) {
                // `f0` is there always.
                let fields = this.fields(false);
                let optional = if fields.contains("f0?:") { "?" } else { "" };
                reader.push_str(&format!(
                    "let f{at} = x => switch x {{ | Shape.C{at}({{f0}} as r) => \
                     (Some(Shape.C{at}(r)), Some(f0)) | _ => (None, None) }}\n\
                     let g{at} = x => switch x {{ | Shape.C{at}(r) => \
                     Shape.C{at}({{...r, f0: {optional}r.f0}}) | other => other }}\n"
                ));
                format!("({fields})")
            } else {
                let types: Vec<_> = (0..this.random.below(3)).map(|_| this.ty(2)).collect();
                match types.is_empty() {
                    true => String::new(),
                    false => format!("({})", types.join(", ")),
                }
            };
            unit.push_str(&format!(" | C{at}{arguments}"));
        }
        unit.push('\n');
        InlineRecords {
            unit: without_renames(&unit),
            reader,
        }
    }
}

/// [`Generator::inline_records`].
pub(super) struct InlineRecords {
    pub(super) unit: String,
    /// A unit that reads the first, named `Shape`: it derives codecs from the variant, and
    /// matches, copies and makes each of its inline records.
    pub(super) reader: String,
}

/// `text` without the [`renamed`] of its members.
fn without_renames(text: &str) -> String {
    (0..4).fold(text.to_string(), |text, at| text.replace(&renamed(at), ""))
}

/// What became of the generated units: how many of each fate, and the first one.
#[derive(Default)]
struct Fates(std::collections::BTreeMap<String, (u32, String)>);

impl Fates {
    fn count(&mut self, fate: String, text: &str) {
        let row = self.0.entry(fate).or_insert_with(|| (0, text.to_string()));
        row.0 += 1;
    }

    /// How many units have a fate with every one of `parts` in it.
    fn of(&self, parts: &[&str]) -> u32 {
        let rows = self.0.iter();
        rows.filter(|(fate, _)| parts.iter().all(|part| fate.contains(part)))
            .map(|(_, (count, _))| count)
            .sum()
    }
}

/// The obligation that did not hold, by its kind and the last name in it.
fn named(arena: &ParseArena, idx: ObligationIdx) -> String {
    use crate::binary_ast::derive::plan::Obligation;
    let obligation = arena.plans().obligation(idx);
    let kind = match obligation {
        Obligation::Value { .. } => "value",
        Obligation::Type { .. } => "type",
        Obligation::Label { .. } => "label",
        Obligation::Constructor { .. } => "constructor",
        Obligation::Literal { .. } => "literal",
        Obligation::Equal { .. } => "equal types",
        Obligation::NotJsonIdentity { .. } => "alias of JSON",
    };
    let name = obligation
        .name()
        .map(|name| match arena.get_longident(name) {
            Longident::Lident(text) => arena.get_string(*text).to_string(),
            Longident::Ldot(_, text) => format!("_.{}", arena.get_string(*text)),
            Longident::Lapply(..) => "applied".to_string(),
        });
    let own = |name: &String| name.starts_with(['t', 'u', 'C', 'f']) && !name.contains('.');
    match name {
        Some(name) if own(&name) => format!("{kind} of the unit"),
        Some(name) => format!("{kind} {name}"),
        None => kind.to_string(),
    }
}

impl Around {
    /// Check a generated unit every way there is, and say what was compared.
    ///
    /// Its values have the types today's checker gives those of the general form:
    /// from the plans when they hold, and from the general form always.
    fn fate(&self, side: &mut NewSide, seed: u64, fates: &mut Fates) {
        let Case { text, plain } = Generator::case(seed);
        if let Err(error) = try_front(&text, true) {
            assert!(self.today(&text).is_err(), "seed {seed}: {error}\n{text}");
            fates.count("the front end refuses".into(), &text);
            return;
        }
        let today = self.today(&text);
        let compare = |answer: &Result<String, Stop>, way: &str| match answer {
            Ok(values) if today.as_ref() == Ok(values) => "accepted".to_string(),
            Err(Stop::Error) if today.is_err() => "refused".to_string(),
            Ok(_) | Err(Stop::Error) => {
                println!("seed {seed}, {way}\n{text}\nnew   {answer:?}\ntoday {today:?}");
                "DIFFERS".to_string()
            }
            Err(Stop::Declined(reason)) => format!("declined {reason:?}"),
            Err(Stop::General) => "falls back".to_string(),
        };
        let (mut given, mut without) = (&text, "");
        let (mut planned, mut items) = self.new_checker(side, given, true);
        if matches!(planned, Err(Stop::Declined(_))) && plain != text {
            (given, without) = (&plain, ", without @as");
            (planned, items) = self.new_checker(side, given, true);
        }
        let mut plan = match items {
            0 => "no plan".to_string(),
            _ => format!("plan {}", compare(&planned, "plan")),
        };
        if planned == Err(Stop::General) {
            let (arena, _) = front(given, true);
            let last = side.worker.w.derived.last.expect("an obligation failed");
            plan = format!("{plan} at {}", named(&arena, last));
        }
        let (general, _) = self.new_checker(side, given, false);
        assert_ne!(general, Err(Stop::General), "seed {seed}: no plan\n{text}");
        let general = compare(&general, "general form");
        let verdict = if today.is_ok() { "accepts" } else { "refuses" };
        let fate = format!("{plan}; general form {general}; today {verdict}{without}");
        fates.count(fate, &text);
    }
}

/// Every generated unit is compared with today's checker: from its plans, and from
/// its general form. `TC_COUNT` units from seed `TC_FROM` on; the fates are printed.
#[test]
fn generated_items_agree_with_their_general_form() {
    let number = |name, or| std::env::var(name).map_or(or, |text| text.parse().unwrap());
    let (from, count): (u64, u64) = (number("TC_FROM", 0), number("TC_COUNT", 2_000));
    let library = tagged_library();
    let units = [("Lib", library.as_str()), ("Owner", OWNER)];
    let around = Around::new(&units);
    let curried = Around::new(&[units[0], units[1], ("Curried", CURRIED)]);
    let mut sides = (around.library.worker(), curried.library.worker());
    let mut fates = Fates::default();
    for seed in from..from + count {
        match seed % 20 {
            0 => curried.fate(&mut sides.1, seed, &mut fates),
            _ => around.fate(&mut sides.0, seed, &mut fates),
        }
    }
    let mut rows: Vec<_> = fates.0.iter().collect();
    rows.sort_by_key(|(_, (count, _))| std::cmp::Reverse(*count));
    for (fate, (count, _)) in &rows {
        println!("fate {count:6}  {fate}");
    }
    for (fate, (_, text)) in &rows {
        println!("first of {fate}:\n{text}");
    }
    assert_eq!(fates.of(&["DIFFERS"]), 0);
    let least = |parts: &[&str], share: u64| {
        let found = u64::from(fates.of(parts));
        assert!(found * share >= count, "{found} units: {parts:?}");
    };
    least(&["plan accepted; general form accepted"], 4);
    least(&["no plan; general form accepted"], 40);
    least(&["falls back", "general form accepted"], 200);
    least(&["falls back", "general form refused"], 40);
    let compared = fates.of(&["accepted"]) + fates.of(&["general form refused"]);
    assert!(
        u64::from(compared) * 20 >= count * 19,
        "{compared} of {count} units compared something"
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
