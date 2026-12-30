//! Tests of structures, aliases, opens and local modules (R5b-5, CHECKER_REWRITE.md
//! 10.22, decisions 110 to 122): the verdict and the warnings of today's checker.
//! Each verdict of the tables was OCaml's too.

use super::bridge::forms::Missing;
use super::bridge::rows::missing;
use super::decl_oracle::{Library, NewSide, Published, Verdict, old_options, parsed, unit_of};
use super::report_tests::{
    compare_reports, new_reports, reports_of, todays_reports, todays_reports_with,
};
use super::structure_oracle::{LIBRARY, generate};
use super::unit::{Unit, Worker};
use super::walk::ErrorKind;
use super::walk_oracle::{Ways, new_values, old_values, old_values_in};
use super::{Declined, Stop, steps};
use crate::diagnostics::WarningConfig;
use crate::driver::{CompilerOptions, compile_source_in_process};

const DEP: &str = "\
type t = A | B(int)
type r = {x: int, y: string}
let v = 1
module Sub = {
  type s = int
  let u = \"\"
  module Deep = {let d = 1.5}
}
module Again = Sub
@deprecated(\"gone\") module Old = {let o = 1}";

const CELL: &str = "type cell<'a> = {mutable contents: 'a}\nexternal ref: 'a => cell<'a> = \"%makeref\"\ntype opt<'a> = N | S('a)\n";

/// What today's checker says of `text`.
fn today(library: &Library, text: &str) -> bool {
    let options = CompilerOptions {
        check_only: true,
        nopervasives: true,
        warning_specs: vec!["-a".to_string()],
        ..Default::default()
    };
    let registry = &library.registry;
    compile_source_in_process(text, "Case.res", "Case", &options, registry, false, None).is_ok()
}

fn new(side: &mut NewSide, text: &str) -> Result<(), Stop> {
    let (arena, structure) = parsed(text);
    let NewSide { worker, units, .. } = side;
    worker
        .check_unit(&unit_of(&arena, &structure), units)
        .map(drop)
}

/// What [`difference`] lets through, counted.
#[derive(Default)]
struct LetThrough {
    /// Further texts of warning 8 (CHECKER_DEPARTURES.md, W-1).
    texts: usize,
}

/// What differs between the checkers in a unit both accept: the types of the values,
/// those of its modules too, then the warnings with their places and texts.
fn difference(
    library: &Library,
    side: &mut NewSide,
    text: &str,
    let_through: &mut LetThrough,
) -> Option<String> {
    let old = old_values_in(&library.registry, &[], text);
    let new = new_values(side, text, Ways::default());
    if old != new {
        return Some(format!("{text}\n  today {old:?}\n  new   {new:?}"));
    }
    let old = todays_reports(library, &[], text);
    let new = new_reports(side, &[], text);
    match compare_reports(&old, &new) {
        Ok(further) => {
            let_through.texts += further;
            None
        }
        Err(difference) => Some(format!("{text}\n  {difference}")),
    }
}

/// Generated units ([`generate`]), `TC_SEEDS` from `TC_FIRST_SEED` on, or those of the file `TC_TEXT`, which `////`
/// separates: the verdict, and [`difference`] where both accept. Today's checker recurses
/// with the depth of a unit: a debug build of it needs more than a test's stack for some.
#[test]
fn generated_units_of_modules_agree() {
    let thread = std::thread::Builder::new().stack_size(256 << 20);
    let run = thread.spawn(compare_generated_units).unwrap().join();
    if let Err(panic) = run {
        std::panic::resume_unwind(panic);
    }
}

fn compare_generated_units() {
    let texts: Vec<String> = match std::env::var("TC_TEXT") {
        Ok(file) => {
            let file = std::fs::read_to_string(file).expect("the file of TC_TEXT");
            let texts = file.split("////").skip(1);
            texts
                .map(|text| text.split_once('\n').expect("a name first").1.to_string())
                .collect()
        }
        Err(_) => {
            let first = std::env::var("TC_FIRST_SEED").map_or(0, |seed| seed.parse().unwrap());
            let count = std::env::var("TC_SEEDS").map_or(3_000, |count| count.parse().unwrap());
            (first..first + count).map(generate).collect()
        }
    };
    // The units his programs name are the ones of `member_tests`.
    let library = match std::env::var("TC_TEXT") {
        Ok(_) => super::member_oracle::whole_library(),
        Err(_) => Library::new(&[("Dep", LIBRARY)]),
    };
    let mut side = library.worker();
    let (mut accepted, mut refused, mut declined, mut unparsed) = (0, 0, 0, 0);
    let mut let_through = LetThrough::default();
    let mut reasons = std::collections::BTreeMap::new();
    let mut wrong = Vec::new();
    for text in &texts {
        if !super::member_tests::is_program(text) {
            unparsed += 1;
            continue;
        }
        let (old, new) = (today(&library, text), new(&mut side, text));
        match (old, new) {
            (_, Err(Stop::Declined(reason))) => {
                declined += 1;
                *reasons
                    .entry(format!("{reason:?}, today {old}"))
                    .or_insert(0) += 1;
            }
            (false, Err(Stop::Error)) => refused += 1,
            (true, Ok(())) => {
                accepted += 1;
                wrong.extend(difference(&library, &mut side, text, &mut let_through));
            }
            (old, new) => wrong.push(format!("{text}\n  today {old}, new {new:?}")),
        }
    }
    println!(
        "{} units: {accepted} accepted and compared, {refused} refused, {declined} declined, {unparsed} no program; {} further texts of warning 8 let through; {} differ",
        texts.len(),
        let_through.texts,
        wrong.len()
    );
    println!("declined: {reasons:?}");
    assert!(
        wrong.is_empty(),
        "{}",
        wrong[..wrong.len().min(40)].join("\n\n")
    );
    assert!(accepted * 5 > texts.len(), "{accepted} accepted");
}

/// Whether each program is accepted, by its text and by both checkers.
pub(super) fn judged(programs: &[(&str, bool)], before: &str) {
    let library = Library::new(&[("Dep", DEP)]);
    let mut side = library.worker();
    let mut wrong = Vec::new();
    for &(program, accepted) in programs {
        let text = format!("{before}{program}");
        let (old, new) = (today(&library, &text), new(&mut side, &text));
        let expected = if accepted { Ok(()) } else { Err(Stop::Error) };
        if old != accepted || new != expected {
            wrong.push(format!(
                "{program}\n  expected {accepted}, today {old}, new {new:?}"
            ));
        } else if accepted
            && let Some(difference) =
                difference(&library, &mut side, &text, &mut LetThrough::default())
        {
            wrong.push(difference);
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

#[test]
fn structures_aliases_and_opens() {
    judged(
        &[
            ("module M = {let x = 1}\nlet y: int = M.x", true),
            ("module M = {let x = 1}\nlet y: string = M.x", false),
            (
                "module M = {module N = {let x = 1}}\nlet y: int = M.N.x",
                true,
            ),
            ("module M = {type t = int\nlet x = M.y}", false),
            (
                "module N = {module M = {let x = 1}\nlet y = M.x}\nlet z = M.x",
                false,
            ),
            // Two of one shape are two.
            (
                "module A = {type t = X}\nmodule B = {type t = X}\nlet f = (a: A.t): B.t => a",
                false,
            ),
            (
                "module A = {type t = X}\nmodule B = A\nlet f = (a: A.t): A.t => a\nlet g = A.X",
                true,
            ),
            // A name once a structure, and once more in another.
            ("module M = {}\nmodule M = {}", false),
            ("module M = {}\nmodule M = Dep", false),
            ("module M = {module M = {let x = 1}\nlet y = M.x}", true),
            ("module M = {type t = int\ntype t = string}", false),
            ("module M = {type t = int and t = string}", false),
            ("type t = int\nmodule M = {type t = string}", true),
            ("open Dep\ntype t = int\nmodule Sub = {}", true),
            (
                "module M = {let x = 1\nlet x = \"\"}\nlet y: string = M.x",
                true,
            ),
            // Names of JavaScript.
            ("module M = {let \\\"a-b\" = 1\nlet \\\"a$b\" = 2}", false),
            ("module M = {let delete = 1\nlet \\\"$$delete\" = 2}", false),
            // An external has no field in JavaScript.
            (
                "module M = {external delete: int = \"%n\"\nlet \\\"$$delete\" = 1}",
                true,
            ),
            ("module N = {module P = {}\nlet \\\"P\" = 2}", false),
            ("module Q = {}\nlet \\\"Q\" = 2", false),
            (
                "module N = {let default = 1\nlet \\\"$$default\" = 2}",
                false,
            ),
            ("let default = 1\nlet \\\"$$default\" = 2", true),
            // Of a unit that has no module.
            ("let delete = 1\nlet \\\"$$delete\" = 2", false),
            ("let \\\"a-b\" = 1\nlet \\\"a$b\" = 2", false),
            ("let \\\"a-b\" = 1\nlet \\\"a-b\" = 2", true),
            ("let (\\\"a-b\", y) = (1, 2)\nlet \\\"a$b\" = y", false),
            // An exception and a value of one name, in a unit without a module.
            ("exception E\nlet \\\"E\" = 1", false),
            ("let \\\"E\" = 1\nexception E", false),
            ("exception F\nexception E = F\nlet \\\"E\" = 1", false),
            ("exception E\nlet e = 1", true),
            // Aliases.
            ("module N = Dep\nlet x: int = N.v", true),
            (
                "module N = Dep.Sub\nlet x: string = N.u\nlet y = N.Deep.d",
                true,
            ),
            ("module N = Dep.Nope", false),
            ("module N = Nope", false),
            (
                "module N = Dep\nmodule P = N.Again\nlet x: string = P.u",
                true,
            ),
            (
                "module M = {let x = 1}\nmodule N = M\nmodule P = N\nlet y: int = M.x",
                true,
            ),
            // Opens.
            ("open Dep\nlet x: int = v\nlet y: t = B(1)", true),
            ("open Dep.Sub\nlet x = v", false),
            ("open Dep\nopen Sub\nlet x: string = u", true),
            ("open Dep\nopen Again\nlet x: s = 1", true),
            ("open Nope", false),
            (
                "module A = {let y = 1}\nmodule B = {open A\nlet z = y}\nlet w = B.y",
                false,
            ),
            (
                "module A = {let y = 1}\nmodule B = {open A\nlet z = y}\nlet w = B.z",
                true,
            ),
            (
                "module A = {let y = 1}\nmodule B = {open A}\nlet w = y",
                false,
            ),
            ("let f = () => {open Dep\nv}\nlet g: unit => int = f", true),
            ("let f = () => {open Dep\nv}\nlet g = v", false),
            ("let f = (): string => {open Dep\nv}", false),
            ("let f = () => {open Nope\n1}", false),
            ("%%private(let a = 1)\nlet b = a", true),
            ("%%private(let a = 1)\nlet a = \"\"", true),
            // An expression that is an item of a module.
            ("module M = {let f = x => x\nf(1)}", true),
            ("module M = {nope}", false),
        ],
        "",
    );
}

/// Exceptions, and the loop around a module. Wrong bodies: one list of names for the
/// exceptions of a unit and its modules; a structure with an exception that is not
/// expansive; one with a second name of an exception that is. (R5b-6)
#[test]
fn exceptions_and_loops_around_structures() {
    judged(
        &[
            (
                "module M = {exception E(int)}\nlet a = M.E(1)\nlet f = x => switch x {| M.E(i) => i | _ => 0}",
                true,
            ),
            ("module M = {exception E\nexception E}", false),
            (
                "exception E\nmodule M = {exception E(int)\nlet a = E(1)}\nlet b = E",
                true,
            ),
            (
                "module M = {exception E(int)}\nexception F = M.E\nlet a = F(1)",
                true,
            ),
            ("module M = {exception E(int)}\nopen M\nlet a = E(1)", true),
            (
                "module M = {exception E(int)}\nopen M\nlet a = E(\"\")",
                false,
            ),
            (
                "module M = {exception E(int)}\nmodule N = M\nlet f = x => switch x {| M.E(i) => i | _ => 0}",
                true,
            ),
            (
                "let f = () => {module M = {exception E(int)}\nM.E(1)}",
                true,
            ),
            // Declared, one makes the structure expansive; bound again it does not.
            (
                "let f = {module M = {exception E}\nx => x}\nlet a = f(1)\nlet b = f(\"\")",
                false,
            ),
            (
                "let f = {module M = {module N = {exception E}}\nx => x}\nlet a = f(1)\nlet b = f(\"\")",
                false,
            ),
            (
                "let f = {module M = {exception E = Not_found}\nx => x}\nlet a = f(1)\nlet b = f(\"\")",
                true,
            ),
            ("module M = {exception E\nlet \\\"E\" = 1}", false),
            (
                "module M = {type t = A\nexception E(t)}\nlet a = M.E(M.A)",
                true,
            ),
            (
                "let f = () => {module M = {type t = A\nexception E(t)\nlet e = E(A)}\nM.e}",
                true,
            ),
            (
                "open Dep\nexception B(string)\nlet x = B(\"\")\nlet y: t = B(1)",
                true,
            ),
            (
                "module M = {type t = E\nexception E(int)}\nlet a = M.E(1)\nlet b: M.t = M.E",
                true,
            ),
            (
                "module M = {exception E(int)\ntype t = E}\nlet f = x => switch x {| M.E => 1}\nlet g = (x: exn) => switch x {| M.E(i) => i | _ => 0}",
                true,
            ),
            (
                "let rec f = x => {module M = {exception E(int)}\nf(x)}",
                true,
            ),
            ("module M = {exception E = Nope}", false),
            // A variable without a name.
            ("module M = {exception E([> #a])}", false),
            ("let f = () => {exception E([> #a])\n1}", false),
            ("type t = [#a]\nexception E([> t])", false),
            (
                "exception E([#a], {\"a\": int}, int => int)\nexception F = E",
                true,
            ),
            // A loop goes on in a module in it, and ends at a function.
            (
                "let f = () => while true {module M = {let x = {break}}\n()}",
                true,
            ),
            ("module M = {let x = {break}}", false),
            (
                "let f = () => while true {module M = {let x = () => {break}}\n()}",
                false,
            ),
        ],
        "",
    );
}

#[test]
fn a_local_module() {
    judged(
        &[
            (
                "let f = () => {module M = {let x = 1}\nM.x}\nlet g: unit => int = f",
                true,
            ),
            (
                "let f = () => {module M = {let x = 1}\nM.x}\nlet g = M.x",
                false,
            ),
            ("let f = () => {module M = {type t = A}\nM.A}", false),
            (
                "let f = () => {module M = {type t = int\nlet x: t = 1}\nM.x}\nlet g: unit => int = f",
                true,
            ),
            (
                "let f = () => {module M = {type t = A\nlet x = 1}\n(M.A, 1)}",
                false,
            ),
            (
                "let f = () => {module M = {type t = A\nlet g = a => switch a {| A => 1}}\nM.g(M.A)}",
                true,
            ),
            (
                "let f = x => {module M = {type t = A\nlet y = (z => z)(x == A)}\n1}",
                false,
            ),
            (
                "let f = x => {module M = {let y = x}\nM.y}\nlet g: int => int = f",
                true,
            ),
            // It is as general as its values.
            (
                "let f = {module M = {let id = x => x}\nM.id}\nlet g = (f(1), f(\"\"))",
                true,
            ),
            (
                "let f = {module M = {let c = (x => x)(1)}\nx => x}\nlet g = (f(1), f(\"\"))",
                false,
            ),
            (
                "let f = {module M = Dep\nx => x}\nlet g = (f(1), f(\"\"))",
                true,
            ),
            ("let f = {open Dep\nx => x}\nlet g = (f(1), f(\"\"))", true),
            // The variables of an annotation.
            (
                "let f = (x: 'a) => {module M = {let y: 'a = 1}\n(x: 'a)}\nlet g = (f(1), f(\"\"))",
                true,
            ),
            (
                "let f = (x: 'a) => {module M = {let y: 'a = 1\nlet z: 'a = \"\"}\n(x: 'a)}",
                true,
            ),
            (
                "let f = (x: 'a) => {module M = {module N = {let y: 'a = 1}}\nlet z: 'a = 1\nx}\nlet g = f(\"\")",
                false,
            ),
            // Aliases, and modules in modules in bodies.
            (
                "let f = () => {module N = Dep.Sub\nN.u}\nlet g: unit => string = f",
                true,
            ),
            ("let f = () => {module N = Nope\n1}", false),
            (
                "let f = () => {module M = {let y = {module N = {let z = 1}\nN.z}}\nM.y}\nlet g: unit => int = f",
                true,
            ),
            (
                "let rec f = x => {module M = {type t = int}\nopen Dep\nf(x)}",
                true,
            ),
        ],
        "external \\\"==\": ('a, 'a) => bool = \"%equal\"\n",
    );
}

/// Decisions 119 and 120: who may fill a variable that a value was left with.
#[test]
fn a_variable_left_weak_is_not_filled_by_a_later_type() {
    judged(
        &[
            (
                "module M = {type t = A\nlet r = ref(N)\nlet () = r.contents = S(A)}",
                true,
            ),
            (
                "module M = {type t = A\nlet r = ref(N)}\nlet () = M.r.contents = S(M.A)",
                false,
            ),
            (
                "module M = {type t = A\nlet r = ref(N)}\nlet () = M.r.contents = S(1)",
                true,
            ),
            ("module M = {type t = A\nlet r = ref(N)}", false),
            (
                "type z = Z\nmodule M = {let r = ref(N)}\nlet () = M.r.contents = S(Z)",
                true,
            ),
            (
                "module M = {let r = ref(N)}\ntype z = Z\nlet () = M.r.contents = S(Z)",
                false,
            ),
            (
                "let r = ref(N)\nmodule M = {type t = A}\nlet () = r.contents = S(M.A)",
                false,
            ),
            (
                "module M = {type t = A}\nlet r = ref(N)\nlet () = r.contents = S(M.A)",
                true,
            ),
            // After a module that leaves one, its types are older again.
            (
                "module M = {type t = A\nlet r = ref(N)}\nlet q = ref(N)\nlet () = q.contents = S(M.A)\nlet () = M.r.contents = S(1)",
                true,
            ),
            (
                "module M = {let r = ref(N)\ntype t = A}\nlet q = ref(N)\nlet () = q.contents = S(M.A)\nlet () = M.r.contents = S(1)",
                true,
            ),
            // A module in a module.
            (
                "module M = {module I = {type t = A}\nlet r = ref(N)\nlet () = r.contents = S(I.A)}",
                true,
            ),
            (
                "module M = {module I = {type t = A}\nlet r = ref(N)}\nlet () = M.r.contents = S(M.I.A)",
                false,
            ),
            (
                "module M = {module I = {type t = A\nlet r = ref(N)}\nlet () = I.r.contents = S(I.A)}",
                false,
            ),
            (
                "let q = ref(N)\nmodule M = {module I = {type t = A}\nlet r = ref(N)\nlet () = r.contents = S(I.A)}\nlet () = q.contents = S(1)",
                true,
            ),
            // A type with a type of the module in it, beside the variable.
            (
                "module M = {type t = A\nlet p = (x => x)((ref(N), A))}\nlet w = ref(N)\nlet () = w.contents = S(M.p)\nlet () = switch M.p {| (r, _) => r.contents = S(1)}",
                true,
            ),
            (
                "let w = ref(N)\nmodule M = {type t = A\nlet p = (x => x)((ref(N), A))}\nlet () = w.contents = S(M.p)\nlet () = switch M.p {| (r, _) => r.contents = S(1)}",
                false,
            ),
            // An abbreviation of an older type is that.
            (
                "type z = Z\nlet r = ref(N)\nmodule M = {type t = z}\nlet () = r.contents = S((Z: M.t))",
                true,
            ),
            (
                "let r = ref(N)\nmodule M = {type a = A\ntype t = a}\nlet () = r.contents = S((A: M.t))",
                false,
            ),
            // In a function.
            (
                "let f = () => {let r = ref(N)\nmodule M = {type t = A}\nr.contents = S(M.A)}",
                false,
            ),
            (
                "let f = () => {module M = {type t = A}\nlet r = ref(N)\nr.contents = S(M.A)}",
                true,
            ),
            (
                "let f = () => {module M = {type t = A\nlet r = ref(N)}\nM.r.contents = S(M.A)}",
                false,
            ),
            (
                "let f = () => {module M = {type t = A\nlet r = ref(N)}\nM.r.contents = S(1)}",
                true,
            ),
            (
                "let f = () => {module K = {type k = D}\nmodule M = {let r = ref(N)}\nM.r.contents = S(K.D)}",
                true,
            ),
            (
                "let f = () => {module M = {let r = ref(N)}\nmodule K = {type k = D}\nM.r.contents = S(K.D)}",
                false,
            ),
            (
                "let f = () => {let r = ref(N)\nmodule M = {type t = A}\nmodule K = {type k = D}\nr.contents = S(1)}",
                true,
            ),
            // Hidden by a later value of the name, it is no member.
            ("module M = {let r = ref(N)\nlet r = 1}", true),
            ("module M = {module I = {let r = ref(N)}}", false),
            ("%%private(let r = ref(N))\nlet x = 1", true),
            ("let f = {module M = {let r = ref(N)}\n1}", true),
        ],
        CELL,
    );
}

/// The same path before and after what changes its meaning: a new module of the name,
/// an open that has one, a scope that is left. A later use has its own answer.
#[test]
fn a_path_that_means_something_else_later() {
    judged(
        &[
            (
                "module M = {let x = 1}\nmodule P = {let a: int = M.x\nmodule M = {let x = \"\"}\nlet b: string = M.x}\nlet c: int = M.x",
                true,
            ),
            (
                "module M = {let x = 1}\nmodule P = {let a: int = M.x\nmodule M = {let x = \"\"}\nlet b: int = M.x}",
                false,
            ),
            (
                "module M = {let x = 1}\nmodule O = {module M = {let x = \"\"}}\nlet a: int = M.x\nopen O\nlet b: string = M.x",
                true,
            ),
            (
                "module M = {let x = 1}\nmodule O = {module M = {let x = \"\"}}\nlet a: int = M.x\nopen O\nlet b: int = M.x",
                false,
            ),
            // The open is left again.
            (
                "module M = {let x = 1}\nmodule O = {module M = {let x = \"\"}}\nlet a: int = M.x\nlet b: string = {open O\nM.x}\nlet c: int = M.x",
                true,
            ),
            (
                "module M = {let x = 1}\nmodule O = {module M = {let x = \"\"}}\nlet b: string = {open O\nM.x}\nlet c: string = M.x",
                false,
            ),
            (
                "module M = {let x = 1}\nlet a: int = M.x\nlet b: string = {module M = {let x = \"\"}\nM.x}\nlet c: int = M.x",
                true,
            ),
            (
                "module M = {let x = 1}\nlet a: int = M.x\nlet b: int = {module M = {let x = \"\"}\nM.x}",
                false,
            ),
            // A unit, then a module of its name.
            (
                "let a: int = Dep.v\nmodule Dep = {let v = \"\"}\nlet b: string = Dep.v",
                true,
            ),
            (
                "let a: int = Dep.v\nmodule Dep = {let v = \"\"}\nlet b: int = Dep.v",
                false,
            ),
            (
                "module N = Dep.Sub\nlet a: string = N.u\nmodule P = {module N = Dep.Sub.Deep\nlet b = N.d}",
                true,
            ),
            (
                "module N = Dep.Sub\nlet a: string = N.u\nmodule P = {module N = Dep.Sub.Deep\nlet b = N.u}",
                false,
            ),
            // Types, constructors and labels go through the same modules.
            (
                "let a = Dep.A\nmodule Dep = {type t = A(int)}\nlet b = Dep.A(1)",
                true,
            ),
            (
                "let a = Dep.A\nmodule Dep = {type t = A(int)}\nlet b = Dep.A",
                false,
            ),
            (
                "type a = Dep.t\nmodule Dep = {type t = int}\nlet b: Dep.t = 1",
                true,
            ),
            (
                "let a = {Dep.x: 1, y: \"\"}\nmodule Dep = {type r = {x: string}}\nlet b = {Dep.x: \"\"}",
                true,
            ),
            (
                "let a = {Dep.x: 1, y: \"\"}\nmodule Dep = {type r = {x: string}}\nlet b = {Dep.x: 1}",
                false,
            ),
            // Two paths that end alike.
            (
                "module P = {module M = {let x = 1}}\nmodule Q = {module M = {let x = \"\"}}\nlet a: int = P.M.x\nlet b: string = Q.M.x\nlet c: int = P.M.x",
                true,
            ),
            (
                "module P = {module M = {let x = 1}}\nmodule Q = {module M = {let x = \"\"}}\nlet a: int = P.M.x\nlet b: int = Q.M.x",
                false,
            ),
            (
                "module M = {let x = 1\nmodule M = {let x = \"\"}}\nlet a: int = M.x\nlet b: string = M.M.x\nlet c: int = M.x",
                true,
            ),
        ],
        "",
    );
}

/// The warnings of modules and opens: place, text and order.
#[test]
fn the_warnings_of_modules_and_opens() {
    let library = Library::new(&[("Dep", DEP)]);
    let mut side = library.worker();
    let mut wrong = Vec::new();
    for text in [
        // Exported, however deep; what a later value hides, and what nobody sees.
        "module M = {let a = 1\ntype t = A\nmodule N = {let b = 2}}",
        "module M = {let a = 1\nlet a = 2}",
        "let f = () => {module M = {let a = 1\ntype t = A | B\nmodule N = {let b = 2}}\n1}",
        "let f = () => {module M = {let a = 1}\nM.a}",
        "%%private(let a = 1)\nlet b = 2",
        "%%private(let a = 1)\nlet b = a",
        "module N = Dep",
        "let f = () => {module N = Dep\n1}",
        // Exceptions.
        "module M = {exception E\nlet f = () => {exception F\n1}}",
        "let f = () => {module M = {exception E\nexception F}\nM.F}",
        "let f = () => {module M = {exception E(int)}\nx => switch x {| M.E(i) => i | _ => 0}}",
        "module M = {@deprecated(\"no\") exception E}\nlet a = M.E",
        "open Dep",
        "open! Dep",
        "open Dep\nlet a = v",
        "open Dep\nopen Dep\nlet a = v",
        "let v = 2\nopen Dep\nlet a = v",
        "let f = v => {open Dep\nv}",
        "let f = () => {open Dep.Sub\n1}",
        "open Dep\nlet a = A",
        "type u = A\nopen Dep\nlet a = A",
        "module K = {type k = A}\nopen Dep\nopen K\nlet f = (x: Dep.t) => switch x {| A => 1 | B(_) => 2}",
        // Deprecated: from outside only for a `let`.
        "module M = {@deprecated(\"no\") let a = 1\nlet b = a}\nlet c = M.a\nopen M\nlet d = a",
        "module M = {@deprecated(\"no\") type t = int\ntype u = t}\ntype v = M.t",
        "module M = {@deprecated(\"no\") type t = int}\nmodule P = {open M\ntype v = t}",
        "@deprecated(\"mod\ngone\") module M = {let a = 1}\nlet b = M.a\nopen M\nmodule N = M",
        "@deprecated({reason: \"r\", migrate: 1}) module M = {let a = 1}\nlet b = M.a",
        "@deprecated module M = {module N = {let a = 1}}\nlet b = M.N.a",
        "module N = Dep.Old\nlet a = N.o",
        "module M = {type t = | @deprecated(\"c\") A(int) | B}\nlet a = M.A(1)",
        "let f = () => {module M = {type t = | @deprecated(\"c\") A(int) | B}\nlet x = M.A(1)\n1}",
        "module M = {let f = (x: Dep.t) => switch x {| A => 1}}",
        "module M = {let f = (x: Dep.t) => {let y = 1\nswitch x {| _ => 1 | A => 2}}\nlet g = x => 1}",
        "module M = {let rec f = x => x}",
        // A type of a local module, at the end of the unit: every case is reachable.
        "let a = {module M = {type t = P | Q\nlet v = x => switch x {| Q => 1 | _ => 2}}\n1}",
        "let a = {module M = {type t = P | Q(int)\nlet v = x => switch x {| (P, Q(_)) => 1 | (_, _) => 2}}\n1}",
        "let a = {module M = {module N = {type t = P | Q}\nlet v = x => switch x {| N.Q => 1 | N.P => 2 | _ => 3}}\n1}",
        // Each use of a path counts and is reported at its own place, also when the
        // path was used before: a deprecated module twice, each open used, and the
        // module that an open hides.
        "let a = Dep.Old.o\nlet b = Dep.Old.o",
        "module O = {module M = {let x = 1}}\nlet a = {open O\nM.x}\nlet b = {open O\nM.x}",
        "module O = {module M = {let x = 1}}\nlet a = {open O\nM.x}\nlet b = {open O\n1}",
        "module M = {let x = 1}\nmodule O = {module M = {let x = 2}}\nlet a = M.x\nopen O\nlet b = M.x\nlet c = M.x",
        "let f = () => {module M = {let x = 1}\nM.x}\nlet g = () => {module M = {let x = 1}\n1}",
    ] {
        let old = todays_reports(&library, &[], text);
        let new = new_reports(&mut side, &[], text);
        if new != old {
            wrong.push(format!("{text}\n  today {old:#?}\n  new   {new:#?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// The error of each rule, and its place.
#[test]
fn the_errors_of_modules() {
    let library = Library::new(&[("Dep", DEP)]);
    let mut side = library.worker();
    for (text, kind, place) in [
        (
            "module M = {}\nmodule M = {nope}",
            ErrorKind::RepeatedName,
            "M",
        ),
        (
            "module M = {type t\ntype t = nope}",
            ErrorKind::RepeatedName,
            "t",
        ),
        (
            "module M = {type t = nope and t = int}",
            ErrorKind::RepeatedName,
            "t",
        ),
        (
            "module M = {exception E\nexception E(nope)}",
            ErrorKind::RepeatedExtension,
            "E",
        ),
        ("module N = Dep.Nope", ErrorKind::UnboundModule, "Dep.Nope"),
        ("open Dep.Nope", ErrorKind::UnboundModule, "Dep.Nope"),
        (
            "module N = {let delete = 1\nlet \\\"$$delete\" = 2}",
            ErrorKind::JsNameClash,
            "\\\"$$delete\"",
        ),
        // A type that leaves, at the places OCaml gives.
        (
            "let f = () => {module M = {type t = A}\nM.A}",
            ErrorKind::ExprTypeClash,
            "M.A",
        ),
        (
            "let v = {module M = {type t = D | A}\n(M.D: M.t)}",
            ErrorKind::ExprTypeClash,
            "M.D: M.t",
        ),
        (
            "let v = ({module M = {type t = D | A}\n(M.D: M.t)}, 1)",
            ErrorKind::ExprTypeClash,
            "M.D: M.t",
        ),
        (
            "let f = () => {module M = {type t = D | A}\n{module N = {let y = 1}\n(M.D: M.t)}}",
            ErrorKind::ExprTypeClash,
            "M.D: M.t",
        ),
        (
            "let v = {module M = {type t = A}\n[M.A]}",
            ErrorKind::ExprTypeClash,
            "M.A",
        ),
        (
            "let v = {module M = {type t = A}\n(1, M.A)}",
            ErrorKind::ExprTypeClash,
            "M.A",
        ),
        (
            "let v = {module M = {type t = A}\nx => {let y = 1\nM.A}}",
            ErrorKind::ExprTypeClash,
            "M.A",
        ),
        (
            "let v = {module M = {type t = A}\nlet y = M.A\ny}",
            ErrorKind::ExprTypeClash,
            "y",
        ),
        (
            "let v = {module M = {type t = A}\nif true {M.A} else {M.A}}",
            ErrorKind::ExprTypeClash,
            "M.A",
        ),
        (
            "let v = {module M = {type t = {a: int}}\n{M.a: 1}}",
            ErrorKind::ExprTypeClash,
            "{M.a: 1}",
        ),
        (
            "let v = {module M = {type t = A\nlet f = () => A}\nM.f()}",
            ErrorKind::ExprTypeClash,
            "M.f()",
        ),
    ] {
        let (arena, structure) = parsed(text);
        let NewSide { worker, units, .. } = &mut side;
        let answer = worker.walk(&unit_of(&arena, &structure), units);
        assert_eq!(answer, Err(Stop::Error), "{text}");
        let error = worker.w.error.expect(text);
        assert_eq!(error.kind, kind, "{text}");
        let at = super::r5a2b_tests::text_at(&arena, text, error.loc);
        assert_eq!(at, place, "{text}");
        worker.reset();
    }
}

/// Which types of a value are one node when an abbreviation of a local module is
/// expanded: as in OCaml's `.cmi`, which has the texts below.
#[test]
fn an_abbreviation_that_leaves_is_expanded_at_each_place() {
    let mut side = NewSide::new();
    for (text, values) in [
        (
            "type a = int\nlet v = {module M = {type b = a}\n((x: M.b) => x)}",
            "value v: &0((&1(a)) => &2(a))",
        ),
        (
            "type a = int\nlet v = {module M = {type b = a\nlet i = (x: b) => x}\nM.i}",
            "value v: &0((&1(a)) => @1)",
        ),
        (
            "let v = {module M = {type b = int}\n((x: M.b) => x)}",
            "value v: &0((&1(int)) => &2(int))",
        ),
    ] {
        assert_eq!(old_values(text), Verdict::Accepted(values.into()), "{text}");
        let new = new_values(&mut side, text, Ways::default());
        assert_eq!(new, Verdict::Accepted(values.into()), "{text}");
    }
}

/// A unit with a module is checked and not published; one with a local module is.
/// A value that shows the row of a fixed type of a structure around it is refused, in a
/// module too; one that names the type through its module is not, and nor is one that no
/// inclusion of the unit meets.
#[test]
fn the_row_of_a_fixed_type_in_modules() {
    const T: &str = "type t = private [> #a]\ntype r = {s: t}\n";
    const F: &str = "let f = r => (r.s :> [> #a])\n";
    let programs = [
        (format!("module M = {{{T}{F}}}"), false),
        (format!("{T}module M = {{{F}}}"), false),
        (format!("{T}module M = {{module N = {{{F}}}}}"), false),
        (format!("module M = {{{T}module N = {{{F}}}}}"), false),
        (format!("{T}module M = {{{F}}}\nmodule N = M"), false),
        (
            format!("module M = {{{T}}}\nlet f = (r: M.r) => (r.s :> [> #a])"),
            true,
        ),
        (format!("module M = {{{T}}}\nopen M\n{F}"), true),
        (
            format!("module M = {{{T}}}\nmodule N = {{open M\n{F}}}"),
            true,
        ),
        (
            format!("module M = {{module N = {{{T}}}\nlet f = (r: N.r) => (r.s :> [> #a])}}"),
            true,
        ),
        (format!("module M = {{{T}{F}let f = 1}}"), true),
        (format!("module M = {{{T}let a = {{{F}1}}}}"), true),
        (format!("let h = () => {{module M = {{{T}{F}}}\n1}}"), true),
        (format!("{T}let h = () => {{module M = {{{F}}}\n1}}"), true),
    ];
    let programs = programs
        .each_ref()
        .map(|(text, accepted)| (text.as_str(), *accepted));
    judged(&programs, "");
}

#[test]
fn what_is_published() {
    // What is published, and the form without a typed tree: an `open` has one, a module not.
    for (text, published, form) in [
        (
            "open Dep\ntype a = int\nlet b = v\ntype c = int",
            Some(3),
            None,
        ),
        (
            "type a = int\nlet b = {open Dep\nv}\ntype c = int",
            Some(3),
            None,
        ),
        ("module M = {let x = 1}\nlet y = 1", Some(3), None),
        ("module N = Dep\nlet y = N.v", Some(2), None),
        // A hidden value is no item, and one that nothing uses is warned of.
        ("%%private(let x = 1)", Some(0), Some(Missing::Warning)),
        ("%%private(let x = 1)\nlet y = x", Some(1), None),
        (
            "let f = () => {module N = Dep\n1}",
            None,
            Some(Missing::LocalModule),
        ),
        // The exception of a local module is no item of the unit.
        (
            "type a = int\nlet f = () => {module M = {exception E}\nM.E}\nexception E(int)",
            Some(3),
            Some(Missing::LocalModule),
        ),
        (
            "type a = int\nlet f = () => {module M = {type t = A\nlet x = 1}\nM.x}\ntype b = string",
            Some(3),
            Some(Missing::LocalModule),
        ),
    ] {
        let library = Library::new(&[("Dep", DEP)]);
        let mut side = library.worker();
        let (arena, structure) = parsed(text);
        let unit = unit_of(&arena, &structure);
        let NewSide { worker, units, .. } = &mut side;
        let mut checked = worker.check_unit(&unit, units).expect(text);
        assert_eq!(missing(&mut checked, &unit), form, "{text}");
        let segment = checked.publish(&unit, None).map(|segment| {
            let items = &segment.signature.ordered_items;
            items.len()
        });
        assert_eq!(segment, published.ok_or(Declined::Module), "{text}");
    }
}

fn nested(n: usize, before: &str, inside: &str, after: &str) -> String {
    before.repeat(n) + inside + &after.repeat(n)
}

/// A program by its size, its name, and the most steps one of its size costs.
type Shape = (&'static str, u64, fn(usize) -> String);

/// Whether every form has a tree is asked of what the unit is made of: the labels of a record
/// of another unit it does not use cost nothing, with an exception in the unit and without.
#[test]
fn labels_that_are_not_used_cost_no_step() {
    for exception in ["", "exception E(int)\n"] {
        let text = format!("{exception}let f = (r: Wide.t) => (r.a0, r.a1)");
        let [small, large] = [1_000, 10_000].map(|labels| {
            let fields: String = (0..labels).map(|at| format!("a{at}?: int, ")).collect();
            let library = Library::new(&[("Wide", &format!("type t = {{{fields}}}"))]);
            let mut side = library.worker();
            let (arena, structure) = parsed(&text);
            let unit = unit_of(&arena, &structure);
            let NewSide { worker, units, .. } = &mut side;
            let mut checked = worker.check_unit(&unit, units).expect(&text);
            assert!(checked.decls.members.len() > labels, "the labels have rows");
            super::steps::scope(|| assert_eq!(missing(&mut checked, &unit), None, "{text}"))
        });
        assert_eq!(small, large, "{text}");
    }
}

/// At 1,000 and 10,000: the steps are linear and the stack is not used.
#[test]
fn structures_cost_what_they_have() {
    let shapes: [Shape; 9] = [
        ("uses of one path", 19, |n| {
            format!(
                "module M = {{module N = {{module O = {{let x = 1}}}}}}\nlet y = [{}]",
                "M.N.O.x, ".repeat(n)
            )
        }),
        ("modules one after another", 60, |n| {
            (0..n)
                .map(|i| format!("module M{i} = {{let x = 1}}\n"))
                .collect()
        }),
        ("items of a module", 60, |n| {
            let items: String = (0..n).map(|i| format!("let x{i} = 1\n")).collect();
            format!("module M = {{{items}}}")
        }),
        ("modules in modules", 60, |n| {
            nested(n, "module M = {", "let x = 1", "}")
        }),
        ("modules in values in modules", 90, |n| {
            nested(n, "module M = {let x = {", "", "\n1}}").replace("{module", "{\nmodule")
        }),
        ("aliases of aliases", 60, |n| {
            let aliases: String = (1..n)
                .map(|i| format!("module M{i} = M{}\n", i - 1))
                .collect();
            format!("module M0 = {{let x = 1}}\n{aliases}module N = M{}", n - 1)
        }),
        ("opens in expressions", 60, |n| {
            format!(
                "module M = {{let x = 1}}\nlet y = {}",
                nested(n, "{open M\n", "x", "}")
            )
        }),
        ("local modules", 90, |n| {
            format!(
                "let y = {}",
                nested(n, "{module M = {let x = 1}\n", "M.x", "}")
            )
        }),
        ("a variable around local modules", 60, |n| {
            let inner: String = (0..n)
                .map(|i| format!("module M{i} = {{let y: 'a = 1}}\n"))
                .collect();
            format!("let f = (x: 'a) => {{{inner}(x: 'a)}}")
        }),
    ];
    for (shape, bound, make) in shapes {
        let steps_at = |n: usize| {
            let text = make(n);
            let thread = std::thread::Builder::new().stack_size(1 << 30);
            let (arena, structure) = thread.spawn(move || parsed(&text)).unwrap().join().unwrap();
            let mut worker = Worker::new();
            steps::scope(|| {
                let unit = unit_of(&arena, &structure);
                let answer = worker.check_unit(&unit, &mut Published::default());
                assert_eq!(answer.map(drop), Ok(()), "{shape}");
            })
        };
        let (small, large) = (steps_at(1_000), steps_at(10_000));
        println!("{shape}: {small} steps at 1,000, {large} at 10,000");
        assert!(large <= 11 * small, "{shape}: {small}, {large}");
        assert!(large <= bound * 10_000, "{shape}: {large}");
    }
}

/// The names of a unit are compared only when one of them can clash. Wrong bodies: always
/// compared; never.
#[test]
fn plain_names_are_not_compared() {
    let steps_of = |text: String| {
        let (arena, structure) = parsed(&text);
        let mut worker = Worker::new();
        steps::scope(|| {
            let unit = unit_of(&arena, &structure);
            let answer = worker.check_unit(&unit, &mut Published::default());
            assert_eq!(answer.map(drop), Ok(()));
        })
    };
    let values: String = (0..1_000).map(|i| format!("let x{i} = 1\n")).collect();
    let one = steps_of("let x0 = 1\n".into());
    let plain = steps_of(values.clone());
    for (odd, name) in [
        ("module M = {}", "a module"),
        ("exception E", "an exception"),
        ("let \\\"a-b\" = 1", "an odd name"),
    ] {
        let alone = steps_of(format!("let x0 = 1\n{odd}"));
        let compared = steps_of(format!("{values}{odd}"));
        // One step a value more than the same unit without it.
        assert_eq!(compared - alone, plain - one + 999, "{name}");
    }
}

/// Units with an alias of another unit's module that is younger than a variable or a
/// scope outside: what leaves has the name it has without the alias, as in OCaml (each
/// run with it). Today's checker names two of them otherwise, `Dep.Again.s` for `L.S` and
/// `L.t` for `K.A`, so the types are compared with OCaml's. Wrong bodies: no scope; one for every alias; none for an alias in a
/// module that is left weak; the level of the module around; only the types named after
/// the last alias of a module that is left weak.
#[test]
fn a_type_through_an_alias_leaves_by_its_own_name() {
    let library = Library::new(&[(
        "Dep",
        "type t = A | B(int)\ntype d<'a> = L | N('a)\ntype r = {x: int}\ntype ab = d<int>\nlet v = A\nlet w: ab = L\nmodule Sub = {type s = S}\nmodule Again = Sub",
    )]);
    let mut side = library.worker();
    let mut wrong = Vec::new();
    for (program, types) in [
        ("let a = {module L = Dep\nL.A}", "Dep.t"),
        ("let a = {module L = Dep\nL.L}", "Dep.d<'0>"),
        ("let a = {module L = Dep\nL.v}", "Dep.t"),
        ("let a = {module L = Dep\nL.w}", "Dep.d<&1(int)>"),
        ("let a = {module L = Dep\n{L.x: 1}}", "Dep.r"),
        ("let a = {module L = Dep\nmodule K = L\nK.A}", "Dep.t"),
        ("let a = {module L = Dep.Sub\nL.S}", "Dep.Sub.s"),
        ("let a = {module L = Dep.Again\nL.S}", "Dep.Sub.s"),
        ("let a = {module L = Dep\nL.Again.S}", "Dep.Sub.s"),
        ("let a = {module L = Dep\nopen L\nA}", "Dep.t"),
        ("let a = {module M = {module L = Dep}\nM.L.A}", "Dep.t"),
        (
            "let a = {module M = {module L = Dep\nlet v = L.A}\nM.v}",
            "Dep.t",
        ),
        ("module L = Dep\nlet a = L.A", "L.t"),
        ("module L = Dep\nlet a = {module K = L\nK.A}", "Dep.t"),
        (
            "module M = {module L = Dep}\nlet a = {module K = M\nK.L.A}",
            "Dep.t",
        ),
        (
            "module M = {module L = Dep}\nmodule K = M\nlet a = K.L.A",
            "K.L.t",
        ),
        ("module M = {module L = Dep}\nlet a = M.L.A", "M.L.t"),
        (
            "let w = ref(N)\nmodule L = Dep\nlet a = L.A\nw.contents = S(L.A)",
            "L.t",
        ),
        (
            "let a = ref(N)\nmodule L = Dep\nlet () = a.contents = S(L.A)",
            "cell<&1(opt<&2(Dep.t)>)>",
        ),
        // The constructor of the known type is the one of the open, whose type has
        // another name.
        (
            "open! Dep.Again\nlet a = ref(K)\nlet () = a.contents = Z(Dep.Sub.S)\nlet () = a.contents = Z(S)",
            "cell<&1(z<&2(Dep.Again.s)>)>",
        ),
        (
            "module L = Dep\nlet a = ref(N)\nlet () = a.contents = S(L.A)",
            "cell<&1(opt<&2(L.t)>)>",
        ),
        (
            "module M = {module L = Dep\nlet r = ref(N)}\nlet a = M.r\nlet () = a.contents = S(M.L.A)",
            "cell<&1(opt<&2(Dep.t)>)>",
        ),
        (
            "module M = {module L = Dep\nlet r = ref(N)\nlet () = r.contents = S(L.A)}\nlet a = M.r",
            "cell<&1(opt<&2(M.L.t)>)>",
        ),
        // The first alias is used before the second is bound.
        (
            "module M = {module L = Dep\nlet x = L.A\nlet r = ref(N)\nmodule K = Dep\nlet y = L.A}\nlet () = M.r.contents = S((M.x, M.y))\nlet a = M.r",
            "cell<&1(opt<&2(tuple(&3(Dep.t), @3))>)>",
        ),
    ] {
        let text = format!("{CELL}type z<'a> = K | Z('a)\n{program}");
        assert!(today(&library, &text), "{program}");
        let new = format!("{:?}", new_values(&mut side, &text, Ways::default()));
        wrong.extend((!new.contains(types)).then(|| format!("{program}\n  not {types}: {new}")));
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// `type c<'a> = 'a constraint 'a = [#b]` of another unit names the variant given to it,
/// by the path it is spelled with (`Datarepr.set_row_name`, compiler/ml/
/// datarepr.ml:299-309); a module that ends takes the name with it. Each run with OCaml.
/// Wrong bodies: no name; a name for an open row, or for a closed one with tags that may
/// be absent, which does not end; a name for a variant that is no parameter;
/// the name of the declaration under an alias.
#[test]
fn a_variant_that_is_a_parameter_has_the_name_of_the_type() {
    let library = Library::new(&[(
        "Dep",
        "type c<'a> = 'a constraint 'a = [#b]\ntype e<'a, 'b> = 'a constraint 'a = [#p('b) | #q]\ntype o<'a> = 'a constraint 'a = [> #b]\ntype k<'a> = 'a constraint 'a = [< #a | #b]\ntype l<'a> = array<'a> constraint 'a = [#b]\nmodule Sub = {type s<'a> = 'a constraint 'a = [#b]}",
    )]);
    let mut side = library.worker();
    let mut wrong = Vec::new();
    for (program, name) in [
        ("let a: Dep.c<[#b]> = #b", "name=Dep.c<"),
        ("module L = Dep\nlet a: L.c<[#b]> = #b", "name=L.c<"),
        (
            "module L = Dep\nexternal a: L.c<[#b]> = \"%a\"",
            "name=L.c<",
        ),
        ("let a: Dep.Sub.s<[#b]> = #b", "name=Dep.Sub.s<"),
        ("module L = Dep\nlet a: L.Sub.s<[#b]> = #b", "name=L.Sub.s<"),
        ("open Dep\nlet a: c<[#b]> = #b", "name=Dep.c<"),
        ("let a: Dep.e<[#p(int) | #q], int> = #q", "name=Dep.e<"),
        ("let a = (x: Dep.c<_>) => x", "name=Dep.c<"),
        ("let a = (x: Dep.c<'t>, y: 't) => y", "name=Dep.c<"),
        (
            "module L = Dep\nlet a = (x: L.c<'t>, y: 't) => y",
            "name=L.c<",
        ),
        ("let a = (x: Dep.o<[#b]>) => x", ""),
        ("let a: Dep.k<[#a]> = #a", ""),
        ("let a: Dep.l<[#b]> = [#b]", ""),
        ("let a = {module L = Dep\n(#b: L.c<[#b]>)}", ""),
        ("let a = {module L = Dep\nlet x: L.c<[#b]> = #b\n[x]}", ""),
        ("let a = {module L = Dep\n(x: L.c<'t>, y: 't) => y}", ""),
    ] {
        assert!(today(&library, program), "{program}");
        let new = format!("{:?}", new_values(&mut side, program, Ways::default()));
        let fits = match name {
            "" => new.contains("variant[") && !new.contains("name="),
            name => new.contains(name),
        };
        wrong.extend((!fits).then(|| format!("{program}\n  not {name:?}: {new}")));
        wrong.extend(difference(
            &library,
            &mut side,
            program,
            &mut LetThrough::default(),
        ));
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
    // A variant below a constraint declines in the unit itself, so its name is not asked
    // for there. (R6b)
    for program in [
        "module D = {type c<'a> = 'a constraint 'a = [#b]}\nlet a: D.c<[#b]> = #b",
        "module D = {type c<'a> = 'a constraint 'a = [#b]\nlet a: c<[#b]> = #b}",
        "module D = {type l<'a> = array<'a> constraint 'a = [#b]}\nlet a: D.l<[#b]> = [#b]",
        "type c<'a> = 'a constraint 'a = [#b]\nlet a: c<[#b]> = #b",
    ] {
        assert!(today(&library, program), "{program}");
        let declined = Err(Stop::Declined(Declined::PolyVariantType));
        assert_eq!(new(&mut side, program), declined, "{program}");
    }
}

/// The name of a variant holds the arguments its type drops, so `type tag<'a> = [#T(int)]`
/// of another unit leaves a weak variable (`iter_row`, compiler/ml/btype.ml:229-241), and
/// at the top of the unit itself, where it has no name, it does not. Each run with OCaml;
/// today's checker accepts `tag`, `two` and `wrap` too. Wrong bodies: only a variant that is a
/// parameter; no look at a parameter with a constraint; a name at the top of the unit.
#[test]
fn a_variant_that_drops_a_parameter_keeps_its_argument() {
    const DROPS: &str = "type tag<'a> = [#T(int)]\ntype two<'a, 'b> = [#T('b)]\ntype wrap<'a> = tag<'a>\ntype pair<'a> = [#T('b)] constraint 'a = ('b, 'c)\ntype part<'a> = [#T(int)] constraint 'a = array<'b>\ntype used<'a> = [#T('a)]\nlet rec any = () => any()\nlet tag = (): array<tag<'a>> => any()\nlet two = (): array<two<'a, int>> => any()\nlet wrap = (): array<wrap<'a>> => any()\nlet pair = (): array<pair<(int, 'c)>> => any()\nlet part = (): array<part<array<'c>>> => any()\nlet used = (): array<used<'a>> => any()";
    let library = Library::new(&[("Dep", DROPS)]);
    let mut side = library.worker();
    for name in ["tag", "two", "wrap", "pair", "part", "used"] {
        for path in ["Dep", "L"] {
            let program = format!("module L = Dep\nlet v = {path}.{name}()");
            assert_eq!(new(&mut side, &program), Err(Stop::Error), "{program}");
        }
        // The one that keeps its argument is refused here too.
        let own = match name {
            "used" => Err(Stop::Error),
            _ => Ok(()),
        };
        let program = format!("{DROPS}\nlet v = {name}()");
        assert_eq!(new(&mut side, &program), own, "{program}");
    }
    let declined = Err(Stop::Declined(Declined::NamedVariant));
    for program in [
        "module M = {type t<'a> = [#T(int)]}",
        "module M = {type t<'a, 'b> = [#T('b)]}",
        "module M = {type t<'a> = [#T('b)] constraint 'a = ('b, 'c)}",
        "module M = {type t<'a> = [#T(int)] constraint 'a = array<'b>}",
    ] {
        assert_eq!(new(&mut side, program), declined, "{program}");
    }
    // Nothing is dropped: no reason to decline.
    let program = "module M = {type t = [#a | #b]\ntype u<'a> = [#T('a)]}\nlet a: M.t = #a\nlet b: M.u<int> = #T(1)";
    assert_eq!(new(&mut side, program), Ok(()));
    assert_eq!(
        difference(&library, &mut side, program, &mut LetThrough::default()),
        None
    );
}

/// An inferred row unified with the expansion of a type of another unit takes the name of
/// its variant, with or without parameters, dropped or not. The names are OCaml's, run
/// with each; today's checker has none of them (`array<[#b]>` for `array<Dep.h>`), so it
/// is not asked. Wrong body: only a variant that drops a parameter is named.
#[test]
fn an_inferred_row_takes_the_name_of_a_variant() {
    let library = Library::new(&[(
        "Dep",
        "type h = [#b]\ntype u<'a> = [#T('a)]\nmodule Sub = {type s = [#b]}",
    )]);
    let mut side = library.worker();
    for (before, ty, tag, name) in [
        ("", "Dep.h", "#b", "name=Dep.h<"),
        ("", "Dep.u<int>", "#T(1)", "name=Dep.u<"),
        ("", "Dep.Sub.s", "#b", "name=Dep.Sub.s<"),
        ("module L = Dep\n", "L.h", "#b", "name=L.h<"),
        ("module L = Dep\n", "L.Sub.s", "#b", "name=L.Sub.s<"),
    ] {
        let program =
            format!("{before}let v = (x: {ty}) => {{let r = [{tag}]\nlet _ = [r, [x]]\nr}}");
        assert!(today(&library, &program), "{program}");
        let new = format!("{:?}", new_values(&mut side, &program, Ways::default()));
        assert!(new.contains(name), "{program}\n  not {name}: {new}");
    }
}

/// n modules that each have an alias, a type through it and a weak variable: each looks at
/// its own types when it ends. Wrong body: `close_scopes` from the first scope of the unit.
#[test]
fn the_types_through_aliases_are_looked_at_once() {
    let library = Library::new(&[("Dep", "type t = A | B\nlet x = A")]);
    let steps_at = |n: usize| {
        let modules: String = (0..n)
            .map(|i| {
                format!(
                    "module M{i} = {{module L = Dep\nlet r = ref(N)\nlet x = L.x\nlet y: L.t = L.A}}\nlet () = M{i}.r.contents = S(1)\n"
                )
            })
            .collect();
        let (arena, structure) = parsed(&format!("{CELL}{modules}"));
        let NewSide {
            mut worker,
            mut units,
            ..
        } = library.worker();
        steps::scope(|| {
            let answer = worker.check_unit(&unit_of(&arena, &structure), &mut units);
            assert_eq!(answer.map(drop), Ok(()));
        })
    };
    let (small, large) = (steps_at(200), steps_at(2_000));
    println!("{small} steps at 200, {large} at 2,000");
    assert!(large <= 11 * small, "{small}, {large}");
}

/// A type of the unit repeats one of another unit that is read through an alias or an
/// `open!`: verdicts and types, each run with OCaml.
#[test]
fn a_repeated_type_and_an_alias() {
    let library = Library::new(&[("Dep", LIBRARY)]);
    let mut side = library.worker();
    let mut wrong = Vec::new();
    for (program, types) in [
        (
            "module L = Dep\ntype z = L.t0 = A | B\nlet f: z = L.A\nlet g = (x: L.t0) => (x: z)\nlet a = A",
            "value a: &0(z)",
        ),
        (
            "type z = Dep.t0 = A | B\nmodule L = Dep\nlet f = L.A\nlet g: z = f\nlet a = [f, A]",
            "value a: &0(array<&1(L.t0)>)",
        ),
        (
            "open! Dep\ntype z = t0 = A | B\nlet a: Dep.t0 = A\nlet g = (x: Dep.t0) => switch x {| A => 1 | B => 2}",
            "value a: &0(Dep.t0)",
        ),
        (
            "type z = Dep.t0 = A | B\nopen! Dep\nlet a: z = A\nlet g = (x: z) => switch x {| A => 1 | B => 2}",
            "value a: &0(z)",
        ),
        (
            "module M = {module L = Dep\ntype z = L.t0 = A | B\nlet r = ref(N)\nlet x = A}\nlet () = M.r.contents = S(M.x)\nlet a = M.r",
            "value a: &0(cell<&1(opt<&2(Dep.t0)>)>)",
        ),
        (
            "let a = ref(N)\nmodule L = Dep\ntype z = L.t0 = A | B\nlet () = a.contents = S(L.A)",
            "value a: &0(cell<&1(opt<&2(Dep.t0)>)>)",
        ),
        (
            "let a = ref(N)\nmodule L = Dep\ntype z = L.t0 = A | B\nlet () = a.contents = S(A)",
            "value a: &0(cell<&1(opt<&2(Dep.t0)>)>)",
        ),
        (
            "let a = {module L = Dep\nL.A}\ntype z = Dep.t0 = A | B\nlet b: z = a",
            "value a: &0(Dep.t0)",
        ),
        (
            "module L = Dep.M2\ntype z = L.t2 = D | E\nlet a: z = L.D",
            "value a: &0(z)",
        ),
        (
            "module L = Dep.M2\ntype z = L.t2 = D | E\nlet a = L.v2",
            "value a: &0(L.t2)",
        ),
        (
            "module L = Dep\ntype z<'a> = L.d<'a> = L | K('a)\nlet a = K(1)\nlet g: L.d<int> = a",
            "value a: &0(z<&1(int)>)",
        ),
        ("module L = Dep.M2\ntype z = L.t2 = D | F", ""),
        ("module M = {type z = Dep.d<int> = L | K(int)}", ""),
    ] {
        let text = format!("{CELL}{program}");
        assert_eq!(today(&library, &text), !types.is_empty(), "{program}");
        let new = format!("{:?}", new_values(&mut side, &text, Ways::default()));
        let fits = match types {
            "" => new == "Rejected",
            types => new.contains(types),
        };
        wrong.extend((!fits).then(|| format!("{program}\n  not {types:?}: {new}")));
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// An open is used with the first name of a path only: what it hides of a later one it
/// does not hide (`lookup_module`, compiler/ml/env.ml:985-1000). Each program has a name
/// outside that a module of the path has too, and warns of nothing in OCaml.
#[test]
fn an_open_hides_no_later_name_of_a_path() {
    let library = Library::new(&[]);
    let mut side = library.worker();
    let outside = "let x = 1\ntype t = D | F\ntype r = {l: int}\nmodule M3 = {let y = 1}\nlet z = (x, D, F, {l: 1}, M3.y)\n";
    let inside = "module M0 = {module M2 = {let x = 1\ntype t = D | F\ntype r = {l: string}\nmodule M3 = {let x = 1\ntype t = D | F\ntype r = {l: string}}}}\n";
    for used in [
        "M2.x",
        "(M2.D, M2.F)",
        "(M2.D: M2.t)",
        "x => x.M2.l",
        "M2.M3.x",
        "(M2.M3.D, M2.M3.F)",
        "(M2.M3.D: M2.M3.t)",
        "x => x.M2.M3.l",
        "{M2.M3.l: \"\"}",
        "x => switch x {| M2.M3.D => 1 | M2.M3.F => 2}",
        "{open M2.M3\nx}",
        "{module K = M2.M3\nK.x}",
    ] {
        let text = format!("{outside}{inside}let v = {{open M0\n{used}}}");
        let shadowed = |reports: Vec<String>| {
            let mut reports = reports.into_iter();
            reports.any(|report| report.contains("this open statement shadows the module"))
        };
        assert!(!shadowed(new_reports(&mut side, &[], &text)), "{used}");
        assert_eq!(
            difference(&library, &mut side, &text, &mut LetThrough::default()),
            None
        );
    }
}

const ALIASED: &str = "module M2 = {type t = A | B(int)\ntype r = {a: int, b?: int, c: int}\ntype o = {d?: int}\ntype p<'a> = P('a)\nexception E(int)\nexception F\nlet v = A\ntype u = t}\nmodule M3 = M2\nmodule M4 = M3\n";

/// A type of the unit reached through an alias of its module is named by the alias, as in
/// OCaml (each of these run with it).
#[test]
fn a_type_of_the_unit_through_an_alias_has_its_name() {
    let library = Library::new(&[]);
    let mut side = library.worker();
    for program in [
        "let f = (x: M3.t) => x",
        "let f: M3.t = M2.A",
        "let f = M3.A",
        "let f = M3.B(1)",
        "let f = x => switch x {| M3.A => 1 | _ => 2}",
        "let f = x => x.M3.a",
        "let f = {M3.a: 1, c: 2}",
        "let f = {M3.a: 1, b: 2, c: 2}",
        "let f = {M3.d: 1}",
        "let f = x => x.M3.c",
        "let f = ({M3.a: a}) => a",
        "let f = ({M3.a: _} as x) => x",
        "let f = x => {...x, M3.a: 1}",
        "let f = M3.P(1)",
        "let f = M3.E(1)",
        "let f = x => switch x {| M3.E(n) => n | _ => 0}",
        "let f = M3.v",
        "let f = (x: M3.u) => x",
        "let f = M4.A",
        "let f = (x: M4.t) => x",
        "open M3\nlet f = A",
        "open M3\nlet f = x => x.a",
        "open M3\nlet f = (x: t) => x",
        "open M3\nlet f = v",
        "include M3\nlet f = A",
        "module N = {include M3}\nlet f = N.A",
        "let f = {module L = M2\nL.A}",
        "let f = x => {module L = M2\nswitch x {| L.A => 1 | _ => 2}}",
        "module N = {module L = M2\nlet g = L.A}",
        "module N = {module L = M2}\nlet f = N.L.A",
        "module Q = {module R = {type t = A}}\nmodule S = Q\nlet f = S.R.A",
        "type z = M3.t\nlet f: z = A",
        "type z = Z(M3.t)",
        "type z = M3.t = A | B(int)",
        "let f = (x: M3.r) => x.a",
        "let f = x => (x :> M3.t)",
    ] {
        let text = format!("{ALIASED}{program}");
        assert!(today(&library, &text), "{program}");
        // What declines for a reason of its own.
        let reason = match program {
            _ if program.contains("include") => Declined::Include,
            _ => {
                let found = difference(&library, &mut side, &text, &mut LetThrough::default());
                assert_eq!(found, None, "{program}");
                continue;
            }
        };
        let answer = new(&mut side, &text);
        assert_eq!(answer, Err(Stop::Declined(reason)), "{program}");
    }
    // The module itself, and what names no type but `exn`.
    for program in [
        "let f = M2.A",
        "let f = (x: M2.t) => x",
        "let f = M3.F",
        "open M3\nlet f = F",
        "let f = {module L = M2\nL.F}",
    ] {
        let text = format!("{ALIASED}{program}");
        assert_eq!(new(&mut side, &text), Ok(()), "{program}");
        assert_eq!(
            difference(&library, &mut side, &text, &mut LetThrough::default()),
            None
        );
    }
}

/// The path of a type below an alias starts with the alias from the first component on that
/// its module declares itself; any other stays (OCaml's answer to each, by the error of a
/// value given another type). Wrong bodies: every path; the last component only; the path
/// of the declaration.
#[test]
fn a_path_below_an_alias_starts_where_its_module_does() {
    let library = Library::new(&[("Dep", "type t = D\nlet d = D")]);
    let mut side = library.worker();
    let nested = "module M = {type o = O\nmodule I = {type t = T(o)\nlet v = (T(O), O)}\nmodule J = {let v = I.T(O)}\nmodule K = I\nlet w = K.v}\n";
    let phantom = "module T = {type t = X}\nmodule M = {type outer = O\nmodule K = T\nmodule I = {type base = A | B\ntype s<'ty> constraint 'ty = base\ntype o<'ty> constraint 'ty = outer}\ntype d<'ty> constraint 'ty = I.base\ntype i<'ty> constraint 'ty = K.t\ntype j<'ty> constraint 'ty = T.t}\nmodule N = M\n";
    for (before, value, names) in [
        (
            "module M = {type t = A\nlet v = A}\nmodule N = M\nmodule O = N\n",
            "O.v",
            &["O.t"][..],
        ),
        (
            "module M = {type t = A\ntype pair = (t, t)\nlet v: pair = (A, A)}\nmodule N = M\n",
            "{let (a, _) = N.v\n[a, N.A]}",
            &["N.t"],
        ),
        (nested, "{module N = M\n()}", &[]),
        (
            "NESTmodule N = M\n",
            "N.I.v",
            &["N.I.t", "M.o"],
        ),
        ("NESTmodule N = M.I\n", "N.v", &["N.t", "M.o"]),
        (
            "NESTmodule N = M\n",
            "N.J.v",
            &["M.I.t"],
        ),
        ("NESTmodule N = M.J\n", "N.v", &["M.I.t"]),
        ("NESTmodule N = M\n", "N.w", &["N.K.t"]),
        (
            "NESTmodule W = {module N = M}\nmodule Z = W\n",
            "Z.N.K.v",
            &["Z.N.K.t", "M.o"],
        ),
        (
            "module M = {module B = Dep\nlet v = B.d}\nmodule N = M\n",
            "N.v",
            &["N.B.t"],
        ),
        (
            "module M = {let v = Dep.d}\nmodule N = M\n",
            "N.v",
            &["Dep.t"],
        ),
        (
            "module I = {type t = T}\nmodule K = I\nmodule M = {let v = K.T}\nmodule N = M\n",
            "N.v",
            &["K.t"],
        ),
        (
            "module M = {type t<'a> = L('a)\nlet mk = x => L(x)}\nmodule N = M\n",
            "N.mk",
            &["N.t"],
        ),
        (
            "module M = {type h = [#b | #c]\nlet v: h = #b}\nmodule N = M\n",
            "N.v",
            &["N.h"],
        ),
        (
            "module M = {type o = O\ntype t = {a: o, b?: o}}\nmodule N = M\n",
            "x => (x.N.a, x.b)",
            &["N.t", "N.o"],
        ),
        (
            "PHANmodule P = N\n",
            "(x: (N.I.s<'a>, N.I.o<'b>, N.d<'c>, N.i<'e>, N.j<'f>)) => x",
            &["N.I.base", "M.outer", "N.K.t", "T.t"],
        ),
    ] {
        let before = before.replace("NEST", nested).replace("PHAN", phantom);
        let text = format!("{before}let f = {value}");
        assert!(today(&library, &text), "{text}");
        let found = difference(&library, &mut side, &text, &mut LetThrough::default());
        assert_eq!(found, None, "{text}");
        let new = format!("{:?}", new_values(&mut side, &text, Ways::default()));
        for name in names {
            assert!(new.contains(name), "{text}\n  not {name}: {new}");
        }
    }
}

/// What a type was declared as is asked of the declaration, also below an alias: its
/// representation, the names of its members, what is said of their uses, and what a
/// constructor states. OCaml accepts all but the last four.
#[test]
fn a_type_below_an_alias_is_as_it_was_declared() {
    let library = Library::new(&[]);
    let mut side = library.worker();
    let module = "module M = {type t = A | B | C(int)
type r = {a: int, @as(\"B\") b: string, mutable c?: int}
@unboxed type u = S(string) | I(int)
@tag(\"kind\") type k = K({\"x\": int}) | @as(\"l\") L
type p = private {x: int}
type rec g<_> = Int(int): g<int> | Str(string): g<string>
@deprecated(\"use E\") exception D(t)
exception E(t)
type old = | @deprecated(\"no\") O | P
type w = | V1 | V2 | V3 | V4 | V5 | V6 | V7 | V8 | V9(t)
type q = {q1: int, q2: int, q3: int, q4: int, q5: int, q6: int, q7: int, q8: int, q9: t}
@deprecated(\"gone\") type z = Z}
module N = M
";
    for program in [
        "let f = x => switch x {| N.A => 1 | N.B => 2 | N.C(n) => n}",
        "let f = x => switch x {| N.A => 1 | M.B => 2}",
        "let f = x => switch x {| M.A => 1 | N.A => 2 | N.B | M.C(_) => 3}",
        "let f = x => switch x {| N.S(s) => s | N.I(_) => \"\"}",
        "let f = x => switch x {| N.K(o) => o[\"x\"] | N.L => 0}",
        "let f = (x: N.r) => {let {a, b} = x\n(a, b, x.c)}",
        "let f = (x: N.r) => {...x, a: 2}",
        "let f = (x: N.r) => x.c = Some(1)",
        "let f = ({N.a: a}) => a",
        "let f = {N.a: 1, b: \"\"}",
        "let f = (x: N.p) => x.x",
        "let f = x => switch x {| N.V1 => 1 | N.V9(N.A) => 2 | _ => 3}",
        "let f = N.V9(A)",
        "let f = x => {...x, N.q9: A}",
        "let f = {N.q9: B, q1: 1, q2: 2, q3: 3, q4: 4, q5: 5, q6: 6, q7: 7, q8: 8}",
        "let f = x => switch x {| N.Int(n) => n}",
        "let f = N.Str(\"\")",
        "let f = N.D(A)",
        "let f = x => switch x {| N.D(y) | N.E(y) => y | _ => N.B}",
        "let f = x => switch x {| M.E(A) => 1 | N.E(A) => 2 | _ => 3}",
        "let f = N.O",
        "let f = (x: N.z) => x",
        "let f = N.Z",
        "type a = N.t = A | B | C(int)\nlet f = (x: a): M.t => x\nlet g = (A: a)",
        "type a = N.r = {a: int, @as(\"B\") b: string, mutable c?: int}\nlet f = (x: a) => x.a",
        "type rec a<'x> = N.g<'x> = Int(int): a<int> | Str(string): a<string>",
        "exception F = N.E\nlet f = F(N.A)",
        "module P = {type a = N.t = A | B | C(int)}\nmodule Q = P\nlet f = [Q.A, N.B, M.C(1)]",
        "let f = (x: N.t) => (x :> M.t)",
        "let f = (x: N.p) => {...x, x: 1}",
        "let f = {N.x: 1}",
        "let f = {N.a: 1}",
        "type a = N.t = A | B",
    ] {
        let text = format!("{module}{program}");
        let old = today(&library, &text);
        match new(&mut side, &text) {
            Ok(()) => {
                assert!(old, "{program}");
                let found = difference(&library, &mut side, &text, &mut LetThrough::default());
                assert_eq!(found, None, "{program}");
            }
            Err(Stop::Error) => assert!(!old, "{program}"),
            Err(Stop::General) => panic!("{program}"),
            Err(Stop::Declined(reason)) => {
                let expected = match program {
                    _ if program.contains("N.Int(n)") => Declined::GadtMatch,
                    _ => panic!("{reason:?}: {program}"),
                };
                assert_eq!(reason, expected, "{program}");
            }
        }
    }
}

/// A type of the unit named by an alias leaves the scope of the alias, or meets a
/// variable from before it, by the name of its own module. Each run with OCaml.
#[test]
fn a_type_of_the_unit_leaves_its_alias_by_the_name_of_its_module() {
    let library = Library::new(&[]);
    let mut side = library.worker();
    for (program, name, alias) in [
        (
            "module A = {type t = X\ntype p = (t, t)}\nmodule M = {module N = A\nlet r = ref(N)\nlet x: N.p = (N.X, N.X)}\nlet () = M.r.contents = S(M.x)\nlet a = M.r",
            "(A.t)",
            "N.t",
        ),
        (
            "module A = {type t = X}\nlet a = ref(N)\nmodule N = A\nlet () = a.contents = S(N.X)",
            "(A.t)",
            "(N.t)",
        ),
        (
            "let a = ref(N)\nmodule A = {type t<'a> = int}\nmodule N = A\nlet x: N.t<opt<int>> = 1\nlet () = a.contents = S(x)",
            "(int)",
            "",
        ),
        (
            "module A = {type t = X}\nlet f = () => {module L = {module N = A\nlet x = N.X}\nL.x}",
            "(A.t)",
            "N.t",
        ),
        (
            "module A = {type t = X\nlet v = X}\nlet a = ref(N)\nmodule N = A\nlet () = a.contents = S(N.v)",
            "(A.t)",
            "(N.t)",
        ),
        (
            "module O = {type t = A\ntype p = (t, t)}\nlet f = () => {module L = O\n(x: L.t, y: L.p) => (x, y)}",
            "(O.t)",
            "L.t",
        ),
    ] {
        let text = format!("{CELL}{program}");
        assert!(today(&library, &text), "{program}");
        let found = difference(&library, &mut side, &text, &mut LetThrough::default());
        assert_eq!(found, None, "{program}");
        let new = format!("{:?}", new_values(&mut side, &text, Ways::default()));
        assert!(new.contains(name), "{program}\n  not {name}: {new}");
        assert!(alias.is_empty() || !new.contains(alias), "{program}: {new}");
    }
    let later =
        "let r = ref(N)\nmodule A = {type t = X}\nmodule N = A\nlet () = r.contents = S(N.X)";
    let text = format!("{CELL}{later}");
    assert!(!today(&library, &text));
    assert_eq!(new(&mut side, &text), Err(Stop::Error));
}

/// A name without a path is not read from the module of the path before it, also when
/// a `let` first asks whether its pattern states a type (`Walker::names_stated`). The
/// first four have a type outside of modules that an alias would have to copy.
#[test]
fn a_bare_name_is_not_read_from_the_alias_before_it() {
    let library = Library::new(&[]);
    let mut side = library.worker();
    let module = "module M = {type t = K(int)\nlet v = K(1)}\nmodule N = M\n";
    for program in [
        "type z = N.t = K(int)\nlet f = z => {let x = N.v\nlet K(y) = z\n(x, y)}",
        "type z = M.t = K(int)\nlet f = z => {let x = (N.v: N.t)\nlet K(y) = z\n(x, y, z)}",
        "type z<'a> = Z(int) constraint 'a = int\nlet f = z => {let x = N.v\nlet Z(y) = z\n(x, y)}",
        "type z<'a> = Z('a, int) constraint 'a = N.t\nlet f = z => {let x = N.v\nlet Z(w, y) = z\n(x, y, w)}",
        "type z = Z(int)\nlet f = z => {let x = N.v\nlet Z(y) = z\n(x, y, z)}",
        "open M\nlet f = () => {let x = N.v\nlet K(y) = v\n(x, y)}",
    ] {
        let text = format!("{module}{program}");
        assert!(today(&library, &text), "{program}");
        let found = difference(&library, &mut side, &text, &mut LetThrough::default());
        assert_eq!(found, None, "{program}");
    }
}

/// Each program below `module N = M`: accepted or refused as by OCaml, which each was
/// run with, and otherwise as by today's checker.
fn below_an_alias(module: &str, programs: &[&str]) {
    as_todays(&Library::new(&[]), module, programs);
}

/// The same of programs that can name the units of `library`.
fn as_todays(library: &Library, module: &str, programs: &[&str]) {
    let mut side = library.worker();
    let mut wrong = Vec::new();
    for program in programs {
        let text = format!("{module}{program}");
        let old = today(library, &text);
        let new = new(&mut side, &text);
        match (old, &new) {
            (true, Ok(())) => {
                let through = &mut LetThrough::default();
                wrong.extend(difference(library, &mut side, &text, through));
            }
            (false, Err(Stop::Error)) => {}
            _ => wrong.push(format!("{program}\n  today {old}, new {new:?}")),
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// Each module of a named module type has types of its own, and so has each module in it;
/// what a signature names of the one around it is read in the module that has that one.
const NAMED_MODULES: &str = "module type S = {type t = A | B(int)\ntype r = {a: int, b: t}\ntype u\ntype v = array<u>\ntype p = private int\ntype q = private [> #a]\nlet x: u\nlet l: v\nlet i: p\nlet w: q\nlet f: 'a => 'a\nexception E(u)\nmodule K: {type k\nlet y: u\nlet z: k}\nmodule J = K\nmodule type I = {let c: u\ntype own}\nmodule C: I}\nmodule X: S\nmodule Y: S\nmodule A = X\nmodule type T = {type o\nmodule type In = {type n\nlet g: o\nlet h: n}\nmodule M: In\nmodule N: In}\nmodule P: T\nmodule Q: T\nmodule Via: P.In\nmodule Lit: {module L: S}\nlet same: X.u\nlet deep: P.M.n";

/// Whether OCaml accepts each, with [`NAMED_MODULES`] as `Dep`.
#[test]
fn a_module_of_a_named_module_type_has_its_own_types() {
    let mut library = Library::new(&[]);
    library
        .add_interface("Dep", NAMED_MODULES, &old_options())
        .expect("accepted");
    let programs: &[(bool, &str)] = &[
        (true, "let a = [Dep.X.x, Dep.X.x]"),
        (false, "let a = [Dep.X.x, Dep.Y.x]"),
        (true, "let a = [Dep.X.x, Dep.A.x]"),
        (false, "let a = [Dep.A.x, Dep.Y.x]"),
        (true, "let a = [Dep.X.x, Dep.same]"),
        (false, "let a = [Dep.Y.x, Dep.same]"),
        (true, "module N = Dep.X\nlet a = [N.x, Dep.X.x, Dep.A.x]"),
        (false, "module N = Dep.X\nlet a = [N.x, Dep.Y.x]"),
        (true, "module D = Dep\nlet a = [D.X.x, Dep.X.x]"),
        (false, "module D = Dep\nlet a = [D.X.x, Dep.Y.x]"),
        (true, "open Dep.X\nlet a = [x, Dep.X.x]"),
        (false, "open Dep.X\nlet b = x\nopen Dep.Y\nlet a = [x, b]"),
        (true, "let a = [Dep.X.l, [Dep.X.x]]"),
        (false, "let a = [Dep.X.l, [Dep.Y.x]]"),
        (true, "let a = (Dep.X.l: array<Dep.A.u>)"),
        (true, "let a = [Dep.X.K.y, Dep.X.x]"),
        (false, "let a = [Dep.X.K.y, Dep.Y.x]"),
        (true, "let a = [Dep.X.K.z, Dep.X.J.z]"),
        (false, "let a = [Dep.X.K.z, Dep.Y.K.z]"),
        (false, "let a = [Dep.X.J.z, Dep.Y.J.z]"),
        (true, "let a = [Dep.A.J.z, Dep.X.K.z]"),
        (true, "module N = Dep.X.J\nlet a = [N.z, Dep.X.K.z]"),
        (false, "module N = Dep.X.J\nlet a = [N.z, Dep.Y.K.z]"),
        (true, "let a = [Dep.X.C.c, Dep.X.x]"),
        (false, "let a = [Dep.X.C.c, Dep.Y.x]"),
        (true, "let a = [Dep.Y.C.c, Dep.Y.K.y]"),
        (true, "let a = [Dep.P.M.g, Dep.P.N.g]"),
        (false, "let a = [Dep.P.M.g, Dep.Q.M.g]"),
        (false, "let a = [Dep.P.M.h, Dep.P.N.h]"),
        (true, "let a = [Dep.P.M.h, Dep.deep]"),
        (false, "let a = [Dep.Q.M.h, Dep.deep]"),
        (true, "let a = [Dep.Via.g, Dep.P.M.g]"),
        (false, "let a = [Dep.Via.g, Dep.Q.M.g]"),
        (false, "let a = [Dep.Via.h, Dep.P.M.h]"),
        (false, "let a = [Dep.Lit.L.x, Dep.X.x]"),
        (true, "let a = [Dep.Lit.L.x, Dep.Lit.L.K.y]"),
        (true, "let a = [Dep.X.A, Dep.X.B(1)]"),
        (false, "let a = [Dep.X.A, Dep.Y.A]"),
        (true, "let a = [Dep.X.A, Dep.A.A]"),
        (
            true,
            "let f = x => switch x {| Dep.X.A => 1 | Dep.X.B(n) => n}",
        ),
        (
            false,
            "let f = x => switch x {| Dep.X.A => 1 | Dep.Y.B(n) => n}",
        ),
        (
            true,
            "let f = (x: Dep.X.t) => switch x {| A => 1 | B(n) => n}",
        ),
        (
            true,
            "let f = (x: Dep.A.t) => switch x {| Dep.X.A => 1 | B(n) => n}",
        ),
        (true, "let a = {Dep.X.a: 1, b: A}"),
        (false, "let a = {Dep.X.a: 1, b: Dep.Y.A}"),
        (true, "let f = (r: Dep.X.r) => [r.b, Dep.A.A]"),
        (false, "let f = (r: Dep.X.r) => [r.b, Dep.Y.A]"),
        (false, "let f = r => (r.Dep.X.a, r.Dep.Y.a)"),
        (true, "let a = (Dep.X.i :> int)"),
        (false, "let a: int = Dep.X.i"),
        (true, "let a = [Dep.X.i, Dep.A.i]"),
        (false, "let a = [Dep.X.i, Dep.Y.i]"),
        (true, "let a = (Dep.X.w :> [> #a])"),
        (false, "let a = [Dep.X.w, Dep.Y.w]"),
        (true, "let a = [Dep.X.w, Dep.A.w]"),
        (true, "let a = (Dep.X.f(1), Dep.X.f(\"a\"))"),
        (true, "let a = Dep.X.E(Dep.X.x)"),
        (false, "let a = Dep.X.E(Dep.Y.x)"),
        (true, "let a = [Dep.A.E(Dep.X.x), Dep.Y.E(Dep.Y.x)]"),
        (false, "let f = (x: Dep.X.nope) => x"),
        (false, "let a = Dep.X.nope"),
        (false, "let a = Dep.X.K.nope"),
        (true, "open Dep\nlet a = [X.x, A.x, same]"),
        (true, "type t = Dep.X.t = A | B(int)"),
        (false, "type t = Dep.X.t = A | B(string)"),
        (true, "type t = Dep.X.t = A | B(int)\nlet a = [A, Dep.A.A]"),
        (false, "let f = (x: Dep.S.t) => x"),
        (
            true,
            "module M = {let c = Dep.X.x\ntype z = Dep.X.u}\nmodule N = M\nlet a = [N.c, (Dep.A.x: N.z)]",
        ),
        (
            true,
            "module M = {module D = Dep.X\nlet c = D.x}\nmodule N = M\nlet a = [N.c, N.D.x, Dep.X.x]",
        ),
        (
            false,
            "module M = {module D = Dep.X\nlet c = D.x}\nmodule N = M\nlet a = [N.c, N.D.x, Dep.Y.x]",
        ),
    ];
    let mut wrong = Vec::new();
    for &(accepted, program) in programs {
        if today(&library, program) != accepted {
            wrong.push(program);
        }
    }
    assert!(wrong.is_empty(), "today's is not OCaml's: {wrong:#?}");
    let programs: Vec<&str> = programs.iter().map(|program| program.1).collect();
    as_todays(&library, "", &programs);
}

/// The spelling through an alias is an abbreviation of the type, whatever that is: a
/// coercion compares their arguments by variance. Four are refused.
#[test]
fn a_coercion_goes_through_the_alias_of_a_module() {
    let module = "module M = {type p<+'a> = P('a)\ntype n<-'a> = C('a => int)\ntype q<+'a>\ntype pi = private int\ntype r = private {x: int}\ntype i = I\nexternal pa: unit => p<[#a]> = \"pa\"\nexternal nab: unit => n<[#a | #b]> = \"nab\"\nexternal qa: unit => q<[#a]> = \"qa\"\nexternal piv: unit => pi = \"piv\"\nexternal o: unit => p<{\"a\": int, \"b\": int}> = \"o\"}\nmodule N = M\nmodule K = N\n";
    below_an_alias(
        module,
        &[
            "let v = (M.pa() :> N.p<[#a | #b]>)",
            "let v = (N.pa() :> M.p<[#a | #b]>)",
            "let v = (N.pa() :> K.p<[#a | #b]>)",
            "let v = (N.pa() :> N.p<[#a | #b]>)",
            "let v = (M.nab() :> N.n<[#a]>)",
            "let v = (M.qa() :> N.q<[#a | #b]>)",
            "let v = (N.qa() :> M.q<[#a | #b]>)",
            "let v = (M.piv() :> N.pi)",
            "let v = (N.piv() :> int)",
            "let v = (N.piv() :> M.pi)",
            "let v = (M.o() :> N.p<{\"a\": int}>)",
            "let v = ((f: M.p<[#a]> => int) => f :> (N.p<[#a]> => int) => int)",
            "let v = (N.P(1) :> M.p<int>)",
            "let v = (M.P(1) :> N.p<int>)",
            "let v = x => (x :> N.p<int>)",
            "let v = (M.I :> N.i)",
            "let v = (N.I :> M.i)",
            "let v = (x: M.p<[#a]>) => (x :> N.p<[#a | #b]>)",
            "let v = (x: array<M.pi>) => (x :> array<N.pi>)",
            "let v = (x: N.p<[#a | #b]>) => (x :> M.p<[#a]>)",
            "let v = (x: int) => (x :> N.pi)",
            "let v = (x: M.n<[#a]>) => (x :> N.n<[#a | #b]>)",
            "let v = (x: (M.p<[#a]> => int) => int) => (x :> (N.p<[#a | #b]> => int) => int)",
        ],
    );
}

/// Named and open variants, abbreviations, constrained parameters and private rows. Four
/// are refused.
#[test]
fn what_a_type_below_an_alias_stands_for() {
    let module = "module M = {type h = [#b | #c]\ntype ab = int\ntype pair<'a> = ('a, int)\ntype c<'a> = 'b constraint 'a = array<'b>\ntype d<'a> = D('a) constraint 'a = array<'b>\ntype t = private [> #a | #b]\ntype o = private {.. \"x\": int}\nlet open_h = (x: [> h]) => x\nlet some_h = (x: [< h]) => x\nlet n: ab = 1\nlet p: pair<ab> = (1, 1)\nexternal t: unit => t = \"t\"\nexternal o: unit => o = \"o\"\nlet end_ = (x: t) => switch x {| #a => #a | y => y}}\nmodule N = M\n";
    below_an_alias(
        module,
        &[
            "let v = N.open_h",
            "let v = N.some_h",
            "module P = {module K = M\nlet v: K.ab = 1\nlet w: K.pair<K.ab> = (1, 1)}\nmodule Q = P\nlet v = Q.v\nlet w = Q.w",
            "let v = N.n",
            "let v = N.p",
            "let v = (x: N.c<array<int>>): int => x",
            "let v = (x: N.c<array<string>>): M.c<array<string>> => x",
            "let v = (x: N.d<array<int>>) => switch x {| N.D(y) => y}",
            "let v = N.D([1])",
            "let v = (x: N.t): M.t => x",
            "let v = (x: M.o): N.o => x",
            "let v = (x: N.t) => switch x {| #a => #a | y => y}",
            "let v = (x: N.o) => x[\"x\"]",
            "let v = N.t()",
            "let v = (N.t() :> [> #a | #b])",
            "let v = (N.o() :> {..\"x\": int})",
            "let v = N.end_",
            "let v = (x: N.t) => (x :> [> #a | #b])",
            "let v = [N.t(), M.t()]",
            "let v = [N.o(), M.o()]",
            "module K = N\nlet v = [K.t(), M.t()]",
            "let v: N.t = #a",
            "let v = (x: N.c<array<int>>): string => x",
            "let v = N.D(1)",
            "let v = (x: N.d<int>) => x",
            "let v = (x: N.t): N.h => x",
        ],
    );
}

/// A value whose type ends in the row of a private type.
#[test]
fn a_value_below_an_alias_that_ends_in_a_private_row() {
    let module = "module P = {module M = {type t = private [> #a | #b]\nexternal t: t = \"%t\"\ntype o = private {.. \"x\": int}\nexternal o: o = \"%o\"}\nlet w = (M.t :> [> #a | #b])\nlet z = (M.o :> {.. \"x\": int})}\nmodule Q = P\n";
    below_an_alias(
        module,
        &[
            "let v = Q.w\nlet y = Q.z",
            "let l = [Q.w, (Q.M.t :> [> #a | #b])]",
            "let l = (x: Q.M.t) => [Q.w, x]",
        ],
    );
}

/// An abbreviation below an alias in a module that has an alias itself.
#[test]
fn an_abbreviation_below_an_alias_of_an_alias() {
    let module = "module M = {type o = O\ntype k = array<o>\nexternal v: unit => k = \"v\"\nmodule I = {type k = array<o>}}\nmodule N = M\n";
    below_an_alias(
        module,
        &[
            "module Q = {type t = {x: N.k, y: N.I.k}\nlet f = r => (r.x, r.y)}\nmodule R = Q\nlet f = (r: R.t) => (r.x, r.y)\nlet g = R.f",
            "module Q = {module N2 = N\ntype t = N2.k\nexternal w: unit => N2.k = \"w\"}\nmodule R = Q\nlet v = R.w()\nlet f = (x: R.t) => x",
        ],
    );
}

/// An external below an alias has the rule of its primitive (`Walker::scheme_through`):
/// what a `%raise` gives stays general, what another external gives does not.
#[test]
fn an_external_below_an_alias_has_its_rule() {
    let module = "type cell<'a> = {mutable contents: 'a}\nmodule M = {type t = A\nexternal r: t => cell<'a> = \"%raise\"\nexternal c: (t => cell<'a>) => t => cell<'a> = \"%component_identity\"\nexternal ig: (t => 'a) => unit = \"%ignore\"\nexternal o: t => cell<'a> = \"other\"}\nmodule N = M\n";
    below_an_alias(
        module,
        &[
            "let v = N.r(N.A)\nlet a: cell<int> = v\nlet b: cell<string> = v",
            "let v = N.o(N.A)\nlet a: cell<int> = v\nlet b: cell<string> = v",
            "let g = (x: N.t): cell<'a> => N.r(x)\nlet v = N.c(g)\nlet a: cell<int> = v(N.A)\nlet b: cell<string> = v(N.A)",
            "let g = (x: N.t) => 1\nN.ig(g)",
        ],
    );
}

/// What a declaration or a rest pattern asks of a type below an alias. The last three hold
/// themselves and are refused.
#[test]
fn what_a_declaration_asks_of_a_type_below_an_alias() {
    let module = "module M = {type r = {a: int, @as(\"z\") b: string, c?: int}\ntype s = {@as(\"z\") b: string, c?: int}\n@unboxed type u = S(string) | I(int)\ntype w = {x: int}\ntype arr = array<int>\ntype a<'x> = ('x, int)\ntype b<'x> = 'x\ntype d<'x> = int}\nmodule N = M\n";
    below_an_alias(
        module,
        &[
            "let f = ({a, ...N.s as rest}: M.r) => (a, rest)",
            "let f = ({a, ...N.s as rest}: N.r) => (a, rest)",
            "@unboxed type a = A(N.u)",
            "@unboxed type a = A(N.w) | B(N.arr)",
            "type rec t = T(N.a<t>)",
            "type rec t = N.d<t>",
            "type rec t = N.a<t>",
            "type rec t = N.b<t>",
            "type rec t = {x: N.b<u>} and u = N.a<u>",
        ],
    );
}

/// What a match below an alias says of values that are one at run time.
#[test]
fn a_match_below_an_alias_knows_the_values_at_run_time() {
    let module = "module M = {@unboxed type b = | @as(true) T | Bool(bool)\n@unboxed type s = | @as(\"a\") Aa | Str(string)}\nmodule N = M\n";
    below_an_alias(
        module,
        &[
            "let f = x => switch x {| N.T => 1 | N.Bool(true) => 2 | N.Bool(false) => 3}",
            "let f = x => switch x {| N.Str(\"a\") => 1 | N.Aa => 2 | _ => 3}",
            "let f = x => switch x {| N.Str(\"a\") => 1 | N.Str(_) => 2}",
            "let f = x => switch x {| N.Bool(true) => 1 | N.Bool(false) => 2}",
        ],
    );
}

/// A use through an alias is one of the type and the member that are declared.
#[test]
fn a_use_through_an_alias_is_one_of_the_declaration() {
    let before = "external \\\"==\": ('a, 'a) => bool = \"%equal\"\nexternal throw: exn => 'a = \"%raise\"\n";
    below_an_alias(
        before,
        &[
            "let f = () => {module M = {type t = A | B}\nmodule N = M\nN.A == N.A}",
            "let f = () => {module M = {type t = A | B\ntype u = U}\nmodule N = M\nlet g = (x: N.t) => x\nlet _ = g(B)\n1}",
            "let f = () => {module M = {type t = A | B}\nmodule N = M\nlet g = x => switch x {| N.A => 1 | N.B => 2}\ng(M.A)}",
            "let f = () => {module M = {type r = {a: int, b: int}}\nmodule N = M\nlet r = {N.a: 1, b: 2}\nr.a}",
            "let f = () => {module M = {exception E(int)\nexception G}\nmodule N = M\nthrow(N.E(1))}",
        ],
    );
}

/// Warning 4 names the type with the modules the match does not stand in (each run with
/// OCaml). Wrong bodies: the name alone; the whole path; the path at the end of the unit.
#[test]
fn a_fragile_match_names_the_module_of_its_type() {
    let list = "-a+4";
    let mut warnings = WarningConfig::new();
    warnings.parse(list).expect("a list");
    warnings.parse_as_error("-a").expect("a list");
    let options = CompilerOptions {
        check_only: true,
        nopervasives: true,
        warning_specs: vec![list.to_string()],
        warning_error_specs: vec!["-a".to_string()],
        ..Default::default()
    };
    let library = Library::new(&[]);
    let mut side = library.worker();
    let module = "module M = {type k = X | Y}\n";
    for (program, name) in [
        (
            "type k = X | Y\nlet f = x => switch x {| X => 1 | _ => 2}",
            "k",
        ),
        ("MODlet f = x => switch x {| M.X => 1 | _ => 2}", "M.k"),
        (
            "MODopen M\nlet f = x => switch x {| X => 1 | _ => 2}",
            "M.k",
        ),
        ("MODlet f = (x: M.k) => switch x {| X => 1 | _ => 2}", "M.k"),
        (
            "MODtype z = M.k\nlet f = (x: z) => switch x {| X => 1 | _ => 2}",
            "M.k",
        ),
        (
            "module M = {type k = X | Y\nlet f = x => switch x {| X => 1 | _ => 2}}",
            "k",
        ),
        (
            "module N = {MOD}\nlet f = x => switch x {| N.M.X => 1 | _ => 2}",
            "N.M.k",
        ),
        (
            "module N = {MODlet f = x => switch x {| M.X => 1 | _ => 2}}",
            "M.k",
        ),
        (
            "module N = {type k = X | Y\nmodule I = {let f = x => switch x {| X => 1 | _ => 2}}}",
            "k",
        ),
        (
            "let f = {MODlet g = x => switch x {| M.X => 1 | _ => 2}\n1}",
            "M.k",
        ),
        // Below an alias, by the module that declares it.
        (
            "MODmodule N = M\nlet f = x => switch x {| N.X => 1 | _ => 2}",
            "M.k",
        ),
        (
            "MODmodule N = M\nmodule O = N\nlet f = (x: O.k) => switch x {| X => 1 | _ => 2}",
            "M.k",
        ),
        (
            "MODmodule N = M\nopen N\nlet f = x => switch x {| X => 1 | _ => 2}",
            "M.k",
        ),
        (
            "module Q = {MOD}\nmodule R = Q\nlet f = x => switch x {| R.M.X => 1 | _ => 2}",
            "Q.M.k",
        ),
        (
            "MODlet f = {module L = M\nx => switch x {| L.X => 1 | _ => 2}}",
            "M.k",
        ),
        (
            "MODmodule N = M\ntype z = N.k = X | Y\nlet f = (x: z) => switch x {| X => 1 | _ => 2}",
            "M.k",
        ),
    ] {
        let text = program.replace("MOD", module);
        let (arena, structure) = parsed(&text);
        let unit = Unit {
            warnings: &warnings,
            ..unit_of(&arena, &structure)
        };
        let new = reports_of(&mut side, &unit, &text);
        assert_eq!(
            new,
            todays_reports_with(&library, &options, &text),
            "{text}"
        );
        assert!(
            new.len() == 1 && new[0].contains(&format!("type {name}.")),
            "{new:?}"
        );
    }
}

/// What waits for the end of the unit meets types whose scope was left: each check in
/// each scope says what OCaml says of it, which is the same in all (run with it). Of what
/// waits only a match (11, 12, 56 and 57) and an argument of `ignore` (5) look at a type;
/// a missing case (8) is looked for at once, and an unused name or open has none.
#[test]
fn a_late_check_meets_a_type_whose_scope_was_left() {
    let before =
        "external ignore: 'a => unit = \"%ignore\"\nexternal magic: 'a => 'b = \"%identity\"\n";
    let declared = "type t = P | Q\ntype r = {q: t}\ntype g = int => int\n";
    let list = "-a+5+8+11+12+56+57";
    let mut warnings = WarningConfig::new();
    warnings.parse(list).expect("a list");
    warnings.parse_as_error("-a").expect("a list");
    let options = CompilerOptions {
        check_only: true,
        nopervasives: true,
        warning_specs: vec![list.to_string()],
        warning_error_specs: vec!["-a".to_string()],
        ..Default::default()
    };
    let library = Library::new(&[]);
    let mut side = library.worker();
    let mut check = |text: &str, numbers: &[i32]| -> Result<(), Declined> {
        let (arena, structure) = parsed(text);
        let unit = Unit {
            warnings: &warnings,
            ..unit_of(&arena, &structure)
        };
        let NewSide { worker, units, .. } = &mut side;
        match worker.check_unit(&unit, units) {
            Ok(checked) => {
                let found = checked.report(&unit).expect(text);
                let found: Vec<i32> = found.iter().map(|row| row.warning.number()).collect();
                assert_eq!(found, numbers, "{text}");
            }
            Err(Stop::Declined(reason)) => return Err(reason),
            Err(stop) => panic!("{text}: {stop:?}"),
        }
        let new = reports_of(&mut side, &unit, text);
        assert_eq!(new, todays_reports_with(&library, &options, text), "{text}");
        Ok(())
    };
    for (body, numbers) in [
        ("x => switch x {| Q => 1}", &[8][..]),
        ("x => switch x {| (P, Q) => 1}", &[8]),
        ("(Q) => 1", &[8]),
        ("x => switch x {| Q => 1 | P => 2 | _ => 3}", &[11]),
        ("x => switch x {| (Q | P | Q, 1) => 1 | _ => 3}", &[12]),
        ("x => switch x {| Q => 1 | _ => 2}", &[]),
        ("x => switch x {| (P, Q) => 1 | (_, _) => 2}", &[]),
        (
            "(x, k) => switch x {| (Q, y) | (y, Q) if k(y) => y | _ => P}",
            &[57],
        ),
        ("x => switch x {| {q: Q} => 1 | {q: _} => 2}", &[]),
        ("x => switch x {| [Q] => 1 | _ => 2}", &[]),
        (
            "x => switch x {| #A(Q) => 1 | #A(_) => 2 | #B(_) => 3}",
            &[],
        ),
        ("x => {ignore(x)\nlet _ = (x: t => t)\n1}", &[5]),
        ("x => {ignore(x)\nlet _ = (x: g)\n1}", &[5]),
    ] {
        for around in [
            "let a = {module M = {TYPES let v = BODY}\n1}",
            "let a = {module M = {TYPES}\nlet _ = {open M\nBODY}\n1}",
            "let a = {let b = {module M = {TYPES module N = {let v = BODY}}\nlet c = 1\nc}\nb}",
            "let a = y => {let f = z => {module M = {TYPES let v = BODY}\nz}\nf(y)}",
            "let a = {module M = {TYPES let v = BODY}\n1}\ntype z = P | Q\nlet b = (P: z)",
        ] {
            let text = around.replace("TYPES", declared).replace("BODY", body);
            assert_eq!(check(&format!("{before}{text}"), numbers), Ok(()), "{text}");
        }
    }
    // Declined today; whoever builds one finds OCaml's answer here.
    for (text, numbers) in [
        (
            "let f = (type a, x: option<a>, d: a) => switch x {| Some(y) => y | _ => d}",
            &[][..],
        ),
        (
            "let f = (type a, x: option<a>) => switch x {| Some(_) => 1 | None => 2 | _ => 3}",
            &[11],
        ),
        (
            "module F = (X: {type t}) => {type t = P | Q\nlet v = x => switch x {| Q => 1 | _ => 2}}",
            &[],
        ),
        (
            "module F = (X: {type t = P | Q}) => {let v = x => switch x {| X.Q => 1 | _ => 2}}",
            &[],
        ),
        (
            "module type S = {type t = P | Q\nlet w: t}\nlet f = (m: module(S)) => {let module(M) = m\nswitch M.w {| M.Q => 1 | _ => 2}}",
            &[],
        ),
        (
            "module type S = {type t\nlet w: option<t>}\nlet f = (m: module(S)) => {let module(M) = m\nswitch M.w {| Some(_) => 1 | _ => 2}}",
            &[],
        ),
    ] {
        println!("{:?}: {text}", check(&format!("{before}{text}"), numbers));
    }
}

/// Where a type or a package leaves the scope of a local module through an alias, no
/// program that OCaml refuses is accepted (CHECKER_REWRITE.md 10.28, decision 299).
/// Every package declines before a node of it is made, whatever road leads to it.
#[test]
fn what_leaves_a_scope_through_an_alias_is_not_accepted() {
    let package = "module type S = {let v: int}\nmodule M = {let v = 1}\nlet p: module(S) = module(M)\ntype t = module(S)";
    let library = Library::new(&[("Pk", package)]);
    let mut side = library.worker();
    for text in [
        "let f = (x: module(Pk.S)) => x",
        "let f = () => {module L = Pk\n(x: module(L.S)) => x}",
        "let f = () => {module L = Pk\nL.p}",
        "let x = Pk.p",
        "let f = (x: Pk.t) => x",
        "let f = () => {module L = Pk\n(x: L.t) => x}",
    ] {
        let declined = Err(Stop::Declined(Declined::PackageType));
        assert_eq!(new(&mut side, text), declined, "{text}");
        assert!(today(&library, text), "{text}");
    }
    for program in [
        "let f = () => {module M = {type t = A}\nmodule L = M\nL.A}",
        "let f = () => {module M = {type t = A\ntype p = (t, t)}\nmodule L = M\nlet x: L.p = (L.A, L.A)\nx}",
        "module M = {module A = {type t = X}\nmodule N = A\nlet r = ref(N)\nlet x: N.t = N.X}\nlet () = M.r.contents = S(M.x)",
        "module M = {module A = {type t = X}\nmodule N = A\nlet r = ref(N)\nlet x = N.X}\nlet () = M.r.contents = S(M.x)",
        "module M = {module A = {type t = X\ntype p = (t, t)}\nmodule N = A\nlet r = ref(N)\nlet x: N.p = (N.X, N.X)}\nlet () = M.r.contents = S(M.x)",
    ] {
        let text = format!("{CELL}{program}");
        assert_eq!(new(&mut side, &text), Err(Stop::Error), "{program}");
        assert!(!today(&library, &text), "{program}");
    }
}

/// What a value names of the module around its own is that module as it is declared, by
/// whatever alias the value is reached; what its own module declares has the path as it is
/// written, up to an alias inside of it. The types are those OCaml's errors print.
#[test]
fn a_type_of_the_module_around_is_named_where_it_is_declared() {
    let mut library = Library::new(&[]);
    let interface = "module type S = {type t\nmodule K: {type k\nlet a: t\nlet b: k\nmodule N: {let c: t\nlet d: k}\nmodule M = N}\nmodule J = K\nlet e: t}\nmodule X: S\nmodule Q = X\nmodule P: {module Z: S}\nmodule L: {type t\nmodule K: {type k\nlet a: t\nlet b: k\nmodule N: {let c: t\nlet d: k}\nmodule M = N}\nmodule J = K\nlet e: t}\nmodule R = L";
    library
        .add_interface("C", interface, &old_options())
        .expect("accepted");
    let mut side = library.worker();
    let aliases = "module Vc = C\nmodule V0 = C.X\nmodule V1 = C.Q\nmodule VK = C.X.K\nmodule VJ = C.X.J\nmodule W0 = Vc.X\nmodule WK = Vc.X.K\nmodule WJ = Vc.X.J\nmodule L0 = C.L\nmodule LK = C.L.K\nmodule LJ = C.L.J\nmodule L1 = C.R\nmodule VV = V0\n";
    let expected: &[(&str, &[&str])] = &[
        (
            "C.X.t",
            &[
                "C.X.e",
                "C.X.K.a",
                "C.X.J.a",
                "C.X.K.N.c",
                "C.X.K.M.c",
                "C.Q.K.a",
                "C.Q.J.a",
                "C.Q.K.N.c",
                "C.Q.K.M.c",
                "Vc.X.K.a",
                "Vc.X.J.a",
                "Vc.X.K.N.c",
                "Vc.X.K.M.c",
                "Vc.Q.K.a",
                "Vc.Q.J.a",
                "Vc.Q.K.N.c",
                "Vc.Q.K.M.c",
                "V0.K.a",
                "V0.J.a",
                "V0.K.N.c",
                "V0.K.M.c",
                "V1.K.a",
                "V1.J.a",
                "V1.K.N.c",
                "V1.K.M.c",
                "W0.K.a",
                "W0.J.a",
                "W0.K.N.c",
                "W0.K.M.c",
                "VV.K.a",
                "VV.J.a",
                "VV.K.N.c",
                "VV.K.M.c",
                "VK.a",
                "VK.N.c",
                "VJ.a",
                "VJ.N.c",
                "WK.a",
                "WK.N.c",
                "WJ.a",
                "WJ.N.c",
            ],
        ),
        (
            "C.X.K.k",
            &[
                "C.X.K.b",
                "C.X.J.M.d",
                "C.Q.J.M.d",
                "Vc.X.J.M.d",
                "Vc.Q.J.M.d",
                "V0.J.M.d",
                "V1.J.M.d",
                "W0.J.M.d",
                "VV.J.M.d",
                "VK.M.d",
                "VJ.M.d",
                "WK.M.d",
                "WJ.M.d",
            ],
        ),
        ("C.X.J.k", &["C.X.J.b"]),
        ("C.Q.t", &["C.Q.e"]),
        ("C.Q.K.k", &["C.Q.K.b"]),
        ("C.Q.J.k", &["C.Q.J.b"]),
        ("Vc.X.t", &["Vc.X.e"]),
        ("Vc.X.K.k", &["Vc.X.K.b"]),
        ("Vc.X.J.k", &["Vc.X.J.b"]),
        ("Vc.Q.t", &["Vc.Q.e"]),
        ("Vc.Q.K.k", &["Vc.Q.K.b"]),
        ("Vc.Q.J.k", &["Vc.Q.J.b"]),
        ("V0.t", &["V0.e"]),
        ("V0.K.k", &["V0.K.b"]),
        ("V0.J.k", &["V0.J.b"]),
        ("V1.t", &["V1.e"]),
        ("V1.K.k", &["V1.K.b"]),
        ("V1.J.k", &["V1.J.b"]),
        ("W0.t", &["W0.e"]),
        ("W0.K.k", &["W0.K.b"]),
        ("W0.J.k", &["W0.J.b"]),
        ("VV.t", &["VV.e"]),
        ("VV.K.k", &["VV.K.b"]),
        ("VV.J.k", &["VV.J.b"]),
        ("Vc.P.Z.t", &["Vc.P.Z.e"]),
        (
            "C.P.Z.t",
            &["Vc.P.Z.K.a", "Vc.P.Z.J.a", "Vc.P.Z.K.N.c", "Vc.P.Z.K.M.c"],
        ),
        ("Vc.P.Z.K.k", &["Vc.P.Z.K.b"]),
        ("Vc.P.Z.J.k", &["Vc.P.Z.J.b"]),
        ("C.P.Z.K.k", &["Vc.P.Z.J.M.d"]),
        (
            "C.L.t",
            &[
                "C.L.e",
                "C.L.K.a",
                "C.L.J.a",
                "C.L.K.N.c",
                "C.L.K.M.c",
                "C.R.K.a",
                "C.R.J.a",
                "C.R.K.N.c",
                "C.R.K.M.c",
                "Vc.L.K.a",
                "Vc.L.J.a",
                "Vc.L.K.N.c",
                "Vc.L.K.M.c",
                "Vc.R.K.a",
                "Vc.R.J.a",
                "Vc.R.K.N.c",
                "Vc.R.K.M.c",
                "L0.K.a",
                "L0.J.a",
                "L0.K.N.c",
                "L0.K.M.c",
                "L1.K.a",
                "L1.J.a",
                "L1.K.N.c",
                "L1.K.M.c",
                "LK.a",
                "LK.N.c",
                "LJ.a",
                "LJ.N.c",
            ],
        ),
        (
            "C.L.K.k",
            &[
                "C.L.K.b",
                "C.L.J.M.d",
                "C.R.J.M.d",
                "Vc.L.J.M.d",
                "Vc.R.J.M.d",
                "L0.J.M.d",
                "L1.J.M.d",
                "LK.M.d",
                "LJ.M.d",
            ],
        ),
        ("C.L.J.k", &["C.L.J.b"]),
        ("C.R.t", &["C.R.e"]),
        ("C.R.K.k", &["C.R.K.b"]),
        ("C.R.J.k", &["C.R.J.b"]),
        ("Vc.L.t", &["Vc.L.e"]),
        ("Vc.L.K.k", &["Vc.L.K.b"]),
        ("Vc.L.J.k", &["Vc.L.J.b"]),
        ("Vc.R.t", &["Vc.R.e"]),
        ("Vc.R.K.k", &["Vc.R.K.b"]),
        ("Vc.R.J.k", &["Vc.R.J.b"]),
        ("L0.t", &["L0.e"]),
        ("L0.K.k", &["L0.K.b"]),
        ("L0.J.k", &["L0.J.b"]),
        ("L1.t", &["L1.e"]),
        ("L1.K.k", &["L1.K.b"]),
        ("L1.J.k", &["L1.J.b"]),
        ("VK.k", &["VK.b"]),
        ("VJ.k", &["VJ.b"]),
        ("WK.k", &["WK.b"]),
        ("WJ.k", &["WJ.b"]),
        ("LK.k", &["LK.b"]),
        ("LJ.k", &["LJ.b"]),
    ];
    let mut wrong = Vec::new();
    for (ty, values) in expected {
        for value in *values {
            let found = new_values(
                &mut side,
                &format!("{aliases}let z = {value}"),
                Ways::default(),
            );
            let found = format!("{found:?}");
            if !found.contains(&format!("(^{ty})")) && !found.contains(&format!("({ty})")) {
                wrong.push(format!("{value}: {ty}, not {found}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
