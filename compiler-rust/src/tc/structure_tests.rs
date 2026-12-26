//! Tests of structures, aliases, opens and local modules (R5b-5, CHECKER_REWRITE.md
//! 10.22, decisions 110 to 122): the verdict and the warnings of today's checker.
//! Each verdict of the tables was OCaml's too.

use super::bridge::rows::missing;
use super::decl_oracle::{Library, NewSide, Published, parsed, unit_of};
use super::report_tests::{new_reports, todays_reports};
use super::unit::Worker;
use super::walk::ErrorKind;
use super::{Declined, Stop, steps};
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
                "module M = {exception E(int)}\nmodule N = M\nlet f = x => switch x {| N.E(i) => i | _ => 0}",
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
        (
            "let f = () => {module M = {type t = A}\nM.A}",
            ErrorKind::ScopingLetModule,
            "module M = {type t = A}\nM.A",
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
    // Nothing with a module or an `open` has a typed tree, whatever is published.
    for (text, published) in [
        ("open Dep\ntype a = int\nlet b = v\ntype c = int", true),
        ("type a = int\nlet b = {open Dep\nv}\ntype c = int", true),
        ("module M = {let x = 1}\nlet y = 1", false),
        ("%%private(let x = 1)", false),
        ("let f = () => {module N = Dep\n1}", false),
        // The exception of a local module is no item of the unit.
        (
            "type a = int\nlet f = () => {module M = {exception E}\nM.E}\nexception E(int)",
            true,
        ),
        (
            "type a = int\nlet f = () => {module M = {type t = A\nlet x = 1}\nM.x}\ntype b = string",
            true,
        ),
    ] {
        let library = Library::new(&[("Dep", DEP)]);
        let mut side = library.worker();
        let (arena, structure) = parsed(text);
        let unit = unit_of(&arena, &structure);
        let NewSide { worker, units, .. } = &mut side;
        let mut checked = worker.check_unit(&unit, units).expect(text);
        assert!(missing(&checked, &unit).is_some(), "{text}");
        let segment = checked.publish(&unit, None).map(|segment| {
            let items = &segment.signature.ordered_items;
            items.len()
        });
        let expected = if published {
            Ok(3)
        } else {
            Err(Declined::Module)
        };
        assert_eq!(segment, expected, "{text}");
    }
}

fn nested(n: usize, before: &str, inside: &str, after: &str) -> String {
    before.repeat(n) + inside + &after.repeat(n)
}

/// A program by its size, its name, and the most steps one of its size costs.
type Shape = (&'static str, u64, fn(usize) -> String);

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
        assert!(new(&mut side, &text).is_err(), "{program}");
        assert!(!today(&library, &text), "{program}");
    }
}
