//! Tests of the inclusion of modules in an interface (R6d, CHECKER_REWRITE.md 10.28,
//! step 2): a real interface, and its implementation. Every verdict and warning is
//! OCaml's.

use super::decl::own_type;
use super::decl_oracle::{Library, old_options, parsed, unit_of};
use super::expand::{ABBREV, ExpandMode};
use super::graph::NONE;
use super::report_tests::{reports_of, todays_reports_of};
use super::scope::{Key, Resolved, ResolvedKind, UNIT_MASK, WarningKind};
use super::unit::Unit;
use super::{Declined, Stop, steps};
use crate::diagnostics::WarningConfig;
use crate::driver::checker_probe::{Answer, last};
use crate::driver::{CheckerChoice, CompilerOptions, compile_source_in_process};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Verdict {
    Accepted,
    /// The interface is accepted and the implementation is not.
    Refused,
    NoInterface,
}
use Verdict::{Accepted, NoInterface, Refused};

fn both() -> CompilerOptions {
    CompilerOptions {
        checker: CheckerChoice::Both,
        ..old_options()
    }
}

/// What today's checker and the new one say of the last of the two files that one of them
/// refuses. The compile of a unit of two verdicts, or of two published texts, is an error.
fn verdict(interface: &str, implementation: &str) -> (Verdict, Option<Answer>) {
    verdict_in(Library::new(&[]), interface, implementation)
}

/// [`verdict`] of files that can name the units of `library`.
fn verdict_in(
    mut library: Library,
    interface: &str,
    implementation: &str,
) -> (Verdict, Option<Answer>) {
    let _ = last();
    if let Err(error) = library.add_interface("Case", interface, &both()) {
        assert!(!error.contains("checker"), "{interface}: {error}");
        return (NoInterface, last());
    }
    let answer = last();
    if answer != Some(Ok(Ok(()))) {
        return (Accepted, answer);
    }
    let registry = &library.registry;
    let (file, name) = ("Case.res", "Case");
    let compiled =
        compile_source_in_process(implementation, file, name, &both(), registry, true, None);
    let verdict = match compiled.is_ok() {
        true => Accepted,
        false => Refused,
    };
    (verdict, last())
}

/// Of a module: what it misses, what differs in it, the types of it that an item after it
/// names, and which error comes first.
#[test]
fn modules_are_included_as_ocaml_includes_them() {
    let mut wrong = Vec::new();
    for (interface, implementation, expected) in [
        ("module M: {let x: int}", "module M = {let x = 1}", Accepted),
        (
            "module M: {let x: int}",
            "module M = {let y = 2\nlet x = 1}",
            Accepted,
        ),
        (
            "module M: {let a: int\nlet b: int}",
            "module M = {let b = 2\nlet a = 1}",
            Accepted,
        ),
        (
            "module M: {let x: string}",
            "module M = {let x = 1}",
            Refused,
        ),
        (
            "module M: {let x: int\nlet y: int}",
            "module M = {let x = 1}",
            Refused,
        ),
        ("module M: {let x: int}", "let x = 1", Refused),
        ("module M: {}", "let m = 1", Refused),
        (
            "module M: {let x: int}",
            "module M = {let x = \"a\"\nlet x = 1}",
            Accepted,
        ),
        (
            "module M: {let x: string}",
            "module M = {let x = \"a\"\nlet x = 1}",
            Refused,
        ),
        (
            "module M: {type t\nlet x: t}\nlet y: M.t",
            "module M = {type t = int\nlet x = 1}\nlet y = M.x",
            Accepted,
        ),
        (
            "module M: {type t\nlet x: t}\nlet y: M.t",
            "module M = {type t = int\nlet x = 1}\nlet y = \"a\"",
            Refused,
        ),
        ("module M: {type t}", "module M = {let x = 1}", Refused),
        (
            "module M: {type t = string}",
            "module M = {type t = int}",
            Refused,
        ),
        (
            "module M: {type t = A | B(int)}\nlet v: M.t",
            "module M = {type t = A | B(int)}\nlet v = M.B(1)",
            Accepted,
        ),
        (
            "module M: {type t = A | B}",
            "module M = {type t = B | A}",
            Refused,
        ),
        (
            "module M: {type r = {a: int}\nlet r: r}\nlet s: M.r",
            "module M = {type r = {a: int}\nlet r = {a: 1}}\nlet s = {M.a: 2}",
            Accepted,
        ),
        (
            "type o\nmodule M: {let x: o}",
            "type o = int\nmodule M = {let x = 1}",
            Accepted,
        ),
        (
            "type o\nmodule M: {let x: o}",
            "type o = int\nmodule M = {let x = \"a\"}",
            Refused,
        ),
        (
            "module M: {module N: {type t\nlet x: t}\nlet y: N.t}\nlet z: M.N.t",
            "module M = {module N = {type t = int\nlet x = 1}\nlet y = N.x}\nlet z = M.y",
            Accepted,
        ),
        (
            "module M: {module N: {let x: string}}",
            "module M = {module N = {let x = 1}}",
            Refused,
        ),
        (
            "module M: {module N: {let x: int}}",
            "module M = {let x = 1}",
            Refused,
        ),
        (
            "module M: {module N: {let x: int}\nlet a: int}",
            "module M = {let a = 1\nmodule N = {let y = 1\nlet x = 1}}",
            Accepted,
        ),
        (
            "module M: {exception E(int)}",
            "module M = {exception E(int)}",
            Accepted,
        ),
        (
            "module M: {exception E(int)}",
            "module M = {exception E(string)}",
            Refused,
        ),
        (
            "module M: {exception E(int)\nlet x: int}",
            "module M = {let x = 1\nexception E(int)}",
            Accepted,
        ),
        (
            "module M: {external f: int => int = \"f\"}",
            "module M = {external f: int => int = \"f\"}",
            Accepted,
        ),
        (
            "module M: {let f: int => int\nlet x: int}",
            "module M = {external f: int => int = \"f\"\nlet x = 1}",
            Accepted,
        ),
        (
            "module M: {external f: int => int = \"f\"}",
            "module M = {external f: int => int = \"g\"}",
            Refused,
        ),
        (
            "module M: {external f: int => int = \"f\"}",
            "module M = {let f = (x: int) => x}",
            Refused,
        ),
        (
            "external f: int => int = \"f\"\nmodule M: {external g: int => int = \"g\"\nmodule N: {external h: int => int = \"h\"}}",
            "external f: int => int = \"f\"\nmodule M = {let a = 1\nexternal b: int => int = \"b\"\nexternal g: int => int = \"g\"\nmodule N = {external c: int => int = \"c\"\nexternal h: int => int = \"h\"}}",
            Accepted,
        ),
        (
            "module M: {external g: int => int = \"g\"\nmodule N: {external h: int => int = \"h\"}}",
            "module M = {external b: int => int = \"b\"\nexternal g: int => int = \"g\"\nmodule N = {external c: int => int = \"c\"\nexternal h: int => int = \"c\"}}",
            Refused,
        ),
        (
            "module M: {external f: int => int = \"f\"\nlet g: int}",
            "module M = {external f: string => int = \"z\"\nexternal f: int => int = \"f\"\nlet g = 1}",
            Accepted,
        ),
        (
            "module M: {let f: 'a => 'a}",
            "module M = {let f = x => x}",
            Accepted,
        ),
        (
            "module M: {let f: 'a => 'a}",
            "module M = {let f = (x: int) => x}",
            Refused,
        ),
        (
            "module M: {type t = private int\nlet x: t}",
            "module M = {type t = int\nlet x = 1}",
            Accepted,
        ),
        (
            "module M: {type t = private [> #a]\nlet x: t}\nlet y: M.t",
            "module M = {type t = [#a | #b]\nlet x = #b}\nlet y = M.x",
            Accepted,
        ),
        (
            "module M: {type t = private [> #a | #c]}",
            "module M = {type t = [#a | #b]}",
            Refused,
        ),
        (
            "module M: {type t<'a>\nlet x: t<int>}",
            "module M = {type t<'a> = array<'a>\nlet x = [1]}",
            Accepted,
        ),
        (
            "module M: {type t<'a>\nlet x: t<string>}",
            "module M = {type t<'a> = array<'a>\nlet x = [1]}",
            Refused,
        ),
        (
            "module A: {type t}\nmodule B: {type t}\nlet x: B.t",
            "module A = {type t = int}\nmodule B = {type t = string}\nlet x = \"a\"",
            Accepted,
        ),
        (
            "module A: {type t}\nmodule B: {type t}\nlet x: A.t",
            "module A = {type t = int}\nmodule B = {type t = string}\nlet x = \"a\"",
            Refused,
        ),
        (
            "module A: {let a: int}\nmodule B: {let b: int}",
            "module B = {let b = 1}\nmodule A = {let a = 1}",
            Accepted,
        ),
        (
            "module M: {let x: string}\nlet y: int",
            "module M = {let x = 1}\nlet y = \"a\"",
            Refused,
        ),
        (
            "module M: {let x: string}\nlet y: int",
            "module M = {let x = 1}",
            Refused,
        ),
        (
            "type cell<'a> = {mutable contents: 'a}\ntype opt<'a> = N0 | S0('a)\nmodule M: {let r: cell<opt<int>>}",
            "type cell<'a> = {mutable contents: 'a}\ntype opt<'a> = N0 | S0('a)\nmodule M = {let r = {contents: N0}}",
            Accepted,
        ),
        (
            "type cell<'a> = {mutable contents: 'a}\ntype opt<'a> = N0 | S0('a)\nmodule M: {let r: cell<opt<int>>}\nlet s: cell<opt<string>>",
            "type cell<'a> = {mutable contents: 'a}\ntype opt<'a> = N0 | S0('a)\nmodule M = {let r = {contents: N0}}\nlet s = M.r",
            Refused,
        ),
        (
            "type cell<'a> = {mutable contents: 'a}\ntype opt<'a> = N0 | S0('a)\nmodule M: {let r: cell<opt<int>>}\nlet s: cell<opt<int>>",
            "type cell<'a> = {mutable contents: 'a}\ntype opt<'a> = N0 | S0('a)\nmodule M = {let r = {contents: N0}}\nlet s = M.r",
            Accepted,
        ),
        (
            "type cell<'a> = {mutable contents: 'a}\ntype opt<'a> = N0 | S0('a)\nmodule M: {type t\nlet r: cell<opt<t>>}",
            "type cell<'a> = {mutable contents: 'a}\ntype opt<'a> = N0 | S0('a)\nmodule M = {type t = A\nlet r = {contents: N0}}",
            Refused,
        ),
        ("module M: {}\nmodule M: {}", "", NoInterface),
        ("module M: {type t\ntype t}", "", NoInterface),
        (
            "module M: {let x: int\nlet x: string}",
            "module M = {let x = \"a\"}",
            Accepted,
        ),
        (
            "module M: {let x: int\nlet x: string}",
            "module M = {let x = 1}",
            Refused,
        ),
        (
            "module M: {let \\\"x$\": int\nlet \\\"x$\": int}",
            "module M = {let \\\"x$\" = 1}",
            Accepted,
        ),
        (
            "module M: {let new: int\nlet \\\"$$new\": int}",
            "module M = {let new = 1\nlet \\\"$$new\" = 2}",
            NoInterface,
        ),
        (
            "module M: {type t = A}\nmodule N: {open M\nlet x: t}",
            "module M = {type t = A}\nmodule N = {let x = M.A}",
            Accepted,
        ),
        (
            "module M: {type t = A}\nopen M\nlet x: t",
            "module M = {type t = A}\nlet x = M.A",
            Accepted,
        ),
        (
            "module M: {let x: t}",
            "module M = {let x = 1}",
            NoInterface,
        ),
        (
            "let x: M.t\nmodule M: {type t}",
            "module M = {type t}\nlet x = 1",
            NoInterface,
        ),
        (
            "type t = int\nmodule M: {type t = string\nlet x: t}\nlet y: t",
            "type t = int\nmodule M = {type t = string\nlet x = \"a\"}\nlet y = 1",
            Accepted,
        ),
        (
            "module M: {type rec t = N | C(t) and u = array<t>\nlet x: u}",
            "module M = {type rec t = N | C(t) and u = array<t>\nlet x = [C(N)]}",
            Accepted,
        ),
        (
            "module M: {let x: int}",
            "%%private(let y = 1)\nmodule M = {%%private(let z = 1)\nlet x = y}",
            Accepted,
        ),
        ("module M: {}", "module M = {let x = 1}", Accepted),
    ] {
        let answer = match expected {
            Accepted => Ok(()),
            Refused | NoInterface => Err(Stop::Error),
        };
        let found = verdict(interface, implementation);
        if found != (expected, Some(Ok(answer))) {
            wrong.push(format!(
                "{interface}\n / {implementation}\n  {found:?}, not {expected:?}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// An alias is compared as the module it leads to, with that module's types, and is what the
/// interface wants when it wants an alias of the same module. A structure inside of a module
/// is an alias of itself, one of the unit is not.
#[test]
fn aliases_are_included_as_ocaml_includes_them() {
    let mut wrong = Vec::new();
    for (interface, implementation, expected) in [
        (
            "module M: {type t = A | B(int)\nlet x: int\nlet y: t}\nmodule N = M",
            "module M = {type t = A | B(int)\nlet x = 1\nlet y = A}\nmodule N = M",
            Accepted,
        ),
        (
            "module M: {type t = A | B(int)\nlet x: int\nlet y: t}\nmodule N = M",
            "module M = {type t = A | B(int)\nlet x = 1\nlet y = A}\nmodule O = M\nmodule N = O",
            Accepted,
        ),
        (
            "module M: {}\nmodule P: {}\nmodule N = M",
            "module M = {}\nmodule P = {}\nmodule N = P",
            Refused,
        ),
        (
            "module M: {type t = A | B(int)\nlet x: int\nlet y: t}\nmodule N = M",
            "module M = {type t = A | B(int)\nlet x = 1\nlet y = A}\nmodule N = {type t = A | B(int)\nlet x = 1\nlet y = A}",
            Refused,
        ),
        (
            "module N: {type t\nlet y: t}",
            "module M = {type t = A | B(int)\nlet x = 1\nlet y = A}\nmodule N = M",
            Accepted,
        ),
        (
            "module N: {type t = A | B(int)\nlet y: t}",
            "module M = {type t = A | B(int)\nlet x = 1\nlet y = A}\nmodule N = M",
            Accepted,
        ),
        (
            "module N: {type t = A | B(string)}",
            "module M = {type t = A | B(int)\nlet x = 1\nlet y = A}\nmodule N = M",
            Refused,
        ),
        (
            "module M: {type t = A | B(int)\nlet x: int\nlet y: t}\nmodule N: {type t = M.t = A | B(int)}",
            "module M = {type t = A | B(int)\nlet x = 1\nlet y = A}\nmodule N = M",
            Accepted,
        ),
        (
            "module M: {type t = A | B(int)\nlet x: int\nlet y: t}\nmodule N: {type t = M.t}",
            "module M = {type t = A | B(int)\nlet x = 1\nlet y = A}\nmodule N = M",
            Accepted,
        ),
        (
            "module M: {type t = A | B(int)\nlet x: int\nlet y: t}\nmodule N: {type t}\nlet z: N.t",
            "module M = {type t = A | B(int)\nlet x = 1\nlet y = A}\nmodule N = M\nlet z = M.A",
            Accepted,
        ),
        (
            "module M: {type t = A | B(int)\nlet x: int\nlet y: t}\nmodule N: {type t}\nlet z: M.t",
            "module M = {type t = A | B(int)\nlet x = 1\nlet y = A}\nmodule N = M\nlet z = N.A",
            Accepted,
        ),
        (
            "module N: {let x: string}",
            "module M = {type t = A | B(int)\nlet x = 1\nlet y = A}\nmodule N = M",
            Refused,
        ),
        (
            "module N: {let q: int}",
            "module M = {type t = A | B(int)\nlet x = 1\nlet y = A}\nmodule N = M",
            Refused,
        ),
        (
            "module M: {type t = A | B(int)\nlet x: int\nlet y: t}\nmodule N: {let y: M.t}",
            "module M = {type t = A | B(int)\nlet x = 1\nlet y = A}\nmodule N = M",
            Accepted,
        ),
        (
            "module N: {module I: {let i: int}}",
            "module M = {module I = {let h = 0\nlet i = 1}}\nmodule N = M",
            Accepted,
        ),
        (
            "module N: {module J: {let i: int}}",
            "module M = {module I = {let i = 1}\nmodule J = I}\nmodule N = M",
            Accepted,
        ),
        (
            "module N: {exception E(int)}",
            "module M = {exception E(int)}\nmodule N = M",
            Accepted,
        ),
        (
            "module N: {let f: int => int}",
            "module M = {external f: int => int = \"f\"}\nmodule N = M",
            Accepted,
        ),
        (
            "module N: {external f: int => int = \"f\"}",
            "module M = {external f: int => int = \"f\"}\nmodule N = M",
            Accepted,
        ),
        (
            "type cell<'a> = {mutable contents: 'a}\ntype opt<'a> = N0 | S0('a)\nmodule N: {let r: cell<opt<int>>}\nmodule O: {let r: cell<opt<string>>}",
            "type cell<'a> = {mutable contents: 'a}\ntype opt<'a> = N0 | S0('a)\nmodule M = {let r = {contents: N0}}\nmodule N = M\nmodule O = M",
            Refused,
        ),
        (
            "type cell<'a> = {mutable contents: 'a}\ntype opt<'a> = N0 | S0('a)\nmodule N: {let r: cell<opt<int>>}",
            "type cell<'a> = {mutable contents: 'a}\ntype opt<'a> = N0 | S0('a)\nmodule M = {let r = {contents: N0}}\nmodule N = M",
            Accepted,
        ),
        (
            "module M: {}\nmodule N = M",
            "module N = {}\nmodule M = N",
            Refused,
        ),
        (
            "module O: {module M: {}\nmodule N = M}",
            "module O = {module N = {}\nmodule M = N}",
            Accepted,
        ),
        (
            "module M: {module I: {}}\nmodule N: {module I = M.I}",
            "module M = {module I = {}}\nmodule N = M",
            Accepted,
        ),
        (
            "module M: {module I: {}\nmodule K: {}}\nmodule N: {module I = M.K}",
            "module M = {module I = {}\nmodule K = {}}\nmodule N = M",
            Refused,
        ),
        (
            "module M: {module I: {}}\nmodule N = M\nmodule O = N.I",
            "module M = {module I = {}}\nmodule N = M\nmodule O = M.I",
            Accepted,
        ),
        (
            "module M: {module I: {}\nmodule K: {}}\nmodule N = M\nmodule O = N.K",
            "module M = {module I = {}\nmodule K = {}}\nmodule N = M\nmodule O = M.I",
            Refused,
        ),
        (
            "module M: {type t}\nmodule N = M\nlet y: N.t",
            "module M = {type t = A}\nmodule N = M\nlet y = M.A",
            Accepted,
        ),
        (
            "module M: {type t\ntype u}\nmodule N = M\nlet y: N.t",
            "module M = {type t = A\ntype u = B}\nmodule N = M\nlet y = M.B",
            Refused,
        ),
        (
            "module M: {module I: {type t}}\nmodule N = M\nlet y: N.I.t",
            "module M = {module I = {type t = A}}\nmodule N = M\nlet y = N.I.A",
            Accepted,
        ),
        (
            "type cell<'a> = {mutable contents: 'a}\ntype opt<'a> = N0 | S0('a)\nmodule M: {type t = A}\nmodule N = M\nlet r: cell<opt<N.t>>",
            "type cell<'a> = {mutable contents: 'a}\ntype opt<'a> = N0 | S0('a)\nlet r = {contents: N0}\nmodule M = {type t = A}\nmodule N = M",
            Refused,
        ),
        (
            "type cell<'a> = {mutable contents: 'a}\ntype opt<'a> = N0 | S0('a)\nmodule M: {type t = A}\nmodule N = M\nlet r: cell<opt<N.t>>",
            "type cell<'a> = {mutable contents: 'a}\ntype opt<'a> = N0 | S0('a)\nmodule M = {type t = A}\nlet r = {contents: N0}\nmodule N = M",
            Accepted,
        ),
        (
            "type cell<'a> = {mutable contents: 'a}\ntype opt<'a> = N0 | S0('a)\nmodule N: {type t = A}\nlet r: cell<opt<N.t>>",
            "type cell<'a> = {mutable contents: 'a}\ntype opt<'a> = N0 | S0('a)\nlet r = {contents: N0}\nmodule M = {type t = A}\nmodule N = M",
            Refused,
        ),
        (
            "type cell<'a> = {mutable contents: 'a}\ntype opt<'a> = N0 | S0('a)\nmodule N: {type t = A}\nlet r: cell<opt<N.t>>",
            "type cell<'a> = {mutable contents: 'a}\ntype opt<'a> = N0 | S0('a)\nmodule M = {type t = A}\nlet r = {contents: N0}\nmodule N = M",
            Accepted,
        ),
        (
            "module N: {type t}\nmodule O: {type t}\nlet y: N.t",
            "module M = {type t = A}\nmodule N = M\nmodule O = M\nlet y = O.A",
            Accepted,
        ),
        (
            "module M: {module I: {type t}\nmodule J = I\nlet y: J.t}",
            "module M = {module I = {type t = A}\nmodule J = I\nlet y = I.A}",
            Accepted,
        ),
        (
            "module A: {}\nmodule M: {module J = A}",
            "module A = {}\nmodule M = {module J = A}",
            Accepted,
        ),
        (
            "module A: {}\nmodule B: {}\nmodule M: {module J = B}",
            "module A = {}\nmodule B = {}\nmodule M = {module J = A}",
            Refused,
        ),
        (
            "module M: {type t = [#a | #b]\nlet v: t}\nmodule N = M\nlet w: N.t",
            "module M = {type t = [#a | #b]\nlet v: t = #a}\nmodule N = M\nlet w = N.v",
            Accepted,
        ),
        (
            "module M: {type t<'a>}\nmodule N = M\nlet w: N.t<int>",
            "module M = {type t<'a> = array<'a>}\nmodule N = M\nlet w = [1]",
            Accepted,
        ),
        (
            "module M: {type t = private int}\nmodule N = M\nlet w: N.t",
            "module M = {type t = int}\nmodule N = M\nlet w = 1",
            Accepted,
        ),
        (
            "module N: {let p: int\nlet q: int}",
            "module M = {let x = 1}\nmodule N = M",
            Refused,
        ),
        (
            "module N: {let x: int}\nlet y: int",
            "module M = {let x = 1}\nmodule N = M\nlet y = \"a\"",
            Refused,
        ),
    ] {
        let answer = match expected {
            Accepted => Ok(()),
            Refused | NoInterface => Err(Stop::Error),
        };
        let found = verdict(interface, implementation);
        if found != (expected, Some(Ok(answer))) {
            wrong.push(format!(
                "{interface}\n / {implementation}\n  {found:?}, not {expected:?}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The same of a module of another unit.
#[test]
fn an_alias_of_another_unit_is_included() {
    let mut wrong = Vec::new();
    for (interface, implementation, expected) in [
        ("module N: {let x: int}", "module N = Dep", Accepted),
        ("module N = Dep", "module N = Dep", Accepted),
        ("module N = Dep", "module N = Far", Refused),
        (
            "module N: {type t<'a>}\nlet z: N.t<int>",
            "module N = Dep\nlet z = Dep.make(1)",
            Accepted,
        ),
        (
            "module N = Dep\nlet y: int",
            "module N = Dep\nlet y = \"a\"",
            Refused,
        ),
        ("module N = Dep", "module N = {}", Refused),
        ("module N = Dep", "module O = Dep\nmodule N = O", Accepted),
        (
            "module N = Dep\nlet y: N.t<int>",
            "module N = Dep\nlet y = Dep.make(1)",
            Accepted,
        ),
    ] {
        let answer = match expected {
            Accepted => Ok(()),
            Refused | NoInterface => Err(Stop::Error),
        };
        let library = Library::new(&[
            ("Dep", "type t<'a> = T('a)\nlet make = x => T(x)\nlet x = 1"),
            ("Far", "let x = 1"),
        ]);
        let found = verdict_in(library, interface, implementation);
        if found != (expected, Some(Ok(answer))) {
            wrong.push(format!(
                "{interface}\n / {implementation}\n  {found:?}, not {expected:?}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Another unit whose module a unit has under a name.
const DEP: &str = r#"type t = A | B(int)
type r = {a: int, mutable b: string}
type abs
type p<'a> = array<'a>
type pv = private int
let x = 1
let mk = (): t => A
let id = x => x
external f: int => int = "f"
exception E(int)
@deprecated("old") let old = 1
module I = {type i = J
let j = J
let k = 2}
module L = I
external mkabs: unit => abs = "mkabs"
let last = "z"
type rw = private [> #a]
type ro = private {.."a": int}
type im = int
module F = {exception G(im)
let x = "f"
type t = K}
exception Two(int, string)
type dc = @deprecated("no") DA | DB
@unboxed type ub = U(string)
type imm = private {im: int}"#;

/// An alias of another unit's module is wanted item by item: what is compared is what that
/// unit has, whose types are its own (`Mtype.strengthen`).
#[test]
fn a_module_of_another_unit_is_included_item_by_item() {
    let mut wrong = Vec::new();
    for (interface, implementation, expected) in [
        ("module N: {let x: int}", "module N = Dep", Accepted),
        ("module N: {let x: string}", "module N = Dep", Refused),
        ("module N: {let q: int}", "module N = Dep", Refused),
        (
            "module N: {let last: string\nlet x: int}",
            "module N = Dep",
            Accepted,
        ),
        ("module N: {let id: 'a => 'a}", "module N = Dep", Accepted),
        ("module N: {let id: int => int}", "module N = Dep", Accepted),
        (
            "module N: {type t = A | B(int)\nlet mk: unit => t}",
            "module N = Dep",
            Accepted,
        ),
        (
            "module N: {type t = A | B(string)}",
            "module N = Dep",
            Refused,
        ),
        (
            "module N: {type t = Dep.t = A | B(int)}",
            "module N = Dep",
            Accepted,
        ),
        (
            "module N: {type t\nlet mk: unit => t}\nlet z: N.t",
            "module N = Dep\nlet z = Dep.A",
            Accepted,
        ),
        (
            "module N: {type t = Dep.t}\nlet z: Dep.t",
            "module N = Dep\nlet z = N.A",
            Accepted,
        ),
        ("module N: {type t = Dep.r}", "module N = Dep", Refused),
        (
            "module N: {type r = {a: int, mutable b: string}}",
            "module N = Dep",
            Accepted,
        ),
        (
            "module N: {type r = {a: int, b: string}}",
            "module N = Dep",
            Refused,
        ),
        (
            "module N: {type abs\nlet mkabs: unit => abs}",
            "module N = Dep",
            Accepted,
        ),
        (
            "module N: {type p<'a> = array<'a>}",
            "module N = Dep",
            Accepted,
        ),
        ("module N: {type p<+'a>}", "module N = Dep", Refused),
        (
            "module N: {type p<'a> = option<'a>}",
            "module N = Dep",
            Refused,
        ),
        (
            "module N: {type pv = private int}",
            "module N = Dep",
            Accepted,
        ),
        ("module N: {type pv = int}", "module N = Dep", Refused),
        ("module N: {type pv}", "module N = Dep", Accepted),
        (
            "module N: {external f: int => int = \"f\"}",
            "module N = Dep",
            Accepted,
        ),
        (
            "module N: {external f: int => int = \"g\"}",
            "module N = Dep",
            Refused,
        ),
        ("module N: {let f: int => int}", "module N = Dep", Accepted),
        (
            "module N: {external x: int = \"x\"}",
            "module N = Dep",
            Refused,
        ),
        ("module N: {exception E(int)}", "module N = Dep", Accepted),
        ("module N: {exception E(string)}", "module N = Dep", Refused),
        (
            "module N: {module I: {type i\nlet k: int}}",
            "module N = Dep",
            Accepted,
        ),
        (
            "module N: {module I: {let k: string}}",
            "module N = Dep",
            Refused,
        ),
        (
            "module N: {module L: {let k: int}}",
            "module N = Dep",
            Accepted,
        ),
        (
            "module N: {module I: {let k: int}\nmodule L = I}",
            "module N = Dep",
            Accepted,
        ),
        ("module N: {module I = Dep.I}", "module N = Dep", Accepted),
        ("module N: {module L = Dep.I}", "module N = Dep", Accepted),
        ("module N: {let k: int}", "module N = Dep.I", Accepted),
        (
            "module N: {let k: int}",
            "module O = Dep\nmodule N = O.L",
            Accepted,
        ),
        (
            "module M: {module N: {let x: int}}",
            "module M = {module N = Dep}",
            Accepted,
        ),
        (
            "module N: {module I: {type i\nlet j: i}\ntype t}\nlet z: N.I.i",
            "module N = Dep\nlet z = Dep.I.J",
            Accepted,
        ),
        (
            "module N: {type t}\nmodule P: {type t}\nlet z: P.t",
            "module N = Dep\nmodule P = Dep\nlet z = N.A",
            Accepted,
        ),
        (
            "type cell<'a> = {mutable c: 'a}\nmodule N: {type t}\nlet r: cell<option<N.t>>",
            "type cell<'a> = {mutable c: 'a}\nlet r = {c: None}\nmodule N = Dep",
            Accepted,
        ),
        (
            "module N: {type rw = private [> #a]}",
            "module N = Dep",
            Accepted,
        ),
        ("module N: {type rw = Dep.rw}", "module N = Dep", Accepted),
        (
            "module N: {type rw = private [> #a | #b]}",
            "module N = Dep",
            Refused,
        ),
        (
            "module N: {type rw = private [> ]}",
            "module N = Dep",
            Accepted,
        ),
        ("module N: {type rw}", "module N = Dep", Accepted),
        (
            "module N: {type ro = private {..\"a\": int}}",
            "module N = Dep",
            Accepted,
        ),
        (
            "module N: {type ro = private {..\"a\": string}}",
            "module N = Dep",
            Refused,
        ),
        ("module N: {type pv = Dep.pv}", "module N = Dep", Accepted),
        (
            "module N: {type imm = private {im: int}}",
            "module N = Dep",
            Accepted,
        ),
        (
            "module N: {type imm = {im: int}}",
            "module N = Dep",
            Refused,
        ),
        ("module N: {@immediate type im}", "module N = Dep", Accepted),
        ("module N: {@immediate type r}", "module N = Dep", Refused),
        (
            "module N: {@unboxed type ub = U(string)}",
            "module N = Dep",
            Accepted,
        ),
        ("module N: {type ub = U(string)}", "module N = Dep", Refused),
        ("module N: {type t = B(int) | A}", "module N = Dep", Refused),
        ("module N: {type t = A}", "module N = Dep", Refused),
        ("module N: {type t = {a: int}}", "module N = Dep", Refused),
        ("module N: {type t<'a>}", "module N = Dep", Refused),
        (
            "module N: {module F: {exception G(int)}}",
            "module N = Dep",
            Accepted,
        ),
        (
            "module N: {exception Two(int, string)}",
            "module N = Dep",
            Accepted,
        ),
        ("module N: {exception Two(int)}", "module N = Dep", Refused),
        ("module N: {exception Zwei}", "module N = Dep", Refused),
        (
            "module N: {type t\nmodule F: {type t = K\nlet x: string}\nlet x: int\nlet y: t}",
            "module N = Dep",
            Refused,
        ),
        (
            "module N: {type t\nmodule F: {type t = K\nlet x: string}\nlet x: int\nlet mk: unit => t}",
            "module N = Dep",
            Accepted,
        ),
        ("module N: {module Q: {}}", "module N = Dep", Refused),
        ("module N: {type dc = DA | DB}", "module N = Dep", Accepted),
        (
            "module N: {external mkabs: unit => Dep.abs = \"mkabs\"\nexternal f: int => int = \"f\"}",
            "module N = Dep",
            Accepted,
        ),
        (
            "module N: {external f: (int, int) => int = \"f\"}",
            "module N = Dep",
            Refused,
        ),
        (
            "module N: {module I: {let j: Dep.L.i\nlet k: int}\nexception E(int)\nlet last: string}",
            "module N = Dep",
            Accepted,
        ),
        (
            "module N: {let x: int}\nlet y: int",
            "module N = Dep\nlet y = N.x",
            Accepted,
        ),
        (
            "module N: {let x: int}\nlet y: string",
            "module N = Dep\nlet y = N.x",
            Refused,
        ),
        (
            "module N: {type t}\nmodule P = N",
            "module N = Dep\nmodule P = N",
            Accepted,
        ),
        (
            "module N: {type t\nlet mk: unit => t}\nmodule P = N\nlet z: P.t",
            "module N = Dep\nmodule P = N\nlet z = Dep.mk()",
            Accepted,
        ),
        (
            "module N: {type t\nlet mk: unit => Dep.t}\nlet z: Dep.t",
            "module N = Dep\nlet z = N.A",
            Accepted,
        ),
        ("module N: {let x: Dep.t}", "module N = Dep", Refused),
    ] {
        let answer = match expected {
            Accepted => Ok(()),
            Refused | NoInterface => Err(Stop::Error),
        };
        let found = verdict_in(Library::new(&[("Dep", DEP)]), interface, implementation);
        if found != (expected, Some(Ok(answer))) {
            wrong.push(format!(
                "{interface}\n / {implementation}\n  {found:?}, not {expected:?}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The interface of a unit with module types.
const TYPES: &str = "module type S = {type t\n\
let x: t}\n\
module type R = {let x: int}\n\
module type Abs\n\
module type Abs2\n\
module M: {module type N = {let y: int}\n\
type u = int\n\
let x: int}\n\
let x: int";

/// The interface of a unit with modules of named module types.
const NAMED: &str = "module type W = {module type I}\n\
module X: W\n\
module Y: W\n\
module type G = {module type I = {let a: int}}\n\
module Z: G";

/// The same of what is nested, stated or private; the unit is [`NAMED`].
#[test]
fn what_is_in_module_types_is_compared_both_ways() {
    let mut wrong = Vec::new();
    for (interface, implementation, expected) in [
        (
            "module type S = {type t}",
            "module type S = {@notUndefined type t}",
            Accepted,
        ),
        (
            "module type S = {@notUndefined type t}",
            "module type S = {type t}",
            Accepted,
        ),
        (
            "module type S = {@notUndefined type t}",
            "module type S = {@notUndefined type t}",
            Accepted,
        ),
        (
            "module type S = {type t = int}",
            "module type S = {@notUndefined type t = int}",
            Accepted,
        ),
        (
            "module type T = Dep.Z.I",
            "module type T = {let a: int}",
            Accepted,
        ),
        (
            "module type S = {module A = Dep.X}",
            "module type S = {module A: {}}",
            Refused,
        ),
        (
            "module N: {module type S = {type t = private int}}",
            "module M = {module type S = {type t = private int}}\nmodule N = M",
            Accepted,
        ),
        (
            "module type S = {type t = private int\nmodule N: {type t = private int}}",
            "module type S = {type t = private int\nmodule N: {type t = private int}}",
            Accepted,
        ),
        (
            "module type S = {module M: {let x: int\nlet y: int}}",
            "module type S = {module M: {let x: int}}",
            Refused,
        ),
        (
            "module type S = {module M: {let x: int}}",
            "module type S = {module M: {let x: int\nlet y: int}}",
            Refused,
        ),
        (
            "module type S = {module B: {}\nmodule A = B}",
            "module type S = {module B: {}\nmodule A = B}",
            Accepted,
        ),
        (
            "module type S = {module B: {}\nmodule A: {}}",
            "module type S = {module B: {}\nmodule A = B}",
            Refused,
        ),
        (
            "module type S = {module B: {}\nmodule A = B}",
            "module type S = {module B: {}\nmodule A: {}}",
            Refused,
        ),
        (
            "module type S = {module type N}",
            "module type S = {module type N = {}}",
            Refused,
        ),
        (
            "module type S = {module type N = {}}",
            "module type S = {module type N}",
            Refused,
        ),
        (
            "module type S = {module type N}",
            "module type S = {module type N}",
            Accepted,
        ),
        (
            "module type S = {module type N\nmodule type P = N}",
            "module type S = {module type N\nmodule type P = N}",
            Accepted,
        ),
        (
            "module type S = {module type N\nmodule type P = N}",
            "module type S = {module type N\nmodule type P}",
            Refused,
        ),
        (
            "module type S = {module type N\nmodule type P}",
            "module type S = {module type N\nmodule type P = N}",
            Refused,
        ),
        (
            "module type S = {type t = private {..\"a\": int}}",
            "module type S = {type t = private {..\"a\": int}}",
            Accepted,
        ),
        (
            "module type S = {type t = private [> #a | #b]}",
            "module type S = {type t = private [> #a]}",
            Refused,
        ),
        (
            "module type S = {type t = private [> #a]}",
            "module type S = {type t = private [> #a | #b]}",
            Refused,
        ),
        (
            "module type S = {@unboxed type t = A(int)}",
            "module type S = {@unboxed type t = A(int)}",
            Accepted,
        ),
        (
            "module type S = {type t = A | B(int)\nlet x: t}",
            "module type S = {type t = A | B(int)\nlet x: t}",
            Accepted,
        ),
        (
            "module type S = {type r = {a: int}\ntype q = r = {a: int}}",
            "module type S = {type r = {a: int}\ntype q = {a: int}}",
            Refused,
        ),
        (
            "module type S = {type r = {a: int}\ntype q = {a: int}}",
            "module type S = {type r = {a: int}\ntype q = r = {a: int}}",
            Refused,
        ),
        (
            "module type S = {module K: {module B: {}\nmodule A = B}}",
            "module type S = {module K: {module B: {}\nmodule A: {}}}",
            Refused,
        ),
        (
            "module type S = {module K: {module B: {}}\nmodule A = K.B}",
            "module type S = {module K: {module B: {}}\nmodule A = K.B}",
            Accepted,
        ),
        (
            "module type S = {module M: {type t}}",
            "module type S = {module M: {type t = int}}",
            Refused,
        ),
        (
            "module type S = {module M: {type t\nlet x: int}}",
            "module type S = {module M: {let x: int}}",
            Refused,
        ),
        (
            "module type S = {module M: {let x: int}}",
            "module type S = {module M: {type t\nlet x: int}}",
            Refused,
        ),
        (
            "module type S = {module M: {let f: int => int}}",
            "module type S = {module M: {let f: 'a => 'a}}",
            Refused,
        ),
        (
            "module type S = {module M: {type t = private int}\ntype u = private M.t}",
            "module type S = {module M: {type t = private int}\ntype u = private M.t}",
            Accepted,
        ),
        (
            "module type S = {module M: {let f: int => int}}",
            "module type S = {module M: {external f: int => int = \"f\"}}",
            Refused,
        ),
        (
            "module type S = {module M: {module B: {}}\nmodule A = M.B}",
            "module type S = {module M: {module B: {}}\nmodule A: {}}",
            Refused,
        ),
    ] {
        let answer = match expected {
            // A name of what is written out.
            _ if interface == "module type T = Dep.Z.I" => {
                Err(Stop::Declined(Declined::ModuleType))
            }
            Accepted => Ok(()),
            Refused | NoInterface => Err(Stop::Error),
        };
        let mut library = Library::new(&[]);
        library
            .add_interface("Dep", NAMED, &old_options())
            .expect("accepted");
        let found = verdict_in(library, interface, implementation);
        if found != (expected, Some(Ok(answer))) {
            wrong.push(format!(
                "{interface}\n / {implementation}\n  {found:?}, not {expected:?}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Names of one type or module type that lead to each other the other way round are equal;
/// reversed, a name says what the interface has for it. In a module of a module type a
/// private abbreviation is one of itself, and in the module type it is not.
#[test]
fn names_in_module_types_are_compared_by_where_they_lead() {
    let mut wrong = Vec::new();
    for (interface, implementation, expected) in [
        // Types that contain each other: a comparison ends because the rows of a turned one
        // are marked again (INHERITS).
        (
            "module type S = {type rec t<'a> = [#n(t<'a>) | #v('a)]\ntype u<'a> = t<'a>}",
            "module type S = {type rec u<'a> = [#n(u<'a>) | #v('a)]\ntype t<'a> = u<'a>}",
            Accepted,
        ),
        (
            "module type S = {type rec u<'a> = [#n(u<'a>) | #v('a)]\ntype t<'a> = u<'a>}",
            "module type S = {type rec t<'a> = [#n(t<'a>) | #v('a)]\ntype u<'a> = t<'a>}",
            Accepted,
        ),
        (
            "module type S = {type rec t<'a> = [#n(t<'a>) | #v('a)]\ntype u<'a> = [#n(t<'a>) | #v('a)]\nlet x: u<int>}",
            "module type S = {type rec u<'a> = [#n(u<'a>) | #v('a)]\ntype t<'a> = [#n(u<'a>) | #v('a)]\nlet x: t<int>}",
            Accepted,
        ),
        (
            "module type S = {type rec u<'a> = [#n(u<'a>) | #v('a)]\ntype t<'a> = [#n(u<'a>) | #v('a)]\nlet x: t<int>}",
            "module type S = {type rec t<'a> = [#n(t<'a>) | #v('a)]\ntype u<'a> = [#n(t<'a>) | #v('a)]\nlet x: u<int>}",
            Accepted,
        ),
        (
            "module type S = {type rec t<'a> = {\"n\": t<'a>}\ntype rec u<'a> = {\"n\": u<'a>}\nlet x: t<int>}",
            "module type S = {type rec t<'a> = {\"n\": u<'a>} and u<'a> = {\"n\": t<'a>}\nlet x: u<int>}",
            Accepted,
        ),
        (
            "module type S = {type rec t<'a> = {\"n\": u<'a>} and u<'a> = {\"n\": t<'a>}\nlet x: u<int>}",
            "module type S = {type rec t<'a> = {\"n\": t<'a>}\ntype rec u<'a> = {\"n\": u<'a>}\nlet x: t<int>}",
            Accepted,
        ),
        (
            "module type S = {type rec t<'a> = array<[#n(t<'a>)]>\ntype rec u<'a> = array<[#n(u<'a>)]>\nlet x: t<int>}",
            "module type S = {type rec t<'a> = array<[#n(u<'a>)]> and u<'a> = array<[#n(t<'a>)]>\nlet x: u<int>}",
            Accepted,
        ),
        (
            "module type S = {type rec t<'a> = array<[#n(u<'a>)]> and u<'a> = array<[#n(t<'a>)]>\nlet x: u<int>}",
            "module type S = {type rec t<'a> = array<[#n(t<'a>)]>\ntype rec u<'a> = array<[#n(u<'a>)]>\nlet x: t<int>}",
            Accepted,
        ),
        (
            "module type S = {type x\ntype t = private x}",
            "module type S = {type x\n@instanceOf(\"Date\") type t = private x}",
            Refused,
        ),
        (
            "module type S = {type x\n@instanceOf(\"Date\") type t = private x}",
            "module type S = {type x\ntype t = private x}",
            Refused,
        ),
        (
            "module type S = {module I: {type x\ntype t = private x}}",
            "module type S = {module I: {type x\n@instanceOf(\"Date\") type t = private x}}",
            Refused,
        ),
        (
            "module type S = {module I: {type x\n@instanceOf(\"Date\") type t = private x}}",
            "module type S = {module I: {type x\ntype t = private x}}",
            Refused,
        ),
        (
            "module type S = {type x\ntype t = private x}",
            "module type S = {type x\n@typeOf(\"string\") type t = private x}",
            Refused,
        ),
        (
            "module type S = {type x\n@typeOf(\"string\") type t = private x}",
            "module type S = {type x\ntype t = private x}",
            Refused,
        ),
        (
            "module type S = {module I: {type x\ntype t = private x}}",
            "module type S = {module I: {type x\n@typeOf(\"string\") type t = private x}}",
            Refused,
        ),
        (
            "module type S = {module I: {type x\n@typeOf(\"string\") type t = private x}}",
            "module type S = {module I: {type x\ntype t = private x}}",
            Refused,
        ),
        (
            "module type S = {type x\ntype t = private x}",
            "module type S = {type x\n@notUndefined type t = private x}",
            Accepted,
        ),
        (
            "module type S = {type x\n@notUndefined type t = private x}",
            "module type S = {type x\ntype t = private x}",
            Accepted,
        ),
        (
            "module type S = {module I: {type x\ntype t = private x}}",
            "module type S = {module I: {type x\n@notUndefined type t = private x}}",
            Accepted,
        ),
        (
            "module type S = {module I: {type x\n@notUndefined type t = private x}}",
            "module type S = {module I: {type x\ntype t = private x}}",
            Accepted,
        ),
        (
            "module type S = {module type T = {@deprecated(\"d\") let x: int\ntype u\ntype t = u\nlet y: t}}",
            "module type S = {module type T = {let x: int\ntype t\ntype u = t\nlet y: u}}",
            Accepted,
        ),
        (
            "module type S = {module type T = {let x: int\ntype u\ntype t = u\nlet y: t}}",
            "module type S = {module type T = {@deprecated(\"d\") let x: int\ntype t\ntype u = t\nlet y: u}}",
            Accepted,
        ),
        (
            "module type S = {module type T = {@deprecated(\"d\") let x: int\ntype u<'a>\ntype t<'a> = u<'a>\nlet y: t<int>}}",
            "module type S = {module type T = {let x: int\ntype t<'a>\ntype u<'a> = t<'a>\nlet y: u<int>}}",
            Accepted,
        ),
        (
            "module type S = {module type T = {let x: int\ntype u<'a>\ntype t<'a> = u<'a>\nlet y: t<int>}}",
            "module type S = {module type T = {@deprecated(\"d\") let x: int\ntype t<'a>\ntype u<'a> = t<'a>\nlet y: u<int>}}",
            Accepted,
        ),
        (
            "module type S = {module type T = {@deprecated(\"d\") let x: int\nmodule I: {type u = private [> #a]\ntype t = u\nlet y: t}}}",
            "module type S = {module type T = {let x: int\nmodule I: {type t = private [> #a]\ntype u = t\nlet y: u}}}",
            Accepted,
        ),
        (
            "module type S = {module type T = {let x: int\nmodule I: {type u = private [> #a]\ntype t = u\nlet y: t}}}",
            "module type S = {module type T = {@deprecated(\"d\") let x: int\nmodule I: {type t = private [> #a]\ntype u = t\nlet y: u}}}",
            Accepted,
        ),
        (
            "module type S = {module type T = {@deprecated(\"d\") let x: int\ntype t = private [> #a]\nlet y: t}}",
            "module type S = {module type T = {let x: int\ntype t = private [> #a]\nlet y: t}}",
            Accepted,
        ),
        (
            "module type S = {module type T = {let x: int\ntype t = private [> #a]\nlet y: t}}",
            "module type S = {module type T = {@deprecated(\"d\") let x: int\ntype t = private [> #a]\nlet y: t}}",
            Accepted,
        ),
        (
            "module type S = {module type T = {@deprecated(\"d\") let x: int\ntype u\ntype t = u\nlet y: t}}",
            "module type S = {module type T = {let x: int\ntype t = int\ntype u = t\nlet y: u}}",
            Refused,
        ),
        (
            "module type S = {module type T = {let x: int\ntype u\ntype t = u\nlet y: t}}",
            "module type S = {module type T = {@deprecated(\"d\") let x: int\ntype t = int\ntype u = t\nlet y: u}}",
            Refused,
        ),
        (
            "module type S = {type t = private [> #a]}",
            "module type S = {type t = [#a]}",
            Refused,
        ),
        (
            "module type S = {type t = private [> #a]}",
            "module type S = {type t = [#a | #b]}",
            Refused,
        ),
        (
            "module type S = {module I: {type t = private [> #a]}}",
            "module type S = {module I: {type t = [#a]}}",
            Refused,
        ),
        (
            "module type S = {module I: {type t = private [> #a]}}",
            "module type S = {module I: {type t = [#a | #b]}}",
            Refused,
        ),
        (
            "module O: {type o = private [> #a]}\nmodule type S = {type t = private [> #a]}",
            "module O = {type o = private [> #a]}\nmodule type S = {type t = O.o}",
            Refused,
        ),
        (
            "module O: {type o = private [> #a]}\nmodule type S = {type t = O.o}",
            "module O = {type o = private [> #a]}\nmodule type S = {type t = private [> #a]}",
            Refused,
        ),
        (
            "module O: {type o = private [> #a]}\nmodule type S = {type t = O.o}",
            "module O = {type o = private [> #a]}\nmodule type S = {type t = O.o}",
            Accepted,
        ),
        (
            "module type S = {type t<'a> = private [> #a('a)]\ntype u<'a> = t<'a>}",
            "module type S = {type u<'a> = private [> #a('a)]\ntype t<'a> = u<'a>}",
            Refused,
        ),
        (
            "module type S = {type t = private {..\"a\": int}\ntype u = private {..\"a\": int}}",
            "module type S = {type t = private {..\"a\": int}\ntype u = t}",
            Refused,
        ),
        (
            "module type S = {type t = private {..\"a\": int}\ntype u = t}",
            "module type S = {type u = private {..\"a\": int}\ntype t = u}",
            Refused,
        ),
        (
            "module O: {type o = private [> #a]}\nmodule type S = {module I: {type t = private [> #a]}}",
            "module O = {type o = private [> #a]}\nmodule type S = {module I: {type t = O.o}}",
            Refused,
        ),
        (
            "module O: {type o = private [> #a]}\nmodule type S = {module I: {type t = O.o}}",
            "module O = {type o = private [> #a]}\nmodule type S = {module I: {type t = private [> #a]}}",
            Refused,
        ),
        (
            "module O: {type o = private [> #a]}\nmodule type S = {module I: {type t = O.o}}",
            "module O = {type o = private [> #a]}\nmodule type S = {module I: {type t = O.o}}",
            Accepted,
        ),
        (
            "module type S = {module I: {type t<'a> = private [> #a('a)]\ntype u<'a> = t<'a>}}",
            "module type S = {module I: {type u<'a> = private [> #a('a)]\ntype t<'a> = u<'a>}}",
            Accepted,
        ),
        (
            "module type S = {module I: {type t = private {..\"a\": int}\ntype u = private {..\"a\": int}}}",
            "module type S = {module I: {type t = private {..\"a\": int}\ntype u = t}}",
            Refused,
        ),
        (
            "module type S = {module I: {type t = private {..\"a\": int}\ntype u = t}}",
            "module type S = {module I: {type u = private {..\"a\": int}\ntype t = u}}",
            Accepted,
        ),
        (
            "module type S = {type t}",
            "module type S = {@typeOf(\"string\") type t}",
            Refused,
        ),
        (
            "module type S = {@typeOf(\"string\") type t}",
            "module type S = {type t}",
            Refused,
        ),
        (
            "module type S = {module I: {type t}}",
            "module type S = {module I: {@typeOf(\"string\") type t}}",
            Refused,
        ),
        (
            "module type S = {module I: {@typeOf(\"string\") type t}}",
            "module type S = {module I: {type t}}",
            Refused,
        ),
        (
            "module type S = {type t = private string}",
            "module type S = {@typeOf(\"string\") type t = private string}",
            Accepted,
        ),
        (
            "module type S = {@typeOf(\"string\") type t = private string}",
            "module type S = {type t = private string}",
            Accepted,
        ),
        (
            "module type S = {module I: {type t = private string}}",
            "module type S = {module I: {@typeOf(\"string\") type t = private string}}",
            Accepted,
        ),
        (
            "module type S = {module I: {@typeOf(\"string\") type t = private string}}",
            "module type S = {module I: {type t = private string}}",
            Accepted,
        ),
        (
            "module type S = {type t}",
            "module type S = {@instanceOf(\"Date\") type t}",
            Refused,
        ),
        (
            "module type S = {@instanceOf(\"Date\") type t}",
            "module type S = {type t}",
            Refused,
        ),
        (
            "module type S = {module I: {type t}}",
            "module type S = {module I: {@instanceOf(\"Date\") type t}}",
            Refused,
        ),
        (
            "module type S = {module I: {@instanceOf(\"Date\") type t}}",
            "module type S = {module I: {type t}}",
            Refused,
        ),
        (
            "module type O\nmodule type S = {module type U = O}",
            "module type O = {let x: int}\nmodule type S = {module type U = O}",
            Accepted,
        ),
        (
            "module type O\nmodule type S = {module I: {module type U = O\nmodule type V = U}}",
            "module type O = {let x: int}\nmodule type S = {module I: {module type U = O\nmodule type V = O}}",
            Accepted,
        ),
        (
            "module type O\nmodule type S = {module type U}",
            "module type O = {let x: int}\nmodule type S = {module type U = O}",
            Refused,
        ),
        (
            "module type S = {type t<'a> = 'a constraint 'a = array<int>\ntype u<'a> = t<'a> constraint 'a = array<int>}",
            "module type S = {type u<'a> = 'a constraint 'a = array<int>\ntype t<'a> = u<'a> constraint 'a = array<int>}",
            Accepted,
        ),
        (
            "module type S = {module type U\nmodule type T = U}",
            "module type S = {module type T = {}\nmodule type U = T}",
            Refused,
        ),
        (
            "module type S = {module I: {module type U\nmodule type T = U}}",
            "module type S = {module I: {module type T = {}\nmodule type U = T}}",
            Refused,
        ),
        (
            "module type S = {module I: {type u = private int\ntype t = u}}",
            "module type S = {module I: {type t = private int\ntype u = t}}",
            Accepted,
        ),
        (
            "module type S = {type u = private int\ntype t = u}",
            "module type S = {type t = private int\ntype u = t}",
            Refused,
        ),
        (
            "module I: {type u = private int\ntype t = u}",
            "module I = {type t = private int\ntype u = t}",
            Accepted,
        ),
        (
            "module type S = {module I: {type u\ntype t = u}}",
            "module type S = {module I: {type t\ntype u = t}}",
            Accepted,
        ),
        (
            "module type S = {type u\ntype t = u}",
            "module type S = {type t\ntype u = t}",
            Accepted,
        ),
        (
            "module I: {type u\ntype t = u}",
            "module I = {type t\ntype u = t}",
            Accepted,
        ),
        (
            "module type S = {module I: {type u<'a>\ntype t<'a> = u<'a>}}",
            "module type S = {module I: {type t<'a>\ntype u<'a> = t<'a>}}",
            Accepted,
        ),
        (
            "module type S = {type u<'a>\ntype t<'a> = u<'a>}",
            "module type S = {type t<'a>\ntype u<'a> = t<'a>}",
            Accepted,
        ),
        (
            "module I: {type u<'a>\ntype t<'a> = u<'a>}",
            "module I = {type t<'a>\ntype u<'a> = t<'a>}",
            Accepted,
        ),
        (
            "module type S = {module I: {type u = private [> #a]\ntype t = u}}",
            "module type S = {module I: {type t = private [> #a]\ntype u = t}}",
            Accepted,
        ),
        (
            "module type S = {type u = private [> #a]\ntype t = u}",
            "module type S = {type t = private [> #a]\ntype u = t}",
            Refused,
        ),
        (
            "module I: {type u = private [> #a]\ntype t = u}",
            "module I = {type t = private [> #a]\ntype u = t}",
            Accepted,
        ),
        (
            "module type S = {module I: {type u = A | B\ntype t = u}}",
            "module type S = {module I: {type t = A | B\ntype u = t}}",
            Refused,
        ),
        (
            "module type S = {type u = A | B\ntype t = u}",
            "module type S = {type t = A | B\ntype u = t}",
            Refused,
        ),
        (
            "module I: {type u = A | B\ntype t = u}",
            "module I = {type t = A | B\ntype u = t}",
            Refused,
        ),
        (
            "module type S = {module I: {type u = A | B\ntype t = u = A | B}}",
            "module type S = {module I: {type t = A | B\ntype u = t = A | B}}",
            Accepted,
        ),
        (
            "module type S = {type u = A | B\ntype t = u = A | B}",
            "module type S = {type t = A | B\ntype u = t = A | B}",
            Accepted,
        ),
        (
            "module I: {type u = A | B\ntype t = u = A | B}",
            "module I = {type t = A | B\ntype u = t = A | B}",
            Accepted,
        ),
        (
            "module type S = {module I: {type u = {a: int}\ntype t = u = {a: int}}}",
            "module type S = {module I: {type t = {a: int}\ntype u = t = {a: int}}}",
            Accepted,
        ),
        (
            "module type S = {type u = {a: int}\ntype t = u = {a: int}}",
            "module type S = {type t = {a: int}\ntype u = t = {a: int}}",
            Accepted,
        ),
        (
            "module I: {type u = {a: int}\ntype t = u = {a: int}}",
            "module I = {type t = {a: int}\ntype u = t = {a: int}}",
            Accepted,
        ),
        (
            "module type S = {module I: {type u\ntype t = u\nlet v: u}}",
            "module type S = {module I: {type t\ntype u = t\nlet v: t}}",
            Accepted,
        ),
        (
            "module type S = {type u\ntype t = u\nlet v: u}",
            "module type S = {type t\ntype u = t\nlet v: t}",
            Accepted,
        ),
        (
            "module I: {module type S = {module J: {type u\ntype t = u\nlet v: u}}}",
            "module I = {module type S = {module J: {type t\ntype u = t\nlet v: t}}}",
            Accepted,
        ),
        (
            "module type S = {module I: {type u\ntype t = private u}}",
            "module type S = {module I: {type t\ntype u = private t}}",
            Refused,
        ),
        (
            "module type S = {type u\ntype t = private u}",
            "module type S = {type t\ntype u = private t}",
            Refused,
        ),
        (
            "module I: {type u\ntype t = private u}",
            "module I = {type t\ntype u = private t}",
            Refused,
        ),
        (
            "module type S = {module I: {type u = private int\ntype t = private u}}",
            "module type S = {module I: {type t = private int\ntype u = private t}}",
            Refused,
        ),
        (
            "module type S = {type u = private int\ntype t = private u}",
            "module type S = {type t = private int\ntype u = private t}",
            Refused,
        ),
        (
            "module I: {type u = private int\ntype t = private u}",
            "module I = {type t = private int\ntype u = private t}",
            Refused,
        ),
        (
            "module type S = {module I: {type u\ntype t}}",
            "module type S = {module I: {type t\ntype u = t}}",
            Refused,
        ),
        (
            "module type S = {type u\ntype t}",
            "module type S = {type t\ntype u = t}",
            Refused,
        ),
        (
            "module I: {type u\ntype t}",
            "module I = {type t\ntype u = t}",
            Accepted,
        ),
        (
            "module type S = {module I: {type u\ntype t = u}}",
            "module type S = {module I: {type t\ntype u}}",
            Refused,
        ),
        (
            "module type S = {type u\ntype t = u}",
            "module type S = {type t\ntype u}",
            Refused,
        ),
        (
            "module I: {type u\ntype t = u}",
            "module I = {type t\ntype u}",
            Refused,
        ),
        (
            "module type S = {module I: {type u = private int\ntype t = u}}",
            "module type S = {module I: {type t = private int\ntype u = private int}}",
            Refused,
        ),
        (
            "module type S = {type u = private int\ntype t = u}",
            "module type S = {type t = private int\ntype u = private int}",
            Refused,
        ),
        (
            "module I: {type u = private int\ntype t = u}",
            "module I = {type t = private int\ntype u = private int}",
            Refused,
        ),
        (
            "module type S = {type u\ntype w = u}",
            "module type S = {type w = int\ntype u = w}",
            Refused,
        ),
        (
            "module type S = {type u\ntype t = u\ntype v = t}",
            "module type S = {type v\ntype t = v\ntype u = v}",
            Accepted,
        ),
        (
            "module type S = {type u\ntype t = u\nlet x: t}",
            "module type S = {type t\ntype u = t\nlet x: u}",
            Accepted,
        ),
        (
            "module type S = {type u<'a>\ntype w<'a> = u<'a>}",
            "module type S = {type w<'a> = 'a\ntype u<'a> = w<'a>}",
            Refused,
        ),
        (
            "module type S = {module I: {type u\ntype w = u}}",
            "module type S = {module I: {type w = int\ntype u = w}}",
            Refused,
        ),
        (
            "module type S = {module I: {type u\ntype t = u\ntype v = t}}",
            "module type S = {module I: {type v\ntype t = v\ntype u = v}}",
            Accepted,
        ),
        (
            "module type S = {module I: {type u\ntype t = u\nlet x: t}}",
            "module type S = {module I: {type t\ntype u = t\nlet x: u}}",
            Accepted,
        ),
        (
            "module type S = {module I: {type u<'a>\ntype w<'a> = u<'a>}}",
            "module type S = {module I: {type w<'a> = 'a\ntype u<'a> = w<'a>}}",
            Refused,
        ),
        (
            "module type O = {let x: int}\nmodule type S = {module type U\nmodule type T = U}",
            "module type O = {let x: int}\nmodule type S = {module type T\nmodule type U = T}",
            Accepted,
        ),
        (
            "module type O = {let x: int}\nmodule type S = {module I: {module type U\nmodule type T = U}}",
            "module type O = {let x: int}\nmodule type S = {module I: {module type T\nmodule type U = T}}",
            Accepted,
        ),
        (
            "module type O = {let x: int}\nmodule type S = {module type U\nmodule type T}",
            "module type O = {let x: int}\nmodule type S = {module type T\nmodule type U = T}",
            Refused,
        ),
        (
            "module type O = {let x: int}\nmodule type S = {module I: {module type U\nmodule type T}}",
            "module type O = {let x: int}\nmodule type S = {module I: {module type T\nmodule type U = T}}",
            Refused,
        ),
        (
            "module type O = {let x: int}\nmodule type S = {module type U\nmodule type W = U}",
            "module type O = {let x: int}\nmodule type S = {module type W = O\nmodule type U = W}",
            Refused,
        ),
        (
            "module type O = {let x: int}\nmodule type S = {module I: {module type U\nmodule type W = U}}",
            "module type O = {let x: int}\nmodule type S = {module I: {module type W = O\nmodule type U = W}}",
            Refused,
        ),
        (
            "module type O = {let x: int}\nmodule type S = {module type U\nmodule type T = U\nmodule type V = T}",
            "module type O = {let x: int}\nmodule type S = {module type V\nmodule type T = V\nmodule type U = V}",
            Accepted,
        ),
        (
            "module type O = {let x: int}\nmodule type S = {module I: {module type U\nmodule type T = U\nmodule type V = T}}",
            "module type O = {let x: int}\nmodule type S = {module I: {module type V\nmodule type T = V\nmodule type U = V}}",
            Accepted,
        ),
        (
            "module type O = {let x: int}\nmodule type S = {module type U = {}\nmodule type T = U}",
            "module type O = {let x: int}\nmodule type S = {module type T = {}\nmodule type U = T}",
            Accepted,
        ),
        (
            "module type O = {let x: int}\nmodule type S = {module I: {module type U = {}\nmodule type T = U}}",
            "module type O = {let x: int}\nmodule type S = {module I: {module type T = {}\nmodule type U = T}}",
            Accepted,
        ),
        (
            "module type O = {let x: int}\nmodule type S = {module type U = {}\nmodule type T = {}\nmodule type V = T}",
            "module type O = {let x: int}\nmodule type S = {module type T = {}\nmodule type U = T\nmodule type V = U}",
            Accepted,
        ),
        (
            "module type O = {let x: int}\nmodule type S = {module I: {module type U = {}\nmodule type T = {}\nmodule type V = T}}",
            "module type O = {let x: int}\nmodule type S = {module I: {module type T = {}\nmodule type U = T\nmodule type V = U}}",
            Accepted,
        ),
        (
            "module type O = {let x: int}\nmodule type S = {module type U = O\nmodule type T = U}",
            "module type O = {let x: int}\nmodule type S = {module type T = O\nmodule type U = T}",
            Accepted,
        ),
        (
            "module type O = {let x: int}\nmodule type S = {module I: {module type U = O\nmodule type T = U}}",
            "module type O = {let x: int}\nmodule type S = {module I: {module type T = O\nmodule type U = T}}",
            Accepted,
        ),
        (
            "module type O = {let x: int}\nmodule type S = {module type U\nmodule type T = U\nmodule A: T}",
            "module type O = {let x: int}\nmodule type S = {module type T\nmodule type U = T\nmodule A: U}",
            Accepted,
        ),
        (
            "module type O = {let x: int}\nmodule type S = {module I: {module type U\nmodule type T = U\nmodule A: T}}",
            "module type O = {let x: int}\nmodule type S = {module I: {module type T\nmodule type U = T\nmodule A: U}}",
            Accepted,
        ),
        (
            "module type O = {let x: int}\nmodule type S = {module I: {module type U}\nmodule type T = I.U}",
            "module type O = {let x: int}\nmodule type S = {module type T\nmodule I: {module type U = T}}",
            Accepted,
        ),
        (
            "module type O = {let x: int}\nmodule type S = {module I: {module I: {module type U}\nmodule type T = I.U}}",
            "module type O = {let x: int}\nmodule type S = {module I: {module type T\nmodule I: {module type U = T}}}",
            Accepted,
        ),
    ] {
        let answer = match expected {
            // A module of a named module type. (2d)
            _ if interface.contains("module A: T") => Err(Stop::Declined(Declined::ModuleType)),
            Accepted => Ok(()),
            Refused | NoInterface => Err(Stop::Error),
        };
        let found = verdict(interface, implementation);
        if found != (expected, Some(Ok(answer))) {
            wrong.push(format!(
                "{interface}\n / {implementation}\n  {found:?}, not {expected:?}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// While two module types are compared the other way, the unit's types say what the
/// interface declares; after it they say what the unit does.
#[test]
fn the_types_of_a_unit_are_as_before_after_an_inclusion() {
    for (interface, implementation) in [
        (
            "module type S = {type t = private [> #a]\ntype u = t\nlet x: t}",
            "module type S = {type t = private [> #a]\ntype u = t\nlet x: u}",
        ),
        (
            "module type S = {type t<'a> = 'a constraint 'a = array<int>\ntype u<'a> = t<'a> constraint 'a = array<int>}",
            "module type S = {type u<'a> = 'a constraint 'a = array<int>\ntype t<'a> = u<'a> constraint 'a = array<int>}",
        ),
        (
            "module type S = {module I: {type u = private [> #a]\ntype t = u}}",
            "module type S = {module I: {type t = private [> #a]\ntype u = t}}",
        ),
        (
            "module type S = {module type T = {type u\ntype t = u}}",
            "module type S = {module type T = {type t\ntype u = t}}",
        ),
    ] {
        let mut library = Library::new(&[]);
        library
            .add_interface("Case", interface, &old_options())
            .expect(interface);
        let (arena, structure) = parsed(implementation);
        let types = [false, true].map(|has_interface| {
            let mut side = library.worker();
            let unit = Unit {
                has_interface,
                ..unit_of(&arena, &structure)
            };
            side.worker
                .walk(&unit, &mut side.units)
                .expect(implementation);
            // What was expanded while the rows said what the interface does is forgotten.
            let c = &mut side.worker.c;
            let ends = [(); 2].map(|()| {
                let abbreviations = (0..c.types.rows.len() as u32).filter(|&at| {
                    let row = c.types.rows[at as usize];
                    let params = side.worker.st.declared.of.get(at as usize);
                    row.flags & ABBREV != 0 && params.is_none_or(|&of| of == NONE)
                });
                let ends = abbreviations.collect::<Vec<_>>().into_iter().map(|at| {
                    let ty = own_type(&mut c.g, at, &[]);
                    let end = c.expand_head(ty, ExpandMode::Safe);
                    let end = end.unwrap_or_else(|_| panic!("{implementation}"));
                    let end = c.row_rest(end).unwrap_or(end);
                    (at, c.g.nodes[end.0 as usize].a)
                });
                let ends = ends.collect::<Vec<_>>();
                c.cleanup_abbrev();
                ends
            });
            assert_eq!(ends[0], ends[1], "{implementation}");
            let (types, st) = (&side.worker.c.types, &side.worker.st);
            let rows = (0..types.rows.len()).map(|at| {
                let bits = types.constrained_bits.get(at).copied().unwrap_or(0);
                let params = st.declared.of.get(at).copied().unwrap_or(NONE);
                (types.rows[at], bits, params)
            });
            rows.collect::<Vec<_>>()
        });
        let [alone, included] = types;
        assert_eq!(alone, included[..alone.len()], "{implementation}");
    }
}

/// The numbers of a generator.
struct Numbers(u64);

impl Numbers {
    /// One below `n`.
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(6_364_136_223_846_793_005) ^ self.0 >> 29;
        self.0 = self.0.wrapping_add(1_442_695_040_888_963_407);
        (self.0 >> 33) as usize % n
    }
}

/// `n` names in some order, each what `first` declares or a name of an earlier one, by
/// `again`: `?` stands for the name and `@` for the earlier one.
fn names_of(numbers: &mut Numbers, n: usize, first: &str, again: &[&str]) -> String {
    let mut left: Vec<usize> = (0..n).collect();
    let mut done: Vec<usize> = Vec::new();
    let mut text = String::new();
    while !left.is_empty() {
        let name = left.remove(numbers.below(left.len()));
        // Mostly one is what the others are names of.
        let line = if done.is_empty() || numbers.below(6) == 0 {
            first.to_string()
        } else {
            let earlier = done[numbers.below(done.len())];
            again[numbers.below(again.len())].replace('@', &earlier.to_string())
        };
        text += &line.replace('?', &name.to_string());
        text.push('\n');
        done.push(name);
    }
    text
}

/// Pairs of an interface and an implementation that declare the same names, 2 to 4, in the
/// same modules and module types, 1 to 3 deep.
fn renamings(seed: u64, count: usize) -> Vec<[String; 2]> {
    let kinds: [(&str, &[&str]); 10] = [
        ("type t?", &["type t? = t@"]),
        ("type t?<'a>", &["type t?<'a> = t@<'a>"]),
        (
            "type t?<'a, 'b>",
            &[
                "type t?<'a, 'b> = t@<'a, 'b>",
                "type t?<'a, 'b> = t@<'b, 'a>",
            ],
        ),
        (
            "type t? = private int",
            &["type t? = t@", "type t? = private t@"],
        ),
        ("type t?", &["type t? = t@", "type t? = private t@"]),
        (
            "type t?<'a>",
            &["type t?<'a> = t@<'a>", "type t?<'a> = array<t@<'a>>"],
        ),
        ("type t? = private [> #a]", &["type t? = t@"]),
        (
            "type t? = A | B(int)",
            &["type t? = t@", "type t? = t@ = A | B(int)"],
        ),
        (
            "type t? = {a: int}",
            &["type t? = t@", "type t? = t@ = {a: int}"],
        ),
        ("module type T?", &["module type T? = T@"]),
    ];
    let numbers = &mut Numbers(seed);
    let mut pairs = Vec::new();
    for at in 0..count {
        let (first, again) = kinds[at % kinds.len()];
        let n = 2 + numbers.below(3);
        let depth = numbers.below(3);
        let around: Vec<&str> = (0..depth)
            .map(|_| ["module I: ", "module type R = "][numbers.below(2)])
            .collect();
        let value = numbers.below(2 * n);
        let mut side = || {
            let mut text = names_of(numbers, n, first, again);
            // A value and a type that hold one of them.
            if value < n && !first.starts_with("module") {
                let arguments = match first.matches('\'').count() {
                    0 => "",
                    1 => "<int>",
                    _ => "<int, string>",
                };
                text += &format!("let v: t{value}{arguments}\ntype h = H(t{value}{arguments})\n");
            }
            for around in &around {
                text = format!("{around}{{{text}}}\n");
            }
            format!("module type S = {{{text}}}")
        };
        let pair = [side(), side()];
        pairs.push(pair);
    }
    pairs
}

/// Whether today's checker accepts it, and what the new one says; `None` for an interface
/// that is refused by itself (it repeats the constructors of a name without any).
fn both_answers(interface: &str, implementation: &str) -> Option<(bool, Option<Answer>)> {
    let mut library = Library::new(&[]);
    library
        .add_interface("Case", interface, &old_options())
        .ok()?;
    let (_, answer) = verdict(interface, implementation);
    let registry = &library.registry;
    let options = old_options();
    let (file, name) = ("Case.res", "Case");
    let today =
        compile_source_in_process(implementation, file, name, &options, registry, true, None);
    Some((today.is_ok(), answer))
}

/// Each pair of [`renamings`] in both directions, as today's checker, whose answers are
/// OCaml's.
#[test]
fn renamings_are_compared_both_ways() {
    let (mut wrong, mut accepted, mut refused) = (Vec::new(), 0, 0);
    for [one, other] in renamings(20, 450) {
        for (interface, implementation) in [(&one, &other), (&other, &one)] {
            let Some((today, answer)) = both_answers(interface, implementation) else {
                continue;
            };
            accepted += u32::from(today);
            refused += u32::from(!today);
            let expected = match today {
                true => Ok(()),
                false => Err(Stop::Error),
            };
            if answer != Some(Ok(expected)) {
                wrong.push(format!(
                    "{interface} / {implementation}\n {today} {answer:?}"
                ));
            }
        }
    }
    assert!(wrong.is_empty(), "{} {}", wrong.len(), wrong.join("\n"));
    assert!(accepted > 150 && refused > 150, "{accepted} {refused}");
}

/// Writes TC_COUNT pairs of [`renamings`] with the seed TC_SEED, or the test's, and both
/// answers to the file TC_TEXT.
#[test]
#[ignore = "for a comparison with OCaml's compiler"]
fn renamings_to_a_file() {
    let count = std::env::var("TC_COUNT").expect("a number");
    let seed = std::env::var("TC_SEED").map_or(20, |seed| seed.parse().expect("a number"));
    let mut out = String::new();
    for [one, other] in renamings(seed, count.parse().expect("a number")) {
        for (interface, implementation) in [(&one, &other), (&other, &one)] {
            let Some((today, answer)) = both_answers(interface, implementation) else {
                continue;
            };
            out += &format!("{interface}\n~~\n{implementation}\n~~\n{today} {answer:?}\n====\n");
        }
    }
    std::fs::write(std::env::var("TC_TEXT").expect("a file"), out).expect("written");
}

/// Two modules of one module type share the rows of the module types in it, which are two
/// module types.
#[test]
fn module_types_of_modules_of_one_module_type_are_not_one() {
    let mut library = Library::new(&[]);
    library
        .add_interface("Dep", NAMED, &old_options())
        .expect("accepted");
    let names = "module type X = Dep.X.I\nmodule type Y = Dep.Y.I";
    library
        .add_interface("Far", names, &old_options())
        .expect("accepted");
    let interface = "module type T = Far.X";
    let (verdict, answer) = verdict_in(library, interface, "module type T = Far.Y");
    assert_eq!(verdict, Refused);
    assert_eq!(answer, Some(Ok(Err(Stop::Error))));
}

/// A name of a module type in a module of a named module type is that of its module, also
/// through an alias and below a module inside. The verdicts are OCaml's.
#[test]
fn a_name_of_a_module_type_says_whose_it_is() {
    let mut wrong = Vec::new();
    for (interface, implementation, expected) in [
        (
            "module type R\nmodule type S = R",
            "module type R = Dep.M.T\nmodule type S = Dep.N.T",
            Refused,
        ),
        (
            "module type R\nmodule type S = R",
            "module type R = Dep.M.T\nmodule type S = Dep.M.T",
            Accepted,
        ),
        (
            "module type R\nmodule type S = R",
            "module type R = Dep.M.T\nmodule type S = Dep.Q.T",
            Accepted,
        ),
        (
            "module type R\nmodule type S = R",
            "module type R = Dep.N.T\nmodule type S = Dep.Q.T",
            Refused,
        ),
        (
            "module type R\nmodule type S = R",
            "module type R = Dep.M.U\nmodule type S = Dep.N.U",
            Accepted,
        ),
        (
            "module type R\nmodule type S = R",
            "module type R = Dep.M.I.T\nmodule type S = Dep.N.I.T",
            Refused,
        ),
        (
            "module type R\nmodule type S = R",
            "module type R = Dep.M.I.T\nmodule type S = Dep.Q.I.T",
            Accepted,
        ),
        (
            "module type R = {let x: Dep.M.t}",
            "module type R = Dep.M.T",
            Accepted,
        ),
        (
            "module type R = {let x: Dep.M.t}",
            "module type R = Dep.N.T",
            Refused,
        ),
        (
            "module type R = {let x: Dep.M.t}",
            "module type R = Dep.Q.T",
            Accepted,
        ),
        (
            "module type R = {let x: Dep.M.t}",
            "module type R = Dep.M.I.T",
            Accepted,
        ),
        (
            "module type R = {let x: Dep.M.t}",
            "module type R = Dep.N.I.T",
            Refused,
        ),
        (
            "module type R = Dep.M.T",
            "module type R = Dep.N.T",
            Refused,
        ),
        (
            "module type R = Dep.M.T",
            "module type R = Dep.Q.T",
            Accepted,
        ),
        (
            "module type Z\nmodule type R = Z",
            "module type A = Dep.M.T\nmodule type Z = A\nmodule type R = Dep.M.T",
            Accepted,
        ),
        (
            "module type Z\nmodule type R = Z",
            "module type A = Dep.N.T\nmodule type Z = A\nmodule type R = Dep.M.T",
            Refused,
        ),
    ] {
        let mut library = Library::new(&[(
            "Low",
            "module type S = {type t\nmodule type T = {let x: t}\nmodule type U = {type u = int}\nmodule I: {module type T = {let x: t}}}",
        )]);
        library
            .add_interface(
                "Dep",
                "module M: Low.S\nmodule N: Low.S\nmodule Q = M",
                &old_options(),
            )
            .expect("accepted");
        let (verdict, answer) = verdict_in(library, interface, implementation);
        if verdict != expected {
            wrong.push(format!("{interface}\n--\n{implementation}\n{answer:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n====\n"));
}

/// Two module types compared both ways when one is of a module of a named module type: a name
/// in it leads to what that module has. The verdicts are OCaml's.
#[test]
fn names_in_a_named_module_type_are_compared_both_ways() {
    let mut wrong = Vec::new();
    for (interface, implementation, expected) in [
        (
            "module type Z = {module type P\nmodule type P2\nmodule type Q = P\nmodule N: {module type O = P}\nmodule type R = N.O}",
            "module type Z = Dep.M.T",
            Accepted,
        ),
        (
            "module type Z = {module type P\nmodule type P2\nmodule type Q = P\nmodule N: {module type O = P}\nmodule type R = P}",
            "module type Z = Dep.M.T",
            Accepted,
        ),
        (
            "module type Z = {module type P\nmodule type P2\nmodule type Q = P2\nmodule N: {module type O = P}\nmodule type R = P}",
            "module type Z = Dep.M.T",
            Refused,
        ),
        (
            "module type Z = {module type P\nmodule type P2\nmodule type Q = P\nmodule N: {module type O = P2}\nmodule type R = P}",
            "module type Z = Dep.M.T",
            Refused,
        ),
        (
            "module type Z = {module type P\nmodule type P2\nmodule type Q = P\nmodule N: {module type O = P}\nmodule type R = P2}",
            "module type Z = Dep.M.T",
            Refused,
        ),
        (
            "module type Z = {module N: {module type P\nmodule type P2}\nmodule type Q = N.P}",
            "module type Z = Dep.M.U",
            Accepted,
        ),
        (
            "module type Z = {module N: {module type P\nmodule type P2}\nmodule type Q = N.P2}",
            "module type Z = Dep.M.U",
            Refused,
        ),
        (
            "module type Z = {module I: {module N: {module type P\nmodule type P2}}\nmodule K: {module type Q = I.N.P}}",
            "module type Z = Dep.M.V",
            Accepted,
        ),
        (
            "module type Z = {module I: {module N: {module type P\nmodule type P2}}\nmodule K: {module type Q = I.N.P2}}",
            "module type Z = Dep.M.V",
            Refused,
        ),
        (
            "module type Z = {module type P\nmodule type P2\nmodule type Q = P\nmodule N: {module type O = P}\nmodule type R = N.O}",
            "module type Z = Dep.A.T",
            Accepted,
        ),
        (
            "module type Z = {module type P\nmodule type P2\nmodule type Q = P\nmodule N: {module type O = P}\nmodule type R = P}",
            "module type Z = Dep.A.T",
            Accepted,
        ),
        (
            "module type Z = {module type P\nmodule type P2\nmodule type Q = P2\nmodule N: {module type O = P}\nmodule type R = P}",
            "module type Z = Dep.A.T",
            Refused,
        ),
        (
            "module type Z = {module type P\nmodule type P2\nmodule type Q = P\nmodule N: {module type O = P2}\nmodule type R = P}",
            "module type Z = Dep.A.T",
            Refused,
        ),
        (
            "module type Z = {module type P\nmodule type P2\nmodule type Q = P\nmodule N: {module type O = P}\nmodule type R = P2}",
            "module type Z = Dep.A.T",
            Refused,
        ),
        (
            "module type Z = {module N: {module type P\nmodule type P2}\nmodule type Q = N.P}",
            "module type Z = Dep.A.U",
            Accepted,
        ),
        (
            "module type Z = {module N: {module type P\nmodule type P2}\nmodule type Q = N.P2}",
            "module type Z = Dep.A.U",
            Refused,
        ),
        (
            "module type Z = {module I: {module N: {module type P\nmodule type P2}}\nmodule K: {module type Q = I.N.P}}",
            "module type Z = Dep.A.V",
            Accepted,
        ),
        (
            "module type Z = {module I: {module N: {module type P\nmodule type P2}}\nmodule K: {module type Q = I.N.P2}}",
            "module type Z = Dep.A.V",
            Refused,
        ),
        (
            "module type Z = {module N: {module type P\nmodule type P2}\nmodule type Q = N.P}",
            "module type Z = {module N = Dep.M.N\nmodule type Q = N.P}",
            Refused,
        ),
        (
            "module type Z = {module N: {module type P\nmodule type P2}\nmodule type Q = N.P2}",
            "module type Z = {module N = Dep.M.N\nmodule type Q = N.P}",
            Refused,
        ),
        (
            "module type Z = {module N = Dep.M.N\nmodule type Q = N.P}",
            "module type Z = {module N = Dep.M.N\nmodule type Q = N.P}",
            Accepted,
        ),
        (
            "module type Z = {module N = Dep.M.N\nmodule type Q = N.P2}",
            "module type Z = {module N = Dep.M.N\nmodule type Q = N.P}",
            Refused,
        ),
        (
            "module type Z = {module N = Dep.M.N\nmodule type Q = Dep.M.N.P}",
            "module type Z = {module N = Dep.M.N\nmodule type Q = N.P}",
            Accepted,
        ),
        (
            "module type Z = {module N = Dep.M.N\nmodule type Q = Dep.L.N.P}",
            "module type Z = {module N = Dep.M.N\nmodule type Q = N.P}",
            Refused,
        ),
        (
            "module type Z = {module N = Dep.M.N\nmodule type Q = Dep.A.N.P}",
            "module type Z = {module N = Dep.M.N\nmodule type Q = N.P}",
            Accepted,
        ),
    ] {
        let mut library = Library::new(&[(
            "Low",
            "module type S = {module type T = {module type P\nmodule type P2\nmodule type Q = P\nmodule N: {module type O = P}\nmodule type R = N.O}\nmodule type U = {module N: {module type P\nmodule type P2}\nmodule type Q = N.P}\nmodule type V = {module I: {module N: {module type P\nmodule type P2}}\nmodule K: {module type Q = I.N.P}}\nmodule N: {module type P\nmodule type P2}}",
        )]);
        library
            .add_interface(
                "Dep",
                "module M: Low.S\nmodule L: Low.S\nmodule A = M",
                &old_options(),
            )
            .expect("accepted");
        let (verdict, answer) = verdict_in(library, interface, implementation);
        if verdict != expected {
            wrong.push(format!("{interface}\n--\n{implementation}\n{answer:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n====\n"));
}

/// An alias of a module of the unit in a module type is one module in every module of that
/// type; an alias of a module of the type itself is not. The verdicts are OCaml's.
#[test]
fn an_alias_in_a_module_type_leads_out_of_it() {
    let mut wrong = Vec::new();
    for (interface, implementation, expected) in [
        (
            "let x: array<Low.Base.z>",
            "let x = [Dep.M.I.v, Low.Base.Za]",
            Accepted,
        ),
        (
            "let x: array<Low.Base.z>",
            "let x = [Dep.M.I.v, Dep.L.I.v]",
            Accepted,
        ),
        (
            "let x: array<Low.Base.z>",
            "let x = [Dep.M.N.I2.v, Dep.L.I.v]",
            Accepted,
        ),
        (
            "let x: array<Low.Base.z>",
            "let x = [Dep.A.v, Dep.L.N.I2.v]",
            Accepted,
        ),
        (
            "external f: Dep.M.N.Own.o => int = \"f\"",
            "external f: Dep.M.N.J.o => int = \"f\"",
            Accepted,
        ),
        (
            "external f: Dep.M.N.Own.o => int = \"f\"",
            "external f: Dep.L.N.J.o => int = \"f\"",
            Refused,
        ),
        (
            "external f: Dep.M.N.Own.o => int = \"f\"",
            "external f: Dep.L.N.Own.o => int = \"f\"",
            Refused,
        ),
    ] {
        let mut library = Library::new(&[(
            "Low",
            "module Base = {type z = Za | Zb(int)\nlet v = Za}\nmodule type S = {type t\nmodule I = Base\nmodule N: {module I2 = Base\nmodule Own: {type o}\nmodule J = Own}}",
        )]);
        library
            .add_interface(
                "Dep",
                "module M: Low.S\nmodule L: Low.S\nmodule A = M.I",
                &old_options(),
            )
            .expect("accepted");
        let (verdict, answer) = verdict_in(library, interface, implementation);
        if verdict != expected {
            wrong.push(format!("{interface}\n--\n{implementation}\n{answer:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n====\n"));
}

/// What is wanted of a module of a named module type, item by item, is what that module
/// has, not another one of its type. The verdicts are OCaml's.
#[test]
fn a_module_of_a_named_module_type_is_included_as_its_own() {
    let mut wrong = Vec::new();
    for (interface, implementation, expected) in [
        (
            "module Z: {module N: {type n = Dep.M.N.n\nlet y: Dep.M.t}}",
            "module Z = Dep.M",
            Accepted,
        ),
        (
            "module Z: {module type T = Dep.M.T}",
            "module Z = Dep.M",
            Accepted,
        ),
        (
            "module Z: {module N: {module type P = Dep.M.N.P\nmodule type Q = P}}",
            "module Z = Dep.M",
            Accepted,
        ),
        (
            "module Z: {module K = Dep.M.N}",
            "module Z = Dep.M",
            Accepted,
        ),
        (
            "module Z: {type n = Dep.M.N.n}",
            "module Z = Dep.M.K",
            Accepted,
        ),
        (
            "module Z: {module N: {type n = Dep.M.N.n\nlet y: Dep.M.t}}",
            "module Z = Dep.L",
            Refused,
        ),
        (
            "module Z: {module type T = Dep.M.T}",
            "module Z = Dep.L",
            Refused,
        ),
        (
            "module Z: {module N: {module type P = Dep.M.N.P\nmodule type Q = P}}",
            "module Z = Dep.L",
            Refused,
        ),
        (
            "module Z: {module K = Dep.M.N}",
            "module Z = Dep.L",
            Refused,
        ),
        (
            "module Z: {type n = Dep.M.N.n}",
            "module Z = Dep.L.K",
            Refused,
        ),
        (
            "module Z: {module N: {type n = Dep.M.N.n\nlet y: Dep.M.t}}",
            "module Z = Dep.A",
            Accepted,
        ),
        (
            "module Z: {module type T = Dep.M.T}",
            "module Z = Dep.A",
            Accepted,
        ),
        (
            "module Z: {module N: {module type P = Dep.M.N.P\nmodule type Q = P}}",
            "module Z = Dep.A",
            Accepted,
        ),
        (
            "module Z: {module K = Dep.M.N}",
            "module Z = Dep.A",
            Accepted,
        ),
        (
            "module Z: {type n = Dep.M.N.n}",
            "module Z = Dep.A.K",
            Accepted,
        ),
        (
            "module Z: {type t\nmodule N: {type n\nlet y: t}\nlet z: t}\nmodule O: {module K = Z.N}",
            "module Z = Dep.M\nmodule O = {module K = Dep.M.N}",
            Accepted,
        ),
        (
            "module Z: {type t\nmodule N: {type n\nlet y: t}\nlet z: t}\nmodule O: {module K = Z.N}",
            "module Z = Dep.M\nmodule O = {module K = Dep.L.N}",
            Refused,
        ),
        (
            "module Z: {type t\nmodule N: {type n\nlet y: t}\nlet z: t}\nmodule O: {module K = Z.N}",
            "module Z = Dep.M\nmodule O = {module K = Dep.A.K}",
            Accepted,
        ),
        (
            "module Z: {module N: {module type P}}\nmodule type R = Z.N.P",
            "module Z = Dep.M\nmodule type R = Dep.M.N.P",
            Accepted,
        ),
        (
            "module Z: {module N: {module type P}}\nmodule type R = Z.N.P",
            "module Z = Dep.M\nmodule type R = Dep.L.N.P",
            Refused,
        ),
        (
            "module Z: {module N: {module type P}}\nmodule type R = Z.N.P",
            "module Z = Dep.M\nmodule type R = Dep.A.N.P",
            Accepted,
        ),
        (
            "module type R = {module Z: {type n}\nmodule K = Z}",
            "module type R = {module Z = Dep.M.N\nmodule K = Z}",
            Refused,
        ),
        (
            "module type R = {module Z: {type n}\nmodule K = Z}",
            "module type R = {module Z = Dep.M.N\nmodule K = Dep.L.N}",
            Refused,
        ),
    ] {
        let mut library = Library::new(&[(
            "Low",
            "module type S = {type t\nmodule N: {type n\nlet y: t\nmodule type P\nmodule type Q = P}\nmodule type T = {type u\nlet x: t\nlet v: u}\nmodule K = N\nlet z: t}",
        )]);
        library
            .add_interface(
                "Dep",
                "module M: Low.S\nmodule L: Low.S\nmodule A = M",
                &old_options(),
            )
            .expect("accepted");
        let (verdict, answer) = verdict_in(library, interface, implementation);
        if verdict != expected {
            wrong.push(format!("{interface}\n--\n{implementation}\n{answer:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n====\n"));
}

/// Without an interface all of a module type is exported.
#[test]
fn a_unit_exports_its_module_types() {
    let text = "module type S = {type t = A | B\nlet x: int\nmodule M: {let y: int}\nmodule type T = {type u}\nexception E}";
    let (arena, structure) = parsed(text);
    let warnings = WarningConfig::new();
    let unit = Unit {
        warnings: &warnings,
        ..unit_of(&arena, &structure)
    };
    let mut side = Library::new(&[]).worker();
    assert_eq!(reports_of(&mut side, &unit, text), Vec::<String>::new());
}

fn types_library() -> Library {
    let mut library = Library::new(&[]);
    library
        .add_interface("Dep", TYPES, &old_options())
        .expect("accepted");
    library
}

/// Two module types are equal when each is included in the other, with their runtime items
/// in one order (`check_modtype_equiv`, compiler/ml/includemod.ml:426).
#[test]
fn module_types_are_compared_both_ways() {
    let mut wrong = Vec::new();
    for (interface, implementation, expected) in [
        (
            "module type S = {type t\nlet x: t}",
            "module type S = {type t\nlet x: t}",
            Accepted,
        ),
        ("module type S = {}", "module type S = {}", Accepted),
        (
            "module type S = {let x: int\nlet y: int}",
            "module type S = {let x: int}",
            Refused,
        ),
        (
            "module type S = {let x: int}",
            "module type S = {let x: int\nlet y: int}",
            Refused,
        ),
        (
            "module type S = {let x: int\nlet y: int}",
            "module type S = {let y: int\nlet x: int}",
            Refused,
        ),
        (
            "module type S = {type a\ntype b}",
            "module type S = {type b\ntype a}",
            Accepted,
        ),
        (
            "module type S = {type a\nlet x: int}",
            "module type S = {let x: int\ntype a}",
            Accepted,
        ),
        (
            "module type S = {type t}",
            "module type S = {type t = int}",
            Refused,
        ),
        (
            "module type S = {type t = int}",
            "module type S = {type t}",
            Refused,
        ),
        (
            "module type S = {let f: 'a => 'a}",
            "module type S = {let f: 'b => 'b}",
            Accepted,
        ),
        (
            "module type S = {let f: int => int}",
            "module type S = {let f: 'a => 'a}",
            Refused,
        ),
        (
            "module type S = {let f: 'a => 'a}",
            "module type S = {let f: int => int}",
            Refused,
        ),
        (
            "module type S = {type t = A | B}",
            "module type S = {type t = A | B}",
            Accepted,
        ),
        (
            "module type S = {type t = B | A}",
            "module type S = {type t = A | B}",
            Refused,
        ),
        (
            "module type S = {type t = private int}",
            "module type S = {type t = private int}",
            Accepted,
        ),
        (
            "module type S = {type t = private int}",
            "module type S = {type t = int}",
            Refused,
        ),
        (
            "module type S = {type t = int}",
            "module type S = {type t = private int}",
            Refused,
        ),
        (
            "module type S = {type t = private A}",
            "module type S = {type t = A}",
            Refused,
        ),
        (
            "module type S = {type t = private [> #a]}",
            "module type S = {type t = private [> #a]}",
            Accepted,
        ),
        (
            "module type S = {external f: int => int = \"f\"}",
            "module type S = {external f: int => int = \"f\"}",
            Accepted,
        ),
        (
            "module type S = {let f: int => int}",
            "module type S = {external f: int => int = \"f\"}",
            Refused,
        ),
        (
            "module type S = {external f: int => int = \"f\"}",
            "module type S = {let f: int => int}",
            Refused,
        ),
        (
            "module type S = {external f: int => int = \"f\"\nlet x: int}",
            "module type S = {let x: int\nexternal f: int => int = \"f\"}",
            Accepted,
        ),
        (
            "module type S = {exception E(int)}",
            "module type S = {exception E(int)}",
            Accepted,
        ),
        (
            "module type S = {exception E(int)}",
            "module type S = {exception E(string)}",
            Refused,
        ),
        (
            "module type S = {module M: {type t\nlet x: t}}",
            "module type S = {module M: {type t\nlet x: t}}",
            Accepted,
        ),
        (
            "module type S = {module M: {let x: int\nlet y: int}}",
            "module type S = {module M: {let y: int\nlet x: int}}",
            Refused,
        ),
        (
            "module type S = {module type N = {let x: int}}",
            "module type S = {module type N = {let x: int}}",
            Accepted,
        ),
        (
            "module type S = {module type N = {let x: int}}",
            "module type S = {module type N = {let x: string}}",
            Refused,
        ),
        (
            "module type S = {type t<+'a>}",
            "module type S = {type t<+'a>}",
            Accepted,
        ),
        (
            "module type S = {type t<'a>}",
            "module type S = {type t<+'a>}",
            Refused,
        ),
        (
            "module type S = {type t<+'a>}",
            "module type S = {type t<'a>}",
            Refused,
        ),
        (
            "module type S = {let x: int\nlet x: string}",
            "module type S = {let x: string}",
            Accepted,
        ),
        (
            "module type S = {let x: string}",
            "module type S = {let x: int\nlet x: string}",
            Accepted,
        ),
        (
            "module type S = {let x: int\nlet x: string}",
            "module type S = {let x: int\nlet x: string}",
            Accepted,
        ),
        (
            "module type S = {@immediate type t}",
            "module type S = {@immediate type t}",
            Accepted,
        ),
        (
            "module type S = {@immediate type t}",
            "module type S = {type t}",
            Refused,
        ),
        (
            "module type S = {type t = int\ntype u = t}",
            "module type S = {type t = int\ntype u = int}",
            Accepted,
        ),
        (
            "type t = A\nmodule type S = {let x: t}",
            "type t = A\nmodule type S = {let x: t}",
            Accepted,
        ),
        (
            "type t\nmodule type S = {let x: t}",
            "type t = A\nmodule type S = {let x: t}",
            Accepted,
        ),
        (
            "type t = int\nmodule type S = {let x: int}",
            "type t = int\nmodule type S = {let x: t}",
            Accepted,
        ),
        (
            "type t\nmodule type S = {let x: int}",
            "type t = int\nmodule type S = {let x: t}",
            Accepted,
        ),
        ("module type S", "module type S = {let x: int}", Accepted),
        ("module type S = {}", "let x = 1", Refused),
        (
            "module type S = {let x: int}\nmodule type T = S",
            "module type S = {let x: int}\nmodule type T = S",
            Accepted,
        ),
        (
            "module type S = {let x: int}\nmodule type T = {let x: int}",
            "module type S = {let x: int}\nmodule type T = S",
            Accepted,
        ),
        (
            "module type S = {let x: int}\nmodule type T = S",
            "module type S = {let x: int}\nmodule type T = {let x: int}",
            Accepted,
        ),
        (
            "module type S\nmodule type T = S",
            "module type S = {}\nmodule type T = S",
            Accepted,
        ),
        (
            "module type S\nmodule type T = S",
            "module type S = {}\nmodule type T = {}",
            Accepted,
        ),
        (
            "module type S = {let x: int}\nmodule type T = S",
            "module type S = {let x: int}\nmodule type T = {}",
            Refused,
        ),
        (
            "module type S = {let x: int}\nmodule type T = S\nmodule type U = T",
            "module type U = {let x: int}\nmodule type T = U\nmodule type S = T",
            Accepted,
        ),
        ("module type T = S", "let x = 1", NoInterface),
        ("let x: int", "module type T = S\nlet x = 1", Refused),
        ("module type T = Dep.S", "module type T = Dep.S", Accepted),
        (
            "module type T = {type t\nlet x: t}",
            "open Dep\nmodule type T = S",
            Accepted,
        ),
        (
            "module type T = {type t\nlet x: int}",
            "open Dep\nmodule type T = S",
            Refused,
        ),
        ("module type T = Dep.R", "module type T = Dep.S", Refused),
        (
            "module type T = Dep.Abs",
            "module type T = Dep.Abs",
            Accepted,
        ),
        ("module type T = Dep.Abs", "module type T = {}", Refused),
        (
            "module type T = Dep.Abs",
            "module type T = Dep.Abs2",
            Refused,
        ),
        (
            "module type T = Dep.S",
            "module D = Dep\nmodule type T = D.S",
            Accepted,
        ),
        (
            "module type T = Dep.Abs",
            "module D = Dep\nmodule type T = D.Abs",
            Accepted,
        ),
        (
            "module type T = Dep.M.N",
            "module type T = {let y: int}",
            Accepted,
        ),
        (
            "module M: {module type S = {let x: int}}",
            "module M = {module type S = {let x: int}}",
            Accepted,
        ),
        (
            "module M: {module type S = {let x: int}}",
            "module M = {module type S = {}}",
            Refused,
        ),
        (
            "module M: {type t\nmodule type S = {let x: t}}",
            "module M = {type t = int\nmodule type S = {let x: int}}",
            Accepted,
        ),
        (
            "module N: {module type S = {let x: int}}",
            "module M = {module type S = {let x: int}}\nmodule N = M",
            Accepted,
        ),
        (
            "module N: {module type S = {type t\nlet x: t}}",
            "module N = Dep",
            Accepted,
        ),
        (
            "module N: {module type S = {type t\nlet x: int}}",
            "module N = Dep",
            Refused,
        ),
        (
            "module N: {module type S = Dep.S}",
            "module N = Dep",
            Accepted,
        ),
        ("module N: {module type Abs}", "module N = Dep", Accepted),
        (
            "module N: {module type Abs = Dep.Abs}",
            "module N = Dep",
            Accepted,
        ),
        (
            "module M: {module type S = {let x: int}\nmodule type T = S}",
            "module M = {module type S = {let x: int}\nmodule type T = S}",
            Accepted,
        ),
        (
            "module type S = {type c<'a> = {mutable v: 'a}\nlet r: c<int>}\ntype c<'a> = {mutable v: 'a}\nlet r: c<option<int>>",
            "module type S = {type c<'a> = {mutable v: 'a}\nlet r: c<int>}\ntype c<'a> = {mutable v: 'a}\nlet r = {v: None}",
            Accepted,
        ),
        (
            "module type S = {}",
            "module type S = {}\nmodule type S = {}",
            Refused,
        ),
        (
            "type t",
            "module type S = {type t = int}\ntype t = int",
            Accepted,
        ),
        (
            "module type S = {module A = Dep}",
            "module type S = {module A = Dep}",
            Accepted,
        ),
        (
            "module type S = {module A: {let x: int}}",
            "module type S = {module A = Dep.M}",
            Refused,
        ),
        (
            "type rec t = A(array<t>)\nmodule type S = {type rec u = B(array<u>)}",
            "type rec t = A(array<t>)\nmodule type S = {type rec u = B(array<u>)}",
            Accepted,
        ),
        (
            "module type S = {open Dep.M\nlet z: u}",
            "module type S = {let z: Dep.M.u}",
            Accepted,
        ),
        (
            "module type S = {let x: t\ntype t}",
            "let x = 1",
            NoInterface,
        ),
        ("module type S = {type t\ntype t}", "let x = 1", NoInterface),
    ] {
        // The wanted one is another signature, and the interface does not write it out.
        let declines = [
            ("module type T = S", "module type T = {"),
            ("module type T = Dep.R", "module type T = Dep.S"),
            ("module type T = Dep.M.N", "{let y: int}"),
        ];
        let declines = declines
            .iter()
            .any(|(want, have)| interface.contains(want) && implementation.contains(have));
        let answer = match expected {
            _ if declines => Err(Stop::Declined(Declined::ModuleType)),
            Accepted => Ok(()),
            Refused | NoInterface => Err(Stop::Error),
        };
        let found = verdict_in(types_library(), interface, implementation);
        if found != (expected, Some(Ok(answer))) {
            wrong.push(format!(
                "{interface}\n / {implementation}\n  {found:?}, not {expected:?}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A name for a module type of another unit is published as it is written, through an alias
/// or an open.
#[test]
fn names_of_module_types_are_published() {
    for text in [
        "module type T = Dep.S",
        "module type T = Dep.M.N\nmodule type U = Dep.Abs",
        "module D = Dep\nmodule type T = D.S\nmodule type U = D.M.N",
        "open Dep\nmodule type T = S\nmodule type U = M.N",
        "module D = Dep\nopen D\nmodule type T = S\nmodule E = D.M\nmodule type U = E.N",
        "module D = Dep\nopen D.M\nmodule type T = N",
        "module K = {module D = Dep}\nmodule type T = K.D.M.N\nmodule type W = {module A = K.D\nlet x: A.M.u}",
    ] {
        let library = types_library();
        let registry = &library.registry;
        let _ = last();
        let compiled =
            compile_source_in_process(text, "Case.res", "Case", &both(), registry, false, None);
        assert!(compiled.is_ok(), "{text}: {}", compiled.err().expect("no"));
        assert_eq!(last(), Some(Ok(Ok(()))), "{text}");
    }
}

/// Of two values of one name in the interface of another unit, a module of it has the later.
#[test]
fn the_later_of_two_values_of_another_unit_is_included() {
    for (interface, expected, answer) in [
        ("module N: {let x: string}", Accepted, Ok(())),
        ("module N: {let x: int}", Refused, Err(Stop::Error)),
    ] {
        let mut library = Library::new(&[]);
        library
            .add_interface("Dep", "let x: int\nlet x: string", &old_options())
            .expect("accepted");
        let found = verdict_in(library, interface, "module N = Dep");
        assert_eq!(found, (expected, Some(Ok(answer))), "{interface}");
    }
}

/// The interface a worker compared a unit with is any other unit to the next one it checks.
#[test]
fn the_next_unit_reads_the_interface_as_another_unit() {
    let mut library = Library::new(&[]);
    let interface = "module M: {type t = A}\ntype u = array<M.t>";
    library
        .add_interface("Case", interface, &old_options())
        .expect("accepted");
    let mut side = library.worker();
    let text = "module M = {type t = A}\ntype u = array<M.t>";
    let (arena, structure) = parsed(text);
    let unit = Unit {
        has_interface: true,
        ..unit_of(&arena, &structure)
    };
    assert!(side.worker.check_unit(&unit, &mut side.units).is_ok());
    let (arena, structure) = parsed("let f = (x: Case.u): array<Case.M.t> => x");
    let unit = Unit {
        name: "Next",
        ..unit_of(&arena, &structure)
    };
    assert!(side.worker.check_unit(&unit, &mut side.units).is_ok());
}

/// What is declared inside of two modules of one named module type are two types with one
/// row, also below an alias, an `open`, and an alias of another unit. OCaml refuses each.
#[test]
fn types_inside_of_modules_of_one_module_type_are_not_one() {
    let dep = "module type S = {module Y: {type t = A | B\ntype r = {a: int, b: int}}}\nmodule X: S = {module Y = {type t = A | B\ntype r = {a: int, b: int}}}\nmodule Z: S = {module Y = {type t = A | B\ntype r = {a: int, b: int}}}";
    let library = Library::new(&[
        ("Dep", dep),
        ("Far", "module N = Dep.X.Y\nmodule P = Dep.Z.Y"),
    ]);
    let mut wrong = Vec::new();
    for program in [
        "module N = Dep.X.Y\nmodule P = Dep.Z.Y\nlet f = (x: N.t): P.t => x",
        "module A = {open Dep.X.Y\ntype a = t}\nmodule B = {open Dep.Z.Y\ntype a = t}\nlet f = (x: A.a): B.a => x",
        "let f = (x: Far.N.t): Far.P.t => x",
        "let f = (x: Dep.X.Y.t): Dep.Z.Y.t => x",
        "module Q = Dep.X\nmodule N = Q.Y\nmodule P = Dep.Z.Y\nlet f = (x: N.t): P.t => x",
        "let f = x => switch x {| Dep.X.Y.A => 1 | Dep.Z.Y.B => 2}",
        "let f = [{Dep.X.Y.a: 1, b: 2}, {Dep.Z.Y.a: 1, b: 2}]",
        "let f = [Dep.X.Y.A, Dep.Z.Y.A]",
        "let f = (x, y) => (x.Dep.X.Y.a, y.Dep.Z.Y.a)\nlet g = z => f(z, z)",
    ] {
        let _ = last();
        let registry = &library.registry;
        let (file, name) = ("Case.res", "Case");
        let compiled =
            compile_source_in_process(program, file, name, &both(), registry, false, None);
        let answer = last();
        if compiled.is_ok() || answer != Some(Ok(Err(Stop::Error))) {
            wrong.push(format!("{program}\n  {answer:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A module that is hidden is not in the signature that is compared: an alias whose path
/// starts at one, or that goes on to one, leads nowhere (`Unbound_module_path`). What is in a
/// module it leads to is asked for only when it is wanted.
#[test]
fn an_alias_of_a_hidden_module_is_not_included() {
    let mut wrong = Vec::new();
    for (interface, implementation, expected) in [
        (
            "module B: {let x: int}",
            "@internal.local module A = {let a = 0\n@internal.local module I = {let i = 1}\nmodule C = {let x = 1}}\nmodule B = A.C",
            Refused,
        ),
        (
            "module B: {let x: int}",
            "@internal.local module A = {let x = 1}\nmodule B = A",
            Refused,
        ),
        (
            "module B: {let x: int}",
            "@internal.local module A = {module C = {let x = 1}}\nmodule B = A.C",
            Refused,
        ),
        (
            "module B: {let x: int}",
            "@internal.local module A = Dep\nmodule B = A",
            Refused,
        ),
        (
            "module B: {let k: int}",
            "@internal.local module A = Dep\nmodule B = A.I",
            Refused,
        ),
        (
            "module B = Dep",
            "@internal.local module A = Dep\nmodule B = A",
            Refused,
        ),
        (
            "module B = Dep.I",
            "@internal.local module A = Dep\nmodule B = A.I",
            Refused,
        ),
        (
            "module B: {let k: int}",
            "@internal.local module A = Dep\nopen A\nmodule B = I",
            Refused,
        ),
        (
            "module M: {module B: {let k: int}}",
            "@internal.local module A = Dep\nmodule M = {module B = A.I}",
            Refused,
        ),
        (
            "module B: {let k: int}",
            "@internal.local module A = Dep\nmodule Q = A\nmodule B = Q.I",
            Refused,
        ),
        (
            "module M: {module B: {let k: int}}",
            "module M = {@internal.local module A = Dep\nmodule B = A.I}",
            Refused,
        ),
        (
            "let y: int",
            "@internal.local module A = {let x = 1}\nmodule B = A\nlet y = 1",
            Accepted,
        ),
        (
            "module C: {let x: int}",
            "@internal.local module A = {let x = 1}\nmodule B = A\nmodule C = B",
            Refused,
        ),
        (
            "module B: {let x: string}",
            "@internal.local module A = {let x = 1}\nmodule B = A\nmodule C = B",
            Refused,
        ),
        (
            "module N: {module B: {let x: int}}",
            "@internal.local module A = {let x = 1}\nmodule M = {module B = A}\nmodule N = M",
            Refused,
        ),
        (
            "module B: {let x: int}",
            "@internal.local module A = {module C = {let x = 1}\nmodule D = C}\nmodule B = A.D",
            Refused,
        ),
        (
            "module B: {let z: int}",
            "module A = {@internal.local module C = {let x = 1}\nmodule D = C\nlet z = 1}\nmodule B = A",
            Accepted,
        ),
        (
            "module B: {module D: {let x: int}}",
            "module A = {@internal.local module C = {let x = 1}\nmodule D = C\nlet z = 1}\nmodule B = A",
            Refused,
        ),
    ] {
        let library = Library::new(&[("Dep", "let x = 1\nmodule I = {let k = 2}")]);
        let (verdict, answer) = verdict_in(library, interface, implementation);
        let same = match verdict {
            Refused => matches!(answer, Some(Ok(Err(Stop::Error)))),
            _ => answer == Some(Ok(Ok(()))),
        };
        if verdict != expected || !same {
            wrong.push(format!(
                "{interface}\n / {implementation}\n  {verdict:?} {answer:?}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Nothing leads through a hidden module when a unit is compared with its interface: no type,
/// module type or module in it or behind an alias of it is what it is outside
/// (compiler/ml/includemod.ml:280). A path is itself, by whatever alias that is shown it is
/// written, and a hidden module that is wanted is missing. The verdicts are OCaml's.
/// The new checker alone: a debug build of today's stops at an alias of a hidden module ("an
/// alias has components of its own", types/typecore.rs).
#[test]
fn nothing_expands_through_a_hidden_module() {
    let module = "@internal.local module A = {type u = int\ntype w = K | L(int)\ntype b\nmodule type T = {let x: int}\nmodule type N = T\nmodule type Q = Dep.Z\nmodule C = {type q = string\nmodule type T = {let x: int}}\nmodule D = C\nmodule I = Dep\nlet z: u = 1\nexternal mk: int => b = \"%identity\"}\n";
    let alias = "@internal.local module A = Dep\n";
    let more = "@internal.local module A = {type u = int\ntype v = {a: int}\ntype w = K | L(int)\ntype b\nmodule type T = {let x: int}\nmodule type N = T\nmodule C = {let y = 1\ntype q = string\nmodule type T = {let x: int}}\nexception E(int)\nlet z: u = 1\nexternal mk: int => b = \"%identity\"}\n";
    let wide = "@internal.local module A = {type u = int\ntype p = private int\ntype g<'a> = array<'a>\ntype g2<'a> = g<'a>\ntype i = [#a]\ntype q = private [> #a]\nmodule type T = {let x: int}\nmodule type N = T\nexternal mk: int => p = \"%identity\"\nexternal mo: int => i = \"%identity\"}\n";
    let mut wrong = Vec::new();
    for (hidden, interface, body, expected) in [
        (
            module,
            "module type R\nmodule type S = R",
            "module type R = A.T\nmodule type S = A.T",
            Accepted,
        ),
        (
            module,
            "module type R\nmodule type S = R",
            "module B = A\nmodule type R = A.T\nmodule type S = B.T",
            Accepted,
        ),
        (
            module,
            "module type R\nmodule type S = R",
            "module B = A\nmodule type R = B.T\nmodule type S = A.T",
            Accepted,
        ),
        (
            module,
            "module type R\nmodule type S = R",
            "module type R = A.T\nmodule type S = A.N",
            Refused,
        ),
        (
            module,
            "module type R\nmodule type S = R",
            "module type R = A.C.T\nmodule type S = A.D.T",
            Refused,
        ),
        (
            module,
            "module type R\nmodule type S = R",
            "module B = A\nmodule type R = A.D.T\nmodule type S = B.D.T",
            Accepted,
        ),
        (
            module,
            "module type R\nmodule type S = R",
            "module type R = A.C.T\nmodule type S = A.T",
            Refused,
        ),
        (
            module,
            "module type R\nmodule type S = R",
            "module B = A.D\nmodule type R = A.D.T\nmodule type S = B.T",
            Accepted,
        ),
        (
            module,
            "module type R\nmodule type S = R",
            "module B = A.C\nmodule type R = A.D.T\nmodule type S = B.T",
            Refused,
        ),
        (
            module,
            "module type R\nmodule type S = R",
            "module B = A.C\nmodule type R = A.C.T\nmodule type S = B.T",
            Accepted,
        ),
        (
            module,
            "module type R\nmodule type S = R",
            "module type R = A.I.S\nmodule type S = Dep.S",
            Refused,
        ),
        (
            module,
            "module type R\nmodule type S = R",
            "module type R = A.I.S\nmodule type S = A.I.S",
            Accepted,
        ),
        (
            module,
            "module type R\nmodule type S = R",
            "module B = A.I\nmodule type R = B.S\nmodule type S = A.I.S",
            Accepted,
        ),
        (
            module,
            "module type R\nmodule type S = R",
            "open A\nmodule type R = T\nmodule type S = A.T",
            Accepted,
        ),
        (
            module,
            "module type R\nmodule type S = R",
            "module type R = A.Q\nmodule type S = A.Q",
            Accepted,
        ),
        (module, "module type S", "module type S = A.Q", Accepted),
        (module, "module type S = {}", "module type S = A.Q", Refused),
        (
            alias,
            "module type R\nmodule type S = R",
            "module type R = A.S\nmodule type S = A.S",
            Accepted,
        ),
        (
            alias,
            "module type R\nmodule type S = R",
            "module type R = A.S\nmodule type S = Dep.S",
            Refused,
        ),
        (
            alias,
            "module type S = Dep.S",
            "module type S = A.S",
            Refused,
        ),
        (
            alias,
            "module type S = Dep.Z",
            "module type S = A.Z",
            Refused,
        ),
        (
            alias,
            "module type R\nmodule type S = R",
            "module type R = A.I.S\nmodule type S = A.I.S",
            Accepted,
        ),
        (
            alias,
            "module type R\nmodule type S = R",
            "module type R = A.I.S\nmodule type S = Dep.I.S",
            Refused,
        ),
        (
            alias,
            "module type R\nmodule type S = R",
            "module type R = A.J.S\nmodule type S = A.I.S",
            Refused,
        ),
        (
            alias,
            "module type R\nmodule type S = R",
            "module B = A\nmodule type R = B.J.S\nmodule type S = A.J.S",
            Accepted,
        ),
        (
            alias,
            "module type R\nmodule type S = R",
            "module B = A.I\nmodule type R = B.S\nmodule type S = A.I.S",
            Accepted,
        ),
        (
            "",
            "module type R\nmodule type S = R",
            "@internal.local module A = Dep\n@internal.local module A2 = Dep\nmodule type R = A.S\nmodule type S = A2.S",
            Refused,
        ),
        (
            "",
            "module type R\nmodule type S = R",
            "@internal.local module A = Dep\n@internal.local module A2 = A\nmodule type R = A.S\nmodule type S = A2.S",
            Refused,
        ),
        (
            alias,
            "module type R\nmodule type S = R",
            "open A\nmodule type R = S\nmodule type S = Dep.S",
            Refused,
        ),
        (
            alias,
            "module type R\nmodule type S = R",
            "open A\nmodule type R = Z\nmodule type S = A.Z",
            Accepted,
        ),
        (
            "",
            "module type R\nmodule type S = R",
            "module type V = {let x: int}\nmodule type R = V\nmodule type S = R",
            Accepted,
        ),
        (
            module,
            "module type M = {module type S}",
            "module type M = {module type S = A.T}",
            Refused,
        ),
        (
            module,
            "module type R\nmodule type M = {module type S = R}",
            "module type R = A.T\nmodule type M = {module type S = A.T}",
            Accepted,
        ),
        (
            module,
            "module type R\nmodule type M = {module type S = R\nmodule type P = S}",
            "module type R = A.T\nmodule type M = {module type S = A.T\nmodule type P = A.T}",
            Accepted,
        ),
        (
            module,
            "module type R\nmodule type M = {module type S = R\nmodule type P = S}",
            "module type R = A.T\nmodule type M = {module type S = A.T\nmodule type P = A.C.T}",
            Refused,
        ),
        (
            module,
            "type t\nlet x: t",
            "module B = A\ntype t = A.u\nlet x: B.u = 1",
            Accepted,
        ),
        (
            module,
            "type t\nlet x: t",
            "module B = A\ntype t = A.w\nlet x = B.K",
            Accepted,
        ),
        (
            module,
            "type t\nlet x: t",
            "module B = A\ntype t = B.u\nlet x: B.u = 1",
            Accepted,
        ),
        (
            module,
            "type t\nlet x: t",
            "open A\ntype t = A.u\nlet x: u = 1",
            Accepted,
        ),
        (
            module,
            "type t\nlet x: t",
            "type t = A.D.q\nlet x: A.C.q = \"\"",
            Refused,
        ),
        (
            module,
            "type t\nlet x: t",
            "type t = A.D.q\nlet x: A.D.q = \"\"",
            Accepted,
        ),
        (
            module,
            "type t\nlet x: t",
            "module B = A.C\ntype t = B.q\nlet x: A.C.q = \"\"",
            Accepted,
        ),
        (
            alias,
            "type t\nlet x: t",
            "type t = A.t\nlet x: A.t = 1",
            Accepted,
        ),
        (
            alias,
            "type t\nlet x: t",
            "type t = A.t\nlet x: Dep.t = 1",
            Refused,
        ),
        (alias, "type t = Dep.t", "type t = A.t", Refused),
        (alias, "type t = Dep.v", "type t = A.v", Refused),
        (alias, "let x: Dep.v", "let x = A.V", Refused),
        (alias, "let x: Dep.t", "let x: A.t = 1", Refused),
        (alias, "let x: int", "let x: A.t = 1", Refused),
        (alias, "let x: Dep.t", "let x = A.k", Refused),
        (alias, "let x: Dep.t", "open A\nlet x = k", Refused),
        (alias, "let x: Dep.t", "open A\nlet x: t = 1", Refused),
        (
            alias,
            "let x: Dep.t",
            "module B = A.I\nlet x: B.t = 1",
            Refused,
        ),
        (
            alias,
            "type t = Dep.v = V | W(int)",
            "type t = A.v = V | W(int)",
            Refused,
        ),
        (
            alias,
            "type t = V | W(int)",
            "type t = A.v = V | W(int)",
            Accepted,
        ),
        (
            module,
            "type t = K | L(int)",
            "type t = A.w = K | L(int)",
            Accepted,
        ),
        (
            "",
            "type v = int",
            "module M = {@internal.local module A = {type u = int\nmodule type T = {let x: int}}\ntype t = A.u\nmodule type S = A.T\nmodule B = A\nlet x: t = 1}\ntype v = M.t",
            Refused,
        ),
        (
            "",
            "type v\nlet x: v",
            "module M = {@internal.local module A = {type u = int\nmodule type T = {let x: int}}\ntype t = A.u\nmodule type S = A.T\nmodule B = A\nlet x: t = 1}\ntype v = M.t\nlet x = M.x",
            Accepted,
        ),
        (
            "",
            "module type P = {let x: int}",
            "module M = {@internal.local module A = {type u = int\nmodule type T = {let x: int}}\ntype t = A.u\nmodule type S = A.T\nmodule B = A\nlet x: t = 1}\nmodule type P = M.S",
            Refused,
        ),
        (
            "",
            "module N: {let x: int}",
            "module M = {@internal.local module A = {type u = int\nmodule type T = {let x: int}}\ntype t = A.u\nmodule type S = A.T\nmodule B = A\nlet x: t = 1}\nmodule N = M",
            Refused,
        ),
        (
            "",
            "module W: {}",
            "module M = {@internal.local module A = Dep\nmodule B = A\nlet y = 1}\nmodule W = M.B",
            Refused,
        ),
        (
            "",
            "module W: {}",
            "module M = {@internal.local module A = Dep\nmodule B = A\nlet y = 1}\nmodule V = M\nmodule W = V.B",
            Refused,
        ),
        (
            "",
            "module W: {let y: int}",
            "module M = {@internal.local module A = Dep\nlet y = 1}\nmodule V = M\nmodule W = V",
            Accepted,
        ),
        (wide, "let x: array<int>", "let x: A.g<int> = [1]", Refused),
        (wide, "let x: array<int>", "let x: A.g2<int> = [1]", Refused),
        (
            wide,
            "type t\nlet x: t",
            "module B = A\ntype t = A.g2<int>\nlet x: B.g2<int> = [1]",
            Accepted,
        ),
        (
            wide,
            "type t<'a>\nlet x: t<int>",
            "module B = A\ntype t<'a> = A.g2<'a>\nlet x: B.g2<int> = [1]",
            Accepted,
        ),
        (
            wide,
            "type t<'a>\nlet x: t<string>",
            "module B = A\ntype t<'a> = A.g2<'a>\nlet x: B.g2<int> = [1]",
            Refused,
        ),
        (wide, "type t = private int", "type t = A.p", Refused),
        (
            wide,
            "type t = private int",
            "type t = private A.p",
            Refused,
        ),
        (wide, "let x: int", "let x: A.p = A.mk(1)", Refused),
        (
            wide,
            "type t = private int\nlet x: t",
            "type t = private A.p\nlet x = A.mk(1)",
            Refused,
        ),
        (
            wide,
            "type t = private int",
            "type t = private A.u",
            Refused,
        ),
        (wide, "type t = private [> #a]", "type t = A.q", Refused),
        (
            wide,
            "module type Q\nmodule type X = {module type S = Q}",
            "module type Q = A.T\nmodule type R = A.T\nmodule type X = {module type S = R}",
            Accepted,
        ),
        (
            wide,
            "module type Q\nmodule type X = {module type S = Q}",
            "module type Q = A.N\nmodule type R = A.N\nmodule type X = {module type S = R}",
            Accepted,
        ),
        (
            wide,
            "module type Q\nmodule type X = {module type S = Q}",
            "module type Q = A.N\nmodule type R = A.T\nmodule type X = {module type S = R}",
            Refused,
        ),
        (
            wide,
            "module type Q\nmodule type X = {module type S = Q}",
            "module type Q = A.T\nmodule type R = A.T\nmodule type R2 = R\nmodule type X = {module type S = R2}",
            Accepted,
        ),
        (
            wide,
            "module type X = {module type S = {let x: int}}",
            "module type R = A.T\nmodule type X = {module type S = R}",
            Refused,
        ),
        (
            wide,
            "module type X = {module type S = {let x: int}}",
            "module type R = A.T\nmodule type R2 = R\nmodule type X = {module type S = R2}",
            Refused,
        ),
        (
            wide,
            "let f: array<int> => array<int>",
            "let f = (x: A.g<int>) => {let y: array<int> = x\ny}",
            Refused,
        ),
        (
            wide,
            "let f: array<int> => array<int>",
            "let f = (x: A.g2<int>) => {let y: array<int> = x\ny}",
            Refused,
        ),
        (
            wide,
            "type b<'a> = {mutable v: 'a}\nlet x: b<array<int>>",
            "type b<'a> = {mutable v: 'a}\nlet x: b<A.g<int>> = {v: [1]}",
            Refused,
        ),
        (
            wide,
            "let f: int => int",
            "let f = (x: A.u) => {let y: int = x\ny}",
            Refused,
        ),
        (
            wide,
            "let f: array<int> => array<int>",
            "external k: (A.g<int>, array<int>) => int = \"k\"\nlet f = x => {let y: array<int> = x\nlet z: A.g<int> = x\nlet w = [x, y, z]\ny}",
            Refused,
        ),
        (
            wide,
            "let f: (array<int>, int) => int",
            "let f = (x: A.g<int>, i) => switch x {| [a] => a | _ => i}",
            Refused,
        ),
        (
            wide,
            "let f: (array<int>, int) => int",
            "let f = (x: A.g2<int>, i) => switch x {| [a] => a | _ => i}",
            Refused,
        ),
        (
            wide,
            "type b<'a> = {mutable v: 'a}\nlet x: b<array<int>>",
            "type b<'a> = {mutable v: 'a}\nlet x: b<A.g<int>> = {v: [1]}\nlet _ = (x.v: array<int>)",
            Refused,
        ),
        (
            wide,
            "type b<'a> = {mutable v: 'a}\nlet x: b<array<int>>",
            "type b<'a> = {mutable v: 'a}\nlet x: b<A.g2<int>> = {v: [1]}\nlet _ = {let y: array<int> = x.v\ny}",
            Refused,
        ),
        (
            wide,
            "let x: array<int>",
            "let x: A.g<int> = [1]\nlet _ = switch x {| [a] => a | _ => 0}",
            Refused,
        ),
        (
            wide,
            "type b<'a> = {mutable v: 'a}\nlet x: b<int>",
            "type b<'a> = {mutable v: 'a}\nlet x: b<A.u> = {v: 1}\nlet _ = (x.v: int)",
            Refused,
        ),
        (
            wide,
            "let f: array<int> => int",
            "let f = (x: A.g<int>) => switch x {| [a] => a | _ => 0}\nlet _ = f([1])",
            Refused,
        ),
        // What a hidden module writes out, or names of another unit, is reached before the
        // module that leads there is told as missing.
        (
            module,
            "module D: {module type T = {let x: int}}",
            "module D = A",
            Refused,
        ),
        (
            module,
            "module D: {module type N = {let x: int}}",
            "module D = A",
            Refused,
        ),
        (
            module,
            "module D: {module type Q = Dep.Z}",
            "module D = A",
            Refused,
        ),
        (
            module,
            "module D: {module type Q = {let one: int}}",
            "module D = A",
            Refused,
        ),
        (
            module,
            "module D: {module type T = {let x: int}}",
            "module B = A\nmodule D = B",
            Refused,
        ),
        (
            module,
            "module D: {module type T = {let x: int}}",
            "module D = A.C",
            Refused,
        ),
        (
            module,
            "module D: {module type T = {let x: int}}",
            "module D = A.D",
            Refused,
        ),
        (
            module,
            "module O: {module D: {module type T = {let x: int}}}",
            "module O = {module D = A}",
            Refused,
        ),
        (module, "module D: {module type T}", "module D = A", Refused),
        (
            module,
            "module D: {module C: {module type T = {let x: int}}}",
            "module D = A",
            Refused,
        ),
        (module, "module A: {}", "let x = 1", Refused),
        (module, "let q: string\nmodule A: {}", "let q = 1", Refused),
        (module, "module A = Dep", "let x = 1", Refused),
        (
            "",
            "type t = int\nmodule type S = {let x: int}\nlet x: int",
            "module V = {type u = int\nmodule type T = {let x: int}}\n@internal.local module A = {type u = int}\nmodule B = V\ntype t = B.u\nmodule type S = B.T\nlet x: V.u = 1",
            Accepted,
        ),
        (
            "",
            "type t = int\nlet x: int",
            "%%private(let k = 1)\ntype u = int\ntype t = u\nlet x: t = k",
            Accepted,
        ),
        (
            module,
            "let x: int\nlet y: int",
            "let x: int = 1\nlet y = {let z: A.u = 2\n(z :> int)}",
            Accepted,
        ),
        (
            module,
            "let f: int => int",
            "let f = (x: int) => {let y: A.u = x\ny}",
            Refused,
        ),
        (
            module,
            "let f: int => int",
            "let f = x => {let _: A.u = x\nx}",
            Refused,
        ),
        (
            module,
            "let f: int => int",
            "let f = (x: A.u) => {let _: int = x\nx}",
            Refused,
        ),
        (
            more,
            "module type S = {let x: int}",
            "module type S = A.T",
            Refused,
        ),
        (
            more,
            "module type R = {let x: int}",
            "module type S = A.T\nmodule type R = S",
            Refused,
        ),
        (
            more,
            "module type S = {let x: int}",
            "module type S = A.N",
            Refused,
        ),
        (
            more,
            "module type S = {let x: int}",
            "module type S = A.C.T",
            Refused,
        ),
        (
            more,
            "module M: {module type S = {let x: int}}",
            "module M = {module type S = A.T}",
            Refused,
        ),
        (
            more,
            "module type M = {module type S = {let x: int}}",
            "module type M = {module type S = A.T}",
            Refused,
        ),
        (
            more,
            "module type S = {let x: int}",
            "open A\nmodule type S = T",
            Refused,
        ),
        (more, "module type S", "module type S = A.T", Accepted),
        (
            more,
            "module B: {}\nmodule type S = {let x: int}",
            "module B = A\nmodule type S = B.T",
            Refused,
        ),
        (
            more,
            "module type S = {let x: int}",
            "module B = A\nmodule type S = B.T",
            Refused,
        ),
        (
            more,
            "module type R = {let x: int}\nmodule type S = R",
            "module type R = {let x: int}\nmodule type S = A.T",
            Refused,
        ),
        (
            more,
            "module type R\nmodule type S = R",
            "module type R = A.T\nmodule type S = A.T",
            Accepted,
        ),
        (
            more,
            "module type R\nmodule type S = R",
            "module type R = A.T\nmodule type S = R",
            Accepted,
        ),
        (more, "type t = int", "type t = A.u", Refused),
        (more, "type t", "type t = A.u", Accepted),
        (more, "let x: int", "let x: A.u = 1", Refused),
        (more, "let x: int", "let x = A.z", Refused),
        (
            more,
            "module M: {let x: int}",
            "module M = {let x = A.z}",
            Refused,
        ),
        (
            more,
            "type t = int\nlet x: t",
            "type t = A.u\nlet x: t = 1",
            Refused,
        ),
        (
            more,
            "type t\nlet x: t",
            "type t = A.u\nlet x: A.u = 1",
            Accepted,
        ),
        (
            more,
            "type t\nlet x: t",
            "type t = A.w\nlet x = A.K",
            Accepted,
        ),
        (
            more,
            "type t\nlet x: t",
            "type t = A.b\nlet x = A.mk(1)",
            Accepted,
        ),
        (
            more,
            "type t = K | L(int)",
            "type t = A.w = K | L(int)",
            Accepted,
        ),
        (more, "type t = P(int)", "type t = P(A.u)", Refused),
        (more, "type t = {f: int}", "type t = {f: A.u}", Refused),
        (more, "exception X(int)", "exception X(A.u)", Refused),
        (more, "type t = private int", "type t = A.u", Refused),
        (
            more,
            "type t = private int",
            "type t = private A.u",
            Refused,
        ),
        (more, "type t = string", "type t = A.C.q", Refused),
        (more, "type t = int", "module B = A\ntype t = B.u", Refused),
        (
            more,
            "type t = string",
            "module B = A.C\ntype t = B.q",
            Refused,
        ),
        (
            more,
            "module B: {}\ntype t = string",
            "module B = A.C\ntype t = B.q",
            Refused,
        ),
        (
            more,
            "let x: array<int>",
            "let x: array<A.u> = [1]",
            Refused,
        ),
        (
            more,
            "module type S = {let x: int}",
            "module type S = {let x: A.u}",
            Refused,
        ),
        (
            more,
            "module type S = {type t = int}",
            "module type S = {type t = A.u}",
            Refused,
        ),
        (
            more,
            "module M: {type t = int}",
            "module M = {type t = A.u}",
            Refused,
        ),
        (more, "module M: {let y: int}", "module M = A.C", Refused),
        (more, "type t = [#a]", "type t = A.C.q", Refused),
        (
            more,
            "external f: int => int = \"%identity\"",
            "external f: A.u => int = \"%identity\"",
            Refused,
        ),
        (
            more,
            "let f: int => int",
            "external f: A.u => int = \"%identity\"",
            Refused,
        ),
        (
            "",
            "module M: {type t = int}",
            "module M = {@internal.local module A = {type u = int}\ntype t = A.u}",
            Refused,
        ),
        (
            "",
            "module M: {let x: int}",
            "module M = {@internal.local module A = {type u = int}\nlet x: A.u = 1}",
            Refused,
        ),
        (
            "",
            "module M: {module type S = {let x: int}}",
            "module M = {@internal.local module A = {module type T = {let x: int}}\nmodule type S = A.T}",
            Refused,
        ),
        // Two spellings of one hidden path are one type or module type.
        (
            "",
            "type t\ntype s = t",
            "@internal.local module D = Dep\nmodule G = D\ntype t = G.u\ntype s = D.u",
            Accepted,
        ),
        (
            "",
            "type t\ntype s = t",
            "@internal.local module D = Dep\nmodule G = D\ntype t = D.u\ntype s = G.u",
            Accepted,
        ),
        (
            "",
            "type t\ntype s = t",
            "@internal.local module D = Dep\nmodule G = D\ntype t = G.u\ntype s = D.v",
            Refused,
        ),
        (
            "",
            "type t = int\ntype s = t",
            "@internal.local module D = Dep\nmodule G = D\ntype t = G.u\ntype s = D.u",
            Refused,
        ),
        (
            "",
            "type t\ntype s = t",
            "@internal.local module D = Dep\nmodule G = D\ntype t = G.M.w\ntype s = D.M.w",
            Accepted,
        ),
        (
            "",
            "type t\ntype s = t",
            "@internal.local module D = Dep\nmodule G = D.M\nmodule K = D\ntype t = G.w\ntype s = K.M.w",
            Accepted,
        ),
        (
            "",
            "type t\nlet x: t\nlet y: t",
            "@internal.local module D = Dep\nmodule G = D\ntype t = G.u\nlet x: D.u = 1\nlet y: G.u = 2",
            Accepted,
        ),
        (
            "",
            "type t\nlet x: t",
            "@internal.local module D = Dep\nmodule G = D\ntype t = G.u\nlet x: Dep.u = 1",
            Refused,
        ),
        (
            "",
            "module type S\nmodule type R = S",
            "@internal.local module A = {type u = int\nmodule type T = {let x: int}\nmodule B = {type w = u}}\n@internal.local module D = A\nmodule G = D\nmodule type S = G.T\nmodule type R = D.T",
            Accepted,
        ),
        (
            "",
            "type t\ntype s = t",
            "@internal.local module A = {type u = int\nmodule type T = {let x: int}\nmodule B = {type w = u}}\nmodule D = A.B\nmodule G = D\ntype t = G.w\ntype s = D.w",
            Accepted,
        ),
        (
            "",
            "type t\ntype s = t",
            "@internal.local module A = {type u = int\nmodule type T = {let x: int}\nmodule B = {type w = u}}\n@internal.local module D = A\nmodule G = D\nmodule K = G\ntype t = G.u\ntype s = K.u",
            Accepted,
        ),
    ] {
        let mut library = Library::new(&[]);
        let interface_of_dep = "type t = int\ntype v = V | W(int)\nlet k: t\nmodule type S = {let x: int}\nmodule type Z\nmodule I: {type t = int\nmodule type S = {let x: int}}\nmodule J = I\ntype u = int\nmodule M: {type w = int}";
        library
            .add_interface("Dep", interface_of_dep, &old_options())
            .expect("accepted");
        library
            .add_interface("Case", interface, &old_options())
            .expect("accepted");
        let implementation = format!("{hidden}{body}");
        let (arena, structure) = parsed(&implementation);
        let unit = Unit {
            has_interface: true,
            ..unit_of(&arena, &structure)
        };
        let mut side = library.worker();
        // Twice: the types are what they were after the first time.
        for _ in 0..2 {
            let checked = side.worker.check_unit(&unit, &mut side.units);
            let answer = checked.map(|_| ());
            side.worker.reset();
            let same = match expected {
                Accepted => answer == Ok(()),
                _ => answer == Err(Stop::Error),
            };
            if !same {
                wrong.push(format!(
                    "{interface}\n / {implementation}\n  {expected:?} {answer:?}"
                ));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A structure has one module of a name, hidden or included ones too, and no exception of it:
/// a path from the unit leads to one module (`rows::coercion`).
#[test]
fn a_module_that_an_alias_leads_to_is_not_bound_again() {
    let mut wrong = Vec::new();
    for (interface, implementation) in [
        (
            "module M: {module B: {let x: int}}",
            "module M = {module A = {let y = 2\nlet x = 1}\nmodule B = A\nmodule A = {let x = 9}}",
        ),
        (
            "module M: {module B: {let x: int}\nmodule A: {let x: int}}",
            "module M = {module A = {let y = 2\nlet x = 1}\nmodule B = A\nmodule A = {let x = 9}}",
        ),
        (
            "module N: {module B: {let x: int}}",
            "module M = {module A = {let y = 2\nlet x = 1}\nmodule B = A}\nmodule N = M\nmodule M = {module A = {let x = 9}}",
        ),
        (
            "module B: {let x: int}",
            "module A = {let y = 2\nlet x = 1}\nmodule B = A\nmodule A = {let x = 9}",
        ),
        (
            "module M: {module B: {let x: int}}",
            "module I = {module A = {let x = 9}}\nmodule M = {module A = {let y = 2\nlet x = 1}\nmodule B = A\ninclude I}",
        ),
        (
            "module M: {module B: {let x: int}}",
            "module M = {@internal.local module A = {let x = 9}\nmodule A = {let y = 2\nlet x = 1}\nmodule B = A}",
        ),
        (
            "module M: {module B: {let x: int}}",
            "module M = {module A = {let y = 2\nlet x = 1}\nmodule B = A\n@internal.local module A = {let x = 9}}",
        ),
        (
            "module M: {module B: {let x: int}}",
            "@internal.local module M = {module A = {let x = 9}}\nmodule M = {module A = {let y = 2\nlet x = 1}\nmodule B = A}",
        ),
        (
            "module M: {module B: {let x: int}}",
            "module M = {module A = {let y = 2\nlet x = 1}\nmodule B = A}\n@internal.local module M = {module A = {let x = 9}}",
        ),
        (
            "module N: {module B: {let x: int}}",
            "module M = {module A = {let y = 2\nlet x = 1}\nmodule B = A}\nmodule N = M\n@internal.local module M = {module A = {let x = 9}}",
        ),
        (
            "module M: {module B: {let x: int}}",
            "module M = {module A = {let y = 2\nlet x = 1}\nexception A(int)\nmodule B = A}",
        ),
        (
            "module M: {module B: {let x: int}}",
            "module M = {exception A(int)\nmodule A = {let y = 2\nlet x = 1}\nmodule B = A}",
        ),
    ] {
        let (verdict, answer) = verdict(interface, implementation);
        // An `include` is declined yet.
        let known = match implementation.contains("include") {
            true => matches!(answer, Some(Ok(Err(Stop::Declined(Declined::Include))))),
            false => matches!(answer, Some(Ok(Err(Stop::Error)))),
        };
        if verdict != Refused || !known {
            wrong.push(format!(
                "{interface}\n / {implementation}\n  {verdict:?} {answer:?}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Which module an alias leads to, through a module type of another unit: an alias in it
/// that starts at a unit leads to one module; a module whose type is found through such an
/// alias is still one for each module of the module type.
#[test]
fn an_inclusion_knows_the_module_an_alias_in_a_module_type_leads_to() {
    let low = "module type T = {type t = C}\nmodule M = {type t = C}";
    let mid = "module type S = {module I = Low.M}
module W: S = {module I = Low.M}
module V: S = {module I = Low.M}
module type R = {module L = Low\nmodule K: L.T}
module X: R = {module L = Low\nmodule K = {type t = C}}
module Y: R = {module L = Low\nmodule K = {type t = C}}
module Wi = W.I\nmodule Vi = V.I
module Xk = X.K\nmodule Yk = Y.K";
    for (interface, implementation, expected) in [
        ("module J: {type t = C}", "module J = Mid.Wi", Accepted),
        ("module J = Mid.Vi", "module J = Mid.Wi", Accepted),
        ("module J = Mid.Yk", "module J = Mid.Xk", Refused),
        ("module J = Mid.Xk", "module J = Mid.Xk", Accepted),
    ] {
        let library = Library::new(&[("Low", low), ("Mid", mid)]);
        let (verdict, answer) = verdict_in(library, interface, implementation);
        let answer = match answer {
            Some(Ok(Ok(()))) => Accepted,
            Some(Ok(Err(Stop::Error))) => Refused,
            answer => panic!("{interface} / {implementation}: {answer:?}"),
        };
        assert_eq!(
            (verdict, answer),
            (expected, expected),
            "{interface} / {implementation}"
        );
    }
}

/// What a module type declares has one row for each module of it, also when an alias of
/// another unit leads there: no such type is taken for another. An alias in the module type
/// that starts at a unit leads to one module, whose types are known. With what OCaml says
/// of each user, below `Mid` and `Low`.
#[test]
fn an_alias_of_another_unit_keeps_modules_of_one_module_type_apart() {
    let low = "module type T = {type t = C}\nmodule M = {type t = C\nmodule N = {type t = C}}";
    let mut wrong = Vec::new();
    for (mid, user, accepted) in [
        (
            // aliases
            "module type S = {module J: {type t = C}}\nmodule W: S = {module J = {type t = C}}\nmodule V: S = {module J = {type t = C}}\nmodule Kj = W.J\nmodule Kv = V.J",
            "let a = [Mid.Kj.C, Mid.Kv.C]",
            false,
        ),
        (
            // one alias
            "module type S = {module J: {type t = C}}\nmodule W: S = {module J = {type t = C}}\nmodule V: S = {module J = {type t = C}}\nmodule Kj = W.J\nmodule Kv = V.J",
            "let a = [Mid.Kj.C, Mid.Kj.C]",
            true,
        ),
        (
            // alias and path
            "module type S = {module J: {type t = C}}\nmodule W: S = {module J = {type t = C}}\nmodule V: S = {module J = {type t = C}}\nmodule Kj = W.J\nmodule Kv = V.J",
            "let a = [Mid.Kj.C, Mid.V.J.C]",
            false,
        ),
        (
            // same by path
            "module type S = {module J: {type t = C}}\nmodule W: S = {module J = {type t = C}}\nmodule V: S = {module J = {type t = C}}\nmodule Kj = W.J\nmodule Kv = V.J",
            "let a = [Mid.Kj.C, Mid.W.J.C]",
            true,
        ),
        (
            // two deep
            "module type S = {module I: {module J: {type t = C}}}\nmodule W: S = {module I = {module J = {type t = C}}}\nmodule V: S = {module I = {module J = {type t = C}}}\nmodule Kj = W.I.J\nmodule Kv = V.I.J",
            "let a = [Mid.Kj.C, Mid.Kv.C]",
            false,
        ),
        (
            // two aliases deep
            "module type S = {module I: {module J: {type t = C}}}\nmodule W: S = {module I = {module J = {type t = C}}}\nmodule V: S = {module I = {module J = {type t = C}}}\nmodule A = W.I\nmodule B = V.I\nmodule Kj = A.J\nmodule Kv = B.J",
            "let a = [Mid.Kj.C, Mid.Kv.C]",
            false,
        ),
        (
            // open
            "module type S = {module J: {type t = C}}\nmodule W: S = {module J = {type t = C}}\nmodule V: S = {module J = {type t = C}}\nmodule Kj = W.J\nmodule Kv = V.J",
            "let a = {open Mid.Kj\nC}\nlet b = {open Mid.Kv\n[a, C]}",
            true,
        ),
        (
            // open same
            "module type S = {module J: {type t = C}}\nmodule W: S = {module J = {type t = C}}\nmodule V: S = {module J = {type t = C}}\nmodule Kj = W.J\nmodule Kv = V.J",
            "let a = {open Mid.Kj\nC}\nlet b = {open Mid.Kj\n[a, C]}",
            true,
        ),
        (
            // open in Mid
            "module type S = {module J: {type t = C}}\nmodule W: S = {module J = {type t = C}}\nmodule V: S = {module J = {type t = C}}\nmodule Kj = {open W\nmodule K = J}\nmodule Kv = {open V\nmodule K = J}",
            "let a = [Mid.Kj.K.C, Mid.Kv.K.C]",
            false,
        ),
        (
            // include
            "module type S = {module J: {type t = C}}\nmodule W: S = {module J = {type t = C}}\nmodule V: S = {module J = {type t = C}}\nmodule A = {include W}\nmodule B = {include V}\nmodule Kj = A.J\nmodule Kv = B.J",
            "let a = [Mid.Kj.C, Mid.Kv.C]",
            false,
        ),
        (
            // include same
            "module type S = {module J: {type t = C}}\nmodule W: S = {module J = {type t = C}}\nmodule V: S = {module J = {type t = C}}\nmodule A = {include W}\nmodule B = {include W}\nmodule Kj = A.J\nmodule Kv = B.J",
            "let a = [Mid.Kj.C, Mid.Kv.C]",
            true,
        ),
        (
            // functor
            "module type S = {module J: {type t = C}}\nmodule W: S = {module J = {type t = C}}\nmodule V: S = {module J = {type t = C}}\nmodule F = (X: {}): S => {module J = {type t = C}}\nmodule A = F({})\nmodule B = F({})\nmodule Kj = A.J\nmodule Kv = B.J",
            "let a = [Mid.Kj.C, Mid.Kv.C]",
            false,
        ),
        (
            // functor same
            "module type S = {module J: {type t = C}}\nmodule W: S = {module J = {type t = C}}\nmodule V: S = {module J = {type t = C}}\nmodule F = (X: {}): S => {module J = {type t = C}}\nmodule A = F({})\nmodule Kj = A.J\nmodule Kv = A.J",
            "let a = [Mid.Kj.C, Mid.Kv.C]",
            true,
        ),
        (
            // leads out
            "module type S = {module I = Low.M}\nmodule W: S = {module I = Low.M}\nmodule V: S = {module I = Low.M}\nmodule Kj = W.I\nmodule Kv = V.I",
            "let a = [Mid.Kj.C, Mid.Kv.C]",
            true,
        ),
        (
            // sibling
            "module type S = {module J: {type t = C}\nmodule I = J}\nmodule W: S = {module J = {type t = C}\nmodule I = J}\nmodule V: S = {module J = {type t = C}\nmodule I = J}\nmodule Kj = W.I\nmodule Kv = V.I",
            "let a = [Mid.Kj.C, Mid.Kv.C]",
            false,
        ),
        (
            // leads out deeper
            "module type S = {module I = Low.M}\nmodule W: S = {module I = Low.M}\nmodule V: S = {module I = Low.M}\nmodule Kj = W.I.N\nmodule Kv = V.I.N",
            "let a = [Mid.Kj.C, Mid.Kv.C]",
            true,
        ),
        (
            // type of a unit
            "module type S = {module I: Low.T}\nmodule W: S = {module I = {type t = C}}\nmodule V: S = {module I = {type t = C}}\nmodule Kj = W.I\nmodule Kv = V.I",
            "let a = [Mid.Kj.C, Mid.Kv.C]",
            false,
        ),
        (
            // type through an alias
            "module Q = Low\nmodule type S = {module I: Q.T}\nmodule W: S = {module I = {type t = C}}\nmodule V: S = {module I = {type t = C}}\nmodule Kj = W.I\nmodule Kv = V.I",
            "let a = [Mid.Kj.C, Mid.Kv.C]",
            false,
        ),
        (
            // one file
            "let x = 1",
            "module type S = {module J: {type t = C}}\nmodule W: S = {module J = {type t = C}}\nmodule V: S = {module J = {type t = C}}\nmodule Kj = W.J\nmodule Kv = V.J\nlet a = [Kj.C, Kv.C]",
            false,
        ),
        (
            // one file same
            "let x = 1",
            "module type S = {module J: {type t = C}}\nmodule W: S = {module J = {type t = C}}\nmodule V: S = {module J = {type t = C}}\nmodule Kj = W.J\nmodule Kv = V.J\nlet a = [Kj.C, W.J.C]",
            true,
        ),
    ] {
        let library = Library::new(&[("Low", low), ("Mid", mid)]);
        let _ = last();
        let registry = &library.registry;
        let (file, name) = ("User.res", "User");
        let compiled = compile_source_in_process(user, file, name, &both(), registry, false, None);
        let answer = last();
        // The ascription of a module of the unit itself has no form yet.
        let own = user.contains("module W: S");
        let as_expected = match &answer {
            Some(Ok(Ok(()))) => accepted && !own,
            Some(Ok(Err(Stop::Error))) => !accepted && !own,
            Some(Ok(Err(Stop::Declined(_)))) => own,
            _ => false,
        };
        if compiled.is_ok() != accepted || !as_expected {
            wrong.push(format!(
                "{mid}\n / {user}\n  {accepted} {} {answer:?}",
                compiled.is_ok()
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Two modules of one named module type are two modules, and so are those inside of them,
/// which have one row for both.
#[test]
fn modules_of_one_module_type_are_not_one() {
    for (interface, implementation, expected, answer) in [
        ("module N = Dep.X", "module N = Dep.X", Accepted, Ok(())),
        (
            "module N = Dep.X",
            "module N = Dep.Z",
            Refused,
            Err(Stop::Error),
        ),
        ("module N = Dep.W", "module N = Dep.X", Accepted, Ok(())),
        ("module N = Dep.X.Y", "module N = Dep.X.Y", Accepted, Ok(())),
        (
            "module N = Dep.X.Y",
            "module N = Dep.Z.Y",
            Refused,
            Err(Stop::Error),
        ),
        ("module N = Far.N", "module N = Far.N", Accepted, Ok(())),
        (
            "module N = Far.N",
            "module N = Far.P",
            Refused,
            Err(Stop::Error),
        ),
    ] {
        let dep = "module type S = {module Y: {}}\nmodule X: S = {module Y = {}}\nmodule Z: S = {module Y = {}}\nmodule W = X";
        let found = verdict_in(
            Library::new(&[
                ("Dep", dep),
                ("Far", "module N = Dep.X.Y\nmodule P = Dep.Z.Y"),
            ]),
            interface,
            implementation,
        );
        assert_eq!(
            found,
            (expected, Some(Ok(answer))),
            "{interface} / {implementation}"
        );
    }
}

/// The types of a module are strengthened before they are compared: a private abbreviation
/// is a public one of itself (`strengthen_sig`, compiler/ml/mtype.ml:54-69).
#[test]
fn a_private_type_of_a_module_is_itself() {
    let mut wrong = Vec::new();
    for (interface, implementation, expected) in [
        (
            "module M: {type t = private int}\nmodule N: {type t = M.t}",
            "module M = {type t = private int}\nmodule N = M",
            Accepted,
        ),
        (
            "module M: {type t = private int}",
            "module M = {type t = private int}",
            Accepted,
        ),
        (
            "module M: {type t = int}",
            "module M = {type t = private int}",
            Refused,
        ),
        ("type t = int", "type t = private int", Refused),
        (
            "module M: {type t = private int\nmodule N: {type u}}\nmodule K: {module N: {type u = M.N.u}}",
            "module M = {type t = private int\nmodule N = {type u = private int}}\nmodule K = M",
            Accepted,
        ),
        (
            "module M: {type t = private [> #a]}\nmodule N: {type t = M.t}",
            "module M = {type t = private [> #a]}\nmodule N = M",
            Accepted,
        ),
        (
            "module N: {type t = private [> #a]}",
            "module M = {type t = private [> #a]}\nmodule N = M",
            Accepted,
        ),
        (
            "module N: {type t = private [> #a]}",
            "module M = {type t = private [> #a | #b]}\nmodule N = M",
            Accepted,
        ),
        (
            "module N: {type t = private [> #a | #b]}",
            "module M = {type t = private [> #a]}\nmodule N = M",
            Refused,
        ),
        (
            "module M: {type t = private A}\nmodule N: {type t = M.t}",
            "module M = {type t = private A}\nmodule N = M",
            Accepted,
        ),
        (
            "module N: {type t = A}",
            "module M = {type t = private A}\nmodule N = M",
            Refused,
        ),
        (
            "module M: {type t<'a> = private array<'a>}\nmodule N: {type t<'a> = M.t<'a>}",
            "module M = {type t<'a> = private array<'a>}\nmodule N = M",
            Accepted,
        ),
        (
            "module M: {type t<+'a> = private int}\nmodule N: {type t<+'a>}",
            "module M = {type t<+'a> = private int}\nmodule N = M",
            Accepted,
        ),
        (
            "module M: {type t = private int\ntype u = private t}\nmodule N: {type u = private int}",
            "module M = {type t = private int\ntype u = private t}\nmodule N = M",
            Accepted,
        ),
        (
            "module M: {type t = private {..\"a\": int}}\nmodule N: {type t = M.t}",
            "module M = {type t = private {..\"a\": int}}\nmodule N = M",
            Accepted,
        ),
        (
            "module N: {@immediate type t}",
            "module M = {type t = private int}\nmodule N = M",
            Accepted,
        ),
    ] {
        let answer = match expected {
            Accepted => Ok(()),
            Refused | NoInterface => Err(Stop::Error),
        };
        let found = verdict(interface, implementation);
        if found != (expected, Some(Ok(answer))) {
            wrong.push(format!(
                "{interface}\n / {implementation}\n  {found:?}, not {expected:?}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// `@warning` changes the warnings inside of a module or module type, on it and on what is
/// right of it, and not after it (compiler/ml/typemod.ml:728, 835, 924).
#[test]
fn a_module_type_has_the_warnings_of_its_attributes() {
    check_warnings(
        "-a+3",
        types_library,
        &[
            (
                "let x: int",
                "@deprecated(\"d\") type old = int\nmodule type S = {let x: old}\nlet x = 1",
                &["2:25-27 deprecated: old"],
            ),
            (
                "let x: int",
                "@deprecated(\"d\") type old = int\n@warning(\"-3\") module type S = {let x: old}\nlet x = 1",
                &[],
            ),
            (
                "let x: int",
                "@deprecated(\"d\") type old = int\n@warning(\"-3\") module type S = {let x: old}\nmodule type T = {let y: old}\nlet x = 1",
                &["3:25-27 deprecated: old"],
            ),
            (
                "let x: int",
                "@deprecated(\"d\") type old = int\nmodule type S = {@warning(\"-3\") module type T = {let x: old}\nlet y: old}\nlet x = 1",
                &["3:8-10 deprecated: old"],
            ),
            (
                "let x: int",
                "@deprecated(\"d\") type old = int\nmodule type S = {@warning(\"-3\") module type T\nlet y: old}\nlet x = 1",
                &["3:8-10 deprecated: old"],
            ),
            (
                "let x: int",
                "@deprecated(\"d\") type old = int\nmodule type U = {}\nmodule type S = {@warning(\"-3\") module type T = U\nlet y: old}\nlet x = 1",
                &["4:8-10 deprecated: old"],
            ),
            (
                "let x: int",
                "@deprecated(\"d\") type old = int\nmodule type U = {}\nmodule type S = {module type T = @warning(\"-3\") U\nlet y: old}\nlet x = 1",
                &["4:8-10 deprecated: old"],
            ),
            (
                "let x: int",
                "@deprecated(\"d\") type old = int\nmodule M = {}\nmodule type S = {@warning(\"-3\") module N = M\nlet y: old}\nlet x = 1",
                &["4:8-10 deprecated: old"],
            ),
            (
                "let x: int",
                "@deprecated(\"d\") type old = int\n@warning(\"-3\") module M = {let x: old = 1}\nlet y: old = 1\nlet x = 1",
                &["3:8-10 deprecated: old"],
            ),
            (
                "let x: int",
                "@deprecated(\"d\") type old = int\nmodule M = @warning(\"-3\") {let x: old = 1}\nlet y: old = 1\nlet x = 1",
                &["3:8-10 deprecated: old"],
            ),
        ],
    );
    // Today's has no scope for those of a module of a signature (835), and of a module type
    // where it is written out (728).
    check_warnings_as(
        "-a+3",
        types_library,
        &[
            (
                "let x: int",
                "@deprecated(\"d\") type old = int\nmodule type S = {@warning(\"-3\") module M: {let x: old}\nlet y: old}\nlet x = 1",
                &["3:8-10 deprecated: old"],
            ),
            (
                "let x: int",
                "@deprecated(\"d\") type old = int\nmodule type S = @warning(\"-3\") {let x: old}\nlet x = 1",
                &[],
            ),
            (
                "let x: int",
                "@deprecated(\"d\") type old = int\nmodule type S = {module M: @warning(\"-3\") {let x: old}\nlet y: old}\nlet x = 1",
                &["3:8-10 deprecated: old"],
            ),
        ],
        false,
    );
}

/// The warnings of each implementation against its interface, in order: the first line of
/// each, or only the names for those of an inclusion. All but those are compared with
/// today's too.
fn check_warnings(list: &str, library: fn() -> Library, cases: &[(&str, &str, &[&str])]) {
    check_warnings_as(list, library, cases, true);
}

/// [`check_warnings`], `todays` false for a list that today's checker answers otherwise than
/// OCaml.
fn check_warnings_as(
    list: &str,
    library: fn() -> Library,
    cases: &[(&str, &str, &[&str])],
    todays: bool,
) {
    let mut warnings = WarningConfig::new();
    warnings.parse(list).expect("a list");
    warnings.parse_as_error("-a").expect("a list");
    let options = CompilerOptions {
        warning_specs: vec![list.to_string()],
        warning_error_specs: vec!["-a".to_string()],
        ..old_options()
    };
    for &(interface, implementation, expected) in cases {
        let mut library = library();
        library
            .add_interface("Case", interface, &old_options())
            .expect(interface);
        let (arena, structure) = parsed(implementation);
        let unit = Unit {
            has_interface: true,
            warnings: &warnings,
            ..unit_of(&arena, &structure)
        };
        let mut side = library.worker();
        if expected
            .iter()
            .any(|report| report.starts_with(" deprecated"))
        {
            // The reporter has no text for these yet: which items, in which order.
            side.worker
                .walk(&unit, &mut side.units)
                .expect(implementation);
            let scopes = &side.worker.scopes;
            let told = scopes
                .warnings
                .iter()
                .filter(|row| row.kind == WarningKind::DeprecatedInclusion);
            let told = told.map(|row| {
                assert_eq!(row.loc, NONE, "at the file");
                let ResolvedKind::Import(item) = Resolved(row.a).kind() else {
                    let key = Key(scopes.binders.key[row.a as usize]);
                    return format!(" deprecated: {}", scopes.names.text(key.name()));
                };
                let member = scopes.imported_members[item as usize];
                let segment = &scopes.units[(member.origin & UNIT_MASK) as usize].segment;
                let item = segment.items[member.target as usize];
                let name = match row.b {
                    0 => item.name,
                    constructor => {
                        let row = segment.type_declarations[item.payload as usize];
                        segment.members[(row.members + constructor - 1) as usize].name
                    }
                };
                format!(" deprecated: {}", segment.text(name))
            });
            assert_eq!(told.collect::<Vec<_>>(), expected, "{implementation}");
            side.worker.reset();
            continue;
        }
        let new = reports_of(&mut side, &unit, implementation);
        let today = todays_reports_of(&library, &options, implementation, true);
        let lines = new.iter().map(|report| report.lines().next().unwrap_or(""));
        assert_eq!(lines.collect::<Vec<_>>(), expected, "{implementation}");
        assert_eq!(new == today, todays, "{implementation}: {today:?}");
    }
}

/// What an interface does not show of a module is unused, and what it shows without its
/// `@deprecated` is told, at the file.
#[test]
fn an_inclusion_warns_of_the_items_of_modules() {
    const DEP: &str = r#"@deprecated("old") let old = 1
@deprecated type t = int
@deprecated("m") module M = {}
type dc = @deprecated("no") DA | @deprecated DB
@deprecated external e: int => int = "e"
@deprecated("x") exception X"#;
    check_warnings(
        "-a+3+32+34+37+38+60",
        || Library::new(&[("Dep", DEP)]),
        &[
            (
                "module M: {let x: int}",
                "module M = {let y = 2\nlet x = 1}",
                &["1:17 unused value y."],
            ),
            (
                "module M: {let x: int}",
                "module M = {type t = A | B\nlet x = 1}",
                &[
                    "1:13-26 unused type t.",
                    "1:13-26 unused constructor A.",
                    "1:13-26 unused constructor B.",
                ],
            ),
            (
                "module M: {type t}",
                "module M = {type t = A | B}",
                &[
                    "1:13-26 unused constructor A.",
                    "1:13-26 unused constructor B.",
                ],
            ),
            (
                "module M: {let x: int}",
                "module M = {module N = {let z = 1}\nlet x = 1}",
                &["1:29 unused value z.", "1:20-34 unused module N."],
            ),
            (
                "module M: {}",
                "module M = {let x = 1}",
                &["1:17 unused value x."],
            ),
            (
                "module M: {type t = A | B}",
                "module M = {type t = A | B}",
                &[],
            ),
            (
                "module M: {type t = private A | B}",
                "module M = {type t = A | B}",
                &[
                    "1:13-26 constructor A is never used to build values.",
                    "1:13-26 constructor B is never used to build values.",
                ],
            ),
            (
                "module M: {let x: int}",
                "module M = {@deprecated(\"old\") let x = 1}",
                &[" deprecated: x"],
            ),
            (
                "module M: {@deprecated(\"old\") let x: int}",
                "module M = {@deprecated(\"old\") let x = 1}",
                &[],
            ),
            (
                "module M: {type t}",
                "module M = {@deprecated(\"old\") type t = int}",
                &[" deprecated: t"],
            ),
            (
                "module M: {let x: int}",
                "@deprecated(\"old\") module M = {let x = 1}",
                &[" deprecated: M"],
            ),
            (
                "@deprecated(\"old\") module M: {let x: int}",
                "@deprecated(\"old\") module M = {let x = 1}",
                &[],
            ),
            (
                "module M: {module N: {let x: int}}",
                "module M = {@deprecated(\"old\") module N = {@deprecated(\"old\") let x = 1}}",
                &[" deprecated: N", " deprecated: x"],
            ),
            (
                "module M: {let f: int => int}",
                "module M = {@deprecated(\"old\") external f: int => int = \"f\"}",
                &[" deprecated: f"],
            ),
            (
                "module M: {let x: int}\nlet y: int",
                "@deprecated(\"old\") let y = 1\n@deprecated(\"old\") module M = {@deprecated(\"old\") let x = 1}",
                &[" deprecated: M", " deprecated: x", " deprecated: y"],
            ),
            // Below an alias.
            (
                "module N: {let x: int}",
                "module M = {let y = 2\nlet x = 1}\nmodule N = M",
                &["1:17 unused value y."],
            ),
            (
                "module N: {type t}",
                "module M = {type t = A | B\ntype u = int}\nmodule N = M",
                &[
                    "1:13-26 unused constructor A.",
                    "1:13-26 unused constructor B.",
                    "2:1-12 unused type u.",
                ],
            ),
            (
                "module N: {type t = A | B}",
                "module M = {type t = A | B\ntype u = int}\nmodule N = M",
                &["2:1-12 unused type u."],
            ),
            (
                "module N: {}",
                "module M = {module I = {let z = 1}}\nmodule N = M",
                &["1:29 unused value z.", "1:20-34 unused module I."],
            ),
            (
                "module N: {module I: {}}",
                "module M = {module I = {let z = 1}}\nmodule N = M",
                &["1:29 unused value z."],
            ),
            (
                "let x: int",
                "module M = {let x = 1}\nmodule N = M\nlet x = 1",
                &["1:17 unused value x.", "2:8-12 unused module N."],
            ),
            (
                "module N: {let x: int}",
                "module M = {let x = 1}\n@deprecated(\"old\") module N = M",
                &[" deprecated: N"],
            ),
            (
                "module M: {}\nmodule N = M",
                "module M = {}\n@deprecated(\"old\") module N = M",
                &[" deprecated: N"],
            ),
            (
                "module N: {let x: int}",
                "@deprecated(\"old\") module M = {let x = 1}\nmodule N = M",
                &["2:12 deprecated: module M"],
            ),
            (
                "module N: {let x: int}",
                "module M = {@deprecated(\"old\") let x = 1}\nmodule N = M",
                &[" deprecated: x"],
            ),
            (
                "module M: {let x: int}\nmodule N = M",
                "module M = {let x = 1\nlet h = 2}\nmodule N = M",
                &["2:5 unused value h."],
            ),
            (
                "module M: {type t}\nmodule N = M",
                "module M = {type t = A}\nmodule N = M",
                &["1:13-22 unused constructor A."],
            ),
            // Of another unit, whose constructors are not told as unused.
            (
                "module N: {type t\nmodule M: {}\nlet old: int}",
                "module N = Dep",
                &[" deprecated: t", " deprecated: M", " deprecated: old"],
            ),
            (
                "module N: {type dc = DA | DB}",
                "module N = Dep",
                &[" deprecated: DA", " deprecated: DB"],
            ),
            ("module N: {type dc}", "module N = Dep", &[]),
            (
                "module N: {external e: int => int = \"e\"}",
                "module N = Dep",
                &[" deprecated: e"],
            ),
            ("module N: {exception X}", "module N = Dep", &[]),
            (
                "module N: {@deprecated let old: int\n@deprecated type t}",
                "module N = Dep",
                &[],
            ),
        ],
    );
}

/// What is in a module type is unused like what is in a module, but its constructors and
/// exceptions are not told. An item is told as deprecated whichever side says so, and once
/// for each time OCaml compares the two.
#[test]
fn module_types_warn_as_ocaml_does() {
    check_warnings(
        "-a+3+32+33+34+37+38+44+60",
        types_library,
        &[
            (
                "let x: int",
                "module type S = {type t = A | B\nlet x: int\nmodule M: {type u}\nexception E}\nlet x = 1",
                &[
                    "1:18-31 unused type t.",
                    "2:1-10 unused value x.",
                    "3:12-17 unused type u.",
                    "3:8-18 unused module M.",
                ],
            ),
            (
                "module type S = {type t = A | B\nlet x: int\nmodule M: {type u}}",
                "module type S = {type t = A | B\nlet x: int\nmodule M: {type u}}",
                &[],
            ),
            (
                "module type S",
                "module type S = {type t = A | B\nlet x: int\nmodule M: {type u}}",
                &[
                    "1:18-31 unused type t.",
                    "2:1-10 unused value x.",
                    "3:12-17 unused type u.",
                    "3:8-18 unused module M.",
                ],
            ),
            (
                "module type S = {type t = private A}",
                "module type S = {type t = private A}",
                &[],
            ),
            (
                "let x: int",
                "module M = {type t = int}\nmodule type S = {let x: M.t}\nlet x = 1",
                &["2:18-27 unused value x."],
            ),
            (
                "let x: int",
                "module type S = {open Dep\nlet x: int}\nlet x = 1",
                &["1:18-25 unused open Dep.", "2:1-10 unused value x."],
            ),
            (
                "let x: int",
                "module type S = {open Dep.M\nlet x: u}\nlet x = 1",
                &["2:1-8 unused value x."],
            ),
            ("let x: int", "open Dep\nmodule type T = S\nlet x = 1", &[]),
            (
                "let x: int",
                "module type S = {}\nopen Dep\nmodule type T = S\nlet x = 1",
                &[
                    "2:1-8 this open statement shadows the module type identifier S (which is later used)",
                ],
            ),
            (
                "let x: int",
                "@deprecated(\"d\") module type S = {}\nmodule type T = S\nlet x = 1",
                &["2:17 deprecated: S"],
            ),
            (
                "let x: int",
                "@deprecated module type S = {}\nmodule type T = S\nlet x = 1",
                &["2:17 deprecated: S"],
            ),
            (
                "module type S = {}",
                "@deprecated(\"d\") module type S = {}",
                &[" deprecated: S"],
            ),
            (
                "@deprecated(\"d\") module type S = {}",
                "@deprecated(\"d\") module type S = {}",
                &[],
            ),
            (
                "module type S = {let x: int\ntype t}",
                "module type S = {@deprecated(\"d\") let x: int\n@deprecated(\"e\") type t}",
                &[" deprecated: x", " deprecated: t"],
            ),
            (
                "module type S = {@deprecated(\"d\") let x: int\n@deprecated(\"e\") type t}",
                "module type S = {let x: int\ntype t}",
                &[" deprecated: x", " deprecated: t"],
            ),
            (
                "module type S = {type t = A}",
                "module type S = {type t = @deprecated(\"d\") A}",
                &[" deprecated: A"],
            ),
            (
                "module type S = {type t = @deprecated(\"d\") A}",
                "module type S = {type t = A}",
                &[" deprecated: A"],
            ),
            (
                "let x: int",
                "@deprecated(\"m\") module M = {module type S = {}}\nmodule type T = M.S\nlet x = 1",
                &["2:17-19 deprecated: module M"],
            ),
            (
                "let x: int",
                "@deprecated(\"m\") type t = int\nmodule type S = {let y: t}\nlet x = 1",
                &["2:25 deprecated: t", "2:18-25 unused value y."],
            ),
            (
                "let x: int",
                "module M = {module type S = {}}\nlet x = 1",
                &["1:8-31 unused module M."],
            ),
            (
                "module type T = {}",
                "module M = {module type S = {}}\nmodule type T = M.S",
                &[],
            ),
            (
                "module M: {module type S = {}}",
                "module M = {module type S = {}\nlet y = 1}",
                &["2:5 unused value y."],
            ),
            (
                "module type S = {module type N = {let x: int}}",
                "module type S = {module type N = {@deprecated(\"d\") let x: int}}",
                &[" deprecated: x", " deprecated: x"],
            ),
            (
                "module type S = {module type N = {module type O = {@deprecated(\"e\") let y: int}\nlet x: int}}",
                "module type S = {module type N = {module type O = {let y: int}\n@deprecated(\"d\") let x: int}}",
                &[
                    " deprecated: y",
                    " deprecated: x",
                    " deprecated: y",
                    " deprecated: y",
                    " deprecated: y",
                    " deprecated: x",
                ],
            ),
            (
                "module type S = {module M: {let x: int}}",
                "module type S = {@deprecated(\"m\") module M: {@deprecated(\"d\") let x: int}}",
                &[" deprecated: M", " deprecated: x"],
            ),
        ],
    );
}

/// Twice as much is twice the steps: modules and module types side by side, one in another,
/// and the items of a module in reverse. Binary searches and sorts are the rest.
#[test]
fn an_inclusion_of_modules_is_linear() {
    // The parser and today's checker call themselves for a module in another.
    let thread = std::thread::Builder::new().stack_size(1 << 30);
    let run = thread.spawn(compare_steps).expect("a thread");
    run.join().expect("linear");
}

fn compare_steps() {
    let steps_of = |interface: &str, implementation: &str| {
        let mut library = Library::new(&[]);
        library
            .add_interface("Case", interface, &old_options())
            .expect("accepted");
        let (arena, structure) = parsed(implementation);
        let unit = Unit {
            has_interface: true,
            ..unit_of(&arena, &structure)
        };
        let mut side = library.worker();
        let mut run = || {
            steps::scope(|| {
                let checked = side.worker.check_unit(&unit, &mut side.units);
                assert!(checked.is_ok());
            })
        };
        // The first time the worker reads the interface.
        run();
        run()
    };
    let beside = |n: u32, open: &str, x: &str| -> String {
        let one = |at| format!("module M{at}{open} {{type t\nlet x{x}}}\n");
        (0..n).map(one).collect()
    };
    let nested = |n: u32, open: &str, x: &str| -> String {
        let first: String = (0..n)
            .map(|at| format!("module M{at}{open} {{let x{x}\n"))
            .collect();
        first + &"}".repeat(n as usize)
    };
    let items = |numbers: &mut dyn Iterator<Item = u32>, open: &str, x: &str| -> String {
        let lines: String = numbers.map(|at| format!("let v{at}{x}\n")).collect();
        format!("module M{open} {{{lines}}}")
    };
    let (of, is) = ((":", ": int"), (" =", " = 1"));
    // Each is compared both ways, and once.
    let types = |text: String| {
        let text = text.replace("module M", "module type M");
        steps_of(&text, &text)
    };
    let lines = |n: u32, line: &dyn Fn(u32) -> String| (0..n).map(line).collect::<String>();
    // Its types and module types, named by its own path and through aliases of it.
    let hidden = |n| {
        let inside = |at| format!("type t{at} = int\nmodule type T{at} = {{}}\n");
        let named = |at| {
            format!(
                "module B{at} = H\ntype a{at} = B{at}.t{at}\nlet x{at}: H.t{at} = 1\nmodule type S{at} = B{at}.T{at}\n"
            )
        };
        let shown = |at| format!("type a{at}\nlet x{at}: a{at}\nmodule type S{at}\n");
        let inside = lines(n, &inside);
        let implementation = format!("@internal.local module H = {{{inside}}}\n");
        steps_of(&lines(n, &shown), &(implementation + &lines(n, &named)))
    };
    let hidden_in_hidden = |n: u32| {
        let first = lines(n, &|at| {
            format!("@internal.local module H{at} = {{type t = int\n")
        });
        steps_of(
            "let x: int",
            &(first + &"}".repeat(n as usize) + "\nlet x = 1"),
        )
    };
    let sizes = |n: u32| {
        [
            types(beside(n, " =", ": int")),
            steps_of(&beside(n, of.0, of.1), &beside(n, is.0, is.1)),
            steps_of(&nested(n / 10, of.0, of.1), &nested(n / 10, is.0, is.1)),
            steps_of(
                &items(&mut (0..n), of.0, of.1),
                &items(&mut (0..n).rev(), is.0, is.1),
            ),
            hidden(n),
            hidden_in_hidden(n / 10),
        ]
    };
    for (small, large) in sizes(400).into_iter().zip(sizes(4_000)) {
        // The searches have at most 4 steps more a look-up.
        assert!(large <= 14 * small, "{small} {large}");
    }
    // Today's checker, which reads the interface, takes twice as long a level.
    let [small, large] = [5, 10].map(|n| types(nested(n, " =", ": int")));
    assert!(large <= 3 * small, "{small} {large}");
}

/// The inline records of exceptions and constructors, of the unit and of another, in a module
/// and in a module type, which is compared both ways. The verdicts are OCaml's.
#[test]
fn inline_records_are_included_as_ocaml_includes_them() {
    let dep = "type t = int\nexception E0({a: int, b?: string})\nexception E1(int)\nexception E2({mutable a: t, @as(\"x\") c: string})\ntype v = V({a: int, b?: string}) | W(int)";
    let mut wrong = Vec::new();
    for (interface, implementation, expected) in [
        (
            "module type S = {exception E({a: int, b?: string})}",
            "module type S = {exception E({a: int, b?: string})}",
            Accepted,
        ),
        (
            "module M: {exception E({a: int, b?: string})}",
            "module M = {exception E({a: int, b?: string})}",
            Accepted,
        ),
        (
            "exception E({a: int, b?: string})",
            "exception E({a: int, b?: string})",
            Accepted,
        ),
        (
            "module type S = {type v = V({a: int, b?: string}) | W}",
            "module type S = {type v = V({a: int, b?: string}) | W}",
            Accepted,
        ),
        (
            "module M: {type v = V({a: int, b?: string}) | W}",
            "module M = {type v = V({a: int, b?: string}) | W}",
            Accepted,
        ),
        (
            "module type S = {exception E({a: int})}",
            "module type S = {exception E({a: string})}",
            Refused,
        ),
        (
            "module M: {exception E({a: int})}",
            "module M = {exception E({a: string})}",
            Refused,
        ),
        ("exception E({a: int})", "exception E({a: string})", Refused),
        (
            "module type S = {type v = V({a: int}) | W}",
            "module type S = {type v = V({a: string}) | W}",
            Refused,
        ),
        (
            "module M: {type v = V({a: int}) | W}",
            "module M = {type v = V({a: string}) | W}",
            Refused,
        ),
        (
            "module type S = {exception E({a: int, b: int})}",
            "module type S = {exception E({b: int, a: int})}",
            Refused,
        ),
        (
            "module M: {exception E({a: int, b: int})}",
            "module M = {exception E({b: int, a: int})}",
            Refused,
        ),
        (
            "exception E({a: int, b: int})",
            "exception E({b: int, a: int})",
            Refused,
        ),
        (
            "module type S = {type v = V({a: int, b: int}) | W}",
            "module type S = {type v = V({b: int, a: int}) | W}",
            Refused,
        ),
        (
            "module M: {type v = V({a: int, b: int}) | W}",
            "module M = {type v = V({b: int, a: int}) | W}",
            Refused,
        ),
        (
            "module type S = {exception E({mutable a: int})}",
            "module type S = {exception E({a: int})}",
            Refused,
        ),
        (
            "module M: {exception E({mutable a: int})}",
            "module M = {exception E({a: int})}",
            Refused,
        ),
        (
            "exception E({mutable a: int})",
            "exception E({a: int})",
            Refused,
        ),
        (
            "module type S = {type v = V({mutable a: int}) | W}",
            "module type S = {type v = V({a: int}) | W}",
            Refused,
        ),
        (
            "module M: {type v = V({mutable a: int}) | W}",
            "module M = {type v = V({a: int}) | W}",
            Refused,
        ),
        (
            "module type S = {exception E({a: int})}",
            "module type S = {exception E({mutable a: int})}",
            Refused,
        ),
        (
            "module M: {exception E({a: int})}",
            "module M = {exception E({mutable a: int})}",
            Refused,
        ),
        (
            "exception E({a: int})",
            "exception E({mutable a: int})",
            Refused,
        ),
        (
            "module type S = {type v = V({a: int}) | W}",
            "module type S = {type v = V({mutable a: int}) | W}",
            Refused,
        ),
        (
            "module M: {type v = V({a: int}) | W}",
            "module M = {type v = V({mutable a: int}) | W}",
            Refused,
        ),
        (
            "module type S = {exception E({@as(\"x\") a: int})}",
            "module type S = {exception E({a: int})}",
            Refused,
        ),
        (
            "module M: {exception E({@as(\"x\") a: int})}",
            "module M = {exception E({a: int})}",
            Refused,
        ),
        (
            "exception E({@as(\"x\") a: int})",
            "exception E({a: int})",
            Refused,
        ),
        (
            "module type S = {type v = V({@as(\"x\") a: int}) | W}",
            "module type S = {type v = V({a: int}) | W}",
            Refused,
        ),
        (
            "module M: {type v = V({@as(\"x\") a: int}) | W}",
            "module M = {type v = V({a: int}) | W}",
            Refused,
        ),
        (
            "module type S = {exception E({@as(\"x\") a: int})}",
            "module type S = {exception E({@as(\"x\") a: int})}",
            Accepted,
        ),
        (
            "module M: {exception E({@as(\"x\") a: int})}",
            "module M = {exception E({@as(\"x\") a: int})}",
            Accepted,
        ),
        (
            "exception E({@as(\"x\") a: int})",
            "exception E({@as(\"x\") a: int})",
            Accepted,
        ),
        (
            "module type S = {type v = V({@as(\"x\") a: int}) | W}",
            "module type S = {type v = V({@as(\"x\") a: int}) | W}",
            Accepted,
        ),
        (
            "module M: {type v = V({@as(\"x\") a: int}) | W}",
            "module M = {type v = V({@as(\"x\") a: int}) | W}",
            Accepted,
        ),
        (
            "module type S = {exception E({a: int})}",
            "module type S = {exception E(int)}",
            Refused,
        ),
        (
            "module M: {exception E({a: int})}",
            "module M = {exception E(int)}",
            Refused,
        ),
        ("exception E({a: int})", "exception E(int)", Refused),
        (
            "module type S = {type v = V({a: int}) | W}",
            "module type S = {type v = V(int) | W}",
            Refused,
        ),
        (
            "module M: {type v = V({a: int}) | W}",
            "module M = {type v = V(int) | W}",
            Refused,
        ),
        (
            "module type S = {exception E(int)}",
            "module type S = {exception E({a: int})}",
            Refused,
        ),
        (
            "module M: {exception E(int)}",
            "module M = {exception E({a: int})}",
            Refused,
        ),
        ("exception E(int)", "exception E({a: int})", Refused),
        (
            "module type S = {type v = V(int) | W}",
            "module type S = {type v = V({a: int}) | W}",
            Refused,
        ),
        (
            "module M: {type v = V(int) | W}",
            "module M = {type v = V({a: int}) | W}",
            Refused,
        ),
        (
            "module type S = {exception E({a: int})}",
            "module type S = {exception E({a: int, b: int})}",
            Refused,
        ),
        (
            "module M: {exception E({a: int})}",
            "module M = {exception E({a: int, b: int})}",
            Refused,
        ),
        (
            "exception E({a: int})",
            "exception E({a: int, b: int})",
            Refused,
        ),
        (
            "module type S = {type v = V({a: int}) | W}",
            "module type S = {type v = V({a: int, b: int}) | W}",
            Refused,
        ),
        (
            "module M: {type v = V({a: int}) | W}",
            "module M = {type v = V({a: int, b: int}) | W}",
            Refused,
        ),
        (
            "module type S = {exception E({a: int, b: int})}",
            "module type S = {exception E({a: int})}",
            Refused,
        ),
        (
            "module M: {exception E({a: int, b: int})}",
            "module M = {exception E({a: int})}",
            Refused,
        ),
        (
            "exception E({a: int, b: int})",
            "exception E({a: int})",
            Refused,
        ),
        (
            "module type S = {type v = V({a: int, b: int}) | W}",
            "module type S = {type v = V({a: int}) | W}",
            Refused,
        ),
        (
            "module M: {type v = V({a: int, b: int}) | W}",
            "module M = {type v = V({a: int}) | W}",
            Refused,
        ),
        (
            "module type S = {exception E({a?: int})}",
            "module type S = {exception E({a: int})}",
            Refused,
        ),
        (
            "module M: {exception E({a?: int})}",
            "module M = {exception E({a: int})}",
            Refused,
        ),
        ("exception E({a?: int})", "exception E({a: int})", Refused),
        (
            "module type S = {type v = V({a?: int}) | W}",
            "module type S = {type v = V({a: int}) | W}",
            Refused,
        ),
        (
            "module M: {type v = V({a?: int}) | W}",
            "module M = {type v = V({a: int}) | W}",
            Refused,
        ),
        (
            "module type S = {exception E({a: int})}",
            "module type S = {exception E({c: int})}",
            Refused,
        ),
        (
            "module M: {exception E({a: int})}",
            "module M = {exception E({c: int})}",
            Refused,
        ),
        ("exception E({a: int})", "exception E({c: int})", Refused),
        (
            "module type S = {type v = V({a: int}) | W}",
            "module type S = {type v = V({c: int}) | W}",
            Refused,
        ),
        (
            "module M: {type v = V({a: int}) | W}",
            "module M = {type v = V({c: int}) | W}",
            Refused,
        ),
        (
            "module N: {exception E0({a: int, b?: string})}",
            "module N = Dep",
            Accepted,
        ),
        (
            "module N: {exception E0({a: int, b?: string})}",
            "module D = Dep\nmodule N = D",
            Accepted,
        ),
        (
            "module N: {exception E0({a: int})}",
            "module N = Dep",
            Refused,
        ),
        (
            "module N: {exception E0({a: int})}",
            "module D = Dep\nmodule N = D",
            Refused,
        ),
        ("module N: {exception E0(int)}", "module N = Dep", Refused),
        (
            "module N: {exception E0(int)}",
            "module D = Dep\nmodule N = D",
            Refused,
        ),
        ("module N: {exception E1(int)}", "module N = Dep", Accepted),
        (
            "module N: {exception E1(int)}",
            "module D = Dep\nmodule N = D",
            Accepted,
        ),
        (
            "module N: {exception E1({a: int})}",
            "module N = Dep",
            Refused,
        ),
        (
            "module N: {exception E1({a: int})}",
            "module D = Dep\nmodule N = D",
            Refused,
        ),
        (
            "module N: {exception E2({mutable a: int, @as(\"x\") c: string})}",
            "module N = Dep",
            Accepted,
        ),
        (
            "module N: {exception E2({mutable a: int, @as(\"x\") c: string})}",
            "module D = Dep\nmodule N = D",
            Accepted,
        ),
        (
            "module N: {exception E2({mutable a: int, c: string})}",
            "module N = Dep",
            Refused,
        ),
        (
            "module N: {exception E2({mutable a: int, c: string})}",
            "module D = Dep\nmodule N = D",
            Refused,
        ),
        (
            "module N: {type t\nexception E2({mutable a: t, @as(\"x\") c: string})}",
            "module N = Dep",
            Accepted,
        ),
        (
            "module N: {type t\nexception E2({mutable a: t, @as(\"x\") c: string})}",
            "module D = Dep\nmodule N = D",
            Accepted,
        ),
        (
            "module N: {type t\nexception E2({mutable a: int, @as(\"x\") c: string})}",
            "module N = Dep",
            Accepted,
        ),
        (
            "module N: {type t\nexception E2({mutable a: int, @as(\"x\") c: string})}",
            "module D = Dep\nmodule N = D",
            Accepted,
        ),
        (
            "module N: {type v = V({a: int, b?: string}) | W(int)}",
            "module N = Dep",
            Accepted,
        ),
        (
            "module N: {type v = V({a: int, b?: string}) | W(int)}",
            "module D = Dep\nmodule N = D",
            Accepted,
        ),
        (
            "module N: {type v = V({a: int}) | W(int)}",
            "module N = Dep",
            Refused,
        ),
        (
            "module N: {type v = V({a: int}) | W(int)}",
            "module D = Dep\nmodule N = D",
            Refused,
        ),
        (
            "module type S = {type u\ntype t = u\nexception E({a: t})}",
            "module type S = {type t\ntype u = t\nexception E({a: u})}",
            Accepted,
        ),
        (
            "module type S = {type u\ntype t\nexception E({a: t})}",
            "module type S = {type t\ntype u\nexception E({a: u})}",
            Refused,
        ),
        (
            "module type S = {type u\ntype t = u\ntype v = V({a: t})}",
            "module type S = {type t\ntype u = t\ntype v = V({a: u})}",
            Accepted,
        ),
        (
            "module type S = {type t\nexception E({a: t})}",
            "module type S = {type t = int\nexception E({a: t})}",
            Refused,
        ),
        (
            "module type S = {type t = int\nexception E({a: t})}",
            "module type S = {type t = int\nexception E({a: int})}",
            Accepted,
        ),
        (
            "module M: {type t\nexception E({a: t})}",
            "module M = {type t = int\nexception E({a: int})}",
            Accepted,
        ),
        (
            "type t\nmodule M: {exception E({a: t})}\nmodule N: {exception E({a: t})}",
            "type t = int\nmodule M = {exception E({a: t})}\nmodule N = M",
            Accepted,
        ),
    ] {
        let answer = match expected {
            Accepted => Ok(()),
            _ => Err(Stop::Error),
        };
        let found = verdict_in(Library::new(&[("Dep", dep)]), interface, implementation);
        if found != (expected, Some(Ok(answer))) {
            wrong.push(format!(
                "{interface}\n / {implementation}\n  {found:?}, not {expected:?}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
