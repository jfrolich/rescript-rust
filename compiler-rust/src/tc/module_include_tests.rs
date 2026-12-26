//! Tests of the inclusion of modules in an interface (R6d, CHECKER_REWRITE.md 10.28,
//! step 2): a real interface, and its implementation. Every verdict and warning is
//! OCaml's.

use super::decl_oracle::{Library, old_options, parsed, unit_of};
use super::graph::NONE;
use super::report_tests::{reports_of, todays_reports_of};
use super::scope::{Key, WarningKind};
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
    let mut library = Library::new(&[]);
    let _ = last();
    if library.add_interface("Case", interface, &both()).is_err() {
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

/// A module that is an alias on either side is not compared yet (step 2b).
#[test]
fn an_alias_in_an_inclusion_declines() {
    for (interface, implementation) in [
        (
            "module M: {type t = A}\nmodule N = M",
            "module M = {type t = A}\nmodule N = M",
        ),
        (
            "module N: {let x: int}",
            "module M = {let x = 1}\nmodule N = M",
        ),
    ] {
        let declined = Some(Ok(Err(Stop::Declined(Declined::Module))));
        assert_eq!(
            verdict(interface, implementation),
            (Accepted, declined),
            "{implementation}"
        );
    }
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
        let declined = Some(Ok(Err(Stop::Declined(Declined::AbstractModule))));
        if compiled.is_ok() || answer != declined {
            wrong.push(format!("{program}\n  {answer:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// `@warning` changes the warnings inside of a module, on it and on its type.
#[test]
fn a_module_of_an_interface_that_changes_warnings_declines() {
    for interface in [
        "module M: @warning(\"-32\") {let x: int}",
        "@warning(\"-32\") module M: {let x: int}",
    ] {
        let declined = Some(Ok(Err(Stop::Declined(Declined::WarningAttribute))));
        assert_eq!(
            verdict(interface, "module M = {let x = 1}"),
            (Accepted, declined)
        );
    }
}

/// What an interface does not show of a module is unused, and what it shows without its
/// `@deprecated` is told, at the file.
#[test]
fn an_inclusion_warns_of_the_items_of_modules() {
    let list = "-a+3+32+34+37+38+60";
    let mut warnings = WarningConfig::new();
    warnings.parse(list).expect("a list");
    warnings.parse_as_error("-a").expect("a list");
    let options = CompilerOptions {
        warning_specs: vec![list.to_string()],
        warning_error_specs: vec!["-a".to_string()],
        ..old_options()
    };
    for (interface, implementation, expected) in [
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
    ] as [(&str, &str, &[&str]); 15]
    {
        let mut library = Library::new(&[]);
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
        if expected.iter().any(|report| report.contains("deprecated")) {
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
                let key = Key(scopes.binders.key[row.a as usize]);
                format!(" deprecated: {}", scopes.names.text(key.name()))
            });
            assert_eq!(told.collect::<Vec<_>>(), expected, "{implementation}");
            side.worker.reset();
            continue;
        }
        let new = reports_of(&mut side, &unit, implementation);
        let today = todays_reports_of(&library, &options, implementation, true);
        let lines = new.iter().map(|report| report.lines().next().unwrap_or(""));
        assert_eq!(lines.collect::<Vec<_>>(), expected, "{implementation}");
        assert_eq!(new, today, "{implementation}");
    }
}

/// Twice as much is twice the steps: modules side by side, one in another, and the items of
/// one in reverse. Binary searches and sorts are the rest.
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
    let sizes = |n: u32| {
        [
            steps_of(&beside(n, of.0, of.1), &beside(n, is.0, is.1)),
            steps_of(&nested(n / 10, of.0, of.1), &nested(n / 10, is.0, is.1)),
            steps_of(
                &items(&mut (0..n), of.0, of.1),
                &items(&mut (0..n).rev(), is.0, is.1),
            ),
        ]
    };
    for (small, large) in sizes(400).into_iter().zip(sizes(4_000)) {
        // The searches have at most 4 steps more a look-up.
        assert!(large <= 14 * small, "{small} {large}");
    }
}
