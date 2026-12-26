//! The road from a compile to the new checker (R5a-10, CHECKER_REWRITE 10.19):
//! `compile_source_in_process` under `both`, and what the checker was asked and
//! answered. What it answers for a unit it is given is `unit_tests`'.

use super::Stop;
use super::bridge::units::units_read;
use super::include_tests::TYPES;
use crate::cmi::persistent_env::{InMemoryModuleInfo, ModuleRegistry};
use crate::cmi::portable_types::PortablePersStruct;
use crate::context::IdGenerator;
use crate::driver::checker_probe::{Answer, answer_next, last};
use crate::driver::{CheckerChoice, CompilerOptions, compile_source_in_process};
use crate::types::context::TypeContext;
use crate::types::thread_store::begin_build;
use std::path::PathBuf;
use std::sync::Arc;

const CHECKED: Option<Answer> = Some(Ok(Ok(())));
const REFUSED: Option<Answer> = Some(Ok(Err(Stop::Error)));

fn options(checker: CheckerChoice) -> CompilerOptions {
    CompilerOptions {
        checker,
        check_only: true,
        nopervasives: true,
        warning_specs: vec!["-a".to_string()],
        ..Default::default()
    }
}

/// A build: its registry, and what its units are compiled with.
struct Build {
    registry: ModuleRegistry,
    options: CompilerOptions,
}

impl Build {
    fn new() -> Build {
        Build {
            registry: ModuleRegistry::new(),
            options: options(CheckerChoice::Both),
        }
    }

    fn opening(modules: &[&str]) -> Build {
        let mut build = Build::new();
        build.open(modules);
        build
    }

    fn open(&mut self, modules: &[&str]) {
        self.options.open_modules = modules.iter().map(|name| name.to_string()).collect();
    }

    /// What the unit publishes (`None` with an interface, which is published
    /// for it) or its error, and what the new checker said.
    fn compile(
        &self,
        name: &str,
        text: &str,
        has_interface: bool,
    ) -> (
        Result<Option<Arc<PortablePersStruct>>, String>,
        Option<Answer>,
    ) {
        let _ = last();
        let compiled = compile_source_in_process(
            text,
            &format!("{name}.res"),
            name,
            &self.options,
            &self.registry,
            has_interface,
            None,
        );
        let compiled = compiled
            .map(|compiled| compiled.pers_struct)
            .map_err(|error| error.to_string());
        (compiled, last())
    }

    /// Both checkers accept, and the unit is registered.
    fn add(&mut self, name: &str, text: &str) -> Arc<PortablePersStruct> {
        let info = InMemoryModuleInfo::new(
            format!("{name}.res").into(),
            true,
            Default::default(),
            false,
        );
        self.add_as(name, text, info)
    }

    fn add_as(
        &mut self,
        name: &str,
        text: &str,
        info: InMemoryModuleInfo,
    ) -> Arc<PortablePersStruct> {
        let opens = std::mem::take(&mut self.options.open_modules);
        let (unit, _) = self.compile(name, text, false);
        self.options.open_modules = opens;
        let unit = unit
            .unwrap_or_else(|error| panic!("{name}: {error}"))
            .expect("published");
        self.registry.register_module_arc(name, unit.clone(), info);
        unit
    }

    /// Whether both checkers accept a unit neither declines.
    fn accepts(&self, name: &str, text: &str) -> bool {
        let (compiled, answer) = self.compile(name, text, false);
        let accepted = match answer {
            CHECKED => true,
            REFUSED => false,
            other => panic!("{text}: {other:?}"),
        };
        assert_eq!(compiled.is_ok(), accepted, "{text}: {compiled:?}");
        accepted
    }
}

/// The answer is asked for under `new` and `both`, and compared under `both`.
#[test]
fn a_unit_of_two_verdicts_does_not_compile() {
    let mut build = Build::new();
    assert!(build.accepts("Case", "type t = int"));
    answer_next(Ok(Err(Stop::Error)));
    let error = build.compile("Case", "type t = int", false).0.unwrap_err();
    assert!(error.contains("refuses what today's accepts"), "{error}");
    answer_next(Ok(Ok(())));
    let error = build.compile("Case", "type t = no", false).0.unwrap_err();
    assert!(error.contains("accepts what today's refuses"), "{error}");
    build.options.checker = CheckerChoice::New;
    answer_next(Ok(Err(Stop::Error)));
    assert_eq!(build.compile("Case", "type t = int", false).0.err(), None);
    build.options.checker = CheckerChoice::Old;
    assert_eq!(build.compile("Case", "type t = int", false).1, None);
}

/// A unit that cannot be converted is a fault, not a missing unit.
#[test]
fn a_unit_that_is_not_converted_fails_the_one_that_names_it() {
    let mut build = Build::new();
    let unit = build.add("Dep", "type t = int");
    let ctx = TypeContext::new(Arc::new(IdGenerator::new()));
    // The first answer is kept, so this unit must not have been asked for.
    let kept = ctx
        .world()
        .converted_segment(&unit, || Err("broken on purpose".to_string()));
    if kept.is_ok() {
        // `both` converts what it publishes: publish it as `old` does.
        build.options.checker = CheckerChoice::Old;
        let unit = build.add("Dep", "type t = int");
        build.options.checker = CheckerChoice::Both;
        let kept = ctx
            .world()
            .converted_segment(&unit, || Err("broken on purpose".to_string()));
        assert!(kept.is_err(), "asked for the first time");
    }
    let (compiled, answer) = build.compile("Case", "type t = Dep.t", false);
    assert!(
        matches!(&answer, Some(Err(error)) if error.contains("broken on purpose")),
        "{answer:?}"
    );
    assert!(compiled.unwrap_err().contains("broken on purpose"));
}

/// The driver says whether an implementation has an interface, and the new checker
/// compares the two.
#[test]
fn an_implementation_is_included_in_its_interface() {
    let mut build = Build::new();
    build.add("Own", "type t = int");
    let (compiled, answer) = build.compile("Own", "type t = int", true);
    assert_eq!(answer, CHECKED);
    // Its interface is what the registry has of it, and the inclusion reads it.
    assert_eq!(compiled.err(), None);
    let (compiled, answer) = build.compile("Own", "type t = string", true);
    assert!(compiled.is_err(), "the interface has another type");
    assert_eq!(answer, REFUSED);
    // Its code does not see its interface (compiler/ml/env.ml:1094).
    let (compiled, _) = build.compile("Own", "type t = int\ntype u = Own.t", true);
    let error = compiled.unwrap_err();
    assert!(error.contains("Own can't be found"), "{error}");
}

/// Both checkers give OCaml's verdict for an implementation and its interface, one
/// after another in one worker: a disagreement is an error of the compile.
#[test]
fn units_with_an_interface_have_todays_verdict() {
    const CELL: &str = "type cell<'a> = {mutable contents: 'a}\ntype opt<'a> = N | S('a)\n";
    let weak = [
        (
            "let r: cell<opt<int>> = {contents: N}",
            "let r = {contents: N}",
            true,
        ),
        // Nothing asks for a type of what the interface hides.
        ("let one = 1", "let one = 1\nlet r = {contents: N}", true),
        // The first value gives the variable its type.
        (
            "let r: cell<opt<int>> = {contents: N}\nlet s: cell<opt<string>> = {contents: N}",
            "let r = {contents: N}\nlet s = r",
            false,
        ),
        (
            "let r: cell<opt<int>> = {contents: N}\nlet s: cell<opt<int>> = {contents: N}",
            "let r = {contents: N}\nlet s = r",
            true,
        ),
    ];
    let externals = [
        (
            "external f: int => int = \"f\"",
            "external f: int => int = \"f\"",
            true,
        ),
        (
            "external f: int => int = \"g\"",
            "external f: int => int = \"f\"",
            false,
        ),
        // The arity is the type's, also when the interface does not show it.
        (
            "type fn\nexternal f: fn = \"f\"",
            "type fn = int => int\nexternal f: int => int = \"f\"",
            false,
        ),
        (
            "@module(\"m\") external f: int => int = \"f\"",
            "external f: int => int = \"f\"",
            false,
        ),
        (
            "external f: int => int = \"%identity\"",
            "external f: 'a => 'a = \"%identity\"",
            true,
        ),
        ("external f: int = \"f\"", "external f: int = \"f\"", true),
        (
            "@val external f: int => int = \"f\"",
            "external f: int => int = \"f\"",
            true,
        ),
        (
            "external f: int => int = \"f\"",
            "external f: int => int = \"g\"\nexternal f: int => int = \"f\"",
            true,
        ),
    ];
    // compiler/ml/includecore.ml:711-755.
    let exceptions = [
        ("exception E", "exception E", true),
        ("exception E(int)", "exception E(int)", true),
        ("exception E(int)", "exception E(string)", false),
        ("exception E", "exception E(int)", false),
        ("exception E(int, string)", "exception E(int, string)", true),
        (
            "exception E((int, string))",
            "exception E(int, string)",
            false,
        ),
        ("exception E", "exception F\nexception E = F", true),
        (
            "exception E(int)",
            "exception F(int)\nexception E = F",
            true,
        ),
        (
            "exception E(string)",
            "exception F(int)\nexception E = F",
            false,
        ),
        ("exception E", "let x = 1", false),
        ("exception E", "type t = E", false),
        ("exception E\nexception F", "exception F\nexception E", true),
        (
            "type t\nexception E(t)",
            "type t = int\nexception E(int)",
            true,
        ),
        (
            "type t\nexception E(t)",
            "type t = int\nexception E(string)",
            false,
        ),
        ("let x = 0", "exception E\nlet x = 1", true),
        ("exception E\nlet x = E", "exception E\nlet x = E", true),
        (
            "let b = 0\nexception E(int)\nlet a = 0",
            "let a = 1\nexception E(int)\nexception G\nlet b = 2",
            true,
        ),
        (
            "exception E\nlet x = 0",
            "exception E(int)\nlet x = \"a\"",
            false,
        ),
        (
            "let x = 0\nexception E",
            "exception E(int)\nlet x = \"a\"",
            false,
        ),
        ("exception E", "@deprecated(\"no\") exception E", true),
        ("exception E\nexception F\nlet z = 0", "let z = 1", false),
    ];
    let exceptions =
        exceptions.map(|(want, have, accepted)| (want.to_string(), have.to_string(), accepted));
    let externals =
        externals.map(|(want, have, accepted)| (want.to_string(), have.to_string(), accepted));
    let types = TYPES
        .iter()
        .map(|&(want, have, differs)| (want.to_string(), have.to_string(), differs.is_empty()));
    let weak = weak
        .map(|(want, have, accepted)| (format!("{CELL}{want}"), format!("{CELL}{have}"), accepted));
    let mut wrong = Vec::new();
    for (want, have, accepted) in types.chain(weak).chain(externals).chain(exceptions) {
        let mut build = Build::new();
        build.add("Own", &want);
        let (compiled, answer) = build.compile("Own", &have, true);
        let expected = if accepted { CHECKED } else { REFUSED };
        if answer != expected || compiled.is_ok() != accepted {
            wrong.push(format!("{want}\n / {have}\n  {answer:?}, {compiled:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Programs with private types that are no row, with OCaml's verdict: what is private is
/// matched and read, and not built.
#[test]
fn private_types_have_todays_verdict() {
    let build = Build::new();
    for (text, accepted) in [
        ("type t = private int", true),
        ("type t = private int\nlet f = (x: t) => (x :> int)", true),
        ("type t = private int\nlet x: t = 1", false),
        ("type t = private int\nlet f = (x: t): int => x", false),
        ("type t = private A | B\nlet x = A", false),
        (
            "type t = private A | B\nlet f = (x: t) => switch x { | A => 1 | B => 2 }",
            true,
        ),
        ("type t = private {a: int}\nlet x = {a: 1}", false),
        ("type t = private {a: int}\nlet f = (x: t) => x.a", true),
        (
            "type t = private {mutable a: int}\nlet f = (x: t) => x.a = 1",
            true,
        ),
        (
            "type t = private {a: int}\nlet f = (x: t) => {...x, a: 2}",
            false,
        ),
        ("type t = private {a: int}\nlet f = ({a}: t) => a", true),
        ("type rec t = private t", false),
        ("type rec t = private array<t>", false),
        ("type rec t = private u and u = private t", false),
        ("type rec t = private u and u = t", false),
        (
            "type rec t = private u and u = private int\nlet f = (x: t) => (x :> int)",
            true,
        ),
        ("type rec t = private u and u = {a: t}", true),
        ("type t<+'a> = private array<'a>", false),
        ("type t<+'a> = private 'a => int", false),
        ("type t<-'a> = private 'a => int", true),
        ("type t<'a> = private int", true),
        ("type t<+'a> = private int", true),
        ("type t<'a> = private {a: 'a}", true),
        ("type t<+'a> = private {mutable a: 'a}", false),
        ("type rec t<'a> = private array<t<array<'a>>>", false),
        ("type t<'a> = private 'a constraint 'a = int", true),
        (
            "type t = private int\ntype u = private t\nlet f = (x: u) => (x :> int)",
            true,
        ),
        (
            "type t = private int\nlet a: array<t> = []\nlet f = () => (a :> array<int>)",
            false,
        ),
        (
            "type t = private int\nlet f = (x: t) => switch x { | 1 => 1 | _ => 2 }",
            false,
        ),
        ("type t = private A(int)\nlet f = (A(n): t) => n", true),
        (
            "type rec t = private A(t) | B\nlet f = (x: t) => switch x { | A(A(_)) => 1 | A(B) => 2 | B => 3 }",
            true,
        ),
        ("@immediate type t = private int", true),
        ("@immediate type t = private string", false),
        (
            "type t = private option<int>\nlet f = (x: t) => switch x { | Some(n) => n | None => 0 }",
            false,
        ),
        (
            "type u = {a: int}\ntype t = private u\nlet f = (x: t) => x.a",
            false,
        ),
        ("type u = A | B\ntype t = private u\nlet x: t = A", false),
        (
            "type u = A | B\ntype t = private u\nlet f = (x: t) => switch x { | A => 1 | B => 2 }",
            false,
        ),
        ("type t = private int => int\nlet f = (x: t) => x(1)", false),
        (
            "type t = private {a: int, b: int}\nlet f = (x: t) => {let {a} = x; a}",
            true,
        ),
        (
            "type t = private (int, int)\nlet f = (x: t) => {let (a, _) = x; a}",
            false,
        ),
    ] {
        assert_eq!(build.accepts("Case", text), accepted, "{text}");
    }
}

/// The opens and flags a file sets for itself, and those of the build.
#[test]
fn a_unit_is_checked_with_its_opens() {
    let mut build = Build::new();
    build.add("Dep", "module Sub = {type inner = int}");
    build.add("Stdlib", "type only = int");
    let config = "@@config({flags: [\"-open\", \"Dep.Sub\"]})\n";
    assert!(build.accepts("Case", &format!("{config}type t = inner")));
    assert!(!build.accepts("Case", "type t = inner"));
    assert!(!build.accepts("Case", "type t = only"));
    build.options.nopervasives = false;
    assert!(build.accepts("Case", "type t = only"));
    let config = "@@config({flags: [\"-nopervasives\"]})\n";
    assert!(!build.accepts("Case", &format!("{config}type t = only")));
}

/// A module of a package that is not a dependency is not there.
#[test]
fn a_unit_outside_the_load_path_is_not_found() {
    let mut build = Build::new();
    let mut info = InMemoryModuleInfo::new("Far.res".into(), true, Default::default(), false);
    info.package_root = Some(Arc::new(PathBuf::from("/far")));
    build.add_as("Far", "type t = int", info);
    build.options.visible_package_roots = Some(vec![PathBuf::from("/far")]);
    assert!(build.accepts("Case", "type t = Far.t"));
    build.options.visible_package_roots = Some(vec![PathBuf::from("/near")]);
    assert!(!build.accepts("Case", "type t = Far.t"));
}

/// Two builds of one thread: the second has a worker of its own.
#[test]
fn a_new_build_has_a_new_worker() {
    std::thread::spawn(|| {
        for text in ["type t = int", "type t = string"] {
            begin_build();
            let mut build = Build::new();
            build.add("Dep", text);
            assert!(build.accepts("Case", "type t = Dep.t"));
            assert_eq!(units_read(), 1, "{text}");
        }
    })
    .join()
    .unwrap();
}

/// A unit compiled again, as in a build that watches: what the registry has of
/// it from before is not there for its own code. OCaml's answer to all of these
/// is "The module or file Own can't be found." (compiler/ml/env.ml:1094, 1134).
#[test]
fn a_unit_does_not_find_what_it_was() {
    let mut build = Build::new();
    build.add(
        "Own",
        "type u = int\ntype gone = int\nmodule M = {type inner = int}",
    );
    build.add("Dep", "type kept = Own.gone");
    for text in [
        "type u = int\ntype t = Own.u",
        "type t = Own.gone",
        "type t = Own.M.inner",
    ] {
        assert!(!build.accepts("Own", text), "{text}");
        let (compiled, _) = build.compile("Own", text, false);
        let error = compiled.unwrap_err();
        assert!(error.contains("Own can't be found"), "{error}");
        // Any other unit does.
        assert!(build.accepts("Case", text), "{text}");
    }
    // A value, a module and an open are looked up by the same rule.
    for text in [
        "let x: Own.u = 1",
        "module N = Own.M",
        "open Own",
        "include Own.M",
    ] {
        let (compiled, _) = build.compile("Own", text, false);
        assert!(compiled.is_err(), "{text}");
        assert_eq!(build.compile("Case", text, false).0.err(), None, "{text}");
    }
    // An `-open` of the unit is passed over, one of a module in it is an error.
    build.open(&["Own"]);
    assert!(build.accepts("Own", "type t = int"));
    assert!(!build.accepts("Own", "type t = gone"));
    build.open(&["Own.M"]);
    assert!(!build.accepts("Own", "type t = inner"));
    assert!(!build.accepts("Own", "type t = int"));
    assert!(build.accepts("Case", "type t = inner"));
}

/// An `-open` is looked up as any path is: a module of an earlier one comes
/// before a unit of its name (compiler/ml/env.ml:1114-1136). OCaml's answers.
#[test]
fn an_open_finds_a_module_before_a_unit() {
    let mut build = Build::opening(&["Dep", "Shape"]);
    build.add("Dep", "module Shape = {type inner = int}");
    build.add("Shape", "type outer = int");
    assert!(build.accepts("Case", "type t = inner"));
    assert!(!build.accepts("Case", "type t = outer"));
    build.open(&["Shape", "Dep"]);
    assert!(build.accepts("Case", "type t = outer"));
    assert!(!build.accepts("Case", "type t = inner"));
    // A module of the Stdlib, and a unit of the project.
    build.add("Stdlib", "module Array = {type arrayLike = int}");
    build.add("Array", "type foo = int");
    build.options.nopervasives = false;
    build.open(&["Array"]);
    assert!(build.accepts("Case", "type t = arrayLike"));
    assert!(!build.accepts("Case", "type t = foo"));
}

/// A unit that is not in the registry is loaded for each unit that names it,
/// and is one unit to the worker. `t` is no `int`: today's checker does not
/// know that a type of such a unit is immediate, and the published texts differ.
#[test]
fn a_loaded_unit_is_converted_once_a_build() {
    let directory = tempfile::tempdir().unwrap();
    let file = directory.path().join("Leaf.res");
    std::fs::write(&file, "type a = int\ntype t = string\n").unwrap();
    std::thread::spawn(move || {
        let mut build = Build::new();
        build
            .registry
            .insert_source_fallback_path("Leaf".to_string(), file);
        for at in 0..5 {
            assert!(build.accepts(&format!("Case{at}"), "type t = Leaf.t"));
            assert_eq!(units_read(), 1);
        }
    })
    .join()
    .unwrap();
}
