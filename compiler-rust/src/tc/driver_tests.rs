//! The road from a compile to the new checker (R5a-10, CHECKER_REWRITE 10.19):
//! `compile_source_in_process` under `both`, and what the checker was asked and
//! answered. What it answers for a unit it is given is `unit_tests`'.

use super::Stop;
use super::bridge::units::units_read;
use super::decl_oracle::Rng;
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

/// A spread `...t` whose `t` is named in each of these ways has the answer of OCaml, which
/// is the same for all of them: `Ctype.extract_concrete_typedecl` looks the declaration up
/// in the environment (compiler/ml/record_type_spread.ml:122-131), where the types a module
/// declares are named through it.
#[test]
fn a_spread_finds_the_type_however_its_module_is_named() {
    // Around the declarations BODY, and the path of the module that has them.
    let modules = [
        ("module M = {BODY}", "M."),
        ("module M = {BODY}\nmodule N = M", "N."),
        ("module M = {BODY}\nmodule N = M\nmodule O = N", "O."),
        ("module M = {BODY}\nmodule K = {module N = M}", "K.N."),
        (
            "module M = {BODY}\nmodule K = {module N = M}\nmodule P = K",
            "P.N.",
        ),
        ("module M = {module I = {BODY}}\nmodule N = M", "N.I."),
        (
            "module M = {module I = {module J = {BODY}}}\nmodule N = M\nmodule O = N.I",
            "O.J.",
        ),
        ("module M = {BODY}\nmodule K = {module N = M}\nopen K", "N."),
        ("module M = {BODY}\nmodule N = M\nopen N", ""),
        ("module M = {BODY}\nmodule N = {include M}", "N."),
        (
            "module M = {BODY}\nmodule K = {module N = M}\nmodule Q = {include K}",
            "Q.N.",
        ),
        (
            "module F = (X: {type x}) => {BODY}\nmodule N = F({type x = int})",
            "N.",
        ),
        (
            "module F = (X: {type x}) => {BODY}\nmodule N = F({type x = int})\nmodule O = N",
            "O.",
        ),
        ("module M: {BODY} = {BODY}\nmodule N = M", "N."),
    ];
    // The declarations, the type with the spread, a use of it, and whether it is accepted.
    let shapes = [
        (
            "type u = U\ntype t = {x: u, @as(\"k\") z?: string}",
            "type q = {...%t, y: int}\nlet v: q = {x: %U, y: 1}\nlet w = v.x",
            true,
        ),
        (
            "type u = U\ntype t = {x: u}",
            "type q = {...%t}\nlet v: q = {x: %U}",
            true,
        ),
        (
            "type t<'a, 'b> = {x: 'a, mutable y: array<'b>}",
            "type q<'c> = {...%t<'c, int>, z: int}\nlet v: q<string> = {x: \"\", y: [1], z: 1}\nlet () = v.y = []",
            true,
        ),
        (
            "type t<'a, 'b> = {x: 'a, mutable y: array<'b>}",
            "type q<'c> = {...%t<'c, int>, z: int}\nlet v: q<string> = {x: 1, y: [1], z: 1}",
            false,
        ),
        (
            "type s<'a> = {x: 'a}\ntype t<'a> = s<'a>",
            "type q = {...%t<int>, z: int}\nlet v: q = {x: 1, z: 1}",
            true,
        ),
        (
            "type t<'a> = {f: 'b. ('b, 'a) => 'b}",
            "type q = {...%t<int>, z: int}\nlet v: q = {f: (x, _) => x, z: 1}\nlet w = v.f(\"\", 1)",
            true,
        ),
        (
            "type u = U\ntype t = {x: u}",
            "type q = A({...%t, y: int}) | B\nlet v = A({x: %U, y: 1})",
            true,
        ),
        (
            "type t = {x: int}",
            "type q = {...%t, x: int}\nlet v: q = {x: 1}",
            false,
        ),
        (
            "type t = {x: int}",
            "type q = {...%t}\nlet v: q = {\"x\": 1}",
            false,
        ),
        (
            "type t = {\"x\": int}",
            "type q = {...%t}\nlet v: q = {\"x\": 1}",
            true,
        ),
        ("type t = {\"x\": int}", "type q = {...%t, y: int}", false),
        ("type t", "type q = {...%t, y: int}", false),
        ("type t = A", "type q = {...%t, y: int}", false),
        (
            "type u = U\ntype t = | @as(\"a\") A(u) | B({x: u}) | C",
            "type q = | ...%t | D\nlet v: q = A(%U)\nlet f = (x: q) => switch x {| A(_) => 1 | B(_) => 2 | C | D => 3}",
            true,
        ),
        ("type t<'a> = A('a)", "type q = | ...%t<int> | D", false),
        ("type t = A | B", "type q = | ...%t | B", false),
    ];
    let mut build = Build::new();
    build.options.checker = CheckerChoice::Old;
    let check = |build: &Build, text: &str, accepted: bool| {
        let (compiled, _) = build.compile("Case", text, false);
        assert_eq!(compiled.is_ok(), accepted, "{text}\n{compiled:?}");
    };
    for (at, (body, uses, accepted)) in shapes.into_iter().enumerate() {
        for (module, path) in modules {
            let module = module.replace("BODY", body);
            let uses = uses.replace('%', path);
            check(&build, &format!("{module}\n{uses}"), accepted);
        }
        let unit = format!("L{at}");
        build.add(&unit, &format!("{body}\nmodule Sub = {{{body}}}"));
        for module in [
            format!("module N = {unit}"),
            format!("module N = {unit}.Sub"),
        ] {
            let uses = uses.replace('%', "N.");
            check(&build, &format!("{module}\n{uses}"), accepted);
        }
    }
}

/// `-open Mid -open K` with `module K` in `Mid` opens `Mid.K`, also when there
/// is a unit `K`: the reads name what was opened, not what was written.
#[test]
fn an_open_reads_the_module_it_resolved_to() {
    use crate::cmi::item_deps::ModuleUse;
    let mut build = Build::new();
    build.options.checker = CheckerChoice::Old;
    build.options.collect_unit_reads = true;
    build.add("K", "let other = 1");
    build.add("Mid", "module K = {let one = 1; module N = {let two = 2}}");
    for (opens, expected) in [
        (&["Mid", "K"][..], &["Mid", "Mid.K"][..]),
        (&["Mid", "K", "N"], &["Mid", "Mid.K", "Mid.K.N"]),
        (&["Mid", "K.N"], &["Mid", "Mid.K.N"]),
        (&["K", "Mid.K"], &["K", "Mid.K"]),
    ] {
        build.open(opens);
        let compiled = crate::driver::typecheck_interface_source_in_process(
            "let x: int",
            "User.resi",
            "User",
            &build.options,
            &build.registry,
        )
        .unwrap();
        let read: Vec<String> = (compiled.unit_reads.iter())
            .filter(|read| read.module_use == ModuleUse::Opened)
            .map(|read| {
                let path = std::iter::once(&read.unit).chain(read.segs.iter());
                path.map(|name| name.as_str()).collect::<Vec<_>>().join(".")
            })
            .collect();
        assert_eq!(read, expected, "{opens:?}");
    }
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
    // What a declaration says its values are at run time.
    let represented = [
        ("@unboxed type t = A(int)", "@unboxed type t = A(int)", true),
        ("type t = A(int)", "@unboxed type t = A(int)", false),
        ("@unboxed type t = A(int)", "type t = A(int)", false),
        ("type t", "@unboxed type t = A(int)", true),
        (
            "@unboxed type t = A(int) | B(string)",
            "@unboxed type t = A(int) | B(string)",
            true,
        ),
        (
            "@unboxed type t = {a: int}",
            "@unboxed type t = {a: int}",
            true,
        ),
        ("type t = {a: int}", "@unboxed type t = {a: int}", false),
        ("@unboxed type t = {a: int}", "type t = {a: int}", false),
        (
            "@tag(\"k\") type t = A(int) | B(int)",
            "@tag(\"k\") type t = A(int) | B(int)",
            true,
        ),
        (
            "@tag(\"j\") type t = A(int) | B(int)",
            "@tag(\"k\") type t = A(int) | B(int)",
            false,
        ),
        (
            "type t = A(int) | B(int)",
            "@tag(\"k\") type t = A(int) | B(int)",
            false,
        ),
        (
            "@tag(\"k\") type t = A(int) | B(int)",
            "type t = A(int) | B(int)",
            false,
        ),
        (
            "type t = | @as(\"x\") A | B",
            "type t = | @as(\"x\") A | B",
            true,
        ),
        ("type t = A | B", "type t = | @as(\"x\") A | B", false),
        ("type t = | @as(\"x\") A | B", "type t = A | B", false),
        ("type t = A | B", "type t = | @as(\"A\") A | B", true),
        ("type t = | @as(\"A\") A | B", "type t = A | B", true),
        ("type t = | @as(1) A | B", "type t = | @as(1) A | B", true),
        ("type t = | @as(1.) A | B", "type t = | @as(1) A | B", false),
        ("type t = | @as(2) A | B", "type t = | @as(1) A | B", false),
        (
            "type t = | @as(undefined) A | B",
            "type t = | @as(null) A | B",
            false,
        ),
        (
            "type t = | @as(\"x\") A(int) | B(int)",
            "type t = | @as(\"x\") A(int) | B(int)",
            true,
        ),
        (
            "type t = A(int) | B(int)",
            "type t = | @as(\"x\") A(int) | B(int)",
            false,
        ),
        (
            "@unboxed type t = A(int) | B(string)",
            "@unboxed type t = | @as(\"x\") A(int) | B(string)",
            true,
        ),
        (
            "@unboxed type t = | @as(null) N | S(string)",
            "@unboxed type t = | @as(null) N | S(string)",
            true,
        ),
        (
            "@unboxed type t = | @as(undefined) N | S(string)",
            "@unboxed type t = | @as(null) N | S(string)",
            false,
        ),
        (
            "type u\n@unboxed type t = A(u)",
            "type u = int\n@unboxed type t = A(u)",
            true,
        ),
        (
            "type u\n@unboxed type t = N | A(u)",
            "type u = int\n@unboxed type t = N | A(u)",
            true,
        ),
        (
            "type t = {@as(\"x\") a: int}",
            "type t = {@as(\"x\") a: int}",
            true,
        ),
        ("type t = {a: int}", "type t = {@as(\"x\") a: int}", false),
        ("type t = {@as(\"x\") a: int}", "type t = {a: int}", false),
        ("type t = {a: int}", "type t = {@as(\"a\") a: int}", true),
        (
            "type t = {@as(\"0\") a: int}",
            "type t = {@as(\"0\") a: int}",
            true,
        ),
        (
            "type t = {@as(\"y\") a: int, b: int}",
            "type t = {@as(\"x\") a: int, b: int}",
            false,
        ),
        ("type t", "@tag(\"k\") type t = A(int) | B(int)", false),
        (
            "@tag(\"k\") type t",
            "@tag(\"k\") type t = A(int) | B(int)",
            false,
        ),
        ("@tag(\"k\") type t", "type t = A(int) | B(int)", true),
        ("@tag(\"k\") type t", "@tag(\"k\") type t = {a: int}", true),
        ("@tag(\"k\") type t", "@tag(\"k\") type t", true),
        ("type t", "@unboxed @tag(\"k\") type t = A(int) | B", false),
        ("@notUndefined type t", "type t = int", true),
        ("@notUndefined type t", "type t = option<int>", false),
        ("@notUndefined type t", "type t", true),
        ("@notUndefined type t", "@notUndefined type t", true),
        ("type t", "@notUndefined type t", true),
        ("@notUndefined type t", "type t = {a: int}", true),
        ("@notUndefined type t", "type t = A | B", true),
        (
            "@notUndefined type t",
            "@unboxed type t = A(option<int>)",
            false,
        ),
        ("@notUndefined type t<'a>", "type t<'a> = 'a", false),
        ("@notUndefined type t<'a>", "type t<'a> = array<'a>", true),
        ("@notUndefined type t", "type t = unit", false),
        ("@notUndefined type t", "type t = {\"a\": int}", true),
        ("@notUndefined type t", "type t = private int", true),
        ("@notUndefined type t", "type t = int => int", true),
        ("@notUndefined type t", "type t = (int, int)", true),
        ("@notUndefined type t", "type t = unknown", false),
        (
            "@instanceOf(\"X\") type t",
            "@instanceOf(\"X\") type t",
            true,
        ),
        (
            "@instanceOf(\"Y\") type t",
            "@instanceOf(\"X\") type t",
            false,
        ),
        ("type t", "@instanceOf(\"X\") type t", true),
        ("@instanceOf(\"X\") type t", "type t", false),
        ("@notUndefined type t", "@instanceOf(\"X\") type t", true),
        ("@instanceOf(\"X\") type t", "@notUndefined type t", false),
        (
            "@typeOf(\"string\") type t",
            "@typeOf(\"string\") type t = string",
            true,
        ),
        ("@typeOf(\"string\") type t", "type t = string", true),
        ("@typeOf(\"string\") type t", "type t = int", false),
        ("@typeOf(\"object\") type t", "type t = {a: int}", true),
        ("@typeOf(\"function\") type t", "type t = int => int", true),
        ("@typeOf(\"object\") type t", "type t = array<int>", false),
        ("@typeOf(\"string\") type t", "type t = A | B", false),
        (
            "type u\n@typeOf(\"string\") type t",
            "type u = string\ntype t = u",
            true,
        ),
        (
            "@typeOf(\"string\") type t",
            "@unboxed type t = {a: string}",
            false,
        ),
        (
            "@unboxed type t = private A(int)",
            "@unboxed type t = A(int)",
            true,
        ),
        ("@immediate type t", "@unboxed type t = A(int)", true),
        ("@immediate type t", "@unboxed type t = A(string)", false),
        ("type t<+'a>", "@unboxed type t<'a> = A('a)", true),
        ("type t = {a: int}", "@unboxed type t = A(int)", false),
    ]
    .map(|(want, have, accepted)| (want.to_string(), have.to_string(), accepted));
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
    let types = TYPES.iter().map(|&(want, have, differs)| {
        let accepted = differs.is_empty() || differs.starts_with("= ");
        (want.to_string(), have.to_string(), accepted)
    });
    let weak = weak
        .map(|(want, have, accepted)| (format!("{CELL}{want}"), format!("{CELL}{have}"), accepted));
    let mut wrong = Vec::new();
    for (want, have, accepted) in types
        .chain(weak)
        .chain(represented)
        .chain(externals)
        .chain(exceptions)
    {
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

/// What the programs of [`REPEATED`] repeat.
const REPEATED_TYPES: &str = r#"type v = A | B(int)
type r = {a: int, mutable b: string, c?: int}
type p<'a> = P('a) | Q
type two<'a, 'b> = {x: 'a, y: 'b => unit}
type pv = private A | B(int)
type pr = private {a: int}
type abs
type ab = v
type again = v = A | B(int)
type d = @deprecated("no") D | E
@deprecated("no") type dt = F | G
type rec self = Leaf | Node(self, self)
type rec g<'a> = N(int): g<int> | M: g<string>
type con<'a> = K('a) constraint 'a = int
type inv<'a> = {mutable i: 'a}
type fn = Fn(v => r)
@unboxed type ub = U(int)
@tag("k") type tg = T(int) | S(int)
type asv = | @as("x") X | Y
type asr = {@as("x") f: int}
type inl = I({a: int})"#;

/// Types that repeat another with its members, with OCaml's verdict (`check_coherence`,
/// compiler/ml/typedecl.ml:901).
const REPEATED: &[(&str, bool)] = &[
    ("type v = Far.v = A | B(int)", true),
    (
        "type v = Far.v = A | B(int)\nlet f = (x: Far.v): v => x\nlet y: Far.v = A",
        true,
    ),
    ("type v = Far.v = A", false),
    ("type v = Far.v = A | B(int) | C", false),
    ("type v = Far.v = B(int) | A", false),
    ("type v = Far.v = A | B(string)", false),
    ("type v = Far.v = A | B(int, int)", false),
    ("type v = Far.v = A | C(int)", false),
    ("type v = Far.v = {a: int}", false),
    (
        "type r = Far.r = {a: int, mutable b: string, c?: int}",
        true,
    ),
    ("type r = Far.r = {a: int, b: string, c?: int}", false),
    (
        "type r = Far.r = {a: int, mutable b: string, c: int}",
        false,
    ),
    (
        "type r = Far.r = {a: int, mutable b: string, c: option<int>}",
        false,
    ),
    (
        "type r = Far.r = {mutable b: string, a: int, c?: int}",
        false,
    ),
    ("type r = Far.r = {a: int, mutable b: string}", false),
    (
        "type r = Far.r = {a: string, mutable b: string, c?: int}",
        false,
    ),
    ("type p<'a> = Far.p<'a> = P('a) | Q", true),
    ("type p<'b> = Far.p<'b> = P('b) | Q", true),
    ("type p = Far.p<int> = P(int) | Q", false),
    ("type p<'a> = Far.p<int> = P(int) | Q", false),
    ("type p<'a, 'b> = Far.p<'a> = P('a) | Q", false),
    ("type p<'a> = Far.p<array<'a>> = P(array<'a>) | Q", false),
    ("type p<'a> = Far.p<'a> = P(int) | Q", false),
    (
        "type two<'a, 'b> = Far.two<'a, 'b> = {x: 'a, y: 'b => unit}",
        true,
    ),
    (
        "type two<'a, 'b> = Far.two<'b, 'a> = {x: 'b, y: 'a => unit}",
        false,
    ),
    (
        "type two<'b, 'a> = Far.two<'b, 'a> = {x: 'b, y: 'a => unit}",
        true,
    ),
    (
        "type two<+'a, -'b> = Far.two<'a, 'b> = {x: 'a, y: 'b => unit}",
        true,
    ),
    (
        "type two<-'a, +'b> = Far.two<'a, 'b> = {x: 'a, y: 'b => unit}",
        false,
    ),
    ("type v = Far.pv = A | B(int)", false),
    ("type v = Far.pv = private A | B(int)", true),
    ("type v = Far.v = private A | B(int)", true),
    ("type v = Far.v = private A | B(int)\nlet x: v = A", false),
    (
        "type v = Far.v = private A | B(int)\nlet x: Far.v = A\nlet y = (x :> v)",
        false,
    ),
    ("type r = Far.pr = {a: int}", false),
    (
        "type r = Far.pr = private {a: int}\nlet f = (x: r) => x.a",
        true,
    ),
    ("type v = Far.abs = A", false),
    ("type v = Far.ab = A | B(int)", false),
    ("type v = Far.again = A | B(int)", true),
    (
        "type v = Far.again = A | B(int)\nlet f = (x: v): Far.v => x",
        true,
    ),
    ("type v = int = A | B(int)", false),
    ("type v = array<int> = A", false),
    ("type v = (int, int) = A", false),
    ("type v = int => int = A", false),
    ("type v<'a> = 'a = A", false),
    ("type v = no = A", false),
    ("type v = Far.nothere = A", false),
    ("type d = Far.d = D | E", true),
    ("type d = Far.d = @deprecated(\"no\") D | E", true),
    ("type d = Far.d = @deprecated(\"other\") D | E", true),
    ("type d = Far.dt = F | G", true),
    ("@deprecated(\"no\") type d = Far.dt = F | G", true),
    ("type u = Far.ub = U(int)", false),
    ("type u = Far.tg = T(int) | S(int)", false),
    ("type u = Far.asv = X | Y", false),
    ("type u = Far.asr = {f: int}", false),
    ("type u = Far.inl = I(int)", false),
    ("type u = Far.inl = I({a: int})", true),
    ("type u = Far.inl = I({a: string})", false),
    ("type u = Far.inl = I({mutable a: int})", false),
    ("type u = Far.inl = | ...Far.inl", true),
    (
        "type u = Far.inl = I({a: int})\nlet x: Far.inl = I({a: 1})\nlet f = (x: Far.inl): u => x",
        true,
    ),
    ("type rec s = Far.self = Leaf | Node(s, s)", true),
    (
        "type rec s = Far.self = Leaf | Node(Far.self, s)\nlet x = Node(Leaf, Leaf)",
        true,
    ),
    ("type rec s = Far.self = Leaf | Node(int, s)", false),
    ("type s = Far.self = Leaf | Node(Far.self, Far.self)", true),
    (
        "type rec g<'a> = Far.g<'a> = N(int): g<int> | M: g<string>",
        true,
    ),
    (
        "type rec g<'a> = Far.g<'a> = N(int): g<int> | M: g<int>",
        false,
    ),
    ("type rec g<'a> = Far.g<'a> = N(int) | M", false),
    ("type c<'a> = Far.con<'a> = K('a) constraint 'a = int", true),
    ("type c<'a> = Far.con<'a> = K('a)", true),
    ("type i<'a> = Far.inv<'a> = {mutable i: 'a}", true),
    ("type i<+'a> = Far.inv<'a> = {mutable i: 'a}", false),
    ("type fn = Far.fn = Fn(Far.v => Far.r)", true),
    (
        "type rec a = Far.v = A | B(int) and b = a = A | B(int)",
        true,
    ),
    (
        "type rec b = a = A | B(int) and a = Far.v = A | B(int)",
        true,
    ),
    ("type rec t = t = A", false),
    ("type rec t = u = A and u = t = A", false),
    ("type o<'a> = option<'a> = None | Some('a)", true),
    ("type l<'a> = list<'a> = Nil", false),
    ("type b = bool = True | False", false),
    (
        "type rs<'a, 'b> = result<'a, 'b> = Ok('a) | Error('b)",
        true,
    ),
    (
        "type rs<'a, 'b> = result<'a, 'b> = Error('b) | Ok('a)",
        false,
    ),
    ("type e = exn = A", false),
    (
        "module M = {type v = Far.v = A | B(int)}\nlet x: M.v = A\nlet f = (x: Far.v) => x\nlet y = f(x)",
        true,
    ),
    (
        "type v = Far.v = A | B(int)\nlet f = x => switch x { | A => 0 | B(n) => n }\nlet z = f((A: Far.v))",
        true,
    ),
    (
        "type r = Far.r = {a: int, mutable b: string, c?: int}\nlet f = (x: Far.r) => x.a\nlet y = f({a: 1, b: \"\"})\nlet z = {a: 2, b: \"\"}",
        true,
    ),
    (
        "type v = Far.v = A | B(int)\ntype w = v = A | B(int)\nlet x: w = B(2)\nlet y: Far.v = x",
        true,
    ),
    ("@immediate type v = Far.v = A | B(int)", false),
    (
        "type v = Far.v = A | B(int)\ntype b = array<v>\nlet x: b = [A]\nlet y: array<Far.v> = x",
        true,
    ),
];

/// Each of a type of another unit and of one of a module of the unit.
#[test]
fn repeated_types_have_todays_verdict() {
    let mut build = Build::new();
    build.add("Far", REPEATED_TYPES);
    let mut wrong = Vec::new();
    let mut judge = |text: &str, accepted: bool| {
        let (compiled, answer) = build.compile("Case", text, false);
        let expected = if accepted { CHECKED } else { REFUSED };
        if answer != expected || compiled.is_ok() != accepted {
            wrong.push(format!(
                "{accepted} {answer:?}: {text}\n{:?}",
                compiled.err()
            ));
        }
    };
    for &(text, accepted) in REPEATED {
        judge(text, accepted);
        if text.contains("Far.inl") {
            continue;
        }
        let text = text.replace("Far.", "Near.");
        judge(
            &format!("module Near = {{\n{REPEATED_TYPES}\n}}\n{text}"),
            accepted,
        );
    }
    assert!(wrong.is_empty(), "{}:\n{}", wrong.len(), wrong.join("\n"));
}

/// By group: declarations of `t` that differ in what they say of its values at run time, or
/// in the results their constructors state.
const VARIED: &[&[&str]] = &[
    // variant type
    &[
        "type t = A(int) | B(string)",
        "@unboxed type t = A(int) | B(string)",
        "@tag(\"k\") type t = A(int) | B(string)",
        "@tag(\"j\") type t = A(int) | B(string)",
    ],
    // single variant
    &[
        "type t = A(int)",
        "@unboxed type t = A(int)",
        "@tag(\"k\") type t = A(int)",
    ],
    // record type
    &["type t = {a: int}", "@unboxed type t = {a: int}"],
    // abstract
    &[
        "type t",
        "type t = string",
        "@notUndefined type t",
        "@notUndefined type t = string",
        "@instanceOf(\"X\") type t",
        "@instanceOf(\"Y\") type t",
        "@typeOf(\"string\") type t",
        "@typeOf(\"string\") type t = string",
    ],
    // constant
    &[
        "type t = | A | B",
        "type t = | @as(\"x\") A | B",
        "type t = | @as(\"y\") A | B",
        "type t = | @as(\"A\") A | B",
        "type t = | @as(1) A | B",
        "type t = | @as(1.5) A | B",
        "type t = | @as(true) A | B",
        "type t = | @as(null) A | B",
        "type t = | @as(undefined) A | B",
        "type t = | @as(1n) A | B",
    ],
    // block
    &[
        "type t = | A(int) | B(int)",
        "type t = | @as(\"x\") A(int) | B(int)",
        "type t = | @as(\"y\") A(int) | B(int)",
        "type t = | @as(\"A\") A(int) | B(int)",
        "type t = | @as(1) A(int) | B(int)",
        "type t = | @as(1.5) A(int) | B(int)",
        "type t = | @as(true) A(int) | B(int)",
        "type t = | @as(null) A(int) | B(int)",
        "type t = | @as(undefined) A(int) | B(int)",
        "type t = | @as(1n) A(int) | B(int)",
    ],
    // unboxed constant
    &[
        "@unboxed type t = | A | S(array<int>)",
        "@unboxed type t = | @as(\"x\") A | S(array<int>)",
        "@unboxed type t = | @as(\"y\") A | S(array<int>)",
        "@unboxed type t = | @as(\"A\") A | S(array<int>)",
        "@unboxed type t = | @as(1) A | S(array<int>)",
        "@unboxed type t = | @as(1.5) A | S(array<int>)",
        "@unboxed type t = | @as(true) A | S(array<int>)",
        "@unboxed type t = | @as(null) A | S(array<int>)",
        "@unboxed type t = | @as(undefined) A | S(array<int>)",
        "@unboxed type t = | @as(1n) A | S(array<int>)",
    ],
    // unboxed block
    &[
        "@unboxed type t = N | S(int)",
        "@unboxed type t = N | S(string)",
        "@unboxed type t = N | S(array<int>)",
        "@unboxed type t = N | @as(\"x\") S(int)",
        "@unboxed type t = N | @as(\"x\") S(string)",
        "@unboxed type t = N | @as(\"x\") S(array<int>)",
    ],
    // label
    &[
        "type t = {a: int, b: int}",
        "type t = {a: int, @as(\"y\") b: int}",
        "type t = {@as(\"x\") a: int, b: int}",
        "type t = {@as(\"x\") a: int, @as(\"y\") b: int}",
        "type t = {@as(\"a\") a: int, b: int}",
        "type t = {@as(\"a\") a: int, @as(\"y\") b: int}",
        "type t = {@as(\"0\") a: int, b: int}",
        "type t = {@as(\"0\") a: int, @as(\"y\") b: int}",
    ],
    // stated
    &[
        "type rec t<'a> = | I(int): t<int> | S(string): t<string>",
        "type rec t<'a> = | @as(\"x\") I(int): t<int> | S(string): t<string>",
        "@tag(\"k\") type rec t<'a> = | I(int): t<int> | S(string): t<string>",
        "@tag(\"k\") type rec t<'a> = | @as(\"x\") I(int): t<int> | S(string): t<string>",
        "@unboxed type rec t<'a> = | I(int): t<int> | S(string): t<string>",
        "@unboxed type rec t<'a> = | @as(\"x\") I(int): t<int> | S(string): t<string>",
    ],
    // gadt
    &[
        "type rec t<'a> = I(int): t<int> | S(string): t<string>",
        "type rec t<'a> = I(int): t<int> | S(string): t<int>",
        "type rec t<'a> = S(string): t<string> | I(int): t<int>",
        "type rec t<'a> = I(int): t<int>",
        "type rec t<'a> = I(int) | S(string)",
        "type rec t<'a> = I(int): t<int> | S(string)",
        "type rec t<'a> = I(string): t<int> | S(string): t<string>",
        "type rec t<'a> = I('b): t<'b> | S('b): t<'b>",
        "type rec t<'a> = I('b): t<'b> | S('b): t<array<'b>>",
        "type rec t<'a> = I('b): t<int> | S(string): t<string>",
        "type rec t<'a> = I('b, 'b): t<int> | S(string): t<string>",
        "type rec t<'a> = I('b, 'c): t<int> | S(string): t<string>",
        "type rec t<'a> = I(int): t<'b> | S(string): t<'b>",
        "type rec t<'a> = I('a) | S('a)",
        "type rec t<'a> = private I(int): t<int> | S(string): t<string>",
        "type rec t<'a> = private I(int): t<int> | S(string): t<int>",
        "type rec t<'a> = private S(string): t<string> | I(int): t<int>",
        "type rec t<'a> = private I(int): t<int>",
        "type rec t<'a> = private I(int) | S(string)",
        "type rec t<'a> = private I(int): t<int> | S(string)",
        "type rec t<'a> = private I(string): t<int> | S(string): t<string>",
        "type rec t<'a> = private I('b): t<'b> | S('b): t<'b>",
        "type rec t<'a> = private I('b): t<'b> | S('b): t<array<'b>>",
        "type rec t<'a> = private I('b): t<int> | S(string): t<string>",
        "type rec t<'a> = private I('b, 'b): t<int> | S(string): t<string>",
        "type rec t<'a> = private I('b, 'c): t<int> | S(string): t<string>",
        "type rec t<'a> = private I(int): t<'b> | S(string): t<'b>",
        "type rec t<'a> = private I('a) | S('a)",
    ],
];

/// Each two declarations of a group of [`VARIED`], as an implementation and its interface and
/// as a type and one that repeats it: what only one says, and what both say differently. The
/// message of a refused unit is today's checker's.
#[test]
fn declarations_that_vary_in_one_thing_have_todays_verdict() {
    let mut wrong = Vec::new();
    let mut accepted = [0u32; 2];
    for group in VARIED {
        for want in *group {
            let mut interface = Build::new();
            if let Err(error) = interface.compile("Own", want, false).0 {
                wrong.push(format!("{want}: {error}"));
                continue;
            }
            interface.add("Own", want);
            for have in *group {
                let mut judge = |form: usize, build: &Build, name: &str, text: &str| {
                    let (compiled, answer) = build.compile(name, text, form == 0);
                    let expected = if compiled.is_ok() { CHECKED } else { REFUSED };
                    accepted[form] += u32::from(compiled.is_ok());
                    let error = compiled.err().unwrap_or_default();
                    if answer != expected || error.contains("what today's") {
                        wrong.push(format!("{want} / {text}: {answer:?} {error}"));
                    }
                };
                judge(0, &interface, "Own", have);
                // An abstract type has nothing to repeat.
                let Some((head, body)) =
                    want.split_once(" = ").filter(|(_, body)| *body != "string")
                else {
                    continue;
                };
                let name = &head[head.rfind("t<").or(head.rfind('t')).expect("its name")..];
                let text = format!("module M = {{{have}}}\n{head} = M.{name} = {body}");
                judge(1, &Build::new(), "Case", &text);
            }
        }
    }
    println!("{accepted:?}");
    assert!(
        wrong.is_empty(),
        "{}:\n{}",
        wrong.len(),
        wrong[..wrong.len().min(10)].join("\n")
    );
    assert!(accepted.iter().all(|&count| count >= 100), "{accepted:?}");
}

/// A declaration of `t<'a>`, for [`generated_declarations_have_todays_verdict`].
#[derive(Clone)]
struct Declared {
    attribute: &'static str,
    sign: &'static str,
    private: bool,
    /// The type it abbreviates; without one it is abstract when it has no members.
    manifest: Option<&'static str>,
    record: bool,
    /// The text before the name, the name, what follows it, and its type.
    members: Vec<[&'static str; 4]>,
}

impl Declared {
    const TYPES: [&'static str; 8] = [
        "int",
        "u",
        "'a",
        "string",
        "array<'a>",
        "option<u>",
        "t<'a>",
        "'a => u",
    ];
    const ATTRIBUTES: [&'static str; 5] = [
        "",
        "@unboxed ",
        "@tag(\"k\") ",
        "@notUndefined ",
        "@immediate ",
    ];
    const TAGS: [&'static str; 5] = ["", "", "@as(\"x\") ", "@as(1) ", "@as(null) "];

    fn pick<T: Copy>(rng: &mut Rng, list: &[T]) -> T {
        list[rng.below(list.len() as u64) as usize]
    }

    fn member(rng: &mut Rng, record: bool, at: usize) -> [&'static str; 4] {
        let ty = Self::pick(rng, &Self::TYPES);
        match record {
            true => [
                Self::pick(rng, &["", "", "@as(\"x\") ", "mutable "]),
                ["f", "g", "h"][at],
                Self::pick(rng, &["", "", "?"]),
                ty,
            ],
            false => [
                Self::pick(rng, &Self::TAGS),
                ["A", "B", "C"][at],
                "",
                Self::pick(rng, &["", ty]),
            ],
        }
    }

    fn new(rng: &mut Rng) -> Self {
        let kind = rng.below(6);
        let record = kind < 2;
        let count = if kind < 5 {
            1 + rng.below(3) as usize
        } else {
            0
        };
        Declared {
            attribute: match rng.below(2) {
                0 => "",
                _ => Self::pick(rng, &Self::ATTRIBUTES),
            },
            sign: Self::pick(rng, &["", "", "", "+", "-"]),
            private: rng.below(5) == 0,
            manifest: (count == 0).then(|| Self::pick(rng, &Self::TYPES)),
            record,
            members: (0..count).map(|at| Self::member(rng, record, at)).collect(),
        }
    }

    /// One thing changed, or nothing.
    fn change(&mut self, rng: &mut Rng) {
        let at = rng.below(self.members.len().max(1) as u64) as usize;
        match rng.below(9) {
            0 => self.attribute = Self::pick(rng, &Self::ATTRIBUTES),
            1 => self.sign = Self::pick(rng, &["", "+", "-"]),
            2 => self.private = !self.private,
            3 => {
                self.manifest = None;
                self.members.clear();
                self.private = false;
            }
            4 if !self.members.is_empty() => {
                let name = self.members[at][1];
                self.members[at] = Self::member(rng, self.record, at);
                self.members[at][1] = name;
            }
            5 if self.members.len() > 1 => self.members.swap(0, 1),
            6 if self.members.len() > 1 => {
                self.members.remove(at);
            }
            7 if !self.members.is_empty() => {
                self.members[at][1] = if self.record { "z" } else { "Z" };
            }
            _ => {}
        }
    }

    /// The declaration, repeating `other` when there is one.
    fn text(&self, other: &str) -> String {
        let members = self
            .members
            .iter()
            .map(|&[before, name, after, ty]| match self.record {
                // The keyword comes after an attribute.
                true => format!("{before}{name}{after}: {ty}, "),
                false if ty.is_empty() => format!("| {before}{name} "),
                false => format!("| {before}{name}({ty}) "),
            });
        let members = members.collect::<String>();
        let body = match self.manifest {
            Some(ty) => ty.to_string(),
            None if self.record && !members.is_empty() => format!("{{{members}}}"),
            None => members,
        };
        let private = if self.private { "private " } else { "" };
        let body = match body.is_empty() {
            true => String::new(),
            false => format!(" = {other}{private}{body}"),
        };
        let rec = if body.contains("t<'a>") { "rec " } else { "" };
        format!("{}type {rec}t<{}'a>{body}\n", self.attribute, self.sign)
    }
}

/// An implementation with an interface that is it but for a thing or two, and a type that
/// repeats another so: both checkers have one verdict. One that is no declaration by itself,
/// or an interface that is none, is passed over.
#[test]
fn generated_declarations_have_todays_verdict() {
    let mut wrong = Vec::new();
    // By form: refused and accepted.
    let mut counts = [[0u32; 2]; 2];
    for seed in 0..3_000 {
        let mut rng = Rng(seed);
        let have = Declared::new(&mut rng);
        let mut want = have.clone();
        for _ in 0..rng.below(3) {
            want.change(&mut rng);
        }
        let shown = Declared::pick(&mut rng, &["type u = int\n", "type u\n"]);
        let have = format!("type u = int\n{}", have.text(""));
        let mut build = Build::new();
        if build.compile("Case", &have, false).0.is_err() {
            continue;
        }
        let interface = format!("{shown}{}", want.text(""));
        let repeats = (!want.members.is_empty()).then(|| {
            format!(
                "module Near = {{\n{have}}}\ntype u = Near.u\n{}",
                want.text("Near.t<'a> = ")
            )
        });
        let mut judge =
            |form: usize, build: &Build, name: &str, text: &str, has_interface: bool| {
                let (compiled, answer) = build.compile(name, text, has_interface);
                let accepted = compiled.is_ok();
                let expected = if accepted { CHECKED } else { REFUSED };
                let error = compiled.err().unwrap_or_default();
                if answer != expected || error.contains("what today's") {
                    wrong.push(format!("{seed}: {interface} / {text}  {answer:?} {error}"));
                }
                counts[form][usize::from(accepted)] += 1;
            };
        if build.compile("Own", &interface, false).0.is_ok() {
            build.add("Own", &interface);
            judge(0, &build, "Own", &have, true);
        }
        if let Some(text) = repeats {
            judge(1, &build, "Case", &text, false);
        }
    }
    println!("{counts:?}");
    assert!(
        wrong.is_empty(),
        "{}:\n{}",
        wrong.len(),
        wrong[..wrong.len().min(10)].join("\n")
    );
    assert!(
        counts.iter().flatten().all(|&count| count >= 100),
        "{counts:?}"
    );
}

/// A member of a known type is the innermost in scope of that type or of one that
/// repeats it (compiler/ml/typecore.ml:1011-1016), which can be private where the known
/// one is not. The verdicts are OCaml's.
#[test]
fn a_repeated_type_in_scope_gives_the_member() {
    const V: &str = "type v = Far.t = private A | B(int)";
    const S: &str = "type s = Far.r = private {a: int}";
    let nested = format!("module N = {{{V}}}");
    let local = format!("module M = {{{V}}}");
    for (mid, text, accepted) in [
        (V, "open Mid\nlet x: Far.t = A", false),
        (V, "open! Mid\nlet x: Far.t = A", false),
        (V, "let x: Far.t = A", true),
        (V, "open! Mid\nopen Far\nlet x: t = A", true),
        (S, "open! Mid\nlet x: Far.r = {a: 1}", false),
        (S, "open! Mid\nlet x = (y: Far.r) => y.a", true),
        (&nested, "open! Mid.N\nlet x: Far.t = A", false),
        (V, "open! Mid\ntype w = A\nlet x: Far.t = A", false),
        (V, &format!("{local}\nlet x: Far.t = A"), true),
        (V, &format!("{local}\nopen! M\nlet x: Far.t = A"), false),
        (V, "let f = () => {open! Mid\nlet x: Far.t = A\nx}", false),
        (V, "let f = () => {open! Mid\n1}\nlet x: Far.t = A", true),
    ] {
        let mut build = Build::new();
        build.add("Far", "type t = A | B(int)\ntype r = {a: int}");
        build.add("Mid", mid);
        assert_eq!(build.accepts("Case", text), accepted, "{mid} / {text}");
    }
}

/// A type can repeat a predefined one. The verdicts are OCaml's.
#[test]
fn predefined_types_can_be_repeated() {
    const UNKNOWN: &str = "@unboxed type rec t = unknown = Unknown(_): t";
    const OPTION: &str = "type t<'a> = option<'a> = None | Some('a)";
    const PRIVATE: &str = "type t<'a> = option<'a> = private None | Some('a)";
    let build = Build::new();
    let mut wrong = Vec::new();
    for (text, accepted) in [
        (UNKNOWN, true),
        ("type rec t = unknown = Unknown(_): t", false),
        ("@unboxed type rec t = unknown = Any(_): t", false),
        (
            "@unboxed type rec t = unknown = private Unknown(_): t",
            true,
        ),
        ("@unboxed type rec t = unknown = Unknown(int): t", false),
        ("@unboxed type t = unknown = Unknown(int)", false),
        (
            &format!("{UNKNOWN}\nlet x = Unknown(1)\nlet y: unknown = x"),
            true,
        ),
        (&format!("{UNKNOWN}\nlet x: unknown = Unknown(1)"), true),
        (OPTION, true),
        ("type t<'a> = option<'a> = Some('a) | None", false),
        ("type t<'a> = option<'a> = None | Some(int)", false),
        ("@unboxed type t<'a> = option<'a> = None | Some('a)", false),
        (
            &format!("{OPTION}\nlet x: option<int> = Some(1)\nlet y: t<int> = x"),
            true,
        ),
        (
            &format!(
                "{OPTION}\nlet f = x => switch x {{ | None => 0 | Some(n) => n }}\nlet y = f((Some(1): option<int>))"
            ),
            true,
        ),
        (PRIVATE, true),
        (&format!("{PRIVATE}\nlet x: option<int> = Some(1)"), false),
        (&format!("{PRIVATE}\nlet x = Some(1)"), false),
        ("type t<'a, 'b> = result<'a, 'b> = Ok('a) | Error('b)", true),
        (
            "type t<'a, 'b> = result<'a, 'b> = Error('b) | Ok('a)",
            false,
        ),
        (
            "type t<'a, 'b> = result<'a, 'b> = private Ok('a) | Error('b)",
            true,
        ),
        ("type t = bool = A | B", false),
        ("type t = unit = A", false),
        ("type t = exn = A", false),
        ("type t<'a> = list<'a> = A", false),
        ("type t<'a> = promise<'a> = A", false),
        ("type t = int = {a: int}", false),
    ] {
        let (compiled, answer) = build.compile("Case", text, false);
        let expected = if accepted { CHECKED } else { REFUSED };
        if answer != expected || compiled.is_ok() != accepted {
            wrong.push(format!(
                "{accepted} {answer:?}: {text}\n{:?}",
                compiled.err()
            ));
        }
    }
    assert!(wrong.is_empty(), "{}:\n{}", wrong.len(), wrong.join("\n"));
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
