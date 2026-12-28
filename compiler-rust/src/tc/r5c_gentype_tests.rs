//! Units with a GenType annotation by the new road (R5c, CHECKER_REWRITE.md 10.24,
//! decision 177): the generated file, the notes, the JavaScript, the publication and the
//! reads are those of today's checker.

use super::decl_oracle::{
    self, Group, Library, Rng, generate, generate_optional, generate_records, generate_variants,
    generate_wild,
};
use super::derived_road_tests::UNITS;
use super::derived_tests::{OWNER, tagged_library};
use super::r5c_fork_tests::{
    Control, Ended, Road, both, both_but_for_sharing, both_or_refused, control_library,
    none_differs, options,
};
use super::steps;
use super::walk_oracle::{self, Around, Item};
use crate::binary_ast::derive::fixtures::RECORD_LIBRARY;
use crate::cmi::persistent_env::{InMemoryModuleInfo, ModuleRegistry};
use crate::driver::checker_probe::compiled;
use crate::driver::{
    CheckerChoice, CompilerOptions, compile_source_in_process,
    typecheck_interface_source_in_process,
};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

/// GenType keeps the declarations of a unit by its name for the whole process, and the
/// tests here compile units of one name.
pub(super) fn alone() -> MutexGuard<'static, ()> {
    static ALONE: Mutex<()> = Mutex::new(());
    ALONE.lock().unwrap_or_else(PoisonError::into_inner)
}

/// The options of the fork's tests, with GenType on. Nothing is written: a test does not
/// apply what GenType answers.
pub(super) fn gentyped(opens: &[&str]) -> CompilerOptions {
    let root = std::env::temp_dir().join("annotated-units-of-the-fork");
    let flags = [
        "-bs-project-root".to_string(),
        root.to_str().expect("a name").to_string(),
        "-bs-gentype".to_string(),
    ];
    let config = crate::gentype::config::build_config_from_cli_args(None, &flags);
    CompilerOptions {
        gentype_config: Some(Arc::new(config)),
        ..options(CheckerChoice::Old, opens, "-a")
    }
}

/// `Far`, whose declarations GenType knows, and a library of components.
pub(super) fn library() -> Library {
    let mut library = Library::new(&[]);
    for (name, text) in [
        (
            "Far",
            "@genType type t = A | B(int)\n\
             @genType.as(\"Other\") type u<'x, 'y> = {x: 'x, y: 'y}\n\
             type mine = int\n\
             type again<'k> = u<'k, 'k>\n\
             type phantom<'a, 'b, 'c> = string\n\
             module N = {\n  @genType type d<'z> = array<'z>\n}\n\
             let one: t = A\n\
             let same: u<mine, mine> = {x: 1, y: 2}",
        ),
        (
            "React",
            "type element\n\
             type componentLike<'props, 'return> = 'props => 'return\n\
             type component<'props> = componentLike<'props, element>\n\
             external string: string => element = \"%identity\"\n\
             external component: componentLike<'props, element> => component<'props> = \"%component_identity\"",
        ),
    ] {
        library.add(name, text, &gentyped(&[])).expect(name);
    }
    library
}

/// What GenType wrote of both roads, for each of `texts`, all by `road`.
pub(super) fn annotated(library: &Library, options: &CompilerOptions, texts: &[&str], road: Road) {
    let mut wrong = Vec::new();
    for text in texts {
        for interface in [false, true] {
            // Only a declaration can be in either file.
            if interface && (text.contains("let ") || text.contains("@react")) {
                continue;
            }
            match both(&library.registry, options.clone(), interface, text) {
                Ok(same) if (same.road == Road::Old) != (road == Road::Old) => {
                    wrong.push(format!("{text}\n--- by the other road"));
                }
                Ok(_) => {}
                Err(difference) => wrong.push(difference),
            }
        }
    }
    none_differs(&wrong);
}

const DECLARED: &[&str] = &[
    "@genType type t = int",
    "@genType type t<'a, 'b> = {x: 'a, mutable y?: Far.u<'b, 'a>}\n@genType type u = t<int, Far.t>",
    "@genType type rec t = A | @as(\"b\") B(u) | C(int, t) and u = array<t>",
    "@genType.as(\"Named\") type t = {@as(\"other\") a: int}\n@genType type u = t",
    "@genType.opaque type t = array<int>\n@genType type u = t",
    "@genType.import(\"./shims\") type t\n@genType type u = array<t>",
    "@genType.import((\"./shims\", \"There\")) type t<'a>\n@genType type u = t<int>",
    "type hidden = Far.mine\n@genType type t = (hidden, Far.again<string>, Far.N.d<hidden>)",
    "/** said */ @genType type t = (~a: int, ~b: string=?, Far.t) => promise<unit>",
    "@@genType\ntype t = int\ntype u = option<t>",
];

const EXTERNALS: &[&str] = &[
    "@genType.import(\"./m\") external f: int => string = \"f\"",
    "@genType.import(\"./m\") external f: (~a: int, ~b: Far.t=?, unit) => array<'a> = \"f\"",
    "@genType.import((\"./m\", \"default\")) external f: Far.u<'a, 'b> => ('a, 'b) = \"f\"",
    "@genType.import(\"./m\") @genType.as(\"renamed\") external f: (int, int) => int = \"f\"",
    // One `_` for every argument, alone and below others.
    "@genType.import(\"./m\") external f: Far.u<_> => int = \"f\"",
    "@genType.import(\"./m\") external f: array<Far.phantom<_>> => (Far.u<_>, array<_>) = \"f\"",
    "@genType.import(\"./m\") external v: Far.phantom<_> = \"v\"",
    "@genType.import(\"./m\") external f: (int => (string => Far.mine), (Far.t as 'k), 'k) => 'k = \"f\"",
    "@genType.import(\"./m\") external f: (~option: option<int>=?, ~l: Far.t=?) => unit = \"f\"",
    "@genType.import(\"./m\") @module(\"m\") external f: (@as(\"x\") ~a: int, ~b: int) => int = \"f\"",
    "@genType.import(\"./m\") @module(\"./m\") external f: (~a: Far.u<_>, ~b: int=?) => int = \"f\"",
    "@genType.import(\"./m\") external f: (@genType.as(\"other\") ~a: int, ~b: string) => int = \"f\"",
    "@genType external f: int => string = \"f\"",
    "@module(\"m\") external f: int => string = \"f\"\n@genType type t = int",
];

const VALUES: &[&str] = &[
    "@genType let x = 1",
    "@genType let f = x => x\n@genType let g = (x, y, _) => (y, x)",
    "type held<'a> = {contents: 'a}\n@genType let f = (~a, ~b=1, ~c=?, (d, e), {contents: g}) => (a, b, c, d, e, g)",
    "@genType let f = (a, b) => (c, d) => (a, b, c, d)\n@genType let g = a => {\n  let h = b => (a, b)\n  h\n}",
    "@genType.as(\"named\") let f = (x: Far.mine) => x\n@genType let y = f(1)",
    "@genType let one = Far.one\n@genType let same = Far.same\n@genType let f = (r: Far.u<_, _>) => r.x",
    "type t = A | B(int)\n@genType let f = x => switch x { | A => 0 | B(n) => n }",
    "@genType type t<'a> = {a: 'a}\n@genType let make = a => {a: a}\n@genType let get = ({a}) => a",
    "@genType let rec even = x => x ? odd(false) : true and odd = x => x ? even(false) : false",
    "let (a, b) = (1, 2)\n@genType let c = (a, b)\n@genType let (d, e) = c",
    // Only the last of a name is exported.
    "@genType let x = 1\n@genType let y = x\n@genType let x = \"a\"",
    "@genType let x = (a: Far.mine, b) => (a, b)\nlet x = 1\n@genType let z = x",
    "@genType let x = 1\nlet x = (a: Far.again<'k>, b: 'l, c) => (a, b, c)\nlet y = x\n@genType let x = y",
    // An abbreviation as a value has it, through what was inferred.
    "type h<'x> = (Far.mine, 'x)\nlet p: h<string> = (1, \"a\")\n@genType let q = p\n@genType let r = [p, (2, \"b\")]\n@genType let s = [(2, \"b\"), p]",
    "type h<'x> = array<'x>\nlet f = (x: h<'p>, y: h<'q>) => (y, x)\n@genType let g = (a, b) => f(b, a)\n@genType let k = (a, b) => (a :> h<int>, b)",
    "@genType let f: 'z. ('z, int) => 'z = (x, _) => x\n@genType let g = (x: 'q, y: 'r) => (y, x)",
    "@genType let apply = (f, x, y) => f(x, y)\n@genType let twice = f => x => f(f(x))",
    "@genType let f = param => param\n@genType let g = (_, _) => 1\n@genType let h = (Some(x) | None as x, _) => x",
    "@genType let await_ = 1\n@genType let \\\"Upper\" = 2\n@genType let \\\"exotic name\" = 3",
    "@@genType\nlet x = 1\nlet f = y => y",
    "open Far\n@genType let y = one\n@genType let f = (x: t, y: again<int>) => {open N\n(x, y, (z: d<t>) => z)}",
    "let x = 1",
    // Inferred rows: GenType reads their tags as `normalize_type` leaves them.
    "@genType let swap = x => switch x { | #sunday => #saturday | #saturday => #sunday }",
    "@genType let f = n => switch n { | 1 => None | 2 => Some(#One(n)) | _ => Some(#Two(1)) }",
    "@genType let f = x => switch x { | #z => 1 | #b(n) => n | #1 => 2 | _ => 3 }",
    "@genType let f = (x: [< #z | #a | #b(int) > #z]) => {let _: [< #z | #a] = x\nx}",
    "@genType let f = (x, y) => (switch x { | #b => #c(x, 1) | _ => #a }, [(#q: [> #q]), y, #p])",
];

/// Declarations, externals and values with every annotation, in an implementation and, but
/// for the values, in an interface.
#[test]
fn an_annotated_unit_compiles_as_todays() {
    let _alone = alone();
    let library = library();
    // A value that is coerced is no form of the new checker yet.
    let (old, new): (Vec<&str>, Vec<&str>) = VALUES.iter().partition(|text| text.contains(":>"));
    for opens in [&[][..], &["Far"][..]] {
        let options = gentyped(opens);
        annotated(&library, &options, DECLARED, Road::New);
        annotated(&library, &options, EXTERNALS, Road::New);
        annotated(&library, &options, &new, Road::New);
        annotated(&library, &options, &old, Road::Old);
    }
    // `t` is that of `Far` in the first, that of the unit in the second.
    let hidden = "@genType.import(\"./m\") external f: t => t = \"f\"\n\
                  type t = int\n\
                  @genType.import(\"./m\") external g: t => t = \"g\"";
    annotated(&library, &gentyped(&["Far"]), &[hidden], Road::New);
}

/// The external is written from its annotation, not from its type: what the file says of
/// one `_`, of a label and of a name.
#[test]
fn an_imported_external_is_written_as_in_the_source() {
    let _alone = alone();
    let library = library();
    for (text, holds) in [
        (EXTERNALS[1], "b:Far_t"),
        (EXTERNALS[4], "Far_u<unknown,unknown>"),
        (EXTERNALS[7], "mine"),
    ] {
        let on = CompilerOptions {
            checker: CheckerChoice::New,
            ..gentyped(&[])
        };
        let done = compile_source_in_process(
            text,
            "Case.res",
            "Case",
            &on,
            &library.registry,
            false,
            None,
        );
        let written = format!("{:#?}", done.expect(text).gentype);
        assert!(compiled(), "{text}");
        assert!(written.contains(holds), "{text}\n{written}");
    }
}

#[test]
fn an_annotated_component_compiles_as_todays() {
    let _alone = alone();
    let library = library();
    let options = CompilerOptions {
        jsx_version: Some(4),
        ..gentyped(&[])
    };
    let texts = [
        "@genType @react.component\nlet make = (~name: string, ~n=1, ~o: option<Far.t>=?) => {\n  let _ = (n, o)\n  React.string(name)\n}",
        "type props<'a> = {a: 'a, b?: int}\n@genType let make = ({a, _}: props<string>) => React.string(a)",
        "@genType.import(\"./There\") @react.component\nexternal make: (~name: string, ~n: int=?) => React.element = \"There\"",
    ];
    annotated(&library, &options, &texts, Road::New);
}

/// A type with codecs: GenType writes the type, and nothing of a codec
/// (`translate_structure_item`).
#[test]
fn an_annotated_derived_item_compiles_as_todays() {
    let _alone = alone();
    let options = CompilerOptions {
        spice_ppx: true,
        ..gentyped(&["Lib", "Owner"])
    };
    let texts: Vec<String> = (UNITS.iter())
        .map(|text| {
            let lines = text.lines().map(|line| format!("@genType {line}\n"));
            lines.collect()
        })
        .collect();
    let texts: Vec<&str> = texts.iter().map(String::as_str).collect();
    for lib in [RECORD_LIBRARY, tagged_library().as_str()] {
        let library = Library::new(&[("Lib", lib), ("Owner", OWNER)]);
        let mut wrong = Vec::new();
        for text in &texts {
            match both(&library.registry, options.clone(), false, text) {
                Ok(same) if same.road == Road::New => {}
                Ok(same) => wrong.push(format!("{text}\n--- {:?} {:?}", same.road, same.answer)),
                Err(difference) => wrong.push(difference),
            }
        }
        none_differs(&wrong);
    }
}

/// The forms of control with sequences, opens, written types and annotations among them:
/// the JavaScript with its map, the generated file, the publication and the reads.
#[test]
fn generated_forms_that_meet_compile_as_todays() {
    let _alone = alone();
    let mut library = control_library();
    let op = "@genType type num = int\n\
              let op = 5\n\
              let x1 = 7\n\
              exception F(int)\n\
              module In = {\n  @genType type num = int\n  let op = 6\n  let x2 = 8\n  exception E(int)\n}";
    let options = gentyped(&["Pervasives"]);
    for (name, text) in [("Op", op), ("Same", "include Op")] {
        library.add(name, text, &options).expect(name);
    }
    let names = ["Op.num", "Op.In.num", "Same.num", "Same.In.num"];
    let (mut taken, mut wrong) = (Vec::new(), Vec::new());
    let mut ended = Ended::default();
    for seed in 0..3_000 {
        let text = Control::program(seed, true);
        let same =
            match both_but_for_sharing(&library.registry, options.clone(), false, &text, &names) {
                Ok(same) => same,
                Err(difference) => {
                    wrong.push(difference);
                    continue;
                }
            };
        ended.count(&same);
        if same.sharing {
            println!("{text}\n--- other names are shared");
        }
        match same.error {
            None if same.road == Road::New => taken.push(text),
            None => wrong.push(format!("{text}\n--- old road: {:?}", same.answer)),
            Some(error) if same.answer.is_none() => println!("{text}\n--- unasked: {error}"),
            Some(_) => {}
        }
    }
    println!("{ended:?}");
    none_differs(&wrong);
    // None of 13,000 when this was written, and 2 of 10,000 of the programs that the
    // generator wrote before it had literals: more is another cause.
    assert!(ended.sharing <= 1, "{ended:?}");
    // The parser takes every program.
    assert_eq!(ended.unasked, 0, "{ended:?}");
    assert!(taken.len() >= 2_900, "{ended:?}");
    for form in [
        "@genType let",
        "\nopen Same\n",
        // What a loop, a `try`, its `finally`, a handler and an entry have as their body.
        " to 3 { { open",
        " to 3 { { show(0); ",
        "(try { open",
        "(try { show(0); ",
        "finally { { ",
        "=> { open",
        "=> { show(0); ",
        "\"a\": { open",
        "\"a\": { show(0); ",
        // And the reverse.
        "\n({(try ",
        "\n({(switch dict{",
        "show(0); for ",
        "show(0); while ",
        "show(0); try ",
    ] {
        let with = taken.iter().filter(|text| text.contains(form)).count();
        println!("{form:?}: {with}");
        assert!(with >= 30, "{form:?}: {with}");
    }
}

/// The generated file and the JavaScript of a unit with an interface.
fn interfaced(
    library: &mut Library,
    road: CheckerChoice,
    [interface, implementation]: [&str; 2],
) -> (String, String, [bool; 2]) {
    let on = CompilerOptions {
        checker: road,
        ..gentyped(&[])
    };
    let _ = compiled();
    let done = typecheck_interface_source_in_process(
        interface,
        "Case.resi",
        "Case",
        &on,
        &library.registry,
    );
    let done = done.unwrap_or_else(|error| panic!("{interface}: {error}"));
    let first = compiled();
    let info = InMemoryModuleInfo::new("Case.res".into(), true, Default::default(), false);
    library.registry.register_module_arc(
        "Case",
        done.pers_struct.expect("published"),
        decl_oracle::in_package(info),
    );
    let read = format!("{:#?}", done.gentype);
    let done = compile_source_in_process(
        implementation,
        "Case.res",
        "Case",
        &on,
        &library.registry,
        true,
        done.gentype,
    );
    let done = done.unwrap_or_else(|error| panic!("{implementation}: {error}"));
    let written = format!("{read}\n{:#?}", done.gentype);
    (written, done.js_output, [first, compiled()])
}

/// The file is that of the interface, or with `@@genType.ignoreInterface` that of the
/// implementation, whose types nothing publishes.
#[test]
fn a_unit_behind_an_interface_is_written_as_todays() {
    let _alone = alone();
    let mut library = library();
    let values = "type h<'x> = (Far.mine, 'x)\n\
        let p: h<string> = (1, \"a\")\n\
        @genType let q = [p, (2, \"b\")]\n\
        @genType let f = (x: Far.again<'k>, y: 'l, z) => (z, y, x)\n\
        @genType let x = (a: Far.mine, b) => (a, b)\n\
        @genType let x = x(1, 2)";
    let externals = "@genType.import(\"./m\") external f: Far.u<_> => int = \"f\"\nlet x = 1";
    let same = "@genType type t<'a> = {x: 'a}\n\
        @genType let x: int\n\
        @genType let f: (t<'p>, (Far.again<'q> as 'r)) => ('r, Far.mine)";
    let units = [
        [
            "@@genType.ignoreInterface\nlet q: array<(int, string)>",
            values,
        ],
        ["@@genType.ignoreInterface", values],
        ["@@genType.ignoreInterface\nlet x: int", externals],
        ["let x: int", externals],
        ["@genType let q: array<(int, string)>", values],
        [
            same,
            "type t<'a> = {x: 'a}\nlet x = 1\nlet f = (_, r) => (r, x)",
        ],
        [
            "@genType.import(\"./m\") external f: Far.u<_> => int = \"f\"",
            externals,
        ],
    ];
    for unit in units {
        let old = interfaced(&mut library, CheckerChoice::Old, unit);
        let new = interfaced(&mut library, CheckerChoice::New, unit);
        assert_eq!(new.2, [true; 2], "{unit:?}");
        assert_eq!((old.0, old.1), (new.0, new.1), "{unit:?}");
    }
}

/// The same with modules in the interface, whose names are in another order there.
#[test]
fn a_module_behind_an_interface_is_written_as_todays() {
    let _alone = alone();
    let mut library = library();
    let mut written = 0;
    for unit in [
        [
            "module Zed: {@genType type tt = {z: int, a: string}\n@genType let q: tt\n@genType let f: tt => int}\n@genType let x: Zed.tt",
            "module Zed = {type tt = {z: int, a: string}\nlet hidden = 1\nlet f = x => x.z\nlet q = {z: hidden, a: \"a\"}}\nlet x = Zed.q",
        ],
        [
            "@genType module Zed: {let k: int\nlet b: string}\n@genType module Bob: {let x: int}",
            "module Bob = {let y = 2\nlet x = y}\nmodule Zed = {let b = \"b\"\nlet a = 1\nlet k = a}",
        ],
        [
            "module M: {module Q: {@genType type u = Tb | Ta(int)\n@genType let v: u}\n@genType let w: Q.u}",
            "module M = {let c = 1\nmodule Q = {type u = Tb | Ta(int)\nlet d = 2\nlet v = Ta(d)}\nlet w = Q.v}",
        ],
        [
            "module B: {@genType let x: int}",
            "module A = {let y = 2\nlet x = 1}\nmodule B = A",
        ],
        [
            "module N = Far\n@genType let x: N.mine",
            "module N = Far\nlet x: N.mine = 1",
        ],
        [
            "@genType module N: {type t = int}\n@genType let x: N.t",
            "module N = {type t = int\nlet h = 2}\nlet x = 1",
        ],
        [
            "@@genType.ignoreInterface\nmodule M: {let x: int}",
            "module M = {@genType type zz = {b: int, a: int}\n@genType let y = {b: 1, a: 2}\n@genType let x = y.b}\n@genType let z = M.y",
        ],
        [
            "module M: {let x: int}",
            "module M = {@genType let y = 1\n@genType let x = y}",
        ],
    ] {
        let old = interfaced(&mut library, CheckerChoice::Old, unit);
        let new = interfaced(&mut library, CheckerChoice::New, unit);
        assert_eq!(new.2, [true; 2], "{unit:?}");
        assert_eq!((&old.0, &old.1), (&new.0, &new.1), "{unit:?}");
        written += usize::from(format!("{:?}{:?}", new.0, new.1).contains("export "));
    }
    assert!(written >= 6, "{written}");
}

/// `text` with an annotation before each of its items, and before some none.
fn with_annotations(rng: &mut Rng, text: &str) -> String {
    let mut out = String::new();
    for line in text.lines() {
        if ["type ", "let ", "external ", "@"]
            .iter()
            .any(|start| line.starts_with(start))
        {
            out.push_str(match rng.below(8) {
                0 => "",
                1 => "@genType.as(\"Said\") ",
                2 if line.starts_with("type ") => "@genType.opaque ",
                3 if line.starts_with("external ") => "@genType.import(\"./there\") ",
                _ => "@genType ",
            });
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

/// Whether a type is written that contains itself, `(t<'p> as 'p)`. The checker takes one
/// below an abbreviation; GenType never ends on it, OCaml's neither (a stack overflow in
/// `bsc -bs-gentype`, by either road here).
fn contains_itself(text: &str) -> bool {
    text.match_indices(" as '").any(|(at, _)| {
        let name = text[at + 4..].split(')').next().expect("a name");
        let mut open = 0;
        let start = text[..at].rfind(|c| {
            open += i32::from(c == ')') - i32::from(c == '(');
            open < 0
        });
        text[start.expect("an alias is in parentheses")..at].contains(name)
    })
}

/// Two units: the second names the declarations of the first.
#[test]
fn generated_annotated_declarations_compile_as_todays() {
    let _alone = alone();
    let classes: [(&str, &dyn Fn(u64) -> Group); 5] = [
        ("any", &generate),
        ("wild", &generate_wild),
        ("records", &generate_records),
        ("optional fields", &generate_optional),
        ("variants", &generate_variants),
    ];
    let mut counts = Vec::new();
    let mut wrong = Vec::new();
    for (class, make) in classes {
        let (mut ended, mut readers, mut cyclic) = (Ended::default(), 0, 0);
        for seed in 0..200 {
            let mut rng = Rng(seed);
            let text = with_annotations(&mut rng, &decl_oracle::source(&make(seed)));
            if contains_itself(&text) {
                cyclic += 1;
                continue;
            }
            let registry = ModuleRegistry::new();
            match both_or_refused(&registry, gentyped(&[]), seed % 2 == 1, &text) {
                Ok(same) => {
                    ended.count(&same);
                    if same.road == Road::Old || same.error.is_some() {
                        continue;
                    }
                }
                Err(difference) => wrong.push(difference),
            }
            let mut library = Library::new(&[]);
            library.add("Before", &text, &gentyped(&[])).expect(&text);
            let first = &make(seed).0[0];
            let args = vec!["_"; usize::from(first.arity)].join(", ");
            let named = match first.arity {
                0 => "Before.t0".to_string(),
                _ => format!("Before.t0<{args}>"),
            };
            let reader = format!(
                "@genType let f = (x: {named}) => [x]\n\
                 @genType.import(\"./m\") external g: array<{named}> => int = \"g\""
            );
            match both(&library.registry, gentyped(&[]), false, &reader) {
                Ok(same) => {
                    readers += usize::from(same.road != Road::Old);
                }
                Err(difference) => wrong.push(format!("{text}\n{difference}")),
            }
        }
        println!("{class}: {ended:?}, {readers} readers, {cyclic} cyclic");
        counts.push((class, ended.new, readers, cyclic));
    }
    none_differs(&wrong);
    for (class, taken, readers, cyclic) in counts {
        assert!(taken >= 40 && readers >= 40, "{class}: {taken} {readers}");
        // At most 28 of these seeds.
        assert!(cyclic <= 30, "{class}: {cyclic}");
    }
}

#[test]
fn generated_annotated_values_compile_as_todays() {
    let _alone = alone();
    let library = Library::new(&walk_oracle::LIBRARY);
    let mut counts = Vec::new();
    let mut wrong = Vec::new();
    for around in [Around::Nothing, Around::Library, Around::Opened] {
        let opens = around.opens();
        let names: Vec<&str> = opens.iter().map(String::as_str).collect();
        let options = gentyped(&names);
        // The units as they are made, and what is accepted of those that are refused.
        let (mut whole, mut parts, mut empty) = (Ended::default(), Ended::default(), 0);
        for seed in 0..2_000 {
            let items = walk_oracle::generate(seed, around);
            let mut end = |items: &[Item], ended: &mut Ended| {
                let text = with_annotations(&mut Rng(seed), &walk_oracle::source(items));
                match both_or_refused(&library.registry, options.clone(), false, &text) {
                    Ok(same) => {
                        ended.count(&same);
                        same.error.is_some()
                    }
                    Err(difference) => {
                        wrong.push(difference);
                        false
                    }
                }
            };
            if end(&items, &mut whole) {
                let items = walk_oracle::accepted(&library.registry, &opens, &items);
                if walk_oracle::has_a_value(&items) {
                    end(&items, &mut parts);
                } else {
                    empty += 1;
                }
            }
        }
        println!("{around:?}: {whole:?}, of the refused {parts:?}, {empty} without a value");
        counts.push((around, whole.new + parts.new));
    }
    none_differs(&wrong);
    for (around, taken) in counts {
        assert!(taken >= 1_500, "{around:?}: {taken}");
    }
}

/// A written type for an external.
fn written_type(rng: &mut Rng, depth: u32) -> String {
    const HEADS: [(&str, u64); 8] = [
        ("Far.u", 2),
        ("Far.phantom", 3),
        ("Far.again", 1),
        ("Far.N.d", 1),
        ("array", 1),
        ("option", 1),
        ("own", 2),
        ("Far.mine", 0),
    ];
    let deeper = |rng: &mut Rng| written_type(rng, depth + 1);
    match rng.below(if depth > 3 { 4 } else { 9 }) {
        0 => "int".into(),
        1 => ["'a", "'b", "'c"][rng.below(3) as usize].into(),
        2 => "Far.t".into(),
        3 => "_".into(),
        4 | 5 => {
            let (head, arity) = HEADS[rng.below(8) as usize];
            match (arity, rng.below(3)) {
                (0, _) => head.into(),
                (_, 0) => format!("{head}<_>"),
                _ => {
                    let args: Vec<String> = (0..arity).map(|_| deeper(rng)).collect();
                    format!("{head}<{}>", args.join(", "))
                }
            }
        }
        6 => format!("({}, {})", deeper(rng), deeper(rng)),
        7 => {
            let count = 1 + rng.below(3);
            let params: Vec<String> = (0..count)
                .map(|at| {
                    let ty = deeper(rng);
                    match rng.below(3) {
                        0 => format!("~l{at}: {ty}"),
                        1 => format!("~l{at}: {ty}=?"),
                        _ => ty,
                    }
                })
                .collect();
            format!("({}) => {}", params.join(", "), deeper(rng))
        }
        _ => format!("({} as 'k{})", deeper(rng), rng.below(1 << 20)),
    }
}

#[test]
fn generated_externals_compile_as_todays() {
    let _alone = alone();
    let library = library();
    let (mut ended, mut wrong) = (Ended::default(), Vec::new());
    for seed in 0..1_500 {
        let mut rng = Rng(seed);
        let mut text = "@genType type own<'p, 'q> = {p: 'p, q: 'q}\n".to_string();
        for at in 0..3 {
            let ty = written_type(&mut rng, 0);
            text.push_str(&format!(
                "@genType.import(\"./m\") external f{at}: {ty} = \"f{at}\"\n"
            ));
        }
        match both_or_refused(&library.registry, gentyped(&[]), seed % 2 == 1, &text) {
            Ok(same) => ended.count(&same),
            Err(difference) => wrong.push(difference),
        }
    }
    println!("externals: {ended:?}");
    none_differs(&wrong);
    assert!(ended.new >= 700, "{ended:?}");
}

/// A form without a tree keeps the whole unit on the old road, where it stands beside an
/// annotated item and where it is what GenType is to write.
#[test]
fn an_annotated_unit_with_a_missing_form_takes_the_old_road() {
    let _alone = alone();
    let library = library();
    let texts = [
        "@genType let x = 1\nlet y = (z: [#a]) => (z :> [#a | #b])",
        "@genType let y = (z: [#a]) => (z :> [#a | #b])",
        // The checker declines it.
        "@genType type t = C({x: int})",
    ];
    annotated(&library, &gentyped(&[]), &texts, Road::Old);
}

/// 1 step a node of the type of an external, and `Types::convert` of it.
#[test]
fn the_written_types_of_externals_are_linear() {
    let _alone = alone();
    let thread = std::thread::Builder::new().stack_size(1 << 30);
    let run = || {
        let library = library();
        let on = CompilerOptions {
            checker: CheckerChoice::New,
            ..gentyped(&[])
        };
        let cost = |count: usize| {
            let wide = vec!["Far.u<_>"; count].join(", ");
            let deep = format!(
                "{}int{}",
                "array<".repeat(count / 10),
                ">".repeat(count / 10)
            );
            let many = |at: usize| {
                format!("@genType.import(\"./m\") external f{at}: int => int = \"f\"\n")
            };
            [
                format!("@genType.import(\"./m\") external f: (({wide})) => int = \"f\""),
                format!("@genType.import(\"./m\") external f: {deep} = \"f\""),
                (0..count).map(many).collect(),
            ]
            .map(|text: String| {
                steps::scope(|| {
                    compile_source_in_process(
                        &text,
                        "Case.res",
                        "Case",
                        &on,
                        &library.registry,
                        false,
                        None,
                    )
                    .unwrap();
                    assert!(compiled());
                })
            })
        };
        let (small, large) = (cost(1_000), cost(10_000));
        println!("externals as written: {small:?} {large:?}");
        for (small, large) in small.into_iter().zip(large) {
            assert!(large <= 10 * small + 1_000, "{small} {large}");
        }
    };
    thread.spawn(run).expect("a thread").join().expect("linear");
}
