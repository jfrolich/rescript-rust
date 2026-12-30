//! The checks against today's checker, over the pool that
//! `typecore::exhaust_shadow` fills from its typed patterns, and against
//! OCaml.

use super::check::Found;
use super::{Case, Partial, check_partial, generate};
use crate::cmi::persistent_env::{InMemoryModuleInfo, ModuleRegistry};
use crate::diagnostics::WarningConfig;
use crate::driver::{
    CompilerOptions, compile_source_in_process, typecheck_interface_source_in_process,
};
use crate::parse_arena::LocIdx;
use crate::source_text::latin1_bytes_to_string;
use crate::tc::corpus_tests::{Unit, in_order, repository, units_below};
use crate::tc::decl::NOT_LOCAL;
use crate::tc::decl_oracle::{Library, NewSide, parsed, unit_of};
use crate::tc::graph::NONE;
use crate::tc::name_table::Name;
use crate::tc::pattern::{Pat, PatConstant, PatKind, REST, constructor};
use crate::tc::scope::{Key, Warning, WarningKind};
use crate::tc::walk::Walker;
use crate::tc::walk::typetexp::Annot;
use crate::types::typecore::exhaust_shadow::{self as shadow, Counts, Says};
use std::collections::BTreeMap;
use std::path::Path;

/// The warnings of this slice and nothing else.
const WARNINGS: &str = "-a+4+8+11+12+25+56+57";

fn options() -> CompilerOptions {
    CompilerOptions {
        check_only: true,
        warning_specs: vec![WARNINGS.to_string()],
        ..Default::default()
    }
}

/// Compile `units`, those they name first; the warnings of each.
fn compile(
    registry: &mut ModuleRegistry,
    units: &BTreeMap<String, Unit>,
    options: &CompilerOptions,
) -> Vec<(String, Option<String>)> {
    let mut out = Vec::new();
    let mut known = std::collections::BTreeSet::new();
    for name in in_order(units) {
        let unit = &units[&name];
        // What an opened unit reads itself is compiled without the open.
        let mut options = options.clone();
        options.open_modules.retain(|open| known.contains(open));
        let options = &options;
        let mut published = None;
        if let Some(text) = &unit.interface {
            let result = typecheck_interface_source_in_process(
                text,
                &format!("{name}.resi"),
                &name,
                options,
                registry,
            );
            published = result.ok().and_then(|result| result.pers_struct);
        }
        if let Some(text) = &unit.implementation {
            shadow::switch(true);
            let file = format!("{name}.res");
            let compiled = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                compile_source_in_process(text, &file, &name, options, registry, false, None)
            }));
            shadow::switch(false);
            shadow::name_differences(&name);
            let result = compiled.unwrap_or_else(|payload| {
                // `misc::fatal_error` prints nothing itself.
                let message = payload.downcast_ref::<crate::misc::FatalError>();
                panic!("{name} stops: {message:?}")
            });
            let result = result
                .inspect_err(|error| println!("{name} is refused: {error}"))
                .ok();
            out.push((
                name.clone(),
                result.as_ref().map(|result| result.warnings.clone()),
            ));
            published = published.or(result.and_then(|result| result.pers_struct));
        }
        if let Some(published) = published {
            let info = InMemoryModuleInfo::new(
                format!("{name}.res").into(),
                true,
                Default::default(),
                false,
            );
            registry.register_module_arc(&name, published, info);
            known.insert(name);
        }
    }
    out
}

fn assert_same(what: &str, counts: &Counts) {
    println!(
        "{what}: {} partial checks of {} cases, {} unused checks, {} rows closed, {:?}",
        counts.partial, counts.cases, counts.unused, counts.closed, counts.warnings
    );
    let shown: Vec<&str> = counts
        .different
        .iter()
        .take(20)
        .map(String::as_str)
        .collect();
    assert!(
        shown.is_empty(),
        "{what}: {} different\n{}",
        counts.different.len(),
        shown.join("\n")
    );
}

fn refused(units: &[(String, Option<String>)]) -> Vec<String> {
    units
        .iter()
        .filter(|unit| unit.1.is_none())
        .map(|unit| unit.0.clone())
        .collect()
}

/// Today's checker recurses in the depth of an expression.
fn with_stack(test: fn()) {
    let test = std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(test)
        .unwrap();
    if let Err(payload) = test.join() {
        // `misc::fatal_error` prints nothing itself.
        let message = payload
            .downcast_ref::<crate::misc::FatalError>()
            .map(|error| error.0.as_str());
        panic!("{}", message.unwrap_or("see above"));
    }
}

/// Every match of the runtime and of `tests/tests`.
#[test]
fn corpora_have_todays_warnings() {
    with_stack(corpora);
}

fn corpora() {
    let mut registry = ModuleRegistry::new();
    shadow::take();
    let mut units = BTreeMap::new();
    units_below(&repository().join("packages/@rescript/runtime"), &mut units);
    let runtime = CompilerOptions {
        nopervasives: true,
        open_modules: vec!["Pervasives".to_string()],
        experimental_let_unwrap: true,
        ..options()
    };
    assert_eq!(refused(&compile(&mut registry, &units, &runtime)), [""; 0]);
    let counts = shadow::take();
    assert_same("runtime", &counts);
    assert!(counts.partial > 600, "{}", counts.partial);

    let mut units = BTreeMap::new();
    units_below(
        &repository().join("tests/dependencies/rescript-react/src"),
        &mut units,
    );
    let react = CompilerOptions {
        jsx_version: Some(4),
        ..options()
    };
    compile(&mut registry, &units, &react);
    let mut units = BTreeMap::new();
    units_below(&repository().join("tests/tests/src"), &mut units);
    let refused = refused(&compile(&mut registry, &units, &options()));
    // A test of its interface, which is not read when the implementation is.
    assert_eq!(refused.len(), 1, "{refused:?}");
    let counts = shadow::take();
    assert_same("tests", &counts);
    assert!(counts.partial > 1_000, "{}", counts.partial);
}

fn generated(seeds: std::ops::Range<u64>) -> BTreeMap<String, Unit> {
    // As a file is read: a character a byte.
    let unit = |text: String| Unit {
        implementation: Some(latin1_bytes_to_string(text.into_bytes())),
        interface: None,
    };
    let mut units: BTreeMap<String, Unit> = seeds
        .map(|seed| (format!("U{seed}"), unit(generate::unit(seed, 8))))
        .collect();
    units.insert(
        "ExhaustTypes".to_string(),
        unit(generate::TYPES.to_string()),
    );
    units
}

fn registry_of_runtime() -> ModuleRegistry {
    let mut registry = ModuleRegistry::new();
    let mut units = BTreeMap::new();
    units_below(&repository().join("packages/@rescript/runtime"), &mut units);
    let options = CompilerOptions {
        nopervasives: true,
        open_modules: vec!["Pervasives".to_string()],
        experimental_let_unwrap: true,
        ..options()
    };
    compile(&mut registry, &units, &options);
    shadow::take();
    registry
}

/// 1,600 generated matches have today's warnings.
#[test]
fn generated_matches_have_todays_warnings() {
    with_stack(generated_matches);
}

fn generated_matches() {
    let warnings = compile(&mut registry_of_runtime(), &generated(0..200), &options());
    assert_eq!(refused(&warnings), [""; 0]);
    let counts = shadow::take();
    assert_same("generated", &counts);
    assert!(counts.closed > 0);
    for warning in ["4", "8", "11", "12", "25", "56", "57"] {
        assert!(
            counts.warnings.get(warning).is_some_and(|count| *count > 0),
            "no warning {warning}"
        );
    }
}

/// The 1,000 questions go to the last constructor first (parmatch.ml:1335-1345):
/// what the last one misses is found, what the first one misses is not. OCaml's
/// answers are the expected files of the two fixtures.
#[test]
fn the_limit_is_spent_from_the_last_constructor() {
    with_stack(limit);
}

fn limit() {
    let fixture = |name: &str| {
        let path = repository().join(format!(
            "tests/build_tests/super_errors/fixtures/exhaustiveness_limit_{name}.res"
        ));
        Unit {
            implementation: Some(std::fs::read_to_string(path).unwrap()),
            interface: None,
        }
    };
    let units = BTreeMap::from([
        ("First".to_string(), fixture("first")),
        ("Last".to_string(), fixture("last")),
    ]);
    let warnings = compile(&mut registry_of_runtime(), &units, &options());
    let examples = |at: usize| -> Vec<&str> {
        let text = warnings[at].1.as_deref().expect("it compiles");
        text.lines()
            .map(str::trim)
            .filter(|line| line.starts_with("| "))
            .collect()
    };
    assert_eq!(examples(0), ["| false"]);
    assert_eq!(examples(1), ["| C24(K7)"]);
    assert_same("limit", &shadow::take());

    // One question more: with 333 constructors the first one gets the last
    // question, and a constructor without an argument takes it away.
    let unit = |constants: usize| {
        let (mut ty, mut cases) = (String::new(), String::new());
        for at in 0..333 {
            ty += &format!("| C{at}(bool) ");
            cases += &format!("| C{at}(true) => 0\n");
            if at > 0 {
                cases += &format!("| C{at}(false) => 0\n");
            }
        }
        for at in 0..constants {
            ty += &format!("| K{at} ");
            cases += &format!("| K{at} => 0\n");
        }
        let text = format!("type t = {ty}\nlet f = (x: t) =>\n  switch x {{\n{cases}}}\n");
        Unit {
            implementation: Some(text),
            interface: None,
        }
    };
    let units = BTreeMap::from([("One".to_string(), unit(1)), ("Two".to_string(), unit(2))]);
    let warnings = compile(&mut registry_of_runtime(), &units, &options());
    let missing = |at: usize| {
        warnings[at]
            .1
            .as_deref()
            .expect("it compiles")
            .contains("| C0(false)")
    };
    assert_eq!([missing(0), missing(1)], [true, false]);
    assert_same("one question more", &shadow::take());
}

/// The programs of `by_hand.res`, each of which a wrong body answers
/// otherwise. `by_hand.ocaml` is what OCaml says of them, without the lines of
/// the source.
#[test]
fn matches_by_hand_have_the_warnings_of_ocaml() {
    with_stack(by_hand);
}

fn by_hand() {
    let unit = Unit {
        implementation: Some(include_str!("by_hand.res").to_string()),
        interface: None,
    };
    let units = BTreeMap::from([("by_hand".to_string(), unit)]);
    let warnings = compile(&mut registry_of_runtime(), &units, &options());
    let warnings = warnings[0].1.as_deref().expect("it compiles");
    let said: Vec<&str> = warnings
        .lines()
        .filter(|line| !line.contains(['\u{2502}', '\u{2506}']))
        .map(str::trim)
        .filter(|line| !line.is_empty())
        .collect();
    let ocaml: Vec<&str> = include_str!("by_hand.ocaml")
        .lines()
        .map(str::trim)
        .collect();
    assert_eq!(said, ocaml);
    assert_same("by hand", &shadow::take());
}

/// Two matches of the 10,000 that a run by hand compares with OCaml, whose
/// answers these are: a dict's entries are looked at by key, in the order the
/// match names them first, so `"m"` before `"k"`; and the `true` that `Yes` also
/// covers is no `Yes` in the counterexample.
#[test]
fn matches_that_once_differed() {
    with_stack(once_differed);
}

fn once_differed() {
    let text = r#"
@unboxed type u = | @as("a") Ua | Us(string)
@unboxed type n = | @as("b") Nb | Nest(u)
@unboxed type t = | @as(true) Yes | Ans(bool) | Text(string)
@val external g: unit => bool = "g"
let f = (value: dict<n>) =>
  switch value {
  | dict{"m": Nb} if g() => 0
  | dict{"k": Nest(Us("a")), "m": Nest(Us("b"))} => 1
  | _ => 2
  }
let h = (value: (option<t>, float)) =>
  switch value {
  | (Some(Yes), 1.0) => 0
  | (_, 2.5) => 1
  }
"#;
    let unit = Unit {
        implementation: Some(text.to_string()),
        interface: None,
    };
    let units = BTreeMap::from([("Once".to_string(), unit)]);
    let warnings = compile(&mut registry_of_runtime(), &units, &options());
    let text = warnings[0].1.as_deref().expect("it compiles");
    assert!(
        text.contains("always matched as Nb, never as Nest"),
        "{text}"
    );
    assert!(!text.contains("always matched as Ua"), "{text}");
    assert!(text.contains("| (Some(Ans(true)), 0.)"), "{text}");
    assert_same("once", &shadow::take());
}

/// The walk of the new checker over generated units: the warnings of its matches
/// are today's, in order.
#[test]
fn matches_of_the_walk_have_todays_warnings() {
    with_stack(walked);
}

fn walked() {
    let library = Library::new(&[("PlainTypes", generate::PLAIN_TYPES)]);
    let mut side = library.worker();
    let mut registry = library.registry;
    let mut seen = BTreeMap::new();
    for seed in 0..300 {
        let text = latin1_bytes_to_string(generate::plain_unit(seed, 8).into_bytes());
        for (warning, count) in same_by_walk(
            &mut registry,
            &mut side,
            &format!("P{seed}"),
            &text,
            &options(),
        ) {
            *seen.entry(warning).or_insert(0) += count;
        }
    }
    println!("walked: {seen:?}");
    for warning in ["4", "8", "11", "12", "25", "57"] {
        assert!(seen.contains_key(warning), "no warning {warning}");
    }
}

/// How often each warning is in `text`, a unit that both checkers accept with
/// the same warnings of its matches, in the same order.
fn same_by_walk(
    registry: &mut ModuleRegistry,
    side: &mut NewSide,
    name: &str,
    text: &str,
    options: &CompilerOptions,
) -> BTreeMap<&'static str, u32> {
    let unit = Unit {
        implementation: Some(text.to_string()),
        interface: None,
    };
    let units = BTreeMap::from([(name.to_string(), unit)]);
    assert_eq!(refused(&compile(registry, &units, options)), [""; 0]);
    let counts = shadow::take();
    side.worker.w.let_unwrap = options.experimental_let_unwrap;
    let walked = of_the_walk(side, text);
    let differs = walked
        .iter()
        .zip(&counts.said)
        .find(|(new, old)| new != old);
    assert_eq!(differs, None, "{name}\n{text}");
    assert_eq!(walked.len(), counts.said.len(), "{name}\n{text}");
    counts.warnings
}

/// Which variables a guard uses (`all_rhs_idents`,
/// compiler/ml/parmatch.ml:2835), and whose constructors are one: programs of
/// the walk with the number of their warnings 57, 8 and 4.
#[test]
fn programs_of_the_walk_have_todays_warnings() {
    with_stack(programs);
}

fn programs() {
    const TYPES: &str = "type t = A(int, int) | B\nlet k = _ => true\n";
    // The inline records of `a.A` and `b.A` are two types.
    const REPEATED: &str =
        "type a = A({m: bool, n?: int}) | B\ntype b = a = A({m: bool, n?: int}) | B\n";
    let library = Library::new(&[(
        "Lib",
        "type t = A(int, int) | B\ntype u = t = A(int, int) | B\ntype p = t = private A(int, int) | B\n\
            type a = A({m: bool, n?: int}) | B\ntype b = a = A({m: bool, n?: int}) | B\n\
            type q = a = private A({m: bool, n?: int}) | B",
    )]);
    let mut side = library.worker();
    let mut registry = library.registry;
    let ambiguous = "A(z, 1) | A(1, z)";
    for (at, (text, [ambiguities, partials, fragile])) in [
        (format!("let f = x => switch x {{ | {ambiguous} if k(z) => 0 | _ => 1 }}"), [1, 0, 1]),
        // Used after the guard only.
        (format!("let f = x => switch x {{ | {ambiguous} if k(1) => z | _ => 1 }}"), [0, 0, 1]),
        // A function and a match inside the guard, whose own guard uses it.
        (format!("let f = x => switch x {{ | {ambiguous} if k(y => k(z)) => 0 | _ => 1 }}"), [1, 0, 1]),
        (
            format!("let f = x => switch x {{ | {ambiguous} if (switch x {{ | B if k(z) => true | _ => false }}) => 0 | _ => 1 }}"),
            [1, 0, 2],
        ),
        // Another variable of the name.
        (format!("let f = x => switch x {{ | {ambiguous} if k(z => z) => 0 | _ => 1 }}"), [0, 0, 1]),
        // An alias, and a variable beside the ambiguous one.
        (
            "let f = x => switch x { | A(1 as z, 1) | A(1, _ as z) if k(z) => 0 | _ => 1 }".to_string(),
            [1, 0, 1],
        ),
        (
            "let f = x => switch x { | (A(z, 1) | A(1, z), y) if k(y) => 0 | _ => 1 }".to_string(),
            [0, 0, 1],
        ),
        // The constructors of a re-export, private or not, are those of the type: the
        // name in warning 4, and one column of both.
        ("type i = {l: Lib.u, m: Lib.t, p: Lib.p}\nlet f = i => switch (i.l, i.m) { | (A(_), B) => 0 | (B, A(_)) => 1 }".to_string(), [0, 1, 0]),
        ("type i = {l: Lib.u, m: Lib.t, p: Lib.p}\nlet f = i => switch [i.l, i.m] { | [A(_)] => 0 | [B] => 1 | _ => 2 }".to_string(), [0, 0, 1]),
        ("type i = {l: Lib.u, m: Lib.t, p: Lib.p}\nlet f = i => switch i.l { | A(_) => 0 | _ => 1 }".to_string(), [0, 0, 1]),
        ("type i = {l: Lib.u, m: Lib.t, p: Lib.p}\nlet f = i => switch i.p { | A(_) => 0 | _ => 1 }".to_string(), [0, 0, 1]),
        ("type i = {l: Lib.u, m: Lib.t, p: Lib.p}\nlet f = i => switch i.p { | A(_) => 0 }".to_string(), [0, 1, 0]),
        // The pattern of an optional field is `Some` of it when a counterexample is
        // typed again (compiler/ml/typecore.ml:1714-1723).
        ("type r = {a: bool, b: option<int>, c?: t}\nlet f = x => switch x { | {a: false} => 0 | {b: Some(_)} => 1 }".to_string(), [0, 1, 0]),
        ("type r = {a: bool, b: option<int>, c?: t}\nlet f = x => switch x { | {a: false, c: _} => 0 | {b: Some(_), c: B} => 1 }".to_string(), [0, 1, 0]),
        // A counterexample with an inline record of a type that repeats another.
        (format!("{REPEATED}let f = (x: a) => switch x {{ | A({{m: true}}) => 0 | B => 1 }}"), [0, 1, 0]),
        (format!("{REPEATED}let f = (x: b) => switch x {{ | A({{m: true}}) => 0 | B => 1 }}"), [0, 1, 0]),
        (format!("{REPEATED}let f = (x: a) => switch x {{ | A({{n: _}}) => 0 | B => 1 }}"), [0, 1, 0]),
        (format!("{REPEATED}let f = (x: a) => switch x {{ | A({{m: true}}) => 0 | A({{m: false}}) | B => 1 }}"), [0, 0, 0]),
        (format!("{REPEATED}let f = (x: b, y: a) => switch (x, y) {{ | (A({{m: true}}), _) | (_, A({{m: false}})) => 0 | (B, _) => 1 }}"), [0, 1, 0]),
        (format!("{REPEATED}let f = (x: b, y: a) => switch [x, y] {{ | [A({{m: true}})] => 0 | [B] | [_, _] => 1 }}"), [0, 1, 0]),
        ("let f = (x: Lib.a) => switch x { | A({m: true}) => 0 | B => 1 }".to_string(), [0, 1, 0]),
        ("let f = (x: Lib.b) => switch x { | A({n: 1}) => 0 | B => 1 }".to_string(), [0, 1, 0]),
        ("let f = (x: Lib.q) => switch x { | A({m: true}) => 0 | B => 1 }".to_string(), [0, 1, 0]),
        ("type c = Lib.a = | ...Lib.a\nlet f = (x: c) => switch x { | A({m: true}) => 0 | B => 1 }".to_string(), [0, 1, 0]),
        ("type c = Lib.a = | ...Lib.a\nlet f = (x: Lib.b) => switch x { | A({n: _, m: true}) => 0 | B => 1 }".to_string(), [0, 1, 0]),
        ("exception E({m: bool})\nexception F = E\nlet f = x => switch x { | E({m: true}) => 0 | F({m: false}) => 1 }".to_string(), [0, 1, 0]),
        // A `let` and a parameter.
        ("let f = x => { let A(y, _) = x\n y }".to_string(), [0, 1, 0]),
        ("let f = (A(y, _)) => y".to_string(), [0, 1, 0]),
    ]
    .into_iter()
    .enumerate()
    {
        let text = format!("{TYPES}{text}\n");
        let counts = same_by_walk(&mut registry, &mut side, &format!("G{at}"), &text, &options());
        let count = |warning| counts.get(warning).copied().unwrap_or(0);
        assert_eq!([count("57"), count("8"), count("4")], [ambiguities, partials, fragile], "{text}");
    }
}

/// The hint of a `let` (compiler/ml/typecore.ml:5118-5131): where the unit may
/// use `let?`, for an option and a result, by any name, and for nothing else.
#[test]
fn a_let_has_the_hint_of_today() {
    with_stack(hints);
}

fn hints() {
    let mut registry = registry_of_runtime();
    let mut side = NewSide::new();
    let text = "type o = option<int>\ntype i = {a: o, b: option<int>, c: result<int, int>, d: list<int>}\n\
        let f = i => { let Some(x) = i.a\n let Some(y) = i.b\n let Ok(z) = i.c\n let list{w} = i.d\n (x, y, z, w) }\n\
        let g = i => switch i.a { | Some(x) => x }\nlet h = (Some(x)) => x\n";
    for on in [false, true] {
        let options = CompilerOptions {
            experimental_let_unwrap: on,
            ..options()
        };
        let mut unwraps = 0;
        let counts = same_by_walk(&mut registry, &mut side, &format!("H{on}"), text, &options);
        assert_eq!(counts["8"], 6);
        side.worker.w.let_unwrap = on;
        for (_, says) in of_the_walk(&mut side, text) {
            let Says::Of(Found::Partial(text)) = says else {
                panic!("{says:?}")
            };
            unwraps += usize::from(text.contains("let?"));
        }
        assert_eq!(unwraps, if on { 3 } else { 0 });
    }
}

/// What a literal case takes from an untagged payload: a value written as another
/// number, a number of more than 32 bits, and `bool` by another name but no other type of
/// booleans. In the unit, and in another. The warnings are OCaml's.
#[test]
fn untagged_variants_have_todays_warnings() {
    with_stack(untagged);
}

fn untagged() {
    const TYPES: &str = r#"@unboxed type big = | @as(3000000000) Big | @as(1.50) Half | F(float)
type yes = bool
type also = yes
@unboxed type b = | @as(true) Yes | @as("no") No | Ans(also)
@typeOf("boolean") type truth
@unboxed type o = | @as(true) On | Truth(truth)
@unboxed type d = | @as(1n) One | D(bigint)
@tag("k") type tagged = | @as(1) T1(int) | @as(2) T2 | T3
@unboxed type only<'a> = Only('a)
"#;
    let names = ["big", "b", "o", "d", "tagged"].map(|name| format!("type {name} = Lib.{name}\n"));
    let of_lib = names.concat() + "type only<'a> = Lib.only<'a>\n";
    let library = Library::new(&[("Lib", TYPES)]);
    let mut side = library.worker();
    let mut registry = library.registry;
    for (at, (text, [unused, partials])) in [
        ("let f = (x: big) => switch x { | Big => 0 | F(-1294967296.) => 1 | F(_) => 2 | Half => 3 }", [1, 0]),
        ("let f = (x: big) => switch x { | F(1.5) => 1 | F(2.) => 2 | _ => 3 }", [1, 0]),
        ("let f = (x: b) => switch x { | Yes => 0 | No => 1 | Ans(false) => 2 }", [0, 0]),
        ("let f = (x: b) => switch x { | No => 1 | Ans(false) => 2 }", [0, 1]),
        ("let f = (x: b) => switch x { | Yes => 0 | No => 1 | Ans(true) => 2 | Ans(false) => 3 }", [1, 0]),
        ("let f = (x: o) => switch x { | On => 0 }", [0, 1]),
        ("let f = (x: d) => switch x { | One => 0 | D(1n) => 1 | D(_) => 2 }", [1, 0]),
        ("let f = (x: tagged) => switch x { | T1(1) => 0 | T2 => 1 }", [0, 1]),
        ("let f = (x: only<bool>) => switch x { | Only(true) => 0 }", [0, 1]),
        ("let f = (x: only<b>) => switch x { | Only(Ans(true)) => 0 | _ => 1 }", [1, 0]),
    ]
    .into_iter()
    .enumerate()
    {
        for (place, text) in [
            ("Own", format!("{TYPES}{text}")),
            ("Other", format!("{of_lib}{text}")),
        ] {
            let name = format!("{place}{at}");
            let counts = same_by_walk(&mut registry, &mut side, &name, &text, &options());
            let count = |warning| counts.get(warning).copied().unwrap_or(0);
            assert_eq!([count("11") + count("12"), count("8")], [unused, partials], "{text}");
        }
    }
}

/// A counterexample keeps the `...rest` of the record it was made after, through
/// the typing of it too. The text is OCaml's for
/// `(x: r) => switch x { | {a: 1, ...s as rest} => 0 }`. Its rows are made
/// here, so that nothing else is in the pool.
#[test]
fn a_counterexample_keeps_the_rest_of_a_record() {
    with_stack(rest);
}

fn rest() {
    let mut side = NewSide::new();
    let (arena, structure) = parsed("type r = {a: int, b: bool}\nlet f = rest => rest");
    let unit = unit_of(&arena, &structure);
    assert_eq!(side.worker.walk(&unit, &mut side.units), Ok(()));
    let NewSide { worker, units, .. } = &mut side;
    let is = |name: Name, text| name.0 != NONE && worker.scopes.names.text(name) == text;
    let record = worker.decls.rows.iter().position(|row| is(row.name, "r"));
    let record = record.expect("the type") as u32;
    let keys = &worker.scopes.binders.key;
    let binder = keys.iter().position(|&key| is(Key(key).name(), "rest"));
    let binder = binder.expect("the variable") as u32;
    let ty = constructor(&mut worker.c.g, record, &[]);
    let annot = Annot {
        c: &mut worker.c,
        scopes: &mut worker.scopes,
        arena: &arena,
        st: &mut worker.st,
        units,
    };
    let mut walker = Walker {
        annot,
        decls: &mut worker.decls,
        w: &mut worker.w,
        unit: unit.items,
        item: crate::tc::unit::Item::Nothing,
    };
    let member = walker.member(record, 0).expect("a label");
    let pats = &mut walker.w.pats;
    let row = Pat {
        kind: PatKind::Constant,
        flags: 0,
        len: 0,
        a: pats.constants.len() as u32,
        first: NONE,
        ty,
    };
    pats.constants.push(PatConstant::Int(1));
    let one = pats.push(row, 0);
    let first = pats.lists.len() as u32;
    pats.lists.extend([member, one, binder]);
    let record = Pat {
        kind: PatKind::Record,
        flags: REST,
        len: 1,
        a: NONE,
        first,
        ty,
    };
    let pat = pats.push(record, 0);
    let case = walker.w.cases.len() as u32;
    walker.w.cases.push(Case {
        pat,
        guard: NONE,
        loc: 0,
    });
    let partial = check_partial(&mut walker, ty, 0, case..case + 1);
    assert_eq!(partial, Ok(Partial::Partial));
    let text = "| {a: 0, ...rest}".to_string();
    assert_eq!(walker.w.found, [Found::Partial(text)]);
}

/// The warnings of the matches of `text`, in order.
fn of_the_walk(side: &mut NewSide, text: &str) -> Vec<(LocIdx, Says)> {
    let (arena, structure) = parsed(text);
    let unit = crate::tc::unit::Unit {
        warnings: &WarningConfig::all_but(&[41]),
        ..unit_of(&arena, &structure)
    };
    let walked = side.worker.walk(&unit, &mut side.units);
    assert_eq!(walked, Ok(()), "{text}");
    let worker = &side.worker;
    let says = |warning: &Warning| {
        let says = match &worker.w.found[warning.a as usize] {
            Found::Fragile(owner, _) if worker.decls.row_of(*owner).kind == NOT_LOCAL => {
                Says::Fragile(side.foreign_path(*owner))
            }
            Found::Fragile(owner, _) => {
                let name = worker.decls.row_of(*owner).name;
                Says::Fragile(worker.scopes.names.text(name).to_string())
            }
            other => Says::Of(other.clone()),
        };
        (LocIdx(warning.loc), says)
    };
    let warnings = worker.scopes.warnings.iter();
    let said = warnings
        .filter(|warning| warning.kind == WarningKind::Match)
        .map(says)
        .collect();
    side.worker.reset();
    said
}

/// Leave the generated units and their warnings in the directory
/// `TC_UNITS`, for a run of OCaml over them.
#[test]
#[ignore = "writes files for a run of OCaml"]
fn write_matches_for_ocaml() {
    with_stack(write_units);
}

fn write_units() {
    let directory = std::env::var("TC_UNITS").expect("TC_UNITS names a directory");
    let directory = Path::new(&directory);
    let count: u64 = std::env::var("TC_COUNT").map_or(2_000, |count| count.parse().unwrap());
    let units = generated(0..count);
    for (name, unit) in &units {
        let text: Vec<u8> = unit
            .implementation
            .as_ref()
            .unwrap()
            .chars()
            .map(|byte| byte as u8)
            .collect();
        std::fs::write(directory.join(format!("{name}.res")), text).unwrap();
    }
    let compiled = compile(&mut registry_of_runtime(), &units, &options());
    let refused = refused(&compiled);
    for (name, warnings) in compiled {
        std::fs::write(
            directory.join(format!("{name}.new")),
            warnings.unwrap_or("refused".to_string()),
        )
        .unwrap();
    }
    assert_eq!(refused, [""; 0]);
    assert_same("generated", &shadow::take());
}
