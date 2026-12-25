//! The checks against today's checker, over the pool that
//! `typecore::exhaust_shadow` fills from its typed patterns, and against
//! OCaml.

use super::generate;
use crate::cmi::persistent_env::{InMemoryModuleInfo, ModuleRegistry};
use crate::driver::{CompilerOptions, compile_source_in_process, typecheck_interface_source_in_process};
use crate::tc::corpus_tests::{Unit, in_order, repository, units_below};
use crate::types::typecore::exhaust_shadow::{self as shadow, Counts};
use std::collections::BTreeMap;
use std::path::Path;

/// The warnings of this slice and nothing else.
const WARNINGS: &str = "-a+4+8+11+12+25+56+57";

fn options() -> CompilerOptions {
    CompilerOptions { check_only: true, warning_specs: vec![WARNINGS.to_string()], ..Default::default() }
}

/// Compile `units`, those they name first; the warnings of each.
fn compile(registry: &mut ModuleRegistry, units: &BTreeMap<String, Unit>, options: &CompilerOptions) -> Vec<(String, Option<String>)> {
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
            let result = typecheck_interface_source_in_process(text, &format!("{name}.resi"), &name, options, registry);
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
            let result = result.inspect_err(|error| println!("{name} is refused: {error}")).ok();
            out.push((name.clone(), result.as_ref().map(|result| result.warnings.clone())));
            published = published.or(result.and_then(|result| result.pers_struct));
        }
        if let Some(published) = published {
            let info = InMemoryModuleInfo::new(format!("{name}.res").into(), true, Default::default(), false);
            registry.register_module_arc(&name, published, info);
            known.insert(name);
        }
    }
    out
}

fn assert_same(what: &str, counts: &Counts) {
    println!(
        "{what}: {} partial checks of {} cases, {} unused checks, {:?}",
        counts.partial, counts.cases, counts.unused, counts.warnings
    );
    let shown: Vec<&str> = counts.different.iter().take(20).map(String::as_str).collect();
    assert!(shown.is_empty(), "{what}: {} different\n{}", counts.different.len(), shown.join("\n"));
}

fn refused(units: &[(String, Option<String>)]) -> Vec<String> {
    units.iter().filter(|unit| unit.1.is_none()).map(|unit| unit.0.clone()).collect()
}

/// Today's checker recurses in the depth of an expression.
fn with_stack(test: fn()) {
    let test = std::thread::Builder::new().stack_size(256 << 20).spawn(test).unwrap();
    if let Err(payload) = test.join() {
        // `misc::fatal_error` prints nothing itself.
        let message = payload.downcast_ref::<crate::misc::FatalError>().map(|error| error.0.as_str());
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
    units_below(&repository().join("tests/dependencies/rescript-react/src"), &mut units);
    let react = CompilerOptions { jsx_version: Some(4), ..options() };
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
        implementation: Some(crate::source_text::latin1_bytes_to_string(text.into_bytes())),
        interface: None,
    };
    let mut units: BTreeMap<String, Unit> =
        seeds.map(|seed| (format!("U{seed}"), unit(generate::unit(seed, 8)))).collect();
    units.insert("ExhaustTypes".to_string(), unit(generate::TYPES.to_string()));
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

/// 10,000 generated matches have today's warnings.
#[test]
fn generated_matches_have_todays_warnings() {
    with_stack(generated_matches);
}

fn generated_matches() {
    let warnings = compile(&mut registry_of_runtime(), &generated(0..1_250), &options());
    assert_eq!(refused(&warnings), [""; 0]);
    let counts = shadow::take();
    assert_same("generated", &counts);
    for warning in ["4", "8", "11", "12", "25", "56", "57"] {
        assert!(counts.warnings.get(warning).is_some_and(|count| *count > 0), "no warning {warning}");
    }
}

/// Leave the generated units and their warnings in the directory
/// `TC_UNITS`, for a run of OCaml over them.
#[test]
#[ignore = "writes files for a run of OCaml"]
fn write_units_for_ocaml() {
    with_stack(write_units);
}

fn write_units() {
    let directory = std::env::var("TC_UNITS").expect("TC_UNITS names a directory");
    let directory = Path::new(&directory);
    let count: u64 = std::env::var("TC_COUNT").map_or(2_000, |count| count.parse().unwrap());
    let units = generated(0..count);
    for (name, unit) in &units {
        let text: Vec<u8> = unit.implementation.as_ref().unwrap().chars().map(|byte| byte as u8).collect();
        std::fs::write(directory.join(format!("{name}.res")), text).unwrap();
    }
    for (name, warnings) in compile(&mut registry_of_runtime(), &units, &options()) {
        std::fs::write(directory.join(format!("{name}.new")), warnings.unwrap_or("refused".to_string())).unwrap();
    }
    assert_same("generated", &shadow::take());
}
