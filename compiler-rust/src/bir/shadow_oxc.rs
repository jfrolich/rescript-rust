//! Check mode's switch for the lowering on the builder over oxc nodes
//! (THREE_TREES 11.4, "T6v: the builder behind the interface, design"): the
//! text of the file of each unit, beside that of the rows. No part of a build:
//! only a test or `RESCRIPT_BACKEND=check` with `RESCRIPT_BACKEND_OXC=DIR` runs
//! it. There each unit leaves `DIR/old/PID/UNIT.js` and `DIR/new/PID/UNIT.js`, by
//! the process that compiled it, which
//! `js-reformat` compares, or `DIR/given-up/PID/UNIT` with the reason.
use super::lower::js_oxc_file::{Style, text};
use super::lower::{Options, lower_on};
use crate::js_ir::ModulePathResolver;
use crate::js_ir::arena::JsDepsProgram;
use crate::lambda::arena::{Lam, LamArena};

/// The text of a unit, or why there is none.
pub(crate) type Outcome = Result<String, String>;

/// Where the texts go. Read once per unit of check mode.
fn directory() -> Option<std::path::PathBuf> {
    std::env::var_os("RESCRIPT_BACKEND_OXC").map(Into::into)
}

/// The unit `root` on the new builder; `None` when nobody asked. A panic is a
/// reason like any other, so that check mode counts it and goes on. Cost: that
/// of one more lowering, in a test or by the switch only.
pub(crate) fn run(arena: &LamArena, root: Lam, options: Options<'_>) -> Option<Outcome> {
    if !cfg!(test) && directory().is_none() {
        return None;
    }
    if !options.cross_module_inline && let Err(why) = super::bridge::compare_plain(arena, root) {
        return Some(Err(why));
    }
    Some(outcome(arena, root, options, None))
}

/// Measurement only: one call per unit on the import with its upkeep.
#[inline(never)]
fn mark_full_import() {
    std::hint::black_box(4099u32);
}

/// Measurement only: one call per unit that is given up, seen in the profile.
#[inline(never)]
pub(crate) fn mark_given_up() {
    std::hint::black_box(4097u32);
}

/// Measurement only, never merged: one more unit on the new road, dropped.
#[inline(never)]
pub(crate) fn once_more(arena: &LamArena, root: Lam, options: Options<'_>) {
    if let Err(why) = std::hint::black_box(outcome(arena, root, options, None)) {
        mark_given_up();
        if let Some(path) = std::env::var_os("RESCRIPT_ROAD_LOG") {
            use std::io::Write;
            let mut file = std::fs::OpenOptions::new().create(true).append(true).open(path).unwrap();
            writeln!(file, "{} nodes\t{}", arena.node_count(), why.replace('\n', " ")).unwrap();
        }
    }
}

/// Measurement only, never merged: `new`, `old` (without positions), `oldmap`
/// (with those of the unit), `state` (only what `old` copies), or nothing.
pub(crate) fn road() -> &'static str {
    static ROAD: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    ROAD.get_or_init(|| {
        let road = std::env::var("RESCRIPT_ROAD").unwrap_or_default();
        assert!(matches!(road.as_str(), "" | "new" | "old" | "oldmap" | "state"), "RESCRIPT_ROAD={road}");
        road
    })
}

/// The text of the unit `root`, or why there is none, a panic included.
fn outcome(arena: &LamArena, root: Lam, options: Options<'_>, source_map: Option<&crate::emit::sourcemap::Options<'_>>) -> Outcome {
    let options_resolver = options.resolver;
    let run = || -> Outcome {
        let fallback = ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
        let resolver = options.resolver.unwrap_or(&fallback);
        let allocator = oxc_allocator::Allocator::default();
        let js = super::lower::js_oxc::Oxc::new(&allocator, Style { jsx_preserve: options.jsx_preserve, ..Style::default() });
        let input = if options.cross_module_inline {
            mark_full_import();
            super::bridge::import_for_lowering(arena, root)
        } else {
            super::bridge::import_plain(arena, root)
        };
        let input = input.map_err(|why| format!("import: {why}"))?;
        // With the locations of a unit that has a source map: the text depends on
        // them, for a pair of tests is one only at one position.
        let options = Options { keep_unsealed: false, ..options };
        let mut lowered = lower_on(js, input, options).map_err(|why| format!("lowering: {why}"))?;
        let listed: Vec<_> = lowered.modules.iter().map(|import| lowered.program.arena.pools.j_modules[import.0 as usize].clone()).collect();
        let effect = side_effect(arena, root, options_resolver, &listed);
        text(&mut lowered, resolver, &[], effect.as_deref(), source_map).map_err(|why| format!("builder: {}", why.0))
    };
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(run)).unwrap_or_else(|panic| {
        let why = panic.downcast_ref::<String>().cloned();
        let why = why.or_else(|| panic.downcast_ref::<&str>().map(|why| why.to_string()));
        Err(format!("panic: {}", why.unwrap_or_default().replace('\n', " ")))
    })
}

/// Why the unit `root`, which imports `modules`, is no pure module, for the
/// comment at its end.
pub(crate) fn side_effect(arena: &LamArena, root: Lam, resolver: Option<&ModulePathResolver>, modules: &[crate::js_ir::ModuleId]) -> Option<String> {
    use crate::lambda::lam_compile::{module_side_effect_reason, required_module_side_effect_reason};
    module_side_effect_reason(arena, root).or_else(|| required_module_side_effect_reason(resolver, modules))
}

/// Compares `outcome` with `program`, the same unit on rows. A test fails on a
/// difference and on a unit given up; check mode writes the files. Cost: one
/// print of the program.
pub(crate) fn compare(unit: &str, outcome: &Outcome, program: &JsDepsProgram, resolver: &ModulePathResolver, jsx_preserve: bool) -> std::io::Result<()> {
    let expected = crate::js_ir::print_deps_program_with_directives_and_options(program, Some(resolver), &[], false, jsx_preserve, false);
    #[cfg(test)]
    tests::check(outcome, &expected);
    let Some(directory) = directory() else { return Ok(()) };
    let write = |kind: &str, end: &str, text: &str| {
        let path = directory.join(kind).join(std::process::id().to_string()).join(format!("{}{end}", unit.trim_start_matches('/')));
        std::fs::create_dir_all(path.parent().expect("a file in a directory"))?;
        std::fs::write(path, text)
    };
    match outcome {
        Ok(actual) => write("old", ".js", &expected).and_then(|()| write("new", ".js", actual)),
        Err(why) => write("given-up", "", why),
    }
}

#[cfg(test)]
mod tests {
    use super::{Options, Outcome};

    /// The source map of the lowering is not connected to that of the printer. A
    /// unit that asks for one is given up, never printed without it. Whoever
    /// connects them replaces this test by the comparison of the maps.
    #[test]
    fn a_unit_with_a_source_map_is_refused() {
        let mut a = crate::lambda::arena::LamArena::new();
        let root = a.unit();
        let map = crate::emit::sourcemap::Options {
            target: "Unit.js".as_ref(),
            source: "Unit.res".as_ref(),
            mode: crate::js_ir::source_map::SourceMapMode::Linked,
            sources_content: false,
            source_root: "",
            locations: Default::default(),
        };
        assert!(super::outcome(&a, root, Options::default(), None).is_ok());
        let refused = super::outcome(&a, root, Options::default(), Some(&map));
        assert_eq!(refused, Err("builder: source map: the positions of the lowering are not connected".into()));
    }

    /// Fails unless the texts are one after a reformat of both. With
    /// `OXC_LOG=FILE` it goes on and appends the result to the file.
    pub(super) fn check(outcome: &Outcome, expected: &str) {
        // A test's `await` can stand in a function that is not async, which no
        // parser takes: such a unit is compared by its characters, both sides
        // without white space and with one kind of quotes.
        let parsed = js_reformat::reformat(expected, crate::emit::builder::tests::mode());
        let is_parsed = parsed.is_ok();
        let characters = |text: &str| text.chars().filter(|c| !c.is_whitespace()).map(|c| if c == '\'' { '"' } else { c }).collect::<String>();
        let reformat = |text: &str| if is_parsed { js_reformat::reformat(text, crate::emit::builder::tests::mode()) } else { Ok(characters(text)) };
        let wanted = parsed.unwrap_or_else(|_| characters(expected));
        let actual = outcome.as_ref().map(|text| reformat(text));
        let Some(log) = std::env::var_os("OXC_LOG") else {
            match actual {
                Err(why) => panic!("given up: {why}\n{expected}"),
                Ok(actual) => assert_eq!(actual.as_deref(), Ok(wanted.as_str())),
            }
            return;
        };
        use std::io::Write;
        let test = std::thread::current().name().unwrap_or("?").to_string();
        let line = match (actual, outcome) {
            (Err(why), _) => format!("GIVEN UP\t{test}\t{why}\n--- old\n{expected}\n"),
            (Ok(Ok(actual)), _) if actual == wanted => format!("EQUAL\t{test}\n"),
            (Ok(_), new) => format!("DIFFERENT\t{test}\n--- new\n{}\n--- old\n{expected}\n", new.as_ref().unwrap()),
        };
        std::fs::OpenOptions::new().create(true).append(true).open(log).unwrap().write_all(line.as_bytes()).unwrap();
    }
}
