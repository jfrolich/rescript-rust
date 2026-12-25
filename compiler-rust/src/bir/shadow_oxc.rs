//! Check mode's switch for the lowering on the builder over oxc nodes
//! (THREE_TREES 11.4, "T6v: the builder behind the interface, design"): the
//! text of the file of each unit and its source map, beside those of the rows. No part of a build:
//! only a test or `RESCRIPT_BACKEND=check` with `RESCRIPT_BACKEND_OXC=DIR` runs
//! it. There each unit leaves `DIR/old/PID/UNIT.js` and `DIR/new/PID/UNIT.js`, by
//! the process that compiled it, which
//! `js-reformat` compares, or `DIR/given-up/PID/UNIT` with the reason.
use super::lower::js_oxc_file::{Style, text};
use super::lower::{Options, lower_on};
use crate::emit::sourcemap;
use crate::js_ir::ModulePathResolver;
use crate::js_ir::arena::JsDepsProgram;
use crate::js_ir::source_map::SourceMapMode;
use crate::lambda::LamLocTable;
use crate::lambda::arena::{Lam, LamArena};
use std::sync::Arc;

/// The text of a unit, with its source map when it has locations, or why there
/// is none.
pub(crate) type Outcome = Result<(String, Option<String>), String>;

/// The source map both sides write, over `locations`. O(1).
fn mapped(locations: Arc<LamLocTable>) -> sourcemap::Options<'static> {
    sourcemap::Options {
        target: "unit.js".as_ref(),
        source: "unit.res".as_ref(),
        mode: SourceMapMode::Hidden,
        sources_content: false,
        source_root: "",
        locations,
    }
}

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
    Some(outcome(arena, root, options))
}

/// The text of the unit `root`, or why there is none, a panic included.
fn outcome(arena: &LamArena, root: Lam, mut options: Options<'_>) -> Outcome {
    let options_resolver = options.resolver;
    let mut run = || -> Outcome {
        let fallback = ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
        let resolver = options.resolver.unwrap_or(&fallback);
        let allocator = oxc_allocator::Allocator::default();
        let js = super::lower::js_oxc::Oxc::new(&allocator, Style { jsx_preserve: options.jsx_preserve, ..Style::default() });
        let input = super::bridge::import_for_lowering(arena, root).map_err(|why| format!("import: {why}"))?;
        // With the locations of a unit that has a source map: the text depends on
        // them, for a pair of tests is one only at one position.
        let lowered = lower_on(js, input, Options { keep_unsealed: false, ..options.reborrow() }).map_err(|why| format!("lowering: {why}"))?;
        let listed: Vec<_> = lowered.modules.iter().map(|import| lowered.program.arena.pools.j_modules[import.0 as usize].clone()).collect();
        let effect = side_effect(arena, root, options_resolver, &listed);
        // The lowering adds the locations of what it inlines from other modules.
        let map = options
            .locations
            .as_deref()
            .map(|locations| mapped(Arc::new(locations.clone())));
        text(lowered, resolver, &[], effect.as_deref(), map.as_ref())
            .map_err(|why| format!("builder: {}", why.0))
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
pub(crate) fn compare(
    unit: &str,
    outcome: &Outcome,
    program: &JsDepsProgram,
    resolver: &ModulePathResolver,
    jsx_preserve: bool,
    locations: Option<Arc<LamLocTable>>,
) -> std::io::Result<()> {
    let expected = match locations {
        None => (
            crate::js_ir::print_deps_program_with_directives_and_options(
                program,
                Some(resolver),
                &[],
                false,
                jsx_preserve,
                false,
            ),
            None,
        ),
        Some(locations) => {
            let map = mapped(locations);
            crate::js_ir::print_deps_program_with_source_map(
                program,
                Some(resolver),
                &[],
                false,
                jsx_preserve,
                false,
                map.target,
                map.source,
                map.mode,
                map.sources_content,
                map.source_root,
                map.locations,
            )
        }
    };
    #[cfg(test)]
    tests::check(outcome, &expected);
    let Some(directory) = directory() else { return Ok(()) };
    // `UNIT.js.map` beside `UNIT.js`, as a build writes them.
    let write = |kind: &str, end: &str, text: &str| {
        let path = directory.join(kind).join(std::process::id().to_string()).join(format!("{}{end}", unit.trim_start_matches('/')));
        std::fs::create_dir_all(path.parent().expect("a file in a directory"))?;
        std::fs::write(path, text)
    };
    let actual = match outcome {
        Ok(actual) => actual,
        Err(why) => return write("given-up", "", why),
    };
    for (kind, (text, map)) in [("old", &expected), ("new", actual)] {
        write(kind, ".js", text)?;
        if let Some(map) = map {
            write(kind, ".js.map", map)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::Outcome;
    use crate::emit::sourcemap_compare::compare;

    /// Fails unless the texts are one after a reformat of both and their source
    /// maps have the same mappings (`emit/sourcemap_compare.rs`; it reads no
    /// text that is not JavaScript). With
    /// `OXC_LOG=FILE` it goes on and appends the result to the file.
    pub(super) fn check(outcome: &Outcome, (expected, map): &(String, Option<String>)) {
        // A test's `await` can stand in a function that is not async, which no
        // parser takes: such a unit is compared by its characters, both sides
        // without white space and with one kind of quotes.
        let parsed = js_reformat::reformat(expected, crate::emit::builder::tests::mode());
        let is_parsed = parsed.is_ok();
        let characters = |text: &str| text.chars().filter(|c| !c.is_whitespace()).map(|c| if c == '\'' { '"' } else { c }).collect::<String>();
        let reformat = |text: &str| if is_parsed { js_reformat::reformat(text, crate::emit::builder::tests::mode()) } else { Ok(characters(text)) };
        let wanted = parsed.unwrap_or_else(|_| characters(expected));
        let actual = outcome.as_ref().map(|(text, _)| reformat(text));
        let wrong = match (outcome, map) {
            (Ok((_, None)), None) | (Err(_), _) => vec![],
            (Ok((text, Some(ours))), Some(map)) => {
                compare([expected, map], [text, ours]).map_or_else(|_| vec![], |found| found.wrong)
            }
            (Ok((_, ours)), map) => {
                vec![format!("a map: {}, not {}", ours.is_some(), map.is_some())]
            }
        };
        let Some(log) = std::env::var_os("OXC_LOG") else {
            match actual {
                Err(why) => panic!("given up: {why}\n{expected}"),
                Ok(actual) => {
                    assert_eq!(actual.as_deref(), Ok(wanted.as_str()));
                    assert!(wrong.is_empty(), "{}\n{expected}", wrong.join("\n"));
                }
            }
            return;
        };
        use std::io::Write;
        let test = std::thread::current().name().unwrap_or("?").to_string();
        let line = match (actual, outcome) {
            (Err(why), _) => format!("GIVEN UP\t{test}\t{why}\n--- old\n{expected}\n"),
            (Ok(Ok(actual)), _) if actual == wanted && wrong.is_empty() => {
                format!("EQUAL\t{test}\n")
            }
            (Ok(_), new) => format!(
                "DIFFERENT\t{test}\n{}\n--- new\n{}\n--- old\n{expected}\n",
                wrong.join("\n"),
                new.as_ref().unwrap().0
            ),
        };
        std::fs::OpenOptions::new().create(true).append(true).open(log).unwrap().write_all(line.as_bytes()).unwrap();
    }
}
