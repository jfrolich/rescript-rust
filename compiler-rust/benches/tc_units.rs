//! Whole units through today's checker and the new one (docs/CHECKER_REWRITE.md
//! 10.22). `scripts/tc_meter.py` runs it under cachegrind and divides by lines.
//!
//! `tc_units old|new ROUNDS LINES` or `tc_units old|new ROUNDS FILE..`: the units
//! are parsed once and then checked `ROUNDS` times by one of the two. Nothing else
//! depends on `ROUNDS`, so the difference of two runs is the check calls alone:
//! no parsing, no start of the process, no first use of a table. With `ROUNDS` 0 only
//! what stands before the first check runs: the parsing, the units it names, and the
//! new checker's worker.
//!
//! A number is a generated unit of that many lines, `over:LINES` one whose calls are of a unit
//! `Dep`, compiled before the first round, and `calls:KIND:LINES` one call of a
//! kind of [`CALLS`] a line: less the line of `calls:name:LINES`, which calls
//! nothing, that is the call with its constants. A kind of [`MODULES`] is a value of
//! another module a line, less the line of `calls:module-name:LINES`. No unit opens anything. One that is
//! not accepted ends the run: a verdict has no cost to compare.
//!
//! What one side does and the other does not:
//! - today's checker builds the typed tree and counts the uses of values for its
//!   warnings; the new one keeps a type a node. Both collect the unused at the
//!   end, and neither prints them;
//! - today's checker makes a type context, a first environment and a persistent
//!   environment for each unit, and finds `Dep` in it anew; the new one keeps its
//!   worker, which reads `Dep` in the first round, so in no measured one;
//! - neither publishes the unit, converts a published one, or writes anything.
use rescript_compiler::cmi::persistent_env::{InMemoryModuleInfo, ModuleRegistry, PersistentEnv};
use rescript_compiler::context::IdGenerator;
use rescript_compiler::driver::{CompilerOptions, compile_source_in_process};
use rescript_compiler::parse_arena::ParseArena;
use rescript_compiler::parser::Parser;
use rescript_compiler::parser::ast::StructureItem;
use rescript_compiler::parser::module::parse_structure;
use rescript_compiler::tc::bridge::from_old::published_segment;
use rescript_compiler::tc::scope::UnitSource;
use rescript_compiler::tc::segment::Segment;
use rescript_compiler::tc::unit::{Items, Opens, Unit, Worker};
use rescript_compiler::tc::warnings::UNSET;
use rescript_compiler::types::context::TypeContext;
use rescript_compiler::types::env::initial_env;
use rescript_compiler::types::typecore::{TypeCheckContext, prepare_typecheck_arena};
use rescript_compiler::types::typemod::type_structure;
use std::fmt::Write;
use std::sync::Arc;

/// The allocator of the shipped executable (rewatch/cli/src/main.rs): today's
/// checker allocates, so with another its figure is another.
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

/// The units `Dep`, `Pervasives` and `Many`, for both checkers.
struct Dep {
    registry: ModuleRegistry,
    segments: [(&'static str, Arc<Segment>); 3],
}

const DEP: &str = "let pick = (c, a, b) => c ? a : b\nlet apply = (f, x) => f(x)\n";

/// The unit whose operators have a rule of their own.
const PERVASIVES: &str = "external \\\"+\": ('a, 'a) => 'a = \"%add\"\n";

/// The kinds of a line of `calls:KIND:LINES`, with the functions they call.
const CALLS: [(&str, &str); 10] = [
    ("name", "two"),
    ("plain", "plain(1, 2)"),
    ("generic", "generic(1, 2)"),
    ("labels", "labels(~a=1, ~b=2)"),
    ("labels-exchanged", "labels(~b=2, ~a=1)"),
    ("optional-given", "optional(~a=1, 2)"),
    ("optional-left-out", "optional(2)"),
    ("partial", "plain(1, ...)"),
    ("operator", "Pervasives.\\\"+\"(1, 2)"),
    (
        "operators-nested",
        "Pervasives.\\\"+\"(Pervasives.\\\"+\"(1, 2), 3)",
    ),
];
const CALLED: &str = "let two = 2
let plain = (_: int, _: int) => 1
let generic = (a, _) => a
let labels = (~a as _: int, ~b as _: int) => 1
let optional = (~a as _: option<int>=?, _: int) => 1
";

/// The kinds that name a value of another module: always the same one, or (`#` is the
/// number of the line) one no line before it has named, whose type is then read. These
/// `-first` kinds measure the first use of a value in a unit, each round again, by a
/// worker that read `Many` in the first round; the first use of `Many` by a worker is
/// `scripts/tc_meter.py --first`.
/// The new checker still declines `local-alias` (`Declined::AliasedLocalType`), so
/// the workflow leaves it out.
const MODULES: [(&str, &str); 7] = [
    ("module-name", "two"),
    ("local-alias", "In.two"),
    ("unit", "Many.two"),
    ("unit-first", "Many.many#"),
    ("unit-alias", "Al.two"),
    ("unit-alias-first", "Al.many#"),
    ("unit-alias-nested", "Al.Inner.two"),
];
const NAMED: &str = "let two = 2
module M = {
  let two = 2
}
module In = M
module Al = Many
";

/// `Many`: `values` values of its own types, and a few that are named again and again.
fn many(values: usize) -> String {
    let mut out = String::from(
        "type t = A\ntype pair<'a> = ('a, t)\nlet two = 2\nmodule Inner = {\n  let two = A\n}\n",
    );
    for at in 0..values {
        let _ = writeln!(out, "let many{at} = (x: pair<int>) => (x, A)");
    }
    out
}
const MANY: usize = 1000;

/// [`CALLED`] or [`NAMED`], then `lines` lines that are the same call. O(lines).
fn calls(kind: &str, lines: usize) -> String {
    let find = |kinds: &[(&str, &'static str)]| {
        let found = kinds.iter().find(|(name, _)| *name == kind);
        found.map(|(_, call)| *call)
    };
    let (before, call) = match (find(&CALLS), find(&MODULES)) {
        (Some(call), _) => (CALLED, call),
        (None, Some(call)) => (NAMED, call),
        (None, None) => panic!("no kind of call `{kind}`"),
    };
    assert!(
        !call.contains('#') || lines <= MANY,
        "`Many` has {MANY} values"
    );
    let mut out = String::from(before);
    for at in 0..lines {
        let _ = writeln!(out, "let v{at} = {}", call.replace('#', &at.to_string()));
    }
    out
}

impl Dep {
    fn new() -> Dep {
        let mut registry = ModuleRegistry::new();
        let options = CompilerOptions {
            check_only: true,
            nopervasives: true,
            ..Default::default()
        };
        let many = many(MANY);
        let units = [("Dep", DEP), ("Pervasives", PERVASIVES), ("Many", &many)];
        let segments = units.map(|(name, text)| {
            let file = format!("{name}.res");
            let compiled =
                compile_source_in_process(text, &file, name, &options, &registry, false, None)
                    .expect("the unit compiles");
            let unit = compiled.pers_struct.expect("the unit is published");
            let ctx = TypeContext::new(Arc::new(IdGenerator::new()));
            let segment = published_segment(&unit, &ctx).expect("the unit is converted");
            let info = InMemoryModuleInfo::new(file.into(), true, Default::default(), false);
            registry.register_module_arc(name, unit, info);
            (name, segment)
        });
        Dep { registry, segments }
    }
}

impl UnitSource for &Dep {
    fn segment(&mut self, name: &str) -> Option<Arc<Segment>> {
        let (_, segment) = self.segments.iter().find(|(unit, _)| *unit == name)?;
        Some(segment.clone())
    }
}

/// At least `lines` lines of functions, calls, `let` and `if`, each group using
/// the one before it; `over` calls the functions of [`DEP`]. O(lines).
fn generated(lines: usize, over: bool) -> String {
    let mut out = String::from("let step0 = (c, n) => c ? n : 1\n");
    for at in 1..=lines.div_ceil(14) {
        let last = at - 1;
        let (pick, apply) = match over {
            true => ("Dep.pick".to_string(), "Dep.apply".to_string()),
            false => (format!("pick{at}"), format!("apply{at}")),
        };
        let _ = write!(
            out,
            "let pick{at} = (c, a, b) => c ? a : b
let apply{at} = (f, x) => f(x)
let step{at} = (c, n) => {{
  let first = {pick}(c, n, {at})
  let again = x => {pick}(c, x, first)
  let next = {apply}(again, first)
  if c {{
    again(next)
  }} else {{
    step{last}(c, next)
  }}
}}
let name{at} = {apply}(x => x, \"name\")
let size{at} = 2.5
"
        );
    }
    out
}

fn parsed(name: &str, text: &str) -> (ParseArena, Vec<StructureItem>) {
    let mut parser = Parser::new(name, text);
    let structure = parse_structure(&mut parser);
    assert!(!parser.has_errors(), "{name} does not parse");
    let mut arena = parser.into_arena();
    arena.reserve_typecheck_synthetic_capacity();
    prepare_typecheck_arena(&mut arena);
    (arena, structure)
}

/// Today's checker: a type context, the environments and `type_structure`,
/// as the driver does for a unit.
fn old(dep: &Dep, arena: &ParseArena, structure: &[StructureItem]) -> bool {
    let ctx = TypeContext::new(Arc::new(IdGenerator::new()));
    let mut check = TypeCheckContext::new(&ctx, arena);
    check.set_persistent_env(PersistentEnv::from_registry(&dep.registry));
    let env = initial_env(&ctx);
    type_structure(&mut check, &env, arena, structure).is_ok()
}

fn new(
    worker: &mut Worker,
    mut dep: &Dep,
    arena: &ParseArena,
    structure: &[StructureItem],
) -> bool {
    let unit = Unit {
        name: "Case",
        arena,
        items: Items::Implementation(structure),
        has_interface: false,
        keep_locations: true,
        warnings: &UNSET,
        opens: Opens {
            nopervasives: true,
            modules: &[],
        },
    };
    let answer = worker.check_unit(&unit, &mut dep).map(drop);
    if let Err(stop) = answer {
        eprintln!("{stop:?}");
    }
    answer.is_ok()
}

fn main() {
    let args: Vec<String> = std::env::args()
        .skip(1)
        .filter(|arg| arg != "--bench")
        .collect();
    let [checker, rounds, sources @ ..] = &args[..] else {
        // `cargo bench` and `cargo test --benches` run every bench without a
        // word of its own.
        println!("tc_units old|new ROUNDS LINES|over:LINES|calls:KIND:LINES|FILE..");
        return;
    };
    let rounds: usize = rounds.parse().expect("a number of rounds");
    let mut lines = 0;
    let units: Vec<_> = sources
        .iter()
        .map(|source| {
            let text = match source.parse() {
                Err(_) if source.starts_with("calls:") => {
                    let (kind, lines) = source[6..].split_once(':').expect("a kind and lines");
                    calls(kind, lines.parse().expect("a number of lines"))
                }
                Ok(lines) => generated(lines, false),
                Err(_) if source.starts_with("over:") => {
                    generated(source[5..].parse().expect("a number of lines"), true)
                }
                Err(_) => std::fs::read_to_string(source).expect("a source file"),
            };
            lines += text.lines().count();
            parsed(source, &text)
        })
        .collect();
    let dep = Dep::new();
    // Not for `old`, so that two runs of 0 rounds differ by the making of it.
    let mut worker = (checker == "new").then(Worker::new);
    for _ in 0..rounds {
        for (at, (arena, structure)) in units.iter().enumerate() {
            let accepted = match checker.as_str() {
                "old" => old(&dep, arena, structure),
                "new" => {
                    let worker = worker.as_mut().expect("made for `new`");
                    new(worker, &dep, arena, structure)
                }
                other => panic!("no checker `{other}`"),
            };
            assert!(accepted, "{checker} does not accept unit {at}");
        }
    }
    println!("{lines}");
}
