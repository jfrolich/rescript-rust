//! Whole units through today's checker and the new one (docs/CHECKER_REWRITE.md
//! 10.22). `scripts/tc_meter.py` runs it under cachegrind and divides by lines.
//!
//! `tc_units old|new ROUNDS LINES` or `tc_units old|new ROUNDS FILE..`: the units
//! are parsed once and then checked `ROUNDS` times by one of the two. Nothing else
//! depends on `ROUNDS`, so the difference of two runs is the check calls alone:
//! no parsing, no start of the process, no first use of a table. A number is a
//! generated unit of that many lines. A unit names no other unit and opens
//! nothing. One that is not accepted ends the run: a verdict has no cost to
//! compare.
use rescript_compiler::context::IdGenerator;
use rescript_compiler::parse_arena::ParseArena;
use rescript_compiler::parser::Parser;
use rescript_compiler::parser::ast::StructureItem;
use rescript_compiler::parser::module::parse_structure;
use rescript_compiler::tc::scope::UnitSource;
use rescript_compiler::tc::segment::Segment;
use rescript_compiler::tc::unit::{Items, Opens, Unit, Worker};
use rescript_compiler::types::context::TypeContext;
use rescript_compiler::types::env::initial_env;
use rescript_compiler::types::typecore::{TypeCheckContext, prepare_typecheck_arena};
use rescript_compiler::types::typemod::type_structure;
use std::fmt::Write;
use std::sync::Arc;

/// No unit is there.
struct Nothing;

impl UnitSource for Nothing {
    fn segment(&mut self, _name: &str) -> Option<Arc<Segment>> {
        None
    }
}

/// At least `lines` lines of functions, calls, `let` and `if`, each group using
/// the one before it. O(lines).
fn generated(lines: usize) -> String {
    let mut out = String::from("let step0 = (c, n) => c ? n : 1\n");
    for at in 1..=lines.div_ceil(14) {
        let last = at - 1;
        let _ = write!(
            out,
            "let pick{at} = (c, a, b) => c ? a : b
let apply{at} = (f, x) => f(x)
let step{at} = (c, n) => {{
  let first = pick{at}(c, n, {at})
  let again = x => pick{at}(c, x, first)
  let next = apply{at}(again, first)
  if c {{
    again(next)
  }} else {{
    step{last}(c, next)
  }}
}}
let name{at} = apply{at}(x => x, \"name\")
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

/// Today's checker: a type context, the first environment and `type_structure`,
/// as the driver does for a unit.
fn old(arena: &ParseArena, structure: &[StructureItem]) -> bool {
    let ctx = TypeContext::new(Arc::new(IdGenerator::new()));
    let mut check = TypeCheckContext::new(&ctx, arena);
    let env = initial_env(&ctx);
    type_structure(&mut check, &env, arena, structure).is_ok()
}

fn new(worker: &mut Worker, arena: &ParseArena, structure: &[StructureItem]) -> bool {
    let unit = Unit {
        name: "Case",
        arena,
        items: Items::Implementation(structure),
        has_interface: false,
        opens: Opens {
            nopervasives: true,
            modules: &[],
        },
    };
    let answer = worker.check_unit(&unit, &mut Nothing).map(drop);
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
        println!("tc_units old|new ROUNDS LINES|FILE..");
        return;
    };
    let rounds: usize = rounds.parse().expect("a number of rounds");
    let mut lines = 0;
    let units: Vec<_> = sources
        .iter()
        .map(|source| {
            let text = match source.parse() {
                Ok(lines) => generated(lines),
                Err(_) => std::fs::read_to_string(source).expect("a source file"),
            };
            lines += text.lines().count();
            parsed(source, &text)
        })
        .collect();
    let mut worker = Worker::new();
    for _ in 0..rounds {
        for (at, (arena, structure)) in units.iter().enumerate() {
            let accepted = match checker.as_str() {
                "old" => old(arena, structure),
                "new" => new(&mut worker, arena, structure),
                other => panic!("no checker `{other}`"),
            };
            assert!(accepted, "{checker} does not accept unit {at}");
        }
    }
    println!("{lines}");
}
