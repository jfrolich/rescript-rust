//! Warnings of whole units, with their places and texts, against today's checker
//! (R5b-5).

use super::Declined;
use super::decl_oracle::{Library, NewSide, parsed, unit_of};
use super::graph::NONE;
use super::nested_values::{WarningRow, compare_rows};
use super::report::report;
use super::scope::WarningKind;
use super::unit::{Opens, Unit};
use crate::diagnostics::WarningConfig;
use crate::driver::{CompilerOptions, compile_source_in_process};
use crate::parse_arena::{LocIdx, ParseArena};
use crate::parser::code_frame::has_printable_range;

/// The warnings whose rows `Worker::check_unit` makes and whose text is built.
pub(super) const RAISED: &str =
    "-a+3+8+9+11+12+20+21+23+26+27+28+30+32+33+34+35+37+38+39+43+44+45+52+56+57+60+111";

/// `line:first-last` as both compilers print it; nothing for a place that is none.
pub(super) fn place(arena: &ParseArena, loc: u32) -> String {
    if loc == NONE {
        return String::new();
    }
    let (start, end) = (arena.loc_start(LocIdx(loc)), arena.loc_end(LocIdx(loc)));
    if !has_printable_range(start, end) {
        return String::new();
    }
    let (first, last) = (start.cnum - start.bol + 1, end.cnum - end.bol);
    match (start.line == end.line, first == last) {
        (true, true) => format!("{}:{first}", start.line),
        (true, false) => format!("{}:{first}-{last}", start.line),
        (false, _) => format!("{}:{first}-{}:{last}", start.line, end.line),
    }
}

/// The lines of a message that say something, without what is before and after
/// them.
pub(super) fn said<'a>(lines: impl Iterator<Item = &'a str>) -> String {
    let lines = lines.map(str::trim).filter(|line| !line.is_empty());
    lines.collect::<Vec<_>>().join("\n")
}

pub(super) fn new_reports(side: &mut NewSide, opens: &[String], text: &str) -> Vec<String> {
    let (arena, structure) = parsed(text);
    // As `todays_reports`: 109 for one has no text yet.
    let mut warnings = WarningConfig::new();
    warnings.parse(RAISED).expect("a list");
    let unit = Unit {
        opens: Opens {
            nopervasives: true,
            modules: opens,
        },
        warnings: &warnings,
        ..unit_of(&arena, &structure)
    };
    reports_of(side, &unit, text)
}

/// `compare_rows` of what [`todays_reports`] and [`new_reports`] answer: how many further
/// texts of warning 8 were let through.
pub(super) fn compare_reports(today: &[String], new: &[String]) -> Result<usize, String> {
    let row = |report: &String| {
        let (place, text) = report.split_once(' ').expect("a place first");
        let guarded = "this pattern-matching is not exhaustive";
        WarningRow {
            place: place.to_string(),
            missing_case: text.starts_with("You forgot to handle") || text.starts_with(guarded),
            text: text.to_string(),
        }
    };
    let rows = |reports: &[String]| reports.iter().map(row).collect::<Vec<_>>();
    compare_rows(&rows(today), &rows(new))
}

/// The warnings of a unit the new checker accepts.
pub(super) fn reports_of(side: &mut NewSide, unit: &Unit<'_>, text: &str) -> Vec<String> {
    let NewSide { worker, units, .. } = side;
    let checked = worker
        .check_unit(unit, units)
        .unwrap_or_else(|stop| panic!("{text}: {stop:?}"));
    let reports = checked.report(unit).expect(text);
    reports
        .iter()
        .map(|report| {
            let message = report.warning.message();
            format!(
                "{} {}",
                place(unit.arena, report.loc),
                said(message.lines())
            )
        })
        .collect()
}

pub(super) fn todays_reports(library: &Library, opens: &[String], text: &str) -> Vec<String> {
    let options = CompilerOptions {
        check_only: true,
        nopervasives: true,
        open_modules: opens.to_vec(),
        warning_specs: vec![RAISED.to_string()],
        ..Default::default()
    };
    todays_reports_with(library, &options, text)
}

/// The warnings of a unit today's checker accepts with the options given.
pub(super) fn todays_reports_with(
    library: &Library,
    options: &CompilerOptions,
    text: &str,
) -> Vec<String> {
    todays_reports_of(library, options, text, false)
}

/// [`todays_reports_with`] of a unit that has an interface in `library`, or not.
pub(super) fn todays_reports_of(
    library: &Library,
    options: &CompilerOptions,
    text: &str,
    has_interface: bool,
) -> Vec<String> {
    let reports = todays_answer(library, options, text, has_interface);
    let reports = reports.unwrap_or_else(|error| panic!("{text}: {error}"));
    reports.into_iter().map(|(_, report)| report).collect()
}

/// The number and the text of each warning, or the error. `has_interface`: `library` has
/// that of the unit.
pub(super) fn todays_answer(
    library: &Library,
    options: &CompilerOptions,
    text: &str,
    has_interface: bool,
) -> Result<Vec<(String, String)>, String> {
    let registry = &library.registry;
    let (file, name) = ("Case.res", "Case");
    let compiled =
        compile_source_in_process(text, file, name, options, registry, has_interface, None)
            .map_err(|error| error.to_string())?;
    let mut plain = String::new();
    let mut parts = compiled.warnings.split('\u{1b}');
    plain.push_str(parts.next().unwrap());
    for part in parts {
        plain.push_str(part.split_once('m').unwrap().1);
    }
    let reports = plain
        .split("Warning number")
        .skip(1)
        .map(|report| {
            let (number, report) = report.split_once("Case.res").unwrap();
            let (place, message) = report.split_once('\n').unwrap();
            let place = place.trim_start_matches(':');
            let message = message.lines().filter(|line| !line.contains(['│', '┆']));
            let number = number.split_whitespace().next().unwrap();
            (number.to_string(), format!("{place} {}", said(message)))
        })
        .collect();
    Ok(reports)
}

pub(super) const OLD: &str = "\
@deprecated(\"t gone\") type t = int
@deprecated type p<'a> = array<'a>
type v = A | @deprecated(\"c gone\") B(int) | @deprecated({migrate: 1}) C | @deprecated({reason: \"r\", migrate: 1}) D
type fine = t
type r = {x: int, y: int, z: int}
type hidden = private {mutable w: int}
@deprecated(\"v gone\") let v = 1
@deprecated({reason: \"moved\", migrate: 1}) let moved = 1
@deprecated({migrate: 1}) let quiet = 1
@deprecated(\"two
lines\") let two = 1
@deprecated external e: int => int = \"%a\"
let w = 1
external hide: hidden = \"%b\"
module Sub = {
  @deprecated(\"s gone\") type s = int
  @deprecated(\"u gone\") let u = 1
  let w = \"\"
}
module Other = Sub
@deprecated(\"m
gone\")
module Dm = {
  @deprecated(\"in m\") type s = int
  let u = 1
  module In = {
    let k = 1
  }
}
@deprecated({reason: \"no text\", migrate: 1})
module Dr = {
  let u = 1
}
@deprecated(\"e gone\") exception Ex(int)
@deprecated({migrate: 1}) exception Eq
";

/// The programs, and how many warnings each has.
pub(super) const PROGRAMS: &[(&str, usize)] = &[
    ("let a = Old.v", 1),
    ("let a = v", 1),
    ("let a = moved", 1),
    ("let a = Old.quiet", 0),
    ("let a = Old.two", 1),
    ("let a = Old.e(1)", 1),
    ("let a = Old.Dm.u", 1),
    ("let a = Dm.In.k", 1),
    ("let a = Old.Dr.u", 1),
    ("let a = Sub.u", 1),
    ("let a = Old.Other.u", 1),
    ("let a = Other.u", 1),
    ("let f = x => (x, Old.v, Dm.u)", 2),
    ("type a = Old.t", 1),
    ("type a = (Old.p<Old.t>, t)", 3),
    ("type a = fine\ntype b = array<Sub.s>\ntype c = Other.s", 2),
    (
        "type a = {x: Old.t, y: option<t>}\ntype b = K(t) | L(Old.t)",
        4,
    ),
    ("let a = Old.B(1)", 1),
    ("let a = (Old.C, D)", 1),
    ("let f = (x: Old.v) => switch x { | B(_) => 1 | _ => 3 }", 1),
    ("let f = (x: t) => x", 1),
    (
        "@deprecated external own: int => int = \"%a\"\nlet a = own(1)\nlet b = own(2)",
        2,
    ),
    (
        "@deprecated(\"mine\") type t = int\ntype u = t\nlet f = (x: t) => x",
        2,
    ),
    ("@deprecated(\"mine\") type rec t = A(t) and u = t", 2),
    ("@deprecated({migrate: 1}) type t = int\ntype u = t", 0),
    (
        "type t = | @deprecated(\"k\") K | @deprecated({migrate: 1}) L\nlet a = (K, L)",
        1,
    ),
    ("type rec a = {x: t, y: int} and b = {y: t}\ntype c = t", 4),
    (
        "let a = (Old.Ex(1), Ex(2), Eq)\nlet f = x => switch x { | Ex(_) => 1 | _ => 2 }",
        3,
    ),
    (
        "@deprecated(\"no\") exception E(int)\n@deprecated exception B\n@deprecated({migrate: 1}) exception C\n@deprecated({reason: \"r\", migrate: 1}) exception D\nexception F = E\nlet a = [E(1), B, C, D, F(1)]",
        3,
    ),
    ("let f = c => { while c { assert(false) }; 1 }", 1),
    ("let f = () => { @deprecated(\"l\") exception L; L }", 1),
    ("type rec a = K(int) | L and b = L | K", 2),
    ("let f = r => { let {x} = (r: Old.r); x }", 1),
    (
        "type q = {a: int, b?: int, c: int}\nlet f = ({b: ?b, c}: q) => (b, c)",
        1,
    ),
    // Fields by two spellings of the type, whose rows are apart: `y`, then `z`.
    (
        "let f = r => switch r { | {Old.x: 1, Too.O.z: 3} => 1 | _ => 2 }",
        1,
    ),
    (
        "let f = r => switch r { | {Old.y: 1, Too.O.x: 3} => 1 | _ => 2 }",
        1,
    ),
    ("let f = (r: Old.r) => {...r, x: 1, y: 2, z: 3}", 1),
    ("let f = () => {hide.w = 1}", 1),
    ("let rec f = x => x\nlet rec g = x => g(x)", 1),
    // The approximation of a body reports no use of its own.
    ("let rec f = x => (f(x): Old.t)", 1),
    ("let f = x => (x: Old.Dm.s)", 2),
    ("let rec f = x => (f(x): Old.Dm.s)", 2),
    ("let rec f = x => (f(x): (Old.Dm.s, Old.t))", 3),
    // A value that is typed twice: what nobody uses is told twice, but for the name of
    // a `let rec` that its own group uses.
    (
        "type t<'a> = list<'b> constraint 'a = array<'b>\ntype r = {k: 'b. t<array<'b>>}\nlet mk = _ => list{}\nlet x = {k: mk({let g = 1; 1})}",
        2,
    ),
    (
        "type t<'a> = list<'b> constraint 'a = array<'b>\ntype r = {k: 'b. t<array<'b>>}\nlet mk = _ => list{}\nlet x = {k: mk({let rec g = x => g(x); 1})}",
        1,
    ),
    (
        "type t<'a> = list<'b> constraint 'a = array<'b>\ntype r = {k: 'b. t<array<'b>>}\nlet mk = _ => list{}\nlet x = {k: mk({let rec g = x => h(x) and h = x => g(x); 1})}",
        2,
    ),
    (
        "type t<'a> = list<'b> constraint 'a = array<'b>\ntype r = {k: 'b. t<array<'b>>}\nlet mk = _ => list{}\nlet x = {k: mk({let rec g = x => g(x) and h = x => g(x); 1})}",
        3,
    ),
    (
        "type t<'a> = list<'b> constraint 'a = array<'b>\ntype r = {k: 'b. t<array<'b>>}\nlet mk = _ => list{}\nlet x = {k: mk({let rec g = x => g(x); {k: mk({let rec h = x => h(x); 1})}})}",
        2,
    ),
    (
        "type t<'a> = list<'b> constraint 'a = array<'b>\ntype r = {k: 'b. t<array<'b>>}\nlet mk = _ => list{}\nlet x = {k: mk({k: mk({k: mk({let rec g = x => g(x); 1})})})}",
        1,
    ),
    // One partial match and no other: a default is in no parameter's own match.
    ("type o = N | S(int)\nlet f = (~a as S(x)=N, ()) => x", 1),
    // This one would fit the option of the parameter too.
    ("let f = (~a as Some(x)=Some(1), ()) => x", 1),
    // A partial match is told at once, a case that is not needed at the end.
    (
        "type s = P | Q\nlet f = (x: s) => switch x { | P => 1 }\nlet a = v\nlet g = (x: s) => switch x { | P => 1 | Q => 2 | _ => v }\nlet h = (x: s) => switch x { | Q => 1 }\nlet b = moved",
        6,
    ),
    (
        "type s = P | Q\nlet g = (x: s) => switch x { | P => 1 | P => 2 | Q => 3 | Q => 4 }\nlet f = (x: t) => switch x { | 1 => 1 | 1 => 2 | _ => 3 }",
        4,
    ),
    // The tree is that of the parser: `let (a, b) = (1, 2)` would be one binding here
    // and two in a build. What nobody uses, at the end, in the order it was bound, between the matches.
    ("let f = x => 1", 1),
    ("let f = z => {let (a, b) = z; a}", 1),
    ("let f = z => {let (a, b) = z; 1}", 2),
    ("let f = z => {let (_a, b) = z; _a}", 1),
    ("let f = z => {let (_a, b) = z; 1}", 1),
    ("let f = z => {let (a, (b, c) as d) = z; c}", 3),
    ("let f = z => {let (a, b) = z and (c, d) = z; d}", 3),
    ("let f = z => {let (a, b) = {let (c, d) = z; (c, 1)}; 1}", 3),
    ("let f = ((a, b)) => 1", 2),
    ("let f = ((a, b)) => a", 1),
    ("let f = (~a=1, ~b as (c, d)=(1, 2), ()) => c", 2),
    ("let f = (r: Old.r) => {let {x, y, _} as q = r; x}", 2),
    ("let x = 1\nlet x = 2", 1),
    ("let (x, y) = (1, 2)\nlet x = 2", 1),
    ("let x = 1\nlet x = x", 0),
    ("let rec x = () => y() and y = () => 1\nlet y = 2", 0),
    ("let rec x = () => y() and y = () => 1\nlet x = 2", 1),
    ("let rec x = () => 1\nlet x = 2", 2),
    (
        "let f = () => {let rec g = () => h() and h = () => g(); 1}",
        2,
    ),
    (
        "let f = () => {let rec g = () => {let (a, b) = (g(), 1); b}; g}",
        1,
    ),
    ("external e: int = \"%a\"\nlet e = 1", 1),
    (
        "type s = P | Q\nlet f = (x: s) => {let a = 1; switch x { | P => 1 | P => 2 | Q => 3 }}\nlet g = b => 1",
        3,
    ),
];

/// Every text and place is today's, in its order.
#[test]
fn the_warnings_of_a_unit_are_todays() {
    let library = Library::new(&[("Old", OLD), ("Too", "module O = Old")]);
    let opens = ["Old".to_string()];
    let mut side = library.worker();
    let mut wrong = Vec::new();
    for &(text, count) in PROGRAMS {
        let old = todays_reports(&library, &opens, text);
        let new = new_reports(&mut side, &opens, text);
        if new != old || new.len() != count {
            wrong.push(format!("{text}\n  today {old:#?}\n  new   {new:#?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// Units with an operand that OCaml types a second time, with the expected type
/// (`translate_unified_ops`, compiler/ml/typecore.ml:4369-4487): how many warnings
/// today's checker says and how many ours, and the further texts among today's
/// (CHECKER_DEPARTURES.md, W-1). OCaml says as many as today's.
#[test]
fn an_operand_says_its_warnings_once() {
    let before = "@deprecated(\"d\") external dep: int = \"%dep\"\nexternal magic: 'a => 'b = \"%identity\"\n";
    let library = Library::new(&[("Pervasives", "external \\\"+\": ('a, 'a) => 'a = \"%add\"")]);
    let opens = ["Pervasives".to_string()];
    let mut side = library.worker();
    let closed = "let f = x => (switch x {| #A => magic(1) | _ if false => magic(3)}) + {let _ = (x: [#A | #B])\n1}";
    for (text, todays, ours, further) in [
        ("let a = 1 + dep", 2, 1, 0),
        ("let a = 1 + (2 + dep)", 4, 1, 0),
        ("let a = dep + 1", 1, 1, 0),
        ("let f = () => 1 + {let x = 2\n3}", 2, 1, 0),
        ("let f = (a: int, y) => a + switch y {| 1 => 2}", 2, 1, 0),
        (
            "let f = y => 1 + switch y {| Some(z) => 2 | None => 3}",
            1,
            1,
            0,
        ),
        (closed, 2, 1, 1),
    ] {
        let text = format!("{before}{text}");
        let old = todays_reports(&library, &opens, &text);
        let new = new_reports(&mut side, &opens, &text);
        assert_eq!(
            (old.len(), new.len()),
            (todays, ours),
            "{text}\n{old:#?}\n{new:#?}"
        );
        assert_eq!(compare_reports(&old, &new), Ok(further), "{text}");
        if further == 1 {
            assert!(
                old[0].contains("some other tag") && old[1].contains("| #B"),
                "{old:#?}"
            );
            assert_eq!(old[0], new[0]);
        }
    }
    // As errors the verdict is the same.
    for (text, fatal) in [
        ("let a = 1 + dep", true),
        ("let a = 1 + 2", false),
        (closed, true),
    ] {
        let text = format!("{before}{text}");
        let options = CompilerOptions {
            check_only: true,
            nopervasives: true,
            open_modules: opens.to_vec(),
            warning_specs: vec!["-a+3+8".to_string()],
            warning_error_specs: vec!["+3+8".to_string()],
            ..Default::default()
        };
        let registry = &library.registry;
        let today =
            compile_source_in_process(&text, "Case.res", "Case", &options, registry, false, None);
        assert_eq!(today.is_err(), fatal, "{text}");
        let mut warnings = WarningConfig::new();
        warnings.parse("-a+3+8").expect("a list");
        warnings.parse_as_error("+3+8").expect("a list");
        let (arena, structure) = parsed(&text);
        let unit = Unit {
            warnings: &warnings,
            opens: Opens {
                nopervasives: true,
                modules: &opens,
            },
            ..unit_of(&arena, &structure)
        };
        let NewSide { worker, units, .. } = &mut side;
        let checked = worker.check_unit(&unit, units).expect("accepted");
        assert_eq!(checked.scopes.warning_sets.fatal, fatal, "{text}");
    }
}

/// Warning 41 prints types, which no part of the new checker does yet.
#[test]
fn a_warning_without_a_text_declines() {
    let library = Library::new(&[]);
    let mut side = library.worker();
    let (arena, structure) = parsed("type a = K");
    let unit = unit_of(&arena, &structure);
    let NewSide { worker, units, .. } = &mut side;
    worker.check_unit(&unit, units).expect("accepted");
    assert_eq!(report(worker, &unit), Ok(Vec::new()));
    let sets = &mut worker.scopes.warning_sets;
    sets.start(WarningConfig::everything());
    worker.scopes.warn(WarningKind::AmbiguousName, 0, 0, 0);
    assert_eq!(report(worker, &unit), Err(Declined::WarningAttribute));
}
