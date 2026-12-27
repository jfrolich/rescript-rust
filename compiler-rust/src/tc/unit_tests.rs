//! Tests of slice R5a-10 (CHECKER_REWRITE 10.19): the pre-scan of a unit and
//! `Worker::check_unit`. That the generated groups of the other slices and the
//! real sources agree with today's checker is their tests' (`decl_oracle`,
//! `corpus_tests`), which check through the same function.

use super::decl_oracle::{Library, NewSide, Published, Verdict, parsed, unit_of};
use super::scope::{ARMED_MATCH, ARMED_OPEN, BinderKind};
use super::steps;
use super::unit::{Group, Items, Opens, Unit, Worker, scan_unit};
use super::{Declined, Stop};
use crate::parse_arena::ParseArena;
use crate::parser::ast::{SignatureItem, StructureItem};
use crate::parser::{Parser, module};

/// What a snippet says of the unit it stands in, by the simple definition the
/// tests compare with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Says {
    /// A group that is checked.
    Checked,
    /// An item that binds values, and is checked.
    Value,
    /// Nothing: an attribute.
    Nothing,
    /// The tree says that the unit declines.
    Scan(Declined),
    /// The translation says it.
    Walk(Stop),
}
use Says::{Checked, Nothing, Scan, Value, Walk};

/// The items of a unit: `NN` stands for a number of its own in each item.
const BOTH: &[(&str, Says)] = &[
    ("type tNN = int", Checked),
    ("type tNN<'a> = {f: 'a} and uNN = A | B(int)", Checked),
    ("type rec tNN = {f: uNN} and uNN = array<tNN>", Checked),
    ("@immediate type tNN = int", Checked),
    ("@@note", Nothing),
    ("@@deprecated(\"x\")", Nothing),
    ("/*** a comment of the module */", Nothing),
    ("@@warning(\"-27\")", Scan(Declined::WarningAttribute)),
    ("@@warnerror(\"+a\")", Scan(Declined::WarningAttribute)),
    ("@@ppwarning(\"x\")", Scan(Declined::WarningAttribute)),
    ("external fNN: int => int = \"%identity\"", Value),
    ("external fNN: int => int = \"#raw\"", Value),
    ("external fNN: int => int = \"?raw\"", Value),
    ("external fNN: int = \"%raw\"", Value),
    ("external fNN: int = \"?raw\"", Walk(Stop::Error)),
    ("external fNN: nothing => int = \"%raw\"", Walk(Stop::Error)),
    (
        "@warning(\"-3\") external fNN: int => int = \"%raw\"",
        Scan(Declined::WarningAttribute),
    ),
    ("type tNN += CNN", Scan(Declined::ExtensibleType)),
    ("type tNN = ..", Scan(Declined::ExtensibleType)),
    ("exception ENN", Nothing),
    ("exception ENN(int, string)", Nothing),
    ("exception ENN = Failure", Nothing),
    (
        "exception ENN({f: int})",
        Walk(Stop::Declined(Declined::InlineRecord)),
    ),
    ("@deprecated exception ENN", Nothing),
    ("exception ENN = Some", Walk(Stop::Error)),
    ("module type SNN = {}", Scan(Declined::ModuleType)),
    ("open MNN", Walk(Stop::Error)),
    ("%%ext", Scan(Declined::ExtensionItem)),
    ("/** doc */\ntype tNN = int", Checked),
    (
        "@foo type tNN = {/** doc */ f: int, @foo g: array<@foo int>}",
        Checked,
    ),
    ("type tNN = | @foo A | @deprecated B(int)", Checked),
    ("@deprecated type tNN = int", Checked),
    ("@notUndefined type tNN", Checked),
    (
        "type tNN = int\n@foo @warning(\"-3\") and uNN = int",
        Scan(Declined::WarningAttribute),
    ),
    ("type tNN = {@as(\"g\") f: int}", Checked),
    ("type tNN = {...int, f: int}", Scan(Declined::RecordSpread)),
    ("type tNN = {f: {g: int}}", Scan(Declined::InlineRecord)),
    ("type tNN = A({x: int})", Scan(Declined::InlineRecord)),
    ("type tNN = A | ...int", Scan(Declined::VariantSpread)),
    ("type tNN = | A: tNN", Walk(Stop::Error)),
    ("type rec tNN = | A: tNN", Checked),
    ("@unboxed type tNN = A(int)", Checked),
    ("@tag(\"k\") type tNN = A(int)", Checked),
    ("type tNN = | @as(1) A", Checked),
    ("type tNN = int = A | B", Walk(Stop::Error)),
    ("type tNN = private int", Checked),
    ("type tNN = private ([> #a] as 'r)", Scan(Declined::PrivateRow)),
    (
        "type tNN = array<module(S)>",
        Walk(Stop::Declined(Declined::PackageType)),
    ),
    (
        "type tNN = int and uNN = module(S)",
        Walk(Stop::Declined(Declined::PackageType)),
    ),
    (
        "type tNN = module(S)",
        Walk(Stop::Declined(Declined::PackageType)),
    ),
    (
        "type tNN = %ext",
        Walk(Stop::Declined(Declined::ExtensionType)),
    ),
    (
        "type tNN = array<@warning(\"-3\") int>",
        Walk(Stop::Declined(Declined::WarningAttribute)),
    ),
    ("type tNN = nothing", Walk(Stop::Error)),
    ("type rec tNN = tNN", Walk(Stop::Error)),
    ("type tNN = {f: int, f: int}", Walk(Stop::Error)),
    ("type tNN<+'a> = 'a => int", Walk(Stop::Error)),
    // A name of its own number is new, this one is met twice.
    ("type twice = int and twice = int", Walk(Stop::Error)),
];

const IMPLEMENTATION: &[(&str, Says)] = &[
    ("let xNN = 1", Value),
    ("let rec xNN = 1", Value),
    ("1", Nothing),
    ("nope", Walk(Stop::Error)),
    ("module MNN = {}", Nothing),
    ("module MNN = F(X)", Scan(Declined::Module)),
    ("module rec MNN: S = {}", Scan(Declined::RecursiveModule)),
    ("include MNN", Scan(Declined::Include)),
    ("%%raw(\"x\")", Scan(Declined::ExtensionItem)),
];

const INTERFACE: &[(&str, Says)] = &[
    ("let xNN: int", Value),
    ("let twice: int", Value),
    ("module MNN: {}", Scan(Declined::Module)),
    ("module MNN = N", Scan(Declined::Module)),
    ("module rec MNN: S", Scan(Declined::RecursiveModule)),
    ("include S", Scan(Declined::Include)),
];

/// A file of a test, parsed.
enum File {
    Implementation(Vec<StructureItem>),
    Interface(Vec<SignatureItem>),
}

impl File {
    fn parse(text: &str, interface: bool) -> (ParseArena, File) {
        let name = if interface { "Case.resi" } else { "Case.res" };
        let mut parser = Parser::new(name, text);
        let file = if interface {
            File::Interface(module::parse_signature(&mut parser))
        } else {
            File::Implementation(module::parse_structure(&mut parser))
        };
        assert!(!parser.has_errors(), "{text}");
        (parser.into_arena(), file)
    }

    fn unit<'a>(&'a self, arena: &'a ParseArena) -> Unit<'a> {
        let items = match self {
            File::Implementation(items) => Items::from(items),
            File::Interface(items) => Items::from(items),
        };
        Unit {
            items,
            ..unit_of(arena, &[])
        }
    }
}

/// The groups of a unit or why it stopped, and that the worker is reset.
fn answer(worker: &mut Worker, unit: &Unit<'_>) -> Result<Vec<Group>, Stop> {
    let result = worker
        .check_unit(unit, &mut Published::default())
        .map(|checked| checked.w.groups.clone());
    assert_forgotten(worker);
    result
}

/// How many items of a unit that is checked to its end bind values.
fn values(worker: &mut Worker, unit: &Unit<'_>) -> usize {
    let checked = worker.check_unit(unit, &mut Published::default());
    checked.expect("checked to its end").w.item_ends.len()
}

fn assert_forgotten(worker: &Worker) {
    assert!(worker.w.item_ends.is_empty());
    assert!(worker.w.groups.is_empty());
    assert_eq!(worker.decls.rows.len(), worker.decls.first as usize);
    assert_eq!(worker.c.types.rows.len(), worker.decls.first as usize);
    assert_eq!(worker.scopes.entered.len(), 1);
    assert_eq!(worker.c.g.level, 1);
    assert!(!worker.c.types.open_group);
}

/// Every snippet alone.
#[test]
fn every_kind_of_item_has_its_answer() {
    let mut worker = Worker::new();
    for (interface, own) in [(false, IMPLEMENTATION), (true, INTERFACE)] {
        for &(snippet, says) in BOTH.iter().chain(own) {
            let text = snippet.replace("NN", "0");
            let (arena, file) = File::parse(&text, interface);
            let unit = file.unit(&arena);
            let result = answer(&mut worker, &unit);
            let result = result.map(|groups| (groups.len(), values(&mut worker, &unit)));
            let expected = match says {
                Checked => Ok((1, 0)),
                Value => Ok((0, 1)),
                Nothing => Ok((0, 0)),
                Scan(reason) => Err(Stop::Declined(reason)),
                Walk(stop) => Err(stop),
            };
            assert_eq!(result, expected, "{text}");
        }
    }
}

/// Warning 38 asks about an exception of an implementation, not of an interface
/// (compiler/ml/env.ml:1853-1869). Wrong body: both.
#[test]
fn an_exception_of_an_interface_is_not_asked_about() {
    let mut worker = Worker::new();
    for (interface, expected) in [(false, 1), (true, 0)] {
        let (arena, file) = File::parse("exception E", interface);
        let answer = worker.walk(&file.unit(&arena), &mut Published::default());
        assert_eq!(answer, Ok(()));
        let scopes = &worker.scopes;
        let exceptions = scopes.armed.iter().filter(|&&entry| {
            entry & (ARMED_MATCH | ARMED_OPEN) == 0
                && scopes.binders.kind[entry as usize] == BinderKind::Extension
        });
        assert_eq!(exceptions.count(), expected, "interface: {interface}");
        worker.reset();
    }
}

/// Inside a declaration the reason is the first in the text: what an
/// annotation has comes after everything the tree says, wherever it stands.
#[test]
fn a_declaration_declines_for_what_is_written_first() {
    let many = |n: usize| {
        (0..n)
            .map(|i| format!("'p{i}"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let mut worker = Worker::new();
    for (text, reason) in [
        (
            "@unboxed @warning(\"-3\") type t = A(int)".into(),
            Declined::WarningAttribute,
        ),
        (
            "type t = private A | ...int".into(),
            Declined::VariantSpread,
        ),
        (
            "type t = A | ...int | B({x: int})".into(),
            Declined::VariantSpread,
        ),
        (
            "type t = A({x: int}) | ...int".into(),
            Declined::InlineRecord,
        ),
        (
            "type t = | @as(1) A | B: t | C({x: int})".into(),
            Declined::InlineRecord,
        ),
        (
            "type t<'a> = A | ...int constraint 'a = int".into(),
            Declined::VariantSpread,
        ),
        ("type t = {...int, g?: int}".into(), Declined::RecordSpread),
        ("type t = {g?: int, ...int}".into(), Declined::RecordSpread),
        (
            format!("type t<{}> = int = A", many(65_536)),
            Declined::Arity,
        ),
        (
            format!("@warning(\"-3\") type t<{}>", many(65_536)),
            Declined::WarningAttribute,
        ),
        ("type t = nothing\n%%ext".into(), Declined::ExtensionItem),
    ] as [(String, Declined); 11]
    {
        let (arena, structure) = parsed(&text);
        let result = answer(&mut worker, &unit_of(&arena, &structure));
        let shown = &text[..text.len().min(80)];
        assert_eq!(result, Err(Stop::Declined(reason)), "{shown}");
    }
}

/// An attribute declines where OCaml's checker reads it, and nowhere else.
/// `READ` is what an OCaml built from `compiler/` did with each name in each
/// place, with a payload and without: another verdict, warning or JavaScript
/// than for the same program without the attribute. What its frontend does with
/// one is left out (warning 101 for `as`, `string` and others where they have
/// no effect, the refused `ocaml.` names, `@deriving`, `@this`): it runs before
/// the checker, and nothing of it is left for one to read. `@deprecated` on a type
/// is read where the type is used, and changes no verdict.
#[test]
fn an_attribute_that_ocamls_checker_does_not_read_is_no_reason() {
    use Declined::WarningAttribute;
    // `DECLARATION`s come first, then the members, then the annotations.
    const PLACES: [&str; 12] = [
        "@A type t\ntype u = t",
        "@A type t = string\ntype u = t",
        "@A type t = {x: int, y: string}\ntype u = t",
        "@A type t = X | Y(int)\ntype u = t",
        "type t = {x: int, @A y: string}\ntype u = t",
        "type t = X(int) | @A Y\ntype u = t",
        "type t = X | @A Y(int)\ntype u = t",
        "type t = (int, @A string)\ntype u = t",
        "type t = array<@A string>\ntype u = t",
        "type t = int => @A string\ntype u = t",
        "type t = (@A string) => int\ntype u = t",
        "type t = (~a: @A string) => int\ntype u = t",
    ];
    const NAMES: [&str; 41] = [
        "foo",
        "res.doc",
        "deprecated",
        "warning",
        "warnerror",
        "ppwarning",
        "unboxed",
        "tag",
        "as",
        "immediate",
        "notUndefined",
        "instanceOf",
        "typeOf",
        "module",
        "scope",
        "genType",
        "gentype",
        "live",
        "dead",
        "this",
        "set",
        "get",
        "string",
        "int",
        "ignore",
        "unwrap",
        "optional",
        "internal",
        "internal.local",
        "res.jsxComponentProps",
        "res.constructor_from_spread",
        "res.patFromVariantSpread",
        "warn_on_literal_pattern",
        "inline",
        "config",
        "error",
        "ocaml.deprecated",
        "ocaml.warning",
        "res.hoistedFunction",
        "obj",
        "uncurry",
    ];
    // The places that read the name: `None` in the last column is an error of
    // the attribute that the new checker finds itself.
    const READ: [(&str, &[usize], Option<Declined>); 13] = [
        (
            "warning",
            &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
            Some(WarningAttribute),
        ),
        (
            "warnerror",
            &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
            Some(WarningAttribute),
        ),
        (
            "ppwarning",
            &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
            Some(WarningAttribute),
        ),
        ("unboxed", &[0, 1, 2, 3, 5, 6], None),
        ("tag", &[3, 5, 6], None),
        ("as", &[5, 6], None),
        ("immediate", &[1, 2, 3], None),
        // On an abstract type and an abbreviation it is stated.
        ("notUndefined", &[2, 3], None),
        ("instanceOf", &[0, 1, 2, 3], None),
        ("typeOf", &[0, 1, 2, 3], None),
        ("module", &[0, 1, 2, 3], None),
        ("scope", &[0, 1, 2, 3], None),
        ("foo", &[], None),
    ];
    let mut side = NewSide::new();
    let plain = PLACES.map(|text| side.judge(&text.replace("@A ", "")));
    let mut unread = 0;
    for name in NAMES {
        for (at, place) in PLACES.iter().enumerate() {
            for payload in ["(\"~\")", ""] {
                let text = place.replace("@A", &format!("@{name}{payload}"));
                let read = READ
                    .iter()
                    .find(|(read, places, _)| *read == name && places.contains(&at));
                match (read, side.judge(&text)) {
                    (Some((_, _, Some(reason))), Verdict::Declined(found)) => {
                        assert_eq!(found, *reason, "{text}");
                    }
                    (Some((_, _, None)), Verdict::Rejected) => {}
                    // One that is right changes the layout.
                    (Some(("unboxed", ..)), Verdict::Accepted(_)) => assert_eq!(at, 3),
                    (Some(("tag" | "as", ..)), Verdict::Accepted(_)) => {
                        assert_ne!(payload, "", "{text}");
                    }
                    (None, found) => {
                        unread += 1;
                        let found = match found {
                            Verdict::Accepted(text) => Verdict::Accepted(
                                text.replace("  @immediate\n", "")
                                    .replace("  shape never-undefined\n", "")
                                    .replace("  shape String\n", "")
                                    // `@as` on a field says its name.
                                    .replace("runtime=Some(\"~\")", "runtime=None"),
                            ),
                            other => other,
                        };
                        // An abstract type is immediate when it says so.
                        if (name, at) != ("immediate", 0) {
                            assert!(found == plain[at], "{text}: {found:?}");
                        }
                    }
                    (Some(_), found) => panic!("{text}: {found:?}"),
                }
            }
        }
    }
    println!(
        "{unread} of {} are not read",
        2 * NAMES.len() * PLACES.len()
    );
}

/// Files that mix items of every kind in every order. The other definition of
/// "first in source order" is written on the snippets: the first that the tree
/// declines, else the first that the walk stops at.
#[test]
fn generated_files_stop_at_the_first_reason() {
    let mut worker = Worker::new();
    let mut tally = [0u32; 4];
    let mut reasons = std::collections::BTreeMap::new();
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut below = |n: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state % n as u64) as usize
    };
    for file in 0..12_000 {
        let interface = file % 2 == 1;
        let own = if interface { INTERFACE } else { IMPLEMENTATION };
        // Some files have checked items only, some no reason of the tree.
        let pool: Vec<_> = BOTH
            .iter()
            .chain(own)
            .filter(|(_, says)| match file % 6 / 2 {
                0 => matches!(says, Checked | Value | Nothing),
                1 => !matches!(says, Scan(_)),
                _ => true,
            })
            .collect();
        let quiet = below(4) != 0;
        let mut text = String::new();
        let mut items = Vec::new();
        for at in 0..below(14) {
            // Mostly items without a reason, so that one stands late.
            let (snippet, says) = loop {
                let found = pool[below(pool.len())];
                if !quiet || matches!(found.1, Checked | Value | Nothing) || below(12) == 0 {
                    break *found;
                }
            };
            // A comment that ends the file is no item.
            text += &snippet.replace("NN", &at.to_string());
            text.push('\n');
            items.push(says);
        }
        text += "type last = int\n";
        items.push(Checked);

        let scan = items.iter().find_map(|says| match says {
            Scan(reason) => Some(Stop::Declined(*reason)),
            _ => None,
        });
        let walk = items.iter().find_map(|says| match says {
            Walk(stop) => Some(*stop),
            _ => None,
        });
        let groups: Vec<u32> = (0..items.len() as u32)
            .filter(|&at| items[at as usize] == Checked)
            .collect();
        let (arena, parsed) = File::parse(&text, interface);
        let unit = parsed.unit(&arena);
        assert_eq!(unit.items.len(), items.len(), "{text}");
        match (scan.or(walk), answer(&mut worker, &unit)) {
            (Some(expected), Err(stop)) => {
                assert_eq!(stop, expected, "{text}");
                let row = match (scan, stop) {
                    (Some(_), _) => 0,
                    (None, Stop::Declined(_)) => 1,
                    (None, Stop::Error) => 2,
                    (None, Stop::General) => unreachable!("no derived item"),
                };
                tally[row] += 1;
                *reasons.entry(format!("{stop:?}")).or_insert(0u32) += 1;
            }
            (None, Ok(found)) => {
                let found: Vec<u32> = found.iter().map(|group| group.item).collect();
                assert_eq!(found, groups, "{text}");
                let bound = items.iter().filter(|&&says| says == Value).count();
                assert_eq!(values(&mut worker, &unit), bound, "{text}");
                tally[3] += 1;
            }
            (expected, found) => panic!("{expected:?} and {found:?}\n{text}"),
        }
    }
    println!("by the tree, by the walk, refused, checked: {tally:?}\n{reasons:?}");
    assert!(tally.iter().all(|&count| count >= 500), "{tally:?}");
    // Every reason of the snippets, and `Error`.
    let every: std::collections::BTreeSet<String> = BOTH
        .iter()
        .chain(IMPLEMENTATION)
        .chain(INTERFACE)
        .filter_map(|(_, says)| match says {
            Scan(reason) => Some(format!("{:?}", Stop::Declined(*reason))),
            Walk(stop) => Some(format!("{stop:?}")),
            _ => None,
        })
        .collect();
    assert_eq!(
        reasons
            .into_keys()
            .collect::<std::collections::BTreeSet<_>>(),
        every
    );
}

/// An implementation whose interface is not there is never `Ok`: today's checker
/// says so. Its own errors come first. The interface is a unit like any other.
#[test]
fn a_unit_without_its_interface_is_not_checked_to_its_end() {
    let mut worker = Worker::new();
    let mut with_interface = |text: &str| {
        let (arena, structure) = parsed(text);
        let unit = Unit {
            has_interface: true,
            ..unit_of(&arena, &structure)
        };
        answer(&mut worker, &unit).map(|groups| groups.len())
    };
    let interface = Err(Stop::Declined(Declined::Interface));
    assert_eq!(with_interface("type t = int"), interface);
    assert_eq!(with_interface(""), interface);
    assert_eq!(with_interface("type t = nothing"), Err(Stop::Error));
    assert_eq!(
        with_interface("type t = int\n%%ext"),
        Err(Stop::Declined(Declined::ExtensionItem))
    );
    let (arena, file) = File::parse("type t = int\ntype u = array<t>", true);
    assert_eq!(answer(&mut worker, &file.unit(&arena)).unwrap().len(), 2);
}

/// A relation that had no answer sends its unit to today's checker, whatever the walk
/// concluded: that all is well, an error of its own, or another reason. The next unit is
/// not touched. The word stands in for a question inside an attempt that is taken back:
/// no source reaches one yet, as packages decline where they are written. The same when
/// the question comes with the publication. (CHECKER_REWRITE 10.28, decision 299)
#[test]
fn a_question_without_an_answer_declines_the_unit() {
    let mut worker = Worker::new();
    let declined = Stop::Declined(Declined::PackageType);
    for (text, alone) in [
        ("type t = int", None),
        ("type t = nothing", Some(Stop::Error)),
        ("%%ext", Some(Stop::Declined(Declined::ExtensionItem))),
    ] {
        let (arena, file) = File::parse(text, false);
        let unit = file.unit(&arena);
        worker.c.decline(Declined::PackageType);
        assert_eq!(
            answer(&mut worker, &unit).err(),
            Some(declined),
            "{text}"
        );
        assert_eq!(answer(&mut worker, &unit).err(), alone, "{text}");
    }
    let (arena, file) = File::parse("type t = int", false);
    let unit = file.unit(&arena);
    let mut checked = worker.check_unit(&unit, &mut Published::default()).unwrap();
    assert!(checked.publish(&unit, None).is_ok());
    checked.worker().c.decline(Declined::PackageType);
    assert_eq!(
        checked.publish(&unit, None).err(),
        Some(Declined::PackageType)
    );
}

/// Two values with one name in JavaScript are an error in an implementation and in
/// an interface (`check_js_names`, compiler/ml/typemod.ml:1859,
/// compiler/core/js_implementation.ml:55). An external has no such name, and of
/// the values of one name only the last counts. OCaml was asked for each.
#[test]
fn two_values_of_one_name_in_javascript_are_refused() {
    let mut worker = Worker::new();
    for (interface, implementation, accepted) in [
        (
            "let delete: int\nlet \\\"$$delete\": int",
            "let delete = 1\nlet \\\"$$delete\" = 1",
            false,
        ),
        ("let x: int\nlet x: string", "let x = 1\nlet x = \"\"", true),
        (
            "external delete: int = \"%n\"\nlet \\\"$$delete\": int",
            "external delete: int = \"%n\"\nlet \\\"$$delete\" = 1",
            true,
        ),
    ] {
        for (text, interface) in [(interface, true), (implementation, false)] {
            let (arena, file) = File::parse(text, interface);
            let result = answer(&mut worker, &file.unit(&arena));
            let expected = if accepted { None } else { Some(Stop::Error) };
            assert_eq!(result.err(), expected, "{text}");
        }
    }
}

/// A type name stands once in a unit (compiler/ml/typemod.ml:1523, 801), in
/// one group or two. OCaml refuses the first three with "Multiple definition
/// of the type name t".
#[test]
fn a_type_name_is_declared_once_a_unit() {
    let mut worker = Worker::new();
    for (text, accepted) in [
        ("type t = int\ntype t = string", false),
        ("type rec t = int and t = string", false),
        ("type t = int\ntype u = t\ntype rec v = u and t = v", false),
        ("type t = int\ntype u = t", true),
        // The unit before had `t`; `int` is no declaration of this one.
        ("type t = string\ntype int = t", true),
    ] {
        for interface in [false, true] {
            let (arena, file) = File::parse(text, interface);
            let result = answer(&mut worker, &file.unit(&arena));
            let expected = if accepted { None } else { Some(Stop::Error) };
            assert_eq!(result.err(), expected, "{text}");
        }
    }
}

/// `Res_compmisc.initial_env`: `Pervasives` and `Stdlib` when they exist, then
/// the `-open`s, the unit's own left out, an unknown one an error; a later
/// one hides an earlier one's names.
#[test]
fn a_unit_starts_with_its_opens() {
    let library = Library::new(&[
        ("Pervasives", "type p = int\ntype both = int"),
        (
            "Dep",
            "type d = int\ntype both = string\nmodule Sub = {type s = int}",
        ),
        ("Case", "type old = int\nmodule In = {type i = int}"),
    ]);
    let mut side = library.worker();
    let mut check = |text: &str, nopervasives: bool, modules: &[&str]| {
        let (arena, structure) = parsed(text);
        let modules: Vec<String> = modules.iter().map(|name| name.to_string()).collect();
        let unit = Unit {
            opens: Opens {
                nopervasives,
                modules: &modules,
            },
            ..unit_of(&arena, &structure)
        };
        let NewSide { worker, units, .. } = &mut side;
        let result = worker.check_unit(&unit, units).map(drop);
        assert_forgotten(worker);
        result
    };
    let error = Err(Stop::Error);
    assert_eq!(check("type t = p", false, &[]), Ok(()));
    assert_eq!(check("type t = p", true, &[]), error);
    assert_eq!(check("type t = (p, d)", false, &["Dep"]), Ok(()));
    assert_eq!(check("type t = d", false, &[]), error);
    assert_eq!(check("type t = s", true, &["Dep.Sub"]), Ok(()));
    assert_eq!(check("type t = s", true, &["Dep", "Sub"]), Ok(()));
    assert_eq!(check("type t = int", true, &["Missing"]), error);
    assert_eq!(check("type t = int", true, &["Dep.Missing"]), error);
    // The unit of the tests is `Case`.
    assert_eq!(check("type t = d", true, &["Case", "Dep"]), Ok(()));
    // It is there under its name for no path (compiler/ml/env.ml:1094).
    assert_eq!(check("type t = Case.old", true, &[]), error);
    assert_eq!(check("type t = int", true, &["Case.In"]), error);
    // A unit that the scan declines asks for no unit.
    let asked = side.units.asked;
    let (arena, structure) = parsed("type t = p\n%%ext");
    let unit = Unit {
        opens: Opens {
            nopervasives: false,
            modules: &[],
        },
        ..unit_of(&arena, &structure)
    };
    assert!(side.worker.check_unit(&unit, &mut side.units).is_err());
    assert_eq!(side.units.asked, asked);
}

/// What a name of a unit means is asked again by each unit: a unit compiled
/// anew, gone, or not seen is not the one the worker read before. The same
/// segment is imported once.
#[test]
fn a_unit_is_what_its_source_says_now() {
    let first = Library::new(&[("Dep", "type t = int")]);
    let second = Library::new(&[("Dep", "type u = int")]);
    let mut side = NewSide::new();
    let mut judge = |units: &Library, text: &str| {
        side.units.list = units.segments.clone();
        let accepted = matches!(side.judge(text), Verdict::Accepted(_));
        (accepted, side.scopes.units.len())
    };
    let none = Library::new(&[]);
    assert_eq!(judge(&none, "type a = Dep.t"), (false, 0));
    assert_eq!(judge(&first, "type a = Dep.t"), (true, 1));
    assert_eq!(judge(&first, "type a = Dep.t"), (true, 1));
    assert_eq!(judge(&second, "type a = Dep.t"), (false, 2));
    assert_eq!(judge(&second, "type a = Dep.u"), (true, 2));
    assert_eq!(judge(&none, "type a = Dep.u"), (false, 2));
}

/// Steps of `check_unit` at 1,000 and 10,000: linear, at most `per_element`.
fn linear(
    shape: &str,
    make: impl Fn(usize) -> String,
    expected: Result<(), Stop>,
    per_element: u64,
) {
    let steps_at = |n: usize| {
        let text = make(n);
        let (arena, structure) = on_a_deep_stack(move || parsed(&text));
        let mut worker = Worker::new();
        let steps = steps::scope(|| {
            let result = worker
                .check_unit(&unit_of(&arena, &structure), &mut Published::default())
                .map(drop);
            assert_eq!(result, expected, "{shape}");
        });
        assert_forgotten(&worker);
        steps
    };
    let (small, large) = (steps_at(1_000), steps_at(10_000));
    println!("{shape}: {small} steps at 1,000, {large} at 10,000");
    assert!(
        small >= 1_000 && large <= 11 * small,
        "{shape}: {small}, {large}"
    );
    assert!(large <= per_element * 10_000 + 200, "{shape}: {large}");
}

fn on_a_deep_stack<T: Send + 'static>(body: impl FnOnce() -> T + Send + 'static) -> T {
    let thread = std::thread::Builder::new().stack_size(1 << 30);
    thread.spawn(body).unwrap().join().unwrap()
}

fn lines(n: usize, line: impl Fn(usize) -> String) -> String {
    (0..n).map(|at| line(at) + "\n").collect()
}

#[test]
fn a_unit_is_linear() {
    let declined = |reason| Err(Stop::Declined(reason));
    linear("attributes", |n| lines(n, |_| "@@note".into()), Ok(()), 2);
    linear(
        "groups",
        |n| lines(n, |at| format!("type t{at} = int")),
        Ok(()),
        // 3 of them the end of the unit: the type marked, asked, and asked for a name in
        // JavaScript; 1 the item.
        31 + 4,
    );
    linear(
        "one group",
        |n| "type rec z = int\n".to_string() + &lines(n, |at| format!("and t{at} = int")),
        Ok(()),
        // 3 of them the end of the unit: as above.
        34 + 3,
    );
    linear(
        "members of one type",
        |n| format!("type t = {{{}}}", lines(n, |at| format!("f{at}: int,"))),
        Ok(()),
        20,
    );
    // The scan alone: no annotation is entered and no row is made.
    linear(
        "a unit that declines at its last item",
        |n| lines(n, |at| format!("type t{at} = (int, array<int>)")) + "%%ext",
        declined(Declined::ExtensionItem),
        1,
    );
    linear(
        "a type that declines at its last member",
        |n| {
            format!(
                "type t = {}| A({{x: int}})",
                lines(n, |at| format!("| B{at}(int)"))
            )
        },
        declined(Declined::InlineRecord),
        1,
    );
}

/// An item that declines is not entered, however deep it is, and neither are
/// the annotations before it: on a stack of 128 KiB.
#[test]
fn a_deep_item_that_declines_is_not_entered() {
    let nested = |word: &str, open: &str, close: &str| {
        format!("{word}{}int{}\n", open.repeat(10_000), close.repeat(10_000))
    };
    for text in [
        nested("type t = ", "array<", ">") + "%%ext",
        nested("", "[", "]") + "%%ext",
        nested("module M = {let x = ", "[", "]")
            .trim_end()
            .to_string()
            + "}\n%%ext",
    ] {
        let (arena, structure) = on_a_deep_stack(move || parsed(&text));
        let thread = std::thread::Builder::new().stack_size(128 << 10);
        let (arena, structure) = thread
            .spawn(move || {
                let steps = steps::scope(|| {
                    let result = scan_unit(&unit_of(&arena, &structure));
                    assert_eq!(result, Err(Declined::ExtensionItem));
                });
                assert!(steps <= 2, "{steps}");
                (arena, structure)
            })
            .unwrap()
            .join()
            .unwrap();
        // Dropping the tree recurses.
        on_a_deep_stack(move || drop((arena, structure)));
    }
}

/// The length of every table a worker keeps from unit to unit.
fn kept(worker: &Worker) -> Vec<usize> {
    let Worker {
        c,
        scopes,
        decls,
        st,
        w,
        ..
    } = worker;
    vec![
        c.g.nodes.len(),
        c.g.lists.len(),
        c.g.params.len(),
        c.g.forward.len(),
        c.g.template_nodes.len(),
        c.extras.descriptors.len(),
        c.extras.variants.len(),
        c.extras.row_fields.len(),
        c.types.rows.len(),
        c.types.occurs.len(),
        c.types.manifests.len(),
        scopes.names.len() as usize,
        scopes.binders.len() as usize,
        scopes.heads.len(),
        scopes.units.len(),
        scopes.unit_heads.len(),
        scopes.known_units.len(),
        scopes.missing_units.len(),
        scopes.imported_members.len(),
        scopes.segment_names.slots(),
        scopes.unit_read.len(),
        scopes.warnings.len(),
        decls.rows.len(),
        decls.members.len(),
        decls.types.len(),
        decls.node_marks.len(),
        decls.member_marks.len(),
        decls.first_label.len(),
        st.rows.len(),
        st.foreign.rows.len(),
        st.foreign.instances.instances.len(),
        w.rows.exprs.len(),
        w.rows.pats.len(),
        w.pats.rows.len(),
        w.schemes.len(),
        w.templates.len(),
        w.named.len(),
        w.speculations.len(),
    ]
    .into_iter()
    .chain(decls.uses.lengths())
    .chain(st.foreign.path_lengths())
    .chain(w.possible.lengths())
    .collect()
}

/// A thousand units on one worker, every third refused or declined in the
/// middle of a group, each with an open and a type of another unit. After the
/// first round no table is longer and nothing is allocated; and the last unit
/// is checked as by a new worker.
#[test]
fn a_thousand_units_leave_one_worker_as_it_was() {
    let library = Library::new(&[(
        "Dep",
        "type t<'a> = {f: 'a}\ntype u = t<int>\ntype v = A(int) | B(int)",
    )]);
    let texts = [
        "type a<'p> = array<Dep.t<'p>>\ntype rec b = {x: c, y: Dep.u} and c = A(b) | B(a<int>)",
        "type a = Missing.t",
        "type rec a = {f: b, g: Dep.u} and b = array<a>\ntype c = {f: a, g: nothing}",
        "type rec a = array<b> and b = (a, Dep.t<int>)",
        "type a = Dep.u\ntype b = (a, module(S))",
        "type t = int\n%%ext",
        "let id = x => x\nlet a = {let b = id(1); (y, z) => id(z(b, y))}\nlet w = id(id)",
        "let id = x => x\nlet a = (x, y) => {let b = id(1); let c = id(y); c(b, {module N = M(M); x})}",
        "type r = {f: int, g: string}\nlet a = r => switch r { | {f, g: _} => (f, r.g) | _ => (Missing, 1) }",
        "let a = x => {let y = {f: x}; switch y.f { | Dep.A(z) | Dep.B(z) => [z, Dep.A(1)] }}",
        "type p = private [> #a(int)]\nlet a = x => (x[\"o\"], #b(x))\nlet b = ({\"o\": 1, \"p\": #a} :> {\"o\": int})",
        "let a = (Dep.A(x), {Dep.f: y}) => switch (x, y) { | (Some(1 | 2), [_, z]) => {f: z} | _ => {f: ?1} }",
    ];
    let units: Vec<_> = texts.iter().map(|text| parsed(text)).collect();
    let open = ["Dep".to_string()];
    let mut side = library.worker();
    let round = |side: &mut NewSide, at: usize| {
        let (arena, structure) = &units[at % units.len()];
        let unit = Unit {
            opens: Opens {
                nopervasives: false,
                modules: &open,
            },
            ..unit_of(arena, structure)
        };
        let accepted = side.worker.check_unit(&unit, &mut side.units).is_ok();
        assert_eq!(
            accepted,
            matches!(at % units.len(), 0 | 10),
            "{}",
            texts[at % units.len()]
        );
    };
    for at in 0..2 * texts.len() {
        round(&mut side, at);
    }
    let before = kept(&side.worker);
    let allocated = allocation_counter::measure(|| {
        for at in 0..1_000 {
            round(&mut side, at);
        }
    });
    assert_eq!(kept(&side.worker), before);
    assert_eq!(allocated.count_total, 0, "{allocated:?}");
    let signature = side.judge(texts[0]);
    assert!(signature == library.worker().judge(texts[0]));
}
