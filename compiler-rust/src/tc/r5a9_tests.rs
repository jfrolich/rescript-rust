//! Tests of slice R5a-9 (CHECKER_REWRITE 10.23): what a unit publishes is, as
//! text, what today's checker publishes of it, whole: the printed signature,
//! attributes and layouts, but for the positions in paths
//! (`without_positions`). A second unit then reads it as it reads today's.

use super::bridge::from_old::without_positions;
use super::canonical::canonical_signature;
use super::decl_oracle::{
    Group, Library, NewSide, Published, Verdict, generate, generate_abbreviations, generate_mutual,
    generate_mutual_variants, generate_optional, generate_records, generate_ring, generate_signs,
    generate_variants, generate_wild, parsed, source, tied_member, todays_answer,
    todays_answer_opened, unit_of,
};
use super::r5a2b_tests::{LIBRARY, generate_named};
use super::segment::Segment;
use super::unit::{Opens, Unit, Worker};
use super::walk_oracle::{self, Around};
use super::{Declined, Stop, member_oracle, steps};
use crate::cmi::persistent_env::ModuleRegistry;
use std::sync::Arc;

/// What `text` publishes, or why it stops.
fn published(side: &mut NewSide, text: &str) -> Result<Segment, Stop> {
    published_opening(side, &[], text)
}

/// The same with an `-open` for each of `opens`.
fn published_opening(side: &mut NewSide, opens: &[String], text: &str) -> Result<Segment, Stop> {
    let (arena, structure) = parsed(text);
    let unit = Unit {
        opens: Opens {
            nopervasives: true,
            modules: opens,
        },
        ..unit_of(&arena, &structure)
    };
    let mut checked = side.worker.check_unit(&unit, &mut side.units)?;
    Ok(checked.publish(&unit, None))
}

/// The first line in which two texts differ, for a message.
fn first_line<'a>(old: &'a str, new: &'a str) -> (&'a str, &'a str) {
    let mut lines = old.lines().zip(new.lines());
    lines
        .find(|(old, new)| old != new)
        .unwrap_or(("<the other is longer>", ""))
}

fn assert_same_text(text: &str, old: &str, new: &Segment) {
    let new = without_positions(&canonical_signature(new));
    let old = without_positions(old);
    let (before, after) = first_line(&old, &new);
    assert!(old == new, "{text}\ntoday: {before}\nnew:   {after}");
}

/// How many of `seeds` both accept; every one of them has one text. Today's
/// checker may refuse only what it is known to refuse wrongly (`tied_member`),
/// counted aside.
fn agreed(
    registry: &ModuleRegistry,
    side: &mut NewSide,
    seeds: std::ops::Range<u64>,
    make: &dyn Fn(u64) -> Group,
) -> u32 {
    let (mut agreed, mut tied) = (0, 0);
    for seed in seeds {
        let group = make(seed);
        let text = source(&group);
        let Ok(new) = published(side, &text) else {
            continue;
        };
        let old = match todays_answer(registry, &text) {
            Ok(old) => old,
            Err(error) => {
                assert!(tied_member(&group), "seed {seed}: {text}\n{error}");
                tied += 1;
                continue;
            }
        };
        assert_same_text(&text, &old, &new);
        agreed += 1;
    }
    println!("{tied} that today's checker refuses wrongly");
    assert!(tied * 20 <= agreed, "{tied} of {agreed}");
    agreed
}

/// Every class but the expansions of a group's own types, which today's
/// checker refuses and OCaml accepts (`generate_expansion`).
#[test]
fn generated_units_publish_todays_text() {
    let registry = ModuleRegistry::new();
    let mut side = NewSide::new();
    let classes: [(&str, &dyn Fn(u64) -> Group); 10] = [
        ("any", &generate),
        ("abbreviations", &generate_abbreviations),
        ("wild", &generate_wild),
        ("records", &generate_records),
        ("optional fields", &generate_optional),
        ("variants", &generate_variants),
        ("mutual", &generate_mutual),
        ("mutual variants", &generate_mutual_variants),
        ("rings", &generate_ring),
        ("signs", &generate_signs),
    ];
    for (class, make) in classes {
        let agreed = agreed(&registry, &mut side, 0..400, make);
        println!("{class}: {agreed} of 400 published");
        assert!(agreed >= 40, "{class}: {agreed}");
    }
}

/// Units with values, by the generator of the walk: alone, with values of other
/// units, and with some of those opened.
#[test]
fn generated_values_publish_todays_text() {
    let library = Library::new(&walk_oracle::LIBRARY);
    let mut side = library.worker();
    for around in [Around::Nothing, Around::Library, Around::Opened] {
        let opens = around.opens();
        let mut agreed = 0;
        for seed in 0..5_000 {
            let text = walk_oracle::source(&walk_oracle::generate(seed, around));
            let Ok(new) = published_opening(&mut side, &opens, &text) else {
                continue;
            };
            let old = todays_answer_opened(&library.registry, &opens, &text)
                .unwrap_or_else(|error| panic!("seed {seed}: {text}\n{error}"));
            assert_same_text(&text, &old, &new);
            agreed += 1;
        }
        println!("values, {around:?}: {agreed} of 5000 published");
        assert!(agreed >= 700, "{around:?}: {agreed}");
    }
}

/// Units with records, constructors, patterns and `switch`, over a library.
#[test]
fn generated_members_publish_todays_text() {
    let library = Library::new(&[
        ("Shapes", &member_oracle::library()),
        ("Again", member_oracle::AGAIN),
    ]);
    let mut side = library.worker();
    // What a match lacks is a warning, and no part of what is published.
    side.worker.w.assume_total = true;
    let mut agreed = 0;
    for seed in 0..3_000 {
        let case = member_oracle::generate(seed);
        let text = case.items.text();
        let opens = match case.opened {
            true => vec!["Shapes".to_string()],
            false => vec![],
        };
        let Ok(new) = published_opening(&mut side, &opens, &text) else {
            continue;
        };
        let old = todays_answer_opened(&library.registry, &opens, &text)
            .unwrap_or_else(|error| panic!("seed {seed}: {text}\n{error}"));
        assert_same_text(&text, &old, &new);
        agreed += 1;
    }
    println!("members: {agreed} of 3000 published");
    assert!(agreed >= 500, "{agreed}");
}

/// The exports of a published unit, every member of one name among them, are
/// those of the bridge: no canonical text has them.
#[test]
fn a_published_unit_exports_what_the_bridge_does() {
    let text = "type a = {x: int}\ntype b = {x: int, y?: int}\ntype c = P(int) | Q\n\
                type d = P(string)\ntype e = P\nlet x = 1\nlet x = 2\nexternal q: int = \"%q\"\nexception P(int)\nexception R";
    let library = Library::new(&[("Case", text)]);
    let (_, old) = &library.segments[0];
    let new = published(&mut NewSide::new(), text).unwrap();
    let exports = |segment: &Segment| -> Vec<_> {
        let items = segment.items.iter();
        items
            .map(|item| (segment.text(item.name).to_string(), item.kind, item.payload))
            .collect()
    };
    assert_eq!(exports(&new), exports(old));
    let flags = |segment: &Segment| -> Vec<_> {
        let members = segment.members.iter();
        members.map(|row| (row.tag_or_pos, row.flags)).collect()
    };
    assert_eq!(flags(&new), flags(old));
}

/// An external of another unit whose call is as expansive as its arguments
/// (compiler/ml/typecore.ml:2068, 2119-2129), and one that is not.
#[test]
fn a_call_of_another_units_external_is_as_expansive_as_todays() {
    let library = Library::new(&[(
        "Ext",
        "external same: 'a => 'a = \"%component_identity\"\nexternal id: 'a => 'a = \"%identity\"\n\
         external stop: 'e => ('a => 'a) = \"%raise\"\nexternal label: (~e: 'e) => ('a => 'a) = \"%raise\"",
    )]);
    let mut side = library.worker();
    for (text, accepted) in [
        ("let f = Ext.same(x => x)", true),
        ("let f = {Ext.same}(x => x)", true),
        ("let f = Ext.id(x => x)", false),
        ("let f = Ext.stop(1)", true),
        ("let f = Ext.label(~e=1)", false),
    ] {
        let today = todays_answer(&library.registry, text);
        match (published(&mut side, text), today, accepted) {
            (Ok(new), Ok(old), true) => assert_same_text(text, &old, &new),
            (Err(Stop::Error), Err(_), false) => {}
            (new, old, _) => panic!("{text}: {:?}, {old:?}", new.err()),
        }
    }
}

/// Types of other units, by their own path and through aliases.
#[test]
fn units_over_the_library_publish_todays_text() {
    let library = Library::new(&LIBRARY);
    let mut side = library.worker();
    let agreed = agreed(&library.registry, &mut side, 0..1_500, &generate_named);
    println!("over the library: {agreed} of 1500 published");
    assert!(agreed >= 500, "{agreed}");
}

/// Written programs: what no generator writes.
const PROGRAMS: &[&str] = &[
    "",
    "@@note\n/*** the module */",
    "type t",
    "type t<'a> = 'a",
    "type same<'a> = ('a, 'a, array<'a>)\ntype apart<'a, 'b> = ('b, 'a)",
    // Attributes, with every kind of payload a reader keeps.
    "/** doc */\n@foo @bar(\"x\") type t = {/** field */ f: int, @a(1) @b(1.5) @c(2n) @d(true) mutable g: string}",
    "@foo(name) @foo({x: 1}) @foo((\"a\", \"b\")) @foo(`raw`) @foo({\"in\"}) type t = int",
    "@foo(: int) @foo('c') type t = | @a A | /** b */ B(int) | @deprecated(\"no\") C(int, string)",
    "@deprecated type rec dep = int",
    "@immediate type t = int\ntype abstract = t",
    "@genType.import((\"./m\", \"N\")) type t",
    // A polymorphic field, labels, optional parameters.
    "type t<'x> = {id: 'a. 'a => 'a, two: 'a 'b. ('a, 'b, 'x) => 'b}",
    "type f<'a> = (~x: 'a, ~y: int=?, string) => option<'a>",
    "type f = (~x: int, ~y: string) => unit",
    // Layouts: constants, blocks, a tuple of one name, lists.
    "type t = A | B | C(int) | D(int, string) | E((int, string))",
    "type rec tree<'a> = Leaf | Node(tree<'a>, 'a, tree<'a>)",
    // The latest of a member's name is exported.
    "type a = {x: int, y: int}\ntype b = {x: string}\ntype c = X | Y\ntype d = X(int)",
    "type rec a = {b: b} and b = {a: a} and c = array<a>",
    "type p1 = (bool, unit, exn, float, char)\n\
     type p2<'a> = (list<'a>, result<'a, int>, dict<'a>, promise<'a>, bigint, unknown)",
    // Externals the resolver leaves as written.
    "external id: 'a => 'a = \"%identity\"\nexternal n: int = \"%n\"\n@foo external f: (~x: 'a, 'b) => 'a = \"#f\"",
    "type t\ntype fn<'a> = (t, 'a) => int\nexternal f: fn<int> = \"%f\"\nexternal g: t = \"#g\"",
    "type t\nexternal f: t => int = \"%a\"\ntype u = array<t>\n@deprecated external f: u => u = \"%b\"",
    "external f: int => int = \"?f\"",
    // Externals and values together, by name, in the order written.
    "external id: 'a => 'a = \"%identity\"\nlet x = id(1)\nlet y = id(\"s\")\ntype t = int\nlet f = a => id(a)",
    "external x: int = \"%n\"\nlet x = 1\nexternal y: int => int = \"%a\"\nexternal y: int => string = \"%b\"",
    "let x = 1\nexternal x: int => int = \"%a\"\ntype t = A",
    "external delete: int = \"%n\"\nlet \\\"$$delete\" = 1",
    "@deprecated external f: int => int = \"%a\"\nlet x = f(1)",
    "@foo @react.component external make: (~x: int) => int = \"%c\"",
    // A type that names itself (CHECKER_REWRITE 10.12, A6).
    "type p<'a> = int\ntype t = (p<'b> as 'b)",
    "type p<'a> = int\ntype t<'c> = ((p<('b, 'c)> as 'b), 'c)\ntype r = {f: (p<'b> as 'b)}",
    // Exceptions among types and values, rebound, and named like a constructor.
    "type t = A(int)\nexception A(t, array<string>)\n@foo exception B\nlet x = 1\n@deprecated exception C(int)",
    "exception E(int)\nexception F = E\nexception G = Failure\nexception H = Not_found\nlet f = x => F(x)",
    "exception A(int)\ntype t = A\nlet x: t = A",
];

#[test]
fn written_programs_publish_todays_text() {
    let registry = ModuleRegistry::new();
    let mut side = NewSide::new();
    let mut compared = 0;
    for text in PROGRAMS {
        match (published(&mut side, text), todays_answer(&registry, text)) {
            (Ok(new), Ok(old)) => {
                assert_same_text(text, &old, &new);
                compared += 1;
            }
            (Ok(_), Err(error)) => panic!("{text}: {error}"),
            (Err(Stop::Error), Ok(_)) => panic!("{text}: refused"),
            (Err(stop), _) => println!("{text}: {stop:?}"),
        }
    }
    println!("{compared} of {} programs compared", PROGRAMS.len());
    assert!(compared >= PROGRAMS.len() - 2, "{compared}");
}

/// The use of a deprecated value declines wherever the value is from, and so
/// does a value of a deprecated module: the warning is not reported yet. The
/// declaration alone, and the values beside it, are published.
#[test]
fn a_use_of_a_deprecated_value_declines() {
    let library = Library::new(&[(
        "Old",
        "@deprecated(\"d\") let v = 1\n@deprecated external e: int => int = \"%a\"\nlet w = 1\n\
         @deprecated(\"m\")\nmodule Dm = {\n  let u = 1\n}",
    )]);
    let opens = ["Old".to_string()];
    let mut side = library.worker();
    for text in [
        "let a = Old.v",
        "let a = v",
        "let a = Old.e(1)",
        "let a = Old.Dm.u",
        "let a = Dm.u",
        "let f = x => (x, Old.v)",
        "@deprecated external own: int => int = \"%a\"\nlet a = own(1)",
    ] {
        let new = published_opening(&mut side, &opens, text);
        let warned = Stop::Declined(Declined::WarningAttribute);
        assert_eq!(new.err(), Some(warned), "{text}");
    }
    for text in [
        "let a = Old.w",
        "let a = w",
        "@deprecated external own: int => int = \"%a\"\nlet a = w",
    ] {
        let new = published_opening(&mut side, &opens, text).expect(text);
        let old = todays_answer_opened(&library.registry, &opens, text).expect(text);
        assert_same_text(text, &old, &new);
    }
}

/// A second unit reads a published unit: every type is named, expanded and
/// compared, by a worker that has the new segment, one that has today's, and
/// today's checker.
#[test]
fn a_published_unit_is_read_as_todays() {
    let mut side = NewSide::new();
    let mut read = 0;
    let classes: [&dyn Fn(u64) -> Group; 3] = [
        &generate_abbreviations,
        &generate_records,
        &generate_mutual_variants,
    ];
    for make in classes {
        for seed in 0..250 {
            let group = make(seed);
            let text = source(&group);
            let Ok(segment) = published(&mut side, &text) else {
                continue;
            };
            let library = Library::new(&[("Dep", &text)]);
            let mut old = library.worker();
            let mut new = NewSide::new();
            new.units.list = vec![("Dep".to_string(), Arc::new(segment))];
            let mut reader = String::from("type use<'a, 'b> = {");
            for (at, decl) in group.0.iter().enumerate() {
                let arguments = ["", "<'a>", "<'a, array<'b>>"][usize::from(decl.arity)];
                reader += &format!("f{at}: Dep.t{at}{arguments}, ");
            }
            reader += "f: 'a, g: 'b}";
            let answers = [old.judge(&reader), new.judge(&reader)];
            assert_eq!(answers[0], answers[1], "{text}\n{reader}");
            if let Verdict::Accepted(_) = answers[0] {
                let today = todays_answer(&library.registry, &reader).expect("accepted");
                let again = published(&mut new, &reader).expect("accepted");
                assert_same_text(&reader, &today, &again);
                read += 1;
            }
        }
    }
    println!("{read} units read");
    assert!(read >= 200, "{read}");
}

/// The exceptions of a published unit are built, matched, rebound and refused in
/// another as today's are.
#[test]
fn published_exceptions_are_read_as_todays() {
    let text = "type r = {x: int}\nexception E(r)\nexception F = E\nexception N";
    let segment = published(&mut NewSide::new(), text).unwrap();
    let library = Library::new(&[("Dep", text)]);
    let mut new = NewSide::new();
    new.units.list = vec![("Dep".to_string(), Arc::new(segment))];
    for (reader, accepted) in [
        ("let a = [Dep.E({x: 1}), Dep.F({x: 2}), Dep.N]", true),
        ("let f = g => try g() catch { | Dep.E(r) => r.x | Dep.N => 0 }", true),
        ("exception E = Dep.E\nlet a = E({x: 1})", true),
        ("let a = Dep.N(1)", false),
        ("let a = Dep.E(1)", false),
        ("let a = Dep.G", false),
    ] {
        let old = todays_answer(&library.registry, reader);
        assert_eq!(old.is_ok(), accepted, "{reader}");
        new.worker.w.assume_total = true;
        match published(&mut new, reader) {
            Ok(segment) => assert_same_text(reader, &old.expect("accepted"), &segment),
            Err(stop) => assert_eq!((stop, accepted), (Stop::Error, false), "{reader}"),
        }
    }
}

/// Publishing leaves the worker as it was, and a unit published after a
/// thousand others is the unit published alone.
#[test]
fn a_thousand_publications_leave_one_worker_as_it_was() {
    let library = Library::new(&LIBRARY);
    let text = "type t = {f: Mid.B.Sub.Deep.d<int>, g: Top.M.B.pair<int, Far.N.D.up<string>>}\n\
                type u = A(t) | B(array<Base.Sub.t>)";
    let mut alone = library.worker();
    let alone = canonical_signature(&published(&mut alone, text).unwrap());
    let mut side = library.worker();
    for seed in 0..1_000 {
        let _ = published(&mut side, &source(&generate_named(seed)));
    }
    let again = canonical_signature(&published(&mut side, text).unwrap());
    assert_eq!(alone, again);
}

/// Steps of [`super::unit::Checked::publish`] alone.
fn publish_steps(library: Option<&Library>, text: String) -> u64 {
    let thread = std::thread::Builder::new().stack_size(1 << 30);
    let segments = library.map(|library| library.segments.clone());
    let body = move || {
        let (arena, structure) = parsed(&text);
        let unit: Unit<'_> = unit_of(&arena, &structure);
        let mut units = Published {
            list: segments.unwrap_or_default(),
            asked: 0,
        };
        let mut worker = Worker::new();
        let mut checked = worker.check_unit(&unit, &mut units).expect("accepted");
        steps::scope(|| drop(checked.publish(&unit, None)))
    };
    thread.spawn(body).unwrap().join().unwrap()
}

fn linear(shape: &str, per_element: u64, steps_at: impl Fn(usize) -> u64) {
    let (small, large) = (steps_at(1_000), steps_at(10_000));
    println!("{shape}: {small} steps at 1,000, {large} at 10,000");
    assert!(
        small >= 1_000 && large <= 11 * small,
        "{shape}: {small}, {large}"
    );
    assert!(large <= per_element * 10_000 + 400, "{shape}: {large}");
}

fn lines(n: usize, line: impl Fn(usize) -> String) -> String {
    (0..n).map(line).collect()
}

#[test]
fn a_publication_is_linear() {
    let own = |shape: &str, per_element, make: &dyn Fn(usize) -> String| {
        linear(shape, per_element, |n| publish_steps(None, make(n)));
    };
    own("declarations", 16, &|n| {
        lines(n, |at| format!("type t{at} = int\n"))
    });
    own("one group", 16, &|n| {
        "type rec z = int\n".to_string() + &lines(n, |at| format!("and t{at} = array<z>\n"))
    });
    own("fields", 16, &|n| {
        format!("type t = {{{}}}", lines(n, |at| format!("f{at}: int, ")))
    });
    own("constructors", 16, &|n| {
        "type t = ".to_string() + &lines(n, |at| format!("| A{at}(int)"))
    });
    own("externals", 24, &|n| {
        lines(n, |at| format!("external f{at}: int => int = \"%f\"\n"))
    });
    own("values", 16, &|n| lines(n, |at| format!("let v{at} = 1\n")));
    own("values of one name", 16, &|n| {
        lines(n, |_| "let x = 1\n".to_string())
    });
    own("exceptions", 24, &|n| {
        lines(n, |at| format!("exception E{at}(int)\n"))
    });
    own("attributes", 4, &|n| {
        lines(n, |_| "@foo ".to_string()) + "type t = int"
    });
    own("depth", 16, &|n| {
        format!("type t = {}int{}", "array<".repeat(n), ">".repeat(n))
    });
}

/// The types of another unit cost what names them, and the first time what the
/// other unit declares.
#[test]
fn types_of_other_units_are_linear() {
    linear("types of another unit", 24, |n| {
        let types = lines(n, |at| format!("type t{at}\n"));
        let library = Library::new(&[("Wide", &types)]);
        let uses = lines(n, |at| format!("f{at}: Wide.t{at}, "));
        publish_steps(Some(&library), format!("type t = {{{uses}}}"))
    });
    linear("one type of another unit", 16, |n| {
        let library = Library::new(&[("One", "module M = {\n  type t\n}\n")]);
        let uses = lines(n, |at| format!("f{at}: One.M.t, "));
        publish_steps(Some(&library), format!("type t = {{{uses}}}"))
    });
}
