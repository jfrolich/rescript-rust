//! Tests of slice R5a-9 (CHECKER_REWRITE 10.23): what a unit publishes is, as
//! text, what today's checker publishes of it, whole: the printed signature,
//! attributes and layouts, which type a name stands for, the export tables and the
//! places (`exact_signature`). A second unit then reads it as it reads today's.

use super::canonical::exact_signature;
use super::decl::PREDEFINED;
use super::decl_oracle::{
    Group, Library, NewSide, Published, Rng, Verdict, generate, generate_abbreviations,
    generate_mutual, generate_mutual_variants, generate_optional, generate_records, generate_ring,
    generate_signs, generate_variants, generate_wild, opening, parsed, source, todays_exact,
    unit_of,
};
use super::expand::MEMO_PRIVATE;
use super::graph::CONSTR;
use super::r5a2b_tests::{LIBRARY, generate_named, text_at};
use super::scope::WarningKind;
use super::segment::{ExportKind, RowFieldRow, Segment};
use super::unit::{Opens, Unit, Worker};
use super::walk_oracle::{self, Around};
use super::{Stop, member_oracle, steps};
use crate::binary_ast::ppx::is_builtin_rank0_type_name;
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
    checked.publish(&unit, None).map_err(Stop::Declined)
}

/// The first line in which two texts differ, for a message.
fn first_line<'a>(old: &'a str, new: &'a str) -> (&'a str, &'a str) {
    let mut lines = old.lines().zip(new.lines());
    lines
        .find(|(old, new)| old != new)
        .unwrap_or(("<the other is longer>", ""))
}

fn assert_same_text(text: &str, old: &str, new: &Segment) {
    for node in new.template_nodes.iter().chain(&new.nodes) {
        let private = node.tag() == CONSTR && node.head & MEMO_PRIVATE != 0;
        assert!(!private, "{text}\na bit of the worker's memo is published");
    }
    let new = exact_signature(new);
    let (before, after) = first_line(old, &new);
    assert!(old == new, "{text}\ntoday: {before}\nnew:   {after}");
}

/// What today's checker publishes for `text`, as [`exact_signature`].
fn todays_answer(registry: &ModuleRegistry, text: &str) -> Result<String, String> {
    todays_exact(registry, &opening(&[]), text)
}

/// How many of `seeds` both accept; every one of them has one text, and
/// today's checker refuses none that the new one accepts.
fn agreed(
    registry: &ModuleRegistry,
    side: &mut NewSide,
    seeds: std::ops::Range<u64>,
    make: &dyn Fn(u64) -> Group,
) -> u32 {
    let mut agreed = 0;
    for seed in seeds {
        let group = make(seed);
        let text = source(&group);
        let Ok(new) = published(side, &text) else {
            continue;
        };
        let old = match todays_answer(registry, &text) {
            Ok(old) => old,
            Err(error) => panic!("seed {seed}: {text}\n{error}"),
        };
        assert_same_text(&text, &old, &new);
        agreed += 1;
    }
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
        for seed in 0..8_000 {
            let text = walk_oracle::source(&walk_oracle::generate(seed, around));
            let Ok(new) = published_opening(&mut side, &opens, &text) else {
                continue;
            };
            let old = todays_exact(&library.registry, &opening(&opens), &text)
                .unwrap_or_else(|error| panic!("seed {seed}: {text}\n{error}"));
            assert_same_text(&text, &old, &new);
            agreed += 1;
        }
        println!("values, {around:?}: {agreed} of 8000 published");
        assert!(agreed >= 700, "{around:?}: {agreed}");
    }
}

/// Units with records, constructors, patterns and `switch`, over a library.
#[test]
fn generated_members_publish_todays_text() {
    let library = member_oracle::whole_library();
    let mut side = library.worker();
    // What a match lacks is a warning, and no part of what is published.
    let mut agreed = 0;
    for seed in 0..3_000 {
        let case = member_oracle::generate(seed);
        let text = case.items.text();
        let opens = case.opens();
        let Ok(new) = published_opening(&mut side, &opens, &text) else {
            continue;
        };
        let old = todays_exact(&library.registry, &opening(&opens), &text)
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
    // One writer makes both, so the numbers are said here too: a type-directed
    // lookup needs every member of a name.
    let named = |name: &str, kind: ExportKind| {
        let exports = exports(&new);
        exports
            .iter()
            .filter(|(n, k, _)| n == name && *k == kind)
            .count()
    };
    assert_eq!(named("P", ExportKind::Constructor), 4);
    assert_eq!(named("x", ExportKind::Label), 2);
    assert_eq!(named("x", ExportKind::Value), 1);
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

/// Types with labels, written in one unit and passed on by a second.
const LABELLED: [(&str, &str); 2] = [
    (
        "Dep",
        "type f<'a> = (~a: 'a, ~b: int=?) => 'a\n\
         type rec h<'a> = {k: (~a: 'a, ~b: int=?, int) => 'a, mutable m: f<'a>, p: 'c. (~x: 'c) => 'c}\n\
         type v = V((~a: int) => int) | W\n\
         external two: (~a: int, ~b: int) => int = \"two\"\n\
         external opt: (~a: int=?, ~b: int=?, int) => int = \"opt\"\n\
         external poly: (~a: 'a, ~f: ('a, ~k: 'b) => 'b, 'c) => ('a, 'c) = \"poly\"\n\
         external made: h<int> = \"%made\"\nmodule In = {\n  external in_: f<v> = \"%in\"\n}",
    ),
    (
        "Via",
        "module M = Dep\ntype g = Dep.f<string>\ntype h2<'a> = Dep.h<array<'a>>\n\
         let two = Dep.two\nlet poly = Dep.poly\nlet pair = x => (x, Dep.opt)\n\
         external made: h2<g> = \"%made\"",
    ),
];

fn labelled_type(rng: &mut Rng, depth: u32) -> String {
    let inner = |rng: &mut Rng| labelled_type(rng, depth + 1);
    match rng.below(if depth < 2 { 10 } else { 4 }) {
        0 => "int".into(),
        1 => "Dep.v".into(),
        2 => "Via.g".into(),
        3 => "Dep.f<int>".into(),
        4 => format!("Dep.f<{}>", inner(rng)),
        5 => format!("Dep.h<{}>", inner(rng)),
        6 => format!("Via.h2<{}>", inner(rng)),
        7 => format!("array<Via.M.f<{}>>", inner(rng)),
        8 => format!(
            "(~q: {}, ~r: {}=?) => {}",
            inner(rng),
            inner(rng),
            inner(rng)
        ),
        _ => format!("(({}, ~s: {}) => int)", inner(rng), inner(rng)),
    }
}

fn labelled_value(rng: &mut Rng, depth: u32) -> String {
    let inner = |rng: &mut Rng| labelled_value(rng, depth + 1);
    match rng.below(if depth < 2 { 24 } else { 11 }) {
        0 => "Dep.two".into(),
        1 => "Dep.opt".into(),
        2 => "Dep.poly".into(),
        3 => "Via.two".into(),
        4 => "Via.poly".into(),
        5 => "Via.M.opt".into(),
        6 => "Dep.In.in_".into(),
        7 => "Dep.made.k".into(),
        8 => "Via.made.m".into(),
        9 => "Dep.made.p".into(),
        10 => "Dep.W".into(),
        11 => format!("[{}]", inner(rng)),
        12 => format!("({}, {})", inner(rng), inner(rng)),
        13 => format!("(x => (x, {}))", inner(rng)),
        14 => format!("{{let y = {}; y}}", inner(rng)),
        15 => format!("((x: {}) => x)", labelled_type(rng, 1)),
        16 => format!("((x: Dep.h<{}>) => x.k)", labelled_type(rng, 1)),
        17 => format!("((x: Via.h2<{}>) => (x.m, x.p))", labelled_type(rng, 1)),
        18 => "(x => switch x { | Dep.V(f) => f | Dep.W => (~a) => a })".into(),
        19 => "Dep.two(~b=1, ...)".into(),
        20 => "Dep.opt(~a=1, ...)".into(),
        21 => "Dep.poly(~a=1, ...)".into(),
        22 => format!("Via.pair({})", inner(rng)),
        _ => format!("((~l, ~o=?) => (l, o, {}))", inner(rng)),
    }
}

/// A type of another unit brings its labels, whose places are in another source:
/// values, externals, fields and constructors of such types are published, and
/// the publication can be read by today's checker.
#[test]
fn labels_of_other_units_publish_todays_text() {
    let library = Library::new(&LABELLED);
    let mut side = library.worker();
    let mut compare = |text: &str| {
        let new = published(&mut side, text);
        let old = todays_answer(&library.registry, text);
        match (new, old) {
            (Ok(new), Ok(old)) => {
                assert_same_text(text, &old, &new);
                let _ = super::bridge::to_old::to_old(&new);
                true
            }
            (Err(Stop::Error), Err(_)) | (Err(Stop::Declined(_)), _) => false,
            (new, old) => panic!("{text}\nnew: {:?}\ntoday: {old:?}", new.err()),
        }
    };
    for text in [
        "let g = Dep.two",
        "let g = (x: Dep.h<int>) => x.k",
        "let g = Dep.two(~b=1, ...)",
        "let g = (x: Dep.f<int>) => x",
        "external e: Via.g => Dep.f<int> = \"%e\"",
        "type r = {a: Dep.f<int>, b?: (~z: Via.g) => int}\ntype c = C(Dep.f<r>)",
    ] {
        assert!(compare(text), "{text}");
    }
    let mut agreed = 0;
    for seed in 0..3_000 {
        let mut rng = Rng(seed);
        let mut text = String::new();
        for at in 0..1 + rng.below(3) {
            text += &match rng.below(6) {
                0 => format!(
                    "external e{at}: int => {} = \"%e\"\n",
                    labelled_type(&mut rng, 0)
                ),
                1 => format!("type t{at} = {}\n", labelled_type(&mut rng, 0)),
                2 => {
                    let (a, b) = (labelled_type(&mut rng, 0), labelled_type(&mut rng, 0));
                    format!("type r{at} = {{a{at}: {a}, b{at}?: {b}}}\n")
                }
                _ => format!("let v{at} = {}\n", labelled_value(&mut rng, 0)),
            };
        }
        agreed += u32::from(compare(&text));
    }
    println!("labels: {agreed} of 3000 published");
    assert!(agreed >= 1_000, "{agreed}");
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
    // The rows and objects of an exception keep the order of the annotation, as a
    // declaration's do.
    "exception E([#zebra | #a(int)], {\"z\": int, \"a\": string})\nexception F = E\nlet x = E(#a(1), {\"z\": 1, \"a\": \"\"})",
    // Rows and objects: a declaration keeps the order of its annotation, a value
    // has names in order (R6b).
    "type t = [#zebra | #a(int) | #\"b c\"(int, string) | #\"1\"]\nexternal v: [#zebra | #a(int) | #m] = \"%v\"",
    "type o = {\"zebra\": int, \"a\": string, @set \"m\": float}\nexternal v: {\"z\": int, @set \"a\": o} = \"%v\"",
    "type b = [< #a | #b(int) | #c > #a #b #c]\ntype rec t = {\"x\": t, \"y\": [#n(t)]}",
    "type s = [#a | #b(int)]\ntype t = [s | #c]\ntype o = {\"a\": int}\ntype p = {...o, \"c\": s}",
    "type t = {\"f\": 'a. 'a => 'a, \"g\": 'a. ([> #a] as 'a) => int}",
    "external f: ([< #b | #a(int) > #b] as 'a) => 'a = \"%f\"\nexternal g: ({..\"x\": int} as 'a) => 'a = \"%g\"",
    "type p = private [> #b | #a(int)]\ntype q<'a> = private {..\"x\": 'a}\ntype u = (p, q<int>)",
    "type rec p = private [> #a(q)] and q = {f: p}\ntype after = q",
    "let a = #b(1)\nlet o = {\"z\": 1, \"a\": #x}\nlet f = x => (x[\"b\"], x[\"a\"])\nlet g = c => c ? #z : #a(1)",
    "type t = [#a | #b]\nlet f = (x: t) => (x :> [#a | #b | #c])\nlet g = x => (x :> t)",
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

/// The type of a value is published as `Ctype.normalize_type`
/// (compiler/ml/ctype.ml:4318-4377) leaves it: its tags by name, and of the types a
/// tag that may be absent has each one once. The canonical text puts both in order
/// itself, so that it does not tell.
#[test]
fn the_tags_of_a_value_are_published_in_order() {
    let mut side = NewSide::new();
    for (text, conjuncts) in [
        ("let f = x => switch x { | #zebra => 1 | #b => 2 | #a(_) => 3 | #mm => 4 | #k => 5 | #y => 6 }", 1),
        ("let f = (x: [< #a('a) & ('b) | #b], y: 'a, z: 'b) => {let _: int = y; let _: int = z; x}", 1),
        ("let f = (x: [< #a('a) & ('b) | #b], y: 'a, z: 'b) => {let _: int = y; let _: string = z; x}", 2),
    ] {
        let segment = published(&mut side, text).unwrap_or_else(|stop| panic!("{text}: {stop:?}"));
        assert!(!segment.signature.variants.is_empty(), "{text}");
        for row in &segment.signature.variants {
            let fields = row.fields.start as usize..(row.fields.start + row.fields.len) as usize;
            let fields = &segment.signature.row_fields[fields];
            let name = |field: &RowFieldRow| {
                let range = segment.signature.strings[field.name as usize];
                &segment.signature.bytes[range.start as usize..(range.start + range.len) as usize]
            };
            assert!(fields.is_sorted_by(|left, right| name(left) < name(right)), "{text}");
            let most = fields.iter().map(|field| field.types.len).max();
            assert_eq!(most, Some(conjuncts), "{text}");
        }
    }
}

/// The use of a deprecated value, type or module is a warning, and changes nothing
/// that is published, wherever the item is from.
#[test]
fn a_use_of_a_deprecated_item_publishes_todays_text() {
    let library = Library::new(&[(
        "Old",
        "@deprecated(\"d\") let v = 1\n@deprecated external e: int => int = \"%a\"\nlet w = 1\n\
         @deprecated(\"m\")\nmodule Dm = {\n  let u = 1\n  type t = int\n}\n@deprecated type d = int\ntype via = d",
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
        "type a = Old.d",
        "type a = array<d>",
        "type a = {x: Old.Dm.t}",
        "external f: Old.d => int = \"%a\"",
        "let f = (x: Old.d) => x",
        "@deprecated external own: int => int = \"%a\"\nlet a = own(1)",
        "let a = Old.w",
        "let a = w",
        "type a = Old.via",
        "@deprecated external own: int => int = \"%a\"\nlet a = w",
    ] {
        let new = published_opening(&mut side, &opens, text).expect(text);
        let old = todays_exact(&library.registry, &opening(&opens), text).expect(text);
        assert_same_text(text, &old, &new);
    }
}

/// A `let` that is `@deprecated` says nothing in its own unit and warns in every
/// other (compiler/ml/typemod.ml:1444-1469), each variable of its pattern.
#[test]
fn a_deprecated_let_is_published_for_every_variable() {
    let text = "@deprecated(\"no\") let x = 1\n@foo let o = x\n\
                @bar @deprecated(\"both\") @deprecated let (p, q) = (1, 2)\nlet r = (p, 3)\n\
                @deprecated(\"early\") let x2 = 1\nlet x2 = 2\n\
                let (s, t) = {@deprecated let inner = 1; (inner, inner)}\n\
                @deprecated(\"rec\") let rec f = x => g(x)\nand g = y => y";
    let mut side = NewSide::new();
    let segment = published(&mut side, text).expect("checked");
    let today = todays_answer(&ModuleRegistry::new(), text).expect("accepted");
    assert_same_text(text, &today, &segment);
    let mut reader = NewSide::new();
    reader.units.list = vec![("Old".to_string(), Arc::new(segment))];
    let use_all = "let a = (Old.x, Old.o, Old.p, Old.q, Old.r, Old.x2, Old.s, Old.t, Old.f, Old.g)";
    let (arena, structure) = parsed(use_all);
    let NewSide { worker, units, .. } = &mut reader;
    worker
        .walk(&unit_of(&arena, &structure), units)
        .expect("accepted");
    let warned = worker.scopes.warnings.iter().map(|warning| {
        assert_eq!(warning.kind, WarningKind::Deprecated);
        text_at(&arena, use_all, warning.loc)
    });
    assert_eq!(
        warned.collect::<Vec<_>>(),
        ["Old.x", "Old.p", "Old.q", "Old.f"]
    );
}

/// The runtime package is compiled with `-no-keep-locs`
/// (compiler/ml/subst.ml:57-67): what it publishes is the same in every checkout.
#[test]
fn a_unit_without_locations_names_no_file() {
    let text = "@foo type t = {x: int}\ntype u = @bar A | B(t)\n@deprecated(\"no\") let v = 1";
    let (arena, structure) = parsed(text);
    let unit = Unit {
        keep_locations: false,
        ..unit_of(&arena, &structure)
    };
    let NewSide { worker, units, .. } = &mut NewSide::new();
    let segment = worker
        .check_unit(&unit, units)
        .map(|mut checked| checked.publish(&unit, None).expect("published"));
    let segment = segment.expect("checked");
    let options = crate::driver::CompilerOptions {
        keep_locs: false,
        ..opening(&[])
    };
    let today = todays_exact(&ModuleRegistry::new(), &options, text).expect("accepted");
    assert_same_text(text, &today, &segment);
    assert!(!today.contains("Case.res"), "{today}");
}

/// Two units of today's that differ in one thing the canonical text does not
/// have, or that a text without `@` and digits would not show, differ.
#[test]
fn the_exact_text_tells_what_a_reader_reads() {
    let registry = ModuleRegistry::new();
    for (one, other) in [
        ("@foo(\"x@1\") type t = int", "@foo(\"x@2\") type t = int"),
        (
            "external f: int => int = \"%x@1\"",
            "external f: int => int = \"%x@2\"",
        ),
        ("type t = A | B", "type t = A |  B"),
    ] {
        let exact = |text| todays_answer(&registry, text).expect(text);
        assert_ne!(exact(one), exact(other), "{one}");
    }
    let own = "type array<'a> = Own('a)\ntype u = array<int>";
    let own = todays_answer(&registry, own).expect("accepted");
    let predefined = todays_answer(&registry, "type u = array<int>").expect("accepted");
    assert!(own.contains("^array") && !predefined.contains("^array"));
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
        (
            "let f = g => try g() catch { | Dep.E(r) => r.x | Dep.N => 0 }",
            true,
        ),
        ("exception E = Dep.E\nlet a = E({x: 1})", true),
        ("let a = Dep.N(1)", false),
        ("let a = Dep.E(1)", false),
        ("let a = Dep.G", false),
    ] {
        let old = todays_answer(&library.registry, reader);
        assert_eq!(old.is_ok(), accepted, "{reader}");
        match published(&mut new, reader) {
            Ok(segment) => assert_same_text(reader, &old.expect("accepted"), &segment),
            Err(stop) => assert_eq!((stop, accepted), (Stop::Error, false), "{reader}"),
        }
    }
}

/// A type of the unit that has the name of a predefined one stays the unit's: in
/// its text, and for a second unit, where it is not the predefined one. The
/// frontend refuses a declaration of the other names (`is_builtin_rank0_type`,
/// compiler/frontend/bs_ast_invariant.ml:96).
#[test]
fn an_own_type_is_not_the_predefined_one_of_its_name() {
    let names = PREDEFINED.map(|declared| declared.name).into_iter();
    let names: Vec<_> = names
        .filter(|name| !is_builtin_rank0_type_name(name))
        .collect();
    assert!(
        ["array", "list", "dict"]
            .iter()
            .all(|name| names.contains(name))
    );
    for name in names {
        let text = format!(
            "type {name}<'a> = Own('a)\ntype u<'b> = {name}<'b>\ntype r<'b> = {{f: {name}<'b>}}\n\
             let f = (x: {name}<_>) => x"
        );
        let library = Library::new(&[("Dep", &text)]);
        let segment = published(&mut NewSide::new(), &text).expect(&text);
        let today = todays_answer(&ModuleRegistry::new(), &text).expect(&text);
        assert_same_text(&text, &today, &segment);

        let mut old = library.worker();
        let mut new = NewSide::new();
        new.units.list = vec![("Dep".to_string(), Arc::new(segment))];
        for (reader, accepted) in [
            (format!("let g = (x: Dep.u<'a>): Dep.{name}<'a> => x"), true),
            ("let g = (x: Dep.r<'a>): Dep.u<'a> => x.f".to_string(), true),
            (
                "let g = (x: 'a): Dep.u<'a> => Dep.f(Dep.Own(x))".to_string(),
                true,
            ),
            (
                "type t = Dep.u<string>\nlet g = (x: t): array<string> => x".to_string(),
                false,
            ),
            (
                "type t = Dep.u<string>\nlet g = (x: t): list<string> => x".to_string(),
                false,
            ),
            (
                "type t = Dep.u<string>\nlet g = (x: t): dict<string> => x".to_string(),
                false,
            ),
        ] {
            let answers = [old.judge(&reader), new.judge(&reader)];
            assert_eq!(answers[0], answers[1], "{text}\n{reader}");
            let is_accepted = matches!(answers[0], Verdict::Accepted(_));
            assert_eq!(is_accepted, accepted, "{text}\n{reader}");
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
    let alone = exact_signature(&published(&mut alone, text).unwrap());
    let mut side = library.worker();
    for seed in 0..1_000 {
        let _ = published(&mut side, &source(&generate_named(seed)));
    }
    let again = exact_signature(&published(&mut side, text).unwrap());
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
