//! Tests of the walk over expressions (CHECKER_REWRITE.md 10.22).

use super::decl_oracle::{Library, NewSide, Published, Verdict, parsed, unit_of};
use super::member_tests::place as place_of;
use super::name_table::Name;
use super::r5a2b_tests::text_at;
use super::scope::{ARMED_IGNORED, ARMED_MATCH, ARMED_OPEN, BinderKind, WarningKind};
use super::segment::Segment;
use super::unit::Worker;
use super::walk::ErrorKind;
use super::walk::rules::OPERATORS;
use super::walk_oracle::{
    Around, KINDS, LIBRARY, WAYS, Ways, generate, new_values, new_values_opening, old_values,
    old_values_in, shrink, source,
};
use super::{Declined, Stop, steps};
use crate::parse_arena::{ExprIdx, ParseArena, PatIdx};
use crate::parser::ast::{StructureItem, StructureItemDesc};
use std::sync::Arc;

fn library_of(around: Around) -> Library {
    match around {
        Around::Operators => Library::new(&[
            ("Pervasives", &pervasives()),
            ("Kinds", KINDS),
            (
                "Primitive_promise",
                "type promise<'a> = P('a)\nexternal unsafe_async: 'a => promise<'a> = \"%identity\"",
            ),
        ]),
        Around::Nothing | Around::Library | Around::Opened => Library::new(&LIBRARY),
    }
}

/// Seeds `seeds` alike by today's checker and by the new one, driven in every
/// way: how many both accept and both refuse.
fn agree(seeds: std::ops::Range<u64>, around: Around) -> (u32, u32) {
    let library = library_of(around);
    let opens = around.opens();
    let old = |text: &str| old_values_in(&library.registry, &opens, text);
    let new = |side: &mut NewSide, text: &str, ways| new_values_opening(side, &opens, text, ways);
    let mut side = library.worker();
    let (mut accepted, mut refused) = (0, 0);
    for seed in seeds {
        let unit = generate(seed, around);
        let text = source(&unit);
        let expected = old(&text);
        for ways in WAYS {
            if new(&mut side, &text, ways) == expected {
                continue;
            }
            let side = std::cell::RefCell::new(library.worker());
            let small = shrink(&unit, &|unit| {
                let text = source(unit);
                new(&mut side.borrow_mut(), &text, ways) != old(&text)
            });
            let text = source(&small);
            let found = new(&mut side.borrow_mut(), &text, ways);
            let expected = old(&text);
            panic!("seed {seed} {around:?} {ways:?}\n{text}\ntoday: {expected:?}\nnew: {found:?}");
        }
        match expected {
            Verdict::Accepted(_) => accepted += 1,
            Verdict::Rejected => refused += 1,
            Verdict::Declined(reason) => panic!("seed {seed}: {reason:?}"),
        }
    }
    println!("{around:?}: {accepted} accepted, {refused} refused");
    (accepted, refused)
}

#[test]
fn generated_units_agree() {
    let (accepted, refused) = agree(0..7_000, Around::Nothing);
    assert!(accepted >= 800 && refused >= 500, "{accepted} {refused}");
}

/// The same with values of other units: by a path, through an alias of a
/// module, and from an open.
#[test]
fn generated_units_over_a_library_agree() {
    for around in [Around::Library, Around::Opened] {
        let (accepted, refused) = agree(0..4_000, around);
        assert!(accepted >= 400 && refused >= 400, "{accepted} {refused}");
        // A tenth and more use a generic value that shares a part of its type.
        let names = ["near", "far", "hold", "fetch"];
        let units = (0..4_000).map(|seed| source(&generate(seed, around)));
        let sharing = units
            .filter(|text| names.iter().any(|name| text.contains(name)))
            .count();
        assert!(sharing >= 400, "{around:?}: {sharing}");
    }
}

/// The same with the operators over every type they take, its abbreviations, and
/// operands they do not take.
#[test]
fn generated_units_of_operators_agree() {
    let (accepted, refused) = agree(0..6_000, Around::Operators);
    assert!(accepted >= 600 && refused >= 400, "{accepted} {refused}");
}

/// Every operator with a left operand whose type only the right one says
/// (CHECKER_DEPARTURES.md, N-2), and the same with the type said before the
/// operator, where OCaml has no node to keep.
fn settled_by_the_right_operand() -> Vec<[String; 2]> {
    let mut units = Vec::new();
    for operator in [
        "+", "-", "*", "/", "%", "**", "<<", ">>", ">>>", "|||", "^^^", "&&&",
    ] {
        for says in ["num", "real", "text", "big", "far"].map(|kind| format!("Kinds.of_{kind}(x)"))
        {
            for end in [
                "1",
                "2.5",
                "\"s\"",
                "3n",
                "x",
                "Kinds.num",
                "Kinds.real",
                "Kinds.far",
                "Kinds.yes",
                "Kinds.same(x)",
                "k",
            ] {
                for (now, before) in [
                    (
                        format!("x {operator} {{let _ = {says}; {end}}}"),
                        format!("x {operator} {end}"),
                    ),
                    (
                        format!("x {operator} g({says}, {end})"),
                        format!("x {operator} g({says}, {end})"),
                    ),
                    (
                        format!("(x {operator} {{let _ = {says}; {end}}}) {operator} {end}"),
                        format!("(x {operator} {end}) {operator} {end}"),
                    ),
                ] {
                    units.push([
                        format!("let h = (x, k, g) => {now}"),
                        format!("let h = (x, k, g) => {{let _ = {says}; {before}}}"),
                    ]);
                }
            }
        }
    }
    units
}

/// A verdict with every shared type (`&1(int)`, then `@1`) written out.
fn unshared(verdict: Verdict) -> Verdict {
    fn write(
        text: &str,
        at: &mut usize,
        seen: &mut std::collections::HashMap<String, String>,
    ) -> String {
        let bytes = text.as_bytes();
        let number = |at: &mut usize| {
            let from = *at;
            while bytes.get(*at).is_some_and(u8::is_ascii_digit) {
                *at += 1;
            }
            text[from..*at].to_string()
        };
        let mut out = String::new();
        while let Some(&byte) = bytes.get(*at) {
            *at += 1;
            match byte {
                b'&' => {
                    let name = number(at);
                    *at += 1;
                    let inner = write(text, at, seen);
                    *at += 1;
                    out += &format!("({inner})");
                    seen.insert(name, inner);
                }
                b'@' => out += &format!("({})", seen[&number(at)]),
                b'(' => {
                    let inner = write(text, at, seen);
                    *at += 1;
                    out += &format!("({inner})");
                }
                b')' => {
                    *at -= 1;
                    break;
                }
                _ => out.push(char::from(byte)),
            }
        }
        out
    }
    match verdict {
        Verdict::Accepted(text) => Verdict::Accepted(write(&text, &mut 0, &mut Default::default())),
        other => other,
    }
}

/// The new checker's answer is the same whether the right operand or what stands
/// before says the type of the left one, and it is today's answer where that
/// stands before: all that N-2 changes.
#[test]
fn an_operand_settled_by_the_other_is_as_if_settled_before() {
    let library = library_of(Around::Operators);
    let opens = Around::Operators.opens();
    let mut side = library.worker();
    let (mut accepted, mut refused, mut departures) = (0, 0, 0);
    for [now, before] in settled_by_the_right_operand() {
        let found = unshared(new_values_opening(&mut side, &opens, &now, Ways::default()));
        let expected = unshared(old_values_in(&library.registry, &opens, &before));
        assert_eq!(found, expected, "{now}\n{before}");
        match found {
            Verdict::Accepted(_) => accepted += 1,
            _ => refused += 1,
        }
        departures += u32::from(unshared(old_values_in(&library.registry, &opens, &now)) != found);
    }
    println!("{accepted} accepted, {refused} refused, today's checker differs in {departures}");
    assert!(accepted >= 200 && refused >= 1_000, "{accepted} {refused}");
}

/// Paths written for a rule, with OCaml's verdict, over [`LIBRARY`].
#[test]
fn values_of_other_units_have_their_type() {
    let library = Library::new(&LIBRARY);
    let mut side = library.worker();
    for (text, accepted) in [
        // One value by its path, by an alias and by another: one type.
        ("let f = c => c ? Vals.shape : Via.V.shape", true),
        ("let f = c => c ? Vals.Sub.many(1) : Via.S.many(2)", true),
        ("let f = c => c ? Vals.put(1) : Via.put(1)", true),
        ("let f = c => c ? Via.many(1) : Vals.Sub.many(1)", false),
        // An abbreviation is what it stands for, in the unit that names it.
        ("let f = c => c ? 1 : Vals.num", true),
        ("let f = c => c ? \"\" : Via.V.Sub.text", true),
        ("let f = c => c ? \"\" : Vals.num", false),
        (
            "let a = Vals.first(Vals.both(1))\nlet f = c => c ? a : 1",
            true,
        ),
        // Each use is another instance, also after the template is made.
        (
            "let a = Vals.same(1)\nlet b = Vals.same(\"\")\nlet c = Vals.same('c')\nlet d = Vals.same(1.5)",
            true,
        ),
        // The part a later item of its unit gave is that type.
        ("let f = c => c ? Vals.later : Via.V.later", true),
        // A name of the unit is not one of another.
        ("let a = same", false),
        ("let a = Vals.missing", false),
        ("let a = Vals.t", false),
        ("let a = Vals.Missing.x", false),
        ("let a = Missing.x", false),
        ("let a = Case.x", false),
        ("let x = 1\nlet a = Case.x", false),
    ] {
        for ways in WAYS {
            let new = new_values(&mut side, text, ways);
            assert_eq!(new, old_values_in(&library.registry, &[], text), "{text}");
            assert_eq!(matches!(new, Verdict::Accepted(_)), accepted, "{text}");
        }
    }
}

/// What a path to no value is an error about, and where.
#[test]
fn a_path_to_no_value_says_which_module() {
    let library = Library::new(&LIBRARY);
    let mut side = library.worker();
    for (path, kind, component) in [
        ("missing", ErrorKind::UnboundValue, None),
        ("Vals.missing", ErrorKind::UnboundValue, None),
        ("Via.S.Deep.missing", ErrorKind::UnboundValue, None),
        ("Missing.x", ErrorKind::UnboundModule, Some(0)),
        ("Vals.Missing.x", ErrorKind::UnboundModule, Some(1)),
        ("Via.S.Missing.x", ErrorKind::UnboundModule, Some(2)),
    ] {
        let text = format!("let a = f => f({path})");
        let (arena, structure) = parsed(&text);
        let NewSide { worker, units, .. } = &mut side;
        let answer = worker.walk(&unit_of(&arena, &structure), units);
        assert_eq!(answer, Err(Stop::Error), "{path}");
        let error = worker.w.error.expect("an error of the walk");
        assert_eq!(error.kind, kind, "{path}");
        assert_eq!(text_at(&arena, &text, error.loc), path);
        match component {
            Some(component) => assert_eq!(error.a >> 8, component, "{path}"),
            None => assert_eq!(worker.scopes.names.text(Name(error.a)), "missing"),
        }
        worker.reset();
    }
}

/// A value whose type has a part that is not built declines with the part's
/// reason, and one that is not used does not matter.
#[test]
fn a_value_of_an_unbuilt_type_declines() {
    let library = Library::new(&[
        ("Row", "let o = {\"a\": 1}\nlet v = #a\nlet fine = 1"),
        (
            "Mod",
            "module type S = {\n  type t\n  let x: t\n}\nmodule A: S = {\n  type t = int\n  let x = 1\n}",
        ),
    ]);
    let mut side = library.worker();
    let answer = new_values(&mut side, "let a = Mod.A.x", Ways::default());
    assert_eq!(answer, Verdict::Declined(Declined::AbstractModule));
    for text in ["let a = Row.fine", "let a = Row.o", "let a = Row.v"] {
        let fine = new_values(&mut side, text, Ways::default());
        assert!(matches!(fine, Verdict::Accepted(_)), "{text}");
    }
}

/// A generic type of another unit that holds a type its unit shares, one of two:
/// each value has its own, wherever it stands among the values and in the type,
/// also when a third unit publishes it again. With the row of the shared type
/// counted from the first of its template, the type of one value was accepted for
/// another, and later ones left the table.
#[test]
fn a_shared_part_of_a_generic_value_is_its_own() {
    // The function, its type but for `x`'s, and its arguments: a part of a
    // tuple, a parameter, a result, below a record, below a variant.
    let shapes = [
        ("x => (x, ONE)", "(int, Weak.cell<Weak.opt<T>>)", "(1)"),
        (
            "(x, v) => {let _ = ONE.at = v; x}",
            "int",
            "(1, (Weak.Nil: Weak.opt<T>))",
        ),
        ("x => {let _ = x; ONE}", "Weak.cell<Weak.opt<T>>", "(1)"),
        ("x => (x, {it: ONE})", "(int, Weak.box<Weak.cell<Weak.opt<T>>>)", "(1)"),
        ("x => (x, One(ONE))", "(int, Weak.opt<Weak.cell<Weak.opt<T>>>)", "(1)"),
    ];
    let mut weak = String::from(
        "type cell<'a> = {mutable at: 'a}\ntype box<'a> = {it: 'a}\n\
         type opt<'a> = Nil | One('a)\nlet one = {at: Nil}\nlet two = {at: Nil}\n",
    );
    let mut again = String::from("open Weak\nlet own = {at: Nil}\n");
    let mut uses = Vec::new();
    for at in 0..20 {
        let (body, ty, call) = shapes[at / 2 % 5];
        let (cell, own) = [("one", "int"), ("two", "bool")][at % 2];
        weak += &format!("let f{at} = {}\n", body.replace("ONE", cell));
        again += &format!("let g{at} = f{at}\nlet h{at} = x => (own, x, f{at})\n");
        for given in ["int", "bool"] {
            for value in [format!("Weak.f{at}"), format!("Again.g{at}")] {
                let text = format!("let v: {ty} = {value}{call}");
                uses.push((text.replace('T', given), given == own));
            }
            let text = format!(
                "let v: (Weak.cell<Weak.opt<string>>, int, {ty}) = {{\n  \
                 let (own, x, f) = Again.h{at}(1)\n  (own, x, f{call})\n}}"
            );
            uses.push((text.replace('T', given), given == own));
        }
    }
    weak += "let a = one.at = One(1)\nlet b = two.at = One(true)";
    again += "let c = own.at = One(\"\")";
    let library = Library::new(&[("Weak", &weak), ("Again", &again)]);
    let mut side = library.worker();
    for (text, accepted) in uses {
        for ways in WAYS {
            let new = new_values(&mut side, &text, ways);
            assert_eq!(new, old_values_in(&library.registry, &[], &text), "{text}");
            assert_eq!(matches!(new, Verdict::Accepted(_)), accepted, "{text}");
        }
    }
}

/// The type a path names in another unit's types, read directly and through an alias
/// of the unit or of a module of it, in each order: read first one way it is not
/// spelled so the other way. Today's checker gives each signature.
#[test]
fn a_path_of_a_type_is_spelled_as_it_is_read() {
    let library = Library::new(&[
        (
            "Dep",
            "module M = {type t = A\ntype u<'a> = {f: 'a, g: t}\nlet one = A\nlet two = x => {f: x, g: A}}\n\
             module N = M\nlet a = (M.A, 1)\nlet b = x => [M.two(x)]\nlet c = N.one",
        ),
        ("Via", "module D = Dep\nmodule E = Dep.M\nlet d = Dep.a\nlet e = D.b(1)"),
    ]);
    let uses = [
        "Dep.a",
        "Dep.b(1)",
        "Dep.c",
        "Dep.M.two(1)",
        "Dep.N.two(1)",
        "Via.D.a",
        "Via.D.b(1)",
        "Via.D.M.one",
        "Via.E.two(1)",
        "Via.d",
        "Via.e",
    ];
    let mut side = library.worker();
    for first in uses {
        for second in uses {
            let text = format!("let a = {first}\nlet b = {second}\nlet c = {first}");
            for ways in WAYS {
                let new = new_values(&mut side, &text, ways);
                assert!(matches!(new, Verdict::Accepted(_)), "{text}: {new:?}");
                assert_eq!(new, old_values_in(&library.registry, &[], &text), "{text}");
            }
        }
    }
}

/// What a unit calls its labels, its members, its types and its modules is read
/// from the segment it has now: compiled again with the same names in other
/// places, on a worker that has read the unit before. Today's checker gives each
/// answer.
#[test]
fn a_unit_compiled_again_has_its_own_names() {
    let versions = [
        "type p = int\ntype q = string\ntype r = {f: p, g: q}\ntype v = A(p) | B(q)\n\
         let h = (~x: p, ~y: q) => {f: x, g: y}\nlet z = h(~x=1, ~y=\"\")",
        "type q = int\ntype p = string\ntype r = {g: q, f: p}\ntype v = B(q) | A(p)\n\
         let h = (~y: q, ~x: p) => {f: x, g: y}\nlet z = h(~x=\"\", ~y=1)",
        "type r = {k: string, g: int, f: string}\ntype v = C | B(int) | A(string)\n\
         let h = (~u: bool, ~y: int, ~x: string) => {let _ = u; {f: x, g: y, k: x}}\n\
         let z = h(~u=true, ~x=\"\", ~y=1)",
    ];
    let uses = [
        "let a = Dep.z.f\nlet b: int = a",
        "let a = Dep.z.f\nlet b: string = a",
        "let a: int = Dep.z.g",
        "let a = Dep.h(~x=1, ~y=\"\")",
        "let a = Dep.h(~y=1, ~x=\"\")",
        "let a = Dep.h(~u=true, ~y=1, ~x=\"\")",
        "let a = [Dep.A(1)]",
        "let a = [Dep.B(1)]",
        "let a = x => switch x { | Dep.A(y) => [y, \"\"] | Dep.B(_) => [] }",
        "let a: Dep.p = 1",
        "let a = z => z.Dep.k",
    ];
    let libraries: Vec<_> = versions
        .iter()
        .map(|text| Library::new(&[("Dep", text)]))
        .collect();
    let mut side = libraries[0].worker();
    let mut answers = Vec::new();
    for _ in 0..2 {
        for library in &libraries {
            side.units.list = library.segments.clone();
            for text in uses {
                for ways in WAYS {
                    let new = new_values(&mut side, text, ways);
                    assert_eq!(new, old_values_in(&library.registry, &[], text), "{text}");
                    answers.push(matches!(new, Verdict::Accepted(_)));
                }
            }
        }
    }
    // Each use is accepted for one version of the unit and refused for another.
    let rounds = 2 * libraries.len() * WAYS.len();
    for at in 0..uses.len() {
        let of_use = (0..rounds / WAYS.len())
            .map(|library| answers[(library * uses.len() + at) * WAYS.len()])
            .collect::<Vec<_>>();
        assert!(
            of_use.contains(&true) && of_use.contains(&false),
            "{}",
            uses[at]
        );
    }
}

/// The declarations of `Pervasives` whose calls have a rule of their own.
fn pervasives() -> String {
    let primitives = [
        "plus", "neg", "bitnot", "add", "sub", "mul", "div", "mod", "mod", "pow", "lsl", "asr",
        "lsr", "bitor", "bitxor", "bitand",
    ];
    let mut text = String::from(
        "external throw: exn => 'a = \"%raise\"\nexternal ignore: 'a => unit = \"%ignore\"\n\
         external not: bool => bool = \"%boolnot\"\n",
    );
    for (at, (name, primitive)) in OPERATORS.iter().zip(primitives).enumerate() {
        let ty = if at < 3 { "'a => 'a" } else { "('a, 'a) => 'a" };
        text.push_str(&format!("external \\\"{name}\": {ty} = \"%{primitive}\"\n"));
    }
    text
}

/// A call whose callee has a rule of its own goes by it: by its declared type
/// each of the first texts would be accepted, and OCaml refuses it. The same
/// value is an ordinary function as an argument, under a new name, through an
/// alias of its module, and so is another value of its name.
#[test]
fn a_callee_goes_by_its_rule() {
    let pervasives = pervasives();
    let library = Library::new(&[
        ("Pervasives", &pervasives),
        (
            "Other",
            "module P = Pervasives\nlet \\\"+\" = (a, _) => a\n\
             external plus: ('a, 'a) => 'a = \"%add\"\n\
             external fail: exn => 'a = \"%raise\"\nexternal drop: 'a => unit = \"%ignore\"\n\
             external same: 'a => 'a = \"%component_identity\"\n\
             external magic: 'a => 'b = \"%identity\"",
        ),
        (
            "Primitive_promise",
            "external unsafe_async: 'a => 'a = \"%identity\"",
        ),
    ]);
    let mut side = library.worker();
    let opens = ["Pervasives".to_string()];
    let answers = |side: &mut NewSide, text: &str| {
        let new = new_values_opening(side, &opens, text, Ways::default());
        (new, old_values_in(&library.registry, &opens, text))
    };
    let refused = (Verdict::Rejected, Verdict::Rejected);
    for (at, name) in OPERATORS.iter().enumerate() {
        let args = if at < 3 { "[1]" } else { "[1], [2]" };
        for path in [format!("\\\"{name}\""), format!("Pervasives.\\\"{name}\"")] {
            let text = format!("let a = {path}({args})");
            assert_eq!(answers(&mut side, &text), refused, "{text}");
        }
    }
    for text in [
        "let a = [1] + [2]",
        "let a = -[1]",
        "let a = {\\\"+\"}([1], [2])",
        "let a = \\\"+\"(~a=[1], [2])",
        "let a = \\\"+\"([1], [2], ...)",
        "let a = {{Pervasives.\\\"-\"}}([1], [2])",
    ] {
        assert_eq!(answers(&mut side, text), refused, "{text}");
    }
    for text in [
        "let a = (x, y) => x + y",
        "let a = x => ignore(x)",
        "let a = x => Other.drop(x)",
        "let a = e => throw(e)",
        "let a = e => Other.fail(e)",
        "let a = Other.same(x => x)",
        "let a = Other.P.\\\"+\"([1], [2])",
        "let a = Other.\\\"+\"([1], 2)",
        "let a = Other.plus([1], [2])",
        "let a = x => Other.magic(x)",
        "let a = not(true)",
        "let a = Primitive_promise.unsafe_async(1)",
        "let a = \\\"+\"(\\\"+\", ...)",
        "let a = \\\"+\"([1], ...)",
        "let a = (true ? \\\"+\" : \\\"-\")([1], [2])",
        "let a = {let f = \\\"+\"; f}([1], [2])",
        "let a = (switch true { | _ => \\\"+\" })([1], [2])",
        "let a = {let \\\"+\" = (x, y) => (x, y); [1] + 2}",
        "let \\\"+\" = (x, y) => (x, y)\nlet a = [1] + 2",
        "let a = \\\"+\"\nlet b = a([1], [2])",
        "let app = (f, x, y) => f(x, y)\nlet a = app(\\\"+\", [1], [2])",
    ] {
        let (new, old) = answers(&mut side, text);
        assert_eq!(new, old, "{text}");
        assert!(matches!(new, Verdict::Accepted(_)), "{text}");
    }
}

/// Texts over `Pervasives` and [`KINDS`], and what the worker found.
fn over_operators<T>(text: &str, read: impl Fn(&mut Worker, Result<(), Stop>) -> T) -> T {
    thread_local! {
        static LIBRARY: Library = library_of(Around::Operators);
    }
    LIBRARY.with(|library| {
        let mut side = library.worker();
        let (arena, structure) = parsed(text);
        let opens = Around::Operators.opens();
        let mut unit = unit_of(&arena, &structure);
        unit.opens.modules = &opens;
        let answer = side.worker.walk(&unit, &mut side.units);
        read(&mut side.worker, answer)
    })
}

/// The kind of the first error of a call by a rule, and the text of its place, as
/// OCaml has them.
#[test]
fn the_errors_of_a_rule_have_ocamls_place() {
    use ErrorKind::*;
    let before = "type t = A | B\ntype r = {a: int}\ntype m = {mutable b: int}\n";
    for (body, kind, place) in [
        ("1 + 2.0", ExprTypeClash, "2.0"),
        ("2.0 + 1", ExprTypeClash, "1"),
        ("'a' - \"b\"", ExprTypeClash, "\"b\""),
        ("\"a\" - 1", ExprTypeClash, "\"a\""),
        ("true + false", ExprTypeClash, "true"),
        ("2.0 << 1.0", ExprTypeClash, "2.0"),
        ("1n >>> 2n", ExprTypeClash, "1n"),
        ("Some(1) + None", ExprTypeClash, "Some(1)"),
        ("1 + {a: 1}", ExprTypeClash, "{a: 1}"),
        ("A + 1", ExprTypeClash, "A"),
        ("1 + (x => x)", ExprTypeClash, "x => x"),
        ("1 + (1, 2)", ExprTypeClash, "(1, 2)"),
        // Typed again with the type expected: the end of a block, a branch.
        ("1 + {let y = 2; \"s\"}", ExprTypeClash, "\"s\""),
        ("1 + {let y = 1; x => y}", ExprTypeClash, "x => y"),
        ("1 + (true ? \"a\" : \"b\")", ExprTypeClash, "\"a\""),
        ("(true ? \"a\" : \"b\") - 1", ExprTypeClash, "\"a\""),
        ("1.5 + {let y = 1; {y}}", ExprTypeClash, "y"),
        ("1 + (2 + {let _ = 1; \"a\"})", ExprTypeClash, "\"a\""),
        ("1.0 + (1 + (2 + 3))", ExprTypeClash, "1 + (2 + 3"),
        // An operand of `-x` is not.
        ("-{let y = 1; \"a\"}", ExprTypeClash, "let y = 1; \"a\""),
        ("-(true ? \"a\" : \"b\")", ExprTypeClash, "true ? \"a\" : \"b\""),
        ("(f, y) => {let _ = f(~a=?y, 1); let _ = 1 + f(1); 1.5 + f(2)}", ExprTypeClash, "f(2)"),
        ("(f, y) => {let _ = f(~a=1, 1); 1 + f(1, ...)}", ExprTypeClash, "f(1, ...)"),
        ("x => 1.5 + x.a", ExprTypeClash, "x.a"),
        ("x => 1.5 + (x.a = 2)", LabelNotMutable, "x.a = 2"),
        ("x => 1.5 + (x.b = 2)", ExprTypeClash, "x.b = 2"),
        ("(a, b, c, d) => a + b + c + d + 1.0", ExprTypeClash, "1.0"),
        ("1 + {let r = 2; r(1)}", ApplyNonFunction, "r"),
        ("Kinds.real + 1", ExprTypeClash, "1"),
        ("1 + Kinds.far", ExprTypeClash, "Kinds.far"),
        ("1 + ignore(1)", ExprTypeClash, "ignore(1)"),
        ("missing1 + missing2", UnboundValue, "missing1"),
        // The promise expected says what its argument is (2816).
        (
            "c => c ? Primitive_promise.unsafe_async(1) : Primitive_promise.unsafe_async({let x = \"\"; x})",
            ExprTypeClash,
            "x",
        ),
        // An annotation leaves the place of what is in it, but to an operand that is
        // typed again.
        ("-(\"\" : string)", ExprTypeClash, "\"\""),
        ("(1 : int) + (\"\" : string)", ExprTypeClash, "\"\" : string"),
        // The left operand is typed first, also when the right one decides.
        ("(1)(2) + (\"\")(2)", ApplyNonFunction, "1"),
    ] {
        let text = format!("{before}let h = {body}");
        over_operators(&text, |worker, answer| {
            assert_eq!(answer, Err(Stop::Error), "{body}");
            let error = worker.w.error.expect("a named error");
            let (arena, _) = parsed(&text);
            let found = text_at(&arena, &text, error.loc);
            assert_eq!((error.kind, found), (kind, place), "{body}");
        });
    }
}

/// What the operators give, over types bound before and after them.
#[test]
fn an_operator_gives_the_type_of_an_operand() {
    for (body, ty) in [
        ("1 + 2", "int"),
        ("'a' + 'b'", ""),
        ("1.5 * 2.5", "float"),
        ("\"a\" + \"b\"", "string"),
        ("1n >> 2n", "bigint"),
        ("Kinds.real + 1.0", "float"),
        ("1.0 + Kinds.far", "float"),
        ("-Kinds.big", "bigint"),
        ("\\\"+\"(1.0, 2.0, ...)", "float"),
        ("1.5 + (1.5 + (1.5 + 1.5))", "float"),
        // Bound while the right operand is typed: a departure (N-2).
        ("{let f = (g, x) => x + g(x * 2.0); f(y => y, 1.0)}", "float"),
        ("{let f = (g, x) => x + g(Kinds.of_far(x)); f(y => y, 1.0)}", "float"),
    ] {
        let text = format!("let h = {body}");
        over_operators(&text, |worker, answer| {
            if ty.is_empty() {
                return;
            }
            assert_eq!(answer, Ok(()), "{body}");
            let scheme = worker.w.schemes[worker.scopes.binders.payload[worker.w.exports[0].0 as usize] as usize];
            let ty_found = worker.c.g.repr(scheme.ty);
            let node = worker.c.g.nodes[ty_found.0 as usize];
            let index = super::decl::predefined_index(ty);
            assert_eq!((node.tag(), node.a), (super::graph::CONSTR, index), "{body}");
        });
    }
}

/// Today's checker: the type of a `char` is the node remembered from its last
/// expansion to `int` within the expression, at a level above the constant's in
/// `higher` and below it in `lower`. A debug build stopped at both.
#[test]
fn a_char_constant_can_stand_at_the_level_of_its_last_expansion() {
    let library = library_of(Around::Operators);
    let opens = Around::Operators.opens();
    for text in [
        "type num = int\nlet of_num = (x: num) => x\nlet higher = x => (x / {let _ = of_num(x); 'c'}) / 'c'",
        "let id = x => x\nlet lower = x => id((_ => 'c')('f' + id(x)))",
    ] {
        let answer = old_values_in(&library.registry, &opens, text);
        assert!(matches!(answer, Verdict::Accepted(_)), "{text}: {answer:?}");
    }
}

/// The type in the row of an operator is lowered to the level the call stands at
/// (compiler/ml/typecore.ml:2842), as that of any callee: nothing else reads it.
#[test]
fn the_type_of_an_operator_is_lowered() {
    let text = "let p = Kinds.less(1, 1)\nlet q = 1 + 1\nlet r = -q";
    over_operators(text, |worker, answer| {
        assert_eq!(answer, Ok(()));
        let (arena, _) = parsed(text);
        let mut levels = Vec::new();
        for at in 0..arena.expression_count() as u32 {
            let node = arena.get_expanded_expr(crate::parse_arena::ExprIdx(at));
            if let crate::parser::ast::ExpressionDesc::Pexp_apply(apply) = &node.pexp_desc {
                let ty = worker.c.g.repr(worker.w.rows.expr(apply.funct).ty);
                levels.push(worker.c.g.nodes[ty.0 as usize].level);
            }
        }
        assert_eq!(levels.len(), 3);
        assert!(levels.iter().all(|&level| level == levels[0]), "{levels:?}");
    });
}

/// Warning 5 (compiler/ml/typecore.ml:2277, 4494-4507), and what an operand warns
/// of, once.
#[test]
fn a_rule_warns() {
    use WarningKind::*;
    for (body, warnings) in [
        ("x => {let _ = ignore(x); x(1)}", vec![PartialApplication]),
        ("x => {let _ = 1 + {let _ = ignore(x); 1}; x(1)}", vec![PartialApplication]),
        ("x => {let _ = Kinds.drop({x}); x(1)}", vec![PartialApplication]),
        ("x => {let _ = ignore(x); x + 1}", vec![]),
        ("x => ignore(x)", vec![]),
        ("ignore(x => x)", vec![]),
        ("ignore(x => x, ...)", vec![PartialApplication]),
        ("x => ignore(x, ...)", vec![]),
        // With a second parameter it is no `ignore` (2493).
        ("x => {let _ = Kinds.drop_too(x); x(1)}", vec![]),
        ("Kinds.drop_both(x => x, ...)", vec![]),
    ] {
        over_operators(&format!("let h = {body}"), |worker, answer| {
            assert_eq!(answer, Ok(()), "{body}");
            let found: Vec<_> = worker.scopes.warnings.iter().map(|row| row.kind).collect();
            assert_eq!(found, warnings, "{body}");
        });
    }
}

/// The value of a polymorphic field that is not typed again reports again what it
/// armed (`Repeats`), an argument of `ignore` too: twice two attempts at `f`.
#[test]
fn an_ignored_argument_is_armed_again() {
    let text = "type t<'a> = list<'b> constraint 'a = array<'b>
type r = {f: 'b. t<array<'b>>}
type q = {g: 'b. (r, t<array<'b>>)}
let mk = _ => list{}
let v = {g: ({f: mk(w => ignore(w))}, mk(1))}";
    over_operators(text, |worker, answer| {
        assert_eq!(answer, Ok(()));
        let armed = worker.scopes.armed.iter();
        let ignored = armed.filter(|&&entry| {
            entry & (ARMED_OPEN | ARMED_MATCH) == 0 && entry & ARMED_IGNORED != 0
        });
        assert_eq!(ignored.count(), 4);
    });
}

/// `%component_identity` and `%raise` leave a type general, `%ignore` and an
/// operator run (compiler/ml/typecore.ml:2068, 2119).
#[test]
fn a_rule_says_what_is_generalized() {
    for (item, accepted) in [
        ("let g = Kinds.keep(x => x)\nlet a = g(1)\nlet b = g(\"\")", true),
        ("let g = Kinds.keep(Kinds.same(x => x))\nlet a = g(1)\nlet b = g(\"\")", false),
        ("let g = Kinds.same(x => x)\nlet a = g(1)\nlet b = g(\"\")", false),
        ("let f = (e, c) => {let g = c ? throw(e) : x => x; (g(1), g(\"\"))}", true),
        ("let f = (e, c) => {let g = c ? throw(Kinds.same(e)) : x => x; (g(1), g(\"\"))}", false),
        ("let p = (1 + 1, x => x)\nlet q = p", false),
        ("let p = (\\\"+\"(1, 1, ...), x => x)\nlet q = p", true),
        ("let p = (\\\"+\"(Kinds.same(1), 1, ...), x => x)\nlet q = p", false),
        ("let p = (\\\"+\"(1, Kinds.same(1), ...), x => x)\nlet q = p", false),
    ] {
        over_operators(item, |_, answer| assert_eq!(answer.is_ok(), accepted, "{item}"));
    }
}

/// A JSX element as the transform writes it, with OCaml's error and place.
#[test]
fn a_jsx_element_has_its_errors() {
    use ErrorKind::*;
    let react = "type element = int\ntype component<'props> = 'props => element\n\
         external component: component<'p> => component<'p> = \"%component_identity\"\n\
         let jsx = (c: component<'p>, p: 'p): element => c(p)\n\
         let jsxKeyed = (c: component<'p>, p: 'p, ~key: option<string>=?, _: unit): element => {let _ = key; c(p)}\n\
         let null = 1";
    let parts = "module A = {let x = 1}\nmodule B = {type props = {a: int}\nlet make = (_: props) => 1}\n\
         module C = {@unboxed type props = {a: int}\nlet make = (_: props) => 1}\nlet x = 1";
    let library = Library::new(&[("React", react), ("Parts", parts)]);
    for (body, expected) in [
        ("<Parts.B a=1 />", None),
        ("<Parts.B key=\"k\" a=1 />", None),
        ("<Parts.B a=\"\" />", Some(ExprTypeClash)),
        ("<Parts.A />", Some(JsxWithoutMake)),
        ("<Parts.A key=\"k\" />", Some(JsxWithoutMake)),
        ("<Parts.D />", Some(UnboundModule)),
        // The component is there; only the spread has no value.
        ("<Parts.B {...Parts.A.make} />", Some(UnboundValue)),
        ("<Parts.C a=1 />", Some(JsxUnboxedProps)),
        ("React.jsx(Parts.A.make, {a: 1})", Some(UnboundValue)),
        ("React.jsx(Parts.C.make, {a: 1})", None),
    ] {
        let text = format!("let h = {body}");
        let (mut arena, structure) = parsed(&text);
        let structure =
            crate::parser::jsx_ppx::transform_structure_result(structure, 4, "react", &mut arena).expect(body);
        let mut side = library.worker();
        let answer = side.worker.walk(&unit_of(&arena, &structure), &mut side.units);
        let found = side.worker.w.error.map(|error| error.kind);
        assert_eq!((answer.err(), found), (expected.map(|_| Stop::Error), expected), "{body}");
    }
}

/// Operators nested to the right, to the left, and through what an operand can be:
/// each operand is typed once.
#[test]
fn nested_operators_are_linear() {
    let library = pervasives();
    let steps_at = |n: usize, before: &str, open: &str, end: &str, close: &str| {
        let text = format!("let a = {before}{}{end}{}", open.repeat(n), close.repeat(n));
        let library = library.clone();
        on_a_deep_stack(move || {
            let library = Library::new(&[("Pervasives", &library)]);
            let mut side = library.worker();
            let (arena, structure) = parsed(&text);
            let opens = ["Pervasives".to_string()];
            let mut unit = unit_of(&arena, &structure);
            unit.opens.modules = &opens;
            let mut answer = Ok(());
            let steps = steps::scope(|| answer = side.worker.walk(&unit, &mut side.units));
            (steps, answer)
        })
    };
    let fails = Err(Stop::Error);
    for (shape, before, open, end, close, expected) in [
        ("to the right", "", "1.5 + (", "1.5", ")", Ok(())),
        ("to the left", "", "(", "1.5", ") + 1.5", Ok(())),
        ("both variables", "(x, y) => ", "x + (", "y", ")", Ok(())),
        ("unary", "x => ", "-(", "x", ")", Ok(())),
        ("through calls", "f => ", "1 + f(", "1", ")", Ok(())),
        ("through functions", "f => ", "1 + f(x => x + ", "1", ")", Ok(())),
        ("through blocks", "", "1 + {let x = 1; ", "x", "}", Ok(())),
        ("through branches", "c => ", "1 + (c ? 1 : ", "1", ")", Ok(())),
        ("an error at the end", "", "1 + (", "\"\"", ")", fails),
        ("an error at the start", "1.5 + ", "(1 + ", "1", ")", fails),
        ("an error in blocks", "", "1 + {let x = 1; ", "\"\"", "}", fails),
    ] {
        let (small, answer) = steps_at(1_000, before, open, end, close);
        assert_eq!(answer, expected, "{shape}");
        let (large, answer) = steps_at(10_000, before, open, end, close);
        assert_eq!(answer, expected, "{shape}");
        println!("{shape}: {small} steps at 1,000, {large} at 10,000");
        assert!(large <= 11 * small && large <= 900_000, "{shape}: {small}, {large}");
    }
}

/// Steps of `text(n)` over the units `library(n)`, at 1,000 and 10,000.
fn linear_over(
    shape: &str,
    library: impl Fn(usize) -> String,
    text: impl Fn(usize) -> String,
    per_element: u64,
) {
    let count = |n: usize| {
        let other = library(n);
        let segments = on_a_deep_stack(move || Library::new(&[("Dep", &other)]).segments);
        let mut side = NewSide::new();
        side.units.list = segments;
        let text = text(n);
        let (arena, structure) = on_a_deep_stack(move || parsed(&text));
        let NewSide { worker, units, .. } = &mut side;
        let steps = steps::scope(|| {
            let answer = worker
                .check_unit(&unit_of(&arena, &structure), units)
                .map(drop);
            assert_eq!(answer, Ok(()), "{shape}");
        });
        assert_eq!(worker.st.foreign.live(), 0, "{shape}");
        on_a_deep_stack(move || drop((arena, structure)));
        steps
    };
    let (small, large) = (count(1_000), count(10_000));
    println!("{shape}: {small} steps at 1,000, {large} at 10,000");
    assert!(
        large <= 12 * small && large <= per_element * 10_000 + 400,
        "{shape}: {small}, {large}"
    );
}

/// One part of a pattern has a variable that is not generic: the unit is refused,
/// whichever part it is.
#[test]
fn a_part_of_a_pattern_that_is_not_closed_is_found() {
    let library = Library::new(&[("Dep", FIELD)]);
    let mut side = library.worker();
    for text in [
        "let (a, b) = (1, Dep.nil())",
        "let (a, b) = (Dep.nil(), 1)",
        "let (a, (b, c), d) = (1, (2, Dep.nil()), 3)",
    ] {
        assert_eq!(
            new_values(&mut side, text, Ways::default()),
            Verdict::Rejected
        );
        let kind = side.worker.w.error.map(|error| error.kind);
        assert_eq!(kind, Some(ErrorKind::NonGeneralizable), "{text}");
        assert_eq!(
            old_values_in(&library.registry, &[], text),
            Verdict::Rejected
        );
    }
}

/// The names of a pattern of an item that share one large type, and a pattern in a
/// pattern, whose types are parts of each other: a node of theirs is walked once
/// an item (compiler/ml/typecore.ml:5138-5145, typemod.ml:1696).
#[test]
fn the_types_of_the_patterns_of_an_item_are_walked_once() {
    let library = |n: usize| {
        format!(
            "type many<'a> = ({})\nexternal many: 'a => many<'a> = \"many\"\n\
             external any: unit => 'a = \"any\"",
            "'a,".repeat(n)
        )
    };
    linear_over(
        "names of one type",
        library,
        |n| {
            let names = (0..n).map(|at| format!("x{at},")).collect::<String>();
            let ones = "1,".repeat(n);
            format!("let ({names}): Dep.many<'a> = Dep.many(({ones}))")
        },
        100,
    );
    linear_over(
        "nested patterns",
        library,
        |n| format!("let {}_{} = Dep.any()", "(_, ".repeat(n), ")".repeat(n)),
        100,
    );
}

/// A value is translated once a unit, and what it costs is its own type and
/// not the unit it is of.
#[test]
fn values_of_other_units_are_linear() {
    let lines = |n: usize, line: &dyn Fn(usize) -> String| (0..n).map(line).collect::<String>();
    linear_over(
        "uses of one value",
        |_| "let same = x => x".to_string(),
        |n| lines(n, &|at| format!("let x{at} = Dep.same(1)\n")),
        60,
    );
    linear_over(
        "a use of each value",
        |n| lines(n, &|at| format!("let v{at} = x => x\n")),
        |n| lines(n, &|at| format!("let x{at} = Dep.v{at}(1)\n")),
        90,
    );
    linear_over(
        "a value of n parameters",
        |n| format!("let f = ({}) => 1", lines(n, &|at| format!("x{at},"))),
        |_| "let g = Dep.f\nlet h = Dep.f\nlet i = Dep.f".to_string(),
        60,
    );
}

/// The types of other units a value brings, and the values, are gone with the
/// unit, accepted, refused or declined.
#[test]
fn values_of_other_units_leave_nothing() {
    let library = Library::new(&LIBRARY);
    let mut side = library.worker();
    let text = "let a = Via.S.many(1)\nlet b = Vals.nested(Via.deep(a))";
    let expected = new_values(&mut side, text, Ways::default());
    assert!(matches!(expected, Verdict::Accepted(_)));
    for last in ["", "let c = missing", "let c = [1]", "let c = 1(2)"] {
        let _ = new_values(&mut side, &format!("{text}\n{last}"), Ways::default());
        assert_eq!(side.worker.st.foreign.live(), 0);
        assert_eq!(new_values(&mut side, text, Ways::default()), expected);
    }
}

/// Leave the generated units and the new checker's verdicts in the directory
/// `TC_UNITS`, for a run of OCaml over them.
#[test]
#[ignore = "writes files for a run of OCaml"]
fn write_units_for_ocaml() {
    let directory = std::env::var("TC_UNITS").expect("TC_UNITS names a directory");
    let count: u64 = std::env::var("TC_COUNT").map_or(20_000, |count| count.parse().unwrap());
    let directory = std::path::Path::new(&directory);
    // The units of N-2 in pairs, an even number as written, the odd one after
    // it with the type said before.
    let settled = match std::env::var("TC_SETTLED") {
        Ok(_) => settled_by_the_right_operand().concat(),
        Err(_) => Vec::new(),
    };
    let count = if settled.is_empty() { count } else { settled.len() as u64 };
    let operators = !settled.is_empty() || std::env::var("TC_OPERATORS").is_ok();
    let library = library_of(if operators { Around::Operators } else { Around::Library });
    for (name, text) in LIBRARY.into_iter().chain([("Kinds", KINDS)]) {
        std::fs::write(directory.join(format!("{name}.res")), text).unwrap();
    }
    let mut side = library.worker();
    let mut verdicts = String::new();
    for seed in 0..count {
        // The script compiles those of a number that is 2 more than one of 3
        // with `OPENS`.
        let around = match operators {
            true => Around::Operators,
            false => [Around::Nothing, Around::Library, Around::Opened][seed as usize % 3],
        };
        let text = match settled.get(seed as usize) {
            Some(text) => text.clone(),
            None => source(&generate(seed, around)),
        };
        std::fs::write(directory.join(format!("U{seed}.res")), &text).unwrap();
        side.worker.w.error = None;
        let answer = new_values_opening(&mut side, &around.opens(), &text, Ways::default());
        let word = match answer {
            Verdict::Accepted(_) => "accepted",
            Verdict::Rejected => "refused",
            Verdict::Declined(_) => "declined",
        };
        let place = side.worker.w.error.filter(|_| word == "refused");
        let place = place.map_or(String::new(), |error| place_of(&parsed(&text).0, error.loc));
        verdicts += &format!("U{seed} {word} {place}\n");
    }
    std::fs::write(directory.join("verdicts.txt"), verdicts).unwrap();
}

/// Programs written for a rule, with OCaml's verdict.
#[test]
fn programs_have_their_verdict() {
    let mut side = NewSide::new();
    for (text, accepted) in [
        // A function is generalized, the result of a call is not (5138-5145).
        ("let id = x => x\nlet a = id(1)\nlet b = id(\"\")", true),
        ("let id = x => x\nlet w = id(id)", false),
        ("let id = x => x\nlet w = id(id)\nlet a = w(1)", true),
        (
            "let id = x => x\nlet w = id(id)\nlet a = w(1)\nlet b = w(\"\")",
            false,
        ),
        // The parameter that is never given is one that may be written to.
        ("let f = x => y => x\nlet w = f(1)", false),
        ("let f = x => y => x\nlet w = f(1)\nlet a = w(2)", true),
        ("let f = (x, k) => k(x)\nlet w = f(1)", false),
        // Hidden by a later value of the name, it is no export.
        ("let id = x => x\nlet w = id(id)\nlet w = 1", true),
        ("let id = x => x\nlet _ = id(id)", true),
        // A `let` inside: the level of its definition.
        ("let f = x => {let g = y => x; let a = g(1); g(\"\")}", true),
        (
            "let f = x => {let g = y => {let _ = x(y); y}; let a = g(1); g(\"\")}",
            false,
        ),
        ("let f = x => {let y = x; let a = y(1); y(\"\")}", false),
        // A body sees the names before it, not those beside it.
        ("let a = 1 and b = a", false),
        (
            "let a = 1\nlet a = \"\" and b = a\nlet c = (x => x)(b)",
            true,
        ),
        ("let f = (x, y) => y\nlet x = f(1, 2)", true),
        ("let a = b", false),
        ("let a = 1 and a = 2", false),
        ("let f = {let x = 1 and x = 2; x}", false),
        // An occurrence of a type in itself, and a number of arguments.
        ("let f = x => x(x)", false),
        ("let f = (x, y) => x\nlet a = f(1)", false),
        ("let f = x => x\nlet a = f(1, 2)", false),
        ("let a = 1(2)", false),
        ("let f = k => {let _ = k(1); k(1, 2)}", false),
        // A function that is expected to be one.
        ("let f = k => {let _ = k(1); k}\nlet g = f(x => x)", true),
        (
            "let app = (k, x) => k(x)\nlet a = app(x => app(y => y, x), 1)",
            true,
        ),
        (
            "let app = (k, x) => {let _ = k(x, x); k}\nlet a = app(x => x, 1)",
            false,
        ),
        (
            "let app = (k, x) => {let _ = k(x, x); k}\nlet a = app((x, y) => x(y), 1)",
            false,
        ),
        // Constants.
        ("let a = 99999999999999999999", false),
        ("let a = 4611686018427387904", true),
        ("let a = 1n\nlet b = 'c'\nlet c = 1.5", true),
        // `if` (3292-3331): the condition is a bool, the branches have one type,
        // and `unit` is that of one without a second.
        ("let f = (c, x) => if c { x } else { 1 }", true),
        ("let f = c => if c { 1 } else { \"\" }", false),
        ("let f = c => c ? 1 : 2\nlet a = f(1)", false),
        ("let f = c => {let _ = c ? 1 : 2; c(1)}", false),
        ("let f = (c, x) => if c { x }\nlet a = f(1, 2)", false),
        (
            "let f = (c, x) => {let _ = if c { x }; if x { 1 } else { 2 }}",
            false,
        ),
        // A branch that is a function is expected to be the first one.
        ("let f = c => if c { x => x } else { x => 1 }", true),
        ("let f = c => if c { x => x } else { (x, y) => x }", false),
        // Generalized when both branches are nonexpansive, and at the level
        // around it only.
        (
            "let f = c => {let g = if c { x => x } else { x => x }; let a = g(1); g(\"\")}",
            true,
        ),
        (
            "let id = x => x\nlet f = c => {let g = if c { x => x } else { id(id) }; let a = g(1); g(\"\")}",
            false,
        ),
        (
            "let f = (c, y) => {let g = if c { x => y } else { x => x }; let a = g(1); g(\"\")}",
            false,
        ),
        // Externals whose call is not expansive when its arguments are not (2068,
        // 2119-2129), found through braces and nothing else.
        ("external c: 'a => 'a = \"%component_identity\"\nlet f = c(x => x)\nlet a = f(1)\nlet b = f(\"\")", true),
        ("external c: 'a => 'a = \"%component_identity\"\nlet g = x => x\nlet f = c(g(g))", false),
        ("external c: 'a => 'a = \"%identity\"\nlet f = c(x => x)", false),
        ("external c: 'a => 'a = \"%component_identity\"\nlet f = {c}(x => x)", true),
        ("external c: 'a => 'a = \"%component_identity\"\nlet f = (true ? c : c)(x => x)", false),
        ("external c: 'a => 'a = \"%component_identity\"\nlet f = {let _ = 1; c}(x => x)", false),
        ("external c: (~x: 'a) => 'a = \"%component_identity\"\nlet f = c(~x=x => x)", true),
        ("external r: 'e => ('a => 'a) = \"%raise\"\nlet f = r(1)", true),
        ("external r: 'e => ('a => 'a) = \"%raise\"\nlet g = x => x\nlet f = r(g(1))", false),
        ("external r: (~e: 'e) => ('a => 'a) = \"%raise\"\nlet f = r(~e=1)", false),
        ("external r: 'e => ('a => 'a) = \"%id\"\nlet f = r(1)", false),
        // Two names that are one in JavaScript.
        ("let delete = 1\nlet \\\"$$delete\" = 2", false),
        ("let default = 1\nlet \\\"$$default\" = 2", true),
    ] {
        for ways in WAYS {
            let new = new_values(&mut side, text, ways);
            assert_eq!(new, old_values(text), "{text} {ways:?}");
            assert_eq!(matches!(new, Verdict::Accepted(_)), accepted, "{text}");
        }
    }
}

/// The warnings of a unit but those of what nobody uses.
fn check(text: &str) -> Result<Vec<WarningKind>, Stop> {
    let (arena, structure) = parsed(text);
    let mut worker = Worker::new();
    let checked = worker.check_unit(&unit_of(&arena, &structure), &mut Published::default())?;
    Ok(checked
        .scopes
        .warnings
        .iter()
        .map(|warning| warning.kind)
        .filter(|&kind| kind != WarningKind::Unused)
        .collect())
}

/// A node in two places has one row, so the unit is declined, whatever is written there: as a
/// rewrite of the frontend leaves it that clones an expression, or a pattern, whose children
/// both copies then have. Wrong bodies: `set_expr`, or `set_pat`, answers `false`; the row of
/// a `_` for all arguments of a constructor is not taken back between them, or is before the
/// first.
#[test]
fn a_node_in_two_places_declines() {
    let answer = |arena: &ParseArena, structure: &[StructureItem]| {
        let mut worker = Worker::new();
        let checked = worker.check_unit(&unit_of(arena, structure), &mut Published::default());
        checked.map(|_| ())
    };
    let bindings = |arena: &ParseArena, structure: &[StructureItem]| -> Vec<(PatIdx, ExprIdx)> {
        let items = structure.iter().map(|item| match &item.pstr_desc {
            StructureItemDesc::Pstr_value((_, list)) => {
                let binding = &arena.vb_list(*list)[0];
                (binding.pvb_pat, binding.pvb_expr)
            }
            _ => unreachable!("a `let`"),
        });
        items.collect()
    };
    let shared = Err(Stop::Declined(Declined::SharedNode));
    // The expression of the second `let` becomes a clone of the first one's.
    for (text, expected) in [
        ("let a = x => x\nlet b = y => y", shared),
        ("let a = (1, \"\")\nlet b = 2", shared),
        ("let a = {let x = 1\nx}\nlet b = 2", shared),
        // A function with names has its row written twice, in one place.
        ("let a = (type t, x: t) => x\nlet b = 2", shared),
        // Nothing stands below the root.
        ("let a = 1\nlet b = 2", Ok(())),
    ] {
        let (mut arena, structure) = parsed(text);
        assert_eq!(answer(&arena, &structure), Ok(()), "{text}");
        let [(_, first), (_, second)] = bindings(&arena, &structure)[..] else {
            unreachable!("two items");
        };
        *arena.get_expr_mut(second) = arena.get_expr(first).clone();
        assert_eq!(answer(&arena, &structure), expected, "{text}");
    }
    // The pattern does. One `_` is typed for each of the three arguments, in one place.
    let constructor = "type t = A(int, string, int)\n";
    for text in [
        "let (a, _) = (1, 2)\nlet (b, _) = (3, 4)",
        "let A(_) = A(1, \"\", 2)\nlet A(_) = A(3, \"\", 4)",
    ] {
        let (mut arena, structure) = parsed(&format!("{constructor}{text}"));
        assert_eq!(answer(&arena, &structure), Ok(()), "{text}");
        let [(first, _), (second, _)] = bindings(&arena, &structure[1..])[..] else {
            unreachable!("two values");
        };
        *arena.get_pat_mut(second) = arena.get_pat(first).clone();
        assert_eq!(answer(&arena, &structure), shared, "{text}");
    }
}

/// `type_expression` (compiler/ml/typecore.ml:5184-5209): OCaml's verdicts with
/// warning 109 on and no error.
#[test]
fn expressions_that_are_items_have_their_verdict() {
    let mut side = NewSide::new();
    let weak = "type box<'a> = {mutable v: 'a}\nexternal make: int => box<'a> = \"%identity\"\nlet r = make(1)";
    for (text, accepted) in [
        ("1", true),
        ("let x = 1\nx", true),
        ("nope", false),
        ("let f = x => x\nf(1)\nf(\"\")", true),
        ("let f = (x: int) => x\nf(\"\")", false),
        // The names of type variables are an item's own.
        ("(1: 'a)\n(\"\": 'a)", true),
        // Nothing of it is exported, so nothing must be closed.
        ("let id = x => x\nid(id)", true),
        ("let id = x => x\nlet w = id(id)\nw(1)\nw(2)", true),
        ("let id = x => x\nlet w = id(id)\nw(1)\nw(\"\")", false),
        ("let id = x => x\nlet w = id(id)\nid(id)", false),
    ] {
        for ways in WAYS {
            let new = new_values(&mut side, text, ways);
            assert_eq!(new, old_values(text), "{text}");
            assert_eq!(matches!(new, Verdict::Accepted(_)), accepted, "{text}");
        }
    }
    // The `unit` of warning 109 settles `r`, which today's checker is asked without.
    for (after, accepted) in [
        ("r.v", true),
        ("r.v\nlet n: unit = r.v", true),
        ("r.v\nlet n: int = r.v", false),
        ("let n: int = r.v\nr.v", true),
        ("let n: int = r.v", true),
        ("", false),
    ] {
        let text = format!("{weak}\n{after}");
        let new = new_values(&mut side, &text, Ways::default());
        assert_eq!(matches!(new, Verdict::Accepted(_)), accepted, "{text}");
    }
}

/// Warning 109: its place, and whether it is told of a call.
#[test]
fn an_item_that_is_no_unit_warns() {
    let unit = "external unit: unit = \"%u\"\nexternal f: int => int = \"%f\"\n";
    let mut side = NewSide::new();
    for (item, expected) in [
        ("unit", None),
        ("{let x = unit; x}", None),
        ("1", Some(("1", 0))),
        ("f(1)", Some(("f(1)", 1))),
        ("(f(1): int)", Some(("f(1): int", 0))),
        ("f", Some(("f", 0))),
    ] {
        let text = &format!("{unit}{item}");
        let (arena, structure) = parsed(text);
        let answer = side
            .worker
            .walk(&unit_of(&arena, &structure), &mut side.units);
        assert_eq!(answer, Ok(()), "{text}");
        let warnings = side.worker.scopes.warnings.iter();
        let found: Vec<_> = warnings
            .filter(|warning| warning.kind == WarningKind::ToplevelExpression)
            .map(|warning| (text_at(&arena, text, warning.loc), warning.b))
            .collect();
        assert_eq!(found, expected.into_iter().collect::<Vec<_>>(), "{text}");
        side.worker.reset();
    }
}

/// Warning 20 (4518-4526) is for a function that returns anything, not for a
/// parameter whose type the call decides.
#[test]
fn a_parameter_that_is_called_does_not_warn() {
    assert_eq!(
        check("let f = (k, x) => {let g = y => k(y); k(x)}"),
        Ok(vec![])
    );
}

/// Calls with labels, of functions that an earlier call gave their type
/// (compiler/ml/typecore.ml:4490-4650). OCaml's verdicts; the types are today's
/// checker's too.
#[test]
fn calls_with_labels_have_their_verdict() {
    let mut side = NewSide::new();
    for (body, accepted) in [
        // In the order of the parameters, whatever that of the call.
        ("f => {let _ = f(~a=1, ~b=2); f(~b=3, ~a=4)}", true),
        ("f => {let _ = f(~a=1, ~b=\"\"); f(~b=3, ~a=4)}", false),
        ("f => {let _ = f(~a=1, 2); f(2, ~a=1)}", true),
        // One label twice: the first argument to the first parameter.
        ("f => {let _ = f(~a=1, ~a=\"\"); f(~a=2, ~a=\"\", ...)}", true),
        ("f => {let _ = f(~a=1, ~a=\"\"); f(~a=\"\", ~a=2)}", false),
        ("f => {let _ = f(~a=1, ~a=\"\"); f(~a=2, ...)}", true),
        // No parameter for it, or no argument.
        ("f => {let _ = f(~a=1); f(1)}", false),
        ("f => {let _ = f(~a=1); f(~b=1, ...)}", false),
        ("f => {let _ = f(~a=1, ~b=2); f(~a=1)}", false),
        ("f => {let _ = f(~a=1, ~b=2); f(~b=1, ~c=3)}", false),
        ("f => {let _ = f(1); f(1, 2, ...)}", false),
        ("f => {let _ = f(1)(2); f(1, 2, ...)}", false),
        // An optional parameter: left out of a total call, and of a partial one
        // when a later argument has no label.
        ("(f, y) => {let _ = f(~a=?y, 1); f(2)}", true),
        ("(f, y) => {let _ = f(~a=?y, 1); f(~a=?y, 2)}", true),
        ("(f, y) => {let _ = f(~a=?y, 1); let g = f(1, ...); let k = f(~a=?y, ...); k(2)}", true),
        ("(f, y) => {let _ = f(~a=?y, ~b=1, 2); let g = f(~b=1, ...); g(~a=?y, 2)}", true),
        ("(f, y) => {let _ = f(~a=?y, ~b=1, 2); let g = f(2, ...); g(~a=?y, ~b=1)}", false),
        ("(f, y) => {let _ = f(~a=?y, 1); f(1, 2)}", false),
        ("(f, y) => {let _ = f(~a=?y, ~c=1, 1); f(~c=\"\", 2)}", false),
        // In a `Some`, when the parameter is known to be an `option`; and `f()`
        // where every parameter is optional.
        ("f => {let _ = f(~a=?Some(1)); f(~a=2)}", true),
        ("f => {let _ = f(~a=?Some(1)); f(~a=\"\")}", false),
        ("f => {let _ = f(~a=?Some(1)); f(~a=Some(2))}", false),
        ("f => {let _ = f(~a=?Some(1), 1); f(~a=2, ...)}", true),
        ("f => {let _ = f(~a=?Some(1), ~b=?Some(\"\")); f()}", true),
        ("f => {let _ = f(~a=?Some(1), ~b=?Some(\"\")); f(1)}", false),
        (
            "f => {let _ = f(~a=?Some(1), ~b=?Some(\"\")); f(~a=2, ())}",
            false,
        ),
        ("f => {let _ = f(~a=?Some(1), ()); f()}", true),
        ("f => {let _ = f(~a=?Some(1), 1); f()}", false),
        ("f => {let _ = f(~a=?Some(1)); f(~a=2, ())}", false),
        ("f => {let _ = f(~a=?Some(1)); f((), ...)}", false),
        // With `?` for one that is not optional: warning 43.
        ("(f, x) => {let _ = f(~a=1); f(~a=?x)}", true),
        // What a partial application leaves keeps its order.
        ("f => {let _ = f(~a=1, ~b=\"\", 2); let g = f(~b=\"\", ...); g(2, ~a=1)}", true),
        ("f => {let _ = f(~a=1, 2, \"\"); let g = f(4, ...); g(~a=1, \"\")}", true),
        ("f => {let _ = f(~a=1, 2, \"\"); let g = f(4, ...); g(~a=1, 2)}", false),
        ("f => f(1, ...)", false),
        ("f => {let _ = f(1); f(1, ...)}", true),
    ] {
        let text = format!("let h = {body}");
        for ways in WAYS {
            let new = new_values(&mut side, &text, ways);
            assert_eq!(new, old_values(&text), "{text} {ways:?}");
            assert_eq!(matches!(new, Verdict::Accepted(_)), accepted, "{text}");
        }
    }
}

/// Warning 43 (4561-4563): `?` for a parameter that is not optional, and for no
/// other.
#[test]
fn a_question_mark_for_a_plain_parameter_warns() {
    for (body, warnings) in [
        (
            "(f, x) => {let _ = f(~a=1); f(~a=?x)}",
            vec![WarningKind::NonoptionalLabel],
        ),
        ("(f, x) => {let _ = f(~a=?x, 1); f(~a=?x, 2)}", vec![]),
        ("f => {let _ = f(~a=1); f(~a=2)}", vec![]),
    ] {
        assert_eq!(check(&format!("let h = {body}")), Ok(warnings), "{body}");
    }
}

/// A partial application is generalized when what it is given is
/// (compiler/ml/typecore.ml:2072-2077), a total one is not.
#[test]
fn a_partial_application_is_generalized() {
    let mut side = NewSide::new();
    let before = "let id = x => x\nlet k = (a, b) => b\nlet mk = x => y => y\n";
    for (item, accepted) in [
        ("let g = id(id, ...)\nlet a = g(1)\nlet b = g(\"\")", true),
        ("let g = id(id)\nlet a = g(1)\nlet b = g(\"\")", false),
        ("let g = k(1, ...)\nlet a = g(1)\nlet b = g(\"\")", true),
        ("let g = k(id(1), ...)\nlet a = g(1)\nlet b = g(\"\")", false),
        ("let g = (mk(1))(id, ...)\nlet a = g(1)\nlet b = g(\"\")", false),
    ] {
        let text = format!("{before}{item}");
        let new = new_values(&mut side, &text, Ways::default());
        assert_eq!(new, old_values(&text), "{text}");
        assert_eq!(matches!(new, Verdict::Accepted(_)), accepted, "{text}");
    }
}

/// The kind of the first error and the text of its place, as OCaml has them.
#[test]
fn the_errors_of_a_call_have_ocamls_place() {
    use super::walk::ErrorKind::*;
    for (body, kind, place) in [
        ("f => {let _ = f(~a=1); f(11)}", ApplyWrongLabel, "11"),
        ("f => {let _ = f(~a=1, ~b=2); f(~a=1, ~a=22)}", ApplyWrongLabel, "22"),
        ("f => {let _ = f(~a=1, ~b=2); f(~b=\"\", ~c=33)}", ApplyWrongLabel, "33"),
        ("f => {let _ = f(~a=1, ~b=2); f(~b=\"\")}", ExprTypeClash, "\"\""),
        // The first parameter's argument first, whatever the order of the call.
        (
            "f => {let _ = f(~a=1, ~b=2); f(~b=\"yy\", ~a=\"x\")}",
            ExprTypeClash,
            "\"x\"",
        ),
        (
            "f => {let _ = f(~b=2, ~a=1); f(~a=\"x\", ~b=\"yy\")}",
            ExprTypeClash,
            "\"yy\"",
        ),
        // The first argument left over.
        (
            "f => {let _ = f(~a=1); f(~c=11, ~d=22, ...)}",
            ApplyWrongLabel,
            "11",
        ),
        (
            "ff => {let _ = ff(~a=1, ~b=2); (ff)(~a=1)}",
            UncurriedArityMismatch,
            "ff",
        ),
        (
            "ff => {let _ = ff(1); let y = 1; {ff}(1, 2, ...)}",
            ApplyNonFunction,
            "ff",
        ),
        (
            "f => {let _ = f(1)(2); f(1, 22, ...)}",
            ApplyWrongLabel,
            "22",
        ),
        ("f => {let _ = f(1); f({\"\"})}", ExprTypeClash, "\"\""),
        ("f => {let _ = f(1); f(1, {22}, ...)}", ApplyNonFunction, "f"),
        ("f => {let _ = f(~a=1); f({22})}", ApplyWrongLabel, "22"),
        ("(f, y) => {let _ = f(~a=?y, 1); f(1, 22)}", ApplyWrongLabel, "22"),
        ("(f, y) => {let _ = f(~a=?y, 1); f(~a=11, ...)}", ExprTypeClash, "11"),
    ] {
        let text = format!("let h = {body}");
        let (arena, structure) = parsed(&text);
        let mut side = NewSide::new();
        let result = side.worker.walk(&unit_of(&arena, &structure), &mut side.units);
        assert_eq!(result, Err(Stop::Error), "{text}");
        let error = side.worker.w.error.expect("a named error");
        let loc = crate::parse_arena::LocIdx(error.loc);
        let place_found = &text[arena.loc_start(loc).cnum as usize..arena.loc_end(loc).cnum as usize];
        assert_eq!((error.kind, place_found), (kind, place), "{text}");
    }
}

/// The rows of a call that is not one argument a parameter in order
/// (`walk::rows::CallRow`); the others have none.
#[test]
fn the_rows_of_a_call() {
    use super::walk::rows::{DEFAULTED, OMITTED, WRAPPED};
    for (body, rows) in [
        ("f => {let _ = f(~a=1, ~b=2); f(~a=1, ~b=2)}", vec![]),
        ("f => {let _ = f(~a=1, ~b=2); f(~b=1, ~a=2)}", vec![vec![1, 0]]),
        ("f => {let _ = f(~a=1, ~b=2); f(~a=1, ...)}", vec![]),
        ("f => {let _ = f(~a=1, ~b=2); f(~b=1, ...)}", vec![vec![OMITTED, 0]]),
        ("(f, y) => {let _ = f(~a=?y, 1); f(1)}", vec![vec![DEFAULTED, 0]]),
        ("(f, y) => {let _ = f(~a=?y, 1, ~c=?y); f(1)}", vec![vec![DEFAULTED, 0, DEFAULTED]]),
        ("(f, y: option<int>) => {let _ = f(~a=?y, 1); f(~a=1, 1)}", vec![vec![WRAPPED, 1]]),
    ] {
        let text = format!("let h = {body}");
        let (arena, structure) = parsed(&text);
        let mut side = NewSide::new();
        let result = side.worker.walk(&unit_of(&arena, &structure), &mut side.units);
        assert_eq!(result, Ok(()), "{text}");
        let table = &side.worker.w.rows;
        let found: Vec<Vec<u32>> = table
            .calls
            .iter()
            .map(|row| {
                let words = &table.call_args[row.first as usize..][..2 * row.len as usize];
                words.chunks(2).map(|pair| pair[0]).collect()
            })
            .collect();
        assert_eq!(found, rows, "{text}");
    }
}

/// What no slice has built declines, wherever it stands, with the reason of
/// its family.
#[test]
fn a_construct_that_is_not_built_declines() {
    for (text, reason) in [
        ("let a = (1 :> float)", Declined::Coercion),
        ("let a = x => {module N = M(M)\nx}", Declined::Module),
        ("module N = M(M)", Declined::Module),
        ("let a = %ext", Declined::ExtensionItem),
        (
            "let a = x => {let y = @warning(\"-3\") x; y}",
            Declined::WarningAttribute,
        ),
        ("@warning(\"-3\") let a = 1", Declined::WarningAttribute),
        ("let a = x => if x { (1 :> float) } else { 2. }", Declined::Coercion),
    ] {
        assert_eq!(check(text), Err(Stop::Declined(reason)), "{text}");
    }
}

/// A unit refused or declined in the middle of each kind of frame, at any
/// depth, leaves the worker as a new one.
#[test]
fn a_unit_that_stopped_leaves_nothing() {
    let last = "let id = x => x\nlet app = (f, x) => f(x)\nlet a = app(id, 1)\nlet b = {let g = (x, y) => app(x, y); g}";
    let expected = new_values(&mut NewSide::new(), last, Ways::default());
    assert!(matches!(expected, Verdict::Accepted(_)));
    let mut side = NewSide::new();
    for (stop, kind) in [
        ("missing", Some(ErrorKind::UnboundValue)),
        ("1(2)", Some(ErrorKind::ApplyNonFunction)),
        ("{module N = M(M); 1}", None),
        ("M.x", Some(ErrorKind::UnboundModule)),
        ("{(1: missing)}", Some(ErrorKind::UnboundType)),
    ] {
        for around in [
            "NN",
            "x => NN",
            "(x, y) => (z => NN)(x)",
            "NN(1)",
            "(x => x)(NN)",
            "((x, y) => x)(1, NN)",
            "{let y = NN; y}",
            "{let y = 1 and z = NN; y}",
            "{let y = z => z; y(NN)}",
            "{NN}",
            "(NN: int)",
            "{let y: int = NN; y}",
            "{let y: 'a. 'a => 'a = NN; y}",
            "(x: int) => NN",
            "c => if NN {1} else {2}",
            "c => if c {NN} else {2}",
            "c => {let z = c ? 1 : NN; z}",
            "{(); NN}",
            "{NN; 1}",
            "c => while c {NN}",
            "c => while NN {()}",
            "c => for i in 0 to c {NN}",
            "c => for i in 0 to NN {()}",
            "c => for x of c {NN}",
            "c => for x of NN {()}",
            "`a${NN}`",
            "t => t`a${1}${NN}`",
            "{let t = NN; t`a`}",
            "assert(NN)",
            "x => {let y = z => {let k = (a => x(a))(NN); k}; y}",
        ] {
            let text = format!(
                "let p = x => x\nlet q = p(1)\ntype t = int\nlet u = {}",
                around.replace("NN", stop)
            );
            let answer = new_values(&mut side, &text, Ways::default());
            let declined = Verdict::Declined(Declined::Module);
            let expected_answer = kind.map_or(declined, |_| Verdict::Rejected);
            assert_eq!(answer, expected_answer, "{text}");
            assert_eq!(side.worker.w.error.map(|error| error.kind), kind, "{text}");
            assert_eq!(side.worker.c.g.level, 1);
            assert!(side.worker.w.frames.is_empty() && side.worker.w.values.is_empty());
            assert_eq!(side.worker.scopes.entered.len(), 1);
            assert_eq!(
                new_values(&mut side, last, Ways::default()),
                expected,
                "{text}"
            );
        }
    }
}

pub(super) fn on_a_deep_stack<T: Send + 'static>(body: impl FnOnce() -> T + Send + 'static) -> T {
    let thread = std::thread::Builder::new().stack_size(1 << 30);
    thread.spawn(body).unwrap().join().unwrap()
}

/// Steps at 1,000 and 10,000, on a stack of 256 KiB: linear, at most
/// `per_element`.
pub(super) fn linear(shape: &str, make: impl Fn(usize) -> String, per_element: u64) {
    linear_among(&[], shape, make, per_element);
}

/// [`linear`] for a unit that names the units of `list`.
pub(super) fn linear_among(
    list: &[(String, Arc<Segment>)],
    shape: &str,
    make: impl Fn(usize) -> String,
    per_element: u64,
) {
    let steps_at = |n: usize| {
        let text = make(n);
        let (arena, structure) = on_a_deep_stack(move || parsed(&text));
        let shape = shape.to_string();
        let thread = std::thread::Builder::new().stack_size(256 << 10);
        let mut units = Published {
            list: list.to_vec(),
            ..Default::default()
        };
        let (steps, arena, structure) = thread
            .spawn(move || {
                let mut worker = Worker::new();
                let steps = steps::scope(|| {
                    let unit = unit_of(&arena, &structure);
                    let result = worker.check_unit(&unit, &mut units);
                    assert_eq!(result.map(drop), Ok(()), "{shape}");
                });
                (steps, arena, structure)
            })
            .unwrap()
            .join()
            .unwrap();
        on_a_deep_stack(move || drop((arena, structure)));
        steps
    };
    let (small, large) = (steps_at(1_000), steps_at(10_000));
    println!("{shape}: {small} steps at 1,000, {large} at 10,000");
    assert!(
        small >= 1_000 && large <= 11 * small,
        "{shape}: {small}, {large}"
    );
    assert!(large <= per_element * 10_000 + 300, "{shape}: {large}");
}

/// Loops of the walk over its input.
#[test]
fn the_walk_is_linear() {
    let lines = |n: usize, line: &dyn Fn(usize) -> String| (0..n).map(line).collect::<String>();
    linear("items", |n| lines(n, &|at| format!("let x{at} = 1\n")), 30);
    // Today's checker takes n * n for these (CHECKER_REWRITE.md, costs that go with R8c).
    linear(
        "items that use the one before",
        |n| format!("let x0 = 1\n{}", lines(n, &|at| format!("let x{} = x{at}\n", at + 1))),
        40,
    );
    linear(
        "lets of one function",
        |n| {
            let lets = lines(n, &|at| format!("let x{} = x{at}\n", at + 1));
            format!("let f = x0 => {{{lets}(x{n}, x0)}}")
        },
        40,
    );
    linear(
        "generic lets of one function",
        |n| {
            let lets = lines(n, &|at| format!("let g{at} = y => (y, x)\nlet z{at} = g{at}(1)\n"));
            format!("let f = x => {{{lets}(g0, z0)}}")
        },
        120,
    );
    linear(
        "bindings of one let",
        |n| format!("let x = 1{}", lines(n, &|at| format!(" and x{at} = 1"))),
        30,
    );
    linear(
        "nested blocks",
        |n| format!("let a = {}1{}", "{let x = 1; ".repeat(n), "}".repeat(n)),
        30,
    );
    linear(
        "nested bodies of let",
        |n| format!("let a = {}1{}", "{let x = ".repeat(n), "; x}".repeat(n)),
        30,
    );
    linear(
        "nested calls",
        |n| format!("let a = f => {}1{}", "f(".repeat(n), ")".repeat(n)),
        40,
    );
    linear(
        "nested callees",
        |n| {
            format!(
                "let id = x => x\nlet a = {}{}(1)",
                "id(".repeat(n),
                "id".to_string() + &")".repeat(n)
            )
        },
        60,
    );
    linear(
        "bindings of one let rec",
        |n| {
            let calls = lines(n, &|at| format!(" and f{} = x => f{at}(x)", at + 1));
            format!("let rec f0 = x => f{n}(x){calls}")
        },
        100,
    );
    linear(
        "parameters with defaults",
        |n| {
            let params = lines(n, &|at| format!("~a{at}=1, "));
            format!("let f = ({params}()) => 1")
        },
        60,
    );
    linear(
        "functions in defaults",
        |n| format!("let f = {}1{}", "(~a=".repeat(n), ") => 1".repeat(n)),
        60,
    );
    linear(
        "nested let rec",
        |n| {
            let open = lines(n, &|at| format!("{{let rec f{at} = x => f{at}(x); "));
            format!("let a = {open}1{}", "}".repeat(n))
        },
        60,
    );
    linear(
        "nested bodies of let rec",
        |n| format!("let a = {}1{}", "{let rec f = x => ".repeat(n), "; f(1)}".repeat(n)),
        100,
    );
    linear(
        "a recursive value of lets",
        |n| format!("let rec a = {}z => a(z){}", "{let x = 1; ".repeat(n), "}".repeat(n)),
        60,
    );
    linear(
        "names of a let pattern nobody uses",
        |n| format!("let f = t => {{let ({}z) = t; 1}}", lines(n, &|at| format!("x{at}, "))),
        60,
    );
    linear(
        "names of a let pattern, the last used",
        |n| format!("let f = t => {{let ({}z) = t; z}}", lines(n, &|at| format!("x{at}, "))),
        60,
    );
    linear(
        "nested braces",
        |n| format!("let a = {}1{}", "{".repeat(n), "}".repeat(n)),
        10,
    );
    linear(
        "nested conditions",
        |n| format!("let a = c => {}c{}", "(c ? ".repeat(n), " : c)".repeat(n)),
        60,
    );
    linear(
        "a chain of else",
        |n| format!("let a = c => {}{{1}}", "if c {1} else ".repeat(n)),
        60,
    );
    linear(
        "parameters",
        |n| format!("let a = ({}) => 1", lines(n, &|at| format!("x{at},"))),
        30,
    );
    linear(
        "arguments",
        |n| format!("let a = f => f({})", lines(n, &|_| "1,".into())),
        30,
    );
    linear(
        "arguments in the other order",
        |n| {
            let args = |at: &dyn Fn(usize) -> usize| lines(n, &|i| format!("~a{}=1,", at(i)));
            format!("let a = f => {{let _ = f({}); f({})}}", args(&|i| i), args(&|i| n - 1 - i))
        },
        40,
    );
    linear(
        "arguments of one label",
        |n| {
            let args = lines(n, &|_| "~a=1,".into());
            format!("let a = f => {{let _ = f({args}); f({args})}}")
        },
        40,
    );
    linear(
        "a chain of partial applications",
        |n| {
            let args = lines(100, &|_| "1,".into());
            let below = "g(1, ...)(1, ...)";
            format!(
                "let a = f => {{let _ = f({args}); {}1{}}}",
                format!("{{let g = f(1, ...); let _ = {below}; ").repeat(n),
                "}".repeat(n)
            )
        },
        1_000,
    );
    linear(
        "uses of one scheme",
        |n| {
            format!(
                "let id = x => x\n{}",
                lines(n, &|at| format!("let x{at} = id(1)\n"))
            )
        },
        60,
    );
}

/// The value of a polymorphic field is typed under a speculation
/// (compiler/ml/typecore.ml:4327-4357). What its first attempt left behind when it
/// failed is not seen after it.
const FIELD: &str = "type t<'a> = list<'b> constraint 'a = array<'b>
type s = {f2: 'b. t<array<'b>>}
external mk: ('a, 'b) => list<'c> = \"mk\"
external mk0: unit => list<'c> = \"mk0\"
external nil: unit => array<'a> = \"nil\"
external same: ('a, 'a) => 'a = \"same\"
external snd: (('a, 'b)) => 'b = \"snd\"
external two: ('a, 'b) => 'a = \"two\"
type box<'a> = {v: 'a}
type boxes<'a> = box<array<'a>>";

/// A value of the unit used before the field, in it and after it. OCaml's
/// verdicts; the types are today's checker's too.
#[test]
fn an_attempt_that_failed_leaves_no_template() {
    let library = Library::new(&[("Dep", FIELD)]);
    let mut side = library.worker();
    let accept = "let p = {Dep.f2: Dep.mk(Dep.same(x, Dep.nil()), g(\"\"))}
  Dep.two(Dep.same(Dep.snd(g('c')), [1]), Dep.same(x, [\"\"]))";
    let crash = "let p = {Dep.f2: {let q = Dep.same(x, Dep.nil()); let r = g(\"\"); Dep.mk0()}}
  Dep.snd(g('c'))";
    for (before, rest, last, accepted) in [
        ("let a = g(1)", accept, "[\"\"]", false),
        ("let a = g(1)", crash, "[\"\"]", true),
        ("", crash, "[1]", false),
        ("let a = g(1); let b = g(1)", crash, "[1]", false),
        ("", crash, "[\"\"]", true),
        ("let a = g(1); let b = g(1)", crash, "[\"\"]", true),
    ] {
        let text = format!(
            "let h = x => {{\n  let g = z => (z, x)\n  {before}\n  {rest}\n}}\n\
             let k = (c, x) => c ? h([\"\"]) : {last}"
        );
        for ways in WAYS {
            let new = new_values(&mut side, &text, ways);
            assert_eq!(new, old_values_in(&library.registry, &[], &text), "{text}");
            assert_eq!(matches!(new, Verdict::Accepted(_)), accepted, "{text}");
        }
    }
}

/// A type of another unit and a type variable met first in the attempt that
/// failed mean after it what they mean without it.
#[test]
fn an_attempt_that_failed_leaves_the_types_it_met() {
    let library = Library::new(&[("Dep", FIELD)]);
    let mut side = library.worker();
    for (inside, after, accepted) in [
        (
            "({Dep.v: [1]}: Dep.boxes<int>)",
            "({Dep.v: [2]}: Dep.boxes<int>)",
            true,
        ),
        (
            "({Dep.v: [1]}: Dep.boxes<int>)",
            "({Dep.v: [2]}: Dep.boxes<string>)",
            false,
        ),
        ("(Dep.nil(): array<'n>)", "([1]: array<'n>)", true),
        ("(x: array<'n>)", "([1]: array<'n>)", true),
        ("([\"\"]: array<'n>)", "([1]: array<'n>)", false),
    ] {
        let text = format!(
            "let h = x => {{\n  let y = Dep.same(x, Dep.nil())\n  \
             let p = {{Dep.f2: {{let q = {inside}; Dep.mk0()}}}}\n  \
             let r = {after}\n  (y, r)\n}}"
        );
        for ways in WAYS {
            let new = new_values(&mut side, &text, ways);
            assert_eq!(new, old_values_in(&library.registry, &[], &text), "{text}");
            assert_eq!(matches!(new, Verdict::Accepted(_)), accepted, "{text}");
        }
    }
}

/// A variable of the type a call answers with is not generalized by a `let` in what
/// is typed next. The call lowers it, then the `if` or the call around it, then the
/// function literal it is expected of; each is enough here, as in OCaml.
#[test]
fn the_type_of_a_call_is_lowered() {
    let source = "external fn: unit => 'a => 'b = \"fn\"\nexternal same: ('a, 'a) => 'a = \"same\"";
    let library = Library::new(&[("Lev", source)]);
    let mut side = library.worker();
    for around in ["c => if c {Lev.fn()} else {NN}", "() => Lev.fn()(NN)"] {
        for (other, accepted) in [("2", true), ("\"\"", false)] {
            let used = format!("y => {{let z = y; (Lev.same(z, 1), Lev.same(z, {other}))}}");
            let text = format!("let a = {}", around.replace("NN", &used));
            for ways in WAYS {
                let new = new_values(&mut side, &text, ways);
                assert_eq!(new, old_values_in(&library.registry, &[], &text), "{text}");
                assert_eq!(matches!(new, Verdict::Accepted(_)), accepted, "{text}");
            }
        }
    }
}

/// A spread that every field replaces is dropped, so it does not make the record
/// expansive (compiler/ml/typecore.ml:3172-3177).
#[test]
fn a_spread_that_is_replaced_does_not_count() {
    let library = Library::new(&[(
        "Dep",
        "type one<'a> = {v: option<array<'a>>}\ntype two<'a> = {w: option<array<'a>>, n: int}\n\
         external one: unit => one<'a> = \"one\"\nexternal two: unit => two<'a> = \"two\"",
    )]);
    let mut side = library.worker();
    for (text, accepted) in [
        ("let y = {...Dep.one(), Dep.v: None}", true),
        ("let y = {...Dep.two(), Dep.w: None, n: 1}", true),
        ("let y = {...Dep.two(), Dep.w: None}", false),
        ("let y = {...Dep.two(), Dep.n: 1}", false),
        ("let y = {...Dep.one(), Dep.v: Dep.one().v}", false),
    ] {
        for ways in WAYS {
            let new = new_values(&mut side, text, ways);
            assert_eq!(new, old_values_in(&library.registry, &[], text), "{text}");
            assert_eq!(matches!(new, Verdict::Accepted(_)), accepted, "{text}");
        }
    }
}

/// `let rec`: verdicts of OCaml, and of today's checker with its types.
#[test]
fn recursive_bindings_have_their_verdict() {
    let library = Library::new(&[(
        "Dep",
        "type ref<'a> = {mutable contents: 'a}\nexternal ref: 'a => ref<'a> = \"%makeref\"\nexternal id: 'a => 'a = \"id\"\n\
         let lazy = f => f()",
    )]);
    let mut side = library.worker();
    let types = "type rec t = {next: option<t>}\ntype f = {call: unit => int}\n\
         type two = {one: unit => int, other: int}\ntype rec l = End | More(int, l)\n\
         type ref<'a> = {mutable contents: 'a}\n\
         external own: 'a => ref<'a> = \"%makeref\"\nexternal other: 'a => 'a = \"%identity\"\n";
    for (text, accepted) in [
        ("let rec f = x => f(x)", true),
        ("let rec f = (x, y) => g(x) and g = x => f(x, x)", true),
        ("let rec f = x => g(x) and g = x => 1 and h = (x, y) => f(y)", true),
        ("let rec f = x => {let _ = f(1); f(\"\")}", false),
        ("let rec f: 'a. 'a => int = x => {let _ = f(1); f(\"\")}", true),
        ("let rec f: 'a. 'a => int = x => f(x) and g = () => (f(1), f(\"\"))", true),
        ("let rec f: 'a => int = x => {let _ = f(1); f(\"\")}", false),
        ("let rec f: int => int = x => f(x)", true),
        ("let rec f = (x => x: int)", false),
        ("let rec f = (x => x: missing => int)", false),
        ("let rec f = (x => f(x): int => int)", true),
        ("let rec f = (x => y => f(x)(y): int => string => int)", true),
        ("let a = {let rec f = x => f(x); f}", true),
        ("let rec f = (x, y) => (x: array<'a>)", true),
        ("let rec f = (x, y) => (x: (array<int>, ref<t>))", true),
        ("let rec f = x => (g(x): array<int>) and g = x => f(x)", true),
        ("let rec f = x => (g(x): array<int>) and g = x => {let _ = f(x); \"\"}", false),
        ("let rec g = x => f(x).next and f = x => ({next: None}: t)\ntype u = {next: int}", true),
        ("type u = {next: int}\nlet rec g = x => f(x).next and f = x => ({next: None}: t)", true),
        ("type u = {next: int}\nlet rec g = x => f(x).next and f = x => {next: 1}", true),
        ("let a = y => {let rec f = x => c(x) ? y : f(x) and c = x => c(x); f}", true),
        // What the group has in common is copied once the group is generalized.
        (
            "let rec g: 'a. 'a => 'b = x => {let _ = g(1); let _ = g(\"\"); g(x)}\n\
             let a: int = g(1)\nlet b: string = g(1)\nlet c: array<int> = g(\"\")",
            true,
        ),
        // Patterns.
        ("let rec _ = 1", false),
        ("let rec (a, b) = (1, 2)", false),
        ("let rec (f as g) = x => f(x)", false),
        ("let rec (_ as g) = x => g(x)", true),
        ("let rec f = x => x and f = 1", false),
        // Values.
        ("let rec x = x", false),
        ("let rec x = {x}", false),
        ("let rec x = 1", true),
        ("let rec x = {let y = x; y}", false),
        ("let rec x = {let y = z => x(z); y}", true),
        ("let rec x = {let y = z => x(z); y(1)}", false),
        ("let rec x = {let y = z => x(z); let _ = y(1); z => z}", false),
        ("let rec x = {let t = (z => x(z), 1); let (y, _) = t; y}", false),
        ("let rec x = {let rec y = z => x(y(z)) and v = 1; y}", true),
        ("let rec x = {next: Some(x)}", true),
        ("let rec x = {next: Some({next: Some(x)})}", true),
        ("let rec x = {next: x.next}", false),
        ("let rec x = {...x, next: None}", true),
        ("let rec x = {...x, other: 1}", false),
        ("let rec x = {next: Some(y)} and y = {next: Some(x)}", true),
        ("let rec x = {next: Some(y)} and y = x", false),
        ("let rec x = true ? {next: Some(x)} : {next: None}", false),
        ("let rec x = true ? {next: None} : {next: None}", true),
        ("let rec x = if true {z => x(z)} else {z => z}", false),
        ("let rec x = {call: () => x.call()}", true),
        ("let rec x = {one: () => x.other, other: 1}", true),
        ("let rec x = {one: () => 1, other: x.other}", false),
        ("let rec x = More(1, x)", true),
        ("let rec x = switch x { | true => x | false => x }", false),
        ("let rec x = switch true { | true => {next: Some(x)} | false => {next: None} }", false),
        ("let rec x = switch true { | false => {next: None} | true => {next: None} }", true),
        ("let rec x = More(1, {let y = x; y})", true),
        ("let rec x = switch 1 { | 1 => More(1, x) | _ => End }", false),
        ("let rec x = {let y = switch 1 { | 1 => 2 | _ => 3 }; More(y, x)}", true),
        ("let rec x = {let y = switch x { | End => 2 | _ => 3 }; More(y, x)}", false),
        ("let rec x = {let y = switch x { | v => 3 }; More(y, x)}", true),
        ("let rec x = (1, y) and y = [x]", false),
        ("let rec f = z => {let _ = a; (z: int)} and a = [f]", true),
        ("let rec a = [z => {let _ = a; (z: int)}]", true),
        ("let rec f = Dep.id(x => f(x))", false),
        ("let rec f = Dep.id(1)", true),
        ("let rec f = z => a and a = Dep.ref(f)", false),
        ("let rec f = z => {let _ = a; (z: int)} and a = Dep.ref(f)", true),
        ("let rec f = z => {let _ = a; (z: int)} and a = own(f)", true),
        ("let rec f = z => {let _ = a; (z: int)} and a = other(f)", false),
        ("let rec f = z => {let _ = a; (z: int)} and a = Dep.id(f)", false),
        ("let rec f = z => {let _ = a; (z: int)} and a = (f(1), 2)", false),
        ("let rec f = z => {let _ = a; (z: int)} and a = {contents: f}", true),
        ("let rec f = z => {let _ = a; (z: int)} and a = {let b = own(f); let _ = b.contents = f; b}", false),
        // A sequence is what its last part is; its statement is not kept.
        ("let rec x = {(); {next: Some(x)}}", true),
        ("let rec x = {(); (); More(1, x)}", true),
        ("let rec x = {(); z => x(z)}", true),
        ("let rec x = {(); {call: () => x.call()}}", true),
        ("let rec f = z => {(); f(z)}", true),
        ("let rec x = {(); x}", false),
        ("let rec x = {(); Dep.id({next: Some(x)})}", false),
        ("let rec x = {(); switch true { | true => {next: Some(x)} | false => {next: None} }}", false),
        ("let rec x = {let y = {(); z => x(z)}; y}", true),
        ("let rec x = {let y = {(); x}; y}", false),
        ("let rec x = {if true {()}; {next: Some(x)}}", true),
        ("let rec x = {{let _ = x; ()}; {next: None}}", true),
        ("let rec x = {x; ()}", true),
        ("let rec x = {y; End} and y = ()", true),
        ("let rec x = {x; Dep.id()}", false),
        ("let rec x = {x; x}", false),
        ("let rec x = {{let _ = x.call(); ()}; {call: () => 1}}", false),
        ("let rec x = {(() => {let _ = x; ()})(); End}", false),
        ("let rec x = {switch x { | End => () | _ => () }; End}", false),
        // The names of an inner group carry what they are bound to.
        ("let rec x = {let rec p = {next: Some(q)} and q = {next: Some(x)}; {next: p.next}}", false),
        ("let rec x = {let _ = own(1).contents = {let _ = x; 1}; End}", false),
        ("let rec x = {let _ = switch y { | a if {let _ = x; true} => a | b => b }; End} and y = More(1, x)", false),
        ("let rec x = {let _ = switch y { | (End | _) as a => a }; End} and y = More(1, x)", false),
    ] {
        let text = format!("{types}{text}");
        for ways in WAYS {
            let new = new_values(&mut side, &text, ways);
            assert_eq!(new, old_values_in(&library.registry, &[], &text), "{text}");
            assert_eq!(matches!(new, Verdict::Accepted(_)), accepted, "{text}");
        }
    }
}

/// A local `let` of one record pattern is a `switch` of one case, and a `switch` on
/// `true` and `false` an `if` (compiler/frontend/bs_builtin_ppx.ml:210-243, 373-400).
#[test]
fn what_the_front_end_rewrites_is_typed_as_rewritten() {
    let records = "type b = {p: int, q: string}\ntype a = {p: int}\n";
    let variants = "type u = A | B\ntype w = A | C\ntype o<'a> = {v: 'a}\n";
    let next = "type rec t = {next: option<t>}\n";
    let mut side = NewSide::new();
    for (types, text, accepted) in [
        // The value is typed first, without an expected type.
        (records, "let f = _ => {let {p} = {p: 1, q: \"\"}; p}", true),
        (records, "let f = _ => {let {p} as r = {p: 1, q: \"\"}; r}", true),
        (records, "let f = (x: b) => {let {p} = x; p}", true),
        (records, "let f = _ => {let {p} = {{p: 1, q: \"\"}}; p}", true),
        (records, "let f = _ => {let {p} = ({p: 1, q: \"\"}: b); p}", true),
        (variants, "let f = _ => {let {v: B | A} = {v: A}; 1}", false),
        (variants, "let f = _ => {let {v: C | A} = {v: A}; 1}", true),
        (variants, "let f = _ => {let {v} = {v: x => x}; (v(1), v(\"\"))}", true),
        // These are none.
        (records, "let {p} = {p: 1, q: \"\"}", false),
        (records, "let f = _ => {let {p} = {p: 1, q: \"\"} and z = 1; p}", false),
        (records, "let f = _ => {let {p}: a = {p: 1, q: \"\"}; p}", false),
        (records, "let f = _ => {let {p}: b = {p: 1, q: \"\"}; p}", true),
        (records, "let f = _ => {let ({p}: b) = {p: 1, q: \"\"}; p}", true),
        (records, "let f = _ => {let ({p}, _) = {({p: 1, q: \"\"}, 1)}; p}", false),
        (variants, "let {v: B | A} = {v: A}", true),
        (variants, "let f = _ => {let {v: B | A} = {v: A} and z = 1; z}", true),
        // The size of a `switch` is not known (compiler/ml/rec_check.ml:170-196).
        (next, "let rec x = {let {next: _} = {next: None}; {next: Some(x)}}", false),
        (next, "let rec x = {let _ = {next: None}; {next: Some(x)}}", true),
        (next, "let rec x = {let {next: _} = {next: Some(x)}; {next: None}}", false),
        (next, "let rec x = {let {next: _} = {next: None}; {next: None}}", true),
        (next, "let rec x = z => {let {next} = {next: None}; let _ = next; x(z)}", true),
    ] {
        let text = format!("{types}{text}");
        for ways in WAYS {
            let new = new_values(&mut side, &text, ways);
            assert_eq!(new, old_values(&text), "{text}");
            assert_eq!(matches!(new, Verdict::Accepted(_)), accepted, "{text}");
        }
    }
    for (text, place) in [
        ("let a = switch 1 { | true => 1 | false => 2 }", "1"),
        ("let a = switch true { | false => \"a\" | true => 1 }", "\"a\""),
        ("let a = switch true { | false => 1 | true if true => \"b\" }", "\"b\""),
        ("type a = {p: int}\nlet f = _ => {let {p} = 1; p}", "{p}"),
        ("type a = {p: int}\nlet f = _ => {let {p} = 1 and z = 1; p}", "1"),
    ] {
        let (arena, structure) = parsed(text);
        let answer = side
            .worker
            .walk(&unit_of(&arena, &structure), &mut side.units);
        assert_eq!(answer, Err(Stop::Error), "{text}");
        let error = side.worker.w.error.expect("an error of the walk");
        assert_eq!(text_at(&arena, text, error.loc), place, "{text}");
        side.worker.reset();
    }
}

/// Labels and defaults of a function (compiler/ml/typecore.ml:3888-4250): verdicts of
/// OCaml, and of today's checker with its types.
#[test]
fn parameters_have_their_verdict() {
    let types = "type t = {x: int, y: string}\ntype o = N | S(int)\n";
    let mut side = NewSide::new();
    for (text, accepted) in [
        ("let f = (~a, ~b) => (a: int)", true),
        ("let f = (~a, ~a) => a", true),
        ("let f = (~a=1, ~a=2) => a", true),
        ("let f = (~a: int=1) => a", true),
        ("let f = (~a: string=1) => a", false),
        // A default sees the parameters before it.
        ("let f = (~a=1, ~b=a, ()) => (a, b)", true),
        ("let f = (~b=a, ~a=1, ()) => (a, b)", false),
        ("let f = (~a=a, ()) => a", false),
        ("let f = (~a, ~b=a(1), ~c=a(b), ()) => c", true),
        // Without one the parameter is an option.
        ("let f = (~a=?) => a", true),
        ("let f = (~a: option<int>=?) => a", true),
        ("let f = (~a: int=?) => a", false),
        ("let f = (~a: option<int>=1) => a", false),
        ("let f = (~a=?, ~b=?, ~c, ()) => c ? a : b", true),
        // The type expected of the function.
        ("let f: (~a: int=?, unit) => int = (~a=1, ()) => a", true),
        ("let f: (~a: int=?, unit) => int = (~a=\"\", ()) => 1", false),
        ("let f: (~a: string=?, unit) => int = (~a: int=1, ()) => a", false),
        ("let f: (~a: int) => int = (~b) => b", false),
        ("let f: (~a: int) => int = b => b", false),
        ("let f: int => int = (~a) => a", false),
        ("let f: (~a: int) => int = (~a=1) => a", false),
        ("let f: (~a: int) => int = (~a=?) => 1", false),
        ("let f: (~a: int=?) => int = (~a) => 1", false),
        ("let f: (~a: int, ~b: int) => int = (~b, ~a) => a", false),
        ("let f = c => c ? (~a) => a : (~a) => a", true),
        ("let f = c => c ? (~a) => a : (~b) => b", false),
        ("let f = c => c ? (~a=1) => a : (~a=?) => 1", true),
        // A call made the type first, and its optional parameter is no option yet.
        ("let f = (g, x, h) => {let _ = g(~a=?x); h ? g : ((~a=1) => a)}", true),
        // Patterns.
        ("let f = (~a as {x, _}={x: 1, y: \"\"}, ()) => x", true),
        ("let f = (~a as (x, y)=(1, \"\"), ()) => (y, x)", true),
        ("let f = (~a as (x, y): (int, int)=(1, \"\"), ()) => (y, x)", false),
        ("let f = (~a as x=1, ()) => x", true),
        ("let f = (~a as x=1, ()) => a", false),
        ("let f = (~a as S(x)=N, ()) => x", true),
        ("let f = (~a as (x, x)=(1, 2), ()) => x", false),
        ("let f = (~a as {x, _} as r={x: 1, y: \"\"}, ()) => (x, r)", true),
        // A default is not generalized.
        ("let f = (~a=x => x, ()) => a", true),
        ("let f = (~a=x => x, ()) => (a(1), a(\"\"))", false),
        ("let f = (~a as (g, _)=(x => x, 1), ()) => (g(1), g(\"\"))", false),
        ("let f = (~a: 'a => 'a=x => x, ()) => (a(1), a(1))", true),
        ("let f = (~a: 'a, ~b: 'a=1, ()) => a\nlet x: string = f(~a=\"\", ())", false),
        // The function is.
        ("let f = (~a, ~b=a, ()) => b\nlet x = (f(~a=1, ()), f(~a=\"\", ()))", true),
        ("let f = (~a=1, ()) => a\nlet x: string = f(~a=2, ())", false),
        ("let f = (~a=1, ()) => a\nlet x: int = f(~a=?None, ())", true),
        // Recursive.
        ("let rec f = (~a=1, ()) => {let _: int = f(~a=2, ()); a}", true),
        ("let rec f = (~a=f, ()) => 1", false),
        ("let rec f = (~a=f(~a=1, ()), ()) => (a: int)", true),
        ("let rec x = {let y = (~a=x, ()) => a; S(1)}", true),
        ("let rec x = {let y = (~a=x, ()) => a; y()}", false),
        // It runs when the function does.
        ("let rec x = {let y = (~a=switch x { | N => 1 | _ => 2 }, ()) => a; N}", true),
        ("let rec g = () => f(~a=2, ()) and f = (~a=1, ()) => (a: int)", true),
        ("let rec g = () => f(~a=\"\", ()) and f = (~a=1, ()) => (a: int)", false),
        // The `let` of its pattern generalizes what the parameter does not hold.
        ("type p<'a> = int\nlet f: (~a: int=?, unit) => 'r = (~a as (x: p<_>)=1, ()) => (x, x)", true),
        ("type p<'a> = int\nlet f = (~a as (x: p<_>)=1, ()) => (x, x)", true),
    ] {
        let text = format!("{types}{text}");
        for ways in WAYS {
            let new = new_values(&mut side, &text, ways);
            assert_eq!(new, old_values(&text), "{text}");
            assert_eq!(matches!(new, Verdict::Accepted(_)), accepted, "{text}");
        }
    }
    for (text, kind, place) in [
        ("let f = (~a: string=1) => a", ErrorKind::ExprTypeClash, "1"),
        ("let f = (~a: string={1}) => a", ErrorKind::ExprTypeClash, "1"),
        ("let f = (~a: int=?) => a", ErrorKind::PatternTypeClash, "~a: int"),
        ("let f: (~a: string=?) => int = (~a: int=2) => a", ErrorKind::ExprTypeClash, "2"),
        ("let f = (~b=c, ~c=1, ()) => b", ErrorKind::UnboundValue, "c"),
        ("let f: (~a: int) => int = (~b) => 1", ErrorKind::AbstractWrongLabel, "(~b) => 1"),
    ] {
        // Kept from the programs above; the first error stays.
        side.worker.w.error = None;
        let (arena, structure) = parsed(text);
        let answer = side
            .worker
            .walk(&unit_of(&arena, &structure), &mut side.units);
        assert_eq!(answer, Err(Stop::Error), "{text}");
        let error = side.worker.w.error.expect("an error of the walk");
        assert_eq!((error.kind, text_at(&arena, text, error.loc)), (kind, place), "{text}");
        side.worker.reset();
    }
}

/// The variables of a default warn as parameters do, also under `as`
/// (compiler/ml/typecore.ml:4942-4964), and one that only a later default uses is used.
#[test]
fn unused_parameters_have_their_warning() {
    let mut side = NewSide::new();
    for (text, expected) in [
        ("let f = (~a, ~b=1, ~c=?, ()) => 1", &["~a", "~b", "~c"][..]),
        ("let f = (~a=1, ~b=a, ()) => b", &[]),
        ("let f = (~a as (x, y)=(1, 2), ()) => x", &["y"]),
        ("let f = (~a as {contents: x} as r={contents: 1}, ()) => 1", &["{contents: x} as r", "x"]),
        ("let f = (~a as _x=1, ()) => 1", &[]),
    ] {
        let text = &format!("type ref<'a> = {{mutable contents: 'a}}\n{text}");
        let (arena, structure) = parsed(text);
        let answer = side
            .worker
            .walk(&unit_of(&arena, &structure), &mut side.units);
        assert_eq!(answer, Ok(()), "{text}");
        let scopes = &side.worker.scopes;
        let found = scopes.warnings.iter().map(|warning| {
            assert_eq!(warning.kind, WarningKind::Unused, "{text}");
            // 27 is that of a variable, 26 of an alias or a `let`.
            let binder = scopes.binders.loc.iter().position(|&loc| loc == warning.loc);
            let kind = scopes.binders.kind[binder.expect("the binder")];
            assert_eq!(kind, BinderKind::Variable, "{text}");
            text_at(&arena, text, warning.loc)
        });
        assert_eq!(found.collect::<Vec<_>>(), expected, "{text}");
        side.worker.reset();
    }
}

/// 26 or 27 (compiler/ml/typecore.ml:5018-5051), which have one text: OCaml's
/// numbers, in its order.
#[test]
fn an_unused_variable_has_its_number() {
    let mut side = NewSide::new();
    for (text, expected) in [
        ("let f = z => {let (a, b) = z; a}", "27 b"),
        ("let f = z => {let (a, b) = z; 1}", "26 b, 26 a"),
        ("let f = z => {let (a, (b, c) as _d) = z; c}", "27 b, 27 a"),
        ("let f = z => {let (a, b) = z and (c, d) = z; d}", "26 b, 26 a, 27 c"),
        ("let f = z => {let (a, b) = {let (c, d) = z; (c, 1)}; 1}", "26 b, 26 a, 27 d"),
        ("let f = z => {let (a, b) = {let (c, d) = z; (c, 1)}; b}", "27 a, 27 d"),
        ("let f = z => {let a = 1; let (b, c) = z; let d = 2; c}", "26 a, 27 b, 26 d"),
        ("let f = z => {let rec g = () => {let (a, b) = z; let _ = g; b}; g}", "27 a"),
        ("let f = ((a, b)) => a", "27 b"),
        ("let f = (~b as (c, d)=(1, 2), ()) => c", "27 d"),
        ("let f = z => switch z { | (a, b) => a }", "27 b"),
        ("let f = z => switch z { | (a, b) as t => a }", "27 b, 26 (a, b) as t"),
        ("let f = z => {let (a, _) as t = z; a}", "27 (a, _) as t"),
        ("let f = z => {let (a, b) as t = z; t}", "27 b, 27 a"),
        // A record's pattern in a `let` is a `switch` (bs_builtin_ppx.ml:373-400).
        ("type r = {x: int, y: int}\nlet f = (r: r) => {let {x, y} = r; 1}", "27 x, 27 y"),
    ] {
        let (arena, structure) = parsed(text);
        let answer = side
            .worker
            .walk(&unit_of(&arena, &structure), &mut side.units);
        assert_eq!(answer, Ok(()), "{text}");
        let scopes = &side.worker.scopes;
        let found = scopes.warnings.iter().map(|warning| {
            let number = scopes.warning_number(warning.kind, warning.a, warning.b);
            format!("{number} {}", text_at(&arena, text, warning.loc))
        });
        assert_eq!(found.collect::<Vec<_>>().join(", "), expected, "{text}");
        side.worker.reset();
    }
}

/// The kind and the place of what `let rec` alone refuses.
#[test]
fn the_errors_of_a_recursive_binding_have_ocamls_place() {
    let mut side = NewSide::new();
    for (text, kind, place) in [
        ("let rec _ = 1", ErrorKind::RecursivePattern, "_"),
        ("let rec (a, b) = (1, 2)", ErrorKind::RecursivePattern, "(a, b)"),
        ("let rec x = {let y = x; y}", ErrorKind::RecursiveValue, "let y = x; y"),
        ("let rec f = (x => x: int)", ErrorKind::ExprTypeClash, "x => x: int"),
        ("let rec f = x => {let _ = f(1); f(\"s\")}", ErrorKind::ExprTypeClash, "\"s\""),
        ("let rec f: int = x => f(x)", ErrorKind::PatternTypeClash, "f"),
    ] {
        let (arena, structure) = parsed(text);
        let answer = side
            .worker
            .walk(&unit_of(&arena, &structure), &mut side.units);
        assert_eq!(answer, Err(Stop::Error), "{text}");
        let error = side.worker.w.error.expect("an error of the walk");
        assert_eq!((error.kind, text_at(&arena, text, error.loc)), (kind, place), "{text}");
        side.worker.reset();
    }
}

/// Warnings 39 and 26: OCaml's, asked for each of these. A use in a body of the
/// group counts when the binding it is in is used.
#[test]
fn uses_in_a_recursive_binding_wait_for_it() {
    let mut side = NewSide::new();
    for (text, expected) in [
        ("let rec f = _ => 1", &["rec f"][..]),
        ("let a = {let rec f = _ => 1; f}", &["rec f"]),
        ("let a = {let rec f = _ => f(1); f}", &[]),
        ("let a = {let rec f = _ => f(1); 1}", &["f"]),
        ("let a = {let rec f = _ => g(1) and g = _ => f(1); 1}", &["f", "g"]),
        ("let a = {let rec f = _ => g(1) and g = _ => f(1); g}", &[]),
        ("let a = {let rec f = _ => g(1) and g = _ => 1; g}", &["f"]),
        ("let a = {let rec f = _ => g(1) and g = _ => h(1) and h = _ => 1; f}", &[]),
        ("let a = {let rec f = _ => {let rec k = _ => f(1); 1}; f}", &["rec k", "k"]),
        ("let a = {let rec f = _ => {let rec k = _ => {let _ = k; f(1)}; k(1)}; 1}", &["f"]),
    ] {
        let (arena, structure) = parsed(text);
        let answer = side
            .worker
            .walk(&unit_of(&arena, &structure), &mut side.units);
        assert_eq!(answer, Ok(()), "{text}");
        let scopes = &side.worker.scopes;
        let found: Vec<_> = scopes
            .warnings
            .iter()
            .map(|warning| {
                let rec = match warning.kind {
                    WarningKind::UnusedRecFlag => "rec ",
                    WarningKind::Unused => "",
                    other => panic!("{other:?}: {text}"),
                };
                format!("{rec}{}", text_at(&arena, text, warning.loc))
            })
            .collect();
        assert_eq!(found, expected, "{text}");
        side.worker.reset();
    }
}

/// Annotations on expressions, parameters and bindings
/// (compiler/ml/typecore.ml:1418, 1859, 3541, 4943-5103). OCaml's verdicts; the
/// types are today's checker's too.
#[test]
fn annotations_have_their_verdict() {
    let mut side = NewSide::new();
    for (text, accepted) in [
        ("let a: int = 1", true),
        ("let a: string = 1", false),
        ("let f = (x: int) => x", true),
        ("let f = (x: 'a, y: 'a) => x", true),
        ("let r = ((x: 'a, y: 'a) => x)(1, \"\")", false),
        ("let f = (x): int => x\nlet g = f(\"\")", false),
        ("let e = (1: 'a)\nlet g: 'a = \"\"", true),
        ("let e = ((1: 'a), (\"\": 'a))", false),
        ("let f = (x: 'a) => {let y: 'a = 1; x}", true),
        (
            "let f = (x: 'a) => {let g: 'a => 'a = z => z; (g(x), g(x))}",
            true,
        ),
        (
            "let f = x => {let g: 'b => 'b = z => z; (g(1), g(\"\"))}",
            false,
        ),
        (
            "let f = x => {let g = (z: 'b) => z; (g(1), g(\"\"))}",
            false,
        ),
        (
            "let d: 'a. 'a => 'a = x => x\nlet q = (d(1), d(\"\"))",
            true,
        ),
        ("let d: 'a. 'a => 'a = x => 1", false),
        ("let d: 'a. 'a => int = x => 1", true),
        ("let d: 'a. 'a => 'b = x => 1", true),
        ("let d: 'a. 'a => 'a = {let r = x => x; r(r)}", false),
        ("let (f, g): (int, int) = (1, 2)", true),
        ("let (f, g): (int, 'a) = (1, 2)", true),
        ("let (f: int, g: 'a) = (1, 2)", true),
        ("type t<'a> = {x: 'a}\nlet r: t<_> = {x: 1}", true),
        ("let r: _ = 1", true),
        ("let f = (x: Nope.t) => x", false),
        ("let f = (x: nope) => x", false),
        ("let i = (x => x : 'a => 'a)", true),
        ("let i = (x => x : 'a => 'b)", true),
        (
            "let i = if true { (1: int) } else { (\"\": string) }",
            false,
        ),
        ("let i = (x: 'a) => (x: 'b)", true),
        ("let i = ((x: 'a), (y: 'b)) => (x: 'b)", true),
        (
            "type a = {y: int}\ntype b = {y: string}\nlet f = ({y: 1}: a)",
            true,
        ),
        (
            "type a = {y: int}\ntype b = {y: string}\nlet f = (p: a) => p.y",
            true,
        ),
        (
            "type a = {y: int}\ntype b = {y: string}\nlet f: a = {y: 1}",
            true,
        ),
        ("let r: 'a = array => array\nlet z = (r(1), r(\"\"))", true),
        ("let f = (_: int) => 1", true),
        ("let f = ((x, y): (int, string)) => x", true),
        ("let f = (x: int as 'a, y: 'a) => y", true),
        ("let d: 'a 'b. ('a, 'b) => 'a = (x, y) => x", true),
        ("let d: 'a 'b. ('a, 'b) => 'a = (x, y) => y", false),
        ("let id = x => x\nlet d: 'a. 'a => 'a = id(id)", false),
        ("let id = x => x\nlet d: 'a => 'a = id(id)", false),
        ("let g = (h: int => 'a) => (h(1): 'a)", true),
        ("let g = f => ((f: 'a => 'a) : int => int)", false),
        ("let x: int = \"\" ", false),
        ("let x: int => int = (y): string => y", false),
    ] {
        for ways in WAYS {
            let new = new_values(&mut side, text, ways);
            assert_eq!(new, old_values(text), "{text} {ways:?}");
            assert_eq!(matches!(new, Verdict::Accepted(_)), accepted, "{text}");
        }
    }
}

/// The kind and the place of the error of an annotation and of what it is on.
#[test]
fn the_errors_of_an_annotation_have_ocamls_place() {
    use super::walk::ErrorKind::*;
    for (text, kind, place) in [
        ("let a: string = 11", ExprTypeClash, "11"),
        ("let a = ({(11: int)}: string)", ExprTypeClash, "11: int"),
        (
            "let a = (x => {let y = x; y}: int)",
            ExprTypeClash,
            "x => {let y = x; y}",
        ),
        (
            "let a = x => {let y: int = {x}; (x: string)}",
            ExprTypeClash,
            "x",
        ),
        ("let f = (x: int) => x(1)", ApplyNonFunction, "x"),
        ("let f = ({(1: int)}: int)(2)", ApplyNonFunction, "1"),
        (
            "let f: int => int = (yy: string) => 1",
            PatternTypeClash,
            "yy: string",
        ),
        ("let f = (x: nope) => x", UnboundType, "nope"),
        ("let f = (x: Nope.t) => x", UnboundModule, "Nope.t"),
        (
            "let f = (x: array<int, int>) => x",
            TypeArityMismatch,
            "array<int, int>",
        ),
        ("let f = (x: '_a) => x", InvalidVariableName, "_a"),
        (
            "let f = (x: 'a, y: array<'a> as 'a) => x",
            AliasTypeMismatch,
            "array<'a> as 'a",
        ),
        (
            "let f = (x: 'a) => {let y: array<'a> = [x]; let z: 'a = y; z}",
            ExprTypeClash,
            "y",
        ),
        ("let f: 'a. 'a => 'a = x => 1", LessGeneral, "x => 1"),
    ] {
        let (arena, structure) = parsed(text);
        let mut side = NewSide::new();
        let result = side
            .worker
            .walk(&unit_of(&arena, &structure), &mut side.units);
        assert_eq!(result, Err(Stop::Error), "{text}");
        let error = side.worker.w.error.expect("a named error");
        assert_eq!(
            (error.kind, text_at(&arena, text, error.loc)),
            (kind, place),
            "{text}"
        );
    }
}
