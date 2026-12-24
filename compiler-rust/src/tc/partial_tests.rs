//! The tests of `partial.rs` (CHECKER_REWRITE.md 8.14).

use super::differential::*;
use super::graph::{GENERIC, Mode, NONE, Ty, VAR};
use super::partial::arms;
use super::r3_tests::{
    CASE, INT, T, Tag, arrow_at, cell, checker, constr_at, extended_at, field_at, name,
    poly_checker, poly_of, read_row, shape, slot_of, tuple_at, univar_at, var_at, variant_at,
};
use super::segment::ExtraDescriptor;
use super::steps;
use super::unify::Checker;

/// Rows and objects with their cells and references, alone, with universal
/// variables, with made nodes, and under a local constraint with sets.
const PLANS: [u16; 4] = [
    PARTIAL | OBJECTS | VARIANTS | CELLS | REFS,
    PARTIAL | OBJECTS | VARIANTS | CELLS | REFS | UNIVARS,
    PARTIAL | OBJECTS | VARIANTS | CELLS | REFS | UNIVARS | BUILD,
    PARTIAL | OBJECTS | VARIANTS | REFS | PATTERN | INSTANCES,
];

/// The seeds of the last plan on which today's checker departs from OCaml
/// in a unification of the case; the copy is not involved (each differs with
/// `Op::Copy` in its place).
///
/// - 35,000,150: `n1 := .. n1 ..` below a row, and a generic `n1` lowered
///   below its scope. The inner `n1` of the expansion is linked to the
///   expansion its memo has (compiler/ml/ctype.ml:595-604, 1190-1205) and
///   the lowering ends; today's checker refuses.
/// - 42,000,142 and 79,000,238: two nullary constructors of one path, the
///   right one a member of a set above the left one's level. The shortcut
///   of `unify` lowers it (`update_level !env t1.level t2`, 2256), which
///   refuses a member (586-589); today's checker accepts.
const OLD_DIFFERS: [u64; 3] = [35_000_150, 42_000_142, 79_000_238];

/// The copy, `correct_levels` and the question against today's checker,
/// with its departures corrected (`differential::old_partial`): equal up to
/// renaming, with the sharing of nodes, cells and references, and levels.
/// The seeds are fixed, so the counts are exact; each arm at least 200
/// times. [`OLD_DIFFERS`] differ, before or after the copy.
#[test]
fn generated_schemes_agree_with_todays_checker() {
    arms::take();
    let mut differ = Vec::new();
    for (plan, programs) in PLANS.into_iter().zip([30, 30, 30, 80]) {
        let (coverage, mismatches) = run_plan(Plan::new(Tier::Full, plan), 1, programs, 100);
        assert_eq!((coverage.cases + mismatches.len()) as u64, programs * 100);
        differ.extend(
            mismatches
                .into_iter()
                .map(|(seed, report)| (plan, seed, report)),
        );
    }
    let counts = arms::take();
    println!("{counts:?}");
    assert!(counts.iter().all(|&count| count >= 200), "{counts:?}");
    let seeds: Vec<u64> = differ.iter().map(|(_, seed, _)| *seed).collect();
    let unknown = differ
        .iter()
        .find(|(plan, seed, _)| *plan != PLANS[3] || !OLD_DIFFERS.contains(seed));
    assert!(
        seeds == OLD_DIFFERS,
        "{seeds:?}\n{}",
        unknown.map_or("", |(_, _, report)| report.as_str())
    );
}

/// The plain copy in the operation's place is reported in every plan.
#[test]
fn the_plain_copy_in_its_place_is_reported() {
    for plan in PLANS {
        let plan = Plan::new(Tier::Full, plan);
        let reported = (0..100).filter(|&sequence| {
            let (program, ops) = case(plan, 1_000_003 + sequence);
            compare(sequence, &program, plan, &ops, Fault::PlainCopy).is_err()
        });
        assert!(reported.count() >= 10, "{plan:?}");
    }
}

/// O(1): the level of the representative of `ty`, and whether it is a
/// variable.
fn level(c: &mut Checker, ty: Ty) -> (u32, bool) {
    let ty = c.g.repr(ty);
    let node = c.g.nodes[ty.0 as usize];
    (node.level, node.tag() == VAR)
}

/// `(n, n)`, generic over a node that is not: two variables at the current
/// level (compiler/ml/ctype.ml:755-767); a generic node used twice: one copy.
#[test]
fn each_use_of_a_node_that_is_not_generic_is_a_variable() {
    let mut c = checker(Mode::Success);
    let n = constr_at(&mut c, 1, INT, &[]);
    let g = constr_at(&mut c, GENERIC, INT, &[]);
    let scheme = tuple_at(&mut c, GENERIC, &[n, n, g, g]);
    let copy = c.instance_partial(scheme);
    let of: Vec<Ty> = (0..4).map(|at| slot_of(&mut c, copy, at)).collect();
    assert_eq!([level(&mut c, of[0]), level(&mut c, of[1])], [(2, true); 2]);
    assert_ne!(of[0], of[1]);
    assert_eq!(level(&mut c, of[2]), (2, false));
    assert_eq!(of[2], of[3]);
    assert_eq!(
        (level(&mut c, n), level(&mut c, g)),
        ((1, false), (GENERIC, false))
    );
}

/// The two fields of a row of the tests: `#A(int)`, `Reither` or not, and
/// `#B`, present.
fn row(c: &mut Checker, level: u32, either: bool, more: Ty, closed: bool, name: u32) -> Ty {
    let int = constr_at(c, GENERIC, INT, &[]);
    let a = if either {
        Tag::Either(false, Some(int), false)
    } else {
        Tag::Present(Some(int))
    };
    variant_at(
        c,
        level,
        &[("A", a), ("B", Tag::Present(None))],
        more,
        closed,
        name,
    )
}

/// The row that is opened (ctype.ml:854-864) and the ones that are not, one
/// for each condition; the name goes with the opening alone.
#[test]
fn a_row_is_opened_when_each_condition_holds() {
    let copied = |build: &dyn Fn(&mut Checker) -> Ty| {
        let mut c = poly_checker();
        let source = build(&mut c);
        let before = shape(&mut c, source);
        let copy = c.instance_partial(source);
        assert_eq!(shape(&mut c, source), before);
        shape(&mut c, copy)
    };
    let opened = |c: &mut Checker| {
        let more = var_at(c, GENERIC);
        row(c, GENERIC, true, more, true, T)
    };
    assert_eq!(copied(&opened), "[B | ']");
    // `row_closed`.
    let open = |c: &mut Checker| {
        let more = var_at(c, GENERIC);
        row(c, GENERIC, true, more, false, T)
    };
    assert_eq!(copied(&open), format!("[A?1 B | ' as {T}]"));
    // `not (List.for_all not_reither row.row_fields)`.
    let present = |c: &mut Checker| {
        let more = var_at(c, GENERIC);
        row(c, GENERIC, false, more, true, T)
    };
    assert_eq!(copied(&present), format!("[closed A() B | ' as {T}]"));
    // `not row.row_fixed`: over a constructor, which makes the row fixed
    // (829-833).
    let fixed = |c: &mut Checker| {
        let more = constr_at(c, GENERIC, T, &[]);
        row(c, GENERIC, true, more, true, T)
    };
    assert_eq!(copied(&fixed), format!("[closed fixed A?m1 B | t as {T}]"));
    // `Type_set.is_empty (free_univars ty)`: `#A('a)`, `'a` bound outside.
    let holder = |c: &mut Checker| {
        let a = univar_at(c, GENERIC);
        let more = var_at(c, GENERIC);
        variant_at(
            c,
            GENERIC,
            &[("A", Tag::Either(false, Some(a), false))],
            more,
            true,
            T,
        )
    };
    assert_eq!(copied(&holder), format!("[closed A?1 | ' as {T}]"));
}

/// A row variable that is not generic: the copy's is a new one at ITS level
/// (841-849), and the copy shares the references of the source (`keep`), so
/// a field resolved in one is resolved in the other. A generic one: a new
/// variable that keeps its name (`newty more.desc`, 826), and references of
/// its own.
#[test]
fn the_row_variable_and_the_references_of_a_copied_row() {
    for generic in [false, true] {
        let mut c = checker(Mode::Success);
        let more = var_at(&mut c, if generic { GENERIC } else { 1 });
        let named = name(&mut c, "r");
        c.g.nodes[more.0 as usize].a = named;
        let int = constr_at(&mut c, GENERIC, INT, &[]);
        let source = variant_at(
            &mut c,
            GENERIC,
            &[("A", Tag::Either(false, Some(int), false))],
            more,
            false,
            NONE,
        );
        let copy = c.instance_partial(source);
        let end = read_row(&mut c, copy).2;
        assert_ne!(end, more);
        assert_eq!(level(&mut c, end), (if generic { 2 } else { 1 }, true));
        assert_eq!(
            c.g.nodes[end.0 as usize].a,
            if generic { named } else { NONE }
        );
        // `[> #A(int)]` against the copy resolves `#A` there.
        let (rest, int) = (var_at(&mut c, 2), constr_at(&mut c, 2, INT, &[]));
        let present = variant_at(
            &mut c,
            2,
            &[("A", Tag::Present(Some(int)))],
            rest,
            false,
            NONE,
        );
        c.unify(copy, present).unwrap();
        assert_eq!(shape(&mut c, copy), "[A() | ']");
        assert_eq!(
            shape(&mut c, source),
            if generic { "[A?1 | ']" } else { "[A() | ']" }
        );
    }
}

/// Two variants over one row variable have one copy (806-812).
#[test]
fn two_variants_over_one_row_variable_have_one_copy() {
    let mut c = checker(Mode::Success);
    let more = var_at(&mut c, GENERIC);
    let first = row(&mut c, GENERIC, false, more, false, NONE);
    let second = row(&mut c, GENERIC, false, more, false, NONE);
    let scheme = tuple_at(&mut c, GENERIC, &[first, second]);
    let copy = c.instance_partial(scheme);
    let one = slot_of(&mut c, copy, 0);
    assert_ne!(one, first);
    assert_eq!(slot_of(&mut c, copy, 1), one);
}

/// A node that is not generic is kept when a universal variable is FREE
/// below it (ctype.ml:759-764), and forgotten when a polymorphic type below
/// it, or the node itself, binds every one it reaches (699).
#[test]
fn a_node_is_kept_for_a_universal_variable_free_below_it() {
    let mut c = poly_checker();
    let a = univar_at(&mut c, 1);
    let holds = tuple_at(&mut c, 1, &[a, a]);
    let own = univar_at(&mut c, 1);
    let body = tuple_at(&mut c, 1, &[own, own]);
    let binds = poly_of(&mut c, 1, body, &[own]);
    let above = tuple_at(&mut c, 1, &[binds, binds]);
    let scheme = tuple_at(&mut c, GENERIC, &[holds, binds, above]);
    let copy = c.instance_partial(scheme);
    let held = slot_of(&mut c, copy, 0);
    assert_ne!(held, holds);
    assert_eq!(level(&mut c, held), (3, false));
    let univar = slot_of(&mut c, held, 0);
    assert!(univar != a && c.is_univar(univar));
    assert_eq!(slot_of(&mut c, held, 1), univar);
    for at in [1, 2] {
        let forgotten = slot_of(&mut c, copy, at);
        assert_eq!(level(&mut c, forgotten), (3, true), "{at}");
    }
}

/// An object over a node that is not generic: its type is forgotten, not
/// shared (`Tobject (copy ty1)` with THIS copy, 868), and the field of a row
/// that ends in a generic variable has a cell of its own.
#[test]
fn a_field_of_an_object_is_forgotten_like_any_other_node() {
    for generic in [false, true] {
        let mut c = checker(Mode::Success);
        let n = constr_at(&mut c, 1, INT, &[]);
        let rest = var_at(&mut c, if generic { GENERIC } else { 1 });
        let source_cell = cell(&mut c, false);
        let field = field_at(&mut c, GENERIC, "x", source_cell, n, rest);
        let object = extended_at(&mut c, GENERIC, ExtraDescriptor::Object, &[field]);
        let copy = c.instance_partial(object);
        let copied = slot_of(&mut c, copy, 0);
        let poly = slot_of(&mut c, copied, 0);
        let ty = slot_of(&mut c, poly, 0);
        assert_eq!(level(&mut c, ty), (2, true));
        assert_ne!(ty, n);
        let ExtraDescriptor::Field { mutability, .. } =
            c.extras.descriptors[c.g.nodes[copied.0 as usize].a as usize]
        else {
            panic!("not a field");
        };
        assert_eq!(mutability != source_cell.0, generic);
    }
}

/// Under a local constraint the copy of a member joins the member's set
/// (ctype.ml:770-774). No source program shows it: both callers copy the
/// type with `correct_levels` first, whose nodes are in no set.
#[test]
fn the_copy_of_a_member_joins_its_set() {
    let mut c = checker(Mode::Success);
    c.g.level = CASE;
    c.enter_instance_scope(CASE);
    c.add_local_type();
    let member = constr_at(&mut c, GENERIC, INT, &[]);
    let other = constr_at(&mut c, GENERIC, INT, &[]);
    c.add_instances(CASE, &[member]);
    // The constructor a row ends in, whose forwarding row names the variant.
    let end = constr_at(&mut c, GENERIC, T, &[]);
    let variant = row(&mut c, GENERIC, false, end, true, NONE);
    c.add_instances(CASE, &[end]);
    let scheme = tuple_at(&mut c, GENERIC, &[member, other, variant]);
    let copy = c.instance_partial(scheme);
    let (member, other) = (slot_of(&mut c, copy, 0), slot_of(&mut c, copy, 1));
    assert_eq!(c.instance_level(member), CASE);
    assert_ne!(c.instance_level(other), CASE);
    let variant = slot_of(&mut c, copy, 2);
    let end = read_row(&mut c, variant).2;
    assert_eq!(c.instance_level(end), CASE);
}

/// Nothing of a call is left for the next one: neither the copies nor the
/// answers of `mark_holders`, whose table and whose variable `a` they
/// share. In the second call `a` is bound, so the tuple over it is free of
/// universal variables no more than its binder is.
#[test]
fn two_calls_share_no_mark() {
    let mut c = poly_checker();
    let a = univar_at(&mut c, 1);
    let pair = tuple_at(&mut c, 1, &[a, a]);
    let first = c.instance_partial(pair);
    let second = c.instance_partial(pair);
    assert!(level(&mut c, first) == (3, false) && level(&mut c, second) == (3, false));
    assert_ne!(first, second);
    let binder = poly_of(&mut c, 1, pair, &[a]);
    let third = c.instance_partial(binder);
    assert_eq!(level(&mut c, third), (3, true));
    let fourth = c.instance_partial(pair);
    assert_eq!(level(&mut c, fourth), (3, false));
    // A node of the first call under which a universal variable comes
    // between the two: met then, and no holder; one now.
    let v = var_at(&mut c, 1);
    let over = tuple_at(&mut c, 1, &[v, v]);
    let scheme = tuple_at(&mut c, GENERIC, &[over, pair]);
    for (link, answer) in [(false, (3, true)), (true, (3, false))] {
        if link {
            c.g.link(v, a);
        }
        let copy = c.instance_partial(scheme);
        let first = slot_of(&mut c, copy, 0);
        assert_eq!(level(&mut c, first), answer);
    }
}

/// `contains_variant_either` (typecore.ml:2319-2345): a `Reither` field of a
/// row that is not fixed, through links, chains and cycles; whether a chain
/// is fixed is said by its last row.
#[test]
fn the_question_reads_the_whole_row() {
    let mut c = checker(Mode::Success);
    let (more, end) = (var_at(&mut c, 2), constr_at(&mut c, 2, T, &[]));
    let int = constr_at(&mut c, 2, INT, &[]);
    let either = |c: &mut Checker, more: Ty| {
        variant_at(
            c,
            2,
            &[("A", Tag::Either(true, None, false))],
            more,
            true,
            NONE,
        )
    };
    let present = |c: &mut Checker, more: Ty| {
        variant_at(c, 2, &[("B", Tag::Present(None))], more, true, NONE)
    };
    let (yes, no) = (either(&mut c, more), present(&mut c, more));
    let last = present(&mut c, more);
    let chain = either(&mut c, last);
    let fixed = present(&mut c, end);
    let descriptor = c.g.nodes[fixed.0 as usize].a;
    let ExtraDescriptor::Variant(at) = c.extras.descriptors[descriptor as usize] else {
        panic!("a variant")
    };
    c.extras.variants[at as usize].fixed = true;
    let chain_fixed = either(&mut c, fixed);
    let twice = either(&mut c, fixed);
    let both = tuple_at(&mut c, 2, &[chain_fixed, twice]);
    let cycle = tuple_at(&mut c, 2, &[int, int]);
    let b = c.g.nodes[cycle.0 as usize].b;
    c.g.lists[b as usize] = cycle;
    let under = arrow_at(&mut c, 2, &[int, cycle], yes);
    for (ty, answer) in [
        (int, false),
        (no, false),
        (yes, true),
        (chain, true),
        (chain_fixed, false),
        (both, false),
        (cycle, false),
        (under, true),
    ] {
        let work = c.g.work.len();
        assert_eq!(c.contains_variant_either(ty), answer);
        assert_eq!(c.g.work.len(), work);
    }
}

/// The types of the step tests, `n` large, all generic but for shape 5.
fn large(c: &mut Checker, shape: u32, n: u32) -> Ty {
    let int = constr_at(c, GENERIC, INT, &[]);
    match shape {
        // Deep.
        0 => (0..n).fold(int, |ty, _| tuple_at(c, GENERIC, &[ty, int])),
        // Wide, over n nodes.
        1 => {
            let elements: Vec<Ty> = (0..n).map(|_| constr_at(c, GENERIC, INT, &[])).collect();
            tuple_at(c, GENERIC, &elements)
        }
        // One node with n parents.
        2 => {
            let elements: Vec<Ty> = (0..n).map(|_| tuple_at(c, GENERIC, &[int, int])).collect();
            tuple_at(c, GENERIC, &elements)
        }
        // A closed row of n tags, every second one `Reither`.
        3 => {
            let labels: Vec<String> = (0..n).map(|at| format!("f{at:05}")).collect();
            let tag = |at: usize| match at % 2 {
                0 => Tag::Either(false, Some(int), false),
                _ => Tag::Present(Some(int)),
            };
            let tags: Vec<_> = labels
                .iter()
                .enumerate()
                .map(|(at, label)| (label.as_str(), tag(at)))
                .collect();
            let more = var_at(c, GENERIC);
            variant_at(c, GENERIC, &tags, more, true, NONE)
        }
        // n polymorphic types inside each other, a variable each.
        4 | 5 => {
            let level = if shape == 4 { GENERIC } else { 1 };
            let a = univar_at(c, GENERIC);
            (0..n).fold(a, |ty, _| {
                let own = univar_at(c, GENERIC);
                let body = tuple_at(c, level, &[own, ty]);
                poly_of(c, level, body, &[own])
            })
        }
        // n fields of an open object.
        6 => {
            let rest = var_at(c, GENERIC);
            let list = (0..n).fold(rest, |rest, at| {
                let cell = cell(c, false);
                field_at(c, GENERIC, &format!("f{at:05}"), cell, int, rest)
            });
            extended_at(c, GENERIC, ExtraDescriptor::Object, &[list])
        }
        // A chain of n rows of one tag each.
        7 => {
            let more = var_at(c, GENERIC);
            (0..n).fold(more, |more, at| {
                let label = format!("f{at:05}");
                variant_at(
                    c,
                    GENERIC,
                    &[(&label, Tag::Present(Some(int)))],
                    more,
                    false,
                    NONE,
                )
            })
        }
        // n rows into one chain of n rows.
        _ => {
            let chain = large(c, 7, n);
            let rows: Vec<Ty> = (0..n)
                .map(|_| variant_at(c, GENERIC, &[("A", Tag::Present(None))], chain, false, NONE))
                .collect();
            tuple_at(c, GENERIC, &rows)
        }
    }
}

/// Each operation is linear in the nodes and the fields, on the native
/// stack of a test thread.
#[test]
fn the_operations_are_linear_at_ten_thousand() {
    type Run = fn(&mut Checker, Ty);
    let operations: [(&str, Run, u32); 3] = [
        ("copy", |c, ty| assert_ne!(c.instance_partial(ty), ty), 8),
        ("levels", |c, ty| assert_ne!(c.duplicate_type(ty), ty), 8),
        ("either", |c, ty| _ = c.contains_variant_either(ty), 9),
    ];
    for (operation, run, shapes) in operations {
        for shape in 0..shapes {
            let count = |n: u32| {
                let mut c = poly_checker();
                let ty = large(&mut c, shape, n);
                steps::scope(|| run(&mut c, ty))
            };
            let (small, big) = (count(1_000), count(10_000));
            println!("{operation} {shape}: {small} {big}");
            assert!(big <= 11 * small, "{operation} {shape}: {small} {big}");
            // The question stops at the first field that says yes.
            assert!(
                small >= 1_000 || (operation, shape) == ("either", 3),
                "{operation} {shape}: {small}"
            );
        }
    }
}

/// `Checker::copy` and `Checker::copy_in` take the steps they took before
/// the operation was built: the numbers were read on the commit before it.
#[test]
fn the_plain_copies_take_the_steps_they_took() {
    let steps: Vec<[u64; 2]> = (0..8)
        .map(|shape| {
            let count = |run: fn(&mut Checker, Ty) -> Ty| {
                let mut c = poly_checker();
                let ty = large(&mut c, shape, 1_000);
                steps::scope(|| _ = run(&mut c, ty))
            };
            [count(Checker::copy), count(Checker::copy_in)]
        })
        .collect();
    let expected = [1001, 1001, 1002, 6, 6002, 0, 6006, 2004].map(|steps| [steps; 2]);
    assert_eq!(steps, expected);
}

/// Programs whose OCaml answer turns on one arm of the copy, one or more an
/// arm, for the slice that types a `switch` and a function (R5b): they
/// CANNOT run through the new checker yet, which types no expression. Until
/// then the table is held to today's checker by
/// `the_programs_answers_are_todays_checkers`.
///
/// Each is a file on its own, ended by `let _: unit = f`, whose error prints
/// the type of `f`; the second text is the start of the error of the
/// compiler built from `compiler/`, white space folded. What each says
/// without its arm was read off that compiler with the one line of
/// ctype.ml:744-873 changed. The third text is what today's checker says
/// where that is something else: it keeps a row variable that is not
/// generic when the row is not opened (section 8.14, "Where today's checker
/// departs"), so two types share it in the sixth program, and the case's
/// `1` does not reach the parameter's type in the ninth.
///
/// Two parts have no program. An object is copied by the ordinary arm in
/// all but name (868), so no answer turns on it: its row says that the type
/// of a field is copied by the same rule. And no program reaches the join
/// (770-774) with `partial`: both callers copy the type with
/// `correct_levels` first (typecore.ml:4056, 4803), and a node it made is in
/// no set.
pub(super) const PROGRAMS: [(&str, &str, Option<&str>); 11] = [
    // A row opened, in a `switch`. Without it: refused at `#C`.
    (
        r##"let f = (x, k: ([< #A | #B] => unit)) => {
  k(x)
  switch x { | #A => 1 | #B => 2 | #C => 3 }
}
"##,
        r##"This has type: (([< #A | #B] as 'a), 'a => unit) => int"##,
        None,
    ),
    // A row opened, in a parameter of a function. Without it: refused at `#C`.
    (
        r##"let f: ([< #A | #B]) => int = (#A | #B | #C) => 1
"##,
        r##"This has type: [< #A | #B] => int"##,
        None,
    ),
    // Each use of a node that is not generic is a variable. Without it:
    // refused at `"a"` against `int`, when the two uses are one variable or
    // the node itself.
    (
        r##"let f = z => {
  let g = (r: [< #A | #B]) => (z, z, r)
  switch g(#A) { | (1, "a", #A) => 1 | (_, _, _) => 2 }
}
"##,
        r##"This pattern matches values of type (int, string, [> #A]) but a pattern was expected which matches values of type (int, int, [< #A | #B])"##,
        None,
    ),
    // A row without a `Reither` field is not opened. Without it: refused at
    // the whole pattern, after `#C` was taken.
    (
        r##"let f = (x: [#A | #B], y: [< #A | #B]) => switch (x, y) { | (#C, #A) => 1 | (#B, _) => 2 | _ => 3 }
"##,
        r##"This pattern matches values of type [? #C] but a pattern was expected which matches values of type [#A | #B]"##,
        None,
    ),
    // A fixed row is not opened. Without it: the pattern's `'a` is bound to
    // `[> ]`.
    (
        r##"let f = (z, o: {"m": 'a. ([< #A | #B] as 'a) => 'a}, x: [< #A | #B]) => switch (z, z, o, x) { | (1, "a", _, #A) => 1 | _ => 2 }
"##,
        r##"This pattern matches values of type (int, string, {"m": 'a. ([< #A | #B] as 'a) => 'a}, [> #A]) but a pattern was expected which matches values of type (int, int, {"m": 'b. ([< #A | #B] as 'b) => 'b}, [< #A | #B])"##,
        None,
    ),
    // A row over a free universal variable is not opened. Without it: the
    // pattern's `#C('a) | #D` is `[> ]`.
    (
        r##"let f = (z, o: {"m": 'a. ('a, [< #C('a) | #D]) => 'a}, x: [< #A | #B]) => switch (z, z, o, x) { | (1, "a", _, #A) => 1 | _ => 2 }
"##,
        r##"This pattern matches values of type (int, string, {"m": 'a. ('a, [< #C('a) | #D]) => 'a}, [> #A]) but a pattern was expected which matches values of type (int, int, {"m": 'a. ('a, [< #C('a) | #D]) => 'a}, [< #A | #B])"##,
        Some(
            r##"This pattern matches values of type (int, string, {"m": 'a. ('a, ([< #C('a) | #D] as 'b)) => 'a}, [> #A]) but a pattern was expected which matches values of type (int, int, {"m": 'a. ('a, 'b) => 'a}, [< #A | #B])"##,
        ),
    ),
    // A node over a free universal variable is kept (here the variable
    // itself). Without it: the compiler stops at an assertion (btype.ml:401).
    (
        r##"let f = (o, x: [< #A | #B]) => {
  let _ = (o: {"m": 'a. ('a, [< #C('a) | #D]) => 'a})
  switch (o, x) { | (p, #A) => p | (p, _) => p }
}
"##,
        r##"This has type: ( {"m": 'a. ('a, ([< #C('a) | #D] as 'b)) => 'a}, [< #A | #B], ) => {"m": 'a. ('a, 'b) => 'a}"##,
        None,
    ),
    // An opened row has no name. Without it: the pattern's row is `[> t]`.
    (
        r##"type t = [#A | #B]
let f = (z, x: [< t], y: [< #A | #B]) => switch (z, z, x, y) { | (1, "a", _, #A) => 1 | _ => 2 }
"##,
        r##"This pattern matches values of type (int, string, [> ], [> #A]) but a pattern was expected which matches values of type (int, int, [< t], [< #A | #B])"##,
        None,
    ),
    // A row that is not opened has a new row variable. Without it: `#A('b)`:
    // the case's `1` does not reach the parameter's type.
    (
        r##"let f = (x, y: [< #A | #B]) => {
  let _ = switch x { | #A(_) => 1 | #B => 2 | _ => 3 }
  let g = () => switch (x, y) { | (#A(1), #A) => 1 | (#A(_), _) => 1 | _ => 2 }
  (g, x)
}
"##,
        r##"This has type: (([> #A(int) | #B] as 'a), [< #A | #B]) => (unit => int, 'a)"##,
        Some(r##"This has type: (([> #A('b) | #B] as 'a), [< #A | #B]) => (unit => int, 'a)"##),
    ),
    // The type of an object's field is copied like any other. Without it:
    // refused at `"a"`, as in the third program.
    (
        r##"let f = (z, o: {..@set "a": int}, x: [< #A | #B]) => switch (z, z, o, x) { | (1, "a", _, #A) => 1 | _ => 2 }
"##,
        r##"This pattern matches values of type (int, string, {..@set "a": int}, [> #A]) but a pattern was expected which matches values of type (int, int, {..@set "a": int}, [< #A | #B])"##,
        None,
    ),
    // No copy: no field reads `Reither`. The control.
    (
        r##"let f = (z, x: [#A | #B]) => switch (z, z, x) { | (1, "a", #A) => 1 | _ => 2 }
"##,
        r##"This pattern matches values of type string but a pattern was expected which matches values of type int"##,
        None,
    ),
];

/// [`PROGRAMS`] against today's checker: OCaml's answer, or the one the
/// table has for it.
#[test]
fn the_programs_answers_are_todays_checkers() {
    use crate::driver::{CompilerOptions, compile_source_in_process};
    for (program, ocaml, todays) in PROGRAMS {
        let source = format!("{program}let _: unit = f\n");
        let options = CompilerOptions::default();
        let registry = crate::cmi::persistent_env::ModuleRegistry::new();
        let result = compile_source_in_process(
            &source, "Case.res", "Case", &options, &registry, false, None,
        );
        let error = format!(
            "{:?}",
            result.err().expect("every program ends in an error")
        );
        let colours = ["\u{1b}[1;31m", "\u{1b}[1;33m", "\u{1b}[0m"];
        let error = colours
            .iter()
            .fold(error, |error, colour| error.replace(colour, ""));
        let text = error.split_whitespace().collect::<Vec<_>>().join(" ");
        let expected = todays.unwrap_or(ocaml);
        assert!(text.contains(expected), "{program}\n{text}\n{expected}");
    }
}
