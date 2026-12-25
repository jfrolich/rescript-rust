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

/// The seed of the last plan on which today's checker departs from OCaml in
/// a unification of the case; the copy is not involved (it differs with
/// `Op::Copy` in its place). `n1 := .. n1 ..` below a row, and a generic `n1`
/// lowered below its scope: the inner `n1` of the expansion is linked to the
/// expansion its memo has (compiler/ml/ctype.ml:595-604, 1190-1205) and the
/// lowering ends; today's checker refuses.
///
/// Before it one where the copy meets a constructor without arguments whose
/// expansion is known, for the very node it is copying: OCaml's copy is a link
/// to that node (`find_repr`, compiler/ml/ctype.ml:780-782), the new checker's
/// too; today's makes a second node of the same closed type.
///
/// Between them one with two variants `[#A(int) | 'p]` over one universal row
/// variable, which OCaml's copy and today's make one node and the new checker
/// leaves two: `Checker::copy_refs` notes no pair for a row without a
/// `Reither` field (`Extras::row_pairs`). Such a row has no reference that the
/// two could disagree on, so nothing but the node count tells them apart.
const DIFFERS: [u64; 3] = [36_000_190, 146_000_504, 35_000_150];

/// The copy, `correct_levels` and the question against today's checker,
/// (`differential::old_partial`): equal up to renaming, with the sharing of nodes, cells and references, and levels.
/// The seeds are fixed, so the counts are exact; each arm at least 200
/// times. [`DIFFERS`] differ, before or after the copy.
#[test]
fn generated_schemes_agree_with_todays_checker() {
    arms::take();
    let mut differ = Vec::new();
    for (plan, programs) in PLANS.into_iter().zip([150, 150, 150, 80]) {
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
        .filter(|(_, seed, _)| !DIFFERS.contains(seed))
        .map(|(_, _, report)| report.as_str())
        .collect::<Vec<_>>();
    assert!(seeds == DIFFERS, "{seeds:?}\n{}", unknown.join("\n"));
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

/// `f(#A)` of `let f = (x: [< #A(int) | #B]) => (x, x)`, by each way a scheme
/// is copied: the result has one variant for the row variable, so both parts
/// have `#A` (ctype.ml:803-812, subst.ml:183-189). The pair is made as in the
/// program: two copies of an annotation over a row variable that is not
/// generic yet.
#[test]
fn a_tag_given_to_one_variant_of_a_pair_is_in_the_other() {
    type Way = fn(&mut Checker, Ty) -> Ty;
    let ways: [(&str, Way); 6] = [
        ("copy", |c, ty| c.copy(ty)),
        ("levels", |c, ty| {
            let levels = c.duplicate_type(ty);
            c.copy(levels)
        }),
        ("partial", |c, ty| c.instance_partial(ty)),
        ("template", |c, ty| {
            c.merge_row_pairs(&[ty], false);
            let template = c.g.capture(ty);
            c.instance(template)
        }),
        ("label", |c, ty| {
            let mut vars = Vec::new();
            let own = univar_at(c, GENERIC);
            let body = tuple_at(c, GENERIC, &[ty, own]);
            let poly = poly_of(c, GENERIC, body, &[own]);
            let body = c.instance_poly(false, false, poly, &mut vars);
            slot_of(c, body, 0)
        }),
        ("twice", |c, ty| {
            _ = c.copy(ty);
            c.copy(ty)
        }),
    ];
    for (way, copy) in ways {
        let mut c = poly_checker();
        // The copies are inside the binding that is generalized.
        c.g.level = 3;
        let more = var_at(&mut c, 3);
        // `drop_either` is not in play: an open row is never opened.
        let annotation = row(&mut c, GENERIC, true, more, false, NONE);
        assert!(!c.extras.row_pairs);
        let (first, second) = (c.copy(annotation), c.copy(annotation));
        assert!(c.extras.row_pairs, "{way}");
        assert_ne!(c.g.repr(first), c.g.repr(second));
        let scheme = tuple_at(&mut c, 3, &[first, second]);
        c.g.level = 2;
        c.generalize(scheme);
        let before = [shape(&mut c, first), shape(&mut c, second)];
        c.g.level = 3;
        let copied = copy(&mut c, scheme);
        assert_eq!([shape(&mut c, first), shape(&mut c, second)], before);
        let (rest, int) = (var_at(&mut c, 3), constr_at(&mut c, 3, INT, &[]));
        let tag = [("A", Tag::Present(Some(int)))];
        let argument = variant_at(&mut c, 3, &tag, rest, false, NONE);
        let one = slot_of(&mut c, copied, 0);
        c.unify(one, argument).unwrap();
        let two = slot_of(&mut c, copied, 1);
        assert_eq!(shape(&mut c, two), "[A() B | ']", "{way}");
        assert_eq!(c.g.repr(one), two, "{way}");
        // The instance of a template has the scheme's own reference until R6b
        // builds the bit of decision 36; no unit gets there before.
        if way != "template" {
            assert_eq!(
                [shape(&mut c, first), shape(&mut c, second)],
                before,
                "{way}"
            );
        }
    }
}

/// Two variants over one row variable are one, generic or not. What the walk
/// leaves alone: two over one `Tnil`, and a variant whose own chain has the
/// first one, which a link would close to a cycle.
#[test]
fn a_pair_is_linked_only_where_a_copy_makes_one_variant() {
    let mut c = checker(Mode::Success);
    c.extras.row_pairs = true;
    let nil = extended_at(&mut c, GENERIC, ExtraDescriptor::Nil, &[]);
    let low = var_at(&mut c, 1);
    let end = var_at(&mut c, GENERIC);
    let pair = |c: &mut Checker, more| [0, 1].map(|_| row(c, GENERIC, true, more, false, NONE));
    let [n1, n2] = pair(&mut c, nil);
    let [l1, l2] = pair(&mut c, low);
    let [inner, twin] = pair(&mut c, end);
    let outer = variant_at(&mut c, GENERIC, &[("C", Tag::Present(None))], inner, false, NONE);
    for order in [[inner, outer, twin], [outer, inner, twin]] {
        let mut slots = vec![n1, n2, l1, l2];
        slots.extend(order);
        let scheme = tuple_at(&mut c, GENERIC, &slots);
        c.merge_row_pairs(&[scheme], false);
        for ty in [n1, n2, l1, inner, outer] {
            assert_eq!(c.g.repr(ty), ty);
        }
        assert_eq!(c.g.repr(l2), l1);
        assert_eq!(c.g.repr(twin), order[0]);
        // The next order starts from three variants again.
        c.g.nodes[twin.0 as usize] = c.g.nodes[inner.0 as usize];
    }
}

/// A `Reither` field below the argument of an INNER row of a chain is found.
#[test]
fn the_question_reads_below_an_inner_row() {
    let mut c = checker(Mode::Success);
    let (end, more) = (var_at(&mut c, GENERIC), var_at(&mut c, GENERIC));
    let below = variant_at(&mut c, GENERIC, &[("X", Tag::Either(true, None, false))], end, true, NONE);
    let inner = variant_at(&mut c, GENERIC, &[("A", Tag::Present(Some(below)))], more, false, NONE);
    let outer = variant_at(&mut c, GENERIC, &[("B", Tag::Present(None))], inner, false, NONE);
    assert!(c.contains_variant_either(outer));
}

/// An opened row keeps the tags it says are absent (`not_reither`,
/// ctype.ml:856): only the `Reither` ones go.
#[test]
fn an_opened_row_keeps_its_absent_tags() {
    let mut c = checker(Mode::Success);
    let more = var_at(&mut c, GENERIC);
    let tags = [("A", Tag::Either(true, None, false)), ("X", Tag::Absent)];
    let source = variant_at(&mut c, GENERIC, &tags, more, true, NONE);
    let copy = c.instance_partial(source);
    let (tags, row, _) = read_row(&mut c, copy);
    assert!(!row.closed);
    let kinds: Vec<_> = tags.iter().map(|(name, field)| (name.as_str(), field.kind)).collect();
    assert_eq!(kinds, [("X", super::segment::RowFieldKind::Absent)]);
}

/// A copied variable has no name (`Tvar _ -> Tvar None`, btype.ml:510), and
/// so has the one that stands for a forgotten node.
#[test]
fn a_copied_variable_has_no_name() {
    let mut c = checker(Mode::Success);
    let named = name(&mut c, "a");
    let of = [GENERIC, 1].map(|level| {
        let var = var_at(&mut c, level);
        c.g.nodes[var.0 as usize].a = named;
        var
    });
    let scheme = tuple_at(&mut c, GENERIC, &of);
    let copy = c.instance_partial(scheme);
    for at in [0, 1] {
        let var = slot_of(&mut c, copy, at);
        assert_eq!(c.g.nodes[var.0 as usize].a, NONE);
    }
}

/// A reference the copy shares with its source is at the level of the
/// source's row variable: the source's own later copies share it too.
#[test]
fn a_shared_reference_has_the_level_of_the_row_variable() {
    let mut c = checker(Mode::Success);
    let more = var_at(&mut c, 1);
    let source = row(&mut c, GENERIC, true, more, false, NONE);
    let copy = c.instance_partial(source);
    let end = |c: &mut Checker, ty| read_row(c, ty).0[0].1.end;
    let reference = end(&mut c, copy);
    assert_eq!(end(&mut c, source), reference);
    assert_eq!(c.g.nodes[reference.0 as usize].level, 1);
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
    // A row variable that is a member: the copy's is made by `newty` (826),
    // which joins nothing.
    let more = var_at(&mut c, GENERIC);
    let variant = row(&mut c, GENERIC, false, more, false, NONE);
    c.add_instances(CASE, &[more]);
    let copy = c.instance_partial(variant);
    let end = read_row(&mut c, copy).2;
    assert_ne!(c.instance_level(end), CASE);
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
    let operations: [(&str, Run, u32); 5] = [
        ("copy", |c, ty| assert_ne!(c.instance_partial(ty), ty), 9),
        ("levels", |c, ty| assert_ne!(c.duplicate_type(ty), ty), 8),
        (
            "levels, pairs",
            |c, ty| {
                c.extras.row_pairs = true;
                assert_ne!(c.duplicate_type(ty), ty)
            },
            8,
        ),
        (
            "pairs",
            |c, ty| {
                c.extras.row_pairs = true;
                c.merge_row_pairs(&[ty], false)
            },
            9,
        ),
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
            // The question stops at the first field that says yes, and a type
            // that is not generic has no pair to merge.
            assert!(
                small >= 1_000 || matches!((operation, shape), ("either", 3) | ("pairs", 5)),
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
/// ctype.ml:744-873 changed.
///
/// Two parts have no program. An object is copied by the ordinary arm in
/// all but name (868), so no answer turns on it: its row says that the type
/// of a field is copied by the same rule. And no program reaches the join
/// (770-774) with `partial`: both callers copy the type with
/// `correct_levels` first (typecore.ml:4056, 4803), and no node or variable of
/// its result is in a set (8.14, "The join").
pub(super) const PROGRAMS: [(&str, &str); 11] = [
    // A row opened, in a `switch`. Without it: refused at `#C`.
    (
        r##"let f = (x, k: ([< #A | #B] => unit)) => {
  k(x)
  switch x { | #A => 1 | #B => 2 | #C => 3 }
}
"##,
        r##"This has type: (([< #A | #B] as 'a), 'a => unit) => int"##,
    ),
    // A row opened, in a parameter of a function. Without it: refused at `#C`.
    (
        r##"let f: ([< #A | #B]) => int = (#A | #B | #C) => 1
"##,
        r##"This has type: [< #A | #B] => int"##,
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
    ),
    // A row without a `Reither` field is not opened. Without it: refused at
    // the whole pattern, after `#C` was taken.
    (
        r##"let f = (x: [#A | #B], y: [< #A | #B]) => switch (x, y) { | (#C, #A) => 1 | (#B, _) => 2 | _ => 3 }
"##,
        r##"This pattern matches values of type [? #C] but a pattern was expected which matches values of type [#A | #B]"##,
    ),
    // A fixed row is not opened. Without it: the pattern's `'a` is bound to
    // `[> ]`.
    (
        r##"let f = (z, o: {"m": 'a. ([< #A | #B] as 'a) => 'a}, x: [< #A | #B]) => switch (z, z, o, x) { | (1, "a", _, #A) => 1 | _ => 2 }
"##,
        r##"This pattern matches values of type (int, string, {"m": 'a. ([< #A | #B] as 'a) => 'a}, [> #A]) but a pattern was expected which matches values of type (int, int, {"m": 'b. ([< #A | #B] as 'b) => 'b}, [< #A | #B])"##,
    ),
    // A row over a free universal variable is not opened. Without it: the
    // pattern's `#C('a) | #D` is `[> ]`.
    (
        r##"let f = (z, o: {"m": 'a. ('a, [< #C('a) | #D]) => 'a}, x: [< #A | #B]) => switch (z, z, o, x) { | (1, "a", _, #A) => 1 | _ => 2 }
"##,
        r##"This pattern matches values of type (int, string, {"m": 'a. ('a, [< #C('a) | #D]) => 'a}, [> #A]) but a pattern was expected which matches values of type (int, int, {"m": 'a. ('a, [< #C('a) | #D]) => 'a}, [< #A | #B])"##,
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
    ),
    // An opened row has no name. Without it: the pattern's row is `[> t]`.
    (
        r##"type t = [#A | #B]
let f = (z, x: [< t], y: [< #A | #B]) => switch (z, z, x, y) { | (1, "a", _, #A) => 1 | _ => 2 }
"##,
        r##"This pattern matches values of type (int, string, [> ], [> #A]) but a pattern was expected which matches values of type (int, int, [< t], [< #A | #B])"##,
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
    ),
    // The type of an object's field is copied like any other. Without it:
    // refused at `"a"`, as in the third program.
    (
        r##"let f = (z, o: {..@set "a": int}, x: [< #A | #B]) => switch (z, z, o, x) { | (1, "a", _, #A) => 1 | _ => 2 }
"##,
        r##"This pattern matches values of type (int, string, {..@set "a": int}, [> #A]) but a pattern was expected which matches values of type (int, int, {..@set "a": int}, [< #A | #B])"##,
    ),
    // No copy: no field reads `Reither`. The control.
    (
        r##"let f = (z, x: [#A | #B]) => switch (z, z, x) { | (1, "a", #A) => 1 | _ => 2 }
"##,
        r##"This pattern matches values of type string but a pattern was expected which matches values of type int"##,
    ),
];

/// [`PROGRAMS`] against today's checker: OCaml's answer.
#[test]
fn the_programs_answers_are_todays_checkers() {
    use crate::driver::{CompilerOptions, compile_source_in_process};
    for (program, ocaml) in PROGRAMS {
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
        assert!(text.contains(ocaml), "{program}\n{text}\n{ocaml}");
    }
}
