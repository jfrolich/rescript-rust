//! The tests the reviews of the kernel left owed, closed with the debts of
//! the kernel (CHECKER_REWRITE.md 8.15).

use super::graph::{CONSTR, GENERIC, Mode, NONE, Ty};
use super::r3_tests::{
    INT, T, Tag, assert_poly_left, cell, checker, constr_at, extended_at, field_at, poly_checker,
    poly_of, slot_of, tuple_at, univar_at, var_at, variant_at,
};
use super::segment::{ExtraDescriptor, Range};
use super::steps;
use super::unify::{Checker, PairSet};

/// `M.t#row` of the hand-made table below; its fixed row type is `T`.
const T_ROW: u32 = 11;

/// `has_fixed_row` (compiler/ml/subst.ml:152-166, PR#7348): a variant or an
/// object whose row ends in `M.t#row<a, b>` is copied as `M.t<a, b>`, with
/// the arguments themselves; `T_ROW` alone is copied as a constructor
/// (`not (is_Tconstr ty)`), and without the table's entry the variant is
/// copied as one. The row's end is found through a chain of two variant
/// nodes, a link and two fields. A use of the variant twice is one copy.
///
/// The table is made by hand: `TypeTable::set_row_owner` has no caller
/// until R6b builds fixed row types.
#[test]
fn a_type_with_a_fixed_row_is_copied_as_its_name() {
    for known in [true, false] {
        let mut c = checker(Mode::Success);
        if known {
            c.types.set_row_owner(T_ROW, T);
        }
        let (a, b) = (constr_at(&mut c, 2, INT, &[]), var_at(&mut c, 2));
        let end = constr_at(&mut c, 2, T_ROW, &[a, b]);
        let int = constr_at(&mut c, 2, INT, &[]);
        let inner = variant_at(&mut c, 2, &[("B", Tag::Present(None))], end, true, NONE);
        let link = var_at(&mut c, 2);
        c.g.link(link, inner);
        let tag = ("A", Tag::Present(Some(int)));
        let variant = variant_at(&mut c, 2, &[tag], link, true, NONE);
        let mut fields = end;
        for label in ["y", "x"] {
            let cell = cell(&mut c, false);
            fields = field_at(&mut c, 2, label, cell, int, fields);
        }
        let object = extended_at(&mut c, 2, ExtraDescriptor::Object, &[fields]);
        let source = tuple_at(&mut c, 2, &[variant, object, variant, end]);
        let copy = c.duplicate_type(source);
        let slots: [Ty; 4] = std::array::from_fn(|at| slot_of(&mut c, copy, at as u32));
        assert_eq!(slots[0], slots[2]);
        let named = |c: &Checker, ty: Ty| {
            let node = c.g.nodes[ty.0 as usize];
            (node.head == CONSTR | 2 << 8).then(|| {
                assert_eq!(
                    (node.level, c.g.lists[node.b as usize]),
                    (GENERIC, Ty(NONE))
                );
                let first = node.b as usize + 1;
                (node.a, [c.g.lists[first], c.g.lists[first + 1]])
            })
        };
        // `tl`, not `List.map (typexp_rec s) tl`: `a` is not copied.
        let expected = known.then_some((T, [a, b]));
        let (end, arguments) = named(&c, slots[3]).expect("a constructor");
        assert_eq!((end, arguments[1]), (T_ROW, b));
        assert_ne!(arguments[0], a);
        assert_eq!(named(&c, slots[0]), expected, "the variant");
        assert_eq!(named(&c, slots[1]), expected, "the object");
    }
}

/// The two copies of the name of a row and of a constructor's memo:
/// `copy_row` maps the arguments of the name (compiler/ml/btype.ml:381-384)
/// and `Subst` keeps the mapped list (subst.ml:215-222): an argument that is
/// a node is the copy the row's tag has too, a variable is itself
/// (subst.ml:135-143). A constructor's copy has an empty memo
/// (`ref Mnil`, subst.ml:172; ctype.ml:795-799) whatever the source's holds.
#[test]
fn a_copy_has_the_name_arguments_and_no_memo_of_its_source() {
    for generic_copy in [false, true] {
        let mut c = checker(Mode::Success);
        let level = if generic_copy { GENERIC } else { 2 };
        let x = var_at(&mut c, 2);
        let node = constr_at(&mut c, level, T, &[]);
        let expansion = constr_at(&mut c, level, INT, &[]);
        let memo = c.g.nodes[node.0 as usize].b;
        c.g.lists[memo as usize] = expansion;
        let more = var_at(&mut c, level);
        let tag = ("A", Tag::Present(Some(node)));
        let source = variant_at(&mut c, level, &[tag], more, false, T);
        // `as T<node, x>`: the arguments follow the slots of the row.
        let row = c.extras.variants.last_mut().unwrap();
        row.name_arguments = Range { start: 2, len: 2 };
        let old = c.g.nodes[source.0 as usize];
        let b = c.g.lists.len() as u32;
        for at in 0..2 {
            c.g.lists.push(c.g.lists[(old.b + at) as usize]);
        }
        c.g.lists.extend([node, x]);
        c.g.nodes[source.0 as usize].b = b;
        c.g.nodes[source.0 as usize].head += 2 << 8;
        let copy = if generic_copy {
            c.copy(source)
        } else {
            c.duplicate_type(source)
        };
        let copied = c.g.nodes[copy.0 as usize];
        let ExtraDescriptor::Variant(row) = c.extras.descriptors[copied.a as usize] else {
            panic!("a variant");
        };
        let row = c.extras.variants[row as usize];
        assert_eq!((row.name, row.name_arguments.len), (T, 2));
        let first = (copied.b + row.name_arguments.start) as usize;
        let arguments = [c.g.lists[first], c.g.lists[first + 1]];
        assert_eq!(arguments, [slot_of(&mut c, copy, 0), x]);
        assert_ne!(arguments[0], node);
        let argument = c.g.nodes[arguments[0].0 as usize];
        assert_eq!((argument.a, c.g.lists[argument.b as usize]), (T, Ty(NONE)));
    }
}

/// `PairSet::empty`: after one relation of 10,000 pairs the relations of one
/// pair do not clear its table each; relations of one size keep theirs.
#[test]
fn a_large_table_of_pairs_is_given_back() {
    let mut set = PairSet::default();
    let fill = |set: &mut PairSet, n: u64| set.keys.extend(0..n);
    fill(&mut set, 10_000);
    set.empty();
    let large = set.keys.capacity();
    assert!(large >= 10_000, "kept for a relation of its size");
    fill(&mut set, 10_000);
    assert_eq!(set.keys.capacity(), large);
    set.empty();
    fill(&mut set, 1);
    set.empty();
    assert!(set.keys.is_empty() && set.keys.capacity() <= 256);
}

/// `conflicts` (compiler/ml/ctype.ml:1046) asked n times below one binder is
/// one walk: `'a. o`, `o = (p, 'a)`, `p = 'u. T0`, `T_i = (T_(i+1), 'u, o)`.
/// `'u` is free in no `o` (its binder stops it, 699), so each `T_i` of the
/// copy has the copy of `o`. A walk a question is n squared.
#[test]
fn ten_thousand_questions_below_one_binder_are_one_walk() {
    let run = |n: u32| -> u64 {
        let mut c = poly_checker();
        let (a, u) = (univar_at(&mut c, 1), univar_at(&mut c, 1));
        let hole = var_at(&mut c, 1);
        let mut body = constr_at(&mut c, 1, INT, &[]);
        for _ in 0..n {
            body = tuple_at(&mut c, 1, &[body, u, hole]);
        }
        let p = poly_of(&mut c, 1, body, &[u]);
        let o = tuple_at(&mut c, 1, &[p, a]);
        c.g.link(hole, o);
        let poly = poly_of(&mut c, 1, o, &[a]);
        let mut copy = poly;
        let count = steps::scope(|| copy = c.instance_poly(false, false, poly, &mut Vec::new()));
        let copy = c.g.repr(copy);
        let p = slot_of(&mut c, copy, 0);
        let u = slot_of(&mut c, p, 1);
        let mut at = slot_of(&mut c, p, 0);
        for _ in 0..n {
            assert_eq!([slot_of(&mut c, at, 1), slot_of(&mut c, at, 2)], [u, copy]);
            at = slot_of(&mut c, at, 0);
        }
        assert_poly_left(&c);
        count
    };
    let (small, large) = (run(1_000), run(10_000));
    println!("{small} {large}");
    assert!(small >= 1_000 && large <= 11 * small, "{small} {large}");
}

/// A universal variable is not free above ANY type that binds it
/// (compiler/ml/ctype.ml:699), not only above the one just entered:
/// `'a. o`, `o = (p, 'a, q)`, `p = 'u. ('u, o)`, `q = 'u. ('u, 'a)` with one
/// `'u`. It is free in no `o`, so the copy closes on itself. A climb that
/// stops at `p` alone reaches `o` through `q`, and the copy does not end.
#[test]
fn a_variable_two_types_bind_is_free_above_neither() {
    let mut c = poly_checker();
    let (a, u) = (univar_at(&mut c, 1), univar_at(&mut c, 1));
    let hole = var_at(&mut c, 1);
    let below_p = tuple_at(&mut c, 1, &[u, hole]);
    let p = poly_of(&mut c, 1, below_p, &[u]);
    let below_q = tuple_at(&mut c, 1, &[u, a]);
    let q = poly_of(&mut c, 1, below_q, &[u]);
    let o = tuple_at(&mut c, 1, &[p, a, q]);
    c.g.link(hole, o);
    let poly = poly_of(&mut c, 1, o, &[a]);
    let copy = c.instance_poly(false, false, poly, &mut Vec::new());
    let copy = c.g.repr(copy);
    let p = slot_of(&mut c, copy, 0);
    let below = slot_of(&mut c, p, 0);
    assert_eq!(slot_of(&mut c, below, 1), copy);
    assert_poly_left(&c);
}
