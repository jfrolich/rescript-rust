//! Acceptance tests of R3 (CHECKER_REWRITE.md, "R3 as designed"). The tests
//! on the old checker run today; the tests on the new graph are ignored
//! until the slice named in their `ignore` builds what they call. A builder
//! removes the `ignore` and changes nothing else in a test.
//!
//! The new-graph tests build nodes by hand and make the calls the walk will
//! make (R5), in OCaml's order: an application unifies the argument's type
//! with the parameter's (`unify env actual expected`).

use std::sync::Arc;

use super::differential::{Fault, Op, Tier, compare, compile};
use super::expand::{ABBREV, ALIAS, ExpandMode, INHERITS, Manifest, Scope, TypeInfo};
use super::graph::{ARROW, CONSTR, GENERIC, Graph, LINK, Mode, NONE, Node, Param, TUPLE, Ty, VAR};
use super::steps;
use super::template::Template;
use super::Declined;
use super::unify::{Checker, Clash};

// Type indices of the hand-built declaration table.
pub(super) const INT: u32 = 0;
pub(super) const STRING: u32 = 1;
const UNIT: u32 = 2;
/// `type myint = int`
const MYINT: u32 = 3;
/// `type a = int`
const A: u32 = 4;
/// `type b = int`
const B: u32 = 5;
/// `type phantom<'a> = int`
const PHANTOM: u32 = 6;
/// `type cb = int => unit`
const CB: u32 = 7;
/// `type r = {n: int, m: int}`
const R: u32 = 8;
/// `type box<'a> = {value: 'a, count: myint}`
const BOX: u32 = 9;
/// `module M = { type t }`
pub(super) const T: u32 = 10;
/// `module N = M`: `N.t`
const NT: u32 = 11;
/// `type pa<'x> = ('x, int)`
const PA: u32 = 12;
/// `type pb<'x> = ('x, int)`
const PB: u32 = 13;
const TYPES: usize = 14;

pub(super) fn var_at(c: &mut Checker, level: u32) -> Ty {
    let serial = c.g.nodes.len() as u32;
    c.g.push(Node {
        head: VAR,
        level,
        a: NONE,
        b: serial,
    })
}

pub(super) fn constr_at(c: &mut Checker, level: u32, ty: u32, args: &[Ty]) -> Ty {
    let b = c.g.lists.len() as u32;
    c.g.lists.push(Ty(NONE));
    c.g.lists.extend_from_slice(args);
    c.g.push(Node {
        head: CONSTR | (args.len() as u32) << 8,
        level,
        a: ty,
        b,
    })
}

pub(super) fn tuple_at(c: &mut Checker, level: u32, elements: &[Ty]) -> Ty {
    let b = c.g.lists.len() as u32;
    c.g.lists.extend_from_slice(elements);
    c.g.push(Node {
        head: TUPLE | (elements.len() as u32) << 8,
        level,
        a: 0,
        b,
    })
}

pub(super) fn arrow_at(c: &mut Checker, level: u32, params: &[Ty], result: Ty) -> Ty {
    let b = c.g.params.len() as u32;
    for &ty in params {
        c.g.params.push(Param {
            ty,
            label: NONE,
            loc: NONE,
        });
    }
    c.g.push(Node {
        head: ARROW | (params.len() as u32) << 8,
        level,
        a: result.0,
        b,
    })
}

/// A variable, a constructor, a tuple, an arrow at the current level.
fn var(c: &mut Checker) -> Ty {
    let level = c.g.level;
    var_at(c, level)
}
pub(super) fn constr(c: &mut Checker, ty: u32, args: &[Ty]) -> Ty {
    let level = c.g.level;
    constr_at(c, level, ty, args)
}
fn tuple(c: &mut Checker, elements: &[Ty]) -> Ty {
    let level = c.g.level;
    tuple_at(c, level, elements)
}
fn arrow(c: &mut Checker, params: &[Ty], result: Ty) -> Ty {
    let level = c.g.level;
    arrow_at(c, level, params, result)
}

/// Declare `type_index` as an abbreviation with these generic parameter
/// nodes and this generic body: one template of the tuple
/// `(params.., body)`, as bridge/from_old.rs publishes a declaration.
fn abbreviation(c: &mut Checker, type_index: u32, params: &[Ty], body: Ty) {
    let mut roots = params.to_vec();
    roots.push(body);
    let scheme = tuple_at(c, GENERIC, &roots);
    let template = c.g.capture(scheme);
    // Right after a capture the forwarding row of a captured node holds its
    // template reference (tc/template.rs, `capture_ref`).
    let first = c.types.roots.len() as u32;
    for &param in params {
        let reference = Ty(c.g.forward[param.0 as usize].target);
        c.types.roots.push(reference);
    }
    let body = Ty(c.g.forward[body.0 as usize].target);
    let manifest = c.types.manifests.len() as u32;
    c.types.manifests.push(Manifest {
        template,
        params: first,
        body,
    });
    c.types.rows[type_index as usize] = TypeInfo {
        manifest,
        scope: Scope::NONE,
        newtype: NONE,
        arity: params.len() as u16,
        flags: ABBREV,
        reserved: 0,
    };
}

/// A checker at level 2 (inside one definition) with the declarations above.
pub(super) fn checker(mode: Mode) -> Checker {
    let graph = Graph {
        mode,
        ..Graph::default()
    };
    let mut c = Checker::new(graph, Default::default());
    c.types.rows = vec![
        TypeInfo {
            manifest: NONE,
            scope: Scope::NONE,
            newtype: NONE,
            arity: 0,
            flags: 0,
            reserved: 0,
        };
        TYPES
    ];
    for (ty, arity) in [(PHANTOM, 1), (BOX, 1), (PA, 1), (PB, 1)] {
        c.types.rows[ty as usize].arity = arity;
    }
    for ty in [MYINT, A, B] {
        let body = constr_at(&mut c, GENERIC, INT, &[]);
        abbreviation(&mut c, ty, &[], body);
    }
    let param = var_at(&mut c, GENERIC);
    let body = constr_at(&mut c, GENERIC, INT, &[]);
    abbreviation(&mut c, PHANTOM, &[param], body);
    let int = constr_at(&mut c, GENERIC, INT, &[]);
    let unit = constr_at(&mut c, GENERIC, UNIT, &[]);
    let body = arrow_at(&mut c, GENERIC, &[int], unit);
    abbreviation(&mut c, CB, &[], body);
    for ty in [PA, PB] {
        let param = var_at(&mut c, GENERIC);
        let int = constr_at(&mut c, GENERIC, INT, &[]);
        let body = tuple_at(&mut c, GENERIC, &[param, int]);
        abbreviation(&mut c, ty, &[param], body);
    }
    c.types.rows[NT as usize] = TypeInfo {
        manifest: T,
        scope: Scope::NONE,
        newtype: NONE,
        arity: 0,
        flags: ALIAS,
        reserved: 0,
    };
    c.g.begin_def();
    c
}

/// The type index in the representative of `ty`: the name it prints with (O1).
fn path(c: &mut Checker, ty: Ty) -> u32 {
    let ty = c.g.repr(ty);
    let node = c.g.nodes[ty.0 as usize];
    assert_eq!(node.tag(), CONSTR, "representative is not a constructor");
    node.a
}

/// A template of a generic scheme built by `build` one level up.
fn scheme(c: &mut Checker, build: impl FnOnce(&mut Checker) -> Ty) -> Template {
    c.g.begin_def();
    let root = build(c);
    c.g.end_def();
    c.g.generalize(root);
    c.g.capture(root)
}

/// The i-th child of a tuple or the i-th argument of a constructor.
fn child(c: &mut Checker, ty: Ty, index: u32) -> Ty {
    let ty = c.g.repr(ty);
    let node = c.g.nodes[ty.0 as usize];
    let first = node.b + u32::from(node.tag() == CONSTR);
    c.g.lists[(first + index) as usize]
}

// ---------------------------------------------------------------------------
// On the old checker, today: the evidence of decisions 1 to 3.
// ---------------------------------------------------------------------------

/// The canonical signature the old checker publishes for a program.
fn old_signature(source: &str) -> String {
    let program = compile(source.to_string());
    let ctx = crate::types::context::TypeContext::new(Arc::new(crate::context::IdGenerator::new()));
    let unit = crate::cmi::portable_types::internalize_pers_struct(program.unit.clone(), &ctx);
    crate::types::canonical_sig::canonical_signature(&ctx, "Case", &unit.ps_sig, None, None)
}

fn assert_lines(signature: &str, lines: &[&str]) {
    for line in lines {
        assert!(
            signature.lines().any(|found| found == *line),
            "missing line\n{line}\nin\n{signature}"
        );
    }
}

/// Decision 3 (O11). The memo of nullary abbreviations shows in a canonical
/// signature: after one application of `f`, a later instance of `f` in the
/// same definition has both its `N.t` (and `a`) nodes linked to the result
/// node of the first instance (`@3`). Without an application nothing is
/// shared, and an abbreviation with an argument is never shared.
#[test]
fn old_checker_nullary_memo_shows_in_the_canonical_signature() {
    let signature = old_signature(
        "module M = { type t }\nmodule N = M\n\
         let f = (x: N.t) => x\n\
         let twice = j => (f(j), f)\n\
         let noapp = (f, f)\n\
         let twoapps = (j, k) => (f(j), f(k))\n\
         type a = int\n\
         let fa = (x: a) => x\n\
         let twicea = j => (fa(j), fa)\n\
         let noappa = (fa, fa)\n\
         type p<'x> = ('x, int)\n\
         let fp = (x: p<string>) => x\n\
         let twicep = j => (fp(j), fp)\n",
    );
    assert_lines(
        &signature,
        &[
            "value twice: &0((&1(N.t)) => &2(tuple(&3(N.t), &4((@3) => @3))))",
            "value noapp: &0(tuple(&1((&2(N.t)) => &3(N.t)), &4((&5(N.t)) => &6(N.t))))",
            "value twoapps: &0((&1(N.t), &2(N.t)) => &3(tuple(@2, @2)))",
            "value twicea: &0((&1(a)) => &2(tuple(&3(a), &4((@3) => @3))))",
            "value noappa: &0(tuple(&1((&2(a)) => &3(a)), &4((&5(a)) => &6(a))))",
            "value twicep: &0((&1(p<&2(string)>)) => &3(tuple(&4(p<&5(string)>), &6((&7(p<&8(string)>)) => &9(p<&10(string)>)))))",
        ],
    );
}

/// Decision 2 (the abbreviation case of O5). Unifying a node of one
/// abbreviation with a node of another leaves two nodes with two names: the
/// result of `same(x, y)` is named by its first argument and the other
/// argument keeps its own name, in both orders, for nullary and for
/// parameterised abbreviations. A plain node unified with an abbreviation
/// takes the abbreviation's name in both orders (fixture 1).
#[test]
fn old_checker_abbreviation_pair_keeps_two_nodes() {
    let signature = old_signature(
        "type a = int\ntype b = int\n\
         type pa<'x> = ('x, int)\ntype pb<'x> = ('x, int)\n\
         let same = (x, y) => if true { x } else { y }\n\
         let nullary = (x: a, y: b) => (same(x, y), x, y)\n\
         let nullary_rev = (x: a, y: b) => (same(y, x), x, y)\n\
         let param = (x: pa<string>, y: pb<string>) => (same(x, y), x, y)\n\
         let param_rev = (x: pa<string>, y: pb<string>) => (same(y, x), x, y)\n\
         let plain = (x: a, y: int) => (same(x, y), x, y)\n\
         let plain_rev = (x: a, y: int) => (same(y, x), x, y)\n",
    );
    assert_lines(
        &signature,
        &[
            "value nullary: &0((&1(a), &2(b)) => &3(tuple(&4(a), @4, &5(b))))",
            "value nullary_rev: &0((&1(a), &2(b)) => &3(tuple(&4(b), &5(a), @4)))",
            "value param: &0((&1(pa<&2(string)>), &3(pb<&4(string)>)) => &5(tuple(&6(pa<&7(string)>), &8(pa<&9(string)>), &10(pb<&11(string)>))))",
            "value param_rev: &0((&1(pa<&2(string)>), &3(pb<&4(string)>)) => &5(tuple(&6(pb<&7(string)>), &8(pa<&9(string)>), &10(pb<&11(string)>))))",
            "value plain: &0((&1(a), &2(int)) => &3(tuple(&4(a), @4, &5(int))))",
            "value plain_rev: &0((&1(a), &2(int)) => &3(tuple(&4(a), @4, &5(int))))",
        ],
    );
}

/// The program of decision 1: positions that are one node in the exporter,
/// positions that are equal but two nodes, and a scheme with both.
const SHARING: &str = "let dup = x => (x, x)\n\
    let two = (1, 2)\n\
    type a = int\n\
    let pair = (x: a) => (x, x)\n\
    external both: ('a, 'a, int, int) => ('a, int) = \"both\"\n";

/// Decision 1. An instance built from a segment shares exactly the nodes
/// the old checker's instance of the same value shares: for every value,
/// two instances are compared in the harness's form, which numbers shared
/// nodes. `dup`'s components are one node, `two`'s are two.
#[test]
fn instance_from_a_segment_shares_what_the_old_instance_shares() {
    let program = compile(SHARING.to_string());
    assert_eq!(program.values, ["dup", "two", "pair", "both"]);
    for value in 0..program.values.len() as u16 {
        let ops = [Op::BeginDef, Op::Instance(value), Op::Instance(value)];
        let outcome = compare(u64::from(value), &program, Tier::Kernel, &ops, Fault::None)
            .unwrap_or_else(|report| panic!("{report}"));
        let shares = outcome.form.contains('@');
        // `dup` and `both` have a node at two positions. `two` has two equal
        // nodes, and each use of the annotated `x` of `pair` is a copy (O10).
        assert_eq!(shares, value == 0 || value == 3, "{}", outcome.form);
    }
}

/// The harness's kernel tier found that R1's instance keeps a variable's
/// name where the old checker's drops it (`copy_type_desc`,
/// compiler/ml/btype.ml:510: `Tvar _ as ty -> if keep_names then ty else
/// Tvar None`). Above the kernel tier the form prints names, so this
/// compares them: an instance and a copy of a scheme with named variables.
#[test]
fn instance_drops_variable_names() {
    let program = compile(SHARING.to_string());
    let ops = [Op::BeginDef, Op::Instance(3), Op::EndDef, Op::Generalize(0), Op::Copy(0)];
    let outcome = compare(0, &program, Tier::Expand, &ops, Fault::None)
        .unwrap_or_else(|report| panic!("{report}"));
    assert!(!outcome.form.contains("'a"), "{}", outcome.form);
}

/// The same with the memo-aware instance of R3b.
#[test]
fn memo_aware_instance_shares_what_the_old_instance_shares() {
    let program = compile(SHARING.to_string());
    for value in 0..program.values.len() as u16 {
        let ops = [Op::BeginDef, Op::Instance(value), Op::Instance(value)];
        compare(u64::from(value), &program, Tier::Expand, &ops, Fault::None)
            .unwrap_or_else(|report| panic!("{report}"));
    }
}

// ---------------------------------------------------------------------------
// R3a: variables, structures, the two modes.
// ---------------------------------------------------------------------------

/// `n` one-element tuples around an `int`, all at the current level.
fn chain(c: &mut Checker, n: u32) -> Ty {
    let mut ty = constr(c, INT, &[]);
    for _ in 1..n {
        ty = tuple(c, &[ty]);
    }
    ty
}

/// A tuple of `n` one-element tuples, each around its own `int`:
/// `2n + 1` nodes, no subtree below the root larger than two nodes.
fn wide(c: &mut Checker, n: u32) -> Ty {
    let mut elements = Vec::new();
    for _ in 0..n {
        let int = constr(c, INT, &[]);
        elements.push(tuple(c, &[int]));
    }
    tuple(c, &elements)
}

#[test]
fn unify_of_equal_wide_types_is_linear() {
    let mut c = checker(Mode::Success);
    let (left, right) = (wide(&mut c, 5000), wide(&mut c, 5000));
    let pairs = 10_001;
    let nodes = c.g.nodes.len();
    let count = steps::scope(|| c.unify(&mut NoOutside, left, right).unwrap());
    // Each pair: the pair itself, two pruned level walks, and the
    // occurrence walk of its right side (at most 2 nodes below the root;
    // the root's walk is the whole type once).
    assert!(count <= 8 * pairs, "{count} steps for {pairs} pairs");
    assert_eq!(c.g.nodes.len(), nodes, "unification of equal types makes no node");
    assert_eq!(c.g.repr(left), c.g.repr(right));
    // The link was written left to right (compiler/ml/ctype.ml:2331).
    assert_eq!(c.g.repr(left), right);
    // Again: one link to follow, nothing else.
    assert!(steps::scope(|| c.unify(&mut NoOutside, left, right).unwrap()) <= 1);
    assert!(c.g.trail.is_empty(), "Mode::Success logs nothing");
}

/// A chain 10,000 deep runs on a 2 MB stack. Its cost is OCaml's: one
/// occurrence walk per structure pair over the right side
/// (compiler/ml/ctype.ml:2330), so the sum of the subtree sizes, plus at
/// most 260 steps a pair for everything else.
#[test]
fn unify_of_equal_deep_types_fits_the_stack() {
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let mut c = checker(Mode::Success);
            let n = 10_000u64;
            let (left, right) = (chain(&mut c, n as u32), chain(&mut c, n as u32));
            let count = steps::scope(|| c.unify(&mut NoOutside, left, right).unwrap());
            assert!(count >= n);
            assert!(count <= n * (n + 1) / 2 + 260 * n, "{count}");
            assert_eq!(c.g.repr(left), right);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn binding_a_variable_is_one_walk_of_the_type() {
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            // The type at the variable's level: nothing to lower.
            let mut c = checker(Mode::Success);
            let ty = chain(&mut c, 10_000);
            let v = var(&mut c);
            let count = steps::scope(|| c.unify(&mut NoOutside, v, ty).unwrap());
            assert!(count <= 20_000, "{count}");
            assert_eq!(c.g.repr(v), ty);

            // The type above the variable's level: the same walk lowers it.
            let mut c = checker(Mode::Success);
            let v = var(&mut c);
            c.g.begin_def();
            let ty = chain(&mut c, 10_000);
            let count = steps::scope(|| c.unify(&mut NoOutside, v, ty).unwrap());
            assert!(count <= 20_000, "{count}");
            let level = c.g.nodes[v.0 as usize].level;
            assert!(c.g.nodes[ty.0 as usize].level == level);
            assert!(c.g.nodes.iter().all(|node| node.level <= level || node.level == GENERIC));

            // The type's root below the variable's level: still one walk,
            // because the occurrence test has no level cut (next test).
            let mut c = checker(Mode::Success);
            let ty = chain(&mut c, 10_000);
            c.g.begin_def();
            let v = var(&mut c);
            let count = steps::scope(|| c.unify(&mut NoOutside, v, ty).unwrap());
            assert!(count <= 20_000, "{count}");
            assert_eq!(c.g.repr(v), ty);
        })
        .unwrap()
        .join()
        .unwrap();
}

/// A node below a variable's level can hold the variable (a node made after
/// `end_def` around a variable of the definition): the binding must fail
/// (O13), so the occurrence test cannot stop at a lower level.
#[test]
fn binding_finds_the_variable_under_a_lower_root() {
    let mut c = checker(Mode::Success);
    c.g.begin_def();
    let v = var(&mut c);
    c.g.end_def();
    let holder = tuple(&mut c, &[v]);
    assert!(c.g.nodes[holder.0 as usize].level < c.g.nodes[v.0 as usize].level);
    assert!(c.unify(&mut NoOutside, v, holder).is_err());
    let mut c = checker(Mode::Success);
    c.g.begin_def();
    let v = var(&mut c);
    c.g.end_def();
    let holder = tuple(&mut c, &[v]);
    assert!(c.unify(&mut NoOutside, holder, v).is_err());
}

/// `update_level` stops at a node that is not above the target level and
/// does not look below it (`if ty.level > level`,
/// compiler/ml/ctype.ml:586): a node above the target that is reached only
/// through such a node keeps its level, and one that is also a child of a
/// lowered node is lowered, in whichever order the walk meets the two
/// paths. The occurrence test of a binding goes everywhere; its level
/// update does not. Both modes leave the same levels: `Mode::Explain` runs
/// OCaml's two walks, `Mode::Success` the combined one. Added in review of
/// R3a; expected values from the OCaml lines, not from a run.
#[test]
fn binding_lowers_only_what_update_level_reaches() {
    fn level(c: &Checker, ty: Ty) -> u32 {
        c.g.nodes[ty.0 as usize].level
    }
    for (explain, mode) in [(false, Mode::Success), (true, Mode::Explain)] {
        for shield_first in [false, true] {
            // `checker` returns at level 2: the variable's level.
            let mut c = checker(mode);
            let v = var(&mut c);
            assert_eq!(level(&c, v), 2);
            let hidden = constr_at(&mut c, 4, INT, &[]);
            let shared = constr_at(&mut c, 4, INT, &[]);
            // Not above the variable: the level update stops here.
            let shield = tuple_at(&mut c, 1, &[hidden, shared]);
            let top = constr_at(&mut c, 4, STRING, &[]);
            let children = if shield_first {
                [shield, shared, top]
            } else {
                [top, shared, shield]
            };
            let root = tuple_at(&mut c, 4, &children);
            c.unify(&mut NoOutside, v, root).unwrap();
            let case = (explain, shield_first);
            assert_eq!(c.g.repr(v), root, "{case:?}");
            assert_eq!(level(&c, root), 2, "{case:?}");
            assert_eq!(level(&c, top), 2, "{case:?}");
            assert_eq!(level(&c, shield), 1, "{case:?}");
            assert_eq!(level(&c, shared), 2, "{case:?}: a child of the lowered root");
            assert_eq!(level(&c, hidden), 4, "{case:?}: only below the shield");
        }
        // A root that is not above the variable: nothing is lowered.
        let mut c = checker(mode);
        let v = var(&mut c);
        let hidden = constr_at(&mut c, 4, INT, &[]);
        let root = tuple_at(&mut c, 2, &[hidden]);
        c.unify(&mut NoOutside, v, root).unwrap();
        assert_eq!(level(&c, hidden), 4, "explain {explain}");
    }
}

/// Links are written in OCaml's direction (O2, CHECKER_REDESIGN I.2.1).
#[test]
fn link_directions() {
    let mut c = checker(Mode::Success);
    // A variable becomes the other node, whichever side it is on.
    let (v, int) = (var(&mut c), constr(&mut c, INT, &[]));
    c.unify(&mut NoOutside, v, int).unwrap();
    assert_eq!(c.g.repr(v), int);
    let (v, int) = (var(&mut c), constr(&mut c, INT, &[]));
    c.unify(&mut NoOutside, int, v).unwrap();
    assert_eq!(c.g.repr(v), int);
    // Two variables: the left one links to the right one.
    let (l, r) = (var(&mut c), var(&mut c));
    c.unify(&mut NoOutside, l, r).unwrap();
    assert_eq!(c.g.repr(l), r);
    // Two nullary constructors of one type: left to right, and the right
    // one is lowered to the left one's level (`update_level !env t1.level
    // t2; link_type t1 t2`, ctype.ml:2248-2257). `checker` returns inside
    // one definition, so the left node is made at level 2 and the right one
    // at level 3, and the survivor ends at 2.
    let l = constr(&mut c, INT, &[]);
    assert_eq!(c.g.nodes[l.0 as usize].level, 2);
    c.g.begin_def();
    let r = constr(&mut c, INT, &[]);
    assert_eq!(c.g.nodes[r.0 as usize].level, 3);
    c.unify(&mut NoOutside, l, r).unwrap();
    assert_eq!(c.g.repr(l), r);
    assert_eq!(c.g.nodes[r.0 as usize].level, 2);
    // Structures: left to right, before the children: the children of the
    // right node are the survivors.
    let (li, ri) = (constr(&mut c, INT, &[]), constr(&mut c, INT, &[]));
    let (l, r) = (tuple(&mut c, &[li]), tuple(&mut c, &[ri]));
    c.unify(&mut NoOutside, l, r).unwrap();
    assert_eq!(c.g.repr(l), r);
    assert_eq!(c.g.repr(li), ri);
    // Different constructors, different lengths, an arrow against a tuple.
    let (i, s) = (constr(&mut c, INT, &[]), constr(&mut c, STRING, &[]));
    assert!(c.unify(&mut NoOutside, i, s).is_err());
    let (i, j) = (constr(&mut c, INT, &[]), constr(&mut c, INT, &[]));
    let (one, two) = (tuple(&mut c, &[i]), tuple(&mut c, &[i, j]));
    assert!(c.unify(&mut NoOutside, one, two).is_err());
    let f = arrow(&mut c, &[i], j);
    assert!(c.unify(&mut NoOutside, f, one).is_err());
}

/// Decision 5: in `Mode::Success` a top-level unification opens no
/// speculation and logs nothing; a failure sets `unexplained_failure` and
/// leaves no trace. What it wrote stays written: the unit is checked again.
#[test]
fn success_mode_keeps_nothing_for_a_failure() {
    let mut c = checker(Mode::Success);
    let (i, s) = (constr(&mut c, INT, &[]), constr(&mut c, STRING, &[]));
    let (v, w) = (var(&mut c), var(&mut c));
    let (l, r) = (tuple(&mut c, &[v, i]), tuple(&mut c, &[w, s]));
    assert!(c.unify(&mut NoOutside, l, r).is_err());
    assert!(c.unexplained_failure);
    assert!(c.g.trail.is_empty() && c.trace.is_empty() && c.saved.is_empty());
    assert_eq!(c.g.speculation_depth, 0);
    assert_eq!(c.depth, 0);
    assert!(c.frames.is_empty(), "the stack is emptied on failure");

    // Under a speculation the failure is the speculation's owner's: it is
    // not unexplained, and a restore puts every node back.
    let mut c = checker(Mode::Success);
    let (i, s) = (constr(&mut c, INT, &[]), constr(&mut c, STRING, &[]));
    let (v, w) = (var(&mut c), var(&mut c));
    let (l, r) = (tuple(&mut c, &[v, i]), tuple(&mut c, &[w, s]));
    let before = c.g.nodes.clone();
    let token = c.g.speculate();
    assert!(c.unify(&mut NoOutside, l, r).is_err());
    assert!(!c.unexplained_failure);
    c.g.restore(token);
    assert_eq!(c.g.nodes, before);
}

/// Decision 5: in `Mode::Explain` a top-level unification opens a
/// speculation; a success keeps it (the trail is empty afterwards); a
/// failure undoes path compression only, restores the linked structure's
/// descriptor (`t1'.desc <- d1`), keeps the trace and is not unexplained.
#[test]
fn explain_mode_keeps_the_trace_and_undoes_compression() {
    let mut c = checker(Mode::Explain);
    let (l, r) = (var(&mut c), var(&mut c));
    c.unify(&mut NoOutside, l, r).unwrap();
    assert!(c.g.trail.is_empty() && c.trace.is_empty());
    assert_eq!(c.g.speculation_depth, 0);

    // v0 -> v1 -> v2 -> int: a chain a `repr` would compress.
    let int = constr(&mut c, INT, &[]);
    let v2 = var(&mut c);
    let v1 = var(&mut c);
    let v0 = var(&mut c);
    for (from, to) in [(v2, int), (v1, v2), (v0, v1)] {
        c.g.nodes[from.0 as usize] = Node {
            head: LINK,
            level: 2,
            a: to.0,
            b: 0,
        };
    }
    let s = constr(&mut c, STRING, &[]);
    let w = var(&mut c);
    let (l, r) = (tuple(&mut c, &[w, v0]), tuple(&mut c, &[int, s]));
    assert!(c.unify(&mut NoOutside, l, r).is_err());
    assert!(!c.unexplained_failure);
    assert_eq!(c.trace.first(), Some(&[l, r]), "outermost pair first");
    assert_eq!(c.trace.len(), 2);
    // Compression undone, the variable's binding kept, the tuple restored.
    assert_eq!(c.g.nodes[v0.0 as usize].a, v1.0);
    assert_eq!(c.g.repr(w), int);
    assert_eq!(c.g.nodes[l.0 as usize].tag(), TUPLE);
    assert!(c.g.trail.is_empty());
    assert_eq!(c.g.speculation_depth, 0);
}

/// Decision 6 of section 8.6: in `Mode::Explain`, outside a speculation
/// whose owner restores, a binding checks occurrence before it writes a
/// level (`occur`, then `link_type`, then `update_level`;
/// compiler/ml/ctype.ml:2216-2225). A failed top-level unification there
/// undoes path compression only, so this pins that a binding that fails on
/// occurrence leaves every level of the type as it was, although the type
/// has nodes above the variable's level that the combined walk of
/// `Mode::Success` would have lowered before it met the variable.
#[test]
fn explain_mode_binding_fails_before_it_lowers() {
    let mut c = checker(Mode::Explain);
    let v = var(&mut c);
    c.g.begin_def();
    let int = constr(&mut c, INT, &[]);
    let inner = tuple(&mut c, &[int]);
    let holder = tuple(&mut c, &[v, inner]);
    c.g.end_def();
    let levels: Vec<u32> = c.g.nodes.iter().map(|node| node.level).collect();
    assert!(levels[holder.0 as usize] > levels[v.0 as usize]);
    assert!(c.unify(&mut NoOutside, v, holder).is_err());
    let after: Vec<u32> = c.g.nodes.iter().map(|node| node.level).collect();
    assert_eq!(after, levels, "no level was written");
    assert_eq!(c.g.nodes[v.0 as usize].tag(), VAR);
    assert!(c.g.trail.is_empty());
    assert_eq!(c.g.speculation_depth, 0);
    assert!(!c.unexplained_failure);
}

// ---------------------------------------------------------------------------
// R3b: expansion and the two memos.
// ---------------------------------------------------------------------------

#[test]
fn expansion_is_memorized_per_node_and_per_nullary_type() {
    let mut c = checker(Mode::Success);
    // Nullary: every node of the type shares one expansion while the memo
    // lives (`simple_abbrevs`, compiler/ml/ctype.ml:200).
    let (a1, a2) = (constr(&mut c, A, &[]), constr(&mut c, A, &[]));
    let e1 = c.expand_head(a1, ExpandMode::Safe).unwrap();
    assert_eq!(path(&mut c, e1), INT);
    assert_eq!(path(&mut c, a1), A, "expansion does not link the node");
    let nodes = c.g.nodes.len();
    for _ in 0..10_000 {
        assert_eq!(c.expand_head(a1, ExpandMode::Safe).unwrap(), e1);
        assert_eq!(c.expand_head(a2, ExpandMode::Safe).unwrap(), e1);
    }
    assert_eq!(c.g.nodes.len(), nodes, "a memo hit makes no node");
    assert_eq!(c.find_repr(A), a1);
    assert_eq!(c.find_repr(B).0, NONE);
    // The nullary memo is not in slot 0, so generalize does not visit it.
    assert_eq!(c.g.lists[c.g.nodes[a1.0 as usize].b as usize].0, NONE);

    // With an argument: slot 0 of the node, one expansion per node.
    let s = constr(&mut c, STRING, &[]);
    let (p1, p2) = (constr(&mut c, PA, &[s]), constr(&mut c, PA, &[s]));
    let x1 = c.expand_head(p1, ExpandMode::Safe).unwrap();
    let x2 = c.expand_head(p2, ExpandMode::Safe).unwrap();
    assert_ne!(x1, x2);
    assert_eq!(c.g.nodes[x1.0 as usize].tag(), TUPLE);
    // The parameter is bound to the argument node itself.
    let first = child(&mut c, x1, 0);
    assert_eq!(c.g.repr(first), s);
    assert_eq!(c.find_expansion(p1, false), x1);
    let nodes = c.g.nodes.len();
    assert_eq!(c.expand_head(p1, ExpandMode::Safe).unwrap(), x1);
    assert_eq!(c.g.nodes.len(), nodes);

    // Cleanup forgets both memos; the next expansion is a new node.
    c.cleanup_abbrev();
    assert_eq!(c.find_repr(A).0, NONE);
    assert_eq!(c.find_expansion(p1, false).0, NONE);
    assert_ne!(c.expand_head(a1, ExpandMode::Safe).unwrap(), e1);
    // A change of scope is a cleanup; the same scope is not.
    c.set_env(7);
    let e = c.expand_head(a1, ExpandMode::Safe).unwrap();
    c.set_env(7);
    assert_eq!(c.expand_head(a2, ExpandMode::Safe).unwrap(), e);
    c.set_env(8);
    // Only an expansion looks at the scope (ctype.ml:1188): a copy before one still
    // finds the node. One of a type that does not expand looks too.
    let known = c.find_repr(A);
    assert_ne!(known.0, NONE);
    let int = constr(&mut c, INT, &[]);
    c.expand_head(int, ExpandMode::Safe).unwrap();
    assert_eq!(c.find_repr(A).0, NONE);
    assert_ne!(c.expand_head(a2, ExpandMode::Safe).unwrap(), e);
    // An abstract type does not expand; a phantom parameter is dropped (O9).
    let i = constr(&mut c, INT, &[]);
    assert_eq!(c.expand_head(i, ExpandMode::Safe).unwrap(), i);
    let v = var(&mut c);
    let ph = constr(&mut c, PHANTOM, &[v]);
    let e = c.expand_head(ph, ExpandMode::Safe).unwrap();
    assert_eq!(path(&mut c, e), INT);
    // A path through a module alias expands to the type it names.
    let nt = constr(&mut c, NT, &[]);
    let e = c.expand_head(nt, ExpandMode::Safe).unwrap();
    assert_eq!(path(&mut c, e), T);
    assert_eq!(path(&mut c, nt), NT);
}

/// O11 on the new graph: while the nullary memo names a node, every copy of
/// a nullary constructor of that type is a link to it; after a cleanup, and
/// for a type with an argument, a copy is its own node.
#[test]
fn a_copy_of_a_nullary_constructor_links_to_the_memorized_node() {
    for ty in [A, NT] {
        let mut c = checker(Mode::Success);
        let f = scheme(&mut c, |c| {
            let (x, y) = (constr(c, ty, &[]), constr(c, ty, &[]));
            arrow(c, &[x], y)
        });
        let first = c.instance(f);
        let second = c.instance(f);
        // No memo: nothing is shared (`noapp`).
        let (r1, r2) = (Ty(c.g.nodes[first.0 as usize].a), Ty(c.g.nodes[second.0 as usize].a));
        assert_ne!(c.g.repr(r1), c.g.repr(r2));
        // Expanding the first result memorizes that node (`twice`).
        c.expand_head(r1, ExpandMode::Safe).unwrap();
        let third = c.instance(f);
        let node = c.g.nodes[third.0 as usize];
        let (param, result) = (c.g.params[node.b as usize].ty, Ty(node.a));
        assert_eq!(c.g.repr(param), r1);
        assert_eq!(c.g.repr(result), r1);
        assert_eq!(path(&mut c, result), ty);
        // The general copy makes the same lookup.
        c.g.begin_def();
        let local = constr(&mut c, ty, &[]);
        c.g.end_def();
        c.g.generalize(local);
        let copied = c.copy(local);
        assert_eq!(c.g.repr(copied), r1);
        // After a cleanup a copy is its own node again.
        c.cleanup_abbrev();
        let fourth = c.instance(f);
        let result = Ty(c.g.nodes[fourth.0 as usize].a);
        assert_eq!(c.g.repr(result), result);
    }
    // With an argument the copy never links (`twicep`).
    let mut c = checker(Mode::Success);
    let f = scheme(&mut c, |c| {
        let s = constr(c, STRING, &[]);
        constr(c, PA, &[s])
    });
    let first = c.instance(f);
    c.expand_head(first, ExpandMode::Safe).unwrap();
    let second = c.instance(f);
    assert_eq!(c.g.repr(second), second);
    assert_ne!(first, second);
}

/// `simple_abbrevs () := Mnil` (compiler/ml/ctype.ml:519, 543): a
/// generalization forgets the nullary memo, so a later copy of a nullary
/// constructor is its own node again. `Graph::generalize` alone forgets
/// nothing (the test above relies on it).
#[test]
fn a_generalization_forgets_the_nullary_memo() {
    for structure in [false, true] {
        let mut c = checker(Mode::Success);
        let f = scheme(&mut c, |c| {
            let (x, y) = (constr(c, A, &[]), constr(c, A, &[]));
            arrow(c, &[x], y)
        });
        let first = c.instance(f);
        let r1 = Ty(c.g.nodes[first.0 as usize].a);
        c.expand_head(r1, ExpandMode::Safe).unwrap();
        let second = c.instance(f);
        let shared = Ty(c.g.nodes[second.0 as usize].a);
        assert_eq!(c.g.repr(shared), r1);
        assert_ne!(c.memo.live, 0);
        let generation = c.memo.generation;
        let root = var(&mut c);
        if structure {
            let level = c.g.level;
            c.generalize_structure(root, level);
        } else {
            c.generalize(root);
        }
        assert_eq!(c.memo.live, 0);
        assert_eq!(c.memo.generation, generation + 1);
        let third = c.instance(f);
        let result = Ty(c.g.nodes[third.0 as usize].a);
        assert_eq!(c.g.repr(result), result);
        assert_ne!(result, r1);
        // With no live row a generalization leaves the generation alone.
        let root = var(&mut c);
        c.generalize(root);
        assert_eq!(c.memo.generation, generation + 1);
    }
}

/// Decision 4: with an empty nullary memo the memo-aware instance is R1's
/// instance: the same nodes, the same steps.
#[test]
fn instance_with_an_empty_memo_costs_what_r1_costs() {
    let build = |c: &mut Checker| {
        scheme(c, |c| {
            let mut ty = constr(c, A, &[]);
            for _ in 1..10_000 {
                let other = constr(c, A, &[]);
                ty = tuple(c, &[ty, other]);
            }
            ty
        })
    };
    let mut plain = checker(Mode::Success);
    let template = build(&mut plain);
    let before = plain.g.nodes.len();
    let r1 = steps::scope(|| {
        plain.g.instance(template);
    });
    let made = plain.g.nodes.len() - before;

    let mut c = checker(Mode::Success);
    let template = build(&mut c);
    let before = c.g.nodes.len();
    let empty = steps::scope(|| {
        c.instance(template);
    });
    assert_eq!(empty, r1);
    assert_eq!(c.g.nodes.len() - before, made);

    // With a live memo: one lookup more per nullary constructor copied.
    let a = constr(&mut c, A, &[]);
    c.expand_head(a, ExpandMode::Safe).unwrap();
    let live = steps::scope(|| {
        c.instance(template);
    });
    assert!(live <= r1 + 2 * 10_000, "{live} against {r1}");
}

// ---------------------------------------------------------------------------
// R3d: lowering with scopes, and the walk an application runs.
// ---------------------------------------------------------------------------

/// Without a scoped type, the checked lowering is R1's: the same levels,
/// the same steps.
#[test]
fn lower_without_scopes_costs_what_r1_costs() {
    let mut plain = checker(Mode::Success);
    plain.g.begin_def();
    let ty = chain(&mut plain, 10_000);
    let r1 = steps::scope(|| plain.g.lower(ty, 1));
    let mut c = checker(Mode::Success);
    c.g.begin_def();
    let ty = chain(&mut c, 10_000);
    let count = steps::scope(|| c.lower(ty, 1).unwrap());
    assert_eq!(count, r1);
    assert!(c.g.nodes.iter().all(|node| node.level == 1 || node.level == GENERIC));
    assert!(c.g.trail.is_empty());
}

/// O12: a constructor cannot be lowered below its scope; an abbreviation is
/// replaced by its expansion to avoid that (compiler/ml/ctype.ml:590-600),
/// which renames the node.
#[test]
fn lower_checks_scopes_and_expands_to_escape() {
    let mut c = checker(Mode::Success);
    c.types.give_level(T, 2);
    c.types.give_level(A, 2);
    c.g.begin_def();
    // An abstract type below its scope: a clash, and nothing stays lowered
    // below the scope's level in a node of that type.
    let t = constr(&mut c, T, &[]);
    let holder = tuple(&mut c, &[t]);
    assert!(c.lower(holder, 1).is_err());
    assert!(c.lower(holder, 2).is_ok());
    assert_eq!(c.g.nodes[t.0 as usize].level, 2);
    // An abbreviation below its scope: the node becomes its expansion.
    c.g.begin_def();
    let a = constr(&mut c, A, &[]);
    let holder = tuple(&mut c, &[a]);
    c.lower(holder, 1).unwrap();
    assert_eq!(path(&mut c, a), INT);
    let a = c.g.repr(a);
    assert_eq!(c.g.nodes[a.0 as usize].level, 1);
    assert!(c.g.trail.is_empty());
    assert_eq!(c.g.speculation_depth, 0);
}

/// Decision 3 on the new graph, as the old checker reaches it: an
/// application lowers the callee's instance (`lower_args`), which expands
/// the result; a later instance of the same scheme then has both its
/// nullary nodes linked to the first instance's result node.
#[test]
fn an_application_memorizes_the_result_node() {
    for ty in [A, NT] {
        let mut c = checker(Mode::Success);
        let f = scheme(&mut c, |c| {
            let (x, y) = (constr(c, ty, &[]), constr(c, ty, &[]));
            arrow(c, &[x], y)
        });
        // `f(j)`.
        let j = var(&mut c);
        let callee = c.instance(f);
        c.lower_args(callee);
        let node = c.g.nodes[callee.0 as usize];
        let (param, result) = (c.g.params[node.b as usize].ty, Ty(node.a));
        c.unify(&mut NoOutside, j, param).unwrap();
        // `f` again, in the same definition.
        let again = c.instance(f);
        let node = c.g.nodes[again.0 as usize];
        let (param2, result2) = (c.g.params[node.b as usize].ty, Ty(node.a));
        // twice: &0((&1(a)) => &2(tuple(&3(a), &4((@3) => @3))))
        assert_eq!(c.g.repr(result2), result);
        assert_eq!(c.g.repr(param2), result);
        assert_ne!(c.g.repr(j), result, "the first parameter is its own node");
        assert_eq!(c.g.repr(j), param);
        assert_eq!(path(&mut c, result), ty);
    }
}

// ---------------------------------------------------------------------------
// R3c: abbreviations in unification. The fixtures of CHECKER_REDESIGN I.2.3
// and the program of CHECKER_REWRITE 2.4 idea 1, read by the path of the
// representative.
// ---------------------------------------------------------------------------

/// Fixture 1, `let g = a => { ignore(a + 1); takesMyInt(a); a }`:
/// `myint => myint`. A plain node becomes the unexpanded abbreviation node,
/// whichever side it is on (compiler/ml/ctype.ml:2299-2303, 2331).
#[test]
fn fixture_1_plain_node_takes_the_abbreviation() {
    for swapped in [false, true] {
        let mut c = checker(Mode::Success);
        let a = var(&mut c);
        let int = constr(&mut c, INT, &[]);
        c.unify(&mut NoOutside, a, int).unwrap();
        let myint = constr(&mut c, MYINT, &[]);
        if swapped {
            c.unify(&mut NoOutside, myint, a).unwrap();
        } else {
            c.unify(&mut NoOutside, a, myint).unwrap();
        }
        assert_eq!(path(&mut c, a), MYINT);
        assert_eq!(c.g.repr(a), myint);
        assert_eq!(c.g.repr(int), myint);
    }
}

/// Fixture 6b, `let mk = a => { let v = {n: a, m: 0}; takesMyInt(a); v }`:
/// `myint => r`. `a` is the node of one instance of the label; another
/// instance of the label is not renamed.
#[test]
fn fixture_6b_one_label_instance_is_renamed() {
    let mut c = checker(Mode::Success);
    // The label `n`: its type and the record's.
    let label = scheme(&mut c, |c| {
        let (n, r) = (constr(c, INT, &[]), constr(c, R, &[]));
        tuple(c, &[n, r])
    });
    let a = var(&mut c);
    let first = c.instance(label);
    let n = child(&mut c, first, 0);
    c.unify(&mut NoOutside, a, n).unwrap();
    let myint = constr(&mut c, MYINT, &[]);
    c.unify(&mut NoOutside, a, myint).unwrap();
    assert_eq!(path(&mut c, a), MYINT);
    let second = c.instance(label);
    let n = child(&mut c, second, 0);
    assert_eq!(path(&mut c, n), INT);
    let r = child(&mut c, first, 1);
    assert_eq!(path(&mut c, r), R);
}

/// Fixture 7: `let pairConst = (1, 2)` and
/// `let h = q => { ignore(q == pairConst); let (a, _) = q; takesMyInt(a); q }`:
/// `h: ((myint, int)) => (myint, int)`, `pairConst: (int, int)`. The link
/// lands on a node inside `q`'s type (O6).
#[test]
fn fixture_7_link_inside_another_bindings_type() {
    let mut c = checker(Mode::Success);
    let pair_const = scheme(&mut c, |c| {
        let (x, y) = (constr(c, INT, &[]), constr(c, INT, &[]));
        tuple(c, &[x, y])
    });
    let q = var(&mut c);
    let instance = c.instance(pair_const);
    c.unify(&mut NoOutside, q, instance).unwrap();
    // The pattern `(a, _)` against `q`.
    let (a, rest) = (var(&mut c), var(&mut c));
    let pattern = tuple(&mut c, &[a, rest]);
    c.unify(&mut NoOutside, pattern, q).unwrap();
    let myint = constr(&mut c, MYINT, &[]);
    c.unify(&mut NoOutside, a, myint).unwrap();
    let (first, second) = (child(&mut c, q, 0), child(&mut c, q, 1));
    assert_eq!(path(&mut c, first), MYINT);
    assert_eq!(path(&mut c, second), INT);
    // The scheme is untouched: a new instance is `(int, int)`.
    let fresh = c.instance(pair_const);
    let first = child(&mut c, fresh, 0);
    assert_eq!(path(&mut c, first), INT);
}

/// Fixture 9: `type phantom<'a> = int`,
/// `let h = (a, w) => { ignore(a == x); takesP(a, w); a }` with
/// `takesP: (phantom<'a>, 'a) => unit`: `(phantom<'a>, 'a) => phantom<'a>`.
/// A ground node gains a variable (O9).
#[test]
fn fixture_9_ground_node_gains_a_variable() {
    let mut c = checker(Mode::Success);
    let (a, w) = (var(&mut c), var(&mut c));
    let int = constr(&mut c, INT, &[]);
    c.unify(&mut NoOutside, a, int).unwrap();
    let takes = scheme(&mut c, |c| {
        let v = var(c);
        let p = constr(c, PHANTOM, &[v]);
        tuple(c, &[p, v])
    });
    let instance = c.instance(takes);
    let (p, v) = (child(&mut c, instance, 0), child(&mut c, instance, 1));
    c.unify(&mut NoOutside, a, p).unwrap();
    c.unify(&mut NoOutside, w, v).unwrap();
    assert_eq!(path(&mut c, a), PHANTOM);
    let argument = child(&mut c, a, 0);
    assert_eq!(c.g.repr(argument), c.g.repr(w));
    let w = c.g.repr(w);
    let node = c.g.nodes[w.0 as usize];
    assert_eq!(node.tag(), VAR);
}

/// Fixture 10 and decision 2: `type a = int`, `type b = int`,
/// `let g = v => { takesA(v); takesB(v); v }` is `a => a`, and `b => b`
/// with the calls swapped. The first link names the node; unifying the two
/// abbreviation nodes links the *expansion* of the left one to the right
/// node (compiler/ml/ctype.ml:2299, 2331: `link_type t1' t2`), so the two
/// nodes stay two nodes.
#[test]
fn fixture_10_two_abbreviations_stay_two_nodes() {
    for (first, second) in [(A, B), (B, A)] {
        let mut c = checker(Mode::Success);
        let v = var(&mut c);
        let x = constr(&mut c, first, &[]);
        c.unify(&mut NoOutside, v, x).unwrap();
        let y = constr(&mut c, second, &[]);
        c.unify(&mut NoOutside, v, y).unwrap();
        assert_eq!(path(&mut c, v), first);
        assert_eq!(c.g.repr(v), x);
        assert_eq!(c.g.repr(y), y, "the second abbreviation node is not linked");
        // The left node's expansion is now the right node.
        let expansion = c.find_expansion(x, false);
        assert_ne!(expansion.0, NONE);
        assert_eq!(c.g.repr(expansion), y);
    }
    // With an argument (the abbreviation fixture of O5): the same rule, the
    // memo being slot 0 of the left node, and the arguments are not unified
    // with each other: the two expansions' components are.
    let mut c = checker(Mode::Success);
    let (s1, s2) = (constr(&mut c, STRING, &[]), constr(&mut c, STRING, &[]));
    let (x, y) = (constr(&mut c, PA, &[s1]), constr(&mut c, PB, &[s2]));
    c.unify(&mut NoOutside, x, y).unwrap();
    assert_eq!(path(&mut c, x), PA);
    assert_eq!(path(&mut c, y), PB);
    assert_ne!(c.g.repr(x), c.g.repr(y));
    let expansion = c.find_expansion(x, false);
    assert_eq!(c.g.repr(expansion), y);
    // `'x := string` on both sides, then the tuples' first components met.
    assert_eq!(c.g.repr(s1), c.g.repr(s2));
    // Two nodes of ONE parameterised abbreviation are expanded as well: only
    // two nullary constructors of one path link node to node
    // (compiler/ml/ctype.ml:2248-2257); every other pair of constructors
    // goes to unify2, which expands both heads ("abbreviations with at
    // least one parameter are systematically expanded",
    // ctype.ml:1785-1790). So again the left node's expansion is linked to
    // the right node, the two nodes stay two, and the expansions'
    // components meet.
    let mut c = checker(Mode::Success);
    let (s1, s2) = (constr(&mut c, STRING, &[]), constr(&mut c, STRING, &[]));
    let (x, y) = (constr(&mut c, PA, &[s1]), constr(&mut c, PA, &[s2]));
    let nodes = c.g.nodes.len();
    c.unify(&mut NoOutside, x, y).unwrap();
    assert_eq!(path(&mut c, x), PA);
    assert_ne!(c.g.repr(x), c.g.repr(y));
    let expansion = c.find_expansion(x, false);
    assert_ne!(expansion.0, NONE);
    assert_eq!(c.g.repr(expansion), y);
    assert_eq!(c.g.repr(s1), c.g.repr(s2));
    assert!(c.g.nodes.len() > nodes, "same path, one parameter: both expand");
}

/// Fixture 11: `type cb = int => unit`,
/// `let g = f => { plainF(f); takesCb(f); f }`: `cb => cb`. A node that is
/// not a constructor is linked to the abbreviation.
#[test]
fn fixture_11_arrow_takes_the_abbreviation() {
    let mut c = checker(Mode::Success);
    let f = var(&mut c);
    let (int, unit) = (constr(&mut c, INT, &[]), constr(&mut c, UNIT, &[]));
    let plain = arrow(&mut c, &[int], unit);
    c.unify(&mut NoOutside, f, plain).unwrap();
    let cb = constr(&mut c, CB, &[]);
    c.unify(&mut NoOutside, f, cb).unwrap();
    assert_eq!(path(&mut c, f), CB);
    assert_eq!(c.g.repr(plain), cb);
}

/// CHECKER_REWRITE 2.4, idea 1: `type box<'a> = {value: 'a, count: myint}`,
/// `let g = n => { let b: box<string> = {value: "", count: n}; (n, b) }` is
/// `myint => (myint, box<string>)`: the variable links to the *copy* of
/// the label's `myint`, which survives as the representative.
#[test]
fn idea_1_the_label_copy_survives() {
    let mut c = checker(Mode::Success);
    let count = scheme(&mut c, |c| {
        let v = var(c);
        let (field, record) = (constr(c, MYINT, &[]), constr(c, BOX, &[v]));
        tuple(c, &[field, record])
    });
    let n = var(&mut c);
    let string = constr(&mut c, STRING, &[]);
    let expected = constr(&mut c, BOX, &[string]);
    let label = c.instance(count);
    let (field, record) = (child(&mut c, label, 0), child(&mut c, label, 1));
    c.unify(&mut NoOutside, record, expected).unwrap();
    c.unify(&mut NoOutside, n, field).unwrap();
    assert_eq!(path(&mut c, n), MYINT);
    assert_eq!(c.g.repr(n), field, "the copy is the representative");
    assert_eq!(c.g.nodes[field.0 as usize].level, 2);
}

/// The variable-in-a-constructor case (compiler/ml/ctype.ml:2240-2241): a
/// variable that occurs only in a phantom argument is bound to the
/// constructor; one that occurs in a real argument is a clash (O13).
#[test]
fn occurrence_through_an_abbreviation() {
    let mut c = checker(Mode::Success);
    let v = var(&mut c);
    let ph = constr(&mut c, PHANTOM, &[v]);
    assert!(c.unify(&mut NoOutside, v, ph).is_ok());
    let mut c = checker(Mode::Success);
    let v = var(&mut c);
    let p = constr(&mut c, PA, &[v]);
    assert!(c.unify(&mut NoOutside, v, p).is_err());
}

// ---------------------------------------------------------------------------
// R3c: the cost of the expanding occurrence test and of the recursion repair.
// ---------------------------------------------------------------------------

/// `v` against a tuple of 10,000 `phantom<v>`: the binding walk reaches `v`
/// under every element, and `occur_rec`'s retry expands each `phantom<v>`
/// once (compiler/ml/ctype.ml:1396-1402). Linear, on a 2 MB stack.
#[test]
fn occurrence_retry_through_ten_thousand_phantoms_is_linear() {
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let n = 10_000u64;
            let mut c = checker(Mode::Success);
            let v = var(&mut c);
            let elements: Vec<Ty> = (0..n).map(|_| constr(&mut c, PHANTOM, &[v])).collect();
            let wide = tuple(&mut c, &elements);
            // Measured: 13 steps an element, most of them the expansion
            // (two loop steps, one parameter, the 3-node template).
            let count = steps::scope(|| c.unify(&mut NoOutside, v, wide).unwrap());
            assert!(count <= 14 * n, "{count}");
            assert_eq!(c.g.repr(v), wide);
            for &element in &elements {
                assert_ne!(c.find_expansion(element, false).0, NONE);
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

/// `v` against `phantom<phantom<...<v>>>`, 10,000 deep: a variable in a
/// constructor goes to `unify2` (ctype.ml:2240), whose `occur` finds `v`
/// and expands only the innermost constructor. Linear, on a 2 MB stack.
#[test]
fn occurrence_retry_down_ten_thousand_constructors_fits_the_stack() {
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let n = 10_000u64;
            let mut c = checker(Mode::Success);
            let v = var(&mut c);
            let mut chain = v;
            for _ in 0..n {
                chain = constr(&mut c, PHANTOM, &[chain]);
            }
            let count = steps::scope(|| c.unify(&mut NoOutside, v, chain).unwrap());
            assert!(count <= 6 * n, "{count}");
            assert_eq!(c.g.repr(v), chain);
        })
        .unwrap()
        .join()
        .unwrap();
}

/// A tuple of 10,000 variables against `wide<t>`, an abbreviation of a
/// 10,000-element tuple of `int` whose argument is that tuple: the right
/// side was expanded and the left head occurs in it, so after the children
/// the recursion repair forgets the memo, expands again and tests that the
/// expansion is closed over the arguments (ctype.ml:2428-2436). Linear.
#[test]
fn recursion_repair_over_ten_thousand_elements_is_linear() {
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let n = 10_000u64;
            let mut c = checker(Mode::Success);
            let wide_type = c.types.rows.len() as u32;
            c.types.rows.push(c.types.rows[PHANTOM as usize]);
            let param = var_at(&mut c, GENERIC);
            let ints: Vec<Ty> = (0..n)
                .map(|_| constr_at(&mut c, GENERIC, INT, &[]))
                .collect();
            let body = tuple_at(&mut c, GENERIC, &ints);
            abbreviation(&mut c, wide_type, &[param], body);
            let vars: Vec<Ty> = (0..n).map(|_| var(&mut c)).collect();
            let left = tuple(&mut c, &vars);
            let right = constr(&mut c, wide_type, &[left]);
            let before = c.g.nodes.len() as u64;
            let count = steps::scope(|| c.unify(&mut NoOutside, left, right).unwrap());
            assert!(count <= 12 * n, "{count}");
            assert_eq!(c.g.repr(left), right);
            assert_eq!(path(&mut c, vars[0]), INT);
            // Two expansions: the first, and the repair's.
            assert!(c.g.nodes.len() as u64 - before >= 2 * (n + 1));
            let expansion = c.find_expansion(right, false);
            assert!(
                u64::from(expansion.0) > before + n,
                "the repair's expansion"
            );
        })
        .unwrap()
        .join()
        .unwrap();
}

/// `unify_var` (compiler/ml/ctype.ml:2748-2767) writes the level before the
/// link, so of two named variables the name is chosen by the levels after
/// it (btype.ml:727): the target keeps its own, where `unify1_var`, which
/// links first, gives it the lower variable's. A variable in a constructor
/// goes to `unify` (ctype.ml:2751); a failure starts the trace with the
/// pair.
#[test]
fn unify_var_lowers_before_it_links() {
    let named = |c: &mut Checker, level: u32, name: u32| {
        let v = var_at(c, level);
        c.g.nodes[v.0 as usize].a = name;
        v
    };
    let mut c = checker(Mode::Success);
    let (v, w) = (named(&mut c, 2, 10), named(&mut c, 3, 20));
    c.unify_var(&mut NoOutside, v, w).unwrap();
    assert_eq!(c.g.repr(v), w);
    assert_eq!(c.g.nodes[w.0 as usize].a, 20);
    assert_eq!(c.g.nodes[w.0 as usize].level, 2);
    let mut c = checker(Mode::Success);
    let (v, w) = (named(&mut c, 2, 10), named(&mut c, 3, 20));
    c.unify(&mut NoOutside, v, w).unwrap();
    assert_eq!(c.g.nodes[w.0 as usize].a, 10, "unify1_var links first");

    let mut c = checker(Mode::Success);
    let v = var(&mut c);
    let ph = constr(&mut c, PHANTOM, &[v]);
    c.unify_var(&mut NoOutside, v, ph).unwrap();
    assert_eq!(c.g.repr(v), ph);

    let mut c = checker(Mode::Explain);
    let v = var(&mut c);
    let p = constr(&mut c, PA, &[v]);
    let tuple_of_v = tuple(&mut c, &[v, v]);
    assert!(c.unify_var(&mut NoOutside, v, tuple_of_v).is_err());
    assert_eq!(c.trace, [[v, tuple_of_v]]);
    assert_eq!(c.g.repr(v), v);
    assert!(c.unify_var(&mut NoOutside, v, p).is_err());
    assert_eq!(c.g.repr(v), v);
}

// ---------------------------------------------------------------------------
// R3m: inherited memo entries (section 8.6, decisions 16, 19 and 26).
// ---------------------------------------------------------------------------

/// Append to the table four abbreviations with a parameter whose bodies
/// name each other, all marked [`INHERITS`]:
/// `q<'a> = ('a, q<'a>)`, `m1<'a> = ('a, m2<'a>)`, `m2<'a> = ('a, m3<'a>)`,
/// `m3<'a> = (m1<'a>, m2<'a>)`. (ReScript accepts such a cycle only through
/// an object or a variant; the graph does not care, and a tuple keeps these
/// tests on R3m alone.) Returns `[q, m1, m2, m3]`.
fn inheriting(c: &mut Checker) -> [u32; 4] {
    let first = c.types.rows.len() as u32;
    let types = [first, first + 1, first + 2, first + 3];
    for _ in types {
        c.types.rows.push(c.types.rows[PHANTOM as usize]);
    }
    let [q, m1, m2, m3] = types;
    for (ty, bodies) in [(q, [NONE, q]), (m1, [NONE, m2]), (m2, [NONE, m3]), (m3, [m1, m2])] {
        let param = var_at(c, GENERIC);
        let elements = bodies.map(|element| match element {
            NONE => param,
            element => constr_at(c, GENERIC, element, &[param]),
        });
        let body = tuple_at(c, GENERIC, &elements);
        abbreviation(c, ty, &[param], body);
        c.types.rows[ty as usize].flags |= INHERITS;
    }
    types
}

/// The representative of element `index` of the tuple `ty`, and its
/// descriptor.
fn element(c: &mut Checker, ty: Ty, index: u32) -> (Ty, Node) {
    let at = child(c, ty, index);
    let at = c.g.repr(at);
    (at, c.g.nodes[at.0 as usize])
}

/// The rule of R3m, by hand, where the harness cannot go (`forget_abbrev`
/// is no operation of it). `e1 = m1<int>` expands to `(int, c2)`, `c2 =
/// m2<int>` to `(int, c3)`, and `c3 = m3<int>` to `(m1<int>, m2<int>)`.
/// The copy of a constructor asks `find_repr p !abbrevs`
/// (compiler/ml/ctype.ml:780-782):
///
/// ```text
/// let rec find_repr p1 = function
///   | Mnil -> None
///   | Mcons (Public, p2, ty, _, _) when Path.same p1 p2 -> Some ty
///   | Mcons (_, _, _, _, rem) -> find_repr p1 rem
///   | Mlink {contents = rem} -> find_repr p1 rem
/// ```
///
/// and `c3`'s list is `c3`'s entry, then `c2`'s, then `e1`'s
/// (`Mlink !abbreviations`, ctype.ml:796-798). So with every entry in
/// place both elements are links: to `e1` and to `c2`. The same two
/// answers are observed on the old checker through objects
/// (`differential::tests::old_checker_inherits_entries_along_the_chain`).
///
/// A forgotten entry is taken out of the list and the tail stays
/// (`forget_abbrev_rec`, compiler/ml/btype.ml:636-644: `Mcons (_, path',
/// _, _, rem) when Path.same path path' -> rem`): after
/// `forget_abbrev(c2)` the walk from `c3` passes `c2`'s row and still
/// finds `e1`, and the copy of `m2<int>` finds nothing and is a new node
/// whose row continues with `c3`'s.
/// Reaches: R3m.
#[test]
fn an_inherited_entry_is_found_past_a_forgotten_one() {
    for forget in [false, true] {
        let mut c = checker(Mode::Success);
        let [_, m1, m2, m3] = inheriting(&mut c);
        let int = constr(&mut c, INT, &[]);
        let e1 = constr(&mut c, m1, &[int]);
        let x1 = c.expand_head(e1, ExpandMode::Unif).unwrap();
        let (c2, node) = element(&mut c, x1, 1);
        assert_eq!((node.tag(), node.a), (CONSTR, m2));
        let x2 = c.expand_head(c2, ExpandMode::Unif).unwrap();
        let (c3, node) = element(&mut c, x2, 1);
        assert_eq!((node.tag(), node.a), (CONSTR, m3));
        if forget {
            c.forget_abbrev(c2);
        }
        let made = c.g.nodes.len() as u32;
        let x3 = c.expand_head(c3, ExpandMode::Unif).unwrap();
        assert_eq!(element(&mut c, x3, 0).0, e1, "forget: {forget}");
        let (second, node) = element(&mut c, x3, 1);
        if forget {
            assert!(second.0 >= made, "a node of this expansion");
            assert_eq!((node.tag(), node.a), (CONSTR, m2));
            // Its row continues with c3's: expanding it links `m3<int>`
            // to c3 (`Mlink`, ctype.ml:796-798).
            let x4 = c.expand_head(second, ExpandMode::Unif).unwrap();
            assert_eq!(element(&mut c, x4, 1).0, c3);
        } else {
            assert_eq!(second, c2);
        }
    }
}

/// The step relation of decision 16, and the memory formula of decision
/// 25. `q<q<...q<int>>>`, n deep: expanding the head of each node from the
/// outside in is, per node, one instance of the four-node template, one
/// row, and a chain walk of one row (the copy of `q<'a>` finds the node
/// being expanded first, `find_repr`, compiler/ml/ctype.ml:720-724, and
/// becomes a link to it, ctype.ml:782). So the steps at n = 10,000 are at
/// most 11 times those at n = 1,000, there is one row per expanded node and
/// none for a copy, and the pool is `16 * rows + 4 * by_slot` bytes with
/// `by_slot` no longer than the list pool.
/// Reaches: R3m.
#[test]
fn expanding_the_heads_down_nested_recursive_nodes_is_linear() {
    let run = |n: u32| {
        let mut c = checker(Mode::Success);
        let [q, ..] = inheriting(&mut c);
        let mut nodes = vec![constr(&mut c, INT, &[])];
        for _ in 0..n {
            let inner = *nodes.last().unwrap();
            nodes.push(constr(&mut c, q, &[inner]));
        }
        let count = steps::scope(|| {
            for index in (1..=n as usize).rev() {
                let expansion = c.expand_head(nodes[index], ExpandMode::Unif).unwrap();
                assert_eq!(element(&mut c, expansion, 1).0, nodes[index]);
                assert_eq!(element(&mut c, expansion, 0).0, nodes[index - 1]);
            }
        });
        let chains = &c.memo.chains;
        assert_eq!(chains.rows.len(), n as usize);
        assert!(chains.by_slot.len() <= c.g.lists.len());
        let bytes = 16 * chains.rows.len() + 4 * chains.by_slot.len();
        assert!(bytes <= 16 * n as usize + 4 * c.g.lists.len(), "{bytes}");
        count
    };
    let (small, large) = (run(1_000), run(10_000));
    assert!(large <= 11 * small, "{small} {large}");
}

/// A manifest that inherits nothing pays the test of one flag: expanding
/// `pa<int>` (`type pa<'x> = ('x, int)`, not [`INHERITS`]) takes the steps
/// it takes today (observed, before R3m: 12) and reads or
/// writes no row of the pool, which stays unallocated. Runs today and
/// stays as it is when R3m is built.
#[test]
fn an_abbreviation_that_inherits_nothing_reads_no_row() {
    let mut c = checker(Mode::Success);
    let int = constr(&mut c, INT, &[]);
    let node = constr(&mut c, PA, &[int]);
    let count = steps::scope(|| {
        c.expand_head(node, ExpandMode::Unif).unwrap();
    });
    assert_eq!(count, 12);
    assert_eq!(c.memo.chains.rows.capacity(), 0);
    assert_eq!(c.memo.chains.by_slot.capacity(), 0);
    // And with the nullary memo live (the other reader of the pass over an
    // instance's nodes): the same pool, still unallocated.
    let myint = constr(&mut c, MYINT, &[]);
    c.expand_head(myint, ExpandMode::Unif).unwrap();
    let node = constr(&mut c, PA, &[int]);
    c.expand_head(node, ExpandMode::Unif).unwrap();
    assert_eq!(c.memo.chains.rows.capacity(), 0);
    assert_eq!(c.memo.chains.by_slot.capacity(), 0);
}

/// Which types `TypeTable::from_segment` marks [`INHERITS`]: those whose
/// manifest has a constructor with arguments of a type that expands, on
/// the identifier's row and on the row of the path through the unit alike.
/// `a1` names only an abstract type with arguments and `ro` only nullary
/// constructors: an expansion of either copies no constructor that could
/// be linked or expanded, and pays nothing (decision 19). `m1` names `m2`,
/// declared after it: the marks are made when every row exists.
/// Reaches: R3m.
#[test]
fn the_table_marks_the_types_whose_expansions_inherit() {
    let program = compile(
        "type t1<'a>\n\
         type a1<'a> = ('a, t1<'a>)\n\
         type a2<'a> = (a1<'a>, int)\n\
         type r<'a> = {f: a1<'a>}\n\
         type rec ro = {\"hd\": int, \"tl\": ro}\n\
         type rec po<'a> = {\"hd\": 'a, \"tl\": po<'a>}\n\
         type rec m1<'a> = {\"a\": 'a, \"n\": m2<'a>}\n\
         and m2<'a> = {\"a\": 'a, \"n\": m1<'a>}\n\
         external v: (a1<int>, a2<int>, r<int>, ro, po<int>, m1<int>, m2<int>) = \"v\"\n"
            .to_string(),
    );
    let new = super::differential::New::convert(&program, Tier::Kernel);
    let table = super::expand::TypeTable::from_segment(&new.segment);
    let pools = &new.segment.signature;
    let mut seen = 0;
    for (index, row) in pools.paths.iter().enumerate() {
        let name = match *row {
            super::segment::PathRow::Ident(ident) => pools.identifiers[ident as usize].name,
            super::segment::PathRow::Dot { name, .. } => name,
            super::segment::PathRow::Apply { .. } => continue,
        };
        let range = pools.strings[name as usize];
        let name = &pools.bytes[range.start as usize..(range.start + range.len) as usize];
        let inherits = match name {
            b"a2" | b"po" | b"m1" | b"m2" => true,
            b"t1" | b"a1" | b"r" | b"ro" | b"int" => false,
            _ => continue,
        };
        let flags = table.info(index as u32).flags;
        assert_eq!(flags & INHERITS != 0, inherits, "{}", String::from_utf8_lossy(name));
        seen += 1;
    }
    // Every declared type has two rows: its identifier and `Case.name`.
    assert!(seen >= 17, "{seen}");
}

// ---------------------------------------------------------------------------
// R3e: objects, fields and mutability cells (section 8.6, decision 27).
// ---------------------------------------------------------------------------

use super::rows::{FieldRef, cell_mutable, cell_node, cell_repr};
use super::segment::{EXTENDED, ExtraDescriptor, Range};

/// The index of a name, interned by text in the checker's name texts.
pub(super) fn name(c: &mut Checker, text: &str) -> u32 {
    let names = &mut c.extras.names;
    if let Some(found) = (0..names.spans.len() as u32).find(|&at| names.text(at) == text.as_bytes()) {
        return found;
    }
    let start = names.bytes.len() as u32;
    names.bytes.extend_from_slice(text.as_bytes());
    names.spans.push(Range { start, len: text.len() as u32 });
    names.spans.len() as u32 - 1
}

/// An extended node at `level` with a new descriptor row and these slots.
pub(super) fn extended_at(c: &mut Checker, level: u32, descriptor: ExtraDescriptor, slots: &[Ty]) -> Ty {
    let a = c.extras.descriptors.len() as u32;
    c.extras.descriptors.push(descriptor);
    let b = c.g.lists.len() as u32;
    c.g.lists.extend_from_slice(slots);
    c.g.push(Node {
        head: TUPLE | EXTENDED | (slots.len() as u32) << 8,
        level,
        a,
        b,
    })
}

/// A new mutability cell.
pub(super) fn cell(c: &mut Checker, mutable: bool) -> Ty {
    c.g.push(cell_node(mutable))
}

pub(super) fn nil_at(c: &mut Checker, level: u32) -> Ty {
    extended_at(c, level, ExtraDescriptor::Nil, &[])
}

/// `poly(ty;)`: the type of an object field (typecore.ml:3662).
fn poly_at(c: &mut Checker, level: u32, ty: Ty) -> Ty {
    extended_at(c, level, ExtraDescriptor::Poly, &[ty])
}

/// A field node `label: poly(ty;); rest` with the given cell.
pub(super) fn field_at(c: &mut Checker, level: u32, label: &str, cell: Ty, ty: Ty, rest: Ty) -> Ty {
    let name = name(c, label);
    let typ = poly_at(c, level, ty);
    extended_at(c, level, ExtraDescriptor::Field { name, mutability: cell.0 }, &[typ, rest])
}

/// An object at the current level: the fields in the order given, each
/// `(label, mutable, type)` with a cell of its own, ending in `rest`.
/// Returns the object and its field nodes, first field first.
fn obj(c: &mut Checker, fields: &[(&str, bool, Ty)], rest: Ty) -> (Ty, Vec<Ty>) {
    let level = c.g.level;
    let mut list = rest;
    let mut nodes = Vec::new();
    for &(label, mutable, ty) in fields.iter().rev() {
        let cell = cell(c, mutable);
        list = field_at(c, level, label, cell, ty, list);
        nodes.push(list);
    }
    nodes.reverse();
    (extended_at(c, level, ExtraDescriptor::Object, &[list]), nodes)
}

/// The names of an object's fields in list order (links followed), and
/// what the list ends in.
fn row(c: &mut Checker, object: Ty) -> (Vec<String>, Ty) {
    let object = c.g.repr(object);
    let node = c.g.nodes[object.0 as usize];
    let mut at = c.g.repr(c.g.lists[node.b as usize]);
    let mut names = Vec::new();
    loop {
        let node = c.g.nodes[at.0 as usize];
        let field = node.head & EXTENDED != 0;
        match field.then(|| c.extras.descriptors[node.a as usize]) {
            Some(ExtraDescriptor::Field { name, .. }) => {
                names.push(String::from_utf8(c.extras.names.text(name).to_vec()).unwrap());
                at = c.g.repr(c.g.lists[node.b as usize + 1]);
            }
            _ => return (names, at),
        }
    }
}

/// The class of a field node's cell.
fn class(c: &Checker, field: Ty) -> Ty {
    let node = c.g.nodes[field.0 as usize];
    let ExtraDescriptor::Field { mutability, .. } = c.extras.descriptors[node.a as usize] else {
        panic!("not a field");
    };
    cell_repr(&c.g, Ty(mutability))
}

/// Fields each side lacks (compiler/ml/ctype.ml:2467-2482):
///
/// ```text
/// let pairs, miss1, miss2 = associate_fields fields1 fields2 in
/// let va = make_rowvar (min l1 l2) (miss2 = []) rest1 (miss1 = []) rest2 in
/// unify env (build_fields l1 miss1 va) rest2;
/// unify env rest1 (build_fields l2 miss2 va);
/// ```
///
/// `{.. b, a}` against `{.. c}`, both rests variables: neither list is
/// used as it is, so `va` is a new variable; the right rest is bound to a
/// new `a; b; va` (sorted by name, `flatten_fields`, ctype.ml:323, though
/// the left list has `b` first) and the left rest to a new `c; va`. Each
/// built field has the descriptor of the field it copies (`mutability =
/// f_mut`, ctype.ml:325-328): no descriptor row is made, none is written.
/// The two objects are linked left to right (`link_type t1' t2`,
/// ctype.ml:2331) and no field node is.
/// Reaches: R3e.
#[test]
fn fields_a_side_lacks_are_built_on_one_row_variable() {
    let mut c = checker(Mode::Success);
    let int = constr(&mut c, INT, &[]);
    let (rest1, rest2) = (var(&mut c), var(&mut c));
    let (left, lf) = obj(&mut c, &[("b", false, int), ("a", true, int)], rest1);
    let (right, rf) = obj(&mut c, &[("c", false, int)], rest2);
    let descriptors = c.extras.descriptors.clone();
    let nodes = c.g.nodes.len() as u32;
    c.unify(&mut NoOutside, left, right).unwrap();
    assert_eq!(c.extras.descriptors, descriptors, "no descriptor row made or written");
    assert_eq!(c.g.nodes.len() as u32 - nodes, 4, "three fields and one variable");
    assert_eq!(c.g.repr(left), right);
    let (names, end) = row(&mut c, right);
    assert_eq!(names, ["c", "a", "b"]);
    assert!(end.0 >= nodes && c.g.nodes[end.0 as usize].tag() == VAR);
    assert_eq!(c.g.nodes[end.0 as usize].level, 2);
    // The left list, read from its own first field: b, a, then c, va.
    let built_c = c.g.repr(rest1);
    assert_eq!(c.g.nodes[built_c.0 as usize].a, c.g.nodes[rf[0].0 as usize].a);
    let built_a = c.g.repr(rest2);
    assert_eq!(c.g.nodes[built_a.0 as usize].a, c.g.nodes[lf[1].0 as usize].a);
    assert!(cell_mutable(&c.g, class(&c, built_a)));
    assert_eq!(class(&c, built_a), class(&c, lf[1]));
    assert_eq!(c.g.repr(lf[0]), lf[0], "a field node is not linked");
}

/// A closed row gains nothing and an open one takes what it lacks
/// (ctype.ml:2477-2482). `{a, b}` closed against `{.. a}`: the left lacks
/// nothing of the right, so `va` is the left rest (`use1`); the right rest
/// is bound to `b; nil` and `unify rest1 va` is one node on both sides.
/// The other way, `{a}` closed against `{.. a, b}`: `va` is the right rest
/// (`use2`), and `unify rest1 (b; va)` is `Tnil` against a field: a clash
/// (`_, _ -> raise (Unify [])`, ctype.ml:2425).
/// Reaches: R3e.
#[test]
fn a_closed_row_takes_no_field() {
    let mut c = checker(Mode::Success);
    let int = constr(&mut c, INT, &[]);
    let nil = nil_at(&mut c, 2);
    let rest = var(&mut c);
    let (closed, _) = obj(&mut c, &[("a", false, int), ("b", false, int)], nil);
    let (open, _) = obj(&mut c, &[("a", false, int)], rest);
    let nodes = c.g.nodes.len();
    c.unify(&mut NoOutside, closed, open).unwrap();
    assert_eq!(c.g.nodes.len() - nodes, 1, "one built field");
    let (names, end) = row(&mut c, open);
    assert_eq!((names, end), (vec!["a".to_string(), "b".to_string()], nil));

    for swap in [false, true] {
        let mut c = checker(Mode::Success);
        let int = constr(&mut c, INT, &[]);
        let nil = nil_at(&mut c, 2);
        let rest = var(&mut c);
        let (closed, _) = obj(&mut c, &[("a", false, int)], nil);
        let (open, _) = obj(&mut c, &[("a", false, int), ("b", false, int)], rest);
        let result = if swap {
            c.unify(&mut NoOutside, open, closed)
        } else {
            c.unify(&mut NoOutside, closed, open)
        };
        assert!(result.is_err(), "swap {swap}");
    }
}

/// Common fields are unified in name order, and what a failure leaves in
/// `Mode::Explain` (ctype.ml:2483-2513). `{b: int, a: int}` against `{a:
/// string, b: unit}`, both closed: the pair of `a` fails first although
/// `b` is first in the left list. The trace is the pair of the objects,
/// the pair of two new one-field lists for `a` (`Tfield {f1 with rest =
/// newty Tnil}`, ctype.ml:2489-2506), the pair of the two field types, and
/// the pair that clashed. The left rest, linked to the right one by the
/// tail unification (`Tnil, Tnil`, ctype.ml:2412), has its descriptor back
/// (`rest1.desc <- d1`, ctype.ml:2510), and so has the left object
/// (`t1'.desc <- d1`, ctype.ml:2437).
/// Reaches: R3e.
#[test]
fn common_fields_unify_in_name_order_and_a_failure_restores_the_rests() {
    let mut c = checker(Mode::Explain);
    let (int, string, unit) = (constr(&mut c, INT, &[]), constr(&mut c, STRING, &[]), constr(&mut c, UNIT, &[]));
    let (nil1, nil2) = (nil_at(&mut c, 2), nil_at(&mut c, 2));
    let (left, lf) = obj(&mut c, &[("b", false, int), ("a", false, int)], nil1);
    let (right, rf) = obj(&mut c, &[("a", false, string), ("b", false, unit)], nil2);
    assert!(c.unify(&mut NoOutside, left, right).is_err());
    assert_eq!(c.trace.len(), 4, "{:?}", c.trace);
    assert_eq!(c.trace[0], [left, right]);
    let [f1, f2] = c.trace[1];
    for (made, source) in [(f1, lf[1]), (f2, rf[0])] {
        assert_ne!(made, source);
        assert_eq!(c.g.nodes[made.0 as usize].a, c.g.nodes[source.0 as usize].a, "name and cell");
        assert_eq!(child(&mut c, made, 0), child(&mut c, source, 0));
        let rest = child(&mut c, made, 1);
        let rest = c.g.nodes[rest.0 as usize];
        assert_eq!(c.extras.descriptors[rest.a as usize], ExtraDescriptor::Nil);
    }
    let types = [child(&mut c, lf[1], 0), child(&mut c, rf[0], 0)];
    assert_eq!(c.trace[2], types);
    assert_eq!(c.trace[3], [int, string]);
    assert_eq!(c.g.repr(nil1), nil1);
    assert_eq!(c.g.repr(left), left);
}

/// `unify_mutability` (ctype.ml:2516-2535), arm by arm:
///
/// ```text
/// | Mutability_value Immutable, Mutability_value Mutable ->
///   if open1 then set_mutability r1 (Mutability_value Asttypes.Mutable)
///   else raise (Unify [])
/// | Mutability_value Mutable, Mutability_value Immutable ->
///   if open2 then set_mutability r2 (Mutability_value Asttypes.Mutable)
///   else raise (Unify [])
/// ...
/// set_mutability r2 (Mutability_link r1)
/// ```
///
/// `open1` and `open2` are read before the rests are unified
/// (ctype.ml:2476): an open immutable row against a closed mutable one is
/// promoted although the tail unification closes it first. The right
/// class is linked to the left one whatever the values. A restore puts
/// both writes back (`Cmutability`, btype.ml:745-747). The same answers
/// are observed on the old checker
/// (`differential::tests::old_checker_duplicates_the_cells_of_an_open_row`).
/// Reaches: R3e.
#[test]
fn mutability_is_promoted_on_the_open_side_and_classes_merge() {
    // (left open, left mutable, right open, right mutable) -> unifies
    let cases = [
        (true, false, true, true, true),
        (true, true, true, false, true),
        (true, false, false, true, true),
        (false, false, true, true, false),
        (false, true, true, false, true),
        (true, true, false, false, false),
        (false, false, false, true, false),
        (false, false, false, false, true),
        (false, true, false, true, true),
    ];
    for (open1, mut1, open2, mut2, unifies) in cases {
        let mut c = checker(Mode::Success);
        let int = constr(&mut c, INT, &[]);
        let rest1 = if open1 { var(&mut c) } else { nil_at(&mut c, 2) };
        let rest2 = if open2 { var(&mut c) } else { nil_at(&mut c, 2) };
        let (left, lf) = obj(&mut c, &[("x", mut1, int)], rest1);
        let (right, rf) = obj(&mut c, &[("x", mut2, int)], rest2);
        let (r1, r2) = (class(&c, lf[0]), class(&c, rf[0]));
        let descriptors = c.extras.descriptors.clone();
        let token = c.g.speculate();
        let result = c.unify(&mut NoOutside, left, right);
        assert_eq!(result.is_ok(), unifies, "{open1} {mut1} {open2} {mut2}");
        assert_eq!(c.extras.descriptors, descriptors);
        if unifies {
            assert_eq!(class(&c, rf[0]), r1, "the right class links to the left");
            assert_eq!(cell_mutable(&c.g, r1), mut1 || mut2);
        }
        c.restore(token);
        assert_eq!((class(&c, lf[0]), class(&c, rf[0])), (r1, r2));
        assert_eq!((cell_mutable(&c.g, r1), cell_mutable(&c.g, r2)), (mut1, mut2));
    }
}

/// `make_rowvar` (ctype.ml:2445-2465) when both lists are used as they
/// are: `va` is the left rest, and of a named left rest and an unnamed
/// right one the right takes the name (`Tvar (Some _ as name), _ -> if
/// use2 then set_name rest2 name`) before the two are unified, so the
/// name survives the link of the left variable to the right
/// (ctype.ml:2242-2243).
/// Reaches: R3e.
#[test]
fn the_row_variable_keeps_a_name() {
    let mut c = checker(Mode::Success);
    let int = constr(&mut c, INT, &[]);
    let (rest1, rest2) = (var_at(&mut c, 3), var(&mut c));
    c.g.nodes[rest1.0 as usize].a = 7;
    let (left, _) = obj(&mut c, &[("x", false, int)], rest1);
    let (right, _) = obj(&mut c, &[("x", false, int)], rest2);
    c.unify(&mut NoOutside, left, right).unwrap();
    assert_eq!(c.g.repr(rest1), rest2);
    assert_eq!(c.g.nodes[rest2.0 as usize].a, 7);
    assert_eq!(c.g.nodes[rest2.0 as usize].level, 2);
}

/// What a failure leaves of the name `make_rowvar` gave (ctype.ml:2477-2478,
/// 2508-2513): `let d1 = rest1.desc and d2 = rest2.desc` is read after
/// `make_rowvar`, so the descriptor a failure puts back on the right rest
/// is the named one (`set_name rest2 name`, ctype.ml:2458). `{x: int, ..}`
/// with a named rest against `{x: string, ..}` in `Mode::Explain`: the
/// left rest, linked to the right one by the tail unification, is a
/// variable of its own again, and the right rest keeps the name.
/// Reaches: R3e.
#[test]
fn a_failure_keeps_the_name_the_row_variable_was_given() {
    let mut c = checker(Mode::Explain);
    let (int, string) = (constr(&mut c, INT, &[]), constr(&mut c, STRING, &[]));
    let (rest1, rest2) = (var_at(&mut c, 3), var(&mut c));
    c.g.nodes[rest1.0 as usize].a = 7;
    let (left, _) = obj(&mut c, &[("x", false, int)], rest1);
    let (right, _) = obj(&mut c, &[("x", false, string)], rest2);
    assert!(c.unify(&mut NoOutside, left, right).is_err());
    assert_eq!(c.g.repr(rest1), rest1);
    assert_eq!(c.g.nodes[rest1.0 as usize].a, 7);
    assert_eq!(c.g.repr(rest2), rest2);
    assert_eq!(c.g.nodes[rest2.0 as usize].a, 7);
}

/// The arms of unify3 beside the object's (ctype.ml:2322-2324, 2412-2413,
/// 2424). Two field nodes go to `unify_fields` with no link of their own
/// (`Tfield _, Tfield _ -> unify_fields env t1' t2'`): the rests are
/// unified and the two field nodes stay two. Two `Tnil` link. Two
/// polymorphic types without variables link and unify their bodies. An
/// object against a tuple, and a field against `Tnil`, clash.
/// Reaches: R3e.
#[test]
fn the_other_arms_of_objects() {
    let mut c = checker(Mode::Success);
    let int = constr(&mut c, INT, &[]);
    let (rest1, rest2) = (var(&mut c), var(&mut c));
    let (_, lf) = obj(&mut c, &[("x", false, int)], rest1);
    let (_, rf) = obj(&mut c, &[("x", false, int)], rest2);
    c.unify(&mut NoOutside, lf[0], rf[0]).unwrap();
    assert_eq!(c.g.repr(rest1), rest2);
    assert_eq!((c.g.repr(lf[0]), c.g.repr(rf[0])), (lf[0], rf[0]));

    let (nil1, nil2) = (nil_at(&mut c, 2), nil_at(&mut c, 2));
    c.unify(&mut NoOutside, nil1, nil2).unwrap();
    assert_eq!(c.g.repr(nil1), nil2);

    let v = var(&mut c);
    let (p1, p2) = (poly_at(&mut c, 2, v), poly_at(&mut c, 2, int));
    c.unify(&mut NoOutside, p1, p2).unwrap();
    assert_eq!((c.g.repr(p1), c.g.repr(v)), (p2, int));

    let nil = nil_at(&mut c, 2);
    let (object, fields) = obj(&mut c, &[("x", false, int)], nil);
    let pair = tuple(&mut c, &[int, int]);
    assert!(c.unify(&mut NoOutside, object, pair).is_err());
    let nil = nil_at(&mut c, 2);
    assert!(c.unify(&mut NoOutside, fields[0], nil).is_err());
}

/// Where the occurrence tests cross an object. `occur_rec` does not
/// (`| Tobject _ | Tvariant _ -> ()`, ctype.ml:1403): a variable is bound
/// to an object that holds it. `deep_occur` does (`| Tobject ty | Tlink ty
/// | Tsubst ty -> deep_occur_budget t0 budget ty`, ctype.ml:1735), and it
/// decides the route of a variable against a constructor (`Tvar _,
/// Tconstr _ when deep_occur t1 t2 -> unify2 env t1 t2`, ctype.ml:
/// 2240-2241). The two differ for `v` (level 2) against `id<obj>` (level
/// 3) where `obj = {x: v}` is at level 1 and `type id<'a> = 'a`: unify2
/// expands the constructor to `obj` and lowers both sides to the lower of
/// the two expanded levels, 1 (ctype.ml:2283-2285), before unify3 links
/// `v` to the constructor node (`occur` finds nothing: ctype.ml:2316-2319).
/// Without the route the binding would lower the constructor to the
/// variable's level, 2. In both modes.
/// Reaches: R3e.
#[test]
fn the_route_of_a_variable_crosses_an_object_and_the_occurrence_test_does_not() {
    for mode in [Mode::Success, Mode::Explain] {
        let mut c = checker(mode);
        let v = var(&mut c);
        let nil = nil_at(&mut c, 2);
        let (object, _) = obj(&mut c, &[("x", false, v)], nil);
        c.unify(&mut NoOutside, v, object).unwrap();
        assert_eq!(c.g.repr(v), object, "{mode:?}");

        let mut c = checker(mode);
        let id = c.types.rows.len() as u32;
        c.types.rows.push(c.types.rows[PHANTOM as usize]);
        let param = var_at(&mut c, GENERIC);
        abbreviation(&mut c, id, &[param], param);
        let v = var(&mut c);
        let nil = nil_at(&mut c, 1);
        let cell = cell(&mut c, false);
        let field = field_at(&mut c, 1, "x", cell, v, nil);
        let object = extended_at(&mut c, 1, ExtraDescriptor::Object, &[field]);
        let wrapped = constr_at(&mut c, 3, id, &[object]);
        c.unify(&mut NoOutside, v, wrapped).unwrap();
        assert_eq!(c.g.repr(v), wrapped, "{mode:?}");
        assert_eq!(c.g.nodes[wrapped.0 as usize].level, 1, "{mode:?}");
    }
}

/// A scheme `({.. a, x} as 'r, 'r)` whose row ends in a generic variable,
/// and one that ends in `Tnil`, captured as templates.
fn object_scheme(c: &mut Checker, open: bool, fields: u32) -> (Template, Vec<Ty>) {
    let mut nodes = Vec::new();
    let template = scheme(c, |c| {
        let int = constr(c, INT, &[]);
        let rest = if open { var(c) } else { nil_at(c, c.g.level) };
        let labels: Vec<String> = (0..fields).map(|at| format!("f{at:05}")).collect();
        let list: Vec<(&str, bool, Ty)> =
            labels.iter().enumerate().map(|(at, label)| (label.as_str(), at % 2 == 1, int)).collect();
        let (object, made) = obj(c, &list, rest);
        nodes = made;
        tuple(c, &[object, object])
    });
    (template, nodes)
}

/// An instance duplicates the cells of an open row and shares those of a
/// closed one (compiler/ml/btype.ml:527-530):
///
/// ```text
/// let mutability =
///   if fresh_mutability || row_terminator_generic f_.rest then
///     dup_mutability f_.mutability
///   else mutability_ref_repr f_.mutability
/// ```
///
/// Two instances of the open scheme: each field has a new descriptor row
/// and a cell that is neither the scheme's nor the other instance's, with
/// the scheme's value; the scheme's cells are their own representatives
/// again after each instance (`end_type_copy_session`, btype.ml:449-456).
/// An instance of the closed scheme makes no descriptor row and no cell.
/// `template_has_open_row` tells the two apart. Observed on the old
/// checker: `old_checker_duplicates_the_cells_of_an_open_row`.
/// Reaches: R3e.
#[test]
fn an_instance_duplicates_the_cells_of_an_open_row() {
    let field_of = |c: &mut Checker, root: Ty, index: u32| {
        let object = child(c, root, 0);
        let mut at = child(c, object, 0);
        for _ in 0..index {
            at = child(c, at, 1);
        }
        c.g.repr(at)
    };
    let mut c = checker(Mode::Success);
    let (open, scheme_fields) = object_scheme(&mut c, true, 2);
    let has = |c: &Checker, template| {
        let slots = super::template::slots(&c.g.template_lists, &c.g.template_pools, template);
        super::rows::template_has_open_row(&c.g.template_nodes, slots, &c.extras.descriptors, template)
    };
    assert!(has(&c, open));
    let descriptors = c.extras.descriptors.len();
    let (first, second) = (c.instance_open(open), c.instance_open(open));
    assert_eq!(c.extras.descriptors.len(), descriptors + 4);
    for index in 0..2 {
        let source = class(&c, scheme_fields[index as usize]);
        let (a, b) = (field_of(&mut c, first, index), field_of(&mut c, second, index));
        let (ca, cb) = (class(&c, a), class(&c, b));
        assert!(ca != cb && ca != source && cb != source);
        assert_eq!(cell_mutable(&c.g, ca), index == 1);
        assert_eq!(c.g.nodes[source.0 as usize], cell_node(index == 1), "the session ended");
    }
    assert!(c.extras.session.is_empty());

    let mut c = checker(Mode::Success);
    let (closed, scheme_fields) = object_scheme(&mut c, false, 2);
    assert!(!has(&c, closed));
    let (descriptors, nodes) = (c.extras.descriptors.len(), c.g.nodes.len());
    let root = c.instance_open(closed);
    assert_eq!(c.extras.descriptors.len(), descriptors);
    let field = field_of(&mut c, root, 0);
    assert_eq!(class(&c, field), class(&c, scheme_fields[0]));
    let with_pass = c.g.nodes.len() - nodes;
    let nodes = c.g.nodes.len();
    c.instance(closed);
    assert_eq!(c.g.nodes.len() - nodes, with_pass, "no cell made");
}

/// Steps of objects, as relations between n = 1,000 and n = 10,000 fields
/// (name comparisons of the sort are not steps: O(n log n) byte
/// comparisons, stated in `flatten_fields`):
/// - unifying two closed objects of n common fields, the left list in
///   reverse name order: at most 11 times;
/// - unifying `{.. f0..fn}` with `{.. g0..gn}`, n fields built on each
///   side: at most 11 times, and 2n + 1 nodes made;
/// - an instance of an open row of n fields (the terminator of the row is
///   found once, not once per field, btype.ml:474-506): at most 11 times;
/// - an instance of a closed row through `Checker::instance`: exactly the
///   steps of `Graph::instance` (no pass).
///
/// Reaches: R3e.
#[test]
fn objects_of_ten_thousand_fields_are_linear() {
    let common = |n: u32| {
        let mut c = checker(Mode::Success);
        let int = constr(&mut c, INT, &[]);
        let labels: Vec<String> = (0..n).map(|at| format!("f{at:05}")).collect();
        let forward: Vec<(&str, bool, Ty)> = labels.iter().map(|label| (label.as_str(), false, int)).collect();
        let backward: Vec<(&str, bool, Ty)> = forward.iter().rev().copied().collect();
        let (nil1, nil2) = (nil_at(&mut c, 2), nil_at(&mut c, 2));
        let (left, _) = obj(&mut c, &backward, nil1);
        let (right, _) = obj(&mut c, &forward, nil2);
        steps::scope(|| c.unify(&mut NoOutside, left, right).unwrap())
    };
    let (small, large) = (common(1_000), common(10_000));
    assert!(large <= 11 * small, "common: {small} {large}");

    let disjoint = |n: u32| {
        let mut c = checker(Mode::Success);
        let int = constr(&mut c, INT, &[]);
        let f: Vec<String> = (0..n).map(|at| format!("f{at:05}")).collect();
        let g: Vec<String> = (0..n).map(|at| format!("g{at:05}")).collect();
        let f: Vec<(&str, bool, Ty)> = f.iter().map(|label| (label.as_str(), false, int)).collect();
        let g: Vec<(&str, bool, Ty)> = g.iter().map(|label| (label.as_str(), false, int)).collect();
        let (rest1, rest2) = (var(&mut c), var(&mut c));
        let (left, _) = obj(&mut c, &f, rest1);
        let (right, _) = obj(&mut c, &g, rest2);
        let nodes = c.g.nodes.len() as u32;
        let count = steps::scope(|| c.unify(&mut NoOutside, left, right).unwrap());
        assert_eq!(c.g.nodes.len() as u32 - nodes, 2 * n + 1);
        count
    };
    let (small, large) = (disjoint(1_000), disjoint(10_000));
    assert!(large <= 11 * small, "disjoint: {small} {large}");

    let instance = |n: u32| {
        let mut c = checker(Mode::Success);
        let (open, _) = object_scheme(&mut c, true, n);
        steps::scope(|| {
            c.instance_open(open);
        })
    };
    let (small, large) = (instance(1_000), instance(10_000));
    assert!(large <= 11 * small, "instance: {small} {large}");

    let mut c = checker(Mode::Success);
    let (closed, _) = object_scheme(&mut c, false, 10_000);
    let through = steps::scope(|| {
        c.instance(closed);
    });
    let kernel = steps::scope(|| {
        c.g.instance(closed);
    });
    assert_eq!(through, kernel);
}

/// The stack entry of a flattened field is 12 bytes; a cell is a node.
#[test]
fn sizes_of_object_rows() {
    assert_eq!(std::mem::size_of::<FieldRef>(), 12);
    assert_eq!(std::mem::size_of::<ExtraDescriptor>(), 12);
    assert_eq!(std::mem::size_of_val(&cell_node(true)), 16);
}

// ---------------------------------------------------------------------------
// R3f: polymorphic variant rows (section 8.6, decision 34).
// ---------------------------------------------------------------------------

use super::rows::{FieldRepr, RES_EITHER, RES_KIND, field_repr, published_slots};
use super::segment::{RowFieldKind, RowFieldRow, VariantRow};

/// One tag of a hand-built row.
#[derive(Clone, Copy)]
pub(super) enum Tag {
    /// `Rpresent`, with its argument or none.
    Present(Option<Ty>),
    Absent,
    /// `Reither (c, tl, m, ref None)` with at most one type.
    Either(bool, Option<Ty>, bool),
}

/// An unopened variant node at `level`, as a segment publishes one
/// (tc/bridge/from_old.rs, `variant`): the slots are the tags' types in
/// order, then `more`; each `Reither` field has the slot its reference
/// will have (`Extras::from_segment`). `name` is a path index or `NONE`.
pub(super) fn variant_at(c: &mut Checker, level: u32, tags: &[(&str, Tag)], more: Ty, closed: bool, name: u32) -> Ty {
    let start = c.extras.row_fields.len() as u32;
    let mut slots = Vec::new();
    for &(label, tag) in tags {
        let name = name_index(c, label);
        let (ty, kind) = match tag {
            Tag::Present(ty) => (ty, RowFieldKind::Present),
            Tag::Absent => (None, RowFieldKind::Absent),
            Tag::Either(constant, ty, matched) => (ty, RowFieldKind::Either { constant, matched }),
        };
        let types = Range { start: slots.len() as u32, len: u32::from(ty.is_some()) };
        slots.extend(ty);
        c.extras.row_fields.push(RowFieldRow { name, types, link: NONE, kind });
    }
    let more_slot = slots.len() as u32;
    slots.push(more);
    let row = VariantRow {
        fields: Range { start, len: tags.len() as u32 },
        more: more_slot,
        name,
        name_arguments: Range::default(),
        closed,
        fixed: false,
    };
    let mut slot = published_slots(row, &c.extras.row_fields);
    for field in &mut c.extras.row_fields[start as usize..] {
        if matches!(field.kind, RowFieldKind::Either { .. }) {
            field.link = slot;
            slot += 1;
        }
    }
    c.extras.variants.push(row);
    let index = c.extras.variants.len() as u32 - 1;
    extended_at(c, level, ExtraDescriptor::Variant(index), &slots)
}

/// [`name`], under a name that a parameter called `name` does not hide.
fn name_index(c: &mut Checker, text: &str) -> u32 {
    name(c, text)
}

/// The row of `ty` as `row_repr` gives it (compiler/ml/btype.ml:126-135):
/// every tag with its field read through its references, outermost node
/// first; the last node's row; the representative of its `more`.
pub(super) fn read_row(c: &mut Checker, ty: Ty) -> (Vec<(String, FieldRepr)>, VariantRow, Ty) {
    let mut at = c.g.repr(ty);
    let mut tags = Vec::new();
    loop {
        let node = c.g.nodes[at.0 as usize];
        let ExtraDescriptor::Variant(row) = c.extras.descriptors[node.a as usize] else {
            panic!("not a variant");
        };
        let row = c.extras.variants[row as usize];
        for index in row.fields.start..row.fields.start + row.fields.len {
            let field = c.extras.row_fields[index as usize];
            let label = String::from_utf8(c.extras.names.text(field.name).to_vec()).unwrap();
            tags.push((label, field_repr(&c.g, node.b, node.arity(), field)));
        }
        let more = c.g.repr(c.g.lists[(node.b + row.more) as usize]);
        let inner = c.g.nodes[more.0 as usize];
        let variant = inner.head & EXTENDED != 0
            && matches!(c.extras.descriptors[inner.a as usize], ExtraDescriptor::Variant(_));
        if !variant {
            return (tags, row, more);
        }
        at = more;
    }
}

/// [`read_row`] as text: `[closed fixed A B() C- D?cm1 | more as name]`:
/// a present tag, one with an argument, an absent one, a `Reither` one
/// with its flags and how many types it has; `more` is `'` (a variable),
/// `nil` or `t` (a constructor).
pub(super) fn shape(c: &mut Checker, ty: Ty) -> String {
    let (tags, row, more) = read_row(c, ty);
    let mut text = String::from("[");
    for flag in [(row.closed, "closed "), (row.fixed, "fixed ")] {
        if flag.0 {
            text.push_str(flag.1);
        }
    }
    for (label, field) in tags {
        text.push_str(&label);
        match field.kind {
            RowFieldKind::Present if field.first.0 == NONE => {}
            RowFieldKind::Present => text.push_str("()"),
            RowFieldKind::Absent => text.push('-'),
            RowFieldKind::Either { constant, matched } => {
                text.push('?');
                text.push_str(if constant { "c" } else { "" });
                text.push_str(if matched { "m" } else { "" });
                text.push_str(&field.types.to_string());
            }
        }
        text.push(' ');
    }
    let node = c.g.nodes[more.0 as usize];
    text.push_str(match node.tag() {
        VAR => "| '",
        CONSTR => "| t",
        _ => "| nil",
    });
    if row.name != NONE {
        text.push_str(&format!(" as {}", row.name));
    }
    text.push(']');
    text
}

/// The rows unification must not write (section 8.6, decision 18).
type Rows = (Vec<ExtraDescriptor>, Vec<VariantRow>, Vec<RowFieldRow>);

fn rows_now(c: &Checker) -> Rows {
    (c.extras.descriptors.clone(), c.extras.variants.clone(), c.extras.row_fields.clone())
}

/// Every row that existed at `before` is as it was.
fn assert_rows_kept(c: &Checker, before: &Rows) {
    assert_eq!(c.extras.descriptors[..before.0.len()], before.0[..], "a descriptor row was written");
    assert_eq!(c.extras.variants[..before.1.len()], before.1[..], "a variant row was written");
    assert_eq!(c.extras.row_fields[..before.2.len()], before.2[..], "a row-field row was written");
}

/// Opening a node (section 8.6, decision 34): `[< #A(int) | #B | #C(int)]`
/// with `#A` and `#B` `Reither` and `#C` present has three published
/// slots (`int`, `int`, `more`). Opened it has five: slot 3 is `#A`'s
/// first chain node, `Reither (false, [int], false, e)` with a new
/// unresolved `e`, and so is `#A`'s type slot; slot 4 is `#B`'s unresolved
/// reference. Three nodes, one holder; no row is made or written; every
/// field reads as before (`row_field_repr`, compiler/ml/btype.ml:112-121),
/// except that a `Reither` field now names its reference. A second
/// opening, and the opening of a row without a `Reither` field, do
/// nothing.
/// Reaches: R3f.
#[test]
fn opening_a_row_gives_each_reither_field_a_reference() {
    let mut c = checker(Mode::Success);
    let (a, b) = (constr(&mut c, INT, &[]), constr(&mut c, INT, &[]));
    let more = var(&mut c);
    let tags = [
        ("A", Tag::Either(false, Some(a), false)),
        ("B", Tag::Either(true, None, false)),
        ("C", Tag::Present(Some(b))),
    ];
    let ty = variant_at(&mut c, 2, &tags, more, true, NONE);
    let (before, _, _) = read_row(&mut c, ty);
    let rows = rows_now(&c);
    let nodes = c.g.nodes.len();
    let opened = *c.open_row(ty);
    assert_eq!(rows_now(&c), rows, "no row made or written");
    assert_eq!(c.g.nodes.len() - nodes, 3);
    assert_eq!(c.extras.holders.len(), 1);
    assert_eq!(opened, c.g.nodes[ty.0 as usize]);
    assert_eq!(opened.arity(), 5);
    let slot = |c: &Checker, index: u32| c.g.lists[(opened.b + index) as usize];
    let first = slot(&c, 3);
    assert_eq!(slot(&c, 0), first, "the type slot names the chain node");
    assert_eq!((slot(&c, 1), slot(&c, 2)), (b, more));
    let chain = c.g.nodes[first.0 as usize];
    assert_eq!((chain.tag(), chain.head & EXTENDED, chain.a & RES_KIND), (TUPLE, 0, RES_EITHER));
    assert_eq!((chain.arity(), chain.level, c.g.lists[chain.b as usize]), (2, 2, a));
    let end = c.g.lists[chain.b as usize + 1];
    assert_eq!(c.extras.holders[c.g.nodes[end.0 as usize].b as usize].node, first);
    for reference in [end, slot(&c, 4)] {
        let node = c.g.nodes[reference.0 as usize];
        assert_eq!((node.tag(), node.level, node.a), (VAR, 2, NONE));
    }
    let (after, _, _) = read_row(&mut c, ty);
    for ((_, was), (_, is)) in before.iter().zip(&after) {
        assert_eq!((was.first, was.types, was.kind), (is.first, is.types, is.kind));
    }
    assert_eq!((after[0].1.end, after[1].1.end, after[2].1.end), (end, slot(&c, 4), Ty(NONE)));
    let nodes = c.g.nodes.len();
    assert_eq!(*c.open_row(ty), opened);
    let plain = variant_at(&mut c, 2, &[("C", Tag::Present(None))], more, true, NONE);
    let node = c.g.nodes[plain.0 as usize];
    assert_eq!(*c.open_row(plain), node);
    assert_eq!(c.g.nodes.len(), nodes + 1, "only the node this test pushed");
}

/// Two open rows with no tag in common (compiler/ml/ctype.ml:380-386,
/// 2544-2548, 2593-2615):
///
/// ```text
/// | [p1], _ when not (List.mem_assoc (fst p1) fi2) -> (fi1, fi2, [])
/// ...
/// else newty2 (Ext_pervasives.min_int rm1.level rm2.level) (Tvar None)
/// ...
/// let ty = newgenty (Tvariant {row0 with row_fields = rest}) in
/// update_level !env rm.level ty;
/// link_type rm ty
/// ```
///
/// `[> #A(int)]` against `[> #B]`: no pair; `more` is a new variable at
/// level 2; row 2's variable becomes a new row `[#A(int) | more]` and row
/// 1's a new row `[#B | more]`, both at the level of the variable they
/// replace. Three nodes. The left node is linked to the right one
/// (`link_type t1' t2`, ctype.ml:2331), whose row now reads `B A()`.
/// Reaches: R3f.
#[test]
fn an_open_row_takes_the_tags_it_lacks() {
    let mut c = checker(Mode::Success);
    let int = constr(&mut c, INT, &[]);
    let (rm1, rm2) = (var(&mut c), var(&mut c));
    let left = variant_at(&mut c, 2, &[("A", Tag::Present(Some(int)))], rm1, false, NONE);
    let right = variant_at(&mut c, 2, &[("B", Tag::Present(None))], rm2, false, NONE);
    let rows = rows_now(&c);
    let nodes = c.g.nodes.len() as u32;
    c.unify(&mut NoOutside, left, right).unwrap();
    assert_rows_kept(&c, &rows);
    assert_eq!(c.g.nodes.len() as u32 - nodes, 3, "a variable and two rows");
    assert_eq!(c.g.repr(left), right);
    assert_eq!(shape(&mut c, right), "[B A() | ']");
    assert_eq!(shape(&mut c, rm1), "[B | ']");
    assert_eq!(shape(&mut c, rm2), "[A() | ']");
    let (_, _, more) = read_row(&mut c, right);
    assert!(more.0 >= nodes);
    assert_eq!(c.g.nodes[more.0 as usize].level, 2);
    for built in [rm1, rm2] {
        let built = c.g.repr(built);
        assert_eq!(c.g.nodes[built.0 as usize].level, 2, "lowered from the generic level");
    }
    // Unifying them again is one node on both sides.
    let nodes = c.g.nodes.len();
    c.unify(&mut NoOutside, left, right).unwrap();
    assert_eq!(c.g.nodes.len(), nodes);
}

/// A closed row closes the other and takes nothing; the static row
/// (compiler/ml/ctype.ml:2549, 2593-2615, 2626-2632):
///
/// ```text
/// and closed = row1.row_closed || row2.row_closed in
/// ...
/// if static_row row1 then
///   let rm = row_more row1 in
///   if is_Tvar rm then link_type rm (newty2 rm.level Tnil)
/// ```
///
/// `[#A(int) | #B]` closed against `[> #A(int)]`, in both orders: one
/// pair, `#B` goes to the open row, both rows get a closed rest, the two
/// `int` are unified, and since row 1 read again (`static_row` calls
/// `row_repr`, btype.ml:162-170) is closed with no `Reither` field, the
/// new variable becomes `Tnil`. Four nodes: the variable, two rows, the
/// `Tnil`.
/// Reaches: R3f.
#[test]
fn a_closed_row_closes_the_other_and_a_static_row_ends_in_nil() {
    for swap in [false, true] {
        let mut c = checker(Mode::Success);
        let (i1, i2) = (constr(&mut c, INT, &[]), constr(&mut c, INT, &[]));
        let (rm1, rm2) = (var(&mut c), var(&mut c));
        let tags = [("A", Tag::Present(Some(i1))), ("B", Tag::Present(None))];
        let closed = variant_at(&mut c, 2, &tags, rm1, true, NONE);
        let open = variant_at(&mut c, 2, &[("A", Tag::Present(Some(i2)))], rm2, false, NONE);
        let rows = rows_now(&c);
        let nodes = c.g.nodes.len();
        let (left, right) = if swap { (open, closed) } else { (closed, open) };
        c.unify(&mut NoOutside, left, right).unwrap();
        assert_rows_kept(&c, &rows);
        assert_eq!(c.g.nodes.len() - nodes, 4, "swap {swap}");
        assert_eq!(shape(&mut c, right), "[closed A() B | nil]", "swap {swap}");
        assert_eq!(shape(&mut c, rm2), "[closed B | nil]");
        assert_eq!(shape(&mut c, rm1), "[closed | nil]");
        assert_eq!(c.g.repr(i1), c.g.repr(i2), "the arguments of the common tag are unified");
    }
}

/// The two clashes of a row that may not gain a tag, in `Mode::Explain`
/// (compiler/ml/ctype.ml:2560-2569, 2592-2600, 2633-2637):
///
/// ```text
/// then raise (Unify [(mkvariant [] true, mkvariant [] true)]);
/// ...
/// (if (rest <> [] && (row.row_closed || row_fixed row)) || ...
///  then
///    let t1 = mkvariant [] true and t2 = mkvariant rest false in
///    raise (Unify [(if row == row1 then (t1, t2) else (t2, t1))]));
/// ...
/// with exn -> log_type rm1; rm1.desc <- md1; log_type rm2; rm2.desc <- md2;
/// ```
///
/// Closed `[#A]` against open `[> #B]`: `set_more row2 [A]` links row 2's
/// variable; `set_more row1 [B]` clashes with the pair (an empty closed
/// row, an open row of `#B`). Afterwards row 2's variable is a variable
/// again and the left node is not linked (`t1'.desc <- d1`, ctype.ml:2437).
/// Closed `[#A]` against closed `[#B]`: the empty type, before anything is
/// linked; the pair is two empty closed rows.
/// Reaches: R3f.
#[test]
fn a_closed_row_refuses_a_tag_and_the_empty_type_is_a_clash() {
    for both_closed in [false, true] {
        let mut c = checker(Mode::Explain);
        let (rm1, rm2) = (var(&mut c), var(&mut c));
        let left = variant_at(&mut c, 2, &[("A", Tag::Present(None))], rm1, true, NONE);
        let right = variant_at(&mut c, 2, &[("B", Tag::Present(None))], rm2, both_closed, NONE);
        let rows = rows_now(&c);
        assert!(c.unify(&mut NoOutside, left, right).is_err());
        assert_rows_kept(&c, &rows);
        assert_eq!((c.g.repr(left), c.g.repr(rm1), c.g.repr(rm2)), (left, rm1, rm2));
        assert_eq!(c.g.nodes[rm2.0 as usize].tag(), VAR);
        assert_eq!(shape(&mut c, left), "[closed A | ']");
        let trace = c.trace.clone();
        assert_eq!(trace.len(), 2);
        assert_eq!(trace[0], [left, right]);
        let pair = [shape(&mut c, trace[1][0]), shape(&mut c, trace[1][1])];
        let expected = if both_closed { ["[closed | ']", "[closed | ']"] } else { ["[closed | ']", "[B | ']"] };
        assert_eq!(pair, expected, "both closed {both_closed}");
        assert!(c.frames.is_empty() && c.saved.is_empty());
    }
}

/// `Reither` against a present tag, and `filter_row_fields`
/// (compiler/ml/ctype.ml:388-397, 2707-2713):
///
/// ```text
/// | Reither (_, _, false, e) when erase -> set_row_field e Rabsent; fi
/// ...
/// | Reither (false, tl, _, e1), Rpresent (Some t2) when not fixed1 -> (
///   set_row_field e1 f2;
///   update_level !env (repr more).level t2;
///   try List.iter (fun t1 -> unify env t1 t2) tl
/// ```
///
/// `[< #A(int) | #B]` (both `Reither`, closed) against `[> #A(int)]`: `#A`
/// becomes present and its type is unified with the right one; `#B`
/// stays `Reither` and goes to the open row with its reference (the old
/// checker shows the same row: `[closed #A(int) #B?c^0() | ']`,
/// `differential::tests::old_checker_resolves_a_shared_reference_for_
/// every_holder`). Against the closed `[#A(int)]`, `#B` is erased: absent
/// and not in the rest, and the row is static.
/// Reaches: R3f.
#[test]
fn a_reither_tag_becomes_present_and_a_closed_row_erases_the_others() {
    for closed in [false, true] {
        let mut c = checker(Mode::Success);
        let (i1, i2) = (constr(&mut c, INT, &[]), constr(&mut c, INT, &[]));
        let (rm1, rm2) = (var(&mut c), var(&mut c));
        let tags = [("A", Tag::Either(false, Some(i1), false)), ("B", Tag::Either(true, None, false))];
        let left = variant_at(&mut c, 2, &tags, rm1, true, NONE);
        let right = variant_at(&mut c, 2, &[("A", Tag::Present(Some(i2)))], rm2, closed, NONE);
        let rows = rows_now(&c);
        c.unify(&mut NoOutside, left, right).unwrap();
        assert_rows_kept(&c, &rows);
        assert_eq!(c.g.repr(i1), c.g.repr(i2));
        let expected = if closed { "[closed A() | nil]" } else { "[closed A() B?c0 | ']" };
        assert_eq!(shape(&mut c, right), expected, "closed {closed}");
    }
}

/// How a test makes a tag from the `int` node of its row.
type Kind = fn(Ty) -> Tag;

/// Two rows, each with the one tag `X` of kind `left` and `right`, both
/// open; what `X` is in the right row afterwards, or `None` for a clash.
fn tag_pair(left: Kind, right: Kind, fixed: bool) -> Option<String> {
    let mut c = checker(Mode::Success);
    let (i1, i2) = (constr(&mut c, INT, &[]), constr(&mut c, INT, &[]));
    let rm1 = var(&mut c);
    // A row whose `more` is a constructor is fixed (`row_fixed`,
    // compiler/ml/btype.ml:153-160).
    let rm2 = if fixed { constr(&mut c, T, &[]) } else { var(&mut c) };
    let l = variant_at(&mut c, 2, &[("X", left(i1))], rm1, false, NONE);
    let r = variant_at(&mut c, 2, &[("X", right(i2))], rm2, false, NONE);
    let rows = rows_now(&c);
    let result = c.unify(&mut NoOutside, l, r);
    assert_rows_kept(&c, &rows);
    result.ok()?;
    let text = shape(&mut c, r);
    Some(text.split(' ').next().unwrap().trim_start_matches('[').to_string())
}

/// `unify_row_field`, one pair of kinds at a time, in the order of its
/// arms (compiler/ml/ctype.ml:2639-2726). `X()` is present with an
/// argument, `X` present without, `X-` absent, `X?cm2` `Reither` with its
/// flags and two types.
///
/// - `Rpresent (Some t1), Rpresent (Some t2) -> unify env t1 t2`;
///   `Rpresent None, Rpresent None -> ()`.
/// - Two `Reither`, no row fixed, neither matched (ctype.ml:2672-2704):
///   each side gains the types of the other it lacks (`remq`), `c` is
///   `c1 || c2`. With one matched (`redo`, ctype.ml:2659-2671) the types
///   are unified first: `if c1 || c2 then raise (Unify [])`; otherwise
///   the two `int` become one node and neither side gains a type.
/// - Two `Reither` of one length, a row fixed, neither constant (PR#7496,
///   ctype.ml:2648-2657): both get a `Reither` with no type and one new
///   reference, and the types are unified pairwise.
/// - `Reither (_, _, false, e1), Rabsent when not fixed1 -> set_row_field
///   e1 f2`, and mirrored; a matched one clashes.
/// - `Reither (false, tl, _, e1), Rpresent (Some t2) when not fixed1`, and
///   mirrored; `Reither (true, [], _, e1), Rpresent None`, and mirrored.
/// - `| _ -> raise (Unify [])`.
///
/// Reaches: R3f.
#[test]
fn each_pair_of_tag_kinds() {
    let some: Kind = |ty| Tag::Present(Some(ty));
    let none: Kind = |_| Tag::Present(None);
    let absent: Kind = |_| Tag::Absent;
    let either: Kind = |ty| Tag::Either(false, Some(ty), false);
    let constant: Kind = |_| Tag::Either(true, None, false);
    let matched: Kind = |ty| Tag::Either(false, Some(ty), true);
    let constant_matched: Kind = |_| Tag::Either(true, None, true);
    let cases: [(&str, Kind, Kind, Option<&str>); 20] = [
        ("some some", some, some, Some("X()")),
        ("none none", none, none, Some("X")),
        ("some none", some, none, None),
        ("either either", either, either, Some("X?2")),
        ("constant either", constant, either, Some("X?c1")),
        ("either constant", either, constant, Some("X?c1")),
        ("matched either", matched, either, Some("X?m1")),
        ("constant-matched either", constant_matched, either, None),
        ("either absent", either, absent, Some("X-")),
        ("absent either", absent, either, Some("X-")),
        ("matched absent", matched, absent, None),
        ("absent absent", absent, absent, Some("X-")),
        ("either some", either, some, Some("X()")),
        ("some either", some, either, Some("X()")),
        ("constant none", constant, none, Some("X")),
        ("none constant", none, constant, Some("X")),
        ("constant some", constant, some, None),
        ("either none", either, none, None),
        ("none absent", none, absent, None),
        ("absent some", absent, some, None),
    ];
    for (label, left, right, expected) in cases {
        assert_eq!(tag_pair(left, right, false).as_deref(), expected, "{label}");
    }
    // A fixed row 2: PR#7496 for two `Reither` of one length; and the arms
    // guarded by `when not fixed2` clash.
    assert_eq!(tag_pair(either, either, true).as_deref(), Some("X?1"));
    assert_eq!(tag_pair(some, either, true), None);
    assert_eq!(tag_pair(absent, either, true), None);
    assert_eq!(tag_pair(either, some, true).as_deref(), Some("X()"));
}

/// The name of the row (compiler/ml/ctype.ml:2570-2582):
///
/// ```text
/// if row1.row_name <> None && (row1.row_closed || empty r2)
///    && ((not row2.row_closed) || (keep (fun f1 f2 -> (f1, f2)) && empty r1))
/// then row1.row_name
/// ```
///
/// A named closed `[#A]` against an open `[> #A]`: row 1's name. A named
/// closed `[< #A | #B]` (`#B` `Reither`) against a closed `[#A]` without a
/// name: `r1` is `#B`, which is not absent when the name is chosen, so
/// neither test holds and the row has no name.
/// Reaches: R3f.
#[test]
fn the_row_keeps_a_name_only_when_it_stays_the_named_row() {
    let mut c = checker(Mode::Success);
    let (rm1, rm2) = (var(&mut c), var(&mut c));
    let left = variant_at(&mut c, 2, &[("A", Tag::Present(None))], rm1, true, 5);
    let right = variant_at(&mut c, 2, &[("A", Tag::Present(None))], rm2, false, NONE);
    c.unify(&mut NoOutside, left, right).unwrap();
    assert_eq!(shape(&mut c, right), "[closed A | nil as 5]");

    let mut c = checker(Mode::Success);
    let (rm1, rm2) = (var(&mut c), var(&mut c));
    let tags = [("A", Tag::Present(None)), ("B", Tag::Either(true, None, false))];
    let left = variant_at(&mut c, 2, &tags, rm1, true, 5);
    let right = variant_at(&mut c, 2, &[("A", Tag::Present(None))], rm2, true, NONE);
    c.unify(&mut NoOutside, left, right).unwrap();
    assert_eq!(shape(&mut c, right), "[closed A | nil]");
}

/// A fixed row (compiler/ml/ctype.ml:2544-2547, 2592-2608; `row_fixed`,
/// btype.ml:153-160: a row whose `more` is a constructor):
///
/// ```text
/// let more = if fixed1 then rm1 else if fixed2 then rm2 else ...
/// ...
/// if row_fixed row then
///   if more == rm then () else if is_Tvar rm then link_type rm more
///   else unify env rm more
/// ```
///
/// Open `[> #A]` against the fixed `[#A | #B | t]`: `more` is the fixed
/// row's; nothing is made for it; the open row's variable becomes a new
/// row `[#B | t]` marked fixed. Open `[> #A | #C]` against it: the fixed
/// row would gain `#C`, a clash.
/// Reaches: R3f.
#[test]
fn a_fixed_row_gains_nothing() {
    let mut c = checker(Mode::Success);
    let rm1 = var(&mut c);
    let rm2 = constr(&mut c, T, &[]);
    let open = variant_at(&mut c, 2, &[("A", Tag::Present(None))], rm1, false, NONE);
    let tags = [("A", Tag::Present(None)), ("B", Tag::Present(None))];
    let fixed = variant_at(&mut c, 2, &tags, rm2, false, NONE);
    let nodes = c.g.nodes.len();
    c.unify(&mut NoOutside, open, fixed).unwrap();
    assert_eq!(c.g.nodes.len() - nodes, 1, "the row the open one gains");
    assert_eq!(shape(&mut c, fixed), "[A B | t]");
    assert_eq!(shape(&mut c, rm1), "[fixed B | t]");
    let (_, _, more) = read_row(&mut c, rm1);
    assert_eq!(more, rm2);

    let mut c = checker(Mode::Success);
    let rm1 = var(&mut c);
    let rm2 = constr(&mut c, T, &[]);
    let wide = [("A", Tag::Present(None)), ("C", Tag::Present(None))];
    let open = variant_at(&mut c, 2, &wide, rm1, false, NONE);
    let fixed = variant_at(&mut c, 2, &tags, rm2, false, NONE);
    assert!(c.unify(&mut NoOutside, open, fixed).is_err());
}

/// The cost of rows, as relations between n = 1,000 and n = 10,000 (the
/// name comparisons of the sort are not steps): two closed rows of n
/// common tags listed in opposite orders; two open rows of n tags each
/// with none in common; a row of n tags against a row that is a chain of
/// n nodes of one tag each (`row_repr`, compiler/ml/btype.ml:126-135).
/// Reaches: R3f.
#[test]
fn rows_of_ten_thousand_tags_are_linear() {
    let labels = |prefix: &str, n: u32| -> Vec<String> {
        (0..n).map(|at| format!("{prefix}{at:05}")).collect()
    };
    let common = |n: u32| {
        let mut c = checker(Mode::Success);
        let labels = labels("t", n);
        let forward: Vec<(&str, Tag)> = labels.iter().map(|l| (l.as_str(), Tag::Present(None))).collect();
        let backward: Vec<(&str, Tag)> = forward.iter().rev().copied().collect();
        let (rm1, rm2) = (var(&mut c), var(&mut c));
        let left = variant_at(&mut c, 2, &backward, rm1, true, NONE);
        let right = variant_at(&mut c, 2, &forward, rm2, true, NONE);
        steps::scope(|| c.unify(&mut NoOutside, left, right).unwrap())
    };
    let (small, large) = (common(1_000), common(10_000));
    assert!(large <= 11 * small, "common: {small} {large}");

    let disjoint = |n: u32| {
        let mut c = checker(Mode::Success);
        let (f, g) = (labels("f", n), labels("g", n));
        let f: Vec<(&str, Tag)> = f.iter().map(|l| (l.as_str(), Tag::Present(None))).collect();
        let g: Vec<(&str, Tag)> = g.iter().map(|l| (l.as_str(), Tag::Present(None))).collect();
        let (rm1, rm2) = (var(&mut c), var(&mut c));
        let left = variant_at(&mut c, 2, &f, rm1, false, NONE);
        let right = variant_at(&mut c, 2, &g, rm2, false, NONE);
        let nodes = c.g.nodes.len();
        let count = steps::scope(|| c.unify(&mut NoOutside, left, right).unwrap());
        assert_eq!(c.g.nodes.len() - nodes, 3, "a changed row is one node, whatever it gains");
        count
    };
    let (small, large) = (disjoint(1_000), disjoint(10_000));
    assert!(large <= 11 * small, "disjoint: {small} {large}");

    let chain = |n: u32| {
        let mut c = checker(Mode::Success);
        let labels = labels("t", n);
        let flat: Vec<(&str, Tag)> = labels.iter().map(|l| (l.as_str(), Tag::Present(None))).collect();
        let rm1 = var(&mut c);
        let left = variant_at(&mut c, 2, &flat, rm1, false, NONE);
        let mut right = var(&mut c);
        for label in &labels {
            right = variant_at(&mut c, 2, &[(label.as_str(), Tag::Present(None))], right, false, NONE);
        }
        steps::scope(|| c.unify(&mut NoOutside, left, right).unwrap())
    };
    let (small, large) = (chain(1_000), chain(10_000));
    assert!(large <= 11 * small, "chain: {small} {large}");
}

/// A clash below a swapped `unify3` is reported reversed, also when
/// `set_more` made it (compiler/ml/ctype.ml:2299-2303, 2596-2602):
///
/// ```text
/// if unify_eq t1 t1' || not (unify_eq t2 t2') then unify3 env t1 t1' t2 t2'
/// else
///   try unify3 env t2 t2' t1 t1'
///   with Unify trace ->
///     raise (Unify (List.map (fun (x, y) -> (y, x)) trace))
/// ...
/// (if (rest <> [] && (row.row_closed || row_fixed row))
///     || (closed && row_fixed row && not row.row_closed)
///  then
///    let t1 = mkvariant [] true and t2 = mkvariant rest false in
///    raise (Unify [(if row == row1 then (t1, t2) else (t2, t1))]));
/// ```
///
/// `pv` (an abbreviation of the closed `[#N]`) against `[> #C]` (the shape
/// of generated seed 2000082): unify3 runs on `([> #C], [#N])`, so row 1 is
/// the open one and `set_more row2 [C]` raises `([C], [closed])`; the
/// reversal makes the last pair (the closed empty row, the row of `#C`).
/// Reaches: R3f.
#[test]
fn a_set_more_clash_below_a_swapped_unify3_is_reversed() {
    let mut c = checker(Mode::Explain);
    let pv = c.types.rows.len() as u32;
    c.types.rows.push(c.types.rows[MYINT as usize]);
    let nil = nil_at(&mut c, GENERIC);
    let body = variant_at(&mut c, GENERIC, &[("N", Tag::Present(None))], nil, true, NONE);
    abbreviation(&mut c, pv, &[], body);
    let left = constr(&mut c, pv, &[]);
    let rm = var(&mut c);
    let right = variant_at(&mut c, 2, &[("C", Tag::Present(None))], rm, false, NONE);
    assert!(c.unify(&mut NoOutside, left, right).is_err());
    let trace = c.trace.clone();
    assert_eq!(trace[0], [left, right]);
    let last = trace[trace.len() - 1];
    let pair = [shape(&mut c, last[0]), shape(&mut c, last[1])];
    assert_eq!(pair, ["[closed | ']", "[C | ']"]);
}

/// An entry already in the trace when the enclosing pairs are added is
/// reversed below a swapped `unify3` too (compiler/ml/ctype.ml:2301-2303,
/// 600):
///
/// ```text
/// try unify3 env t2 t2' t1 t1'
/// with Unify trace ->
///   raise (Unify (List.map (fun (x, y) -> (y, x)) trace))
/// ...
/// if level < get_level env p then raise (Unify [(ty, newvar2 level)]);
/// ```
///
/// `pa<'x>` (`('x, int)`) with `'x` at level 1 against `(t, int)`, `t` of
/// scope 2: unify3 runs on the tuple and the expansion, and the child pair
/// `(t, 'x)` fails later, as a frame: lowering `t` to level 1 escapes with
/// `(t, newvar)`. The reversal makes the pairs below the top one
/// `('x, t)` and `(newvar, t)`.
/// Reaches: R3d.
#[test]
fn an_escape_below_a_swapped_unify3_is_reversed() {
    let mut c = checker(Mode::Explain);
    c.types.give_level(T, 2);
    let x = var_at(&mut c, 1);
    let left = constr(&mut c, PA, &[x]);
    let t = constr(&mut c, T, &[]);
    let int = constr(&mut c, INT, &[]);
    let right = tuple(&mut c, &[t, int]);
    assert!(c.unify(&mut NoOutside, left, right).is_err());
    let trace = c.trace.clone();
    assert_eq!(trace.len(), 3);
    assert_eq!(trace[0], [left, right]);
    assert_eq!(trace[1], [x, t]);
    assert_eq!(trace[2][1], t);
    let escaped = c.g.nodes[trace[2][0].0 as usize];
    assert_eq!((escaped.tag(), escaped.level), (VAR, 1));
}

// ---------------------------------------------------------------------------
// R3g: universal variables and polymorphic types (section 8.6, decisions
// 49 to 51).
// ---------------------------------------------------------------------------

use super::rows::{PolyScope, partner_node};

/// A universal variable with no name at `level` (`newty2 level (Tunivar
/// None)`), with a descriptor row of its own, counted (`Extras::univar`).
pub(super) fn univar_at(c: &mut Checker, level: u32) -> Ty {
    let a = c.extras.univar(NONE);
    let b = c.g.lists.len() as u32;
    c.g.push(Node {
        head: TUPLE | EXTENDED,
        level,
        a,
        b,
    })
}

/// `Tpoly (body, binders)` at `level`: slot 0 the body, then the bound
/// variables (tc/segment.rs, `ExtraDescriptor::Poly`).
pub(super) fn poly_of(c: &mut Checker, level: u32, body: Ty, binders: &[Ty]) -> Ty {
    let mut slots = vec![body];
    slots.extend_from_slice(binders);
    extended_at(c, level, ExtraDescriptor::Poly, &slots)
}

/// `poly((first, second, third); [u, v])` at level 2 over two new
/// universal variables `u` and `v`, the tuple's elements chosen among
/// them by index (0 is `u`, 1 is `v`): the type, `u`, `v`.
fn two_binders(c: &mut Checker, elements: [usize; 3], order: [usize; 2]) -> (Ty, [Ty; 2]) {
    let vars = [univar_at(c, 2), univar_at(c, 2)];
    let body = tuple_at(c, 2, &elements.map(|at| vars[at]));
    (poly_of(c, 2, body, &order.map(|at| vars[at])), vars)
}

/// The nodes a failed unification must leave as they were.
fn nodes_now(c: &Checker) -> Vec<Node> {
    c.g.nodes.clone()
}

/// Universal variables are paired by position in the two binder lists,
/// never by name or by count (compiler/ml/ctype.ml:1544-1559, 1670-1672,
/// 2244-2247):
///
/// ```text
/// | (cl1, cl2) :: rem -> (
///   match (find_univ t1 cl1, find_univ t2 cl2) with
///   | Some {contents = Some t'2}, Some _ when t2 == repr t'2 -> ()
///   | Some ({contents = None} as r1), Some ({contents = None} as r2) ->
///     set_univar r1 t2;
///     set_univar r2 t1
///   | None, None -> unify_univar t1 t2 rem
///   | _ -> raise (Unify []))
/// | [] -> raise (Unify [])
/// ...
/// let cl1 = List.map (fun t -> (t, ref None)) tl1
/// and cl2 = List.map (fun t -> (t, ref None)) tl2 in
/// univar_pairs := (cl1, cl2) :: (cl2, cl1) :: old_univars;
/// ...
/// | Tunivar _, Tunivar _ ->
///   unify_univar t1 t2 !(current_univar_pairs ());
///   update_level !env t1.level t2;
///   link_type t1 t2
/// ```
///
/// Witnesses, observed on the old checker in
/// `differential::tests::old_checker_pairs_universal_variables_by_position`:
/// - `poly((u, v, u); u v)` against `poly((v', u', v'); v' u')`: the
///   first variables pair and the second ones pair, whatever they are
///   called; each left variable is a link to its partner, the left type a
///   link to the right one, and no scope stays open.
/// - `poly((u, v, u); u v)` against `poly((u', v', v'); u' v')`: the third
///   element pairs the first variable with the second: a clash. In the
///   explaining mode the trace is the two types, the two bodies, and the
///   two variables as they stood (`u` is a link to `u'` by then: the pair
///   is `(u', v')`).
/// - `poly((u, u, v); u v)` against `poly((u', v', v'); u' v')`: `u` has
///   `u'` as its partner when it meets `v'`: a clash (the first arm needs
///   `t2 == repr t'2`, the second two empty partners).
///
/// No descriptor row is written.
/// Reaches: R3g.
#[test]
fn universal_variables_pair_by_position() {
    let mut c = checker(Mode::Success);
    let (left, [u, v]) = two_binders(&mut c, [0, 1, 0], [0, 1]);
    let (right, [u2, v2]) = two_binders(&mut c, [1, 0, 1], [1, 0]);
    let rows = rows_now(&c);
    c.unify(&mut NoOutside, left, right).unwrap();
    assert_eq!(c.g.repr(left), right);
    // `u` is the first bound variable of the left type, `v2` of the right.
    assert_eq!((c.g.repr(u), c.g.repr(v)), (v2, u2));
    assert!(c.scopes.is_empty() && c.frames.is_empty());
    assert_rows_kept(&c, &rows);

    for (first, second) in [([0, 1, 0], [0, 1, 1]), ([0, 0, 1], [0, 1, 1])] {
        for mode in [Mode::Success, Mode::Explain] {
            let mut c = checker(mode);
            let (left, _) = two_binders(&mut c, first, [0, 1]);
            let (right, [u2, v2]) = two_binders(&mut c, second, [0, 1]);
            assert!(
                c.unify(&mut NoOutside, left, right).is_err(),
                "{first:?} {second:?}"
            );
            assert!(c.scopes.is_empty() && c.frames.is_empty() && c.saved.is_empty());
            if mode == Mode::Explain {
                assert_eq!(c.trace.len(), 3, "{:?}", c.trace);
                assert_eq!(c.trace[0], [left, right]);
                assert_eq!(c.trace[2], [u2, v2]);
            }
        }
    }
}

/// The scopes are searched innermost first, and a pair that neither list
/// of a scope holds goes on to the next (compiler/ml/ctype.ml:1557,
/// `None, None -> unify_univar t1 t2 rem`); a variable of an outer scope
/// against one the inner scope binds is refused at the inner scope (one
/// found, the other not: `| _ -> raise (Unify [])`, ctype.ml:1558).
/// Observed on the old checker in
/// `differential::tests::old_checker_searches_the_scopes_innermost_first`.
/// Witnesses: `poly(poly((a, b); b); a)` against the same shape unifies
/// and pairs `a` with `a'` from inside the inner scope; against
/// `poly(poly((b', a'); b'); a')` it fails at the first element, `a`
/// against `b'`, the last pair of the trace.
/// Reaches: R3g.
#[test]
fn a_variable_of_an_outer_scope_pairs_in_its_scope() {
    let nested = |c: &mut Checker, swap: bool| {
        let (a, b) = (univar_at(c, 2), univar_at(c, 2));
        let body = if swap {
            tuple_at(c, 2, &[b, a])
        } else {
            tuple_at(c, 2, &[a, b])
        };
        let inner = poly_of(c, 2, body, &[b]);
        (poly_of(c, 2, inner, &[a]), a, b)
    };
    let mut c = checker(Mode::Success);
    let (left, a, b) = nested(&mut c, false);
    let (right, a2, b2) = nested(&mut c, false);
    c.unify(&mut NoOutside, left, right).unwrap();
    assert_eq!((c.g.repr(a), c.g.repr(b)), (a2, b2));
    assert!(c.scopes.is_empty());

    let mut c = checker(Mode::Explain);
    let (left, a, _) = nested(&mut c, false);
    let (right, _, b2) = nested(&mut c, true);
    assert!(c.unify(&mut NoOutside, left, right).is_err());
    assert_eq!(c.trace.len(), 4, "{:?}", c.trace);
    assert_eq!(c.trace[3], [a, b2]);
    assert!(c.scopes.is_empty() && c.frames.is_empty());
}

/// What the scopes hold and who cuts them back (section 8.6, decision
/// 50). `enter_poly` pushes one [`PolyScope`] and one partner node per
/// bound variable; a pairing writes two partner nodes (`set_univar`,
/// compiler/ml/btype.ml:739-741, which logs `Cuniv`). A failure cuts the
/// scopes back (`univar_pairs := old_univars; raise exn`,
/// compiler/ml/ctype.ml:1677-1679) in both modes; inside a speculation
/// its owner's restore puts every node back, partner nodes included,
/// with no log of its own.
/// Reaches: R3g.
#[test]
fn a_failure_leaves_no_scope_and_a_restore_undoes_the_pairings() {
    let mut c = checker(Mode::Success);
    let (left, _) = two_binders(&mut c, [0, 1, 0], [0, 1]);
    let (right, _) = two_binders(&mut c, [0, 1, 1], [0, 1]);
    let before = nodes_now(&c);
    let token = c.g.speculate();
    assert!(c.unify(&mut NoOutside, left, right).is_err());
    assert!(c.scopes.is_empty() && c.frames.is_empty());
    // Four partner nodes (two variables a side), consecutive, and nothing
    // else: the scope named the first.
    assert_eq!(c.g.nodes.len(), before.len() + 4);
    c.restore(token);
    assert_eq!(c.g.nodes[..before.len()], before[..]);
    for node in &c.g.nodes[before.len()..] {
        assert_eq!(
            *node,
            partner_node(Ty(NONE)),
            "a pairing survived the restore"
        );
    }
    // Entering alone: what one scope is.
    let mut c = checker(Mode::Success);
    let (left, _) = two_binders(&mut c, [0, 1, 0], [0, 1]);
    let (right, _) = two_binders(&mut c, [0, 1, 0], [0, 1]);
    let (l, r) = (c.g.nodes[left.0 as usize], c.g.nodes[right.0 as usize]);
    let nodes = c.g.nodes.len() as u32;
    c.enter_poly(l, r).unwrap();
    assert_eq!(
        c.scopes,
        [PolyScope {
            left: l.b + 1,
            right: r.b + 1,
            left_len: 2,
            right_len: 2,
            partners: Ty(nodes)
        }]
    );
    assert_eq!(c.frames.len(), 2);
    assert_eq!(c.frames[0].kind, super::unify::FrameKind::LeavePoly);
    assert_eq!(c.frames[0].extra, 0);
    assert_eq!(
        [c.frames[1].left, c.frames[1].right],
        [c.g.lists[l.b as usize], c.g.lists[r.b as usize]]
    );
}

/// `enter_poly` tests escape BEFORE it pushes the scopes and before the
/// bodies are unified (compiler/ml/ctype.ml:1656-1669):
///
/// ```text
/// let tl1 = List.map repr tl1 and tl2 = List.map repr tl2 in
/// if
///   List.exists (fun t -> Type_set.mem t known_univars) tl1
///   && univars_escape env old_univars tl1 (newty (Tpoly (t2, tl2)))
///   || List.exists (fun t -> Type_set.mem t known_univars) tl2
///      && univars_escape env old_univars tl2 (newty (Tpoly (t1, tl1)))
/// then raise (Unify []);
/// ```
///
/// The cases of `differential::tests::old_checker_tests_escape_before_
/// the_bodies` (observed), by hand. Left: `outer = poly(inner; u)`,
/// `inner = poly((u, second); u)`: `u` is bound twice. Right: `outer' =
/// poly(inner'; u')`, `inner' = poly((first', second'); w')`.
/// - `inner' = poly((w', u'); w')`: the family of `u` is `u` and `u'`
///   (`get_univar_family`, ctype.ml:1612-1623), and `u'` is in `inner'`
///   outside a binder of the family: a clash. The trace is the two outer
///   types and the two inner types; every node is as it was, apart from
///   the inner types' link put back; the only nodes made are the two
///   partner nodes of the outer scope.
/// - The same with `second` an arrow, which could not unify with `u'`:
///   the same trace (a test after the bodies would end at the arrow).
/// - `inner' = poly((w', w'); w')`: no variable of the family in
///   `inner'`: the bodies unify, `u` is a link to `w'`, and `u'`, which
///   no body names, stays a node of its own.
///
/// Reaches: R3g.
#[test]
fn a_known_binder_escapes_before_the_bodies() {
    let build = |c: &mut Checker, arrow: bool, right: [usize; 2]| {
        let u = univar_at(c, 2);
        let second = if arrow {
            let x = var(c);
            arrow_at(c, 2, &[x], x)
        } else {
            u
        };
        let body = tuple_at(c, 2, &[u, second]);
        let inner = poly_of(c, 2, body, &[u]);
        let outer = poly_of(c, 2, inner, &[u]);
        let vars = [univar_at(c, 2), univar_at(c, 2)];
        let body2 = tuple_at(c, 2, &right.map(|at| vars[at]));
        let inner2 = poly_of(c, 2, body2, &[vars[1]]);
        let outer2 = poly_of(c, 2, inner2, &[vars[0]]);
        ([outer, inner, outer2, inner2], u, vars)
    };
    for arrow in [false, true] {
        let mut c = checker(Mode::Explain);
        // `(w', u')`: index 1 is `w'`, index 0 is `u'`.
        let ([outer, inner, outer2, inner2], _, _) = build(&mut c, arrow, [1, 0]);
        let before = nodes_now(&c);
        assert!(c.unify(&mut NoOutside, outer, outer2).is_err());
        assert_eq!(
            c.trace,
            [[outer, outer2], [inner, inner2]],
            "arrow: {arrow}"
        );
        assert_eq!(c.g.nodes[..before.len()], before[..]);
        assert_eq!(c.g.nodes.len(), before.len() + 2);
        assert!(c.scopes.is_empty() && c.frames.is_empty());
    }
    let mut c = checker(Mode::Success);
    let ([outer, _, outer2, _], u, [u2, w2]) = build(&mut c, false, [1, 1]);
    c.unify(&mut NoOutside, outer, outer2).unwrap();
    assert_eq!([c.g.repr(u), c.g.repr(u2)], [w2, u2]);
    // Directly: the family walk. `binder` binds `u`; `other` names `u'`.
    let mut c = checker(Mode::Success);
    let ([outer, inner, outer2, inner2], _, _) = build(&mut c, false, [1, 0]);
    let d = [outer, inner, outer2, inner2].map(|ty| c.g.nodes[ty.0 as usize]);
    c.enter_poly(d[0], d[2]).unwrap();
    assert!(c.univars_escape(d[1], d[3]));
    assert!(
        !c.univars_escape(d[3], d[1]),
        "`w'` has no partner and `inner` does not name it"
    );
}

/// A universal variable outside its binder (compiler/ml/ctype.ml:
/// 1563-1607, 2216-2219):
///
/// ```text
/// | Tunivar _ ->
///   if not (Type_set.mem ty bound) then raise (Unify [(ty, newgenvar ())])
/// | Tpoly (ty, tyl) ->
///   let bound = List.fold_right Type_set.add (List.map repr tyl) bound in
///   occur_rec bound ty
/// | Tconstr (_, [], _) -> ()
/// | Tconstr (p, tl, _) -> (
///   try
///     let td = Env.find_type p env in
///     List.iter2
///       (fun t v ->
///         if Variance.(mem May_pos v || mem May_neg v) then
///           occur_rec bound t)
///       tl td.type_variance
///   with Not_found -> List.iter (occur_rec bound) tl)
/// ...
/// let unify1_var env t1 t2 =
///   assert (is_Tvar t1);
///   occur env t1 t2;
///   occur_univar env t2;
/// ```
///
/// Observed on the old checker in `differential::tests::old_checker_
/// refuses_a_free_universal_variable`. Witnesses: a variable against `u`,
/// and against `(int, u)`, is refused, in the explaining mode with the
/// pair of the unification and then the pair of `u` and a new GENERIC
/// variable; against `poly((int, u); u)` it is bound. `phantom<u>`: the
/// hand-built table has no declaration row, so the argument is visited
/// and the variable refused (`with Not_found`); with the parameter marked
/// as one the type does not use, the variable is bound.
/// Reaches: R3g.
#[test]
fn a_free_universal_variable_is_refused() {
    for mode in [Mode::Success, Mode::Explain] {
        let mut c = checker(mode);
        let u = univar_at(&mut c, 2);
        let int = constr(&mut c, INT, &[]);
        let pair = tuple(&mut c, &[int, u]);
        let closed = poly_of(&mut c, 2, pair, &[u]);
        let phantom = constr(&mut c, PHANTOM, &[u]);
        for target in [u, pair, phantom] {
            for reversed in [false, true] {
                let x = var(&mut c);
                let before = nodes_now(&c);
                let result = if reversed {
                    c.unify(&mut NoOutside, target, x)
                } else {
                    c.unify(&mut NoOutside, x, target)
                };
                assert!(result.is_err());
                assert_eq!(
                    c.g.nodes[..before.len()],
                    before[..],
                    "nothing is linked or lowered"
                );
                if mode == Mode::Explain {
                    assert_eq!(c.trace.len(), 2, "{:?}", c.trace);
                    assert_eq!(c.trace[0], if reversed { [target, x] } else { [x, target] });
                    let [free, fresh] = c.trace[1];
                    let fresh = c.g.nodes[fresh.0 as usize];
                    assert_eq!(
                        (free, fresh.tag(), fresh.level, fresh.a),
                        (u, VAR, GENERIC, NONE)
                    );
                }
            }
        }
        let x = var(&mut c);
        c.unify(&mut NoOutside, x, closed).unwrap();
        assert_eq!(c.g.repr(x), closed);
        // `phantom`'s parameter does not occur in its body.
        c.types.variances = vec![NONE; TYPES];
        c.types.variances[PHANTOM as usize] = 0;
        c.types.occurs = vec![0];
        let x = var(&mut c);
        c.unify(&mut NoOutside, x, phantom).unwrap();
        assert_eq!(c.g.repr(x), phantom);
    }
}

/// The walk of `occur_univar` finds the FIRST free universal variable in
/// `iter_type_expr`'s order, binds the variables of a polymorphic type
/// for its body only, and visits a node again when the context it was
/// visited in has closed (compiler/ml/ctype.ml:1565-1589: `bound`,
/// `visited`; compiler/ml/btype.ml:250-272).
/// - `((p, q) => r, s)` with four universal variables: the answer is `p`
///   (an arrow's parameters, then its result, then the next element).
/// - `(poly((u, v); u), w)`: `v` (inside the polymorphic type and not
///   bound by it), before `w`.
/// - `shared = (u, int)`, `(poly(shared; u), shared)`: inside the
///   polymorphic type `u` is bound and `shared` is visited; outside, that
///   context has closed, `shared` is visited again and `u` is free.
/// - `(shared, poly(shared; u))` with `u` free at the first element: `u`.
/// - `poly(poly((u, v); v); u)`: nothing; an inner type that binds `u`
///   again inside leaves `u` bound after it: `poly((poly(u; u), u); u)`.
/// - A type without a universal variable: nothing.
///
/// Reaches: R3g.
#[test]
fn the_first_free_universal_variable_is_found_in_order() {
    let mut c = checker(Mode::Success);
    let [p, q, r, s] = [0; 4].map(|_| univar_at(&mut c, 2));
    let arrow = arrow_at(&mut c, 2, &[p, q], r);
    let ty = tuple(&mut c, &[arrow, s]);
    assert_eq!(c.free_univar(ty), p);

    let [u, v, w] = [0; 3].map(|_| univar_at(&mut c, 2));
    let body = tuple(&mut c, &[u, v]);
    let poly = poly_of(&mut c, 2, body, &[u]);
    let ty = tuple(&mut c, &[poly, w]);
    assert_eq!(c.free_univar(ty), v);

    let u = univar_at(&mut c, 2);
    let int = constr(&mut c, INT, &[]);
    let shared = tuple(&mut c, &[u, int]);
    let poly = poly_of(&mut c, 2, shared, &[u]);
    let ty = tuple(&mut c, &[poly, shared]);
    assert_eq!(c.free_univar(ty), u);
    assert_eq!(c.free_univar(poly).0, NONE);
    let ty = tuple(&mut c, &[shared, poly]);
    assert_eq!(c.free_univar(ty), u);

    let [u, v] = [0; 2].map(|_| univar_at(&mut c, 2));
    let body = tuple(&mut c, &[u, v]);
    let inner = poly_of(&mut c, 2, body, &[v]);
    let outer = poly_of(&mut c, 2, inner, &[u]);
    assert_eq!(c.free_univar(outer).0, NONE);
    assert_eq!(c.free_univar(inner), u);

    let u = univar_at(&mut c, 2);
    let again = poly_of(&mut c, 2, u, &[u]);
    let body = tuple(&mut c, &[again, u]);
    let outer = poly_of(&mut c, 2, body, &[u]);
    assert_eq!(c.free_univar(outer).0, NONE);

    let int = constr(&mut c, INT, &[]);
    let ty = tuple(&mut c, &[int, int]);
    assert_eq!(c.free_univar(ty).0, NONE);
    assert!(c.extras.open_polys.is_empty() && c.g.work.is_empty());
}

/// The pair `occur_univar` raises is made below unify3, so a swapped
/// unify3 reverses it (compiler/ml/ctype.ml:2299-2303, 2316-2323):
///
/// ```text
/// if unify_eq t1 t1' || not (unify_eq t2 t2') then unify3 env t1 t1' t2 t2'
/// else
///   try unify3 env t2 t2' t1 t1'
///   with Unify trace ->
///     raise (Unify (List.map (fun (x, y) -> (y, x)) trace))
/// ...
/// | Tvar _, _ ->
///   occur !env t1' t2;
///   occur_univar !env t2;
///   link_type t1' t2
/// ```
///
/// Witness: `type k<'a, 'b> = 'b`, and `k<x, u>` against the variable
/// `x`, with `u` a universal variable. `x` occurs in `k<x, u>`, so the
/// pair goes to unify2 (`deep_occur`, ctype.ml:2240-2241); the left head
/// expands to `u` and the right one is its own expansion: unify3 runs on
/// `(x, x, k<x, u>, u)`, swapped. `occur` passes (the expansion does not
/// hold `x`); `occur_univar` of `k<x, u>` finds `u`. The trace: the pair
/// of the unification as written, then `(the new variable, u)`, reversed.
/// The other way round (`x` against `k<x, u>`) unify3 is not swapped and
/// the pair is `(u, the new variable)`.
/// Reaches: R3g.
#[test]
fn a_free_universal_variable_below_a_swapped_unify3_is_reversed() {
    for swapped in [true, false] {
        let mut c = checker(Mode::Explain);
        let k = c.types.rows.len() as u32;
        c.types.rows.push(c.types.rows[INT as usize]);
        let (a, b) = (var_at(&mut c, GENERIC), var_at(&mut c, GENERIC));
        abbreviation(&mut c, k, &[a, b], b);
        let x = var(&mut c);
        let u = univar_at(&mut c, 2);
        let applied = constr(&mut c, k, &[x, u]);
        let result = if swapped {
            c.unify(&mut NoOutside, applied, x)
        } else {
            c.unify(&mut NoOutside, x, applied)
        };
        assert!(result.is_err());
        assert_eq!(c.trace.len(), 2, "{:?}", c.trace);
        assert_eq!(
            c.trace[0],
            if swapped { [applied, x] } else { [x, applied] }
        );
        let [first, second] = c.trace[1];
        let (free, fresh) = if swapped {
            (second, first)
        } else {
            (first, second)
        };
        assert_eq!(free, u, "swapped: {swapped}");
        let fresh = c.g.nodes[fresh.0 as usize];
        assert_eq!((fresh.tag(), fresh.level), (VAR, GENERIC));
    }
}

/// A `LeavePoly` frame carries no pair and no swap: the entries of a
/// clash in the bodies of two polymorphic types below a swapped unify3
/// are reversed by the `Linked` frame of the two types, as OCaml's
/// handler reverses the whole trace (compiler/ml/ctype.ml:2299-2303; the
/// lines are quoted above `a_free_universal_variable_below_a_swapped_
/// unify3_is_reversed`; section 8.6, decisions 42 and 51).
///
/// Witness: `type ap = poly((u, int); u)` (an abbreviation of a
/// polymorphic type), and `ap` against `poly((u', string); u')`. The left
/// head expands and the right one does not: unify3 runs on the swapped
/// pair. The bodies clash at `int` against `string`. The trace: `(ap,
/// the right type)` as written; then the two bodies and the two
/// constructors, each LEFT first (the expansion's body, then the right
/// type's; `int`, then `string`), although unify3 took them right first.
/// No scope stays open.
/// Reaches: R3g.
#[test]
fn a_clash_in_the_bodies_below_a_swapped_unify3_is_reversed() {
    let mut c = checker(Mode::Explain);
    let ap = c.types.rows.len() as u32;
    c.types.rows.push(c.types.rows[INT as usize]);
    let u = univar_at(&mut c, GENERIC);
    let int = constr_at(&mut c, GENERIC, INT, &[]);
    let body = tuple_at(&mut c, GENERIC, &[u, int]);
    let manifest = poly_of(&mut c, GENERIC, body, &[u]);
    abbreviation(&mut c, ap, &[], manifest);
    let left = constr(&mut c, ap, &[]);
    let u2 = univar_at(&mut c, 2);
    let string = constr(&mut c, STRING, &[]);
    let body2 = tuple(&mut c, &[u2, string]);
    let right = poly_of(&mut c, 2, body2, &[u2]);
    assert!(c.unify(&mut NoOutside, left, right).is_err());
    assert_eq!(c.trace.len(), 3, "{:?}", c.trace);
    assert_eq!(c.trace[0], [left, right]);
    assert_eq!(c.trace[1][1], body2);
    let (left_body, left_constructor) = (c.trace[1][0], c.trace[2][0]);
    let second = child(&mut c, left_body, 1);
    assert_eq!(path(&mut c, second), INT);
    assert_eq!(c.trace[2][1], string);
    assert_eq!(path(&mut c, left_constructor), INT);
    assert!(c.scopes.is_empty() && c.frames.is_empty() && c.saved.is_empty());
}

/// PR#6744 in `unify_row_field` (compiler/ml/ctype.ml:2681-2700):
///
/// ```text
/// let split_univars =
///   List.partition (fun ty ->
///       try occur_univar !env ty; true with Unify _ -> false)
/// in
/// let tl1', tlu1 = split_univars tl1'
/// and tl2', tlu2 = split_univars tl2' in
/// (match (tlu1, tlu2) with
/// | [], [] -> ()
/// | tu1 :: tlu1, _ :: _ ->
///   (* Attempt to merge all the types containing univars *)
///   if not !(passive_variants ()) then
///     List.iter (unify env tu1) (tlu1 @ tlu2)
/// | tu :: _, [] | [], tu :: _ -> occur_univar !env tu);
/// (* Is this handling of levels really principal? *)
/// List.iter (update_level !env (repr more).level) (tl1' @ tl2');
/// let e = ref None in
/// let f1' = Reither (c1 || c2, tl1', m1 || m2, e)
/// and f2' = Reither (c1 || c2, tl2', m1 || m2, e) in
/// ```
///
/// Witnesses, both inside two polymorphic types so that the variables
/// have a scope:
/// - `poly([< #A(u)]; u)` against `poly([< #A(u')]; u')`: each field
///   would gain the other's type, and both hold a universal variable:
///   they are unified instead, the type row 1 would gain first (`unify
///   env tu1`: `u'` becomes a link to `u`), and neither field gains a
///   type (one each).
/// - `poly([< #A(u)]; u)` against `poly([< #A(int)]; u')`: only one side
///   holds a universal variable: a clash, in the explaining mode with the
///   pair of `u` and a new variable last.
///
/// No row is written.
/// Reaches: R3f, R3g.
#[test]
fn the_types_that_hold_a_universal_variable_are_unified_not_gained() {
    let side = |c: &mut Checker, univar: bool| {
        let u = univar_at(c, 2);
        let ty = if univar { u } else { constr(c, INT, &[]) };
        let more = var(c);
        let row = variant_at(
            c,
            2,
            &[("A", Tag::Either(false, Some(ty), false))],
            more,
            true,
            NONE,
        );
        (poly_of(c, 2, row, &[u]), row, u)
    };
    let mut c = checker(Mode::Success);
    let (left, row1, u) = side(&mut c, true);
    let (right, row2, u2) = side(&mut c, true);
    let rows = rows_now(&c);
    c.unify(&mut NoOutside, left, right).unwrap();
    assert_eq!(c.g.repr(u2), u);
    assert_rows_kept(&c, &rows);
    // The left row's node is a link to the right one by now; the right
    // node's field has its one type and nothing gained.
    let (tags, _, _) = read_row(&mut c, row2);
    assert_eq!(tags.len(), 1);
    assert_eq!((tags[0].1.types, c.g.repr(tags[0].1.first)), (1, u));
    assert_eq!(c.g.repr(row1), c.g.repr(row2));
    assert!(c.scopes.is_empty() && c.frames.is_empty() && c.saved.is_empty());

    for mode in [Mode::Success, Mode::Explain] {
        let mut c = checker(mode);
        let (left, _, u) = side(&mut c, true);
        let (right, _, _) = side(&mut c, false);
        assert!(c.unify(&mut NoOutside, left, right).is_err());
        assert!(c.scopes.is_empty() && c.frames.is_empty());
        if mode == Mode::Explain {
            let [free, fresh] = *c.trace.last().expect("trace");
            assert_eq!(free, u, "{:?}", c.trace);
            assert_eq!(c.g.nodes[fresh.0 as usize].level, GENERIC);
        }
    }
}

/// A closed row with the one tag `#A`, `Reither (false, types, false, ref
/// None)` with any number of types (a conjunction), unopened, at level 2.
fn conjunctive_row(c: &mut Checker, types: &[Ty], more: Ty) -> Ty {
    let name = name_index(c, "A");
    let start = c.extras.row_fields.len() as u32;
    let kind = RowFieldKind::Either {
        constant: false,
        matched: false,
    };
    let published = types.len() as u32 + 1;
    c.extras.row_fields.push(RowFieldRow {
        name,
        types: Range {
            start: 0,
            len: types.len() as u32,
        },
        link: published,
        kind,
    });
    c.extras.variants.push(VariantRow {
        fields: Range { start, len: 1 },
        more: types.len() as u32,
        name: NONE,
        name_arguments: Range::default(),
        closed: true,
        fixed: false,
    });
    let index = c.extras.variants.len() as u32 - 1;
    let mut slots = types.to_vec();
    slots.push(more);
    extended_at(c, 2, ExtraDescriptor::Variant(index), &slots)
}

/// What two `Reither` fields gain is decided before the types that hold
/// a universal variable are unified (section 8.6, decisions 53 and 58;
/// compiler/ml/ctype.ml:2681-2702):
///
/// ```text
/// let tl2' = remq tl2 tl1 and tl1' = remq tl1 tl2 in
/// let tl1', tlu1 = split_univars tl1' and tl2', tlu2 = split_univars tl2' in
/// (match (tlu1, tlu2) with
/// | [], [] -> ()
/// | tu1 :: tlu1, _ :: _ ->
///   if not !(passive_variants ()) then List.iter (unify env tu1) (tlu1 @ tlu2)
/// | tu :: _, [] | [], tu :: _ -> occur_univar !env tu);
/// List.iter (update_level !env (repr more).level) (tl1' @ tl2');
/// let e = ref None in
/// let f1' = Reither (c1 || c2, tl1', m1 || m2, e)
/// and f2' = Reither (c1 || c2, tl2', m1 || m2, e) in
/// ```
///
/// Witness (the old checker's side is `differential::tests::
/// old_checker_gains_a_type_the_holders_made_a_duplicate`): `poly([< #A((u,
/// x)) & x]; u)` against `poly([< #A((u', x')) & x']; u')`. `tl1'` is
/// `[(u', x'); x']`: the tuple holds a universal variable, `x'` is kept.
/// The two tuples are unified, which makes `x'` a link to `x`... and the
/// field of row 1 still gains `x'`: it reads `[(u, x); x; x]`, three
/// types of which the last two are one node, and so does the field of
/// row 2. A join that compared the lists again after the unification
/// would gain nothing (two types): what `split_univars` did before the
/// sixth skeleton turn. The body is `Checker::join_either`'s second run
/// and the arm of `Checker::split_univars` with holders on both sides.
/// Reaches: R3f, R3g.
#[test]
fn a_field_gains_what_it_lacked_before_the_holders_were_unified() {
    for mode in [Mode::Success, Mode::Explain] {
        let mut c = checker(mode);
        let side = |c: &mut Checker| {
            let u = univar_at(c, 2);
            let x = var(c);
            let holder = tuple(c, &[u, x]);
            let more = var(c);
            let row = conjunctive_row(c, &[holder, x], more);
            (poly_of(c, 2, row, &[u]), row, holder, x)
        };
        let (left, _, holder1, x1) = side(&mut c);
        let (right, row2, holder2, x2) = side(&mut c);
        let rows = rows_now(&c);
        c.unify(&mut NoOutside, left, right).unwrap();
        assert_rows_kept(&c, &rows);
        assert_eq!(c.g.repr(holder1), c.g.repr(holder2));
        assert_eq!(c.g.repr(x1), c.g.repr(x2));
        let (tags, _, _) = read_row(&mut c, row2);
        assert_eq!(tags[0].1.types, 3, "{mode:?}");
        let mut types = Vec::new();
        let row2 = c.g.repr(row2);
        let node = c.g.nodes[row2.0 as usize];
        let ExtraDescriptor::Variant(index) = c.extras.descriptors[node.a as usize] else {
            panic!("a variant");
        };
        let field = c.extras.row_fields[c.extras.variants[index as usize].fields.start as usize];
        super::rows::field_types(&c.g, node.b, node.arity(), field, &mut types);
        let types: Vec<Ty> = types.into_iter().map(|ty| c.g.repr(ty)).collect();
        let x = c.g.repr(x1);
        assert_eq!(types, [c.g.repr(holder1), x, x]);
        assert!(c.scopes.is_empty() && c.frames.is_empty() && c.saved.is_empty());
    }
}

/// An open row `[> #tag] as P<argument>` at `level`, unopened: slot 0 its
/// row variable (new, at `level`), slot 1 the argument of its name.
fn named_row(c: &mut Checker, level: u32, tag: &str, argument: Option<Ty>) -> Ty {
    let name = name_index(c, tag);
    let start = c.extras.row_fields.len() as u32;
    c.extras.row_fields.push(RowFieldRow {
        name,
        types: Range::default(),
        link: NONE,
        kind: RowFieldKind::Present,
    });
    c.extras.variants.push(VariantRow {
        fields: Range { start, len: 1 },
        more: 0,
        name: if argument.is_some() { PA } else { NONE },
        name_arguments: Range {
            start: 1,
            len: u32::from(argument.is_some()),
        },
        closed: false,
        fixed: false,
    });
    let index = c.extras.variants.len() as u32 - 1;
    let mut slots = vec![var_at(c, level)];
    slots.extend(argument);
    extended_at(c, level, ExtraDescriptor::Variant(index), &slots)
}

/// A row cannot keep a name that is below its scope: `update_level`
/// drops it (compiler/ml/ctype.ml:615-621):
///
/// ```text
/// | Tvariant row ->
///   let row = row_repr row in
///   (match row.row_name with
///   | Some (p, _tl) when level < get_level env p ->
///     log_type ty;
///     ty.desc <- Tvariant {row with row_name = None}
///   | _ -> ());
///   set_level ty level;
///   iter_type_expr (update_level env level expand) ty
/// ```
///
/// Witness: `[> #A] as P<y>` at level 2, `P` of scope 2, `y` in no field.
/// - Lowered to 1: the row has no name, `y` stays at 2 (the walk reads
///   the new descriptor, whose name has no arguments), the row variable
///   is at 1, the tag is there.
/// - With the scope of `P` at 1 the name stays and `y` is lowered.
/// - A second node `[> #B]` over the same row variable, after the
///   variable is linked to a row `[> #C] as P<y>`: lowering the first
///   node drops the name for it alone (`ty.desc <-`): the first reads
///   `A C` without a name, the second `B C` with `P`.
/// - In a speculation the write is undone.
///
/// Reaches the variant arm of `lower_scoped` and both branches of
/// `Checker::lower_row_name`.
#[test]
fn lowering_a_row_below_the_scope_of_its_name_drops_the_name() {
    let scoped = |scope: u32| {
        let mut c = checker(Mode::Success);
        c.types.give_level(PA, scope);
        c.g.begin_def();
        c
    };
    let mut c = scoped(2);
    let y = var_at(&mut c, 2);
    let named = named_row(&mut c, 2, "A", Some(y));
    let token = c.g.speculate();
    c.lower(named, 1).unwrap();
    let (_, row, more) = read_row(&mut c, named);
    assert_eq!((row.name, row.name_arguments.len), (NONE, 0));
    assert_eq!(shape(&mut c, named), "[A | ']");
    let level = |c: &Checker, ty: Ty| c.g.nodes[ty.0 as usize].level;
    assert_eq!((level(&c, named), level(&c, more), level(&c, y)), (1, 1, 2));
    assert!(!c.deep_occur(y, named));
    c.g.restore(token);
    let (_, row, more) = read_row(&mut c, named);
    assert_eq!((row.name, row.name_arguments.len), (PA, 1));
    assert_eq!((level(&c, named), level(&c, more), level(&c, y)), (2, 2, 2));

    let mut c = scoped(1);
    let y = var_at(&mut c, 2);
    let named = named_row(&mut c, 2, "A", Some(y));
    let before = c.g.nodes[named.0 as usize];
    c.lower(named, 1).unwrap();
    let after = c.g.nodes[named.0 as usize];
    assert_eq!((after.a, after.b, after.level), (before.a, before.b, 1));
    assert_eq!(read_row(&mut c, named).1.name, PA);
    assert_eq!(level(&c, y), 1);

    let mut c = scoped(2);
    let variable = var_at(&mut c, 2);
    let first = variant_at(&mut c, 2, &[("A", Tag::Present(None))], variable, false, NONE);
    let second = variant_at(&mut c, 2, &[("B", Tag::Present(None))], variable, false, NONE);
    let y = var_at(&mut c, 2);
    let last = named_row(&mut c, 2, "C", Some(y));
    c.g.link(variable, last);
    c.lower(first, 1).unwrap();
    assert_eq!(shape(&mut c, first), "[A C | ']");
    assert_eq!(read_row(&mut c, first).1.name, NONE);
    assert_eq!(shape(&mut c, second), format!("[B C | ' as {PA}]"));
    assert_eq!(read_row(&mut c, second).1.name, PA);
    assert_eq!((level(&c, first), level(&c, second), level(&c, last), level(&c, y)), (1, 2, 2, 2));
}

/// The arguments of a row's name are children of the row only while the
/// row is the one its chain ends in (section 8.6, decision 60;
/// compiler/ml/btype.ml:229-241, `iter_row`):
///
/// ```text
/// match (repr row.row_more).desc with
/// | Tvariant row -> iter_row f row
/// | Tvar _ | Tunivar _ | Tsubst _ | Tconstr _ | Tnil ->
///   Misc.may (fun (_, l) -> List.iter f l) row.row_name
/// ```
///
/// Witness, per walk: `[> #B]` unified with `[> #A] as P<y>` at level 2,
/// `y` in no field. The named row is the right node, gains `#B` through
/// a variant node its row variable is linked to, and the merged row has
/// no name (ctype.ml:2570-2582, 2593-2615). Then, each on a graph of its
/// own:
/// - `Checker::lower` of the row to level 1 leaves `y` at 2
///   (`update_level`, ctype.ml:584-630, through `iter_type_expr`);
/// - `Checker::generalize` after the definition leaves `y` at 2
///   (`generalize`, ctype.ml:509-516);
/// - `Checker::deep_occur` of `y` in the row is false (ctype.ml:1735-1782);
/// - a variable of level 1 bound to the row (the binding walk, which
///   lowers below a row) leaves `y` at 2;
/// - with `y` a universal variable, `Checker::free_univar` of the row
///   finds none (`occur_univar`, ctype.ml:1563-1607);
/// - `Checker::univars_escape` of a binder of that universal variable in
///   a polymorphic type whose body is the row is false
///   (ctype.ml:1630-1652);
/// - a `Checker::copy` of the generalized row with `y` generic makes one
///   variable, the row variable's, and no copy of `y` (`row_repr` gives a
///   copy the innermost row's name, compiler/ml/btype.ml:126-135,
///   ctype.ml:800-868).
///
/// The old checker's side, observed: `differential::tests::
/// old_checker_does_not_reach_the_arguments_of_a_stale_row_name`. Before
/// the sixth skeleton turn every one of these walks reached `y` (each
/// pushes every slot of a node); the body is
/// `Checker::drop_name_children`, called by `Checker::unify_row`. While
/// the row IS the innermost, its name's arguments are children: the
/// last block.
/// Reaches: R3f, R3n, R3g.
#[test]
fn the_arguments_of_a_stale_row_name_are_not_children() {
    // The named row after it gained `#B`, and the argument of its name.
    let stale = |c: &mut Checker, y: Ty| {
        let other = named_row(c, 2, "B", None);
        let named = named_row(c, 2, "A", Some(y));
        let rows = rows_now(c);
        c.unify(&mut NoOutside, other, named).unwrap();
        assert_rows_kept(c, &rows);
        assert_eq!(shape(c, named), "[A B | ']");
        named
    };
    let level = |c: &mut Checker, ty: Ty| {
        let ty = c.g.repr(ty);
        c.g.nodes[ty.0 as usize].level
    };
    for mode in [Mode::Success, Mode::Explain] {
        let mut c = checker(mode);
        let y = var(&mut c);
        let named = stale(&mut c, y);
        c.lower(named, 1).unwrap();
        assert_eq!((level(&mut c, named), level(&mut c, y)), (1, 2), "lower");

        let mut c = checker(mode);
        let y = var(&mut c);
        let named = stale(&mut c, y);
        c.g.end_def();
        c.generalize(named);
        assert_eq!(
            (level(&mut c, named), level(&mut c, y)),
            (GENERIC, 2),
            "generalize"
        );

        let mut c = checker(mode);
        let y = var(&mut c);
        let named = stale(&mut c, y);
        assert!(!c.deep_occur(y, named), "deep_occur");

        let mut c = checker(mode);
        let y = var(&mut c);
        let named = stale(&mut c, y);
        let v = var_at(&mut c, 1);
        c.unify(&mut NoOutside, v, named).unwrap();
        assert_eq!((level(&mut c, named), level(&mut c, y)), (1, 2), "binding");

        let mut c = checker(mode);
        let u = univar_at(&mut c, 2);
        let named = stale(&mut c, u);
        assert_eq!(c.free_univar(named), Ty(NONE), "free_univar");
        let binder = poly_of(&mut c, 2, u, &[u]);
        let w = univar_at(&mut c, 2);
        let other = poly_of(&mut c, 2, named, &[w]);
        let (binder, other) = (c.g.nodes[binder.0 as usize], c.g.nodes[other.0 as usize]);
        assert!(!c.univars_escape(binder, other), "univars_escape");

        let mut c = checker(mode);
        let y = var_at(&mut c, GENERIC);
        let named = stale(&mut c, y);
        c.g.end_def();
        c.generalize(named);
        let first = c.g.nodes.len();
        let copy = c.copy(named);
        assert_eq!(shape(&mut c, copy), "[A B | ']");
        let variables = c.g.nodes[first..]
            .iter()
            .filter(|node| node.tag() == VAR)
            .count();
        assert_eq!(variables, 1, "copy");
    }
    // The innermost row's name: its argument is a child.
    let mut c = checker(Mode::Success);
    let y = var(&mut c);
    let named = named_row(&mut c, 2, "A", Some(y));
    assert!(c.deep_occur(y, named));
    c.lower(named, 1).unwrap();
    assert_eq!(level(&mut c, y), 1);
}

/// `free_univar` over a variant row (compiler/ml/btype.ml:229-241,
/// 263-265; ctype.ml:1563-1607): the fields' types, then the arguments
/// of the name, then the row variable:
///
/// ```text
/// | Tvariant row ->
///   iter_row f row;
///   f (row_more row)
/// ```
///
/// Witnesses, each a row at level 2 with free universal variables in
/// three places, found in that order:
/// - `[> #A(u0)] as P<u1>` whose row variable is the universal variable
///   `u2`: `u0`;
/// - `[> #A(int)] as P<u1>` over `u2`: `u1`;
/// - `[> #A(int)]` over `u2`: `u2`;
/// - inside `poly(...; u2)`, the same row: none (the row variable is
///   bound);
/// - an OPENED row `[< #A(u0)]` (`Reither`, its type under the chain
///   node of its reference): `u0`; and after that reference is resolved
///   to absent, none: `iter_row` visits what `row_field_repr` gives.
///
/// The body is the `Variant` arm of
/// `Checker::push_free_univar_children`.
/// Reaches: R3f, R3g.
#[test]
fn a_free_universal_variable_is_found_in_a_row_in_order() {
    let mut c = checker(Mode::Success);
    // `[> #A(argument)] as P<named>` over `more`.
    let row = |c: &mut Checker, argument: Ty, named: Option<Ty>, more: Ty| {
        let name = name_index(c, "A");
        let start = c.extras.row_fields.len() as u32;
        c.extras.row_fields.push(RowFieldRow {
            name,
            types: Range { start: 0, len: 1 },
            link: NONE,
            kind: RowFieldKind::Present,
        });
        c.extras.variants.push(VariantRow {
            fields: Range { start, len: 1 },
            more: 1,
            name: if named.is_some() { PA } else { NONE },
            name_arguments: Range {
                start: 2,
                len: u32::from(named.is_some()),
            },
            closed: false,
            fixed: false,
        });
        let index = c.extras.variants.len() as u32 - 1;
        let mut slots = vec![argument, more];
        slots.extend(named);
        extended_at(c, 2, ExtraDescriptor::Variant(index), &slots)
    };
    let [u0, u1, u2] = [(); 3].map(|()| univar_at(&mut c, 2));
    let int = constr(&mut c, INT, &[]);
    let first = row(&mut c, u0, Some(u1), u2);
    assert_eq!(c.free_univar(first), u0);
    let second = row(&mut c, int, Some(u1), u2);
    assert_eq!(c.free_univar(second), u1);
    let third = row(&mut c, int, None, u2);
    assert_eq!(c.free_univar(third), u2);
    let bound = poly_of(&mut c, 2, third, &[u2]);
    assert_eq!(c.free_univar(bound), Ty(NONE));

    let more = var(&mut c);
    let either = variant_at(
        &mut c,
        2,
        &[("A", Tag::Either(false, Some(u0), false))],
        more,
        true,
        NONE,
    );
    c.open_row(either);
    assert_eq!(c.free_univar(either), u0);
    let (tags, _, _) = read_row(&mut c, either);
    let holders = c.resolve(tags[0].1.end, super::rows::RES_ABSENT, Ty(NONE));
    c.settle(holders, super::rows::RES_ABSENT);
    assert_eq!(c.free_univar(either), Ty(NONE));
}

/// The split of the types that hold a universal variable while the
/// variants are passive (compiler/ml/ctype.ml:2689-2699):
///
/// ```text
/// | tu1 :: tlu1, _ :: _ ->
///   (* Attempt to merge all the types containing univars *)
///   if not !(passive_variants ()) then
///     List.iter (unify env tu1) (tlu1 @ tlu2)
/// | tu :: _, [] | [], tu :: _ -> occur_univar !env tu);
/// (* Is this handling of levels really principal? *)
/// List.iter (update_level !env (repr more).level) (tl1' @ tl2');
/// ```
///
/// Witness: `poly([< #A(z & (u, x))]; u)` against `poly([< #A(z' & (u',
/// x'))]; u')`, every type at level 2 and the two row variables at level
/// 1, with `Extras::passive_variants` set (nothing in `tc` sets it: the
/// typing of a pattern for an exhaustiveness check does, `with_passive_
/// variants`, ctype.ml:2189-2202, from typecore.ml:1931; section 8.9).
/// The two tuples hold a universal variable and are NOT unified and NOT
/// lowered: they stay two nodes at level 2. `z` and `z'` are gained and
/// lowered to the level of the merged row variable, 1. Each field then
/// has its two types and the one it gained. The holder comes after the
/// kept type in each list, so that the place between the two kept
/// ranges of the scratch holds a holder: the range `Checker::join_either`
/// lowered before the review of R3g (section 8.6, decision 54). The
/// bodies are the passive arm of `Checker::split_univars` and the two
/// lowering loops of `Checker::join_either`.
/// Reaches: R3f, R3g.
#[test]
fn passive_variants_keep_the_levels_of_the_types_that_hold_a_universal_variable() {
    let mut c = checker(Mode::Success);
    c.extras.passive_variants = true;
    let side = |c: &mut Checker| {
        let u = univar_at(c, 2);
        let (x, z) = (var(c), var(c));
        let holder = tuple(c, &[u, x]);
        let more = var_at(c, 1);
        let row = conjunctive_row(c, &[z, holder], more);
        (poly_of(c, 2, row, &[u]), row, holder, z)
    };
    let (left, _, holder1, z1) = side(&mut c);
    let (right, row2, holder2, z2) = side(&mut c);
    c.unify(&mut NoOutside, left, right).unwrap();
    let level = |c: &Checker, ty: Ty| c.g.nodes[ty.0 as usize].level;
    assert_ne!(c.g.repr(holder1), c.g.repr(holder2));
    assert_eq!((level(&c, holder1), level(&c, holder2)), (2, 2));
    assert_eq!((level(&c, z1), level(&c, z2)), (1, 1));
    let (tags, _, more) = read_row(&mut c, row2);
    assert_eq!(tags[0].1.types, 3);
    assert_eq!(level(&c, more), 1);
    assert!(c.scopes.is_empty() && c.frames.is_empty() && c.saved.is_empty());
}

/// The cost of the two walks for universal variables, as relations
/// between n = 1,000 and n = 10,000 (section 8.6, decisions 56 and 59).
/// - `Checker::free_univar` over a tuple of n variables inside one
///   binder: one visit a node, linear.
/// - `Checker::free_univar` over a chain of n polymorphic types WITHOUT
///   bound variables in which every type is held twice, once under such
///   a type and once outside it: `t(0)` is the bound variable, `t(i + 1)`
///   is `(poly(t(i);), t(i))`, the whole inside one binder. A
///   polymorphic type without bound variables adds nothing to `bound`
///   (`List.fold_right Type_set.add (List.map repr tyl) bound`,
///   compiler/ml/ctype.ml:1587-1589), so OCaml visits each node once
///   (ctype.ml:1569-1581: with the same `bound` a node is not visited
///   again). So does the walk: exactly `2n + 1` visits (n tuples, n
///   polymorphic types, the binder), ZERO extra. Before the sixth
///   skeleton turn such a type opened a context, a node first met inside
///   it was visited again after it was left, and this chain took `2^n`
///   visits: the test would not end.
/// - `Checker::univars_escape` of a known binder over a tuple of n
///   variables: the family pass and one visit a node, linear.
///
/// Reaches: R3g.
#[test]
fn the_walks_for_universal_variables_at_ten_thousand() {
    let wide = |n: u32| {
        let mut c = checker(Mode::Success);
        let u = univar_at(&mut c, 2);
        let mut elements: Vec<Ty> = (0..n).map(|_| var(&mut c)).collect();
        elements.push(u);
        let body = tuple(&mut c, &elements);
        let ty = poly_of(&mut c, 2, body, &[u]);
        let mut found = u;
        let count = steps::scope(|| found = c.free_univar(ty));
        assert_eq!(found, Ty(NONE));
        count
    };
    let (small, large) = (wide(1_000), wide(10_000));
    assert!(large <= 11 * small, "wide: {small} {large}");

    let shared = |n: u32| {
        let mut c = checker(Mode::Success);
        let u = univar_at(&mut c, 2);
        let mut ty = u;
        for _ in 0..n {
            let inner = poly_of(&mut c, 2, ty, &[]);
            ty = tuple(&mut c, &[inner, ty]);
        }
        let ty = poly_of(&mut c, 2, ty, &[u]);
        let mut found = u;
        let count = steps::scope(|| found = c.free_univar(ty));
        assert_eq!(found, Ty(NONE));
        count
    };
    assert_eq!(shared(1_000), 2 * 1_000 + 1);
    assert_eq!(shared(10_000), 2 * 10_000 + 1);

    let escape = |n: u32| {
        let mut c = checker(Mode::Success);
        // An open scope that pairs `u` with `u2`, so that a type that
        // binds `u` again has a known binder.
        let (u, u2) = (univar_at(&mut c, 2), univar_at(&mut c, 2));
        let (outer1, outer2) = (poly_of(&mut c, 2, u, &[u]), poly_of(&mut c, 2, u2, &[u2]));
        let (n1, n2) = (c.g.nodes[outer1.0 as usize], c.g.nodes[outer2.0 as usize]);
        let partners = c.g.push(partner_node(Ty(NONE)));
        c.g.push(partner_node(Ty(NONE)));
        c.scopes.push(PolyScope {
            left: n1.b + 1,
            right: n2.b + 1,
            left_len: 1,
            right_len: 1,
            partners,
        });
        let binder = poly_of(&mut c, 2, u, &[u]);
        let w = univar_at(&mut c, 2);
        let elements: Vec<Ty> = (0..n).map(|_| var(&mut c)).collect();
        let body = tuple(&mut c, &elements);
        let other = poly_of(&mut c, 2, body, &[w]);
        let (binder, other) = (c.g.nodes[binder.0 as usize], c.g.nodes[other.0 as usize]);
        let mut escapes = true;
        let count = steps::scope(|| escapes = c.univars_escape(binder, other));
        assert!(!escapes);
        // With `u2` in the body it escapes: `u2` is in the family of `u`.
        let body = tuple(&mut c, &[u2]);
        let other = poly_of(&mut c, 2, body, &[w]);
        let other = c.g.nodes[other.0 as usize];
        assert!(c.univars_escape(binder, other));
        c.scopes.clear();
        count
    };
    let (small, large) = (escape(1_000), escape(10_000));
    assert!(large <= 11 * small, "escape: {small} {large}");
}

/// The cost of universal variables, as relations between n = 1,000 and
/// n = 10,000.
/// - n bound variables, the body the last of them: `unify_univar` scans
///   the two lists of the one scope (`find_univ`, compiler/ml/ctype.ml:
///   1546-1551), `enter_poly` makes n partner nodes a side: linear.
/// - n nested polymorphic types of one variable each, the innermost body
///   the outermost variable: `unify_univar` passes n scopes, linear in n;
///   but `enter_poly` marks the variables of every open scope at each
///   entry, as OCaml rebuilds `known_univars` (ctype.ml:1658-1662), and
///   the occurrence test walks each right type (ctype.ml:2330): the
///   whole is quadratic, at most 110 times the steps for ten times n.
/// - A row of n `Reither` tags of which one has a type that holds a
///   universal variable, inside two polymorphic types: each joined tag
///   tests the types it gains with one walk of a node without children:
///   linear.
///
/// Reaches: R3f, R3g.
#[test]
fn universal_variables_at_ten_thousand() {
    let binders = |n: u32| {
        let mut c = checker(Mode::Success);
        let side = |c: &mut Checker| {
            let vars: Vec<Ty> = (0..n).map(|_| univar_at(c, 2)).collect();
            poly_of(c, 2, vars[n as usize - 1], &vars)
        };
        let (left, right) = (side(&mut c), side(&mut c));
        let count = steps::scope(|| c.unify(&mut NoOutside, left, right).unwrap());
        assert!(c.scopes.is_empty());
        count
    };
    let (small, large) = (binders(1_000), binders(10_000));
    assert!(large <= 11 * small, "binders: {small} {large}");

    let nested = |n: u32| {
        let mut c = checker(Mode::Success);
        let side = |c: &mut Checker| {
            let vars: Vec<Ty> = (0..n).map(|_| univar_at(c, 2)).collect();
            let mut ty = vars[0];
            for &var in vars.iter().rev() {
                ty = poly_of(c, 2, ty, &[var]);
            }
            ty
        };
        let (left, right) = (side(&mut c), side(&mut c));
        let count = steps::scope(|| c.unify(&mut NoOutside, left, right).unwrap());
        assert!(c.scopes.is_empty());
        count
    };
    let (small, large) = (nested(1_000), nested(10_000));
    assert!(large <= 110 * small, "nested: {small} {large}");

    let row = |n: u32| {
        let mut c = checker(Mode::Success);
        let labels: Vec<String> = (0..n).map(|at| format!("t{at:05}")).collect();
        let side = |c: &mut Checker| {
            let u = univar_at(c, 2);
            let tags: Vec<(&str, Tag)> = labels
                .iter()
                .enumerate()
                .map(|(at, label)| {
                    let ty = if at == 0 { u } else { constr(c, INT, &[]) };
                    (label.as_str(), Tag::Either(false, Some(ty), false))
                })
                .collect();
            let more = var(c);
            let row = variant_at(c, 2, &tags, more, true, NONE);
            poly_of(c, 2, row, &[u])
        };
        let (left, right) = (side(&mut c), side(&mut c));
        steps::scope(|| c.unify(&mut NoOutside, left, right).unwrap())
    };
    let (small, large) = (row(1_000), row(10_000));
    assert!(large <= 11 * small, "row: {small} {large}");
}

/// What a universal variable and a polymorphic type cost in memory, and
/// what the scopes hold (section 8.6, decision 50). A universal variable
/// is one 16-byte node and no slot, its 12-byte descriptor row shared by
/// every copy; a polymorphic type of `k` variables is one node and `1 +
/// k` slots: `16 + 4 * (1 + k)` bytes. A scope is 20 bytes and one
/// 16-byte partner node per bound variable. Runs today.
#[test]
fn sizes_of_universal_variables() {
    assert_eq!(std::mem::size_of::<PolyScope>(), 20);
    assert_eq!(std::mem::size_of::<Completion>(), 8);
    assert_eq!(std::mem::size_of_val(&partner_node(Ty(NONE))), 16);
    let mut c = checker(Mode::Success);
    let (nodes, lists, rows) = (c.g.nodes.len(), c.g.lists.len(), c.extras.descriptors.len());
    let (poly, [u, v]) = two_binders(&mut c, [0, 1, 0], [0, 1]);
    // Two variables, the body tuple, the polymorphic type; 3 + 3 slots.
    assert_eq!((c.g.nodes.len() - nodes, c.g.lists.len() - lists), (4, 6));
    assert_eq!(c.g.nodes[poly.0 as usize].arity(), 3);
    assert_eq!(
        (
            c.g.nodes[u.0 as usize].arity(),
            c.g.nodes[v.0 as usize].arity()
        ),
        (0, 0)
    );
    assert_eq!(c.extras.univars, 2);
    // A copy makes nodes and slots and no descriptor row.
    let rows_before = c.extras.descriptors.len();
    assert_eq!(rows_before - rows, 3);
    c.g.end_def();
    c.g.generalize(poly);
    let copy = c.copy(poly);
    assert_ne!(copy, poly);
    assert_eq!(c.extras.descriptors.len(), rows_before);
    assert_eq!(c.extras.univars, 2);
}

// ---------------------------------------------------------------------------
// R3p: packages (section 8.6, decision 52).
// ---------------------------------------------------------------------------

use super::outside::{Completion, DeclMatch, Declines, NoOutside, Outside};
use super::segment::PackageRow;
use std::cell::RefCell;
use std::rc::Rc;

/// The questions a [`Supplier`] was asked, shared with the test.
type Calls = Rc<RefCell<Vec<(u32, &'static str, u32)>>>;

/// What a hand-built module type answers for one name.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Answer {
    /// `type name = int`.
    Int,
    Abstract,
    Missing,
    Other,
}

/// The declarations of the package tests: `names[position]` is the text
/// of a name; a module type `path` answers `answers[(path, text)]`, and
/// `Missing` for a name it does not list; two different paths are
/// compatible when `compatible` says so. Every call is recorded in
/// `calls`: `(path, text, level)` for a completion, `(left path, right
/// path, u32::MAX)` under the text `"compatible"` for the last question.
struct Supplier {
    names: Vec<&'static str>,
    answers: Vec<(u32, &'static str, Answer)>,
    compatible: bool,
    calls: Calls,
}

impl Outside for Supplier {
    fn packages(&mut self, _: &mut Checker) -> Result<(), Clash> {
        Ok(())
    }
    fn compare_names(&mut self, _: &mut Checker, left: u32, right: u32) -> std::cmp::Ordering {
        self.names[left as usize].cmp(self.names[right as usize])
    }
    fn complete(&mut self, c: &mut Checker, path: u32, name: u32, level: u32) -> Completion {
        let text = self.names[name as usize];
        self.calls.borrow_mut().push((path, text, level));
        let answer = self
            .answers
            .iter()
            .find(|entry| entry.0 == path && entry.1 == text);
        match answer.map_or(Answer::Missing, |entry| entry.2) {
            Answer::Int => Completion::Type(constr_at(c, level, INT, &[])),
            Answer::Abstract => Completion::Abstract,
            Answer::Missing => Completion::Missing,
            Answer::Other => Completion::Other,
        }
    }
    fn compatible(&mut self, c: &mut Checker, left: Node, right: Node) -> bool {
        let path = |c: &Checker, node: Node| match c.extras.descriptors[node.a as usize] {
            ExtraDescriptor::Package(row) => c.extras.packages[row as usize].path,
            _ => panic!("not a package"),
        };
        self.calls
            .borrow_mut()
            .push((path(c, left), "compatible", path(c, right)));
        self.compatible
    }
    fn same_path(&mut self, _: &mut Checker, left: u32, right: u32) -> bool {
        self.calls.borrow_mut().push((left, "same_path", right));
        false
    }
    fn subtype(&mut self, c: &mut Checker, left: Node, right: Node) -> bool {
        let path = |c: &Checker, node: Node| match c.extras.descriptors[node.a as usize] {
            ExtraDescriptor::Package(row) => c.extras.packages[row as usize].path,
            _ => panic!("not a package"),
        };
        self.calls.borrow_mut().push((path(c, left), "subtype", path(c, right)));
        self.compatible
    }
    fn fresh_abstract(&mut self, _: &mut Checker, _: u32) -> Result<u32, Clash> {
        panic!("no pattern")
    }
    fn compare(&mut self, _: &mut Checker, _: u32, _: u32) -> DeclMatch {
        panic!("no pattern")
    }
}

/// `Tpackage (path, names, arguments)` at `level`: the names are the
/// `arguments.len()` positions from `first` on in the supplier's pool.
fn package_at(c: &mut Checker, level: u32, path: u32, first: u32, arguments: &[Ty]) -> Ty {
    let len = arguments.len() as u32;
    let row = c.extras.packages.len() as u32;
    c.extras.packages.push(PackageRow {
        path,
        longidents: Range { start: first, len },
        arguments: Range { start: 0, len },
    });
    extended_at(c, level, ExtraDescriptor::Package(row), arguments)
}

/// A checker whose declarations are a [`Supplier`], and the calls it
/// will record.
fn with_supplier(
    mode: Mode,
    names: &[&'static str],
    answers: &[(u32, &'static str, Answer)],
    compatible: bool,
) -> (Checker, Supplier, Calls) {
    let c = checker(mode);
    let calls = Rc::new(RefCell::new(Vec::new()));
    let supplier = Supplier {
        names: names.to_vec(),
        answers: answers.to_vec(),
        compatible,
        calls: calls.clone(),
    };
    (c, supplier, calls)
}

/// Two packages of one module type unify their types name by name, in
/// name order, and ask nothing of the declarations (compiler/ml/ctype.ml:
/// 2172-2181, 2416-2423):
///
/// ```text
/// let unify_package env unify_list lv1 p1 n1 tl1 lv2 p2 n2 tl2 =
///   let ntl2 = complete_type_list env n1 lv2 (Mty_ident p2) n2 tl2
///   and ntl1 = complete_type_list env n2 lv1 (Mty_ident p1) n1 tl1 in
///   unify_list (List.map snd ntl1) (List.map snd ntl2);
///   if
///     eq_package_path env p1 p2
///     || !package_subtype env p1 n1 tl1 p2 n2 tl2
///        && !package_subtype env p2 n2 tl2 p1 n1 tl1
///   then ()
///   else raise Not_found
/// ...
/// | Tpackage (p1, n1, tl1), Tpackage (p2, n2, tl2) -> (
///   try
///     unify_package !env (unify_list env) t1.level p1 n1 tl1 t2.level p2 n2
///       tl2
///   with Not_found ->
///     if !(umode ()) = Expression then raise (Unify []);
/// ```
///
/// Witnesses, module type 7 with the names `t` and `u`:
/// - `{t = x, u = int}` against `{t = string, u = y}`: `x` is `string`
///   and `y` is `int`; the left node is a link to the right one; no frame
///   and no saved descriptor stays; the declarations are not asked.
/// - `{t = int, u = int}` against `{t = string, u = string}`: a clash at
///   `t`, the first name: the trace is the two packages, then `int` and
///   `string` of `t`.
///
/// Reaches: R3p.
#[test]
fn packages_of_one_module_type_unify_name_by_name() {
    let names = ["t", "u", "t", "u"];
    let (mut c, mut outside, calls) = with_supplier(Mode::Success, &names, &[], false);
    let (x, y) = (var(&mut c), var(&mut c));
    let (int, string) = (constr(&mut c, INT, &[]), constr(&mut c, STRING, &[]));
    let left = package_at(&mut c, 2, 7, 0, &[x, int]);
    let right = package_at(&mut c, 2, 7, 2, &[string, y]);
    c.unify(&mut outside, left, right).unwrap();
    assert_eq!(
        (c.g.repr(left), c.g.repr(x), c.g.repr(y)),
        (right, string, int)
    );
    assert!(c.frames.is_empty() && c.saved.is_empty() && calls.borrow().is_empty());

    let (mut c, mut outside, _) = with_supplier(Mode::Explain, &names, &[], false);
    let ints = [constr(&mut c, INT, &[]), constr(&mut c, INT, &[])];
    let strings = [constr(&mut c, STRING, &[]), constr(&mut c, STRING, &[])];
    let left = package_at(&mut c, 2, 7, 0, &ints);
    let right = package_at(&mut c, 2, 7, 2, &strings);
    assert!(c.unify(&mut outside, left, right).is_err());
    assert_eq!(c.trace, [[left, right], [ints[0], strings[0]]]);
    assert!(c.frames.is_empty() && c.saved.is_empty());
}

/// An expansion unifies the parameters of a constrained abbreviation with its arguments
/// (compiler/ml/ctype.ml:1129-1130) and has nobody to ask: a pair of packages there
/// sends the unit to today's checker, whatever becomes of the clash (CHECKER_REWRITE
/// 10.28, decision 299).
///
/// Witness, `type t<'a, 'b> = ('a, 'b) constraint 'b = box<'a>`, which OCaml expands for
/// `t<module(S), box<module(S2)>>` when the two module types are equal:
/// - with 7 and 8 the type stays unexpanded, and the unit is declined;
/// - the same inside a speculation that is taken back;
/// - with `int` twice it is expanded, and with `int` and `string` it is a clash, and
///   nothing is declined.
///
/// The first reason stays. A new unit has none.
#[test]
fn an_expansion_with_two_packages_declines_the_unit() {
    let constrained = || {
        let mut c = checker(Mode::Success);
        let param = var_at(&mut c, GENERIC);
        let other = constr_at(&mut c, GENERIC, BOX, &[param]);
        let body = tuple_at(&mut c, GENERIC, &[param, other]);
        abbreviation(&mut c, PB, &[param, other], body);
        c
    };
    let mut c = constrained();
    let [left, right] = [7, 8].map(|path| package_at(&mut c, 2, path, 0, &[]));
    let argument = constr(&mut c, BOX, &[right]);
    let used = constr(&mut c, PB, &[left, argument]);
    let token = c.g.speculate();
    assert_eq!(c.expand_head(used, ExpandMode::Safe), Ok(used));
    c.restore(token);
    assert_eq!(c.declined, Some(Declined::PackageType));
    c.decline(Declined::GadtMatch);
    assert_eq!(c.declined, Some(Declined::PackageType));
    let prefix = c.prefix();
    c.reset(&prefix);
    assert_eq!(c.declined, None);

    for (second, expands) in [(INT, true), (STRING, false)] {
        let mut c = constrained();
        let (left, right) = (constr(&mut c, INT, &[]), constr(&mut c, second, &[]));
        let argument = constr(&mut c, BOX, &[right]);
        let used = constr(&mut c, PB, &[left, argument]);
        let head = c.expand_head(used, ExpandMode::Safe).unwrap();
        assert_eq!((head != used, c.declined), (expands, None));
    }
}

/// A name one package lists and the other does not is completed from the
/// OTHER package's module type, at the level of the unification
/// (`complete_type_list`, compiler/ml/ctype.ml:2135-2169):
///
/// ```text
/// | n :: nl, ((n2, _) as nt2) :: ntl' when Longident.cmp n n2 >= 0 ->
///   nt2 :: complete (if Longident.cmp n n2 = 0 then nl else nl1) ntl'
/// | n :: nl, _ -> (
///   try
///     let path =
///       Env.lookup_type (concat_longident (Longident.Lident "Pkg") n) env'
///     in
///     match Env.find_type path env' with
///     | { type_arity = 0; type_kind = Type_abstract; type_private = Public;
///         type_manifest = Some t2 } ->
///       (n, nondep_instance env' lv2 id2 t2) :: complete nl ntl2
///     ...
///     | _ -> raise Exit
///   with
///   | Not_found when allow_absent -> complete nl ntl2
///   | Exit -> raise Not_found)
/// ```
///
/// Witnesses. Left: module type 7, `{t = x}` at level 2. Right: module
/// type 7, `{t = int, u = y}` at level 1.
/// - Module type 7 declares `type u = int`: the declarations are asked
///   once, for `(7, "u")` at level 1 (the lower of the two), and `y` is
///   `int`.
/// - The other way round the question is the same.
/// - `u` abstract, missing, or another declaration: a clash, in the
///   explaining mode with the two packages as the only pair, and no frame
///   or saved descriptor left.
/// - No answer (`Declines`): a clash, and the unit is declined.
/// - Different module types (7 and 8) with the same names: the lists are
///   unified FIRST and the declarations asked last whether the two are
///   compatible; a refusal is a clash with the two packages as the only
///   pair, after `x` was bound.
///
/// Reaches: R3p.
#[test]
fn a_package_is_completed_from_the_other_module_type() {
    let names = ["t", "t", "u"];
    for reversed in [false, true] {
        let (mut c, mut outside, calls) =
            with_supplier(Mode::Success, &names, &[(7, "u", Answer::Int)], false);
        let (x, y) = (var(&mut c), var_at(&mut c, 1));
        let int = constr_at(&mut c, 1, INT, &[]);
        let left = package_at(&mut c, 2, 7, 0, &[x]);
        let right = package_at(&mut c, 1, 7, 1, &[int, y]);
        if reversed {
            c.unify(&mut outside, right, left).unwrap()
        } else {
            c.unify(&mut outside, left, right).unwrap()
        }
        assert_eq!(*calls.borrow(), [(7, "u", 1)], "reversed: {reversed}");
        assert_eq!(c.g.repr(x), int);
        assert_eq!(path(&mut c, y), INT);
        assert!(c.frames.is_empty() && c.saved.is_empty());
    }
    for answer in [Answer::Abstract, Answer::Missing, Answer::Other] {
        let (mut c, mut outside, _) =
            with_supplier(Mode::Explain, &names, &[(7, "u", answer)], true);
        let (x, y) = (var(&mut c), var(&mut c));
        let int = constr(&mut c, INT, &[]);
        let left = package_at(&mut c, 2, 7, 0, &[x]);
        let right = package_at(&mut c, 2, 7, 1, &[int, y]);
        assert!(c.unify(&mut outside, left, right).is_err(), "{answer:?}");
        assert_eq!(c.trace, [[left, right]]);
        assert!(c.frames.is_empty() && c.saved.is_empty());
        assert_eq!(c.g.repr(x), x, "nothing was unified");
    }
    let mut c = checker(Mode::Success);
    let (x, int) = (var(&mut c), constr(&mut c, INT, &[]));
    let left = package_at(&mut c, 2, 7, 0, &[x]);
    let right = package_at(&mut c, 2, 7, 0, &[int]);
    assert!(c.unify(&mut Declines, left, right).is_err());
    assert_eq!(c.declined, Some(Declined::PackageType));

    for compatible in [true, false] {
        let (mut c, mut outside, calls) =
            with_supplier(Mode::Explain, &["t", "t"], &[], compatible);
        let (x, int) = (var(&mut c), constr(&mut c, INT, &[]));
        let left = package_at(&mut c, 2, 7, 0, &[x]);
        let right = package_at(&mut c, 2, 8, 1, &[int]);
        assert_eq!(c.unify(&mut outside, left, right).is_ok(), compatible);
        assert_eq!(*calls.borrow(), [(7, "compatible", 8)]);
        assert!(c.frames.is_empty() && c.saved.is_empty());
        if !compatible {
            assert_eq!(c.trace, [[left, right]]);
        }
    }
}

/// The cost of two packages of n names: one merge, one comparison a
/// name, one pair a name: at most 11 times the steps for ten times the
/// names, with every second name completed.
/// Reaches: R3p.
#[test]
fn packages_of_ten_thousand_names_are_linear() {
    let run = |n: u32| {
        let texts: Vec<&'static str> = (0..n)
            .map(|at| &*Box::leak(format!("t{at:05}").into_boxed_str()))
            .collect();
        // The left lists every name, the right every second one.
        let mut names = texts.clone();
        names.extend(texts.iter().step_by(2));
        let answers: Vec<(u32, &'static str, Answer)> =
            texts.iter().map(|&text| (7, text, Answer::Int)).collect();
        let (mut c, mut outside, calls) = with_supplier(Mode::Success, &names, &answers, false);
        let all: Vec<Ty> = (0..n).map(|_| constr(&mut c, INT, &[])).collect();
        let half: Vec<Ty> = (0..n.div_ceil(2)).map(|_| var(&mut c)).collect();
        let left = package_at(&mut c, 2, 7, 0, &all);
        let right = package_at(&mut c, 2, 7, n, &half);
        let count = steps::scope(|| c.unify(&mut outside, left, right).unwrap());
        assert_eq!(calls.borrow().len() as u32, n / 2);
        count
    };
    let (small, large) = (run(1_000), run(10_000));
    assert!(large <= 11 * small, "{small} {large}");
}

// ---------------------------------------------------------------------------
// Pattern mode (R3h, R3r; CHECKER_REWRITE 8.9)
// ---------------------------------------------------------------------------

use super::expand::{DATATYPE, NEWTYPE, Newtype};
use super::unify::UnifyMode;

/// `(type n0)` at level 1 and `(type n1)` at level 2: locally abstract.
pub(super) const N0: u32 = 14;
pub(super) const N1: u32 = 15;
/// `type k<'a>` of another unit: abstract, not injective.
const K: u32 = 16;
/// `type d<'a> = D('a)` and `type e<'a> = E('a)` of another unit.
const D: u32 = 17;
const E: u32 = 18;
/// `type t2` of another unit: abstract, as `T`.
const T2: u32 = 19;
/// `type k2<'a, 'b>` of another unit: abstract, not injective.
const K2: u32 = 20;
/// `array<'a>`: predefined, without a manifest.
const ARR: u32 = 21;
/// `type wrap<'x> = k<'x>` of another unit.
const WRAP: u32 = 22;
/// The first type `reify` makes.
const FRESH: u32 = 23;

/// The declarations of the hand-built tests of pattern mode: the name index each
/// was asked with, and answers
/// `compare` with `answer` after pushing `members`.
pub(super) struct Fresh {
    asked: Vec<u32>,
    answer: DeclMatch,
    members: Vec<[Ty; 2]>,
}

impl Default for Fresh {
    fn default() -> Fresh {
        Fresh {
            asked: Vec::new(),
            answer: DeclMatch::Clash,
            members: Vec::new(),
        }
    }
}

impl Outside for Fresh {
    fn packages(&mut self, _: &mut Checker) -> Result<(), Clash> {
        Err(Clash)
    }
    fn compare_names(&mut self, _: &mut Checker, _: u32, _: u32) -> std::cmp::Ordering {
        panic!("no packages")
    }
    fn complete(&mut self, _: &mut Checker, _: u32, _: u32, _: u32) -> Completion {
        panic!("no packages")
    }
    fn compatible(&mut self, _: &mut Checker, _: Node, _: Node) -> bool {
        panic!("no packages")
    }
    fn same_path(&mut self, _: &mut Checker, _: u32, _: u32) -> bool {
        panic!("no packages")
    }
    fn subtype(&mut self, _: &mut Checker, _: Node, _: Node) -> bool {
        panic!("no packages")
    }

    fn fresh_abstract(&mut self, c: &mut Checker, name: u32) -> Result<u32, Clash> {
        self.asked.push(name);
        Ok(c.types.rows.len() as u32)
    }

    fn compare(&mut self, c: &mut Checker, _: u32, _: u32) -> DeclMatch {
        for &[left, right] in &self.members {
            c.push_compatible(left, right);
        }
        self.answer
    }
}

/// [`checker`] with the declarations of pattern mode: `int`, `string`,
/// `unit` and `array` are predefined (`LOCAL` and `PREDEF`), `n0` and
/// `n1` locally abstract types of the newtype levels 1 and 2, `k`, `d`,
/// `e`, `t2`, `k2` and `wrap` types of another unit. [`Fresh`] answers for
/// them.
pub(super) fn pattern_checker(mode: Mode) -> Checker {
    let mut c = checker(mode);
    for ty in [INT, STRING, UNIT] {
        c.types.set_local(ty);
        c.types.set_predefined(ty);
    }
    let row = |arity: u16, flags: u8| TypeInfo {
        manifest: NONE,
        scope: Scope::NONE,
        newtype: NONE,
        arity,
        flags,
        reserved: 0,
    };
    for level in [1, 2] {
        c.types.newtypes.push(Newtype {
            level,
            expansion_level: level,
        });
        let scope = c.types.add_scope(level);
        c.types.rows.push(TypeInfo {
            scope,
            newtype: c.types.newtypes.len() as u32 - 1,
            ..row(0, NEWTYPE)
        });
    }
    c.types.rows.extend([
        row(1, 0),
        row(1, DATATYPE),
        row(1, DATATYPE),
        row(0, 0),
        row(2, 0),
        row(1, 0),
        row(1, 0),
    ]);
    c.types.set_local(ARR);
    c.types.set_predefined(ARR);
    let level = std::mem::replace(&mut c.g.level, GENERIC);
    let parameter = var(&mut c);
    let body = constr(&mut c, K, &[parameter]);
    c.g.level = level;
    abbreviation(&mut c, WRAP, &[parameter], body);
    assert_eq!(c.types.rows.len() as u32, FRESH);
    c
}

/// A variable at `level` whose name is `text`.
fn named_var_at(c: &mut Checker, level: u32, text: &str) -> Ty {
    let name = name_index(c, text);
    let ty = var_at(c, level);
    c.g.nodes[ty.0 as usize].a = name;
    ty
}

/// The checker is as a pattern unification must leave it, on either
/// result: expression mode, both flags off, no newtype level, no pair
/// assumed, no frame, no open attempt.
fn assert_pattern_left(c: &Checker) {
    assert!(c.umode == UnifyMode::Expression);
    assert!(!c.generate_equations && !c.assume_injective);
    assert_eq!(c.newtype_level, 0);
    assert!(c.pairs.keys.is_empty() && c.compatible.keys.is_empty());
    assert!(c.frames.is_empty() && c.tries.is_empty() && c.scopes.is_empty());
}

/// Witness: `let f = (type a, x: t<a>) => switch x { | Int => ... }`
/// with `type rec t<_> = Int: t<int>`: the result `t<int>` of the
/// constructor against `t<a>`, at the arguments. A locally abstract type
/// against a type that is not one gets the equation on either side
/// (compiler/ml/ctype.ml:2385-2392), the two nodes stay two nodes, and
/// the type is no longer `instantiable`. Under the equation an
/// expression unification of the two succeeds by expansion. After
/// `cut_equations(0)` the row is what it was and a new `n0` does not
/// unify with `int`.
///
/// Reaches: R3h.
#[test]
fn an_equation_goes_to_the_locally_abstract_type_and_links_nothing() {
    for swapped in [false, true] {
        let mut c = pattern_checker(Mode::Success);
        let before = c.types.rows[N0 as usize];
        let (n0, int) = (constr(&mut c, N0, &[]), constr(&mut c, INT, &[]));
        let pair = if swapped { [int, n0] } else { [n0, int] };
        assert!(
            c.unify_pattern(&mut Fresh::default(), 2, true, true, pair[0], pair[1])
                .is_ok()
        );
        assert_pattern_left(&c);
        assert_eq!(c.equations.len(), 1);
        assert_eq!(
            c.equations[0],
            super::rows::Equation::of(N0, before)
        );
        let row = c.types.rows[N0 as usize];
        assert_eq!(row.flags & (ABBREV | NEWTYPE), ABBREV | NEWTYPE);
        assert!(!c.types.instantiable(N0));
        assert_eq!((c.g.repr(n0), c.g.repr(int)), (n0, int));
        let (other, target) = (constr(&mut c, N0, &[]), constr(&mut c, INT, &[]));
        assert!(c.unify(&mut Fresh::default(), other, target).is_ok());
        c.cut_equations(0);
        assert!(c.equations.is_empty());
        assert_eq!(c.types.rows[N0 as usize], before);
        let (other, target) = (constr(&mut c, N0, &[]), constr(&mut c, INT, &[]));
        assert!(c.unify(&mut Fresh::default(), other, target).is_err());
    }
}

/// Witness: `(type a, type b, x: eq<a, b>) => switch x { | Refl => ... }`
/// with `Refl: eq<'c, 'c>`, `b` declared inside `a`. Of two locally
/// abstract types the one of the higher newtype level gets the equation,
/// on either side (compiler/ml/ctype.ml:2373-2384): `n1` (level 2), with
/// `n0` (level 1) its body. A locally abstract type against an abstract
/// type of another unit (`find_newtype_level` gives `(0, 0)` for it,
/// ctype.ml:2085-2091): the locally abstract one. Two abstract types of
/// another unit have one level: the RIGHT one gets it (`else (path',
/// t1')`).
///
/// Reaches: R3h.
#[test]
fn of_two_instantiable_types_the_newer_gets_the_equation() {
    for (left, right, source) in [
        (N0, N1, N1),
        (N1, N0, N1),
        (N0, T, N0),
        (T, N0, N0),
        (T, T2, T2),
        (T2, T, T),
    ] {
        let mut c = pattern_checker(Mode::Success);
        let (l, r) = (constr(&mut c, left, &[]), constr(&mut c, right, &[]));
        assert!(
            c.unify_pattern(&mut Fresh::default(), 2, true, true, l, r)
                .is_ok()
        );
        assert_eq!(c.equations.len(), 1, "{left} {right}");
        assert_eq!(c.equations[0].type_index, source, "{left} {right}");
        let other = if source == left { right } else { left };
        let node = constr(&mut c, source, &[]);
        let expansion = c.expand_head(node, ExpandMode::Unif).unwrap();
        assert_eq!(path(&mut c, expansion), other);
    }
}

/// Witness: `Pair: t<(int, string)>` against `t<a>`. The body of an
/// equation is a generic copy (`duplicate_type destination`,
/// compiler/ml/ctype.ml:2095): every node of it is generic, it is not
/// the destination, and the destination has the levels it had. An
/// expansion of the type is a copy at the level of the node expanded.
///
/// Reaches: R3h.
#[test]
fn the_body_of_an_equation_is_a_generic_copy() {
    let mut c = pattern_checker(Mode::Success);
    let (int, string) = (constr(&mut c, INT, &[]), constr(&mut c, STRING, &[]));
    let destination = tuple(&mut c, &[int, string]);
    let n0 = constr(&mut c, N0, &[]);
    assert!(
        c.unify_pattern(&mut Fresh::default(), 2, true, true, n0, destination)
            .is_ok()
    );
    let manifest = c.types.manifests[c.types.rows[N0 as usize].manifest as usize];
    let body = manifest.body;
    assert_ne!(body, destination);
    for ty in [body, child(&mut c, body, 0), child(&mut c, body, 1)] {
        assert_eq!(c.g.nodes[ty.0 as usize].level, GENERIC);
    }
    for ty in [destination, int, string] {
        assert_eq!(c.g.nodes[ty.0 as usize].level, 2);
    }
    let expansion = c.expand_head(n0, ExpandMode::Unif).unwrap();
    assert!(expansion != body && expansion != destination);
    assert_eq!(c.g.nodes[expansion.0 as usize].level, 2);
    let second = child(&mut c, expansion, 1);
    assert_eq!(path(&mut c, second), STRING);
}

/// Witness: `Pack: t<('x, ('y, 'x))>` against `t<a>` after the instance
/// of the constructor: its variables are at the newtype level. `reify`
/// makes one new abstract type for each variable, in the order
/// `iter_type_expr` visits them, each once (compiler/ml/ctype.ml:
/// 1828-1840): the supplier is asked with the name of `x`, then of `y`.
/// Each variable is a link to a nullary constructor of its type at the
/// variable's level; the type's row is a locally abstract type of the
/// newtype level (`new_declaration (Some (newtype_level, newtype_level))
/// None`, ctype.ml:1816).
///
/// Reaches: R3h.
#[test]
fn reify_makes_one_type_for_each_variable_in_visit_order() {
    let mut c = pattern_checker(Mode::Success);
    let mut outside = Fresh::default();
    let (x, y) = (named_var_at(&mut c, 2, "x"), named_var_at(&mut c, 3, "y"));
    let inner = tuple(&mut c, &[y, x]);
    let destination = tuple(&mut c, &[x, inner]);
    let n0 = constr(&mut c, N0, &[]);
    assert!(
        c.unify_pattern(&mut outside, 2, true, true, n0, destination)
            .is_ok()
    );
    assert_eq!(
        outside.asked,
        [name_index(&mut c, "x"), name_index(&mut c, "y")]
    );
    for (variable, level, ty) in [(x, 2, FRESH), (y, 3, FRESH + 1)] {
        let node = c.g.repr(variable);
        assert_ne!(node, variable);
        assert_eq!(path(&mut c, node), ty);
        assert_eq!(c.g.nodes[node.0 as usize].level, level);
        let row = c.types.rows[ty as usize];
        assert_eq!((row.flags, row.arity), (NEWTYPE, 0));
        let newtype = c.types.newtypes[row.newtype as usize];
        assert_eq!((newtype.level, newtype.expansion_level), (2, 2));
    }
    assert_eq!(c.equations.len(), 1);
}

/// Witness: a variable of the scrutinee's type that is older than the
/// pattern (`(x: t<'a>) => switch x { | Int => ... }` inside a function
/// whose `'a` is not generalized yet). `reify` links the variable to its
/// new type and THEN refuses it, because it is below the newtype level
/// (`link_type ty t; if ty.level < newtype_level then raise (Unify [(t,
/// newvar2 ty.level)])`, compiler/ml/ctype.ml:1837-1839): the
/// unification fails, the variable stays a link (observed on the old
/// checker: decision 62), no equation is added, and in the explaining
/// mode the last pair of the trace is the new type and a new variable at
/// the variable's level.
///
/// Reaches: R3h.
#[test]
fn reify_links_a_variable_below_the_newtype_level_and_clashes() {
    for mode in [Mode::Success, Mode::Explain] {
        let mut c = pattern_checker(mode);
        let old = var_at(&mut c, 1);
        let int = constr(&mut c, INT, &[]);
        let destination = tuple(&mut c, &[old, int]);
        let n0 = constr(&mut c, N0, &[]);
        assert!(
            c.unify_pattern(&mut Fresh::default(), 2, true, true, n0, destination)
                .is_err()
        );
        assert_pattern_left(&c);
        assert!(c.equations.is_empty());
        let node = c.g.repr(old);
        assert_ne!(node, old);
        assert_eq!(path(&mut c, node), FRESH);
        assert_eq!(c.g.nodes[node.0 as usize].level, 1);
        if mode == Mode::Explain {
            let [left, right] = *c.trace.last().unwrap();
            assert_eq!(left, node);
            let variable = c.g.nodes[right.0 as usize];
            assert_eq!((variable.tag(), variable.level), (VAR, 1));
        }
    }
}

/// Witness: `Int: t<int>` against `t<k<a>>`'s argument and its
/// relatives: two constructors of one type in pattern mode
/// (compiler/ml/ctype.ml:2349-2358). As `unify_gadt` runs it
/// (`assume_injective`) the arguments are unified with equations:
/// `k<n0>` against `k<int>` gives `n0 := int`. Without
/// `assume_injective` a data type (`d`) and a type of the unit (`LOCAL`,
/// here set on `box`) still do. Without `generate_equations` the
/// arguments are unified without equations: `n0` against `int` is then
/// reified and nothing more (ctype.ml:2393-2397): a success and no
/// equation. The two constructor nodes are never linked, and the flags
/// are what they were afterwards (`set_mode_pattern` puts them back,
/// ctype.ml:256-273).
///
/// Reaches: R3h.
#[test]
fn the_arguments_of_one_type_are_unified_by_the_flags() {
    for (ty, generate, injective, equation) in [
        (K, true, true, true),
        (D, true, false, true),
        (BOX, true, false, true),
        (K, false, true, false),
        (K, false, false, false),
        (D, false, false, false),
    ] {
        let mut c = pattern_checker(Mode::Success);
        c.types.set_local(BOX);
        let (n0, int) = (constr(&mut c, N0, &[]), constr(&mut c, INT, &[]));
        let (left, right) = (constr(&mut c, ty, &[n0]), constr(&mut c, ty, &[int]));
        assert!(
            c.unify_pattern(&mut Fresh::default(), 2, generate, injective, left, right)
                .is_ok()
        );
        assert_pattern_left(&c);
        assert_eq!(
            c.equations.len(),
            usize::from(equation),
            "{ty} {generate} {injective}"
        );
        assert_eq!((c.g.repr(left), c.g.repr(right)), (left, right));
        assert_eq!((c.g.repr(n0), c.g.repr(int)), (n0, int));
    }
}

/// Witness: `Pair: t<(int, int)>` against `t<(a, int)>`. Two structures
/// in pattern mode are assumed equal and NOT linked (`Pattern ->
/// add_type_equality t1' t2'`, compiler/ml/ctype.ml:2327-2331): the old
/// checker links them and is no judge here (decision 62). The two
/// tuples are two nodes afterwards, the equation `n0 := int` is added,
/// and the table of assumed pairs is empty again. A clash below
/// (`(n0, (int, int))` against `(int, (int, int, int))`: `unify_list`
/// of two lengths) leaves both tuples as they
/// were, in both modes, and the equation its first element added stays
/// until the caller cuts it (`env` is not restored by a failure).
///
/// Reaches: R3h.
#[test]
fn two_structures_are_assumed_equal_and_not_linked() {
    for mode in [Mode::Success, Mode::Explain] {
        for clash in [false, true] {
            let mut c = pattern_checker(mode);
            let (n0, int) = (constr(&mut c, N0, &[]), constr(&mut c, INT, &[]));
            // The clash is two tuples of different lengths, which no
            // arm of a constructor takes (`mcomp` is R3r's).
            let ints: Vec<Ty> = (0..5).map(|_| constr(&mut c, INT, &[])).collect();
            let (first, second) = if clash {
                (tuple(&mut c, &ints[..2]), tuple(&mut c, &ints[2..]))
            } else {
                (ints[0], ints[1])
            };
            let (left, right) = (tuple(&mut c, &[n0, first]), tuple(&mut c, &[int, second]));
            let (l, r) = (c.g.nodes[left.0 as usize], c.g.nodes[right.0 as usize]);
            let result = c.unify_pattern(&mut Fresh::default(), 2, true, true, left, right);
            assert_eq!(result.is_err(), clash);
            assert_pattern_left(&c);
            assert_eq!(
                (c.g.nodes[left.0 as usize], c.g.nodes[right.0 as usize]),
                (l, r)
            );
            assert_eq!(c.equations.len(), 1);
            assert_eq!(c.equations[0].type_index, N0);
            if clash && mode == Mode::Explain {
                assert_eq!(c.trace.first(), Some(&[left, right]));
            }
        }
    }
}

/// Witness: `(type a, type b, x: eq<a, b>, w: eq<a, int>, y: b): a =>
/// switch (x, w) { | (Refl, Refl) => y }`: in the case, `b` against `a`
/// in expression mode under `b := a` and `a := int`. The arm of `unify`
/// for two locally abstract types under local constraints expands the
/// NEWER one, once, and no more ("Do not use local constraints more than
/// necessary", compiler/ml/ctype.ml:2258-2269):
///
/// ```text
/// if find_newtype_level !env p1 < find_newtype_level !env p2 then
///   unify env t1 (try_expand_once !env t2)
/// else unify env (try_expand_once !env t1) t2
/// ```
///
/// `n1` (level 2) expands to a copy of its body, a node of `n0`, which
/// the arm for two constructors of one type links to the other `n0`
/// node (ctype.ml:2248-2257): the memorized expansion of the `n1` node
/// IS that node afterwards, and `n0`, which has an equation too, was
/// never expanded: its memo is empty. Without the arm unify2 would
/// expand both heads to `int`.
///
/// The equations are added in the order `n1 := n0` (both instantiable:
/// the newer is the source, ctype.ml:2376-2387), then `n0 := int`; the
/// expansion level of each is the newtype level of its pattern
/// (`Env.add_local_constraint`, compiler/ml/env.ml:1805-1810).
///
/// Reaches: R3h.
#[test]
fn the_newer_of_two_locally_abstract_types_is_expanded_once() {
    let mut c = pattern_checker(Mode::Success);
    let (n1, older) = (constr(&mut c, N1, &[]), constr(&mut c, N0, &[]));
    assert!(
        c.unify_pattern(&mut Fresh::default(), 3, true, true, n1, older)
            .is_ok()
    );
    let (n0, int) = (constr(&mut c, N0, &[]), constr(&mut c, INT, &[]));
    assert!(
        c.unify_pattern(&mut Fresh::default(), 4, true, true, n0, int)
            .is_ok()
    );
    assert_eq!(c.equations.len(), 2);
    assert_eq!(
        (c.equations[0].type_index, c.equations[1].type_index),
        (N1, N0)
    );
    assert_eq!(
        (c.find_newtype_level(N1), c.find_newtype_level(N0)),
        ((2, 3), (1, 4))
    );
    // The two nodes are made at the level of the newer equation: an
    // expansion under tracing refuses a node below the level of its
    // equation (compiler/ml/ctype.ml:1226; R3s).
    c.g.level = 4;
    let (left, right) = (constr(&mut c, N1, &[]), constr(&mut c, N0, &[]));
    assert!(c.unify(&mut Fresh::default(), left, right).is_ok());
    assert_eq!((c.g.repr(left), c.g.repr(right)), (left, right));
    // The unification traced GADT instances (an equation is a local
    // constraint), so once R3s is built the expansion is in the node's
    // own memo, which is not read outside tracing.
    let mut expansion = c.find_expansion(left, false);
    if expansion.0 == NONE {
        expansion = c.own_expansion(left);
    }
    assert_eq!(c.g.repr(expansion), right);
    assert_eq!(c.find_expansion(right, false).0, NONE);
    // The other way round the same type is expanded: the newer one,
    // now on the right. The `n1` node stays a node, and the `n0` node is
    // linked to a node of `n0`.
    let (left, right) = (constr(&mut c, N0, &[]), constr(&mut c, N1, &[]));
    assert!(c.unify(&mut Fresh::default(), left, right).is_ok());
    assert_eq!(c.g.repr(right), right);
    assert_eq!(path(&mut c, left), N0);
}

/// Which types an equation may name its own type in
/// (`local_non_recursive_abbrev`, compiler/ml/ctype.ml:1503-1536, called
/// with `strict = false`; `add_gadt_equation` adds nothing and does not
/// clash when it answers false, ctype.ml:2093-2094):
///
/// ```text
/// | Tconstr (p', args, _abbrev) -> (
///   if Path.same p p' then raise Occur;
///   if (not strict) && is_contractive env p' then ()
///   else
///     let visited = ty :: visited in
///     try
///       (* try expanding, since [p] could be hidden *)
///       local_non_recursive_abbrev strict visited env p
///         (try_expand_head try_expand_once env ty)
///     with Cannot_expand ->
///       let params =
///         try (Env.find_type p' env).type_params with Not_found -> args
///       in
///       List.iter2
///         (fun tv ty ->
///           let strict = strict || not (is_Tvar (repr tv)) in
///           local_non_recursive_abbrev strict visited env p ty)
///         params args)
/// | _ ->
///   if strict then
/// ```
///
/// The first four cases are source programs both compilers were run on
/// (the review of the sixth skeleton turn): `type rec eq<_, _> = Refl:
/// eq<'a, 'a>` and `let f = (type a, x: eq<a, T>, y: a): T => switch x {
/// | Refl => y }`. For `T` = `(a, int)`, `array<a>` and `box<a>` with
/// `type box<'a> = Box('a)` both ACCEPT: the equation is added (a tuple
/// at the top is not searched while not strict; a predefined type
/// without a manifest and a data type are contractive, ctype.ml:
/// 1371-1375, and not entered). For `T` = `M.t<a>` with `module M: {type
/// t<'a>} = {type t<'a> = int}` both REFUSE ("This has type: a / But
/// this switch is expected to return: M.t<a>"): an abstract constructor
/// is not contractive and cannot be expanded, so its arguments are
/// walked, and no equation is added.
///
/// The others follow from the lines above: an abbreviation is expanded
/// first, so `wrap<a>` with `type wrap<'x> = k<'x>` is refused and
/// `pa<a>` with `type pa<'x> = ('x, int)` is added; below an abstract
/// constructor the walk is still not strict, so `k<(a, int)>` is added
/// (`strict || not (is_Tvar (repr tv))`, ctype.ml:1522: the declared
/// parameter of `k` is a variable; this case was NOT run through the
/// compilers), unless the parameter of the
/// declaration is not a variable (`TypeTable::constrained`), or the type
/// has no declaration and the argument is not a variable (`with
/// Not_found -> args`).
///
/// Reaches: R3h.
#[test]
fn an_equation_names_its_type_only_below_a_structure_or_a_contractive_type() {
    /// A type index the table has no row for.
    const UNDECLARED: u32 = 1_000;
    let pair = |c: &mut Checker| {
        let (inner, int) = (constr(c, N0, &[]), constr(c, INT, &[]));
        tuple(c, &[inner, int])
    };
    let of = |ty: u32| move |c: &mut Checker| {
        let inner = constr(c, N0, &[]);
        constr(c, ty, &[inner])
    };
    let over_pair = |ty: u32| move |c: &mut Checker| {
        let argument = pair(c);
        constr(c, ty, &[argument])
    };
    type Build = Box<dyn Fn(&mut Checker) -> Ty>;
    let cases: [(&str, Build, bool, bool); 10] = [
        ("(a, int)", Box::new(pair), false, true),
        ("array<a>", Box::new(of(ARR)), false, true),
        ("d<a>", Box::new(of(D)), false, true),
        ("k<a>", Box::new(of(K)), false, false),
        ("wrap<a>", Box::new(of(WRAP)), false, false),
        ("pa<a>", Box::new(of(PA)), false, true),
        ("k<(a, int)>", Box::new(over_pair(K)), false, true),
        ("k<(a, int)>, constrained", Box::new(over_pair(K)), true, false),
        ("undeclared<(a, int)>", Box::new(over_pair(UNDECLARED)), false, false),
        ("d<(a, int)>", Box::new(over_pair(D)), false, true),
    ];
    for (text, build, constrained, added) in cases {
        let mut c = pattern_checker(Mode::Success);
        if constrained {
            c.types.constrained_bits = vec![0; K as usize + 1];
            c.types.constrained_bits[K as usize] = 1;
        }
        let destination = build(&mut c);
        let n0 = constr(&mut c, N0, &[]);
        assert!(
            c.unify_pattern(&mut Fresh::default(), 2, true, true, n0, destination)
                .is_ok(),
            "{text}"
        );
        assert_pattern_left(&c);
        assert_eq!(c.equations.len(), usize::from(added), "{text}");
        let flags = c.types.rows[N0 as usize].flags;
        assert_eq!(flags & ABBREV != 0, added, "{text}");
        if added {
            // Under the equation the type expands to a copy of the
            // destination in which a node of the type itself is a link
            // to the node expanded (`find_repr`, ctype.ml:720, 782: the
            // memo is written before the body is copied).
            let node = constr(&mut c, N0, &[]);
            let expansion = c.expand_head(node, ExpandMode::Unif).unwrap();
            assert_ne!(expansion, node, "{text}");
        }
    }
}

/// `non_recursive_abbrev` on a type that reaches itself: OCaml's
/// `visited` is the list of the nodes on the way, and a node on it is
/// skipped whatever the strictness it was entered with
/// (`local_non_recursive_abbrev`, compiler/ml/ctype.ml:1503-1511 and
/// 1525-1529):
///
/// ```text
/// let rec local_non_recursive_abbrev strict visited env p ty =
///   let ty = repr ty in
///   if not (List.memq ty visited) then
///     match ty.desc with
///     | Tconstr (p', args, _abbrev) -> (
///       if Path.same p p' then raise Occur;
///       if (not strict) && is_contractive env p' then ()
///       else
///         let visited = ty :: visited in
/// ...
///     | _ ->
///       if strict then
///         (* PR#7374 *)
///         let visited = ty :: visited in
///         iter_type_expr (local_non_recursive_abbrev true visited env p) ty
/// ```
///
/// `k2` is abstract (not contractive), its first parameter a variable
/// and its second constrained. Two witnesses, both hand-built (only
/// pattern mode makes a type that reaches itself, and no source program
/// was found for either):
///
/// 1. `y = k2<(n0, int), (y)>`. OCaml enters `y` not strictly
///    (`visited = [y]`), does not search `(n0, int)` (not strict),
///    enters `(y)` strictly and skips `y`, which is on the way: "not
///    recursive". A walk that enters `y` again because the second
///    meeting is strict finds `n0` in the first argument.
/// 2. `r = k2<y, x>` with `x = (y)` the second argument of that `y`.
///    Below the first argument all is as in 1, and `y` and `x` are
///    left. The second argument is `x`, strictly, with `visited = [r]`:
///    `y` is not on the way now and is entered strictly, and `(n0,
///    int)` holds `n0`: "recursive". A walk that remembered `x` as done
///    when it left it in the first argument answers "not recursive":
///    `x` was left after a strict meeting of `y`, which was on the way
///    and entered otherwise, so it is not remembered.
///
/// Reaches: R3h.
#[test]
fn a_type_on_the_way_is_skipped_whatever_its_strictness() {
    let build = |c: &mut Checker| {
        c.types.constrained_bits = vec![0; K2 as usize + 1];
        c.types.constrained_bits[K2 as usize] = 2;
        let (n0, int) = (constr(c, N0, &[]), constr(c, INT, &[]));
        let first = tuple(c, &[n0, int]);
        let hole = var(c);
        let x = tuple(c, &[hole]);
        let y = constr(c, K2, &[first, x]);
        c.g.link(hole, y);
        (y, x)
    };
    let mut c = pattern_checker(Mode::Success);
    let (y, _) = build(&mut c);
    assert_eq!(c.non_recursive_abbrev(N0, y), Ok(true));
    assert!(c.frames.is_empty());
    // The same answer a second time: the marks of a call are its own.
    assert_eq!(c.non_recursive_abbrev(N0, y), Ok(true));
    let mut c = pattern_checker(Mode::Success);
    let (y, x) = build(&mut c);
    let r = constr(&mut c, K2, &[y, x]);
    assert_eq!(c.non_recursive_abbrev(N0, r), Ok(false));
    assert!(c.frames.is_empty());
}

/// The occurrence test of a variable in pattern mode (`occur_full` with
/// `allow_recursive`, compiler/ml/ctype.ml:1467-1490; `occur_rec`,
/// 1384-1408):
///
/// ```text
/// | Tconstr (p, _tl, _abbrev) -> (
///   if allow_recursive && is_contractive env p then ()
///   else
/// ...
/// | Tobject _ | Tvariant _ -> ()
/// | _ ->
///   if allow_recursive || Type_set.mem ty visited then ()
/// ```
///
/// A structure that is not a constructor is not entered, nor is a
/// contractive constructor (a data type, a predefined type without a
/// manifest). So in pattern mode a variable is bound to a tuple, to a
/// data type or to `array` that holds it, where expression mode
/// clashes; the levels are lowered as by any binding (`update_level
/// env t1.level t2`, ctype.ml:2222): `w`, of level 2 below the tuple,
/// is at the variable's level 1 afterwards. Through a constructor that
/// is not contractive the occurrence is a clash in both modes, directly
/// (`k<'v>`) and through an abbreviation that expands to one
/// (`wrap<'v>`); below a structure below such a constructor it is not
/// one (`k<('v, int)>`). A variable against a constructor that holds it
/// goes to unify2 first (`Tvar _, Tconstr _ when deep_occur t1 t2`,
/// ctype.ml:2240), whose variable arm makes the same test (2316-2319).
///
/// Reaches: R3h.
#[test]
fn a_variable_is_bound_to_a_type_that_holds_it_below_a_structure() {
    for mode in [Mode::Success, Mode::Explain] {
        let build = |c: &mut Checker, shape: u32, v: Ty| -> Ty {
            let int = constr(c, INT, &[]);
            match shape {
                0 => tuple(c, &[v, int]),
                1 => constr(c, D, &[v]),
                2 => constr(c, ARR, &[v]),
                3 => constr(c, K, &[v]),
                4 => constr(c, WRAP, &[v]),
                _ => {
                    let pair = tuple(c, &[v, int]);
                    constr(c, K, &[pair])
                }
            }
        };
        for (shape, pattern) in [(0, true), (1, true), (2, true), (3, false), (4, false), (5, true)] {
            for swapped in [false, true] {
                let mut c = pattern_checker(mode);
                let v = var_at(&mut c, 1);
                let ty = build(&mut c, shape, v);
                let pair = if swapped { [ty, v] } else { [v, ty] };
                let result =
                    c.unify_pattern(&mut Fresh::default(), 2, true, true, pair[0], pair[1]);
                assert_eq!(result.is_ok(), pattern, "{shape} {swapped}");
                assert_pattern_left(&c);
                if pattern {
                    let root = c.g.repr(v);
                    assert_eq!(root, c.g.repr(ty), "{shape} {swapped}");
                    assert_ne!(c.g.nodes[root.0 as usize].tag(), VAR);
                    assert_eq!(c.g.nodes[root.0 as usize].level, 1, "{shape} {swapped}");
                } else {
                    assert_eq!(c.g.repr(v), v, "{shape} {swapped}");
                }
                // Expression mode refuses every one of them.
                let mut c = pattern_checker(mode);
                let v = var_at(&mut c, 1);
                let ty = build(&mut c, shape, v);
                let pair = if swapped { [ty, v] } else { [v, ty] };
                assert!(
                    c.unify(&mut Fresh::default(), pair[0], pair[1]).is_err(),
                    "{shape} {swapped}"
                );
            }
        }
        // The levels below the structure are lowered.
        let mut c = pattern_checker(mode);
        let (v, w) = (var_at(&mut c, 1), var_at(&mut c, 2));
        let inner = tuple(&mut c, &[w, v]);
        let ty = tuple(&mut c, &[v, inner]);
        assert!(
            c.unify_pattern(&mut Fresh::default(), 2, true, true, v, ty)
                .is_ok()
        );
        for node in [ty, inner, w] {
            assert_eq!(c.g.nodes[node.0 as usize].level, 1);
        }
    }
}

/// Witness: a pattern whose type has 10,000 components. Relations
/// between 1,000 and 10,000 (CHECKER_REWRITE 8.9, "Step tests"):
/// - a chain of n nested tuples against a second chain of the same
///   shape in pattern mode: the steps are linear in the pairs, no node
///   of either chain is a link, the table of assumed pairs is empty;
/// - `reify` of a tuple of n variables, each named twice: every
///   variable is visited once, steps linear, n types made; and of a
///   chain of n tuples each naming the one below twice (n + 1 nodes,
///   2^n paths): steps linear, one type made;
/// - n equations added and cut: steps linear, every row what it was.
///
/// Reaches: R3h.
#[test]
fn pattern_mode_at_ten_thousand() {
    let chain = |c: &mut Checker, n: u32| {
        let mut ty = constr(c, INT, &[]);
        for _ in 0..n {
            let int = constr(c, INT, &[]);
            ty = tuple(c, &[int, ty]);
        }
        ty
    };
    let structures = |n: u32| {
        let mut c = pattern_checker(Mode::Success);
        let (left, right) = (chain(&mut c, n), chain(&mut c, n));
        let nodes = c.g.nodes.len();
        let mut result = Err(super::unify::Clash);
        let count = steps::scope(|| {
            result = c.unify_pattern(&mut Fresh::default(), 2, true, true, left, right)
        });
        assert!(result.is_ok());
        assert_pattern_left(&c);
        // The nullary `int` pairs are linked in every mode
        // (ctype.ml:2248-2257); no tuple is.
        for index in 0..nodes {
            let node = c.g.nodes[index];
            assert!(node.tag() != LINK || path(&mut c, Ty(index as u32)) == INT);
        }
        count
    };
    let (small, large) = (structures(1_000), structures(10_000));
    assert!(large <= 11 * small, "structures: {small} {large}");

    let reified = |n: u32| {
        let mut c = pattern_checker(Mode::Success);
        let mut outside = Fresh::default();
        let variables: Vec<Ty> = (0..n).map(|_| var(&mut c)).collect();
        let mut elements = variables.clone();
        elements.extend(&variables);
        let ty = tuple(&mut c, &elements);
        c.newtype_level = 2;
        let mut result = Err(super::unify::Clash);
        let count = steps::scope(|| result = c.reify(&mut outside, ty));
        assert!(result.is_ok());
        assert_eq!(outside.asked.len(), n as usize);
        count
    };
    let (small, large) = (reified(1_000), reified(10_000));
    assert!(large <= 11 * small, "reify: {small} {large}");

    // A chain of n tuples, each naming the one below twice, over one
    // variable: n + 1 nodes and 2^n paths. Every node is visited once.
    let shared = |n: u32| {
        let mut c = pattern_checker(Mode::Success);
        let mut outside = Fresh::default();
        let mut ty = var(&mut c);
        for _ in 0..n {
            ty = tuple(&mut c, &[ty, ty]);
        }
        c.newtype_level = 2;
        let mut result = Err(super::unify::Clash);
        let count = steps::scope(|| result = c.reify(&mut outside, ty));
        assert!(result.is_ok());
        assert_eq!(outside.asked.len(), 1);
        count
    };
    let (small, large) = (shared(1_000), shared(10_000));
    assert!(large <= 11 * small, "reify of shared nodes: {small} {large}");

    let equations = |n: u32| {
        let mut c = pattern_checker(Mode::Success);
        let first = c.types.rows.len() as u32;
        for _ in 0..n {
            let row = c.types.rows[T as usize];
            c.types.rows.push(row);
        }
        let before = c.types.rows.clone();
        let count = steps::scope(|| {
            for index in 0..n {
                let (ty, int) = (constr(&mut c, first + index, &[]), constr(&mut c, INT, &[]));
                assert!(
                    c.unify_pattern(&mut Fresh::default(), 2, true, true, ty, int)
                        .is_ok()
                );
            }
            assert_eq!(c.equations.len(), n as usize);
            c.cut_equations(0);
        });
        assert_eq!(c.types.rows, before);
        count
    };
    let (small, large) = (equations(1_000), equations(10_000));
    assert!(large <= 11 * small, "equations: {small} {large}");
}

/// Witness: an equation whose destination has 10,000 nodes that share
/// their children: `t(0) = int`, `t(i + 1) = k2<t(i), t(i)>` for an
/// abstract `k2`, n + 1 nodes and 2^n paths. Relations between 1,000
/// and 10,000:
/// - `non_recursive_abbrev` visits a node once however many paths reach
///   it (twice at most: once strictly, compiler/ml/ctype.ml:1503-1529):
///   linear, where OCaml's list of the nodes on the way walks every
///   path; with `n0` at the bottom the answer is false, after as many
///   steps;
/// - `duplicate` keeps the sharing (`duplicate_type`, ctype.ml:496): n +
///   1 new nodes, all generic, linear steps, and the destination has the
///   levels it had and no speculation is left open.
///
/// Reaches: R3h.
#[test]
fn an_equation_over_ten_thousand_shared_nodes_is_linear() {
    let run = |n: u32, strict: bool, bottom: u32| {
        let mut c = pattern_checker(Mode::Success);
        if strict {
            c.types.constrained_bits = vec![0; K2 as usize + 1];
            c.types.constrained_bits[K2 as usize] = 3;
        }
        let mut ty = constr(&mut c, bottom, &[]);
        for _ in 0..n {
            ty = constr(&mut c, K2, &[ty, ty]);
        }
        let nodes = c.g.nodes.len();
        let mut answer = Ok(false);
        let walk = steps::scope(|| answer = c.non_recursive_abbrev(N0, ty));
        assert_eq!(answer, Ok(bottom != N0));
        assert!(c.frames.is_empty());
        let levels: Vec<u32> = c.g.nodes.iter().map(|node| node.level).collect();
        let mut copy = ty;
        let duplicate = steps::scope(|| copy = c.duplicate(ty));
        assert_ne!(copy, ty);
        assert_eq!(c.g.nodes.len(), nodes + n as usize + 1);
        assert!(c.g.nodes[nodes..].iter().all(|node| node.level == GENERIC));
        let after: Vec<u32> = c.g.nodes[..nodes].iter().map(|node| node.level).collect();
        assert_eq!(after, levels);
        assert_eq!(c.g.speculation_depth, 0);
        (walk, duplicate)
    };
    for (strict, bottom) in [(false, INT), (true, INT), (false, N0), (true, N0)] {
        let (small, large) = (run(1_000, strict, bottom), run(10_000, strict, bottom));
        assert!(large.0 <= 11 * small.0, "walk {strict} {bottom}: {small:?} {large:?}");
        assert!(large.1 <= 11 * small.1, "duplicate {strict} {bottom}: {small:?} {large:?}");
    }
}

/// Witness: `duplicate` copies every node of its destination whatever
/// its level (`Subst.typexp`, compiler/ml/subst.ml:144-158: `| _ ->`
/// makes a stub and copies): a tuple that is not generic over a tuple
/// that IS generic over `int` that is not. A pass that stops at a
/// generic node, as `Graph::generalize` does, leaves `int` at its level
/// and the copy shares it with the destination. After `duplicate` the
/// graph has grown by exactly the three nodes, every node of the copy
/// is generic, and the three nodes of the destination have the levels
/// they had.
///
/// Reaches: R3r.
#[test]
fn duplicate_copies_below_a_generic_node() {
    let mut c = checker(Mode::Success);
    let int = constr(&mut c, INT, &[]);
    let inner = tuple_at(&mut c, GENERIC, &[int]);
    let outer = tuple(&mut c, &[inner]);
    let levels: Vec<u32> = [outer, inner, int].iter().map(|ty| c.g.nodes[ty.0 as usize].level).collect();
    assert_eq!(levels, [2, GENERIC, 2]);
    let nodes = c.g.nodes.len();
    let copy = c.duplicate(outer);
    assert_ne!(copy, outer);
    assert_eq!(c.g.nodes.len(), nodes + 3);
    assert!(c.g.nodes[nodes..].iter().all(|node| node.level == GENERIC));
    let after: Vec<u32> = [outer, inner, int].iter().map(|ty| c.g.nodes[ty.0 as usize].level).collect();
    assert_eq!(after, levels);
    assert_eq!(c.g.speculation_depth, 0);
}

/// Witness: `Int: t<k<int>>` against `t<k<a>>` below a constructor
/// whose arguments were already entered (`generate_equations` on,
/// `assume_injective` off), `k` abstract and of another unit. Its
/// argument is not injective: it is unified without equations under a
/// snapshot, and when that fails the graph goes back and both arguments
/// are reified (compiler/ml/ctype.ml:2358-2375).
/// - `k<n0>` against `k<int>`: no equation, a success.
/// - `k<'v>` against `k<int>`: the attempt succeeds and is kept: `'v`
///   is a link to `int`.
/// - `k<('v, (int, int))>` against `k<(int, (int, int, int))>`: the
///   attempt binds `'v` to `int` and then fails at the two tuples of
///   different lengths; the graph goes back, so `'v` is a variable
///   again, and is reified: a link to the first fresh type, not to
///   `int`. (With `generate_equations` off a constructor against
///   anything is reified and never clashes, ctype.ml:2396-2400: an
///   attempt fails on two structures of different shapes.)
/// - two arguments, `k2<'v, ('w, (int, int))>` against `k2<int, (string,
///   (int, int, int))>`: each argument is its own attempt, with its own
///   snapshot taken when the attempt is reached (`List.iter2`,
///   ctype.ml:2364-2375): the first binds `'v` to `int` and is kept, the
///   second fails and goes back to what the first left: `'v` is `int`
///   and `'w` a fresh type.
/// - with the parameter marked injective (`injective_bits`), `k<n0>`
///   against `k<int>` gives `n0 := int`.
///
/// No attempt is left open and, in `Mode::Success`, no speculation.
///
/// Reaches: R3h, R3r.
#[test]
fn an_argument_that_is_not_injective_is_tried_and_then_reified() {
    for mode in [Mode::Success, Mode::Explain] {
        let mut c = pattern_checker(mode);
        let (n0, int) = (constr(&mut c, N0, &[]), constr(&mut c, INT, &[]));
        let (left, right) = (constr(&mut c, K, &[n0]), constr(&mut c, K, &[int]));
        assert!(
            c.unify_pattern(&mut Fresh::default(), 2, true, false, left, right)
                .is_ok()
        );
        assert_pattern_left(&c);
        assert!(c.equations.is_empty());
        assert_eq!(c.g.speculation_depth, 0);

        let (v, int) = (var(&mut c), constr(&mut c, INT, &[]));
        let (left, right) = (constr(&mut c, K, &[v]), constr(&mut c, K, &[int]));
        assert!(
            c.unify_pattern(&mut Fresh::default(), 2, true, false, left, right)
                .is_ok()
        );
        assert_eq!(c.g.repr(v), int);

        let ints = |c: &mut Checker, n: usize| {
            let elements: Vec<Ty> = (0..n).map(|_| constr(c, INT, &[])).collect();
            tuple(c, &elements)
        };
        let (v, int) = (var(&mut c), constr(&mut c, INT, &[]));
        let (two, three) = (ints(&mut c, 2), ints(&mut c, 3));
        let (l, r) = (tuple(&mut c, &[v, two]), tuple(&mut c, &[int, three]));
        let (left, right) = (constr(&mut c, K, &[l]), constr(&mut c, K, &[r]));
        assert!(
            c.unify_pattern(&mut Fresh::default(), 2, true, false, left, right)
                .is_ok()
        );
        assert_pattern_left(&c);
        let node = c.g.repr(v);
        assert_eq!(path(&mut c, node), FRESH);
        assert_eq!(c.g.speculation_depth, 0);

        let (v, w) = (var(&mut c), var(&mut c));
        let (int, string) = (constr(&mut c, INT, &[]), constr(&mut c, STRING, &[]));
        let (two, three) = (ints(&mut c, 2), ints(&mut c, 3));
        let (l, r) = (tuple(&mut c, &[w, two]), tuple(&mut c, &[string, three]));
        let (left, right) = (constr(&mut c, K2, &[v, l]), constr(&mut c, K2, &[int, r]));
        assert!(
            c.unify_pattern(&mut Fresh::default(), 2, true, false, left, right)
                .is_ok()
        );
        assert_pattern_left(&c);
        assert_eq!(c.g.repr(v), int);
        let node = c.g.repr(w);
        assert_eq!(path(&mut c, node), FRESH + 1);
        assert_eq!(c.g.speculation_depth, 0);

        c.types.injective_bits = vec![0; K as usize + 1];
        c.types.injective_bits[K as usize] = 1;
        let (n0, int) = (constr(&mut c, N0, &[]), constr(&mut c, INT, &[]));
        let (left, right) = (constr(&mut c, K, &[n0]), constr(&mut c, K, &[int]));
        assert!(
            c.unify_pattern(&mut Fresh::default(), 2, true, false, left, right)
                .is_ok()
        );
        assert_eq!(c.equations.len(), 1);
    }
}

/// Witness: a constructor whose result is `t<[> #A]>` against a
/// scrutinee `t<[> #A | #B]>` whose row was fixed by an earlier case.
/// Two variants in pattern mode are unified under a snapshot; when that
/// fails the graph goes back, both are reified and, with equations,
/// compared with `mcomp` (compiler/ml/ctype.ml:2402-2411).
/// - a fixed row `[> #A]` (made by `reify`) against an open row with
///   one more tag: `unify_row` refuses to extend the fixed row, `mcomp`
///   accepts (no row is closed): a success, the two rows are two nodes,
///   the open one is a fixed row afterwards (observed on the old
///   checker: decision 62);
/// - two closed rows `[#A]` and `[#B]`: `mcomp` refuses (a present tag
///   the other closed row lacks, ctype.ml:1991-1994): a clash;
/// - the same without `generate_equations`: no `mcomp`, a success.
///
/// Reaches: R3f, R3h, R3r.
#[test]
fn rows_that_clash_are_reified_and_compared() {
    for mode in [Mode::Success, Mode::Explain] {
        let mut c = pattern_checker(mode);
        let (more1, more2) = (var(&mut c), var(&mut c));
        let fixed = variant_at(&mut c, 2, &[("A", Tag::Present(None))], more1, false, NONE);
        c.newtype_level = 2;
        assert!(c.reify(&mut Fresh::default(), fixed).is_ok());
        c.newtype_level = 0;
        assert!(shape(&mut c, fixed).contains("fixed"));
        let open = variant_at(
            &mut c,
            2,
            &[("A", Tag::Present(None)), ("B", Tag::Present(None))],
            more2,
            false,
            NONE,
        );
        assert!(
            c.unify_pattern(&mut Fresh::default(), 2, true, true, fixed, open)
                .is_ok()
        );
        assert_pattern_left(&c);
        assert_eq!((c.g.repr(fixed), c.g.repr(open)), (fixed, open));
        assert!(shape(&mut c, open).contains("fixed"));
        // The row variable is a link to a fixed row without tags over
        // the fresh type (`link_type m (newty2 m.level (Tvariant row))`,
        // ctype.ml:1848-1851), not to the type itself.
        let tail = c.g.repr(more2);
        assert_eq!(shape(&mut c, tail), "[fixed | t]");
        let (_, _, more) = read_row(&mut c, open);
        assert_eq!(path(&mut c, more), FRESH + 1);

        for (generate, clash) in [(true, true), (false, false)] {
            let (nil1, nil2) = (
                extended_at(&mut c, 2, ExtraDescriptor::Nil, &[]),
                extended_at(&mut c, 2, ExtraDescriptor::Nil, &[]),
            );
            let left = variant_at(&mut c, 2, &[("A", Tag::Present(None))], nil1, true, NONE);
            let right = variant_at(&mut c, 2, &[("B", Tag::Present(None))], nil2, true, NONE);
            let result = c.unify_pattern(&mut Fresh::default(), 2, generate, true, left, right);
            assert_eq!(result.is_err(), clash);
            assert_pattern_left(&c);
            assert_eq!((c.g.repr(left), c.g.repr(right)), (left, right));
        }
    }
}

/// Witness: `Int: t<int>` against `t<string>`, `t<M.t>`, `t<d<int>>`:
/// what `mcomp` answers (compiler/ml/ctype.ml:1905-2039), one line an
/// arm. It never links: every node is its own representative
/// afterwards, and its table is empty.
/// - a variable against anything: compatible;
/// - `int` against `string`, both bare identifiers that are not locally
///   abstract (`non_aliasable`): a clash;
/// - `M.t`, abstract and of another unit, against `int`: compatible
///   (`Type_abstract, Type_abstract`);
/// - `M.t` against a tuple: compatible; `int` against a tuple: a clash
///   (`non_aliasable p decl || is_datatype decl`);
/// - a tuple against an arrow: a clash; `(int, M.t)` against `(int,
///   myint)`: compatible, through the expansion of `myint`;
/// - `d<int>` against `d<string>`: compatible while the parameter is
///   not injective, a clash when it is;
/// - `d<int>` against `e<int>`, two data types: what the supplier
///   answers: `Clash`; `Members` with no pair: compatible; `Members`
///   after pushing the pair of `int` and `string`: a clash; with no
///   answer (`Declines`): a clash, and the unit is declined.
///
/// Reaches: R3r.
#[test]
fn mcomp_answers_by_the_declarations() {
    let mut c = pattern_checker(Mode::Success);
    let int = |c: &mut Checker| constr(c, INT, &[]);
    let (v, i, s, t) = (
        var(&mut c),
        int(&mut c),
        constr(&mut c, STRING, &[]),
        constr(&mut c, T, &[]),
    );
    let pair = {
        let (a, b) = (int(&mut c), int(&mut c));
        tuple(&mut c, &[a, b])
    };
    let function = {
        let (a, b) = (int(&mut c), int(&mut c));
        arrow(&mut c, &[a], b)
    };
    let (with_t, with_myint) = {
        let (a, b, m) = (int(&mut c), int(&mut c), constr(&mut c, MYINT, &[]));
        let t = constr(&mut c, T, &[]);
        (tuple(&mut c, &[a, t]), tuple(&mut c, &[b, m]))
    };
    let (d_int, d_string) = {
        let (a, b) = (int(&mut c), constr(&mut c, STRING, &[]));
        (constr(&mut c, D, &[a]), constr(&mut c, D, &[b]))
    };
    let nodes = c.g.nodes.len();
    for (left, right, compatible) in [
        (v, pair, true),
        (i, s, false),
        (t, i, true),
        (t, pair, true),
        (i, pair, false),
        (pair, function, false),
        (with_t, with_myint, true),
        (d_int, d_string, true),
    ] {
        assert_eq!(
            c.mcomp(&mut Fresh::default(), left, right).is_ok(),
            compatible,
            "{left:?} {right:?}"
        );
        assert!(c.compatible.keys.is_empty());
    }
    for node in &c.g.nodes[..nodes] {
        assert_ne!(node.tag(), LINK);
    }
    c.types.injective_bits = vec![0; D as usize + 1];
    c.types.injective_bits[D as usize] = 1;
    assert!(c.mcomp(&mut Fresh::default(), d_int, d_string).is_err());

    let e_int = {
        let a = int(&mut c);
        constr(&mut c, E, &[a])
    };
    assert!(c.mcomp(&mut Fresh::default(), d_int, e_int).is_err());
    let mut outside = Fresh {
        answer: DeclMatch::Members,
        ..Fresh::default()
    };
    assert!(c.mcomp(&mut outside, d_int, e_int).is_ok());
    outside.members = vec![[i, s]];
    assert!(c.mcomp(&mut outside, d_int, e_int).is_err());
    assert_eq!(c.declined, None);
    assert!(c.mcomp(&mut Declines, d_int, e_int).is_err());
    assert_eq!(c.declined, Some(Declined::GadtMatch));
    assert!(c.compatible.keys.is_empty());
}

/// Witness: two types of 10,000 components that `mcomp` compares.
/// Relation between 1,000 and 10,000: two tuples of n elements whose
/// elements are the SAME n-deep chain pairwise (every element of the
/// left is one node, every element of the right another): the table
/// (`Type_pairs.find type_pairs (t1', t2')`, compiler/ml/ctype.ml:
/// 1922-1924) makes the second and every later pair of the chains one
/// lookup, so the steps are linear in n. Without the table every
/// element walks the chain again: n times n pairs, a hundred times the
/// steps for ten times n. The width is n: at a fixed width the relation
/// holds with or without the table.
///
/// Reaches: R3r.
#[test]
fn mcomp_at_ten_thousand() {
    let run = |n: u32| {
        let mut c = pattern_checker(Mode::Success);
        let chain = |c: &mut Checker| {
            let mut ty = constr(c, T, &[]);
            for _ in 0..n {
                let int = constr(c, INT, &[]);
                ty = tuple(c, &[int, ty]);
            }
            ty
        };
        let (a, b) = (chain(&mut c), chain(&mut c));
        let (left, right) = (
            tuple(&mut c, &vec![a; n as usize]),
            tuple(&mut c, &vec![b; n as usize]),
        );
        let mut result = Err(super::unify::Clash);
        let count = steps::scope(|| result = c.mcomp(&mut Fresh::default(), left, right));
        assert!(result.is_ok());
        assert!(c.compatible.keys.is_empty() && c.frames.is_empty());
        count
    };
    let (small, large) = (run(1_000), run(10_000));
    assert!(large <= 11 * small, "mcomp: {small} {large}");
}

/// Witness: a pattern over n arguments that are not injective, each of
/// which fails and falls back: a tuple of n `k<(int, int)>` against a
/// tuple of n `k<(int, int, int)>` with `generate_equations` on and
/// `assume_injective` off. Each argument is one attempt
/// (compiler/ml/ctype.ml:2364-2375): started when it is reached, failed
/// at the two tuples of different lengths, taken back and reified. A
/// clash is recovered by the LAST record of `Checker::tries` alone: one
/// step a record, whatever lies below it in `frames` (here the n - 1
/// pairs still to come). Relation between 1,000 and 10,000: linear; a
/// `recover` that looks for its frame from the base of the unification
/// reads n frames a clash and takes a hundred times the steps.
///
/// Reaches: R3h, R3r.
#[test]
fn recovering_ten_thousand_attempts_is_linear() {
    let run = |n: u32| {
        let mut c = pattern_checker(Mode::Success);
        let side = |c: &mut Checker, width: usize| {
            let elements: Vec<Ty> = (0..n)
                .map(|_| {
                    let ints: Vec<Ty> = (0..width).map(|_| constr(c, INT, &[])).collect();
                    let argument = tuple(c, &ints);
                    constr(c, K, &[argument])
                })
                .collect();
            tuple(c, &elements)
        };
        let (left, right) = (side(&mut c, 2), side(&mut c, 3));
        let mut result = Err(super::unify::Clash);
        let count = steps::scope(|| {
            result = c.unify_pattern(&mut Fresh::default(), 2, true, false, left, right)
        });
        assert!(result.is_ok());
        assert_pattern_left(&c);
        assert_eq!(c.g.speculation_depth, 0);
        count
    };
    let (small, large) = (run(1_000), run(10_000));
    assert!(large <= 11 * small, "recover: {small} {large}");
}

/// `mcomp` on two wide types, as relations between 1,000 and 10,000
/// (owed by the review of R3r: `mcomp_fields` and `mcomp_row` loop over
/// fields and tags, compiler/ml/ctype.ml:1971-2009, and no step test
/// drove them wide). Witnesses: two closed objects of n fields and two
/// closed rows of n present tags; the type of every field or tag of the
/// left is ONE n-deep chain and of the right ANOTHER, so each of the n
/// pairs the loop gives is the same pair of chains. With the table of
/// pairs (`Type_pairs.find type_pairs (t1', t2')`, ctype.ml:1922-1924)
/// the chains are compared once and the steps are linear in n: one a
/// field flattened, one a merge step, one a common tag, one a pair
/// popped. Seen to fail with the table's test taken out (every pair
/// walks the chains again; objects 4,007,006 against 400,070,006 steps,
/// the rows 4,005,003 against 400,050,003).
///
/// Reaches: R3r.
#[test]
fn mcomp_on_ten_thousand_fields_and_tags_is_linear() {
    let run = |n: u32, rows: bool| {
        let mut c = pattern_checker(Mode::Success);
        let chain = |c: &mut Checker| {
            let mut ty = constr(c, T, &[]);
            for _ in 0..n {
                let int = constr(c, INT, &[]);
                ty = tuple(c, &[int, ty]);
            }
            ty
        };
        let labels: Vec<String> = (0..n).map(|k| format!("f{k:05}")).collect();
        let side = |c: &mut Checker, ty: Ty| {
            if rows {
                let tags: Vec<(&str, Tag)> = labels.iter().map(|label| (label.as_str(), Tag::Present(Some(ty)))).collect();
                let more = nil_at(c, 1);
                variant_at(c, 1, &tags, more, true, NONE)
            } else {
                let fields: Vec<(&str, bool, Ty)> = labels.iter().map(|label| (label.as_str(), false, ty)).collect();
                let rest = nil_at(c, 1);
                obj(c, &fields, rest).0
            }
        };
        let (a, b) = (chain(&mut c), chain(&mut c));
        let (left, right) = (side(&mut c, a), side(&mut c, b));
        let mut result = Err(super::unify::Clash);
        let count = steps::scope(|| result = c.mcomp(&mut Fresh::default(), left, right));
        assert!(result.is_ok());
        assert!(c.compatible.keys.is_empty() && c.frames.is_empty());
        assert!(count >= u64::from(n), "{count}");
        count
    };
    for rows in [false, true] {
        let (small, large) = (run(1_000, rows), run(10_000, rows));
        assert!(large <= 11 * small, "mcomp, rows {rows}: {small} {large}");
    }
}

/// Attempts nested n deep, each with a failure of its own (owed by the
/// review of R3r: `recovering_ten_thousand_attempts_is_linear` runs its
/// attempts one after the other). The attempt of an argument cannot be
/// nested in another (inside one `generate_equations` is off and the
/// arguments go to `unify_list`, compiler/ml/ctype.ml:2349-2350); the
/// attempt of two variants can (ctype.ml:2402-2411, taken in pattern
/// mode whatever the flags):
///
/// ```text
/// | Tvariant row1, Tvariant row2 -> (
///   if !(umode ()) = Expression then unify_row env row1 row2
///   else
///     let snap = snapshot () in
///     try unify_row env row1 row2
///     with Unify _ ->
///       backtrack snap;
///       reify env t1';
///       reify env t2';
///       if !(generate_equations ()) then mcomp !env t1' t2')
/// ```
///
/// Witness: `t(0) = int`, `t(i + 1) = [#A(([#B], t(i)))]` on the left
/// and the same with `[#C]` on the right, every row closed, with
/// `generate_equations` off. The attempt of the two rows at depth i
/// stays open while the pair of the arguments of `#A` is unified; in it
/// `[#B]` against `[#C]` is an attempt of its own that fails (a closed
/// row lacks the other's tag) inside i + 1 open attempts and is
/// recovered by the LAST record alone; then the walk goes one row
/// deeper. At the end the n outer attempts are kept. Relation between
/// 1,000 and 10,000: linear. Seen to fail with a `recover` that reads
/// every open record (one step a record: 520,501 against 50,205,001 steps).
///
/// Reaches: R3h, R3r.
#[test]
fn recovering_inside_ten_thousand_nested_attempts_is_linear() {
    let run = |n: u32| {
        let mut c = pattern_checker(Mode::Success);
        let side = |c: &mut Checker, tag: &str| {
            let mut ty = constr(c, INT, &[]);
            for _ in 0..n {
                let nil = nil_at(c, 1);
                let leaf = variant_at(c, 1, &[(tag, Tag::Present(None))], nil, true, NONE);
                let pair = tuple(c, &[leaf, ty]);
                let nil = nil_at(c, 1);
                ty = variant_at(c, 1, &[("A", Tag::Present(Some(pair)))], nil, true, NONE);
            }
            ty
        };
        let (left, right) = (side(&mut c, "B"), side(&mut c, "C"));
        let (mut result, mut deepest) = (Err(super::unify::Clash), 0);
        let count = steps::scope(|| {
            result = c.unify_pattern(&mut Fresh::default(), 2, false, false, left, right)
        });
        assert!(result.is_ok());
        assert_pattern_left(&c);
        assert_eq!(c.g.speculation_depth, 0);
        assert!(c.tries.is_empty());
        deepest += c.tries.capacity();
        // The records were nested: the pool grew to the depth.
        assert!(deepest > n as usize, "{deepest}");
        count
    };
    let (small, large) = (run(1_000), run(10_000));
    assert!(large <= 11 * small, "nested recover: {small} {large}");
}

/// Decision 60 in pattern mode. Witness: `[> #A] as P<y>` (the LEFT
/// node, its own last row) against `[> #B]` in pattern mode, `y` in no
/// field. Pattern mode links neither variant node (`Pattern ->
/// add_type_equality t1' t2'`, compiler/ml/ctype.ml:2327-2332), so the
/// home of row 1 is the left node itself, still a variant node whose
/// `more` is linked to a variant node by `set_more` (`link_type rm ty`,
/// ctype.ml:2615): the arguments of its name are children no longer
/// (`iter_row`, compiler/ml/btype.ml:229-241):
///
/// ```text
/// match (repr row.row_more).desc with
/// | Tvariant row -> iter_row f row
/// | Tvar _ | Tunivar _ | Tsubst _ | Tconstr _ | Tnil ->
///   Misc.may (fun (_, l) -> List.iter f l) row.row_name
/// ```
///
/// A lowering of the left row to level 1 leaves `y` at 2, and
/// `deep_occur` of `y` in it is false. In expression mode the same pair
/// links the left node to the right one and the right row, which gained
/// `#A`, is what a walk reaches: `y` is not reached either.
///
/// Reaches: R3f, R3h, R3r.
#[test]
fn a_named_row_on_the_left_loses_its_arguments_in_pattern_mode() {
    for mode in [Mode::Success, Mode::Explain] {
        for pattern in [true, false] {
            let mut c = pattern_checker(mode);
            let y = var(&mut c);
            let named = named_row(&mut c, 2, "A", Some(y));
            let other = named_row(&mut c, 2, "B", None);
            let result = if pattern {
                c.unify_pattern(&mut Fresh::default(), 2, true, true, named, other)
            } else {
                c.unify(&mut Fresh::default(), named, other)
            };
            assert!(result.is_ok());
            assert_eq!(c.g.repr(named) == named, pattern);
            // In pattern mode the left node is read: its own tag, then
            // the one it gained; in expression mode the right node.
            let expected = if pattern { "[A B | ']" } else { "[B A | ']" };
            assert_eq!(shape(&mut c, named), expected);
            assert!(!c.deep_occur(y, named), "{pattern}");
            c.lower(named, 1).unwrap();
            let root = c.g.repr(named);
            assert_eq!(
                (c.g.nodes[root.0 as usize].level, c.g.nodes[y.0 as usize].level),
                (1, 2),
                "{pattern}"
            );
        }
    }
}

// ---------------------------------------------------------------------------
// The fixed-row rule of a copy (R3h; CHECKER_REWRITE 8.6, decision 47)
// ---------------------------------------------------------------------------

/// [`variant_at`] whose row is fixed (`row_fixed`), as `reify` leaves the
/// row it fixes: its `Reither` fields keep their `m`.
fn fixed_variant_at(c: &mut Checker, level: u32, tags: &[(&str, Tag)], more: Ty, closed: bool) -> Ty {
    let ty = variant_at(c, level, tags, more, closed, NONE);
    let ExtraDescriptor::Variant(row) = c.extras.descriptors[c.g.nodes[ty.0 as usize].a as usize] else {
        unreachable!("a variant node");
    };
    c.extras.variants[row as usize].fixed = true;
    ty
}

/// The unresolved reference of each field of `ty`, in order (`NONE` for
/// an unopened node).
fn references(c: &mut Checker, ty: Ty) -> Vec<Ty> {
    read_row(c, ty).0.iter().map(|(_, field)| field.end).collect()
}

/// The hand-built row of decision 47 (`old_checker_matches_the_fields_
/// of_a_fixed_row_it_copies`): `[closed fixed #A?('x) #B?c | more]`
/// with both fields unmatched, copied. `copy_row` with `fixed = true`
/// (`Ctype.copy`, compiler/ml/ctype.ml:868):
///
/// ```text
/// | Reither (c, tl, m, e) ->
///   let e = if keep then e else ref None in
///   let m = if row.row_fixed then fixed else m in
/// ...
/// row_fixed = row.row_fixed && fixed;
/// ```
///
/// (compiler/ml/btype.ml:372-377, 389). The copy's fields read matched,
/// `?m` and `?cm`, and the copy stays fixed; the source's keep `?` and
/// `?c`. With a generic row variable the copy has references of its own
/// (`ref None`); with one that is not generic it shares the source's
/// (`keep`, ctype.ml:813), as the old checker prints them (`^0`, `^1`
/// on both sides).
///
/// Reaches: R3h.
#[test]
fn a_copy_of_a_fixed_row_matches_its_fields() {
    for generic in [true, false] {
        let mut c = checker(Mode::Success);
        let more = if generic { var_at(&mut c, GENERIC) } else { var(&mut c) };
        let x = var_at(&mut c, GENERIC);
        let tags = [("A", Tag::Either(false, Some(x), false)), ("B", Tag::Either(true, None, false))];
        let source = fixed_variant_at(&mut c, GENERIC, &tags, more, true);
        let copy = c.copy(source);
        assert_eq!(shape(&mut c, source), "[closed fixed A?1 B?c0 | ']", "{generic}");
        assert_eq!(shape(&mut c, copy), "[closed fixed A?m1 B?cm0 | ']", "{generic}");
        let (own, theirs) = (references(&mut c, copy), references(&mut c, source));
        assert!(own.iter().all(|end| end.0 != NONE), "{generic}");
        if generic {
            assert_eq!(theirs, [Ty(NONE), Ty(NONE)]);
            assert_ne!(own[0], own[1]);
        } else {
            assert_eq!(own, theirs);
        }
        // The copy's type is its own, below the matched node.
        let (fields, _, _) = read_row(&mut c, copy);
        assert_ne!(fields[0].1.first, x);
    }
}

/// A row that is not fixed by its flag and whose `more` is a constructor
/// is copied as a fixed one (PR#6163, compiler/ml/ctype.ml:826-830):
///
/// ```text
/// | {desc = Tconstr _} when not row.row_fixed ->
///   {row with row_fixed = true}
/// ```
///
/// so `copy_row` matches its `Reither` fields too: `[#A?('x) #B?c | t]`
/// copies to `[#A?m('x) #B?cm | t]`, the source keeps its fields, with a
/// generic constructor (copied) and with one that is not (shared, `keep`).
///
/// Reaches: R3h.
#[test]
fn a_copy_of_a_row_over_a_constructor_matches_its_fields() {
    for generic in [true, false] {
        let mut c = checker(Mode::Success);
        let level = if generic { GENERIC } else { c.g.level };
        let more = constr_at(&mut c, level, T, &[]);
        let x = var_at(&mut c, GENERIC);
        let tags = [("A", Tag::Either(false, Some(x), false)), ("B", Tag::Either(true, None, false))];
        let source = variant_at(&mut c, GENERIC, &tags, more, false, NONE);
        let copy = c.copy(source);
        assert_eq!(shape(&mut c, source), "[A?1 B?c0 | t]", "{generic}");
        assert_eq!(shape(&mut c, copy), "[A?m1 B?cm0 | t]", "{generic}");
        let (own, theirs) = (references(&mut c, copy), references(&mut c, source));
        if generic {
            assert_eq!(theirs, [Ty(NONE), Ty(NONE)]);
        } else {
            assert_eq!(own, theirs);
        }
    }
}

/// A copy of a fixed row of n `Reither` fields, none matched: one step a
/// field read by `match_unmatched`, besides the copy's own steps. Linear
/// between 1,000 and 10,000, for a generic row variable (the copy opened
/// onto references of its own) and for one that is not (the source
/// opened, the copy sharing its references); every field of the copy
/// reads matched.
///
/// Reaches: R3h.
#[test]
fn matching_the_fields_of_a_fixed_copy_at_ten_thousand_is_linear() {
    let run = |n: u32, generic: bool| {
        let mut c = checker(Mode::Success);
        let more = if generic { var_at(&mut c, GENERIC) } else { var(&mut c) };
        let x = var_at(&mut c, GENERIC);
        let labels: Vec<String> = (0..n).map(|at| format!("t{at:05}")).collect();
        let tags: Vec<(&str, Tag)> =
            labels.iter().map(|label| (label.as_str(), Tag::Either(false, Some(x), false))).collect();
        let source = fixed_variant_at(&mut c, GENERIC, &tags, more, false);
        let mut copy = source;
        let count = steps::scope(|| copy = c.copy(source));
        let (fields, _, _) = read_row(&mut c, copy);
        assert_eq!(fields.len(), n as usize);
        assert!(
            fields
                .iter()
                .all(|(_, field)| matches!(field.kind, RowFieldKind::Either { matched: true, .. }))
        );
        count
    };
    for generic in [true, false] {
        let (small, large) = (run(1_000, generic), run(10_000, generic));
        assert!(large <= 11 * small, "{generic}: {small} {large}");
    }
}

/// `occur_rec` keeps its set per path (compiler/ml/ctype.ml:1389-1402):
///
/// ```text
/// | Tconstr (p, _tl, _abbrev) -> (
///   if allow_recursive && is_contractive env p then ()
///   else
///     try
///       if Type_set.mem ty visited then raise Occur;
///       let visited = Type_set.add ty visited in
///       iter_type_expr (occur_rec env allow_recursive visited ty0) ty
///     with Occur -> (
///       try
///         let ty' = try_expand_head try_expand_once env ty in
///         (* This call used to be inlined, but there seems no reason for it.
///            Message was referring to change in rev. 1.58 of the CVS repo. *)
///         occur_rec env allow_recursive visited ty0 ty'
///       with Cannot_expand -> raise Occur))
/// ```
///
/// Witness (hand-built; a binding through a constructor whose expansion
/// drops its argument makes such a cycle, and no source program was
/// tried): `e<'x> = int`, `k` and `k2` abstract and not contractive, `c
/// = k<e<x>>`, `x = k2<c, ('u, int)>`, and `'u` against `r = k2<c, x>`.
/// By the lines above: below `r`, `c` enters `e<x>`, which enters `x`,
/// whose first argument `c` is on the way: `Occur`; `c` does not
/// expand, so `x` raises, `x` does not expand, so `e<x>` raises and is
/// expanded to `int`: free, and `c` is free. Then the second argument
/// of `r`, `x`, which is NOT on the way now: its first argument `c`
/// enters `e<x>`, where `x` is on the way: `Occur`, `x` does not
/// expand, `e<x>` expands to `int`: `c` is free; the tuple is not
/// entered: `x` is free, and `'u` is bound to `r`. A walk that
/// remembered "`x` holds it" from the first path (where it was decided
/// with `c` on the way) clashes.
///
/// Reaches: R3h.
#[test]
fn the_occurrence_test_of_pattern_mode_keeps_its_set_per_path() {
    let mut c = pattern_checker(Mode::Success);
    let level = std::mem::replace(&mut c.g.level, GENERIC);
    let parameter = var(&mut c);
    let body = constr(&mut c, INT, &[]);
    c.g.level = level;
    abbreviation(&mut c, E, &[parameter], body);
    let u = var_at(&mut c, 1);
    let int = constr(&mut c, INT, &[]);
    let pair = tuple(&mut c, &[u, int]);
    let hole = var(&mut c);
    let dropped = constr(&mut c, E, &[hole]);
    let cycle = constr(&mut c, K, &[dropped]);
    let x = constr(&mut c, K2, &[cycle, pair]);
    c.g.link(hole, x);
    let r = constr(&mut c, K2, &[cycle, x]);
    assert!(
        c.unify_pattern(&mut Fresh::default(), 2, true, true, u, r)
            .is_ok()
    );
    assert_pattern_left(&c);
    assert_eq!(c.g.repr(u), c.g.repr(r));
}

/// The same in expression mode, for the two answers that depend on the
/// path (R5a-3). A constructor met again is expanded, which is asked only
/// while a recursive group is open.
///
/// `x = k2<k<e<x>>, int>` and `r = k2<k<e<x>>, x>`, with `e<_> = int`: as
/// above, below `k<e<x>>` the node `x` is left while `k` is on the way and
/// was met, and answers "holds"; from `r` it is free. `t = (e<t>, int)` and
/// `q = k2<e<t>, t>`: below `e<t>` the tuple meets `e<t>` again, which
/// expands to `int`, so the tuple is free from everywhere; a walk that
/// takes "met again" for "holds" without expanding clashes at `q`.
#[test]
fn the_occurrence_test_keeps_its_set_per_path() {
    for mode in [Mode::Success, Mode::Explain] {
        for tuples in [false, true] {
            let mut c = checker(mode);
            let u = var(&mut c);
            let int = constr(&mut c, INT, &[]);
            let hole = var(&mut c);
            let dropped = constr(&mut c, PHANTOM, &[hole]);
            let (cycle, x) = if tuples {
                (dropped, tuple(&mut c, &[dropped, int]))
            } else {
                let cycle = constr(&mut c, BOX, &[dropped]);
                (cycle, constr(&mut c, K2, &[cycle, int]))
            };
            c.g.link(hole, x);
            let r = constr(&mut c, K2, &[cycle, x]);
            c.types.open_group = true;
            assert!(c.occur(u, r).is_ok(), "{mode:?} {tuples}");
            assert!(c.unify(&mut NoOutside, u, r).is_ok(), "{mode:?} {tuples}");
            assert_eq!(c.g.repr(u), c.g.repr(r));
        }
    }
}

/// Outside a recursive group the occurrence test is one walk, whatever it
/// meets twice: `t(0) = int`, `t(i + 1) = k2<t(i), t(i)>`, where every node
/// is shared: the probe's budget, then one step a node. Inside one the same
/// walk is followed by the one that knows its path, which remembers every
/// node, so 2 steps a node and one for each second meeting.
///
/// Wrong body seen to fail here: a walk that asks for the second one
/// without looking at `TypeTable::open_group`.
#[test]
fn shared_types_are_walked_once_outside_a_group() {
    let steps_at = |n: u32, open: bool| {
        let mut c = checker(Mode::Explain);
        let u = var(&mut c);
        let mut ty = constr(&mut c, INT, &[]);
        for _ in 0..n {
            ty = constr(&mut c, K2, &[ty, ty]);
        }
        c.types.open_group = open;
        steps::scope(|| c.occur(u, ty).unwrap())
    };
    for n in [1_000, 10_000] {
        let probe = 257;
        assert_eq!(steps_at(n, false), probe + u64::from(n) + 1);
        let twice = steps_at(n, true);
        assert_eq!(twice, probe + 2 * (u64::from(n) + 1) + u64::from(n));
    }
}

/// The occurrence test of a variable in pattern mode over a type nested
/// n deep that holds it: `t(0) = ('v, int)`, `t(i + 1) = k2<t(i),
/// t(i)>` for the abstract `k2` (not contractive), n + 1 nodes and 2^n
/// paths. The binding walk finds `'v`, so `occur_pattern` runs
/// (compiler/ml/ctype.ml:1384-1408, `allow_recursive`): it enters each
/// `k2` node once, decides it free once its arguments are (a tuple is
/// not entered), and the variable is bound to the type that holds it.
/// Steps of the whole unification linear between 1,000 and 10,000; at a
/// depth of 100,000 on a 2 MB stack.
///
/// Reaches: R3h.
#[test]
fn the_occurrence_test_of_pattern_mode_at_ten_thousand_is_linear() {
    fn run(n: u32) -> u64 {
        let mut c = pattern_checker(Mode::Success);
        let v = var_at(&mut c, 1);
        let int = constr(&mut c, INT, &[]);
        let mut ty = tuple(&mut c, &[v, int]);
        for _ in 0..n {
            ty = constr(&mut c, K2, &[ty, ty]);
        }
        let mut result = Err(super::unify::Clash);
        let count =
            steps::scope(|| result = c.unify_pattern(&mut Fresh::default(), 2, true, true, v, ty));
        assert!(result.is_ok());
        assert_pattern_left(&c);
        assert_eq!(c.g.repr(v), c.g.repr(ty));
        count
    }
    let (small, large) = (run(1_000), run(10_000));
    assert!(large <= 11 * small, "{small} {large}");
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| run(100_000))
        .unwrap()
        .join()
        .unwrap();
}

// ---------------------------------------------------------------------------
// `instance_poly` and `instance_label` (R3q; CHECKER_REWRITE 8.10)
// ---------------------------------------------------------------------------

/// [`pattern_checker`] with the current level 3: the sources of the R3q
/// tests are built at level 1 or generic, so a copy is told by its level.
pub(super) fn poly_checker() -> Checker {
    let mut c = pattern_checker(Mode::Success);
    c.g.level = 3;
    c
}

/// The representative of slot `index` of the node `ty` resolves to (for
/// a constructor, of its argument `index`).
pub(super) fn slot_of(c: &mut Checker, ty: Ty, index: u32) -> Ty {
    let ty = c.g.repr(ty);
    let node = c.g.nodes[ty.0 as usize];
    let memo = u32::from(node.tag() == CONSTR);
    let slot = c.g.lists[(node.b + memo + index) as usize];
    c.g.repr(slot)
}

/// The tag, the arity and the level of the node `ty` resolves to.
fn head_of(c: &mut Checker, ty: Ty) -> (u32, u32, u32) {
    let ty = c.g.repr(ty);
    let node = c.g.nodes[ty.0 as usize];
    (node.tag(), node.arity(), node.level)
}

/// What every call of `instance_poly` leaves: no frame, no node on the
/// way, no pair of a bound variable.
pub(super) fn assert_poly_left(c: &Checker) {
    assert!(c.frames.is_empty());
    assert!(c.extras.poly.slots.iter().all(|slot| slot.copy.0 == NONE));
    let poly = &c.extras.poly;
    assert!(poly.entered.is_empty() && poly.asked == 0 && poly.free_trail.is_empty());
    assert!(poly.free_at.iter().all(|&place| place == 0));
}

/// `copy_sep` copies a node below which a universal variable is free
/// whatever its level, and leaves the rest to `copy`
/// (compiler/ml/ctype.ml:1033-1041):
///
/// ```text
/// let rec copy_sep fixed free bound visited ty =
///   let ty = repr ty in
///   let univars = free ty in
///   if Type_set.is_empty univars then (
///     if ty.level <> generic_level then ty
///     else
///       let t = newvar () in
///       delayed_copy () := lazy (t.desc <- Tlink (copy ty)) :: !(delayed_copy ());
///       t)
/// ```
///
/// Witness: `'u. ('u, (int), (int), box<'u>)` with the body, the first
/// `(int)` and `box<'u>` at level 1 and the second `(int)` generic. The
/// instance at level 3: a new tuple; its first element the new variable;
/// the second the SAME node `(int)` (not generic, no universal variable);
/// the third a new `(int)` at level 3 (generic: the delayed copy); the
/// fourth a new `box` of the new variable at level 3 (not generic, but it
/// holds `'u`). The scheme is as it was.
///
/// Reaches: R3q. Bodies and arms: `instance_poly`; `mark_holders`, the
/// class of the bound variables; the three arms of `sep_child` without a
/// node on the way; `sep_fill` for a tuple and a constructor;
/// `poly_session` with one delayed copy.
#[test]
fn a_node_that_holds_a_universal_variable_is_copied_whatever_its_level() {
    let mut c = poly_checker();
    let u = univar_at(&mut c, 1);
    let int = constr_at(&mut c, 1, INT, &[]);
    let kept = tuple_at(&mut c, 1, &[int]);
    let generic_int = constr_at(&mut c, GENERIC, INT, &[]);
    let generic = tuple_at(&mut c, GENERIC, &[generic_int]);
    let holder = constr_at(&mut c, 1, BOX, &[u]);
    let body = tuple_at(&mut c, 1, &[u, kept, generic, holder]);
    let poly = poly_of(&mut c, 1, body, &[u]);
    let before = c.g.nodes.clone();
    let mut vars = Vec::new();
    let instance = c.instance_poly(false, false, poly, &mut vars);
    assert_eq!(vars.len(), 1);
    let v = vars[0];
    let node = c.g.nodes[v.0 as usize];
    assert_eq!((node.tag(), node.level, node.a), (VAR, 3, NONE));
    assert_ne!(c.g.repr(instance), body);
    assert_eq!(head_of(&mut c, instance), (TUPLE, 4, 3));
    assert_eq!(slot_of(&mut c, instance, 0), v);
    assert_eq!(slot_of(&mut c, instance, 1), kept);
    let third = slot_of(&mut c, instance, 2);
    assert_ne!(third, generic);
    assert_eq!(head_of(&mut c, third), (TUPLE, 1, 3));
    let third_int = slot_of(&mut c, third, 0);
    assert_ne!(third_int, generic_int);
    assert_eq!(head_of(&mut c, third_int), (CONSTR, 0, 3));
    let fourth = slot_of(&mut c, instance, 3);
    assert_ne!(fourth, holder);
    assert_eq!(head_of(&mut c, fourth), (CONSTR, 1, 3));
    assert_eq!(c.g.nodes[fourth.0 as usize].a, BOX);
    assert_eq!(c.g.lists[c.g.nodes[fourth.0 as usize].b as usize].0, NONE, "a new memo slot");
    assert_eq!(slot_of(&mut c, fourth, 0), v);
    assert_eq!(&c.g.nodes[..before.len()], &before[..]);
    assert_poly_left(&c);
}

/// `copy_sep` does not share: its `visited` is an argument, so what one
/// child adds its sibling does not see (compiler/ml/ctype.ml:1043-1058),
/// while the nodes without a universal variable are copied by `copy` in
/// one session and keep their sharing (1039-1041, 1093):
///
/// ```text
///   else
///     try
///       let t, bound_t = List.assq ty visited in
///       let dl = if is_Tunivar ty then [] else diff_list bound bound_t in
///       if dl <> [] && conflicts univars dl then raise Not_found;
///       t
///     with Not_found ->
///       let t = newvar () in
///       (* Stub *)
///       let visited =
///         match ty.desc with
///         | Tarrow _ | Ttuple _ | Tvariant _ | Tconstr _ | Tobject _ | Tpackage _
///           ->
///           (ty, (t, bound)) :: visited
///         | _ -> visited
///       in
///       let copy_rec = copy_sep fixed free bound visited in
/// ```
///
/// Witness: `'a. (h, h, g, g)`, all generic, with `h = box<'a>` ONE node
/// and `g = box<int>` ONE node. The instance has two different `box`
/// nodes of the new variable, and one `box<int>` node in both places.
/// With `keep_names` the new variable has the name of the universal
/// variable (`Tunivar name -> if keep_names then newty (Tvar name) else
/// newvar ()`, 1085-1086); without, none.
///
/// Reaches: R3q. Bodies and arms: `sep_child`, a holder met twice off
/// the way (two stubs) and a generic node met twice (two stubs, one
/// copy); `poly_session` with two delayed copies of one source; the name
/// in `instance_poly`.
#[test]
fn two_places_of_a_holder_are_two_copies_and_of_a_generic_node_one() {
    for keep_names in [false, true] {
        let mut c = poly_checker();
        let name = name_index(&mut c, "a");
        let u = univar_at(&mut c, GENERIC);
        c.extras.descriptors[c.g.nodes[u.0 as usize].a as usize] = ExtraDescriptor::Univar(name);
        let holder = constr_at(&mut c, GENERIC, BOX, &[u]);
        let int = constr_at(&mut c, GENERIC, INT, &[]);
        let generic = constr_at(&mut c, GENERIC, BOX, &[int]);
        let body = tuple_at(&mut c, GENERIC, &[holder, holder, generic, generic]);
        let poly = poly_of(&mut c, GENERIC, body, &[u]);
        let mut vars = Vec::new();
        let instance = c.instance_poly(false, keep_names, poly, &mut vars);
        assert_eq!(c.g.nodes[vars[0].0 as usize].a, if keep_names { name } else { NONE });
        let slots: Vec<Ty> = (0..4).map(|index| slot_of(&mut c, instance, index)).collect();
        assert_ne!(slots[0], slots[1], "a holder is copied once a place");
        for copy in [slots[0], slots[1]] {
            assert_ne!(copy, holder);
            assert_eq!(head_of(&mut c, copy), (CONSTR, 1, 3));
            assert_eq!(slot_of(&mut c, copy, 0), vars[0]);
        }
        assert_eq!(slots[2], slots[3], "a generic node without a universal variable is copied once");
        assert_ne!(slots[2], generic);
        assert_eq!(head_of(&mut c, slots[2]), (CONSTR, 1, 3));
        assert_poly_left(&c);
    }
}

/// A node on the way is its own copy when it is met again (`List.assq ty
/// visited`, compiler/ml/ctype.ml:1044, pasted in the test above).
/// Witness: `'a. n` with `n = ('a, n)`, a tuple of level 1 that is its
/// own second element. The instance is ONE new tuple whose first element
/// is the new variable and whose second is itself.
///
/// Reaches: R3q. Bodies and arms: `sep_fill`, the frame that puts a node
/// on the way; `sep_child`, a node on the way with no binder entered
/// since; `copy_sep`, the `Linked` frame.
#[test]
fn a_type_that_reaches_itself_is_copied_once() {
    let mut c = poly_checker();
    let u = univar_at(&mut c, 1);
    let hole = var_at(&mut c, 1);
    let n = tuple_at(&mut c, 1, &[u, hole]);
    c.g.link(hole, n);
    let poly = poly_of(&mut c, 1, n, &[u]);
    let mut vars = Vec::new();
    let instance = c.instance_poly(false, false, poly, &mut vars);
    let instance = c.g.repr(instance);
    assert_ne!(instance, n);
    assert_eq!(head_of(&mut c, instance), (TUPLE, 2, 3));
    assert_eq!(slot_of(&mut c, instance, 0), vars[0]);
    assert_eq!(slot_of(&mut c, instance, 1), instance);
    assert_poly_left(&c);
}

/// A polymorphic type inside the body (compiler/ml/ctype.ml:1070-1077)
/// gets new universal variables, and whether a universal variable is
/// FREE below a node stops at its binder (`compute_univars`, ctype.ml:
/// 696-699):
///
/// ```text
/// | Tpoly (t1, tl) ->
///   let tl = List.map repr tl in
///   let tl' = List.map (fun t -> newty t.desc) tl in
///   let bound = tl @ bound in
///   let visited =
///     List.map2 (fun ty t -> (ty, (t, bound))) tl tl' @ visited
///   in
///   Tpoly (copy_sep fixed free bound visited t1, tl')
/// ...
///   let rec add_univar univ inv =
///     match inv.inv_type.desc with
///     | Tpoly (_ty, tl) when List.memq univ (List.map repr tl) -> ()
/// ```
///
/// Witness: `'a. ('a, p, q, q, r)`, the tuple at level 1, with
/// - `p = 'b. ('a, 'b) => 'b` at level 1: `'a` is free in it, so it is
///   copied: a new polymorphic type whose bound variable is a NEW
///   universal variable at level 3, the parameters the new variable of
///   `'a` and that universal variable, the result that universal
///   variable;
/// - `q = 'c. 'c => 'c`, generic: no variable is free in it (its own is
///   bound), so `copy` copies it in the session, once for its two
///   places, with a new universal variable;
/// - `r = 'd. 'd => 'd` at level 1: not generic and nothing free: the
///   SAME node.
///
/// Reaches: R3q. Bodies and arms: `mark_holders`, the class of a binder
/// below the body and the stop at the binder; `sep_fill`, the arm of a
/// polymorphic type and of an arrow; `copy_sep`, the `LeavePoly` frame
/// and the `Linked` frame of a bound variable.
#[test]
fn a_polymorphic_type_inside_gets_new_universal_variables() {
    let mut c = poly_checker();
    let a = univar_at(&mut c, 1);
    let b = univar_at(&mut c, 1);
    let p_body = arrow_at(&mut c, 1, &[a, b], b);
    let p = poly_of(&mut c, 1, p_body, &[b]);
    let generic = univar_at(&mut c, GENERIC);
    let q_body = arrow_at(&mut c, GENERIC, &[generic], generic);
    let q = poly_of(&mut c, GENERIC, q_body, &[generic]);
    let d = univar_at(&mut c, 1);
    let r_body = arrow_at(&mut c, 1, &[d], d);
    let r = poly_of(&mut c, 1, r_body, &[d]);
    let body = tuple_at(&mut c, 1, &[a, p, q, q, r]);
    let poly = poly_of(&mut c, 1, body, &[a]);
    let mut vars = Vec::new();
    let instance = c.instance_poly(false, false, poly, &mut vars);
    let v = vars[0];
    assert_eq!(slot_of(&mut c, instance, 0), v);
    // `p`: a new polymorphic type with a new universal variable.
    let p_copy = slot_of(&mut c, instance, 1);
    assert_ne!(p_copy, p);
    assert_eq!(head_of(&mut c, p_copy), (TUPLE, 2, 3));
    let b_copy = slot_of(&mut c, p_copy, 1);
    assert_ne!(b_copy, b);
    assert!(c.is_univar(b_copy));
    assert_eq!(c.g.nodes[b_copy.0 as usize].level, 3);
    let arrow = slot_of(&mut c, p_copy, 0);
    let arrow_node = c.g.nodes[arrow.0 as usize];
    assert_eq!((arrow_node.tag(), arrow_node.arity(), arrow_node.level), (ARROW, 2, 3));
    let params: Vec<Ty> = (0..2).map(|index| c.g.params[(arrow_node.b + index) as usize].ty).collect();
    assert_eq!((c.g.repr(params[0]), c.g.repr(params[1])), (v, b_copy));
    assert_eq!(c.g.repr(Ty(arrow_node.a)), b_copy);
    // `q`: one copy for its two places, its variable new.
    let (q1, q2) = (slot_of(&mut c, instance, 2), slot_of(&mut c, instance, 3));
    assert_eq!(q1, q2);
    assert_ne!(q1, q);
    let q_var = slot_of(&mut c, q1, 1);
    assert_ne!(q_var, generic);
    assert!(c.is_univar(q_var));
    // `r`: the same node.
    assert_eq!(slot_of(&mut c, instance, 4), r);
    assert_poly_left(&c);
}

/// A node on the way that is met again after a binder was entered
/// (compiler/ml/ctype.ml:1044-1047 and 1023-1025):
///
/// ```text
/// let t, bound_t = List.assq ty visited in
/// let dl = if is_Tunivar ty then [] else diff_list bound bound_t in
/// if dl <> [] && conflicts univars dl then raise Not_found;
/// t
/// ...
/// let conflicts free bound =
///   let bound = List.map repr bound in
///   Type_set.exists (fun t -> List.memq (repr t) bound) free
/// ```
///
/// Two witnesses, hand-built (a polymorphic type cannot be named in a
/// source program, so neither can be written as one), each followed
/// through the lines above:
///
/// 1. `'a. o` with `o = k2<p, 'a>` and `p = 'u. ('u, o)`. `o` is on the
///    way when it is met again below `p`; `'u` was bound since, and it
///    is not free in `o` (every way from `o` to it goes through `p`): no
///    conflict, the copy of `o` is used: `o1 = k2<p1, v>`, `p1 = 'u1.
///    ('u1, o1)`.
/// 2. `'a. p` with `p = 'u. n`, `n = ('u, m)`, `m = k2<p, 'a>`. Below
///    `m` the type `p` is entered a second time (a polymorphic type is
///    not in `visited`) and binds `'u` again; then `n` is met on the
///    way, and `'u` IS free in `n`: a conflict, `n` is copied again with
///    the new binding. Below that copy `m` is met on the way; `'u` is
///    not free in `m`: its copy is used. So: `p1 = 'u1. n1`, `n1 = ('u1,
///    m1)`, `m1 = k2<p2, v>`, `p2 = 'u2. n2`, `n2 = ('u2, m1)`: two
///    copies of `n`, one of `m`.
///
/// Reaches: R3q. Bodies and arms: `sep_child`, a node on the way with a
/// binder entered since, both answers; `sep_conflicts`, both answers and
/// the scan past a binder that does not conflict.
#[test]
fn a_node_on_the_way_is_copied_again_when_a_new_binding_is_free_in_it() {
    // 1: no conflict.
    let mut c = poly_checker();
    let (a, u) = (univar_at(&mut c, 1), univar_at(&mut c, 1));
    let hole = var_at(&mut c, 1);
    let pair = tuple_at(&mut c, 1, &[u, hole]);
    let p = poly_of(&mut c, 1, pair, &[u]);
    let o = constr_at(&mut c, 1, K2, &[p, a]);
    c.g.link(hole, o);
    let poly = poly_of(&mut c, 1, o, &[a]);
    let mut vars = Vec::new();
    let o1 = c.instance_poly(false, false, poly, &mut vars);
    let o1 = c.g.repr(o1);
    assert_ne!(o1, o);
    assert_eq!(slot_of(&mut c, o1, 1), vars[0]);
    let p1 = slot_of(&mut c, o1, 0);
    let u1 = slot_of(&mut c, p1, 1);
    assert!(c.is_univar(u1) && u1 != u);
    let pair1 = slot_of(&mut c, p1, 0);
    assert_eq!(slot_of(&mut c, pair1, 0), u1);
    assert_eq!(slot_of(&mut c, pair1, 1), o1, "the copy of `o` is used below the binder");
    assert_poly_left(&c);

    // 2: a conflict.
    let mut c = poly_checker();
    let (a, u) = (univar_at(&mut c, 1), univar_at(&mut c, 1));
    let hole = var_at(&mut c, 1);
    let m = constr_at(&mut c, 1, K2, &[hole, a]);
    let n = tuple_at(&mut c, 1, &[u, m]);
    let p = poly_of(&mut c, 1, n, &[u]);
    c.g.link(hole, p);
    let poly = poly_of(&mut c, 1, p, &[a]);
    let mut vars = Vec::new();
    let p1 = c.instance_poly(false, false, poly, &mut vars);
    let p1 = c.g.repr(p1);
    let (n1, u1) = (slot_of(&mut c, p1, 0), slot_of(&mut c, p1, 1));
    assert_eq!(slot_of(&mut c, n1, 0), u1);
    let m1 = slot_of(&mut c, n1, 1);
    assert_eq!(slot_of(&mut c, m1, 1), vars[0]);
    let p2 = slot_of(&mut c, m1, 0);
    assert_ne!(p2, p1);
    let (n2, u2) = (slot_of(&mut c, p2, 0), slot_of(&mut c, p2, 1));
    assert!(c.is_univar(u2) && u2 != u1 && u2 != u);
    assert_ne!(n2, n1, "`n` is copied again: the new binding is free in it");
    assert_eq!(slot_of(&mut c, n2, 0), u2);
    assert_eq!(slot_of(&mut c, n2, 1), m1, "`m` is not: its copy is used");
    assert_poly_left(&c);
}

/// The fixed-row rule only `copy_sep` reaches (compiler/ml/ctype.ml:
/// 1061-1069; `copy_row`, compiler/ml/btype.ml:375 and 389):
///
/// ```text
/// | Tvariant row0 ->
///   let row = row_repr row0 in
///   let more = repr row.row_more in
///   (* We shall really check the level on the row variable *)
///   let keep = is_Tvar more && more.level <> generic_level in
///   let more' = copy_rec more in
///   let fixed' = fixed && is_Tvar (repr more') in
///   let row = copy_row copy_rec fixed' row keep more' in
///   Tvariant row
/// ...
///         let e = if keep then e else ref None in
///         let m = if row.row_fixed then fixed else m in
/// ...
///     row_fixed = row.row_fixed && fixed;
/// ```
///
/// Witnesses, each a fixed row with two matched `Reither` tags, `[<
/// #A(int) | #B]`:
/// - its row variable is the bound variable `'a` (`'a. [< #A(int) | #B]
///   as 'a`, generic): with `fixed` the copy is fixed and its tags
///   matched; without, it is not fixed and its tags read unmatched. Its
///   row variable is the new variable, and the copy is unopened: each
///   tag has a reference of its own (`keep` is false: `'a` is no
///   variable).
/// - its row variable is a universal variable of a polymorphic type
///   INSIDE the body (`'a. ('a, 'b. [< #A(int) | #B] as 'b)`): its copy
///   is a universal variable, so `fixed'` is false even with `fixed`:
///   not fixed, unmatched.
/// - a row that is not fixed keeps its `m` whatever `fixed` is.
///
/// Reaches: R3q, R3f. Bodies and arms: `copy_sep_row` without `keep`,
/// the three values of `m` and of the flag.
#[test]
fn a_row_copied_without_fixed_loses_its_matched_tags_and_the_flag() {
    let row = |c: &mut Checker, more: Ty, fixed: bool, matched: bool| {
        let int = constr_at(c, GENERIC, INT, &[]);
        let tags = [("A", Tag::Either(false, Some(int), matched)), ("B", Tag::Either(true, None, matched))];
        let ty = variant_at(c, GENERIC, &tags, more, true, NONE);
        c.extras.variants.last_mut().unwrap().fixed = fixed;
        ty
    };
    for fixed in [true, false] {
        // The row variable is the bound variable.
        let mut c = poly_checker();
        let a = univar_at(&mut c, GENERIC);
        let source = row(&mut c, a, true, true);
        let poly = poly_of(&mut c, GENERIC, source, &[a]);
        let mut vars = Vec::new();
        let instance = c.instance_poly(fixed, false, poly, &mut vars);
        let instance = c.g.repr(instance);
        assert_ne!(instance, source);
        let (tags, copied, more) = read_row(&mut c, instance);
        assert_eq!(more, vars[0]);
        assert_eq!((copied.fixed, copied.closed), (fixed, true));
        assert_eq!(tags.len(), 2);
        for (label, field) in &tags {
            let constant = label == "B";
            assert_eq!(field.kind, RowFieldKind::Either { constant, matched: fixed }, "{label}");
            assert_eq!(field.end.0, NONE, "unopened: a reference of its own");
        }
        let argument = c.g.repr(tags[0].1.first);
        assert_eq!(head_of(&mut c, argument), (CONSTR, 0, 3));
        // The source is as it was.
        let (tags, row_now, _) = read_row(&mut c, source);
        assert!(row_now.fixed);
        assert!(tags.iter().all(|(_, field)| matches!(field.kind, RowFieldKind::Either { matched: true, .. })));
        assert_poly_left(&c);

        // The row variable is bound inside the body.
        let mut c = poly_checker();
        let (a, b) = (univar_at(&mut c, GENERIC), univar_at(&mut c, GENERIC));
        let inner_row = row(&mut c, b, true, true);
        let inner = poly_of(&mut c, GENERIC, inner_row, &[b]);
        let body = tuple_at(&mut c, GENERIC, &[a, inner]);
        // `'a` must be free in the inner type for `copy_sep` to enter it.
        let with_a = tuple_at(&mut c, GENERIC, &[a, inner_row]);
        let inner_holder = poly_of(&mut c, GENERIC, with_a, &[b]);
        let body_holder = tuple_at(&mut c, GENERIC, &[a, inner_holder]);
        let _ = body;
        let poly = poly_of(&mut c, GENERIC, body_holder, &[a]);
        let mut vars = Vec::new();
        let instance = c.instance_poly(fixed, false, poly, &mut vars);
        let inner_copy = slot_of(&mut c, instance, 1);
        let pair = slot_of(&mut c, inner_copy, 0);
        let row_copy = slot_of(&mut c, pair, 1);
        let (tags, copied, more) = read_row(&mut c, row_copy);
        assert!(c.is_univar(more));
        assert_eq!(more, slot_of(&mut c, inner_copy, 1));
        assert!(!copied.fixed, "`fixed'` is false: the copy of `more` is no variable");
        assert!(tags.iter().all(|(_, field)| matches!(field.kind, RowFieldKind::Either { matched: false, .. })));
        assert_poly_left(&c);

        // A row that is not fixed keeps its `m`.
        for matched in [true, false] {
            let mut c = poly_checker();
            let a = univar_at(&mut c, GENERIC);
            let source = row(&mut c, a, false, matched);
            let poly = poly_of(&mut c, GENERIC, source, &[a]);
            let mut vars = Vec::new();
            let instance = c.instance_poly(fixed, false, poly, &mut vars);
            let (tags, copied, _) = read_row(&mut c, instance);
            assert!(!copied.fixed);
            assert!(tags.iter().all(|(_, field)| matches!(field.kind, RowFieldKind::Either { matched: m, .. } if m == matched)));
        }
    }
}

/// A row whose row variable is a variable that is not generic shares its
/// references with its copy, and a chain of rows is copied as one row
/// (`keep`, compiler/ml/ctype.ml:1065; `let e = if keep then e else ref
/// None`, compiler/ml/btype.ml:374; `row_repr`, btype.ml:126-135; all
/// pasted in the test above).
///
/// Witness: `'a. [< #A('a) | #B > ...]` built as a chain of two variant
/// nodes at level 1: `[< #A('a) ]` whose row variable is linked to `[<
/// #B ]` over a variable `r` of level 1, both tags `Reither` and not
/// matched. The copy is ONE variant node of the two tags over the same
/// `r`; the type of `#A` is the new variable; the reference each tag
/// ends in is the reference of the source's tag (the homes are opened:
/// the source's tags end in a reference now, at the level of `r`), and
/// the copy's node of `#A` is a holder of it beside the source's.
///
/// Reaches: R3q, R3f. Bodies and arms: `copy_sep_row` with `keep`, a
/// home that was not opened, a field with types and one without; the
/// chain.
#[test]
fn a_row_over_a_variable_that_is_not_generic_shares_its_references() {
    let mut c = poly_checker();
    let a = univar_at(&mut c, 1);
    let r = var_at(&mut c, 1);
    let inner = variant_at(&mut c, 1, &[("B", Tag::Either(true, None, false))], r, false, NONE);
    let link = var_at(&mut c, 1);
    let outer = variant_at(&mut c, 1, &[("A", Tag::Either(false, Some(a), false))], link, false, NONE);
    c.g.link(link, inner);
    let poly = poly_of(&mut c, 1, outer, &[a]);
    let mut vars = Vec::new();
    let instance = c.instance_poly(true, false, poly, &mut vars);
    let instance = c.g.repr(instance);
    assert_ne!(instance, outer);
    let (tags, _, more) = read_row(&mut c, instance);
    assert_eq!(more, r);
    let node = c.g.nodes[instance.0 as usize];
    let ExtraDescriptor::Variant(index) = c.extras.descriptors[node.a as usize] else {
        panic!("not a variant");
    };
    assert_eq!(c.extras.variants[index as usize].fields.len, 2, "one row of the two tags");
    let (source_tags, _, _) = read_row(&mut c, outer);
    assert_eq!(tags.len(), 2);
    for (copy, source) in tags.iter().zip(&source_tags) {
        assert_eq!(copy.0, source.0);
        assert_ne!(source.1.end.0, NONE, "the home is opened");
        assert_eq!(copy.1.end, source.1.end, "{}", copy.0);
        assert_eq!(c.g.nodes[copy.1.end.0 as usize].level, 1);
        assert!(matches!(copy.1.kind, RowFieldKind::Either { matched: false, .. }));
    }
    assert_eq!(c.g.repr(tags[0].1.first), vars[0]);
    let mut holders = 0;
    let mut at = c.g.nodes[tags[0].1.end.0 as usize].b;
    while at != NONE {
        holders += 1;
        at = c.extras.holders[at as usize].next;
    }
    assert_eq!(holders, 2, "the source's node of `#A` and the copy's");
    assert_poly_left(&c);
}

/// `instance_label` copies the argument and the record type in one
/// session (compiler/ml/ctype.ml:1097-1105):
///
/// ```text
/// let instance_label fixed lbl =
///   with_copy_session (fun () ->
///       let ty_res = copy lbl.lbl_res in
///       let vars, ty_arg =
///         match repr lbl.lbl_arg with
///         | {desc = Tpoly (ty, tl)} -> instance_poly ~fixed tl ty
///         | _ -> ([], copy lbl.lbl_arg)
///       in
///       (vars, ty_arg, ty_res))
/// ```
///
/// Witnesses, for `type box<'a> = {value: ...}` with the generic
/// parameter `'a`:
/// - `value: 'b. 'b => 'a`: the instance of the argument is an arrow
///   from the new variable of `'b` to the SAME node as the argument of
///   the instance of `box<'a>` (the delayed copy of `'a` is made in the
///   session that copied the record type);
/// - `value: ('a, int)`, no polymorphic type: the two instances share
///   the copy of `'a`, `vars` gets nothing, and exactly four nodes are
///   made (`box`, the variable, the tuple, `int`): no stub.
///
/// Reaches: R3q. Bodies and arms: both arms of `instance_label`;
/// `poly_session` with a result.
#[test]
fn a_label_shares_its_record_parameters_with_its_argument() {
    let mut c = poly_checker();
    let parameter = var_at(&mut c, GENERIC);
    let record = constr_at(&mut c, GENERIC, BOX, &[parameter]);
    let b = univar_at(&mut c, GENERIC);
    let arrow = arrow_at(&mut c, GENERIC, &[b], parameter);
    let argument = poly_of(&mut c, GENERIC, arrow, &[b]);
    let mut vars = Vec::new();
    let (argument, result) = c.instance_label(false, argument, record, &mut vars);
    assert_eq!(vars.len(), 1);
    assert_eq!(head_of(&mut c, result), (CONSTR, 1, 3));
    let shared = slot_of(&mut c, result, 0);
    assert_ne!(shared, parameter);
    let argument = c.g.repr(argument);
    let node = c.g.nodes[argument.0 as usize];
    assert_eq!((node.tag(), node.arity(), node.level), (ARROW, 1, 3));
    assert_eq!(c.g.repr(c.g.params[node.b as usize].ty), vars[0]);
    assert_eq!(c.g.repr(Ty(node.a)), shared);
    assert_poly_left(&c);

    let mut c = poly_checker();
    let parameter = var_at(&mut c, GENERIC);
    let record = constr_at(&mut c, GENERIC, BOX, &[parameter]);
    let int = constr_at(&mut c, GENERIC, INT, &[]);
    let argument = tuple_at(&mut c, GENERIC, &[parameter, int]);
    let nodes = c.g.nodes.len();
    let mut vars = Vec::new();
    let (argument, result) = c.instance_label(false, argument, record, &mut vars);
    assert!(vars.is_empty());
    assert_eq!(c.g.nodes.len(), nodes + 4);
    assert_eq!(slot_of(&mut c, argument, 0), slot_of(&mut c, result, 0));
    assert_ne!(slot_of(&mut c, result, 0), parameter);
}

/// `instance_constructor` copies the result and the arguments in one
/// session (compiler/ml/ctype.ml:978-979), and a field below an argument
/// gets a cell of its own when its row ends in a generic variable
/// (`copy_type_desc` for `Tfield`, compiler/ml/btype.ml:516-532).
///
/// Witness: `box<'r>` with a constructor of one argument `{"x": int, ..'r}`,
/// an object type, which declines in a declaration before R6b. Two uses
/// have two cells, neither the declaration's: else the first use that sets
/// the field would make it settable in the declaration and in every other
/// use. Seen to fail without `Checker::poly_pass` in the function: both
/// uses have the declaration's cell. (R5a-5)
#[test]
fn a_constructor_gives_each_use_the_cells_of_its_own_fields() {
    let mut c = poly_checker();
    c.g.level = GENERIC;
    let rest = var_at(&mut c, GENERIC);
    let result = constr_at(&mut c, GENERIC, BOX, &[rest]);
    let int = constr_at(&mut c, GENERIC, INT, &[]);
    let (argument, fields) = obj(&mut c, &[("x", true, int)], rest);
    c.g.level = 3;
    let cell_of = |c: &Checker, field: Ty| {
        let ExtraDescriptor::Field { mutability, .. } =
            c.extras.descriptors[c.g.nodes[field.0 as usize].a as usize]
        else {
            panic!("not a field");
        };
        cell_repr(&c.g, Ty(mutability))
    };
    let declared = cell_of(&c, fields[0]);
    let mut cells = vec![declared];
    for _ in 0..2 {
        let mut copies = Vec::new();
        let result = c.instance_constructor(&[argument], result, &mut copies);
        let field = slot_of(&mut c, copies[0], 0);
        assert_eq!(slot_of(&mut c, field, 1), slot_of(&mut c, result, 0));
        assert_ne!(slot_of(&mut c, result, 0), rest);
        let cell = cell_of(&c, field);
        assert!(cell_mutable(&c.g, cell));
        assert!(!cells.contains(&cell), "{cells:?} {cell:?}");
        cells.push(cell);
    }
    assert_eq!(cell_of(&c, fields[0]), declared);
}

/// The cell of a copied field (`copy_type_desc` for `Tfield`,
/// compiler/ml/btype.ml:516-532):
///
/// ```text
/// let mutability =
///   if fresh_mutability || row_terminator_generic f_.rest then
///     dup_mutability f_.mutability
///   else mutability_ref_repr f_.mutability
/// in
/// Tfield {f_ with mutability; typ = f f_.typ; rest = f f_.rest}
/// ```
///
/// Witness: `'a. {"x": 'a, ..r}`: the field holds `'a`, so `copy_sep`
/// copies it. With `r` a generic variable the field's cell is a NEW cell
/// with the same value (the row ends in a generic variable); with `r` a
/// variable of level 1 the copy has the cell of its source.
///
/// Reaches: R3q, R3e. Bodies and arms: `sep_fill` for an object and a
/// field; `poly_pass`, the fields of the walk, both answers of
/// `dup_cell`.
#[test]
fn a_field_that_holds_a_universal_variable_gets_its_cell_by_its_row() {
    for generic in [true, false] {
        let mut c = poly_checker();
        let level = if generic { GENERIC } else { 1 };
        c.g.level = level;
        let a = univar_at(&mut c, level);
        let rest = var_at(&mut c, level);
        let (object, fields) = obj(&mut c, &[("x", true, a)], rest);
        let poly = poly_of(&mut c, level, object, &[a]);
        c.g.level = 3;
        let cell_of = |c: &Checker, field: Ty| {
            let ExtraDescriptor::Field { mutability, .. } = c.extras.descriptors[c.g.nodes[field.0 as usize].a as usize] else {
                panic!("not a field");
            };
            cell_repr(&c.g, Ty(mutability))
        };
        let source_cell = cell_of(&c, fields[0]);
        let mut vars = Vec::new();
        let instance = c.instance_poly(false, false, poly, &mut vars);
        let instance = c.g.repr(instance);
        assert_ne!(instance, object);
        let field = slot_of(&mut c, instance, 0);
        assert_ne!(field, fields[0]);
        let typ = slot_of(&mut c, field, 0);
        assert_eq!(slot_of(&mut c, typ, 0), vars[0]);
        let copied_cell = cell_of(&c, field);
        assert_eq!(copied_cell != source_cell, generic, "generic row: {generic}");
        assert!(cell_mutable(&c.g, copied_cell));
        assert_eq!(cell_of(&c, fields[0]), source_cell, "the session is over: the source has its cell");
        assert_poly_left(&c);
    }
}

/// The loops of `instance_poly`, as relations between 1,000 and 10,000.
/// Witnesses, each `'a. body`:
/// - *a chain of holders*: `t(0) = 'a`, `t(i + 1) = (t(i), int)` at
///   level 1: n nodes that each hold `'a`. One step a node for the
///   inverse graph, one for the propagation, one for the copy. Whether
///   a child is on the way is ONE load of its [`PolySlot`], where
///   OCaml's `List.assq ty visited` reads the way (ctype.ml:1044).
/// - *a shared body without a universal variable*: `(s(n), 'a) => 'a`
///   with `s(0) = int`, `s(i + 1) = (s(i), s(i))`, all generic: n + 1
///   nodes and 2^n paths. The first walk meets each node once (its
///   stamp), nothing is propagated into it, and one delayed copy copies
///   it with its sharing.
/// - *n polymorphic types inside each other*: `p(0) = int`, `p(i + 1) =
///   'b. ('b, p(i), 'a)`: each class is propagated from its variable to
///   its own binder, two nodes; the class of `'a` goes to the top.
/// - *a row of n tags that each hold `'a`*, over the bound variable.
///
/// Each linear. Seen to fail with its structure broken: the first with
/// a `sep_child` that looks for the node among the frames (one step a
/// frame); the third with a propagation that does not stop at the
/// binder; the second has no relation to fail (without the stamp the
/// walk takes 2^n steps and does not end at 1,000): observed at n = 10
/// and 20 instead: 38 and 68 steps with the stamp, 2,075 and 2,097,199
/// without. The first relation broken: 504,502 against 50,045,002
/// steps; the third: 1,009,005 against 100,090,005.
///
/// Reaches: R3q, R3f.
#[test]
fn instance_poly_at_ten_thousand() {
    let run = |shape: u32, n: u32| {
        let mut c = poly_checker();
        let a = univar_at(&mut c, GENERIC);
        let body = match shape {
            0 => {
                let mut ty = a;
                for _ in 0..n {
                    let int = constr_at(&mut c, 1, INT, &[]);
                    ty = tuple_at(&mut c, 1, &[ty, int]);
                }
                ty
            }
            1 => {
                let mut ty = constr_at(&mut c, GENERIC, INT, &[]);
                for _ in 0..n {
                    ty = tuple_at(&mut c, GENERIC, &[ty, ty]);
                }
                arrow_at(&mut c, GENERIC, &[ty, a], a)
            }
            2 => {
                let mut ty = constr_at(&mut c, GENERIC, INT, &[]);
                for _ in 0..n {
                    let b = univar_at(&mut c, GENERIC);
                    let tuple = tuple_at(&mut c, GENERIC, &[b, ty, a]);
                    ty = poly_of(&mut c, GENERIC, tuple, &[b]);
                }
                ty
            }
            _ => {
                let labels: Vec<String> = (0..n).map(|k| format!("f{k:05}")).collect();
                let tags: Vec<(&str, Tag)> = labels.iter().map(|label| (label.as_str(), Tag::Present(Some(a)))).collect();
                variant_at(&mut c, GENERIC, &tags, a, false, NONE)
            }
        };
        let poly = poly_of(&mut c, GENERIC, body, &[a]);
        let nodes = c.g.nodes.len();
        let mut vars = Vec::new();
        let mut instance = body;
        let count = steps::scope(|| instance = c.instance_poly(false, false, poly, &mut vars));
        assert_ne!(c.g.repr(instance), body);
        assert_poly_left(&c);
        // The copy has the size of the body, not of its paths.
        assert!(c.g.nodes.len() - nodes <= 4 * n as usize + 8, "{shape}: {}", c.g.nodes.len() - nodes);
        assert!(count >= u64::from(n), "{shape}: {count}");
        count
    };
    for shape in 0..4 {
        let (small, large) = (run(shape, 1_000), run(shape, 10_000));
        assert!(large <= 11 * small, "shape {shape}: {small} {large}");
    }
}

// ---------------------------------------------------------------------
// R3s: the ambiguity of GADT instances (CHECKER_REWRITE 8.11; 8.6,
// decisions 97 to 110). Each test says which bodies and arms it reaches
// and which program of pull requests 350 and 352 (CHECKER_DEPARTURES A1,
// p01 to p30 and "Second part") it is the kernel's form of.
// ---------------------------------------------------------------------

use super::unify::{GADT_LOCAL, GADT_MEMBER, GADT_TRACING};

/// The level of the case in the tests of R3s: the level `init_env`
/// reads (compiler/ml/typecore.ml:4819-4826), which is the level of the
/// scope, the newtype level of the pattern and so the expansion level of
/// its equations.
pub(super) const CASE: u32 = 5;

/// [`pattern_checker`] inside one case: a scope at [`CASE`], the equation
/// `n0 := int` added by a pattern unification at that level, and the
/// current level one above it (where the body of the case is typed).
/// What `type rec t<_> = Int: t<int>` and `switch x { | Int => ... }`
/// with `x: t<a>` leave (CHECKER_DEPARTURES A1).
fn case_checker(mode: Mode) -> Checker {
    let mut c = pattern_checker(mode);
    c.g.level = CASE;
    c.enter_instance_scope(CASE);
    let (n0, int) = (constr(&mut c, N0, &[]), constr(&mut c, INT, &[]));
    assert!(
        c.unify_pattern(&mut Fresh::default(), CASE, true, true, n0, int)
            .is_ok()
    );
    assert_eq!(c.equations.len(), 1);
    c.g.level = CASE + 1;
    c
}

/// `y: a` used at `int` inside the case: the two nodes, after the
/// unification that expands `y` under tracing.
fn used_at_int(c: &mut Checker) -> (Ty, Ty) {
    let (y, int) = (constr(c, N0, &[]), constr(c, INT, &[]));
    assert!(c.unify(&mut NoOutside, y, int).is_ok());
    (y, int)
}

/// The first member of a set comes from an expansion under tracing, and
/// a member is not lowered below its set's level. The kernel's form of
/// p01 (`Int => if true { y } else { 0 }`, refused by OCaml: "This
/// instance of int is ambiguous") and of p03 (the same with `: int` on
/// the function, accepted).
///
/// ```text
/// (* compiler/ml/ctype.ml:1218-1227, expand_abbrev_gen *)
///         (if !(trace_gadt_instances ()) then
///            match
///              Ext_pervasives.max_int_option lv (Env.gadt_instance_level env ty)
///            with
///            | None -> ()
///            | Some lv ->
///              if level < lv then raise (Unify [(ty, newvar2 level)]);
///              Env.add_gadt_instances env lv [ty; ty']);
/// (* compiler/ml/ctype.ml:584-589, update_level *)
///   if ty.level > level then (
///     (match Env.gadt_instance_level env ty with
///     | Some lv -> if level < lv then raise (Unify [(ty, newvar2 level)])
///     | None -> ());
/// ```
///
/// Bodies: `unify_distinct_gadt` (a local constraint: `trace_on`, off
/// again), `subst_traced` (the arm that adds), `add_instances`,
/// `push_instance`, `memorize_own`, `instance_level`, `instance_escapes`
/// (the refusal of the lowering, through the binding of a variable).
///
/// Reaches: R3h, R3s.
#[test]
fn an_expansion_under_tracing_gives_the_set_its_first_members() {
    let mut c = case_checker(Mode::Success);
    assert_eq!(c.gadt & (GADT_LOCAL | GADT_TRACING | GADT_MEMBER), GADT_LOCAL);
    let (y, int) = used_at_int(&mut c);
    // Tracing was on inside the unification only; the set has members.
    assert_eq!(c.gadt & (GADT_LOCAL | GADT_TRACING | GADT_MEMBER), GADT_LOCAL | GADT_MEMBER);
    let (y, int) = (c.g.repr(y), c.g.repr(int));
    assert_eq!((c.instance_level(y), c.instance_level(int)), (CASE, CASE));
    // The expansion is in the node's own memo, not in the memo all `n0`
    // nodes share (`proper_abbrevs`, ctype.ml:200-202).
    assert_eq!((c.memo.live, c.memo.own_live), (0, 1));
    // The result of the `if` is a variable made outside the case: the
    // branch `y` may not come down to it (p01).
    let result = var_at(&mut c, CASE - 1);
    assert!(c.unify(&mut Fresh::default(), result, y).is_err());
    assert_eq!(c.g.nodes[y.0 as usize].level, CASE + 1);
    // A node of `int` that is no member comes down (p03: the annotation).
    let (result, annotation) = (var_at(&mut c, CASE - 1), constr(&mut c, INT, &[]));
    assert!(c.unify(&mut Fresh::default(), result, annotation).is_ok());
    assert_eq!(c.g.nodes[annotation.0 as usize].level, CASE - 1);
    // Inside the case a member is used freely (p04: `y + 1`).
    let inside = var_at(&mut c, CASE);
    assert!(c.unify(&mut Fresh::default(), inside, y).is_ok());
}

/// A node below the level of its equation is not expanded under tracing:
/// `if level < lv then raise (Unify [(ty, newvar2 level)])`
/// (compiler/ml/ctype.ml:1226, pasted above). In [`ExpandMode::Unif`] it
/// is a clash whose pair, in the explaining mode, is the node and a new
/// variable at the node's level (the pair of an escape, decision 102;
/// compiler/ml/printtyp.ml:1354-1359 prints "This instance of ... is
/// ambiguous" for it); in [`ExpandMode::Safe`] the node does not expand
/// and nothing is left (`try_expand_safe` backtracks, ctype.ml:
/// 1259-1264). No source program: typing makes the nodes of a case at
/// or above its level.
///
/// Bodies: `subst_traced` (both refusals), `instance_clash`, `traced`.
///
/// Reaches: R3h, R3s.
#[test]
fn a_node_below_its_equation_is_not_expanded_under_tracing() {
    let mut c = case_checker(Mode::Explain);
    let (below, int) = (constr_at(&mut c, CASE - 1, N0, &[]), constr_at(&mut c, CASE - 1, INT, &[]));
    assert!(c.unify(&mut Fresh::default(), below, int).is_err());
    let &[node, variable] = c.trace.last().expect("the pair of the refusal");
    assert_eq!(node, below);
    let variable = c.g.nodes[variable.0 as usize];
    assert_eq!((variable.tag(), variable.level), (VAR, CASE - 1));
    assert_eq!(c.gadt & GADT_MEMBER, 0);
    // Safe: no expansion, no member, no clash.
    let nodes = c.g.nodes.len();
    let head = c.traced(|c| c.expand_head(below, ExpandMode::Safe)).unwrap();
    assert_eq!((head, c.g.nodes.len(), c.gadt & GADT_MEMBER), (below, nodes, 0));
    // Outside tracing the same node expands: only the traced expansion
    // tests the level.
    let head = c.expand_head(below, ExpandMode::Safe).unwrap();
    assert_eq!(path(&mut c, head), INT);
}

/// The copy WITH the environment adds the copy of a member to the
/// member's set, and the copy without does not. The kernel's form of p08
/// (`let z = switch ...` unannotated and used after it, refused) for the
/// copy site.
///
/// ```text
/// (* compiler/ml/ctype.ml:770-774, copy *)
///         (match env with
///         | Some env when Env.has_local_constraints env -> (
///           match Env.gadt_instance_level env ty with
///           | Some lv -> Env.add_gadt_instances env lv [t]
///           | None -> ())
///         | _ -> ());
/// ```
///
/// Bodies: `copy_in` (a member copied; no member; no local constraint),
/// `push_instance`.
///
/// Reaches: R3h, R3s.
#[test]
fn a_copy_with_the_environment_joins_the_set_of_its_source() {
    let mut c = case_checker(Mode::Success);
    let (y, _) = used_at_int(&mut c);
    let pair = tuple(&mut c, &[y, y]);
    c.g.level = CASE;
    c.generalize(pair);
    let with = c.copy_in(pair);
    let without = c.copy(pair);
    let member = |c: &mut Checker, pair: Ty| {
        let pair = c.g.repr(pair);
        let first = c.g.lists[c.g.nodes[pair.0 as usize].b as usize];
        let first = c.g.repr(first);
        c.instance_level(first)
    };
    assert_eq!((member(&mut c, with), member(&mut c, without)), (CASE, 0));
    // The copy made with the environment may not leave the case; the
    // other one may.
    assert!(c.lower(with, CASE - 1).is_err());
    assert!(c.lower(without, CASE - 1).is_ok());
    // Without a local constraint the copy adds nothing
    // (`Env.has_local_constraints env`).
    c.gadt &= !GADT_LOCAL;
    let later = c.copy_in(pair);
    assert_eq!(member(&mut c, later), 0);
}

/// unify2 under tracing: the side that is in no set joins the set of the
/// other, with the chain of its memorized expansions.
///
/// ```text
/// (* compiler/ml/ctype.ml:2289-2298, unify2 *)
///     (if !(trace_gadt_instances ()) then
///        (* All types in chains already have the same ambiguity levels *)
///        let ilevel t =
///          match Env.gadt_instance_level !env t with
///          | None -> 0
///          | Some lv -> lv
///        in
///        let lv1 = ilevel t1 and lv2 = ilevel t2 in
///        if lv1 > lv2 then Env.add_gadt_instance_chain !env lv1 t2
///        else if lv2 > lv1 then Env.add_gadt_instance_chain !env lv2 t1);
/// ```
///
/// `y: a` against `w: myint` (`type myint = int`), in both orders: `w`
/// is in no set, `y` is in the set of the case once unify2 has expanded
/// it; `w` and the node it expanded to (its own memo, since it was
/// expanded under tracing) join. Today's checker has no chain here
/// (CHECKER_DEPARTURES A1, "Open": r01 to r04 and r12 to r16 agree
/// without it), so this test follows the lines.
///
/// Bodies: `join_instance_levels` (both orders), `add_instance_chain`
/// (a node, its own memo), `own_expansion`.
///
/// Reaches: R3h, R3s.
#[test]
fn unify2_adds_the_chain_of_the_side_that_is_in_no_set() {
    for swapped in [false, true] {
        let mut c = case_checker(Mode::Success);
        let (y, w) = (constr(&mut c, N0, &[]), constr(&mut c, MYINT, &[]));
        let result = if swapped {
            c.unify(&mut Fresh::default(), w, y)
        } else {
            c.unify(&mut Fresh::default(), y, w)
        };
        assert!(result.is_ok());
        assert_eq!(c.instance_level(w), CASE, "swapped: {swapped}");
        // `w` was linked or kept; what it expanded to is a member too.
        let below = var_at(&mut c, CASE - 1);
        assert!(c.unify(&mut Fresh::default(), below, w).is_err());
    }
}

/// `try_expand_head` adds the chain of the expanded type WHATEVER the
/// tracing flag, when the head it reaches is in a set.
///
/// ```text
/// (* compiler/ml/ctype.ml:1271-1276 *)
/// let try_expand_head try_once env ty =
///   let ty' = try_expand_head try_once env ty in
///   (match Env.gadt_instance_level env ty' with
///   | None -> ()
///   | Some lv -> Env.add_gadt_instance_chain env lv ty);
///   ty'
/// ```
///
/// A node of `n0` whose expansion is memorized as a MEMBER (the first
/// expansion was traced) is expanded again with tracing off, by a call
/// of `expand_head` and not of `unify`: the node joins. A type that
/// does not expand adds nothing (`Cannot_expand` leaves before the
/// test).
///
/// Bodies: `expand_head` and `expand_head_unif` (the guard),
/// `expanded_instance`, `add_instance_chain` (a node that is a member
/// already ends the chain).
///
/// Reaches: R3h, R3s.
#[test]
fn expanding_a_head_into_a_set_adds_the_chain_whatever_the_flag() {
    let mut c = case_checker(Mode::Success);
    let (y, int) = used_at_int(&mut c);
    let _ = (y, int);
    // `pa<n0>` expands to `(n0, int)`: a head in no set, nothing added.
    let inner = constr(&mut c, N0, &[]);
    let pa = constr(&mut c, PA, &[inner]);
    let members = c.g.members.pool.len();
    c.expand_head(pa, ExpandMode::Safe).unwrap();
    assert_eq!(c.g.members.pool.len(), members);
    // A second `n0` node expanded under `traced`: it and its expansion
    // join through the expansion's arm. Forgetting its memo and
    // expanding it again WITHOUT tracing memorizes in the shared memo;
    // the node is a member already, so its new expansion joins through
    // `subst_traced`? No: tracing is off. It joins through the chain.
    let z = constr(&mut c, N0, &[]);
    let first = c.traced(|c| c.expand_head(z, ExpandMode::Unif)).unwrap();
    assert_eq!((c.instance_level(z), c.instance_level(first)), (CASE, CASE));
    for mode in [ExpandMode::Safe, ExpandMode::Unif] {
        // A node that is linked to a member expands into the set: the
        // unexpanded node `alias` of `myint` unified with the member
        // `first` is a link, so take a fresh abbreviation instead whose
        // expansion is forced to be the member by its memo.
        let fresh = constr(&mut c, MYINT, &[]);
        c.memorize(fresh, first, false);
        assert_eq!(c.instance_level(fresh), 0);
        assert_eq!(c.gadt & GADT_TRACING, 0);
        assert_eq!(c.expand_head(fresh, mode).unwrap(), first);
        assert_eq!(c.instance_level(fresh), CASE, "{mode:?}");
    }
}

/// An addition is undone by a restore and stays after a keep, with no
/// line in either: the head of a set is a node of the graph, and an
/// addition writes it (decision 98).
///
/// ```text
/// (* compiler/ml/btype.ml:749-751 *)
/// let set_typeset rs s =
///   log_change (Ctypeset (rs, !rs));
///   rs := s
/// ```
///
/// `backtrack` undoes every logged change (btype.ml:773-784), so a
/// member added inside a snapshot that is backtracked is no member; a
/// failed unification of the explaining mode, which only undoes path
/// compression (`undo_compress`, btype.ml:792-804), keeps it.
///
/// Bodies: `add_instances`, `push_instance`, `instance_level`,
/// `instance_scope_at` (a level with no scope adds nothing: 8.11, (v)).
///
/// Reaches: R3s.
#[test]
fn a_restore_undoes_an_addition_and_a_keep_keeps_it() {
    let mut c = checker(Mode::Success);
    c.enter_instance_scope(CASE);
    let (kept, undone, nowhere) = (constr(&mut c, INT, &[]), constr(&mut c, INT, &[]), constr(&mut c, INT, &[]));
    let outer = c.g.speculate();
    let token = c.g.speculate();
    c.add_instances(CASE, &[kept]);
    c.g.keep(token);
    let token = c.g.speculate();
    c.add_instances(CASE, &[undone]);
    assert_eq!((c.instance_level(kept), c.instance_level(undone)), (CASE, CASE));
    c.restore(token);
    assert_eq!((c.instance_level(kept), c.instance_level(undone)), (CASE, 0));
    // A level no scope has: nothing, where OCaml asserts.
    c.add_instances(CASE + 1, &[nowhere]);
    assert_eq!(c.instance_level(nowhere), 0);
    // The enclosing snapshot undoes the kept one too.
    c.restore(outer);
    assert_eq!(c.instance_level(kept), 0);
    // The bit stays; it says a member was pushed, not that one exists.
    assert_ne!(c.gadt & GADT_MEMBER, 0);
    // A member is found by its representative (env.ml:1314-1323).
    let (variable, member) = (var(&mut c), constr(&mut c, INT, &[]));
    c.add_instances(CASE, &[variable]);
    assert!(c.unify(&mut NoOutside, variable, member).is_ok());
    assert_eq!(c.instance_level(member), CASE);
}

/// `leave_case` puts back the three things a case added, and an inner
/// scope answers before an outer one.
///
/// ```text
/// (* compiler/ml/env.ml:1314-1323 *)
/// let gadt_instance_level env t =
///   let rec find_instance = function
///     | [] -> None
///     | (lv, r) :: rem ->
///       if Type_set.exists is_Tlink !r then
///         (* Should we use set_typeset ? *)
///         r := Type_set.fold (fun ty -> Type_set.add (repr ty)) !r Type_set.empty;
///       if Type_set.mem t !r then Some lv else find_instance rem
///   in
///   find_instance env.gadt_instances
/// ```
///
/// Bodies: `enter_instance_scope`, `case_mark`, `leave_case`,
/// `add_local_type`, `instance_level` (two scopes).
///
/// Reaches: R3h, R3s.
#[test]
fn leaving_a_case_puts_its_environment_back() {
    let mut c = pattern_checker(Mode::Success);
    c.g.level = CASE;
    let outer = c.enter_instance_scope(CASE);
    assert_eq!((outer.equations, outer.scope, outer.local), (0, NONE, 0));
    let shared = constr(&mut c, INT, &[]);
    c.add_instances(CASE, &[shared]);
    let inner = c.enter_instance_scope(CASE + 2);
    let (n0, int) = (constr(&mut c, N0, &[]), constr(&mut c, INT, &[]));
    assert!(
        c.unify_pattern(&mut Fresh::default(), CASE + 2, true, true, n0, int)
            .is_ok()
    );
    assert_ne!(c.gadt & GADT_LOCAL, 0);
    c.add_instances(CASE + 2, &[shared]);
    assert_eq!(c.instance_level(shared), CASE + 2);
    c.leave_case(inner);
    assert_eq!((c.equations.len(), c.gadt & GADT_LOCAL), (0, 0));
    assert_eq!(c.instance_level(shared), CASE);
    // An existential type alone is a local constraint (ctype.ml:970).
    c.add_local_type();
    assert_ne!(c.gadt & GADT_LOCAL, 0);
    c.leave_case(outer);
    assert_eq!((c.g.members.scope(), c.gadt & GADT_LOCAL), (NONE, 0));
    assert_eq!(c.instance_level(shared), 0);
}

/// Tracing is turned on by a local constraint that is not an equation
/// (decisions 85 and 97): the memorized expansions are forgotten, and
/// while it is on a constructor without arguments is memorized in its
/// own memo, so that a later copy of that type does not link to it.
///
/// ```text
/// (* compiler/ml/ctype.ml:178-184 *)
/// let check_trace_gadt_instances env =
///   (not !(trace_gadt_instances ()))
///   && Env.has_local_constraints env
///   &&
///   (trace_gadt_instances () := true;
///    cleanup_abbrev ();
///    true)
/// (* compiler/ml/ctype.ml:200-202 *)
/// let proper_abbrevs path tl abbrev =
///   if tl <> [] || !(trace_gadt_instances ()) || is_object_type path then abbrev
///   else simple_abbrevs ()
/// ```
///
/// It is the difference of the seeds the pattern plan set aside until
/// this slice (`differential::tests::UNTIL_R3S`).
///
/// Bodies: `unify_distinct_gadt`, `trace_on`, `memorize_own`,
/// `find_own_expansion` (traced: found; not traced: not read),
/// `forget_own_memos`.
///
/// Reaches: R3s.
#[test]
fn an_existential_type_alone_turns_tracing_on() {
    for local in [false, true] {
        let mut c = checker(Mode::Success);
        if local {
            c.add_local_type();
        }
        // A memorized expansion of a constructor with an argument.
        let argument = constr(&mut c, INT, &[]);
        let pa = constr(&mut c, PA, &[argument]);
        c.expand_head(pa, ExpandMode::Safe).unwrap();
        assert_ne!(c.find_expansion(pa, false).0, NONE);
        let (left, right) = (constr(&mut c, MYINT, &[]), constr(&mut c, INT, &[]));
        assert!(c.unify(&mut NoOutside, left, right).is_ok());
        assert_eq!(c.gadt & GADT_TRACING, 0);
        // Forgotten when tracing was turned on; kept otherwise.
        assert_eq!(c.find_expansion(pa, false).0 == NONE, local);
        // Which memo holds the expansion of `myint`.
        assert_eq!((c.memo.live, c.memo.own_live), if local { (0, 1) } else { (1, 0) });
        // A later instance of `myint` links to the expanded node only
        // through the shared memo (`find_repr`, ctype.ml:720, 782).
        let source = constr_at(&mut c, GENERIC, MYINT, &[]);
        let copy = c.copy(source);
        assert_eq!(c.g.repr(copy) == left, !local);
        // The own memo is not read outside tracing, and a cleanup
        // forgets it.
        if local {
            assert_eq!(c.find_expansion(left, false).0, NONE);
            let own = c.traced(|c| c.find_expansion(left, false));
            assert_eq!(own.0, NONE, "turning tracing on cleaned the memos");
            assert_eq!(c.memo.own_live, 0);
        }
    }
}

/// Two constructors without arguments of one type are linked at once
/// only when neither has a cached expansion; one that was expanded
/// under tracing has one, and the pair goes to unify2.
///
/// ```text
/// (* compiler/ml/ctype.ml:2248-2257 *)
///         | Tconstr (p1, [], a1), Tconstr (p2, [], a2)
///           when Path.same p1 p2
///                (* This optimization assumes that t1 does not expand to t2
///                   (and conversely), so we fall back to the general case
///                   when any of the types has a cached expansion. *)
///                && not
///                     (has_cached_expansion p1 !a1 || has_cached_expansion p2 !a2)
///           ->
///           update_level !env t1.level t2;
///           link_type t1 t2
/// ```
///
/// One unification of `(y, y)` with `(int, z)`, `y` and `z` nodes of
/// `n0`: the first pair expands `y` (its own memo holds the expansion),
/// the second finds it cached and unifies the two expansions; `y` is
/// not linked to `z`, where the arm above would link it.
///
/// Bodies: `has_own_expansion` (true), the guard of `unify_pair`.
///
/// Reaches: R3h, R3s.
#[test]
fn a_constructor_expanded_under_tracing_is_not_linked_at_once() {
    let mut c = case_checker(Mode::Success);
    let (y, z, int) = (constr(&mut c, N0, &[]), constr(&mut c, N0, &[]), constr(&mut c, INT, &[]));
    let (left, right) = (tuple(&mut c, &[y, y]), tuple(&mut c, &[int, z]));
    assert!(c.unify(&mut Fresh::default(), left, right).is_ok());
    assert_eq!((c.g.repr(y), c.g.repr(z)), (y, z));
    // Without a cached expansion the same two nodes link.
    let mut c = case_checker(Mode::Success);
    let (y, z) = (constr(&mut c, N0, &[]), constr(&mut c, N0, &[]));
    assert!(c.unify(&mut Fresh::default(), y, z).is_ok());
    assert_eq!(c.g.repr(y), z);
}

/// The wrappers the kernel owns trace by themselves: `lower_args`
/// (compiler/ml/typecore.ml:2828, `wrap_trace_gadt_instances env
/// (lower_args env []) ty`), `unify_var` (ctype.ml:2755-2760) and
/// `non_recursive_abbrev` (ctype.ml:1534). `lower_args` is the kernel's
/// form of the programs of "Second part" (`switch x { | Int => ((z: a)
/// => z)(y) }`, refused by OCaml): the expansion of the function's
/// result `a` under tracing makes it a member, and the result of the
/// application may then not leave the case. The other two have no
/// program (CHECKER_DEPARTURES A1, "Second part", last paragraph): each
/// is seen by what turning tracing on does, the cleanup of the memos.
///
/// Bodies: `lower_args` (traced), `unify_var` (the variable arm with a
/// local constraint), `non_recursive_abbrev` (traced), `trace_on`,
/// `trace_off`.
///
/// Reaches: R3h, R3s.
#[test]
fn the_wrappers_of_the_kernel_trace_by_themselves() {
    let mut c = case_checker(Mode::Success);
    let (parameter, result) = (constr(&mut c, N0, &[]), constr(&mut c, N0, &[]));
    let function = arrow(&mut c, &[parameter], result);
    c.lower_args(function);
    assert_eq!(c.instance_level(result), CASE);
    assert_eq!(c.gadt & GADT_TRACING, 0);
    let outside = var_at(&mut c, CASE - 1);
    assert!(c.unify(&mut Fresh::default(), outside, result).is_err());
    // `unify_var` and `non_recursive_abbrev`: a memorized expansion of a
    // constructor with an argument is forgotten by each.
    let memorized = |c: &mut Checker| {
        let argument = constr(c, INT, &[]);
        let pa = constr(c, PA, &[argument]);
        c.expand_head(pa, ExpandMode::Safe).unwrap();
        assert_ne!(c.find_expansion(pa, false).0, NONE);
        pa
    };
    let pa = memorized(&mut c);
    let (variable, int) = (var(&mut c), constr(&mut c, INT, &[]));
    assert!(c.unify_var(&mut Fresh::default(), variable, int).is_ok());
    assert_eq!((c.find_expansion(pa, false).0, c.gadt & GADT_TRACING), (NONE, 0));
    let pa = memorized(&mut c);
    let int = constr(&mut c, INT, &[]);
    assert_eq!(c.non_recursive_abbrev(N1, int), Ok(true));
    assert_eq!((c.find_expansion(pa, false).0, c.gadt & GADT_TRACING), (NONE, 0));
    // Without a local constraint neither forgets.
    let mark = c.case_mark();
    c.gadt &= !GADT_LOCAL;
    let pa = memorized(&mut c);
    let (variable, int) = (var(&mut c), constr(&mut c, INT, &[]));
    assert!(c.unify_var(&mut Fresh::default(), variable, int).is_ok());
    assert_eq!(c.non_recursive_abbrev(N1, int), Ok(true));
    assert_ne!(c.find_expansion(pa, false).0, NONE);
    assert_eq!(mark.local, GADT_LOCAL);
}

/// In ONE pattern unification, a pair that is unified after the first
/// equation was added is traced: OCaml makes the test at every `unify`
/// (compiler/ml/ctype.ml:2235, `let reset_tracing =
/// check_trace_gadt_instances !env in`), and `!env` has the equation by
/// then (decision 105).
///
/// `(a1, a2)` against `(int, int)` at the level of a scope, `a1` and
/// `a2` two nodes of `n0`: the first pair adds `n0 := int`; the second
/// expands `a2` under tracing, so `a2` and its expansion are members
/// and the expansion is in `a2`'s own memo. Tracing is off afterwards,
/// and no frame is left.
///
/// Bodies: `unify_distinct_gadt` (pattern mode without a local
/// constraint), `late_pair` (a pair alone; a pair that turns tracing
/// on), `resume_frames` (the `Untrace` frame).
///
/// Reaches: R3h, R3r, R3s.
#[test]
fn a_pair_after_the_first_equation_of_a_pattern_is_traced() {
    let mut c = pattern_checker(Mode::Success);
    c.g.level = CASE;
    c.enter_instance_scope(CASE);
    let (a1, a2) = (constr(&mut c, N0, &[]), constr(&mut c, N0, &[]));
    let (i1, i2) = (constr(&mut c, INT, &[]), constr(&mut c, INT, &[]));
    let (left, right) = (tuple(&mut c, &[a1, a2]), tuple(&mut c, &[i1, i2]));
    assert_eq!(c.gadt, 0);
    assert!(
        c.unify_pattern(&mut Fresh::default(), CASE, true, true, left, right)
            .is_ok()
    );
    assert_eq!(c.equations.len(), 1);
    assert_eq!(c.gadt, GADT_LOCAL | GADT_MEMBER);
    assert!(c.frames.is_empty());
    assert_eq!((c.instance_level(a1), c.instance_level(a2)), (0, CASE));
    assert_eq!((c.memo.live, c.memo.own_live), (0, 1));
}

/// The loops of the sets, as relations between 1,000 and 10,000:
///
/// 0. `instance_level` over `n` nested scopes of one member each, asked
///    for a node in none: one step a scope and one a member. (Decision
///    106: with one pool scanned for every scope it is `n * n`.)
/// 1. `add_instance_chain` of a chain of `n` nullary abbreviations whose
///    expansions are in their own memos, into a set of `n` members: the
///    members are marked once and each node of the chain is one step.
/// 2. `copy_in` of a tuple of `n` generic nodes while a set has `n`
///    members that are not copied: the members are read once.
/// 3. The undo of `n` additions: one trail entry each, so a restore is
///    `n` steps.
///
/// Bodies: `instance_level`, `instance_scope_at`, `add_instance_chain`,
/// `copy_in`, `push_instance`.
///
/// Reaches: R3s.
#[test]
fn instance_sets_at_ten_thousand() {
    let run = |shape: u32, n: u32| {
        let mut c = checker(Mode::Success);
        c.g.level = CASE;
        match shape {
            0 => {
                for level in 0..n {
                    c.enter_instance_scope(CASE + level);
                    let member = constr(&mut c, INT, &[]);
                    c.add_instances(CASE + level, &[member]);
                }
                let asked = constr(&mut c, INT, &[]);
                steps::scope(|| assert_eq!(c.instance_level(asked), 0))
            }
            1 => {
                c.types.rows.resize(TYPES + n as usize, c.types.rows[INT as usize]);
                c.enter_instance_scope(CASE);
                for _ in 0..n {
                    let member = constr(&mut c, INT, &[]);
                    c.add_instances(CASE, &[member]);
                }
                // `t_i = t_{i-1}`, each node memorized in its own memo.
                c.add_local_type();
                let first = constr(&mut c, INT, &[]);
                let mut chain = first;
                c.gadt |= GADT_TRACING;
                for index in 0..n {
                    let node = constr(&mut c, TYPES as u32 + index, &[]);
                    c.memorize(node, chain, false);
                    chain = node;
                }
                c.gadt &= !GADT_TRACING;
                let count = steps::scope(|| c.add_instance_chain(CASE, chain));
                assert_eq!(c.instance_level(first), CASE);
                count
            }
            2 => {
                c.enter_instance_scope(CASE);
                c.add_local_type();
                for _ in 0..n {
                    let member = constr(&mut c, INT, &[]);
                    c.add_instances(CASE, &[member]);
                }
                let elements: Vec<Ty> = (0..n).map(|_| constr_at(&mut c, GENERIC, INT, &[])).collect();
                let root = tuple_at(&mut c, GENERIC, &elements);
                steps::scope(|| {
                    c.copy_in(root);
                })
            }
            _ => {
                c.enter_instance_scope(CASE);
                let token = c.g.speculate();
                for _ in 0..n {
                    let member = constr(&mut c, INT, &[]);
                    c.add_instances(CASE, &[member]);
                }
                let count = steps::scope(|| c.restore(token));
                assert_eq!(count, u64::from(n), "one trail entry an addition");
                count
            }
        }
    };
    for shape in 0..4 {
        let (small, large) = (run(shape, 1_000), run(shape, 10_000));
        assert!(large <= 11 * small, "shape {shape}: {small} {large}");
    }
}

/// The marks a walk holds survive an addition to an instance set. The
/// sets are `Type_set`s and the walks keep `visited` and `seen` as lists
/// of their own call (compiler/ml/ctype.ml:1505, 1511; 1393-1394;
/// typecore.ml:2505), so an addition never touches what a walk has
/// marked:
///
/// ```text
/// (* compiler/ml/env.ml:1332-1345, add_gadt_instance_chain *)
/// let add_gadt_instance_chain env lv t =
///   let r =
///     try List.assoc lv env.gadt_instances with Not_found -> assert false
///   in
///   let rec add_instance t =
///     let t = repr t in
///     if not (Type_set.mem t !r) then (
///       set_typeset r (Type_set.add t !r);
///       match t.desc with
///       | Tconstr (p, _, memo) -> may add_instance (find_expans Private p !memo)
///       | _ -> ())
///   in
///   add_instance t
/// (* compiler/ml/ctype.ml:770-774, copy *)
///         (match env with
///         | Some env when Env.has_local_constraints env -> (
///           match Env.gadt_instance_level env ty with
///           | Some lv -> Env.add_gadt_instances env lv [t]
///           | None -> ())
///         | _ -> ());
/// ```
///
/// A generation of `Checker::marks` is held over a member of the set and
/// over a node that is no member; `add_instance_chain` marks the member
/// and adds the other node, and `copy_in` marks a member it copies: both
/// marks are the walk's afterwards.
///
/// Bodies: `add_instance_chain`, `copy_in`.
///
/// Reaches: R3h, R3s.
#[test]
fn the_marks_of_a_walk_survive_an_addition_to_an_instance_set() {
    let mut c = case_checker(Mode::Success);
    let (y, _) = used_at_int(&mut c);
    let member = c.g.repr(y);
    assert_eq!(c.instance_level(member), CASE);
    let other = constr(&mut c, INT, &[]);
    assert_eq!(c.instance_level(other), 0);
    let walk = c.fresh_marks();
    c.marks[member.0 as usize] = walk;
    c.marks[other.0 as usize] = walk;
    c.add_instance_chain(CASE, other);
    assert_eq!(c.instance_level(other), CASE);
    assert_eq!(c.marks[member.0 as usize], walk, "a member of the set");
    assert_eq!(
        c.marks[other.0 as usize], walk,
        "the first node of the chain"
    );
    // The copy with the environment: the source of a copied member.
    let pair = tuple(&mut c, &[y, y]);
    c.g.level = CASE;
    c.generalize(pair);
    let source = c.g.repr(y);
    assert_eq!(c.instance_level(source), CASE);
    let walk = c.fresh_marks();
    c.marks[source.0 as usize] = walk;
    let copied = c.copy_in(pair);
    let copied = c.g.repr(copied);
    let first = c.g.repr(c.g.lists[c.g.nodes[copied.0 as usize].b as usize]);
    assert_ne!(first, source);
    assert_eq!(c.instance_level(first), CASE);
    assert_eq!(c.marks[source.0 as usize], walk, "a member that was copied");
}

/// [`case_checker`] with the equation `n0 := (int => n0)` in place of
/// `n0 := int`: pattern mode adds an equation that names its type below
/// an arrow at the top (the arrow is not searched while not strict,
/// `| _ -> if strict then ...`, compiler/ml/ctype.ml:1525-1529).
fn arrow_case_checker() -> Checker {
    let mut c = pattern_checker(Mode::Success);
    c.g.level = CASE;
    c.enter_instance_scope(CASE);
    let (n0, inner, int) = (
        constr(&mut c, N0, &[]),
        constr(&mut c, N0, &[]),
        constr(&mut c, INT, &[]),
    );
    let destination = arrow(&mut c, &[int], inner);
    assert!(
        c.unify_pattern(&mut Fresh::default(), CASE, true, true, n0, destination)
            .is_ok()
    );
    assert_eq!(c.equations.len(), 1);
    c.g.level = CASE + 1;
    c
}

/// `lower_args` stops at an arrow it saw, also when the arrow is a
/// member of an instance set that each expansion adds the chain to:
///
/// ```text
/// (* compiler/ml/typecore.ml:2503-2512 *)
/// let rec lower_args env seen ty_fun =
///   let ty = expand_head env ty_fun in
///   if List.memq ty seen then ()
///   else
///     match ty.desc with
///     | Tarrow (params, ty_fun) ->
///       List.iter
///         (fun ({typ} : Types.arg) ->
///           try unify_var env (newvar ()) typ with Unify _ -> assert false)
///         params;
///       lower_args env (ty :: seen) ty_fun
///     | _ -> ()
/// ```
///
/// Under `n0 := (int => n0)` a node of `n0` expands, under tracing, to
/// an arrow whose result is that node again (`find_repr`, ctype.ml:720,
/// 782), and the arrow joins the set of [`CASE`] (ctype.ml:1226-1227);
/// `expand_head` then adds the chain of the node (ctype.ml:1271-1276).
/// The second turn of the walk meets the same arrow, which is in `seen`:
/// the walk returns after two turns and two expansions.
///
/// Bodies: `add_instance_chain` (through `expanded_instance`),
/// `subst_traced`, `inherit_own`, `find_own_expansion`.
///
/// Reaches: R3h, R3s.
#[test]
fn lower_args_stops_at_an_arrow_it_saw_when_the_arrow_is_a_member() {
    let mut c = arrow_case_checker();
    let node = constr(&mut c, N0, &[]);
    let count = steps::scope(|| c.lower_args(node));
    // The node was expanded under tracing: it joined the set with its
    // expansion (ctype.ml:1227).
    let node = c.g.repr(node);
    assert_eq!(c.instance_level(node), CASE);
    assert_eq!(c.gadt & GADT_TRACING, 0);
    // Two turns, each one expansion (the second a memo hit) and its
    // chain over a set of a few members: no third turn.
    assert!(count <= 40, "{count}");
}

/// `non_recursive_abbrev` keeps a node on the way when the head its
/// expansion reaches is a member of an instance set, so that the node,
/// met again below its own expansion, is skipped:
///
/// ```text
/// (* compiler/ml/ctype.ml:1503-1511, local_non_recursive_abbrev *)
/// let rec local_non_recursive_abbrev strict visited env p ty =
///   let ty = repr ty in
///   if not (List.memq ty visited) then
///     match ty.desc with
///     | Tconstr (p', args, _abbrev) -> (
///       if Path.same p p' then raise Occur;
///       if (not strict) && is_contractive env p' then ()
///       else
///         let visited = ty :: visited in
///         try
///           (* try expanding, since [p] could be hidden *)
///           local_non_recursive_abbrev strict visited env p
///             (try_expand_head try_expand_once_opt env ty)
/// ```
///
/// Under `n0 := (int => n0)`, `k2<int, (t, int, ..., int)>` with `t` a
/// node of `n0`, the second parameter of `k2` constrained (strict, as
/// `a_type_on_the_way_is_skipped_whatever_its_strictness` builds its
/// witnesses), and a source type that occurs nowhere (`n1`): `t` is
/// entered strictly and put on the way; its expansion is an arrow that
/// joins the set of [`CASE`], and `t` with it (ctype.ml:1226-1227,
/// 1271-1276); the arrow is entered strictly, and its result is `t`
/// again, on the way: skipped. The answer is "not recursive", and the
/// walk is one step a node of the tuple: the steps at 1,000 and 10,000
/// `int`s are in a linear relation.
///
/// Bodies: `add_instance_chain` (through `expanded_instance`),
/// `subst_traced`, `inherit_own`.
///
/// Reaches: R3h, R3s.
#[test]
fn a_type_on_the_way_stays_on_the_way_when_its_expansion_joins_a_set() {
    let run = |n: u32| {
        let mut c = arrow_case_checker();
        c.types.constrained_bits = vec![0; K2 as usize + 1];
        c.types.constrained_bits[K2 as usize] = 2;
        let t = constr(&mut c, N0, &[]);
        let mut elements = vec![t];
        for _ in 0..n {
            let int = constr(&mut c, INT, &[]);
            elements.push(int);
        }
        let int = constr(&mut c, INT, &[]);
        let second = tuple(&mut c, &elements);
        let ty = constr(&mut c, K2, &[int, second]);
        let mut answer = Ok(false);
        let count = steps::scope(|| answer = c.non_recursive_abbrev(N1, ty));
        assert_eq!(answer, Ok(true));
        assert!(c.frames.is_empty());
        assert_eq!(c.gadt & GADT_TRACING, 0);
        let t = c.g.repr(t);
        assert_eq!(c.instance_level(t), CASE);
        count
    };
    let (small, large) = (run(1_000), run(10_000));
    assert!(small >= 1_000, "{small}");
    assert!(large <= 11 * small, "{small} {large}");
}

// ---------------------------------------------------------------------
// R3i: `moregeneral`, `equal`, `matches` (CHECKER_REWRITE 8.12).
// ---------------------------------------------------------------------

use super::expand::PRIVATE;

/// `expand_head_rigid` is the PUBLIC expansion, with rigid variants and
/// with the chain of GADT instances:
///
/// ```text
/// (* compiler/ml/ctype.ml:3180-3185 *)
/// let expand_head_rigid env ty =
///   let old = !(rigid_variants ()) in
///   rigid_variants () := true;
///   let ty' = expand_head env ty in
///   rigid_variants () := old;
///   ty'
/// (* compiler/ml/ctype.ml:1283-1289, expand_head: try_expand_safe, the
///    public expansion *)
/// (* compiler/ml/ctype.ml:1271-1276, try_expand_head *)
///   (match Env.gadt_instance_level env ty' with
///   | None -> ()
///   | Some lv -> Env.add_gadt_instance_chain env lv ty);
/// ```
///
/// Since R3b [`ExpandMode::Rigid`] expanded private abbreviations
/// (`matches!(mode, Opt | Rigid)`); corrected in the tenth skeleton turn
/// (8.6, decision 113). (a) `type myint = private int`: `Rigid` leaves the
/// node, `Opt` expands it, and the flag `rigid_variants` is what it was
/// after the call. (b) Under the equation `n0 := int` a node whose
/// expansion is a member of the case's set joins that set when it is
/// expanded in `Rigid`, as in `Safe`
/// (`expanding_a_head_into_a_set_adds_the_chain_whatever_the_flag`).
/// Fails without the correction: (a) reads `INT` for the rigid head.
#[test]
fn the_rigid_expansion_is_public_and_adds_the_chain() {
    let mut c = checker(Mode::Success);
    c.types.rows[MYINT as usize].flags = PRIVATE;
    let node = constr(&mut c, MYINT, &[]);
    assert_eq!(c.expand_head(node, ExpandMode::Rigid).unwrap(), node);
    assert!(!c.extras.rigid_variants);
    let public = constr(&mut c, A, &[]);
    let head = c.expand_head(public, ExpandMode::Rigid).unwrap();
    assert_eq!(path(&mut c, head), INT);
    let head = c.expand_head(node, ExpandMode::Opt).unwrap();
    assert_eq!(path(&mut c, head), INT);

    let mut c = case_checker(Mode::Success);
    used_at_int(&mut c);
    let z = constr(&mut c, N0, &[]);
    let first = c.traced(|c| c.expand_head(z, ExpandMode::Unif)).unwrap();
    let fresh = constr(&mut c, MYINT, &[]);
    c.memorize(fresh, first, false);
    assert_eq!(c.instance_level(fresh), 0);
    assert_eq!(c.expand_head(fresh, ExpandMode::Rigid).unwrap(), first);
    assert_eq!(c.instance_level(fresh), CASE);
    assert!(!c.extras.rigid_variants);
}

/// `moregeneral` instantiates the variables `may_instantiate` allows and
/// no other, and takes no snapshot.
///
/// ```text
/// (* compiler/ml/ctype.ml:2917-2919 *)
/// let may_instantiate inst_nongen t1 =
///   if inst_nongen then t1.level <> generic_level - 1
///   else t1.level = generic_level
/// (* compiler/ml/ctype.ml:2930-2933, moregen *)
///         | Tvar _, _ when may_instantiate inst_nongen t1 ->
///           moregen_occur env t1.level t2;
///           occur env t1 t2;
///           link_type t1 t2
/// (* compiler/ml/ctype.ml:2901, moregen_occur *)
///       if is_Tvar ty && ty.level >= generic_level - 1 then raise Occur;
/// ```
///
/// Witnesses, schemes built generic by hand: (1) `'a => 'a` is more
/// general than `int => int` and not the other way round (a value
/// description against its interface, includecore.ml:47; the programs
/// `moregeneral_ok` and `moregeneral_bad` of 8.12, with OCaml's output
/// there). (2)
/// `'a => 'b` is more general than `'c => 'c`, and `'c => 'c` is not
/// more general than `'a => 'b`: the second `'c` is a link by then. (3)
/// A weak variable `w` (level 2) in the pattern `w => w`: without
/// `inst_nongen` it is not instantiated (`false`, `w` still a
/// variable); with it, `w` is linked to the subject's `int` and STAYS
/// linked after the call: no speculation (ctype.ml:3100-3120 has no
/// snapshot). (4) With `inst_nongen` a weak variable is not instantiated
/// to a type that holds a generic variable of the subject (`raise
/// Occur`): `false`. The level is what it was after every call, and no
/// frame, scope or trace entry is left.
///
/// Bodies: `moregeneral`, `duplicate_type`, `moregen`, `relate_run`,
/// `relate_frames` (Pair), `moregen_pair` (arms 1, 2 and 5),
/// `moregen_occur` (the walk, the clash, the skipped walk),
/// `relate_children` (arrows).
///
/// Reaches: R3i.
#[test]
fn moregeneral_instantiates_what_may_be_and_keeps_its_links() {
    let mut c = checker(Mode::Explain);
    let identity = |c: &mut Checker| {
        let a = var_at(c, GENERIC);
        arrow_at(c, GENERIC, &[a], a)
    };
    let ints = |c: &mut Checker| {
        let (i, j) = (constr_at(c, GENERIC, INT, &[]), constr_at(c, GENERIC, INT, &[]));
        arrow_at(c, GENERIC, &[i], j)
    };
    let (general, special) = (identity(&mut c), ints(&mut c));
    let level = c.g.level;
    assert!(c.moregeneral(&mut NoOutside, false, general, special));
    assert!(!c.moregeneral(&mut NoOutside, false, special, general));
    let (a, b) = (var_at(&mut c, GENERIC), var_at(&mut c, GENERIC));
    let two = arrow_at(&mut c, GENERIC, &[a], b);
    assert!(c.moregeneral(&mut NoOutside, false, two, general));
    assert!(!c.moregeneral(&mut NoOutside, false, general, two));
    // The schemes themselves are untouched: every link went to a copy.
    assert_eq!((c.g.repr(a), c.g.repr(b)), (a, b));
    // A weak variable.
    let w = var_at(&mut c, 2);
    let weak = arrow_at(&mut c, 2, &[w], w);
    assert!(!c.moregeneral(&mut NoOutside, false, weak, special));
    assert_eq!(c.g.repr(w), w);
    assert!(c.moregeneral(&mut NoOutside, true, weak, special));
    assert_eq!(path(&mut c, w), INT);
    let w = var_at(&mut c, 2);
    let weak = arrow_at(&mut c, 2, &[w], w);
    assert!(!c.moregeneral(&mut NoOutside, true, weak, general));
    assert_eq!(c.g.repr(w), w);
    assert_eq!((c.g.level, c.frames.len(), c.scopes.len(), c.trace.len()), (level, 0, 0, 0));
}

/// `equal` with and without a renaming, and what it leaves.
///
/// ```text
/// (* compiler/ml/ctype.ml:3205-3211, eqtype *)
///         | Tvar _, Tvar _ when rename -> (
///           try
///             normalize_subst subst;
///             if List.assq t1 !subst != t2 then raise (Unify [])
///           with Not_found ->
///             if List.exists (fun (_, t) -> t == t2) !subst then raise (Unify []);
///             subst := (t1, t2) :: !subst)
/// (* compiler/ml/ctype.ml:3357-3365: the snapshot restored on every exit *)
/// ```
///
/// Witnesses: `('a, 'b)` and `('c, 'd)` are equal up to a renaming and
/// not without one; `('a, 'a)` and `('c, 'd)` are not (a key has one
/// partner), nor `('a, 'b)` and `('c, 'c)` (a partner has one key);
/// `myint` equals `int` (the public abbreviation expands); a private
/// abbreviation does not equal its manifest (`expand_head_rigid` is
/// public: a type declaration against its manifest, includecore.ml:
/// 157, in `type_manifest`; `equal_ok` and `equal_bad` of 8.12); two lists of
/// different lengths are not equal. After every
/// call the nodes that existed before it are what they were (the
/// expansions are undone), and no frame, scope or trace entry is left.
///
/// Bodies: `equal`, `relate_run`, `relate_frames`, `eqtype_pair` (all
/// five arms), `rename_pair` (the three outcomes), `relate_children`.
///
/// Reaches: R3i.
#[test]
fn equal_renames_bijectively_and_restores() {
    let mut c = checker(Mode::Explain);
    let pair = |c: &mut Checker, same: bool| {
        let a = var_at(c, GENERIC);
        let b = if same { a } else { var_at(c, GENERIC) };
        tuple_at(c, GENERIC, &[a, b])
    };
    let (ab, cd, aa, cc) = (pair(&mut c, false), pair(&mut c, false), pair(&mut c, true), pair(&mut c, true));
    let myint = constr_at(&mut c, GENERIC, MYINT, &[]);
    let int = constr_at(&mut c, GENERIC, INT, &[]);
    let before = c.g.nodes.clone();
    assert!(c.equal(&mut NoOutside, true, &[ab], &[cd]));
    assert!(!c.equal(&mut NoOutside, false, &[ab], &[cd]));
    assert!(c.equal(&mut NoOutside, false, &[ab], &[ab]));
    assert!(!c.equal(&mut NoOutside, true, &[aa], &[cd]));
    assert!(!c.equal(&mut NoOutside, true, &[ab], &[cc]));
    assert!(c.equal(&mut NoOutside, true, &[aa], &[cc]));
    assert!(c.equal(&mut NoOutside, true, &[ab, aa], &[cd, cc]));
    assert!(!c.equal(&mut NoOutside, true, &[ab, ab], &[cd, cc]));
    assert!(!c.equal(&mut NoOutside, true, &[ab], &[cd, cc]));
    assert!(c.equal(&mut NoOutside, false, &[myint], &[int]));
    assert_eq!(c.g.nodes[..before.len()], before[..]);
    // The expansion above wrote nothing that is logged, so the memo of
    // `myint` is still there (`backtrack` cleans the memos only after a
    // logged change, compiler/ml/btype.ml:776-779): forget it by hand
    // before the declaration is changed under the test.
    assert_ne!(c.memo.live, 0);
    c.cleanup_abbrev();
    c.types.rows[MYINT as usize].flags = PRIVATE;
    assert!(!c.equal(&mut NoOutside, false, &[myint], &[int]));
    assert_eq!(c.g.nodes[..before.len()], before[..]);
    assert_eq!((c.frames.len(), c.scopes.len(), c.trace.len(), c.saved.len()), (0, 0, 0, 0));
}

/// `matches` unifies without instantiating a variable of its first
/// argument, and restores.
///
/// ```text
/// (* compiler/ml/ctype.ml:3163-3175 *)
/// let matches env ty ty' =
///   let snap = snapshot () in
///   let vars = rigidify ty in
///   cleanup_abbrev ();
///   let ok =
///     try
///       unify env ty ty';
///       all_distinct_vars env vars
///     with Unify _ -> false
///   in
///   backtrack snap;
///   ok
/// ```
///
/// Witnesses: `('a, 'b)` matches `('c, 'd)` (its variables stay two
/// distinct variables) and does not match `('c, 'c)` (two of them
/// become one) or `(int, 'd)` (one is instantiated); `(int, int)`
/// matches `('c, 'd)`: the variables of the SECOND argument may be
/// instantiated. The constraint of a type parameter that would
/// instantiate it is refused this way (typedecl.ml:815; `matches_bad`
/// of 8.12, with OCaml's output). After every call every node
/// is what it was, in both modes, and `unexplained_failure` is not set.
///
/// Bodies: `matches`, `rigidify` (variables), `all_distinct_vars` (both
/// passes, both refusals).
///
/// Reaches: R3i.
#[test]
fn matches_instantiates_nothing_of_its_first_argument() {
    for mode in [Mode::Success, Mode::Explain] {
        let mut c = checker(mode);
        let pair = |c: &mut Checker, same: bool| {
            let a = var_at(c, 2);
            let b = if same { a } else { var_at(c, 2) };
            tuple_at(c, 2, &[a, b])
        };
        let (ab, cd, cc) = (pair(&mut c, false), pair(&mut c, false), pair(&mut c, true));
        let (i, d) = (constr_at(&mut c, 2, INT, &[]), var_at(&mut c, 2));
        let int_d = tuple_at(&mut c, 2, &[i, d]);
        let (i, j) = (constr_at(&mut c, 2, INT, &[]), constr_at(&mut c, 2, INT, &[]));
        let ints = tuple_at(&mut c, 2, &[i, j]);
        let before = c.g.nodes.clone();
        assert!(c.matches(&mut NoOutside, ab, cd));
        assert!(!c.matches(&mut NoOutside, ab, cc));
        assert!(!c.matches(&mut NoOutside, ab, int_d));
        assert!(c.matches(&mut NoOutside, ints, cd));
        assert!(c.matches(&mut NoOutside, cc, ab));
        assert_eq!(c.g.nodes[..before.len()], before[..], "{mode:?}");
        assert!(!c.unexplained_failure);
        assert_eq!((c.frames.len(), c.trace.len(), c.rigid_vars.len()), (0, 0, 0));
    }
}

/// `rigidify` makes a row that ends in a variable a fixed one, so that
/// `matches` does not let it gain a tag.
///
/// ```text
/// (* compiler/ml/ctype.ml:3132-3143, rigidify_rec *)
///     | Tvariant row ->
///       let row = row_repr row in
///       let more = repr row.row_more in
///       (if is_Tvar more && not (row_fixed row) then
///          let more' = newty2 more.level more.desc in
///          let row' =
///            {row with row_fixed = true; row_fields = []; row_more = more'}
///          in
///          link_type more (newty2 ty.level (Tvariant row')));
///       iter_row (rigidify_rec vars) row;
///       (* only consider the row variable if the variant is not static *)
///       if not (static_row row) then rigidify_rec vars (row_more row)
/// ```
///
/// Witnesses: the open row `[> #A]` matches another `[> #A]` and does
/// not match `[> #A | #B]` (it would gain `#B`, and its row is fixed).
/// After each call the row variable is a variable again and the nodes
/// that existed before are what they were.
///
/// Bodies: `rigidify` (the row arm, the link), `row_children`,
/// `all_distinct_vars`.
///
/// Reaches: R3f, R3i.
#[test]
fn matches_does_not_let_a_row_gain_a_tag() {
    let mut c = checker(Mode::Success);
    let open = |c: &mut Checker, tags: &[(&str, Tag)]| {
        let more = var_at(c, 2);
        (variant_at(c, 2, tags, more, false, NONE), more)
    };
    let (a1, more1) = open(&mut c, &[("A", Tag::Present(None))]);
    let (a2, _) = open(&mut c, &[("A", Tag::Present(None))]);
    let (ab, _) = open(&mut c, &[("A", Tag::Present(None)), ("B", Tag::Present(None))]);
    let before = c.g.nodes.clone();
    assert!(c.matches(&mut NoOutside, a1, a2));
    assert!(!c.matches(&mut NoOutside, a1, ab));
    assert_eq!(c.g.nodes[more1.0 as usize].tag(), VAR);
    assert_eq!(c.g.nodes[..before.len()], before[..]);
}

/// The step relations of R3i, each between n = 1,000 and n = 10,000 (a
/// linear walk reads at most eleven times the steps), and a shared type
/// that only the pair table keeps linear.
///
/// 1. `equal` with `rename` of two tuples of n distinct variables: the
///    loop of `relate_frames` and n calls of `rename_pair`, whose table
///    is O(1) a pair where OCaml's `List.assq` and `List.exists` scan
///    (ctype.ml:3208-3210).
/// 2. `equal` of two chains n deep (`chain`): no machine stack, 16
///    bytes of frame a level.
/// 3. `matches` of a tuple of n variables against another: the walk of
///    `rigidify` and the two passes of `all_distinct_vars`, where
///    OCaml's `List.memq` scans (ctype.ml:3157).
/// 4. `moregeneral` of a tuple of n generic variables against a tuple
///    of n `int`: `duplicate_type`, the loop, n links.
/// 5. `equal` of `d(40)` with a copy of it, `d(k) = (d(k-1), d(k-1))`
///    sharing its one child: 41 pairs with the table of pairs
///    (`Type_pairs`, ctype.ml:3220-3222), two frames each and the
///    restore, and 2^40 without: at most 500 steps.
///
/// Bodies: every body of the slice that has a loop over pairs or
/// variables; the loops over the fields and tags of rows are run wide
/// by `relations_over_ten_thousand_fields_and_tags`.
///
/// Reaches: R3i.
#[test]
fn relations_at_ten_thousand() {
    fn wide_vars(c: &mut Checker, n: u32, level: u32) -> Ty {
        let vars: Vec<Ty> = (0..n).map(|_| var_at(c, level)).collect();
        tuple_at(c, level, &vars)
    }
    let run = |n: u32| -> [u64; 4] {
        let mut c = checker(Mode::Success);
        let (l, r) = (wide_vars(&mut c, n, GENERIC), wide_vars(&mut c, n, GENERIC));
        let renamed = steps::scope(|| assert!(c.equal(&mut NoOutside, true, &[l], &[r])));
        let (l, r) = (chain(&mut c, n), chain(&mut c, n));
        let deep = steps::scope(|| assert!(c.equal(&mut NoOutside, false, &[l], &[r])));
        let (l, r) = (wide_vars(&mut c, n, 2), wide_vars(&mut c, n, 2));
        let matched = steps::scope(|| assert!(c.matches(&mut NoOutside, l, r)));
        let general = wide_vars(&mut c, n, GENERIC);
        let ints: Vec<Ty> = (0..n).map(|_| constr_at(&mut c, GENERIC, INT, &[])).collect();
        let special = tuple_at(&mut c, GENERIC, &ints);
        let more = steps::scope(|| assert!(c.moregeneral(&mut NoOutside, false, general, special)));
        [renamed, deep, matched, more]
    };
    let (small, large) = (run(1_000), run(10_000));
    for (at, (s, l)) in small.iter().zip(large).enumerate() {
        assert!(l <= s * 11, "shape {at}: {s} steps at 1,000, {l} at 10,000");
        assert!(*s >= 1_000, "shape {at} is vacuous: {s}");
    }
    // 5. Sharing.
    let mut c = checker(Mode::Success);
    let shared = |c: &mut Checker| {
        let mut ty = constr_at(c, GENERIC, INT, &[]);
        for _ in 0..40 {
            ty = tuple_at(c, GENERIC, &[ty, ty]);
        }
        ty
    };
    let (l, r) = (shared(&mut c), shared(&mut c));
    let count = steps::scope(|| assert!(c.equal(&mut NoOutside, false, &[l], &[r])));
    assert!(count <= 500, "{count}");
}

/// The loops of R3i over the fields of an object and the tags of a row,
/// each between n = 1,000 and n = 10,000 (the names are sorted: at most
/// fourteen times the steps).
///
/// 1. `equal` of two closed objects of n fields listed in opposite
///    orders: `relate_fields` (one merge step a field) and n
///    `relate_field` frames.
/// 2. `moregeneral` of an open object of no field against a closed one
///    of n: `relate_fields` builds n fields for the pattern's rest
///    (`build_fields`, ctype.ml:2998-2999).
/// 3. `equal` of two closed rows of n present tags in opposite orders:
///    `eqtype_row`.
/// 4. `moregeneral` of the open row `[> ]` (a generic row variable)
///    against a closed row of n tags: `moregen_row` builds one node for
///    the n tags the pattern lacks (ctype.ml:3061-3064).
/// 5. `matches` of a row of n tags, each with a variable as its
///    argument, against a copy of it: `rigidify` through
///    `row_children`.
///
/// Reaches: R3e, R3f, R3i.
#[test]
fn relations_over_ten_thousand_fields_and_tags() {
    let labels = |prefix: &str, n: u32| -> Vec<String> { (0..n).map(|at| format!("{prefix}{at:05}")).collect() };
    let run = |n: u32| -> [u64; 5] {
        let mut c = checker(Mode::Success);
        c.g.level = GENERIC;
        let int = constr_at(&mut c, GENERIC, INT, &[]);
        let names = labels("f", n);
        let forward: Vec<(&str, bool, Ty)> = names.iter().map(|label| (label.as_str(), false, int)).collect();
        let backward: Vec<(&str, bool, Ty)> = forward.iter().rev().copied().collect();
        let (nil1, nil2) = (nil_at(&mut c, GENERIC), nil_at(&mut c, GENERIC));
        let (left, _) = obj(&mut c, &backward, nil1);
        let (right, _) = obj(&mut c, &forward, nil2);
        let fields = steps::scope(|| assert!(c.equal(&mut NoOutside, false, &[left], &[right])));
        let rest = var_at(&mut c, GENERIC);
        let (open, _) = obj(&mut c, &[], rest);
        let built = steps::scope(|| assert!(c.moregeneral(&mut NoOutside, false, open, right)));
        let names = labels("t", n);
        let forward: Vec<(&str, Tag)> = names.iter().map(|l| (l.as_str(), Tag::Present(None))).collect();
        let backward: Vec<(&str, Tag)> = forward.iter().rev().copied().collect();
        let (rm1, rm2) = (var_at(&mut c, GENERIC), var_at(&mut c, GENERIC));
        let left = variant_at(&mut c, GENERIC, &backward, rm1, true, NONE);
        let right = variant_at(&mut c, GENERIC, &forward, rm2, true, NONE);
        let tags = steps::scope(|| assert!(c.equal(&mut NoOutside, false, &[left], &[right])));
        let more = var_at(&mut c, GENERIC);
        let open = variant_at(&mut c, GENERIC, &[], more, false, NONE);
        let gained = steps::scope(|| assert!(c.moregeneral(&mut NoOutside, false, open, right)));
        c.g.level = 2;
        let with_vars = |c: &mut Checker| {
            let tags: Vec<(&str, Tag)> = names.iter().map(|l| (l.as_str(), Tag::Present(Some(var_at(c, 2))))).collect();
            let more = var_at(c, 2);
            variant_at(c, 2, &tags, more, false, NONE)
        };
        let (left, right) = (with_vars(&mut c), with_vars(&mut c));
        let rigid = steps::scope(|| assert!(c.matches(&mut NoOutside, left, right)));
        [fields, built, tags, gained, rigid]
    };
    let (small, large) = (run(1_000), run(10_000));
    for (at, (s, l)) in small.iter().zip(large).enumerate() {
        assert!(l <= s * 14, "shape {at}: {s} steps at 1,000, {l} at 10,000");
        assert!(*s >= 1_000, "shape {at} is vacuous: {s}");
    }
}

/// The copy `moregeneral` makes of its subject shares the references of
/// a row whose row variable it shares, so that a field of the pattern
/// joined to a field of the copy is joined to the subject's own field.
///
/// ```text
/// (* compiler/ml/subst.ml:191-213, typexp_rec, a variant *)
///             let dup =
///               s.for_saving || more.level = generic_level || static_row row
///               || match more.desc with Tconstr _ -> true | _ -> false
///             ...
///             let row = copy_row (typexp_rec s) true row (not dup) more' in
/// (* compiler/ml/btype.ml:374, copy_row *)
///           let e = if keep then e else ref None in
/// (* compiler/ml/ctype.ml:3067-3070, moregen_row *)
///           | Reither (c1, tl1, _, e1), Reither (c2, tl2, m2, e2) ->
///             if e1 != e2 then (
///               if c1 && not c2 then raise (Unify []);
///               set_row_field e1 (Reither (c2, [], m2, e2));
/// ```
///
/// Witness (generated seeds 16000113, 20000085 and 81000256 of the
/// relation plans, which differed from today's checker until the
/// correction): pattern and subject are two nodes of `[< #B(int)]`, not
/// generic, each over its own row variable. `moregeneral` with
/// `inst_nongen` answers `true`, and afterwards the field `#B` of the
/// pattern ends in the unresolved reference the field of the SUBJECT
/// ends in (`e2` is the subject's own: `keep`). Fails on the first
/// prototype, whose `duplicate_type` restored its speculation after the
/// pass that opens the source row: the subject was unopened again and
/// `e2` was a reference only the copy held.
///
/// Bodies: `duplicate_type` (the order of the restore and the pass),
/// `moregen_row` (`may_inst`), `moregen_row_field` (the `Reither` arm).
///
/// Reaches: R3f, R3n, R3i.
#[test]
fn the_copy_of_the_subject_shares_the_references_of_its_rows() {
    let mut c = checker(Mode::Success);
    let row = |c: &mut Checker| {
        let (int, more) = (constr_at(c, 2, INT, &[]), var_at(c, 2));
        variant_at(c, 2, &[("B", Tag::Either(false, Some(int), false))], more, true, NONE)
    };
    let (pattern, subject) = (row(&mut c), row(&mut c));
    assert!(c.moregeneral(&mut NoOutside, true, pattern, subject));
    let end = |c: &mut Checker, ty: Ty| {
        let (fields, _, _) = read_row(c, ty);
        assert_eq!(fields.len(), 1);
        assert!(matches!(fields[0].1.kind, RowFieldKind::Either { .. }));
        fields[0].1.end
    };
    let (e1, e2) = (end(&mut c, pattern), end(&mut c, subject));
    assert_ne!(e2, Ty(NONE), "the subject's row was opened to share its reference");
    assert_eq!(e1, e2);
}

// ---------------------------------------------------------------------------
// R3j: subtyping (CHECKER_REWRITE.md, section 8.13).
// ---------------------------------------------------------------------------

use super::relate::{Change, Coercion, Constraint, Enlarged};

/// A new abstract type whose declaration the table has, with one byte of
/// `Variance.get_upper` a parameter (`expand::MAY_POS`, `MAY_NEG`).
fn declared(c: &mut Checker, upper: &[u8]) -> u32 {
    let index = c.types.rows.len() as u32;
    c.types.rows.push(TypeInfo { manifest: NONE, scope: Scope::NONE, newtype: NONE, arity: upper.len() as u16, flags: 0, reserved: 0 });
    c.types.variances.resize(index as usize, NONE);
    c.types.variances.push(c.types.occurs.len() as u32);
    c.types.occurs.extend_from_slice(upper);
    index
}

/// A new type `type name<params> = body`, public or private.
fn abbreviated(c: &mut Checker, params: &[Ty], body: Ty, private: bool) -> u32 {
    let index = declared(c, &vec![3; params.len()]);
    abbreviation(c, index, params, body);
    if private {
        c.types.rows[index as usize].flags = super::expand::PRIVATE;
    }
    index
}

/// The constraints as pairs of representatives.
fn pairs(c: &mut Checker, out: &Coercion) -> Vec<[Ty; 2]> {
    out.constraints.iter().map(|k| [c.g.repr(k.left), c.g.repr(k.right)]).collect()
}

/// The trace of constraint `at`, outermost first.
fn trace_of(out: &Coercion, at: usize) -> Vec<[Ty; 2]> {
    let mut trace = Vec::new();
    let mut link = out.constraints[at].trace;
    while link != NONE {
        let row = out.links[link as usize];
        trace.push([row.left, row.right]);
        link = row.parent;
    }
    trace.reverse();
    trace
}

/// What every call of `subtype` and `force_subtype` leaves.
fn assert_subtype_left(c: &Checker, out: &Coercion) {
    assert!(c.subtyping.is_empty() && c.frames.is_empty() && c.saved.is_empty() && c.scopes.is_empty());
    assert!(c.subtyped.keys.is_empty(), "the table of pairs is cleared twice (ctype.ml:4213, 4217)");
    assert_eq!(c.scope_floor, 0, "the floor of the scopes is what the entry found");
    assert_eq!((out.quiet, out.held, out.dirty), (0, NONE, false));
    assert!(c.extras.fields.is_empty() && c.extras.row_scratch.is_empty());
}

/// `subtype` collects and `force_subtype` unifies in the order collected
/// (compiler/ml/ctype.ml:3654-3668, 4212-4231):
///
/// ```text
///       | Tvar _, _ | _, Tvar _ ->
///         (trace, t1, t2, !(current_univar_pairs ()), None) :: cstrs
///       | Tarrow (params1, ret1), Tarrow (params2, ret2) when ... ->
///         let cstrs =
///           List.fold_left2
///             (fun cstrs (a1 : Types.arg) (a2 : Types.arg) ->
///               subtype_rec env ((a2.typ, a1.typ) :: trace) a2.typ a1.typ cstrs)
///             cstrs params1 params2
///         in
///         subtype_rec env ((ret1, ret2) :: trace) ret1 ret2 cstrs
/// ```
///
/// Witness: `(a1, b1) => r1` against `(a2, b2) => r2`, six variables.
/// The constraints are `(a2, a1)`, `(b2, b1)`, `(r1, r2)`: the
/// parameters swapped, in order, then the results. Nothing is linked by
/// `subtype`. In `Mode::Explain` the trace of the second is the two
/// arrows, then `(b2, b1)`; in `Mode::Success` no link is kept. Forcing
/// links `a2` to `a1`, `b2` to `b1` and `r1` to `r2` (`unify env t1
/// t2` in the direction of the constraint). A coercion of a variable
/// against `int` is one constraint whose trace is the root pair.
///
/// Bodies: `subtype`, `subtype_frames`, `subtype_pair` (steps 1 to 3),
/// `subtype_link`, `push_subtype`, `constrain`, `force_subtype`.
///
/// Reaches: R3j.
#[test]
fn a_coercion_collects_its_constraints_and_forcing_unifies_them_in_order() {
    for mode in [Mode::Success, Mode::Explain] {
        let mut c = checker(mode);
        let [a1, b1, r1, a2, b2, r2] = [(); 6].map(|()| var(&mut c));
        let left = arrow(&mut c, &[a1, b1], r1);
        let right = arrow(&mut c, &[a2, b2], r2);
        let before = nodes_now(&c);
        let mut out = Coercion::default();
        c.subtype(&mut NoOutside, left, right, &mut out).unwrap();
        assert_eq!(nodes_now(&c), before, "subtype links nothing");
        assert_subtype_left(&c, &out);
        assert_eq!(pairs(&mut c, &out), [[a2, a1], [b2, b1], [r1, r2]]);
        if mode == Mode::Explain {
            assert_eq!(trace_of(&out, 1), [[left, right], [b2, b1]]);
            assert_eq!(trace_of(&out, 2), [[left, right], [r1, r2]]);
        } else {
            assert!(out.links.is_empty());
            assert!(out.constraints.iter().all(|k| k.trace == NONE && k.scopes == NONE));
        }
        c.force_subtype(&mut NoOutside, &out).unwrap();
        assert_subtype_left(&c, &out);
        assert_eq!((c.g.repr(a2), c.g.repr(b2), c.g.repr(r1)), (a1, b1, r2));
        // A variable against a constructor.
        let (x, int) = (var(&mut c), constr(&mut c, INT, &[]));
        c.subtype(&mut NoOutside, x, int, &mut out).unwrap();
        assert_eq!(pairs(&mut c, &out), [[x, int]]);
        if mode == Mode::Explain {
            assert_eq!(trace_of(&out, 0), [[x, int]]);
        }
        // A caller that never forces: nothing is held, and the next call
        // empties the collection.
        c.subtype(&mut NoOutside, int, int, &mut out).unwrap();
        assert!(out.constraints.is_empty());
        assert_eq!(c.g.repr(x), x);
    }
}

/// Two tuples of different lengths are the one error `subtype` itself
/// reports, and a clash of a forced constraint is the other
/// (compiler/ml/ctype.ml:3614-3615, 4103-4107, 4222-4230):
///
/// ```text
/// let subtype_error env trace =
///   raise (Subtype (expand_trace env (List.rev trace), [], None))
/// and subtype_list env trace tl1 tl2 cstrs =
///   if List.length tl1 <> List.length tl2 then subtype_error env trace;
///   List.fold_left2
///     (fun cstrs t1 t2 -> subtype_rec env ((t1, t2) :: trace) t1 t2 cstrs)
///     cstrs tl1 tl2
/// ...
///           try unify_pairs (ref env) t1 t2 pairs
///           with Unify trace ->
///             raise
///               (Subtype
///                  ( expand_trace env (List.rev trace0),
///                    List.tl (List.tl trace),
///                    ctx ))))
/// ```
///
/// Witnesses:
/// - `x => (int, int)` against `y => (int, int, int)`: `Err`; in
///   `Mode::Explain` `subtype_trace` is the two arrows, then the two
///   tuples, and `trace` is empty; in `Mode::Success`
///   `unexplained_failure` is set. The collection is empty: the
///   constraint `(y, x)` made before the error is not kept (no closure
///   is returned).
/// - `(x, (int, string))` against `(y, (z, w))` with `z` linked to
///   `string` before the forcing: the constraints are `(x, y)`, `(int,
///   z)`, `(string, w)`; forcing links `x` to `y` and then clashes at
///   the second: `subtype_trace` is the two outer tuples, the two inner
///   ones, `(int, z)`; `trace` is empty (the unification's one pair is
///   dropped: `List.tl (List.tl trace)`); `x` STAYS linked (no
///   snapshot) and `w` is not linked (the third is not unified).
///
/// Bodies: `subtype` (the error path), `subtype_pair` (step 4),
/// `read_subtype_trace`, `force_subtype` (the clash).
///
/// Reaches: R3j.
#[test]
fn a_tuple_of_another_length_and_a_forced_clash_are_the_two_errors() {
    for mode in [Mode::Success, Mode::Explain] {
        let mut c = checker(mode);
        let (x, y) = (var(&mut c), var(&mut c));
        let ints = [(); 5].map(|()| constr(&mut c, INT, &[]));
        let (short, long) = (tuple(&mut c, &ints[..2]), tuple(&mut c, &ints[2..]));
        let (left, right) = (arrow(&mut c, &[x], short), arrow(&mut c, &[y], long));
        let mut out = Coercion::default();
        assert!(c.subtype(&mut NoOutside, left, right, &mut out).is_err());
        assert_subtype_left(&c, &out);
        assert!(out.constraints.is_empty());
        if mode == Mode::Explain {
            assert_eq!(c.subtype_trace, [[left, right], [short, long]]);
            assert!(c.trace.is_empty() && !c.unexplained_failure);
        } else {
            assert!(c.subtype_trace.is_empty() && c.unexplained_failure);
        }

        let mut c = checker(mode);
        let [x, y, z, w] = [(); 4].map(|()| var(&mut c));
        let (int, string) = (constr(&mut c, INT, &[]), constr(&mut c, STRING, &[]));
        let (inner1, inner2) = (tuple(&mut c, &[int, string]), tuple(&mut c, &[z, w]));
        let (left, right) = (tuple(&mut c, &[x, inner1]), tuple(&mut c, &[y, inner2]));
        c.subtype(&mut NoOutside, left, right, &mut out).unwrap();
        assert_eq!(pairs(&mut c, &out), [[x, y], [int, z], [string, w]]);
        let other = constr(&mut c, STRING, &[]);
        c.unify(&mut NoOutside, z, other).unwrap();
        assert!(c.force_subtype(&mut NoOutside, &out).is_err());
        assert_subtype_left(&c, &out);
        assert_eq!((c.g.repr(x), c.g.repr(w)), (y, w));
        if mode == Mode::Explain {
            assert_eq!(c.subtype_trace, [[left, right], [inner1, inner2], [int, z]]);
            assert!(c.trace.is_empty(), "{:?}", c.trace);
        } else {
            assert!(c.unexplained_failure);
        }
    }
}

/// The arguments of two constructors of one type are related by the
/// declaration's variance (compiler/ml/ctype.ml:3679-3704, quoted at
/// `Checker::subtype_constr`), and the pairs a dropped walk visited stay
/// in the table (3648-3652: `Type_pairs.add (subtypes ()) (t1, t2) ()`,
/// which nothing takes back).
///
/// Witnesses, with `co<+'a>`, `contra<-'a>`, `inv<'a>`, `unused<'a>`
/// and `box<'a>`, a type whose declaration the table does not have:
/// - `co<x>` against `co<y>`: the constraint `(x, y)` under the trace
///   of the two constructors, then `(x, y)`.
/// - `contra<x>` against `contra<y>`: `(y, x)`.
/// - `unused<x>` against `unused<y>`: nothing.
/// - `box<x>` against `box<y>`: the two constructors themselves
///   (`with Not_found`).
/// - `inv<x>` against `inv<y>`: ONE constraint of two new tuples of one
///   element, `(x)` and `(y)`, under the trace of the two constructors
///   only; two nodes are made, no more.
/// - `inv<int>` against `inv<int>` (two nodes of `int`): nothing, both
///   directions are empty.
/// - `inv<inv<x>>` against `inv<inv<y>>`: one constraint, of `(inv<x>)`
///   and `(inv<y>)`: the inner test made a constraint of the outer's
///   dropped list, and no node of its own (two nodes are made).
/// - `(inv<p>, p)` against `(inv<q>, q)` with `p = (x, int)` and `q =
///   (y, int)`: only the constraint of `(p)` and `(q)`: the first
///   direction of the test visited `(p, q)`, so the second element is
///   found in the table and nothing is collected for it.
/// - `(p, inv<p>)` against `(q, inv<q>)`: `(x, y)`, then the constraint
///   of `(p)` and `(q)`: the first direction finds `(p, q)` in the
///   table and is empty, the second walks `(q, p)` and is not.
///
/// Bodies: `subtype_constr`, `subtype_frames` (`Invariant`, `Back`,
/// `Close`), `subtype_close`, `constrain` (quiet).
///
/// Reaches: R3j.
#[test]
fn the_arguments_of_a_constructor_follow_its_variance() {
    use super::expand::{MAY_NEG, MAY_POS};
    for mode in [Mode::Success, Mode::Explain] {
        let mut c = checker(mode);
        let co = declared(&mut c, &[MAY_POS]);
        let contra = declared(&mut c, &[MAY_NEG]);
        let inv = declared(&mut c, &[MAY_POS | MAY_NEG]);
        let unused = declared(&mut c, &[0]);
        let mut out = Coercion::default();
        let run = |c: &mut Checker, out: &mut Coercion, ty: u32| {
            let (x, y) = (var(c), var(c));
            let (left, right) = (constr(c, ty, &[x]), constr(c, ty, &[y]));
            c.subtype(&mut NoOutside, left, right, out).unwrap();
            assert_subtype_left(c, out);
            (x, y, left, right)
        };
        let (x, y, left, right) = run(&mut c, &mut out, co);
        assert_eq!(pairs(&mut c, &out), [[x, y]]);
        if mode == Mode::Explain {
            assert_eq!(trace_of(&out, 0), [[left, right], [x, y]]);
        }
        let (x, y, ..) = run(&mut c, &mut out, contra);
        assert_eq!(pairs(&mut c, &out), [[y, x]]);
        run(&mut c, &mut out, unused);
        assert!(out.constraints.is_empty());
        let (_, _, left, right) = run(&mut c, &mut out, BOX);
        assert_eq!(pairs(&mut c, &out), [[left, right]]);

        let nodes = c.g.nodes.len();
        let (x, y, left, right) = run(&mut c, &mut out, inv);
        assert_eq!(c.g.nodes.len(), nodes + 6, "two variables, two constructors, two tuples");
        let [[l, r]] = pairs(&mut c, &out)[..] else { panic!("{:?}", out.constraints) };
        for (tuple, element) in [(l, x), (r, y)] {
            let node = c.g.nodes[tuple.0 as usize];
            assert_eq!((node.tag(), node.arity(), node.level), (TUPLE, 1, 2));
            assert_eq!(c.g.lists[node.b as usize], element);
        }
        if mode == Mode::Explain {
            assert_eq!(trace_of(&out, 0), [[left, right]]);
        }
        c.force_subtype(&mut NoOutside, &out).unwrap();
        assert_eq!(c.g.repr(x), y);

        let (i1, i2) = (constr(&mut c, INT, &[]), constr(&mut c, INT, &[]));
        let (left, right) = (constr(&mut c, inv, &[i1]), constr(&mut c, inv, &[i2]));
        c.subtype(&mut NoOutside, left, right, &mut out).unwrap();
        assert!(out.constraints.is_empty());

        let (x, y) = (var(&mut c), var(&mut c));
        let (ix, iy) = (constr(&mut c, inv, &[x]), constr(&mut c, inv, &[y]));
        let (left, right) = (constr(&mut c, inv, &[ix]), constr(&mut c, inv, &[iy]));
        let nodes = c.g.nodes.len();
        c.subtype(&mut NoOutside, left, right, &mut out).unwrap();
        assert_subtype_left(&c, &out);
        assert_eq!(c.g.nodes.len(), nodes + 2);
        let [[l, r]] = pairs(&mut c, &out)[..] else { panic!("{:?}", out.constraints) };
        assert_eq!((c.g.lists[c.g.nodes[l.0 as usize].b as usize], c.g.lists[c.g.nodes[r.0 as usize].b as usize]), (ix, iy));

        for swapped in [false, true] {
            let (x, y) = (var(&mut c), var(&mut c));
            let (i1, i2) = (constr(&mut c, INT, &[]), constr(&mut c, INT, &[]));
            let (p, q) = (tuple(&mut c, &[x, i1]), tuple(&mut c, &[y, i2]));
            let (ip, iq) = (constr(&mut c, inv, &[p]), constr(&mut c, inv, &[q]));
            let (left, right) = if swapped {
                (tuple(&mut c, &[p, ip]), tuple(&mut c, &[q, iq]))
            } else {
                (tuple(&mut c, &[ip, p]), tuple(&mut c, &[iq, q]))
            };
            c.subtype(&mut NoOutside, left, right, &mut out).unwrap();
            assert_subtype_left(&c, &out);
            let found = pairs(&mut c, &out);
            let boxed = found.last().unwrap();
            assert_eq!(
                (c.g.lists[c.g.nodes[boxed[0].0 as usize].b as usize], c.g.lists[c.g.nodes[boxed[1].0 as usize].b as usize]),
                (p, q)
            );
            if swapped {
                assert_eq!(found[..found.len() - 1], [[x, y]]);
            } else {
                assert_eq!(found.len(), 1, "{found:?}");
            }
        }
    }
}

/// Abbreviations: a public one is expanded on either side, a private
/// one on the left only, and a pair no arm of R3j takes is a constraint
/// that unification refuses (compiler/ml/ctype.ml:3672-3678, 3705-3706,
/// 4101):
///
/// ```text
///       | Tconstr (p1, [], _), Tconstr (p2, [], _) when Path.same p1 p2 -> cstrs
///       | Tconstr (p1, _tl1, _abbrev1), _
///         when generic_abbrev env p1 && safe_abbrev env t1 ->
///         subtype_rec env trace (expand_abbrev env t1) t2 cstrs
///       | _, Tconstr (p2, _tl2, _abbrev2)
///         when generic_abbrev env p2 && safe_abbrev env t2 ->
///         subtype_rec env trace t1 (expand_abbrev env t2) cstrs
/// ...
///       | Tconstr (p1, _, _), _ when generic_private_abbrev env p1 ->
///         subtype_rec env trace (expand_abbrev_opt env t1) t2 cstrs
/// ...
///       | _, _ -> (trace, t1, t2, !(current_univar_pairs ()), None) :: cstrs)
/// ```
///
/// Witnesses:
/// - `myint` against `int`, and `int` against `myint`: no constraint;
///   the expansion is memorized (the node of `myint` expands to the
///   same node afterwards).
/// - `pa<x>` against `(y, int)` (`type pa<'x> = ('x, int)`): the
///   constraint `(x', y)` with `x'` the node `x` is in the expansion,
///   under the trace of the root pair then `(x', y)`: an expansion adds
///   no pair to the trace.
/// - `priv` (`type priv = private int`) against `int`: no constraint.
///   `int` against `priv`: the constraint `(int, priv)`, which forcing
///   refuses: a private abbreviation is not expanded on the right, nor
///   by unification.
/// - `N.t` against `M.t` (`module N = M`, another spelling of an
///   abstract type): no constraint. The spelling is a public abbreviation
///   (compiler/ml/mtype.ml:54-71), whose expansion is the other node's type.
/// - What R6e's arms would take, refused here by a constraint: `int`
///   against `string` (two constructors without arguments of two
///   types: 3707-4028, `int` to `float` among them), and a closed
///   variant against a constructor (4039-4062).
///
/// Bodies: `subtype_pair` (steps 5, 6, 8, 9, 13), `expands`.
///
/// Reaches: R3f, R3j.
#[test]
fn abbreviations_expand_and_what_is_left_out_is_refused() {
    for mode in [Mode::Success, Mode::Explain] {
        let mut c = checker(mode);
        let mut out = Coercion::default();
        let (myint, int) = (constr(&mut c, MYINT, &[]), constr(&mut c, INT, &[]));
        for (left, right) in [(myint, int), (int, myint)] {
            c.subtype(&mut NoOutside, left, right, &mut out).unwrap();
            assert!(out.constraints.is_empty());
            assert_subtype_left(&c, &out);
        }
        let memorized = c.expand_once(myint, ExpandMode::Safe).unwrap();
        assert_eq!(c.expand_once(myint, ExpandMode::Safe).unwrap(), memorized);

        let (x, y) = (var(&mut c), var(&mut c));
        let i = constr(&mut c, INT, &[]);
        let (left, right) = (constr(&mut c, PA, &[x]), tuple(&mut c, &[y, i]));
        c.subtype(&mut NoOutside, left, right, &mut out).unwrap();
        assert_eq!(pairs(&mut c, &out), [[x, y]]);
        if mode == Mode::Explain {
            assert_eq!(trace_of(&out, 0).len(), 2);
            assert_eq!(trace_of(&out, 0)[0], [left, right]);
        }

        let body = constr_at(&mut c, GENERIC, INT, &[]);
        let private = abbreviated(&mut c, &[], body, true);
        let (p, int) = (constr(&mut c, private, &[]), constr(&mut c, INT, &[]));
        c.subtype(&mut NoOutside, p, int, &mut out).unwrap();
        assert!(out.constraints.is_empty());
        c.subtype(&mut NoOutside, int, p, &mut out).unwrap();
        assert_eq!(pairs(&mut c, &out), [[int, p]]);
        assert!(c.force_subtype(&mut NoOutside, &out).is_err());
        assert_subtype_left(&c, &out);

        let (nt, t) = (constr(&mut c, NT, &[]), constr(&mut c, T, &[]));
        c.subtype(&mut NoOutside, nt, t, &mut out).unwrap();
        assert!(out.constraints.is_empty());
        c.subtype(&mut NoOutside, t, nt, &mut out).unwrap();
        assert!(out.constraints.is_empty());

        let (int, string) = (constr(&mut c, INT, &[]), constr(&mut c, STRING, &[]));
        c.subtype(&mut NoOutside, int, string, &mut out).unwrap();
        assert_eq!(pairs(&mut c, &out), [[int, string]]);
        assert!(c.force_subtype(&mut NoOutside, &out).is_err());
        let nil = nil_at(&mut c, 2);
        let row = variant_at(&mut c, 2, &[("A", Tag::Present(None))], nil, true, NONE);
        let r = constr(&mut c, R, &[]);
        c.subtype(&mut NoOutside, row, r, &mut out).unwrap();
        assert_eq!(pairs(&mut c, &out), [[row, r]]);
        assert!(c.force_subtype(&mut NoOutside, &out).is_err());
        assert_subtype_left(&c, &out);
    }
}

/// Two objects (compiler/ml/ctype.ml:4030-4034 and `subtype_fields`,
/// 4109-4173, quoted at `Checker::subtype_fields`):
///
/// ```text
///       | Tobject f1, Tobject f2
///         when is_Tvar (object_row f1) && is_Tvar (object_row f2) ->
///         (* Same row variable implies same object. *)
///         (trace, t1, t2, !(current_univar_pairs ()), None) :: cstrs
///       | Tobject f1, Tobject f2 -> subtype_fields env trace f1 f2 cstrs
/// ```
///
/// Witnesses (a closed object ends in `Tnil`):
/// - `{a: x, b: int}` against `{a: y}`, both closed: the one constraint
///   `(x, y)`, under the two objects, then the two field types
///   (`poly(x;)`, `poly(y;)`); the two bodies add no pair (`Tpoly (u1,
///   []), Tpoly (u2, []) -> subtype_rec env trace u1 u2 cstrs`, 4063:
///   the SAME trace). No constraint for `b` (`rest2.desc = Tnil`).
/// - `{a: int}` against `{a: int, b: int}`, both closed: one
///   constraint, `Tnil` against a NEW field `b` over a new variable at
///   the level of the right field list; forcing clashes.
/// - `{a: int, b: int}` closed against `{a: int, ..r}`: one constraint,
///   a new field `b` over `Tnil` at the level of the left list, sharing
///   the cell of the left `b`, against `r`; forcing links `r`.
/// - `{.. a: x}` against `{.. a: y}`, both ending in a variable: the
///   two objects themselves.
/// - a mutable target field, `{a: x}` against `{mutable a: y}`: one
///   constraint of two new fields at the current level, the left one
///   with the cell of the left `a` over the left rest (`Tnil`), the
///   right one with the cell of the right `a` over a new variable; `x`
///   and `y` are their types.
/// - inside a quiet region (an invariant argument) no field is built:
///   `inv<{a: int}>` against `inv<{a: int, b: int}>` makes two nodes,
///   the two tuples.
///
/// Bodies: `subtype_pair` (step 10), `object_row`, `subtype_fields`
/// (every branch), `fresh_var`.
///
/// Reaches: R3e, R3j.
#[test]
fn objects_are_related_field_by_field() {
    for mode in [Mode::Success, Mode::Explain] {
        let mut c = checker(mode);
        let mut out = Coercion::default();
        let field_of = |c: &Checker, field: Ty| {
            let node = c.g.nodes[field.0 as usize];
            let ExtraDescriptor::Field { mutability, .. } = c.extras.descriptors[node.a as usize] else {
                panic!("not a field: {node:?}");
            };
            (node.a, mutability, node.level, c.g.lists[node.b as usize], c.g.lists[node.b as usize + 1])
        };
        let (x, y) = (var(&mut c), var(&mut c));
        let int = constr(&mut c, INT, &[]);
        let (nil1, nil2) = (nil_at(&mut c, 2), nil_at(&mut c, 2));
        let (left, lf) = obj(&mut c, &[("a", false, x), ("b", false, int)], nil1);
        let (right, rf) = obj(&mut c, &[("a", false, y)], nil2);
        c.subtype(&mut NoOutside, left, right, &mut out).unwrap();
        assert_subtype_left(&c, &out);
        assert_eq!(pairs(&mut c, &out), [[x, y]]);
        if mode == Mode::Explain {
            let types = [field_of(&c, lf[0]).3, field_of(&c, rf[0]).3];
            assert_eq!(trace_of(&out, 0), [[left, right], types]);
        }

        c.g.begin_def();
        let (nil1, nil2) = (nil_at(&mut c, 2), nil_at(&mut c, 2));
        let (i1, i2, i3) = (constr(&mut c, INT, &[]), constr(&mut c, INT, &[]), constr(&mut c, INT, &[]));
        let (small, _) = obj(&mut c, &[("a", false, i1)], nil1);
        let (large, large_fields) = obj(&mut c, &[("a", false, i2), ("b", false, i3)], nil2);
        let b_of_large = field_of(&c, large_fields[1]);
        c.subtype(&mut NoOutside, small, large, &mut out).unwrap();
        let [[l, r]] = pairs(&mut c, &out)[..] else { panic!("{:?}", out.constraints) };
        let built = field_of(&c, r);
        assert_eq!(l, nil1);
        assert_eq!((built.0, built.1, built.3), (b_of_large.0, b_of_large.1, b_of_large.3));
        assert_eq!(built.2, c.g.nodes[large_fields[0].0 as usize].level, "at the level of the right list");
        let end = c.g.nodes[built.4.0 as usize];
        assert_eq!((end.tag(), end.level), (VAR, 3), "a new variable at the current level");
        assert!(c.force_subtype(&mut NoOutside, &out).is_err());
        if mode == Mode::Explain {
            assert_eq!(c.subtype_trace, [[small, large]]);
        }

        let r = var(&mut c);
        let i4 = constr(&mut c, INT, &[]);
        let (open, _) = obj(&mut c, &[("a", false, i4)], r);
        c.subtype(&mut NoOutside, large, open, &mut out).unwrap();
        let [[l, rest]] = pairs(&mut c, &out)[..] else { panic!("{:?}", out.constraints) };
        let built = field_of(&c, l);
        assert_eq!((rest, built.0, built.4), (r, b_of_large.0, nil2));
        c.force_subtype(&mut NoOutside, &out).unwrap();
        assert_eq!(c.g.repr(r), l);
        c.g.end_def();

        let (x, y, r1, r2) = (var(&mut c), var(&mut c), var(&mut c), var(&mut c));
        let (left, _) = obj(&mut c, &[("a", false, x)], r1);
        let (right, _) = obj(&mut c, &[("a", false, y)], r2);
        c.subtype(&mut NoOutside, left, right, &mut out).unwrap();
        assert_eq!(pairs(&mut c, &out), [[left, right]]);

        c.g.begin_def();
        let (x, y) = (var_at(&mut c, 2), var_at(&mut c, 2));
        let (nil1, nil2) = (nil_at(&mut c, 2), nil_at(&mut c, 2));
        let (left, lf) = obj(&mut c, &[("a", false, x)], nil1);
        let (right, rf) = obj(&mut c, &[("a", true, y)], nil2);
        c.subtype(&mut NoOutside, left, right, &mut out).unwrap();
        assert_subtype_left(&c, &out);
        let [[source, target]] = pairs(&mut c, &out)[..] else { panic!("{:?}", out.constraints) };
        let (source, target) = (field_of(&c, source), field_of(&c, target));
        let (f1, f2) = (field_of(&c, lf[0]), field_of(&c, rf[0]));
        assert_eq!((source.0, source.1, source.2, source.3, source.4), (f1.0, f1.1, 3, f1.3, nil1));
        assert_eq!((target.0, target.1, target.2, target.3), (f2.0, f2.1, 3, f2.3));
        assert_eq!(c.g.nodes[target.4.0 as usize].tag(), VAR);
        if mode == Mode::Explain {
            assert_eq!(trace_of(&out, 0), [[left, right]]);
        }
        c.g.end_def();

        let inv = declared(&mut c, &[3]);
        let (nil1, nil2) = (nil_at(&mut c, 2), nil_at(&mut c, 2));
        let (i1, i2, i3) = (constr(&mut c, INT, &[]), constr(&mut c, INT, &[]), constr(&mut c, INT, &[]));
        let (small, _) = obj(&mut c, &[("a", false, i1)], nil1);
        let (large, _) = obj(&mut c, &[("a", false, i2), ("b", false, i3)], nil2);
        let (left, right) = (constr(&mut c, inv, &[small]), constr(&mut c, inv, &[large]));
        let nodes = c.g.nodes.len();
        c.subtype(&mut NoOutside, left, right, &mut out).unwrap();
        assert_subtype_left(&c, &out);
        assert_eq!((out.constraints.len(), c.g.nodes.len()), (1, nodes + 2));
    }
}

/// Two variants (compiler/ml/ctype.ml:4035-4038 and `subtype_row`,
/// 4175-4210):
///
/// ```text
///   | (Tvar _ | Tconstr _ | Tnil), (Tvar _ | Tconstr _ | Tnil)
///     when row1.row_closed && r1 = [] ->
///     List.fold_left
///       (fun cstrs (_, f1, f2) ->
///         match (row_field_repr f1, row_field_repr f2) with
///         | (Rpresent None | Reither (true, _, _, _)), Rpresent None -> cstrs
///         | Rpresent (Some t1), Rpresent (Some t2) ->
///           subtype_rec env ((t1, t2) :: trace) t1 t2 cstrs
///         | Reither (false, t1 :: _, _, _), Rpresent (Some t2) ->
///           subtype_rec env ((t1, t2) :: trace) t1 t2 cstrs
///         | Rabsent, _ -> cstrs
///         | _ -> raise Exit)
///       cstrs pairs
/// ...
///   | _ -> raise Exit
/// ```
///
/// Witnesses (rows closed and over `Tnil` unless said):
/// - `[#A | #B(x)]` against `[#A | #B(y) | #C]`: the constraint `(x,
///   y)` under the two rows, then `(x, y)`.
/// - `[#A | #C]` against `[#A]`: row 1 has a tag row 2 lacks: `Exit`,
///   the constraint of the two rows.
/// - an OPEN row 1 `[> #A]` against `[#A]`: `Exit`.
/// - `[< #B(x) & ...]` (`Reither (false, [x], _, _)`) against
///   `[#B(y)]`: `(x, y)`.
/// - `Exit` after a pair was walked: `([#A | #B(x)], x)` against
///   `([#A(int) | #B(y)], y)`. The pairs of a row are met last tag
///   first (`merge_row_fields` conses, ctype.ml:374), so `#B` is walked
///   and collects `(x, y)`, then `#A` (`Rpresent None` against
///   `Rpresent (Some _)`) is `Exit`: the handler has the list of
///   BEFORE the row, so `(x, y)` is dropped and the two rows are the
///   constraint; and `(x, y)` stays in the table, so the second
///   element of the tuple collects nothing. One constraint in all.
/// - two rows over one constructor (`[#A | t]` twice, `t` two nodes of
///   one type without arguments): nothing (4180-4181, then 3672).
/// - two rows over universal variables with the same tags: the
///   constraint of the two rests first, then the tags' (4195-4210).
///
/// Bodies: `subtype_pair` (step 11), `subtype_row` (the four cases,
/// the quiet region of an `Exit`), `subtype_close` (`left` `NONE`).
///
/// Reaches: R3f, R3g, R3j.
#[test]
fn variants_are_related_tag_by_tag() {
    for mode in [Mode::Success, Mode::Explain] {
        let mut c = checker(mode);
        let mut out = Coercion::default();
        let closed = |c: &mut Checker, tags: &[(&str, Tag)]| {
            let nil = nil_at(c, 2);
            variant_at(c, 2, tags, nil, true, NONE)
        };
        let (x, y) = (var(&mut c), var(&mut c));
        let left = closed(&mut c, &[("A", Tag::Present(None)), ("B", Tag::Present(Some(x)))]);
        let right = closed(&mut c, &[("A", Tag::Present(None)), ("B", Tag::Present(Some(y))), ("C", Tag::Present(None))]);
        c.subtype(&mut NoOutside, left, right, &mut out).unwrap();
        assert_subtype_left(&c, &out);
        assert_eq!(pairs(&mut c, &out), [[x, y]]);
        if mode == Mode::Explain {
            assert_eq!(trace_of(&out, 0), [[left, right], [x, y]]);
        }

        let left = closed(&mut c, &[("A", Tag::Present(None)), ("C", Tag::Present(None))]);
        let right = closed(&mut c, &[("A", Tag::Present(None))]);
        c.subtype(&mut NoOutside, left, right, &mut out).unwrap();
        assert_eq!(pairs(&mut c, &out), [[left, right]]);
        assert!(c.force_subtype(&mut NoOutside, &out).is_err());

        let more = var(&mut c);
        let left = variant_at(&mut c, 2, &[("A", Tag::Present(None))], more, false, NONE);
        c.subtype(&mut NoOutside, left, right, &mut out).unwrap();
        assert_eq!(pairs(&mut c, &out), [[left, right]]);

        let (x, y) = (var(&mut c), var(&mut c));
        let left = closed(&mut c, &[("B", Tag::Either(false, Some(x), false))]);
        let right = closed(&mut c, &[("B", Tag::Present(Some(y)))]);
        c.subtype(&mut NoOutside, left, right, &mut out).unwrap();
        assert_subtype_left(&c, &out);
        assert_eq!(pairs(&mut c, &out), [[x, y]]);

        let (x, y) = (var(&mut c), var(&mut c));
        let int = constr(&mut c, INT, &[]);
        let row1 = closed(&mut c, &[("A", Tag::Present(None)), ("B", Tag::Present(Some(x)))]);
        let row2 = closed(&mut c, &[("A", Tag::Present(Some(int))), ("B", Tag::Present(Some(y)))]);
        let (left, right) = (tuple(&mut c, &[row1, x]), tuple(&mut c, &[row2, y]));
        c.subtype(&mut NoOutside, left, right, &mut out).unwrap();
        assert_subtype_left(&c, &out);
        assert_eq!(pairs(&mut c, &out), [[row1, row2]]);
        if mode == Mode::Explain {
            assert_eq!(trace_of(&out, 0), [[left, right], [row1, row2]]);
        }

        let (t1, t2) = (constr(&mut c, T, &[]), constr(&mut c, T, &[]));
        let left = variant_at(&mut c, 2, &[("A", Tag::Present(None))], t1, true, NONE);
        let right = variant_at(&mut c, 2, &[("A", Tag::Present(None))], t2, true, NONE);
        c.subtype(&mut NoOutside, left, right, &mut out).unwrap();
        assert!(out.constraints.is_empty());

        let (u1, u2) = (univar_at(&mut c, 2), univar_at(&mut c, 2));
        let (x, y) = (var(&mut c), var(&mut c));
        let left = variant_at(&mut c, 2, &[("A", Tag::Present(Some(x)))], u1, true, NONE);
        let right = variant_at(&mut c, 2, &[("A", Tag::Present(Some(y)))], u2, true, NONE);
        c.subtype(&mut NoOutside, left, right, &mut out).unwrap();
        assert_subtype_left(&c, &out);
        assert_eq!(pairs(&mut c, &out), [[u1, u2], [x, y]]);
    }
}

/// Polymorphic types (compiler/ml/ctype.ml:4063-4072, quoted at
/// `Checker::subtype_poly`) and the scopes a constraint keeps (4224:
/// `unify_pairs (ref env) t1 t2 pairs`; 2769-2771).
///
/// Witnesses:
/// - `poly((u, x); u)` against `poly((v, y); v)`: the scope is entered
///   and left; the constraints are `(u, v)` and `(x, y)`, both holding
///   scope 0 of the collection, whose partner nodes are new nodes;
///   `Checker::scopes` is empty after `subtype`. Forcing pairs `u`
///   with `v` (the unification links them) and leaves `scopes` empty.
///   The same two universal variables forced WITHOUT their scope clash
///   (`unify_univar`, 1559).
/// - `poly(poly((u, w); w); u)` against the same shape: the inner
///   constraints hold scope 1 whose parent is 0; forcing opens both.
/// - `poly((u, int); u)` against `poly((x, int);)` (only the left
///   binds): `instance_poly`: the constraint of a NEW variable and `x`,
///   holding no scope.
///
/// Bodies: `subtype_pair` (step 12), `subtype_poly` (the three
/// arms), `subtype_frames` (`Leave`), `force_subtype` with
/// `open_scopes`.
///
/// Reaches: R3g, R3q, R3j.
#[test]
fn a_constraint_keeps_the_scopes_it_was_made_under() {
    for mode in [Mode::Success, Mode::Explain] {
        let mut c = checker(mode);
        let mut out = Coercion::default();
        let (u, v, x, y) = (univar_at(&mut c, 2), univar_at(&mut c, 2), var(&mut c), var(&mut c));
        let (b1, b2) = (tuple(&mut c, &[u, x]), tuple(&mut c, &[v, y]));
        let (left, right) = (poly_of(&mut c, 2, b1, &[u]), poly_of(&mut c, 2, b2, &[v]));
        c.subtype(&mut NoOutside, left, right, &mut out).unwrap();
        assert_subtype_left(&c, &out);
        assert_eq!(pairs(&mut c, &out), [[u, v], [x, y]]);
        assert_eq!(out.scopes.len(), 1);
        assert!(out.constraints.iter().all(|k| k.scopes == 0) && out.scopes[0].parent == NONE);
        if mode == Mode::Explain {
            assert_eq!(trace_of(&out, 0), [[left, right], [u, v]]);
        }
        // Without its scope the first constraint clashes; nothing was
        // linked by the attempt.
        let bare = Coercion { constraints: vec![Constraint { scopes: NONE, trace: NONE, ..out.constraints[0] }], ..Coercion::default() };
        assert!(c.force_subtype(&mut NoOutside, &bare).is_err());
        c.unexplained_failure = false;
        c.force_subtype(&mut NoOutside, &out).unwrap();
        assert_subtype_left(&c, &out);
        assert_eq!((c.g.repr(u), c.g.repr(x)), (v, y));

        let [u, v, w1, w2] = [(); 4].map(|()| univar_at(&mut c, 2));
        let (t1, t2) = (tuple(&mut c, &[u, w1]), tuple(&mut c, &[v, w2]));
        let (i1, i2) = (poly_of(&mut c, 2, t1, &[w1]), poly_of(&mut c, 2, t2, &[w2]));
        let (left, right) = (poly_of(&mut c, 2, i1, &[u]), poly_of(&mut c, 2, i2, &[v]));
        c.subtype(&mut NoOutside, left, right, &mut out).unwrap();
        assert_subtype_left(&c, &out);
        assert_eq!(pairs(&mut c, &out), [[u, v], [w1, w2]]);
        assert_eq!((out.scopes.len(), out.scopes[1].parent, out.constraints[0].scopes, out.constraints[1].scopes), (2, 0, 1, 1));
        c.force_subtype(&mut NoOutside, &out).unwrap();
        assert_subtype_left(&c, &out);

        let (u, x) = (univar_at(&mut c, 2), var(&mut c));
        let (i1, i2) = (constr(&mut c, INT, &[]), constr(&mut c, INT, &[]));
        let (b1, b2) = (tuple(&mut c, &[u, i1]), tuple(&mut c, &[x, i2]));
        let (left, right) = (poly_of(&mut c, 2, b1, &[u]), poly_of(&mut c, 2, b2, &[]));
        let nodes = c.g.nodes.len() as u32;
        c.subtype(&mut NoOutside, left, right, &mut out).unwrap();
        assert_subtype_left(&c, &out);
        let [[fresh, target]] = pairs(&mut c, &out)[..] else { panic!("{:?}", out.constraints) };
        assert!(fresh.0 >= nodes && c.g.nodes[fresh.0 as usize].tag() == VAR && target == x);
        assert_eq!(out.constraints[0].scopes, NONE);
    }
}

/// Two packages (compiler/ml/ctype.ml:4073-4100, quoted at
/// `Checker::subtype_package`).
///
/// Witnesses, with names `t` and `u` and the module types 7 and 8:
/// - no answer (`Declines`): the constraint of the two packages, which
///   forcing refuses, and the unit is declined.
/// - one module type, `{t = x, u = a}` against `{t = y, u = b}`: the
///   constraints `(a, b)` then `(x, y)`: LAST name first (`cstrs' @
///   cstrs`, reversed at 4231). No trial, the declarations are not
///   asked.
/// - `{t = x, u = a}` of 7 against `{t = y}` of 8, where 8 answers
///   `Abstract` for `u`: the name is skipped (`~allow_absent:true`);
///   the paths differ and are not one after normalization, so the
///   trial runs: `x` and `y` are unified under a speculation and
///   `subtype` is asked; with `true` the one constraint `(x, y)` is
///   kept and `x` is NOT linked afterwards; with `false` the
///   constraint is the two packages.
/// - `{t = x}` of 7 against `{t = y, u = b}` of 8, where 7 answers
///   `Missing` for `u`: the arm ends (`Not_found` without
///   `allow_absent`): the constraint is the two packages.
///
/// Bodies: `subtype_pair` (step 12), `subtype_package` (every branch).
///
/// Reaches: R3p, R3j.
#[test]
fn packages_are_completed_and_tried() {
    let mut c = checker(Mode::Success);
    let mut out = Coercion::default();
    let (x, y) = (var(&mut c), var(&mut c));
    let (left, right) = (package_at(&mut c, 2, 7, 0, &[x]), package_at(&mut c, 2, 7, 1, &[y]));
    c.subtype(&mut Declines, left, right, &mut out).unwrap();
    assert_eq!(pairs(&mut c, &out), [[left, right]]);
    assert!(c.force_subtype(&mut Declines, &out).is_err());
    assert_eq!(c.declined, Some(Declined::PackageType));

    let names = ["t", "u", "t", "u"];
    let (mut c, mut outside, calls) = with_supplier(Mode::Success, &names, &[], false);
    let [x, y, a, b] = [(); 4].map(|()| var(&mut c));
    let (left, right) = (package_at(&mut c, 2, 7, 0, &[x, a]), package_at(&mut c, 2, 7, 2, &[y, b]));
    c.subtype(&mut outside, left, right, &mut out).unwrap();
    assert_subtype_left(&c, &out);
    assert_eq!(pairs(&mut c, &out), [[a, b], [x, y]]);
    assert!(calls.borrow().is_empty());

    for accepted in [true, false] {
        let names = ["t", "u", "t"];
        let (mut c, mut outside, calls) = with_supplier(
            Mode::Success,
            &names,
            &[(8, "u", Answer::Abstract)],
            accepted,
        );
        let [x, y, a] = [(); 3].map(|()| var(&mut c));
        let (left, right) = (package_at(&mut c, 2, 7, 0, &[x, a]), package_at(&mut c, 2, 8, 2, &[y]));
        c.subtype(&mut outside, left, right, &mut out).unwrap();
        assert_subtype_left(&c, &out);
        assert_eq!(*calls.borrow(), [(8, "u", 2), (7, "same_path", 8), (7, "subtype", 8)]);
        assert_eq!((c.g.repr(x), c.g.repr(y)), (x, y), "the trial is restored");
        assert_eq!(pairs(&mut c, &out), if accepted { [[x, y]] } else { [[left, right]] });
        assert!(!c.unexplained_failure);
    }

    let names = ["t", "t", "u"];
    let (mut c, mut outside, calls) = with_supplier(Mode::Success, &names, &[], true);
    let [x, y, b] = [(); 3].map(|()| var(&mut c));
    let (left, right) = (package_at(&mut c, 2, 7, 0, &[x]), package_at(&mut c, 2, 8, 1, &[y, b]));
    c.subtype(&mut outside, left, right, &mut out).unwrap();
    assert_subtype_left(&c, &out);
    assert_eq!(*calls.borrow(), [(7, "u", 2)]);
    assert_eq!(pairs(&mut c, &out), [[left, right]]);
}

/// `enlarge_type` (compiler/ml/ctype.ml:3589-3593 over `build_subtype`,
/// 3427-3587, quoted arm by arm at `Checker::enlarge_visit`,
/// `Checker::enlarge_leave` and `Checker::enlarge_variant`).
///
/// Witnesses, at level 2, all with `posi` at the root:
/// - `int`, a variable, an open object: the node itself, no warning.
/// - a closed object `{a: int}`: a NEW object over a new field `a`
///   whose type is the old one's node (`poly(int;)`, unchanged), whose
///   cell is a NEW cell with the value of the old one (3560-3574), and
///   whose rest is a new variable (`Tnil` with `posi`, 3576-3579).
///   With a MUTABLE field the type is kept as it is (3549-3556).
/// - `{a: int} => {a: int}`: the parameter is in a negative position:
///   `Tnil` there is kept and sets the warning (3580-3582); the result
///   is enlarged, so a new arrow over the OLD parameter node.
/// - a static variant `[#A | #B(int)]` with a name: a new closed
///   variant (`row_closed = posi`) over a new variable, `#A` as
///   `Reither (true, [], false, ref None)` and `#B` as `Reither
///   (false, [int], false, ref None)` (3514-3523), unopened, the name
///   kept (no type changed). In a negative position (the parameter of
///   an arrow) the tags stay present and the row is open
///   (`row_closed = posi`). A row that is not static: itself.
/// - `co<{a: int}>`: a new constructor over the enlarged object;
///   `contra<{a: int}>`: itself, with the warning; `inv<{a: int}>`:
///   itself; `unused<{a: int}>`: a new constructor over a new variable
///   (3486-3495).
/// - `a = {x: b}`, `b = {y: c}`, `c = {z: int}`, three public
///   abbreviations: level 4 expands `a` (3), its object cuts (2), `b`
///   expands (1), its object cuts (0), and `c` is not expanded and sets
///   the warning (3482-3485): two new objects, the inner one's `y` the
///   node of `c` itself.
/// - `t = {next: t}`: the copy of `t` in the expansion is a link to
///   the node that was expanded (`Some ty when repr ty != t -> Tlink
///   ty`, ctype.ml:782, the memo of constructors without arguments), so
///   `next` expands to the object the walk is in, which is `memq_warn`:
///   ONE new object whose `next` is the old node, with the warning.
///   (The first skeleton of this test expected two objects; the
///   prototype followed the lines and the test was corrected.)
/// - a tuple that holds itself: the second meeting is `memq_warn`
///   (3456): itself, with the warning.
/// - `T = (O, int)` with `O = {a: T}`, a cycle built by hand: at `O`
///   the list is cut to the nearest object (`filter_visited`,
///   3404-3407, 3543-3544), which drops `T`; so `T` is entered a
///   second time below `O`, where `O` is found: the result is a new
///   tuple over a new object whose field `a` is the old `poly(T;)`. A
///   mark that stayed for the walk would stop at the second `T` and
///   make a different type.
///
/// Bodies: `enlarge_type`, `enlarge_visit` (every arm but packages),
/// `enlarge_leave`, `enlarge_variant`, `enlarge_expansion`,
/// `has_constr_row`, `on_path`, `enter_path`, `enter_row`.
///
/// Reaches: R3e, R3f, R3j.
#[test]
fn the_enlarged_type_of_a_coercion_without_a_source() {
    use super::expand::{MAY_NEG, MAY_POS};
    let mut c = checker(Mode::Success);
    let closed_obj = |c: &mut Checker, mutable: bool| {
        let (int, nil) = (constr(c, INT, &[]), nil_at(c, 2));
        obj(c, &[("a", mutable, int)], nil)
    };
    let slot = |c: &Checker, ty: Ty, at: u32| c.g.lists[(c.g.nodes[ty.0 as usize].b + at) as usize];
    let after = |c: &Checker| c.enlarging.is_empty() && c.enlarged.is_empty() && c.extras.row_scratch.is_empty();

    let (int, x, r) = (constr(&mut c, INT, &[]), var(&mut c), var(&mut c));
    let (open, _) = obj(&mut c, &[("a", false, int)], r);
    for ty in [int, x, open] {
        assert_eq!(c.enlarge_type(ty), (ty, false));
    }
    assert!(after(&c));

    for mutable in [false, true] {
        let (object, fields) = closed_obj(&mut c, mutable);
        let nodes = c.g.nodes.len() as u32;
        let (enlarged, warn) = c.enlarge_type(object);
        assert!(!warn && enlarged.0 >= nodes && after(&c));
        let field = slot(&c, enlarged, 0);
        let (old, new) = (c.g.nodes[fields[0].0 as usize], c.g.nodes[field.0 as usize]);
        assert_eq!(slot(&c, field, 0), slot(&c, fields[0], 0), "the type is the old node");
        assert_ne!(new.a, old.a, "a descriptor of its own");
        let (ExtraDescriptor::Field { name: n1, mutability: m1 }, ExtraDescriptor::Field { name: n2, mutability: m2 }) =
            (c.extras.descriptors[old.a as usize], c.extras.descriptors[new.a as usize])
        else {
            panic!("not fields");
        };
        assert!(n1 == n2 && m1 != m2 && cell_mutable(&c.g, Ty(m2)) == mutable);
        let rest = c.g.nodes[slot(&c, field, 1).0 as usize];
        assert_eq!((rest.tag(), rest.level, new.level), (VAR, 2, 2));
    }

    let ((p, _), (q, _)) = (closed_obj(&mut c, false), closed_obj(&mut c, false));
    let function = arrow(&mut c, &[p], q);
    let (enlarged, warn) = c.enlarge_type(function);
    let node = c.g.nodes[enlarged.0 as usize];
    assert!(warn && enlarged != function && node.tag() == ARROW);
    assert_eq!(c.g.params[node.b as usize].ty, p);
    assert_ne!(Ty(node.a), q);

    let (int, nil) = (constr(&mut c, INT, &[]), nil_at(&mut c, 2));
    let tags = [("A", Tag::Present(None)), ("B", Tag::Present(Some(int)))];
    let row = variant_at(&mut c, 2, &tags, nil, true, R);
    let (enlarged, warn) = c.enlarge_type(row);
    assert!(!warn && after(&c));
    assert_eq!(shape(&mut c, enlarged), "[closed A?c0 B?1 | ' as 8]");
    assert_eq!(read_row(&mut c, enlarged).0[1].1.first, int);
    assert_eq!(c.g.nodes[enlarged.0 as usize].arity(), 2, "unopened: the type and the row variable");
    let unit = constr(&mut c, UNIT, &[]);
    let function = arrow(&mut c, &[row], unit);
    let (enlarged, _) = c.enlarge_type(function);
    let parameter = c.g.params[c.g.nodes[enlarged.0 as usize].b as usize].ty;
    assert_eq!(shape(&mut c, parameter), "[A B() | ' as 8]");
    let more = var(&mut c);
    let open_row = variant_at(&mut c, 2, &[("A", Tag::Present(None))], more, false, NONE);
    assert_eq!(c.enlarge_type(open_row), (open_row, false));

    let co = declared(&mut c, &[MAY_POS]);
    let contra = declared(&mut c, &[MAY_NEG]);
    let inv = declared(&mut c, &[MAY_POS | MAY_NEG]);
    let unused = declared(&mut c, &[0]);
    for (ty, changed, warned) in [(co, true, false), (contra, false, true), (inv, false, false), (unused, true, false)] {
        let (object, _) = closed_obj(&mut c, false);
        let applied = constr(&mut c, ty, &[object]);
        let (enlarged, warn) = c.enlarge_type(applied);
        assert_eq!((enlarged != applied, warn), (changed, warned), "type {ty}");
        if changed {
            let node = c.g.nodes[enlarged.0 as usize];
            assert_eq!((node.tag(), node.a, node.arity(), slot(&c, enlarged, 0)), (CONSTR, ty, 1, Ty(NONE)));
            let argument = c.g.nodes[slot(&c, enlarged, 1).0 as usize];
            assert_eq!(argument.tag() == VAR, ty == unused);
        }
    }
    assert!(after(&c));

    // `type a = {x: b}`, `type b = {y: c}`, `type c = {z: int}`.
    let record = |c: &mut Checker, label: &str, ty: u32| {
        let index = declared(c, &[]);
        let (inner, nil) = (constr_at(c, GENERIC, ty, &[]), nil_at(c, GENERIC));
        let typ = poly_at(c, GENERIC, inner);
        let cell = cell(c, false);
        let name = name(c, label);
        let field = extended_at(c, GENERIC, ExtraDescriptor::Field { name, mutability: cell.0 }, &[typ, nil]);
        let body = extended_at(c, GENERIC, ExtraDescriptor::Object, &[field]);
        abbreviation(c, index, &[], body);
        index
    };
    let follow = |c: &Checker, mut ty: Ty| {
        while c.g.nodes[ty.0 as usize].tag() == LINK {
            ty = Ty(c.g.nodes[ty.0 as usize].a);
        }
        ty
    };
    // The type of the one field of object `ty` (through its `poly`),
    // and what the field list ends in.
    let object_of = |c: &Checker, ty: Ty| {
        let node = c.g.nodes[follow(c, ty).0 as usize];
        assert_eq!(c.extras.descriptors[node.a as usize], ExtraDescriptor::Object, "{node:?}");
        let field = follow(c, c.g.lists[node.b as usize]);
        (follow(c, slot(c, follow(c, slot(c, field, 0)), 0)), follow(c, slot(c, field, 1)))
    };
    let third = record(&mut c, "z", INT);
    let second = record(&mut c, "y", third);
    let first = record(&mut c, "x", second);
    let root = constr(&mut c, first, &[]);
    let (enlarged, warn) = c.enlarge_type(root);
    assert!(warn && after(&c));
    let (next1, rest1) = object_of(&c, enlarged);
    let (next2, rest2) = object_of(&c, next1);
    let last = c.g.nodes[next2.0 as usize];
    assert_eq!((last.tag(), last.a), (CONSTR, third), "the third abbreviation is not expanded");
    assert!(c.g.nodes[rest1.0 as usize].tag() == VAR && c.g.nodes[rest2.0 as usize].tag() == VAR);

    // `type rec t = {next: t}`.
    let t = declared(&mut c, &[]);
    c.types.rows[t as usize].arity = 0;
    let (inner, nil) = (constr_at(&mut c, GENERIC, t, &[]), nil_at(&mut c, GENERIC));
    let typ = poly_at(&mut c, GENERIC, inner);
    let cell = cell(&mut c, false);
    let name = name(&mut c, "next");
    let field = extended_at(&mut c, GENERIC, ExtraDescriptor::Field { name, mutability: cell.0 }, &[typ, nil]);
    let body = extended_at(&mut c, GENERIC, ExtraDescriptor::Object, &[field]);
    abbreviation(&mut c, t, &[], body);
    let root = constr(&mut c, t, &[]);
    let (enlarged, warn) = c.enlarge_type(root);
    assert!(warn && after(&c));
    let (next, rest) = object_of(&c, enlarged);
    assert_eq!(next, root, "the copy of `t` in the expansion is the expanded node");
    assert_eq!(c.g.nodes[rest.0 as usize].tag(), VAR);
    let expansion = c.expand_once(root, ExpandMode::Safe).unwrap();
    assert_ne!(follow(&c, enlarged), follow(&c, expansion));
    assert_eq!(object_of(&c, expansion).0, root);

    // A tuple that holds itself.
    let int = constr(&mut c, INT, &[]);
    let knot = tuple(&mut c, &[int, int]);
    let b = c.g.nodes[knot.0 as usize].b;
    c.g.lists[b as usize] = knot;
    assert_eq!(c.enlarge_type(knot), (knot, true));

    // `T = (O, int)`, `O = {a: T}`.
    let (int, nil) = (constr(&mut c, INT, &[]), nil_at(&mut c, 2));
    let t_node = tuple(&mut c, &[int, int]);
    let (o_node, fields) = obj(&mut c, &[("a", false, t_node)], nil);
    let b = c.g.nodes[t_node.0 as usize].b;
    c.g.lists[b as usize] = o_node;
    let (enlarged, warn) = c.enlarge_type(t_node);
    assert!(warn && enlarged != t_node && after(&c));
    let new_object = slot(&c, enlarged, 0);
    assert_ne!(new_object, o_node);
    let new_field = slot(&c, new_object, 0);
    assert_eq!(slot(&c, new_field, 0), slot(&c, fields[0], 0), "the field's type is the old node: `T` was entered again");
    assert_eq!(c.g.nodes[slot(&c, new_field, 1).0 as usize].tag(), VAR);
    let _ = (Change::Unchanged, Enlarged { ty: int, change: Change::Equiv });
}

/// The step relations of `subtype` and `force_subtype`, each between n
/// = 1,000 and n = 10,000 (a linear walk reads at most eleven times the
/// steps; the two shapes that sort names at most fourteen times), and a
/// shared type that only the table of pairs keeps linear. Each loop of
/// the slice's bodies with the shape that runs it n times:
///
/// 0. `subtype` of two tuples of n variables: the loop of
///    `subtype_frames` and of `subtype_pair`'s tuple arm; n
///    constraints.
/// 1. `force_subtype` of those n constraints: its loop.
/// 2. `subtype` of two chains n deep (`chain`): no machine stack.
/// 3. two arrows of n parameters: the two loops of the arrow arm.
/// 4. two constructors of a covariant type with n parameters: the loop
///    of `subtype_constr`.
/// 5. an invariant parameter nested n deep (`inv<inv<...x>>`): the
///    `Invariant`, `Back` and `Close` frames, n quiet regions open at
///    once, one constraint.
/// 6. two closed objects of n fields in opposite orders, the types
///    variables: the merge of `subtype_fields`; n constraints.
/// 7. a closed object of no field against one of n: the chain of n
///    built fields (`build_fields`).
/// 8. two closed rows of n typed tags: the classification of
///    `subtype_row` and its n pairs.
/// 9. two tuples of different lengths below n tuples, in
///    `Mode::Explain`: the loop of `read_subtype_trace` (n pairs).
/// 10. `force_subtype` of n constraints made under 1 to n nested
///     scopes of universal variables: `open_scopes` opens ONE scope
///     between two constraints, where making the stack again from each
///     constraint's chain is n squared over two. (The walk that collects
///     them is not counted: `enter_poly` marks every bound variable of
///     the open scopes at each entry, as OCaml does, ctype.ml:1658-1662.)
///
/// Then sharing: `d(40)` against a copy, `d(k) = (d(k-1), d(k-1))`: 41
/// pairs with the table (`Type_pairs`, ctype.ml:3648-3652), 2^40
/// without: at most 500 steps.
///
/// Loops no shape runs wide: the names of two packages
/// (`subtype_package`), the spellings of `expands`, the nodes of
/// `object_row` beyond the fields shape 6 walks.
///
/// Reaches: R3e, R3f, R3g, R3j.
#[test]
fn subtyping_at_ten_thousand() {
    use super::expand::{MAY_NEG, MAY_POS};
    let labels = |prefix: &str, n: u32| -> Vec<String> { (0..n).map(|at| format!("{prefix}{at:05}")).collect() };
    let run = |n: u32| -> [u64; 11] {
        let mut c = checker(Mode::Success);
        let mut out = Coercion::default();
        let wide = |c: &mut Checker| {
            let vars: Vec<Ty> = (0..n).map(|_| var(c)).collect();
            tuple(c, &vars)
        };
        let (l, r) = (wide(&mut c), wide(&mut c));
        let collected = steps::scope(|| c.subtype(&mut NoOutside, l, r, &mut out).unwrap());
        assert_eq!(out.constraints.len(), n as usize);
        let forced = steps::scope(|| c.force_subtype(&mut NoOutside, &out).unwrap());
        let (l, r) = (chain(&mut c, n), chain(&mut c, n));
        let deep = steps::scope(|| c.subtype(&mut NoOutside, l, r, &mut out).unwrap());
        let function = |c: &mut Checker| {
            let params: Vec<Ty> = (0..n).map(|_| var(c)).collect();
            let result = var(c);
            arrow(c, &params, result)
        };
        let (l, r) = (function(&mut c), function(&mut c));
        let arrows = steps::scope(|| c.subtype(&mut NoOutside, l, r, &mut out).unwrap());
        assert_eq!(out.constraints.len(), n as usize + 1);
        let co = declared(&mut c, &vec![MAY_POS; n as usize]);
        let applied = |c: &mut Checker| {
            let arguments: Vec<Ty> = (0..n).map(|_| var(c)).collect();
            constr(c, co, &arguments)
        };
        let (l, r) = (applied(&mut c), applied(&mut c));
        let arguments = steps::scope(|| c.subtype(&mut NoOutside, l, r, &mut out).unwrap());
        assert_eq!(out.constraints.len(), n as usize);
        let inv = declared(&mut c, &[MAY_POS | MAY_NEG]);
        let nested = |c: &mut Checker| {
            let mut ty = var(c);
            for _ in 0..n {
                ty = constr(c, inv, &[ty]);
            }
            ty
        };
        let (l, r) = (nested(&mut c), nested(&mut c));
        let invariant = steps::scope(|| c.subtype(&mut NoOutside, l, r, &mut out).unwrap());
        assert_eq!(out.constraints.len(), 1);

        let names = labels("f", n);
        let object = |c: &mut Checker, reversed: bool| {
            let mut fields: Vec<(&str, bool, Ty)> = names.iter().map(|label| (label.as_str(), false, var(c))).collect();
            if reversed {
                fields.reverse();
            }
            let nil = nil_at(c, 2);
            obj(c, &fields, nil).0
        };
        let (l, r) = (object(&mut c, true), object(&mut c, false));
        let fields = steps::scope(|| c.subtype(&mut NoOutside, l, r, &mut out).unwrap());
        assert_eq!(out.constraints.len(), n as usize);
        let nil = nil_at(&mut c, 2);
        let (empty, _) = obj(&mut c, &[], nil);
        let nodes = c.g.nodes.len();
        let built = steps::scope(|| c.subtype(&mut NoOutside, empty, r, &mut out).unwrap());
        assert_eq!((out.constraints.len(), c.g.nodes.len()), (1, nodes + n as usize + 1));

        let tags = labels("T", n);
        let row = |c: &mut Checker, reversed: bool| {
            let mut list: Vec<(&str, Tag)> = tags.iter().map(|label| (label.as_str(), Tag::Present(Some(var(c))))).collect();
            if reversed {
                list.reverse();
            }
            let nil = nil_at(c, 2);
            variant_at(c, 2, &list, nil, true, NONE)
        };
        let (l, r) = (row(&mut c, true), row(&mut c, false));
        let rows = steps::scope(|| c.subtype(&mut NoOutside, l, r, &mut out).unwrap());
        assert_eq!(out.constraints.len(), n as usize);

        let mut e = checker(Mode::Explain);
        let ints = [(); 5].map(|()| constr(&mut e, INT, &[]));
        let (mut l, mut r) = (tuple(&mut e, &ints[..2]), tuple(&mut e, &ints[2..]));
        for _ in 0..n {
            (l, r) = (tuple(&mut e, &[l]), tuple(&mut e, &[r]));
        }
        let trace = steps::scope(|| assert!(e.subtype(&mut NoOutside, l, r, &mut out).is_err()));
        assert_eq!(e.subtype_trace.len(), n as usize + 1);

        let mut c = checker(Mode::Success);
        let scoped = |c: &mut Checker| {
            let mut ty = constr(c, INT, &[]);
            for _ in 0..n {
                let u = univar_at(c, 2);
                let body = tuple(c, &[u, ty]);
                ty = poly_of(c, 2, body, &[u]);
            }
            ty
        };
        let (l, r) = (scoped(&mut c), scoped(&mut c));
        c.subtype(&mut NoOutside, l, r, &mut out).unwrap();
        assert_eq!((out.constraints.len(), out.scopes.len()), (n as usize, n as usize));
        let scopes = steps::scope(|| c.force_subtype(&mut NoOutside, &out).unwrap());
        [collected, forced, deep, arrows, arguments, invariant, fields, built, rows, trace, scopes]
    };
    let (small, large) = (run(1_000), run(10_000));
    for (at, (s, l)) in small.iter().zip(large).enumerate() {
        let factor = if at == 6 || at == 8 { 14 } else { 11 };
        assert!(l <= s * factor, "shape {at}: {s} steps at 1,000, {l} at 10,000");
        assert!(*s >= 1_000, "shape {at} is vacuous: {s}");
    }
    let mut c = checker(Mode::Success);
    let shared = |c: &mut Checker| {
        let mut ty = constr(c, INT, &[]);
        for _ in 0..40 {
            ty = tuple(c, &[ty, ty]);
        }
        ty
    };
    let (l, r) = (shared(&mut c), shared(&mut c));
    let mut out = Coercion::default();
    let count = steps::scope(|| c.subtype(&mut NoOutside, l, r, &mut out).unwrap());
    assert!(count <= 500 && out.constraints.is_empty(), "{count}");
    let _ = MAY_NEG;
}

/// The step relations of `enlarge_type`, each between n = 1,000 and n =
/// 10,000 (at most eleven times the steps; fourteen where a row is
/// flattened). Each loop of its bodies with the shape that runs it n
/// times:
///
/// 0. a tuple of n closed objects: the loop of `enlarge_type`, the
///    children of the tuple arm and the results of `enlarge_leave`.
/// 1. a closed object under n arrows (each the result of the one
///    above): no machine stack; n nodes rebuilt on the way up.
/// 2. a closed object of n fields: a frame a field, n new fields.
/// 3. a static row of n typed tags: the three loops of
///    `enlarge_visit`'s variant arm and of `enlarge_variant`.
/// 4. a covariant constructor of n arguments, each a closed object.
/// 5. n arrows, then a tuple of n closed objects: every object cuts
///    the path of n + 1 nodes above it (`filter_visited`,
///    ctype.ml:3404-3407), which is one store here (`enter_row`) and a
///    scan of n entries in OCaml; and every object asks `on_path`,
///    which is one load here and `List.memq` there.
///
/// Reaches: R3e, R3f, R3j.
#[test]
fn enlarging_at_ten_thousand() {
    use super::expand::MAY_POS;
    let labels = |prefix: &str, n: u32| -> Vec<String> { (0..n).map(|at| format!("{prefix}{at:05}")).collect() };
    let small_object = |c: &mut Checker| {
        let (int, nil) = (constr(c, INT, &[]), nil_at(c, 2));
        obj(c, &[("a", false, int)], nil).0
    };
    let run = |n: u32| -> [u64; 6] {
        let mut c = checker(Mode::Success);
        let objects: Vec<Ty> = (0..n).map(|_| small_object(&mut c)).collect();
        let wide_tuple = tuple(&mut c, &objects);
        let wide = steps::scope(|| assert_ne!(c.enlarge_type(wide_tuple).0, wide_tuple));
        let unit = constr(&mut c, UNIT, &[]);
        let mut function = small_object(&mut c);
        for _ in 0..n {
            function = arrow(&mut c, &[unit], function);
        }
        let nodes = c.g.nodes.len();
        let deep = steps::scope(|| assert_ne!(c.enlarge_type(function).0, function));
        assert!(c.g.nodes.len() >= nodes + n as usize);
        let names = labels("f", n);
        let int = constr(&mut c, INT, &[]);
        let list: Vec<(&str, bool, Ty)> = names.iter().map(|label| (label.as_str(), false, int)).collect();
        let nil = nil_at(&mut c, 2);
        let (object, _) = obj(&mut c, &list, nil);
        let fields = steps::scope(|| assert_ne!(c.enlarge_type(object).0, object));
        let tags = labels("T", n);
        let list: Vec<(&str, Tag)> = tags.iter().map(|label| (label.as_str(), Tag::Present(Some(int)))).collect();
        let nil = nil_at(&mut c, 2);
        let row = variant_at(&mut c, 2, &list, nil, true, NONE);
        let rows = steps::scope(|| assert_ne!(c.enlarge_type(row).0, row));
        let co = declared(&mut c, &vec![MAY_POS; n as usize]);
        let objects: Vec<Ty> = (0..n).map(|_| small_object(&mut c)).collect();
        let applied = constr(&mut c, co, &objects);
        let arguments = steps::scope(|| assert_ne!(c.enlarge_type(applied).0, applied));
        let objects: Vec<Ty> = (0..n).map(|_| small_object(&mut c)).collect();
        let mut below = tuple(&mut c, &objects);
        for _ in 0..n {
            below = arrow(&mut c, &[unit], below);
        }
        let path = steps::scope(|| assert_ne!(c.enlarge_type(below).0, below));
        assert!(c.enlarging.is_empty() && c.enlarged.is_empty());
        [wide, deep, fields, rows, arguments, path]
    };
    let (small, large) = (run(1_000), run(10_000));
    for (at, (s, l)) in small.iter().zip(large).enumerate() {
        let factor = if at == 3 { 14 } else { 11 };
        assert!(l <= s * factor, "shape {at}: {s} steps at 1,000, {l} at 10,000");
        assert!(*s >= 1_000, "shape {at} is vacuous: {s}");
    }
}

/// What the inclusion check of a [`Relating`] supplier does with the
/// checker it is handed. OCaml's `!package_subtype` is
/// `Includemod.modtypes`, which compares the items of two signatures
/// with `Ctype.moregeneral` (a value, includecore.ml:47) and
/// `Ctype.equal` (a type declaration, includecore.ml:92-157): the real
/// supplier calls the kernel's own relations on this `Checker`.
#[derive(Clone, Copy)]
enum Runs {
    /// No relation: two signatures without items.
    Nothing,
    /// The first statement of the outer `moregen` and of `eqtype_list`
    /// (compiler/ml/ctype.ml:3089, 3358) and nothing else:
    /// `Checker::empty_scopes`. A stand-in that runs before R3i is
    /// built.
    Empties,
    /// What a relation does to `Checker::related`, and nothing else:
    /// the table cleared and the pair entered. A stand-in that runs
    /// before R3i is built.
    Table(Ty, Ty),
    /// `Checker::equal` of two empty lists.
    Equal,
    /// `Checker::equal`, without renaming, of the two types.
    EqualPair(Ty, Ty),
    /// `Checker::equal` WITH renaming of the two (different) variables,
    /// as `Includecore` compares the parameters of two declarations
    /// (includecore.ml:92-157).
    EqualRenaming(Ty, Ty),
}

/// A supplier whose two module types (7 and 8) are different paths and
/// always compatible, after running [`Runs`]. A name is its position:
/// two arguments at the same position have the same name. No module
/// type has an answer for a name it does not list.
struct Relating {
    runs: Runs,
}

impl Relating {
    fn run(&mut self, c: &mut Checker) -> bool {
        match self.runs {
            Runs::Nothing => {}
            Runs::Empties => c.empty_scopes(),
            Runs::Table(left, right) => {
                c.related.keys.clear();
                c.related.keys.insert(super::unify::PairSet::key(left, right));
            }
            Runs::Equal => assert!(c.equal(self, false, &[], &[])),
            Runs::EqualPair(left, right) => assert!(!c.equal(self, false, &[left], &[right])),
            Runs::EqualRenaming(left, right) => assert!(c.equal(self, true, &[left], &[right])),
        }
        true
    }
}

impl Outside for Relating {
    fn packages(&mut self, _: &mut Checker) -> Result<(), Clash> {
        Ok(())
    }
    fn compare_names(&mut self, _: &mut Checker, left: u32, right: u32) -> std::cmp::Ordering {
        left.cmp(&right)
    }
    fn complete(&mut self, _: &mut Checker, _: u32, _: u32, _: u32) -> Completion {
        Completion::Missing
    }
    fn compatible(&mut self, c: &mut Checker, _: Node, _: Node) -> bool {
        self.run(c)
    }
    fn same_path(&mut self, _: &mut Checker, _: u32, _: u32) -> bool {
        false
    }
    fn subtype(&mut self, c: &mut Checker, _: Node, _: Node) -> bool {
        self.run(c)
    }
    fn fresh_abstract(&mut self, c: &mut Checker, name: u32) -> Result<u32, Clash> {
        Fresh::default().fresh_abstract(c, name)
    }
    fn compare(&mut self, _: &mut Checker, _: u32, _: u32) -> DeclMatch {
        panic!("no data types")
    }
}

/// A checker at level 2 whose declarations are a [`Relating`].
fn relating(mode: Mode, runs: Runs) -> (Checker, Relating) {
    (checker(mode), Relating { runs })
}

/// `'a. (first, second)` twice, over two new universal variables `u`
/// and `v`: element `package` is a package without arguments (or, with
/// `int`, with one argument `int` under the name 0) of the module type 7
/// on the left and 8 on the right; the other element is the variable.
/// Returns the two types and `[u, v]`.
fn package_and_univar(c: &mut Checker, package: usize, int: bool) -> ([Ty; 2], [Ty; 2]) {
    let vars = [univar_at(c, 2), univar_at(c, 2)];
    let types = [0, 1].map(|side| {
        let arguments = if int { vec![constr(c, INT, &[])] } else { Vec::new() };
        let module = package_at(c, 2, 7 + side as u32, 0, &arguments);
        let mut elements = [vars[side]; 2];
        elements[package] = module;
        let body = tuple(c, &elements);
        poly_of(c, 2, body, &[vars[side]])
    });
    (types, vars)
}

/// The scopes of universal variables are emptied by an entry that runs
/// INSIDE a polymorphic body, and come back when that body is left
/// (CHECKER_REWRITE 8.6, decision 127; 8.13, "The scopes after an
/// inclusion check"). OCaml: `univar_pairs` is one global;
/// `enter_poly` puts `old_univars` back at its own exit only
/// (compiler/ml/ctype.ml:1675, 1678); the outer `moregen` (3089) and
/// `eqtype_list` (3358), which `unify_package` reaches through
/// `!package_subtype` (2172-2180), start with `current_univar_pairs ()
/// := []`. So the next pair of universal variables of the same body has
/// no entry in `unify_univar` (`[] -> raise (Unify [])`, 1559).
///
/// Witnesses, each the shape of a source program of 8.13 that OCaml
/// refuses or accepts, with a supplier whose inclusion check does what
/// the entry of a relation does to the scopes ([`Runs::Empties`]; the
/// tests with the relation itself are
/// `an_inclusion_check_that_runs_a_relation_empties_the_scopes` and
/// `a_coercion_whose_inclusion_check_runs_a_relation`):
/// - UPkgFirst, `'a. (module(S), 'a)` against `'a. (module(T), 'a)`:
///   REFUSED. The package pair is unified first, the check empties the
///   scopes, the pair of the two variables clashes.
/// - UVarFirst, `'a. ('a, module(S))`: accepted, the variables are
///   paired before the check.
/// - UEmptyFirst, UPkgFirst with a check that runs nothing: accepted.
/// - `('a. (module(S), 'a), 'b. 'b)`: REFUSED in its first element, and
///   with that element `'a. ('a, module(S))` accepted: the scope of the
///   SECOND polymorphic type is read, because the first put the floor
///   back when it was left.
///
/// After each call no scope is open and the floor is 0, on both
/// answers. Seen to fail with `empty_scopes` storing nothing (the first
/// and fourth witnesses are accepted), and with `leave_poly` not
/// putting the floor back (the floor is 1 after the first witness).
#[test]
fn emptied_scopes_come_back_when_the_polymorphic_type_is_left() {
    for mode in [Mode::Success, Mode::Explain] {
        for (package, runs, accepted) in
            [(0, Runs::Empties, false), (1, Runs::Empties, true), (0, Runs::Nothing, true)]
        {
            let (mut c, mut outside) = relating(mode, runs);
            let ([left, right], [u, v]) = package_and_univar(&mut c, package, false);
            assert_eq!(
                c.unify(&mut outside, left, right).is_ok(),
                accepted,
                "package at {package}"
            );
            assert!(c.scopes.is_empty() && c.frames.is_empty());
            assert_eq!(c.scope_floor, 0);
            if accepted {
                assert_eq!(c.g.repr(u), c.g.repr(v));
            }
        }
        for (package, accepted) in [(0, false), (1, true)] {
            let (mut c, mut outside) = relating(mode, Runs::Empties);
            let ([l1, r1], _) = package_and_univar(&mut c, package, false);
            let (a, b) = (univar_at(&mut c, 2), univar_at(&mut c, 2));
            let (l2, r2) = (poly_of(&mut c, 2, a, &[a]), poly_of(&mut c, 2, b, &[b]));
            let (left, right) = (tuple(&mut c, &[l1, l2]), tuple(&mut c, &[r1, r2]));
            assert_eq!(
                c.unify(&mut outside, left, right).is_ok(),
                accepted,
                "package at {package}"
            );
            assert!(c.scopes.is_empty() && c.frames.is_empty());
            assert_eq!(c.scope_floor, 0);
        }
    }
}

/// A relation that runs while another relation runs has a table of
/// pairs of its own, and the outer one has its table again afterwards
/// (`Type_pairs.create` a call, compiler/ml/ctype.ml:3115, 3370;
/// CHECKER_REWRITE 8.6, decision 128): `Checker::enter_relation` and
/// `Checker::leave_relation`, which the entries of `moregen` and
/// `equal` call. The first relation shelves nothing; one entered inside
/// it finds an empty table; the outer table comes back with its pair,
/// and the inner table is kept for the next nested relation (no
/// allocation a relation). Seen to fail with `enter_relation` shelving
/// nothing (the inner relation finds the outer pair).
#[test]
fn a_relation_inside_a_relation_has_a_table_of_its_own() {
    let mut c = checker(Mode::Success);
    let key = super::unify::PairSet::key;
    let [x, y, z] = [(); 3].map(|()| var(&mut c));
    for _ in 0..2 {
        c.enter_relation();
        assert!(c.related_shelf.is_empty(), "the first relation moves no table");
        c.related.keys.clear();
        c.related.keys.insert(key(x, y));
        c.enter_relation();
        assert!(c.related.keys.is_empty());
        c.related.keys.insert(key(y, z));
        c.enter_relation();
        assert!(c.related.keys.is_empty());
        c.leave_relation();
        assert!(c.related.keys.contains(&key(y, z)) && c.related.keys.len() == 1);
        c.leave_relation();
        assert!(c.related.keys.contains(&key(x, y)) && c.related.keys.len() == 1);
        c.leave_relation();
        assert_eq!((c.relating, c.related_shelf.len(), c.related_spare.len()), (0, 0, 2));
    }
}

/// The package arm of `subtype_rec` inside a polymorphic type
/// (compiler/ml/ctype.ml:4073-4100 under 4063-4072; CHECKER_REWRITE
/// 8.6, decision 127): the trial empties the scopes. `cstrs'` is built
/// BEFORE the trial and holds the list as it was (4083); the `unify` of
/// the trial is the typer's (`unify_pairs (ref env) ty1 ty2 []`,
/// 2769-2773); every constraint made afterwards, until `enter_poly`
/// puts `old_univars` back (1675), holds `[]`, and a pair of universal
/// variables among them clashes when it is forced (1559).
///
/// Witnesses, each the shape of a coercion of 8.13, the supplier's
/// check running nothing unless said:
/// - PkgFirst, `'a. (module(S with type t = int), 'a)` against the same
///   with `T`: REFUSED when forced. The constraints: `(int, int)` under
///   the scope, then `(u, v)` under NO scope.
/// - VarFirst, `'a. ('a, module(S with type t = int))`: accepted;
///   both constraints are under the scope.
/// - EmptyFirst, `'a. (module(S), 'a)` with no item: accepted; no pair
///   is unified in the trial and the check runs no relation.
/// - PkgNoCstr, the same when the check empties the scopes
///   ([`Runs::Empties`], what the entry of a relation does): REFUSED.
/// - `'a. ('b. (module(S with type t = int), 'b), 'a)`: `(int, int)`
///   under the inner scope, `(b1, b2)` under none, `(a1, a2)` under the
///   OUTER scope: the `Leave` frame of the inner type put the floor and
///   the chain back.
///
/// Seen to fail against the prototype with `empty_scopes` left out of
/// the trial (PkgFirst is accepted), with `out.held` not set to `NONE`
/// after it (the same), and with the frames of the trial constrained
/// after `out.held` is cut (the first constraint of PkgFirst is under no
/// scope).
///
/// Reaches: R3g, R3q, R3j.
#[test]
fn a_trial_of_two_packages_empties_the_scopes_of_the_body_it_is_in() {
    for mode in [Mode::Success, Mode::Explain] {
        let mut out = Coercion::default();
        for (package, int, runs, scopes, accepted) in [
            (0, true, Runs::Nothing, vec![0, NONE], false),
            (1, true, Runs::Nothing, vec![0, 0], true),
            (0, false, Runs::Nothing, vec![0], true),
            (0, false, Runs::Empties, vec![NONE], false),
        ] {
            let (mut c, mut outside) = relating(mode, runs);
            let ([left, right], [u, v]) = package_and_univar(&mut c, package, int);
            c.subtype(&mut outside, left, right, &mut out).unwrap();
            assert_subtype_left(&c, &out);
            let held: Vec<u32> = out.constraints.iter().map(|k| k.scopes).collect();
            assert_eq!(held, scopes, "package at {package}, int {int}");
            let last = pairs(&mut c, &out)[if package == 0 { out.constraints.len() - 1 } else { 0 }];
            assert_eq!(last, [u, v]);
            assert_eq!(
                c.force_subtype(&mut outside, &out).is_ok(),
                accepted,
                "package at {package}, int {int}"
            );
            assert_subtype_left(&c, &out);
            if !accepted && mode == Mode::Explain {
                assert_eq!(c.subtype_trace.last(), Some(&[u, v]));
            }
        }

        let (mut c, mut outside) = relating(mode, Runs::Nothing);
        let ([l1, r1], [b1, b2]) = package_and_univar(&mut c, 0, true);
        let (a1, a2) = (univar_at(&mut c, 2), univar_at(&mut c, 2));
        let (t1, t2) = (tuple(&mut c, &[l1, a1]), tuple(&mut c, &[r1, a2]));
        let (left, right) = (poly_of(&mut c, 2, t1, &[a1]), poly_of(&mut c, 2, t2, &[a2]));
        c.subtype(&mut outside, left, right, &mut out).unwrap();
        assert_subtype_left(&c, &out);
        let held: Vec<u32> = out.constraints.iter().map(|k| k.scopes).collect();
        assert_eq!(held, [1, NONE, 0]);
        assert_eq!(pairs(&mut c, &out)[1..], [[b1, b2], [a1, a2]]);
        assert!(c.force_subtype(&mut outside, &out).is_err());
        assert_subtype_left(&c, &out);
    }
}

/// The table of pairs of `subtype_rec` is its own (`subtypes ()`,
/// compiler/ml/ctype.ml:3611-3612, one global cleared at 4213 and 4217),
/// and a relation the inclusion check of two packages runs inside the
/// walk has another (`Type_pairs.create`, 3115, 3370): CHECKER_REWRITE
/// 8.6, decision 128.
///
/// Witness: `(module(S), x)` against `(module(T), y)` with a check
/// that does to `Checker::related` what a relation on `(x, y)` does
/// ([`Runs::Table`]): the walk meets `(x, y)` AFTER the check and its
/// constraint is collected. Seen to fail against the prototype with
/// `subtype_pair` reading `Checker::related` (no constraint: the
/// coercion would be accepted without `x` and `y` being unified).
///
/// Reaches: R3g, R3j.
#[test]
fn the_pairs_of_a_coercion_are_not_those_of_a_relation_run_inside_it() {
    let mut c = checker(Mode::Success);
    let (x, y) = (var(&mut c), var(&mut c));
    let mut outside = Relating { runs: Runs::Table(x, y) };
    let (p1, p2) = (package_at(&mut c, 2, 7, 0, &[]), package_at(&mut c, 2, 8, 0, &[]));
    let (left, right) = (tuple(&mut c, &[p1, x]), tuple(&mut c, &[p2, y]));
    let mut out = Coercion::default();
    c.subtype(&mut outside, left, right, &mut out).unwrap();
    assert_subtype_left(&c, &out);
    assert_eq!(pairs(&mut c, &out), [[x, y]]);
}

/// The same structures with a supplier that calls the kernel's own
/// relation on the checker it is handed, as the real one will
/// ([`Runs::Equal`], [`Runs::EqualPair`], [`Runs::EqualRenaming`]):
/// the entries of `moregen` and `equal` call `Checker::empty_scopes`
/// (compiler/ml/ctype.ml:3089, 3358) and `Checker::enter_relation`
/// (CHECKER_REWRITE 8.6, decisions 127 and 128).
///
/// - Unification (programs UPkgFirst, UVarFirst, UEmptyFirst of 8.13):
///   `'a. (module(S), 'a)` is REFUSED when the check runs `equal`,
///   `'a. ('a, module(S))` accepted, and the first accepted when the
///   check runs nothing.
/// - A relation inside a relation, the table: `equal` of `(module(S),
///   x)` and `(module(T), y)` where the check runs `equal` on `(x,
///   y)`: the outer `equal` answers `false` (with one shared table the
///   inner pair is found and `x` against `y` is skipped).
/// - A relation inside a relation, the renaming (`subst` is a list a
///   call, ctype.ml:3370): `equal` with renaming of `(a, module(S), a)`
///   and `(b, module(T), c)`, where the check runs `equal` with
///   renaming on two other variables, answers `false`: `a` is renamed
///   to `b` before the check and is still renamed to `b` after it.
///   And `(a, module(S), a)` against `(b, module(T), b)` answers
///   `true`, also when the check renames `a` itself to another
///   variable (the inner row of `a` is not the outer one's).
///
/// - `'a. ('b. ('b, module(S)), 'a)` against the same with `T`, by
///   `equal` and by unification: accepted; the exit of the inner type
///   puts the scopes back for the pair of `'a`.
///
/// Seen to fail with `equal` not emptying the scopes (the first witness
/// is accepted), with `enter_relation` shelving nothing (the table
/// witness answers `true`), with the table shelved and the renaming
/// not, and with `unshelve_related` not writing the outer renaming
/// again (the renaming witness: `a` against `b` a second time is
/// refused), and with `relate_frames` cutting the scopes without
/// putting the floor back (the nested witness is refused by `equal`),
/// and with `relate_run` not calling `leave_scopes` on a failure (the
/// floor is 1 after a refused `equal`).
#[test]
fn an_inclusion_check_that_runs_a_relation_empties_the_scopes() {
    for (package, runs, accepted) in [(0, Runs::Equal, false), (1, Runs::Equal, true), (0, Runs::Nothing, true)] {
        let (mut c, mut outside) = relating(Mode::Success, runs);
        let ([left, right], _) = package_and_univar(&mut c, package, false);
        assert_eq!(c.unify(&mut outside, left, right).is_ok(), accepted, "package at {package}");
        assert!(c.scopes.is_empty() && c.frames.is_empty() && c.scope_floor == 0 && c.relating == 0);
    }

    let mut c = checker(Mode::Success);
    let (x, y) = (var(&mut c), var(&mut c));
    let mut outside = Relating { runs: Runs::EqualPair(x, y) };
    let (p1, p2) = (package_at(&mut c, 2, 7, 0, &[]), package_at(&mut c, 2, 8, 0, &[]));
    let (left, right) = (tuple(&mut c, &[p1, x]), tuple(&mut c, &[p2, y]));
    assert!(!c.equal(&mut outside, false, &[left], &[right]));
    assert!(c.related_shelf.is_empty() && c.relating == 0);

    // A relation that fails inside a polymorphic type after the check
    // emptied the scopes leaves the floor where its entry put it.
    let (mut c, mut outside) = relating(Mode::Success, Runs::Equal);
    let ([left, right], _) = package_and_univar(&mut c, 0, false);
    assert!(!c.equal(&mut outside, false, &[left], &[right]));
    assert!(c.scopes.is_empty() && c.scope_floor == 0 && c.frames.is_empty());

    // `'a. ('b. ('b, module(S)), 'a)`: the check empties the scopes
    // inside the inner type, whose exit puts them back for `'a`.
    for (relation, unified) in [(true, false), (false, true)] {
        let (mut c, mut outside) = relating(Mode::Success, Runs::Equal);
        let ([l1, r1], _) = package_and_univar(&mut c, 1, false);
        let (a1, a2) = (univar_at(&mut c, 2), univar_at(&mut c, 2));
        let (t1, t2) = (tuple(&mut c, &[l1, a1]), tuple(&mut c, &[r1, a2]));
        let (left, right) = (poly_of(&mut c, 2, t1, &[a1]), poly_of(&mut c, 2, t2, &[a2]));
        assert!(!relation || c.equal(&mut outside, false, &[left], &[right]));
        assert!(!unified || c.unify(&mut outside, left, right).is_ok());
        assert!(c.scopes.is_empty() && c.scope_floor == 0);
    }

    for inner_renames_a in [false, true] {
        let mut c = checker(Mode::Success);
        let [a, b, d, p, q] = [(); 5].map(|()| var(&mut c));
        let runs = if inner_renames_a { Runs::EqualRenaming(a, q) } else { Runs::EqualRenaming(p, q) };
        let mut outside = Relating { runs };
        let (p1, p2) = (package_at(&mut c, 2, 7, 0, &[]), package_at(&mut c, 2, 8, 0, &[]));
        let left = tuple(&mut c, &[a, p1, a]);
        let (same, other) = (tuple(&mut c, &[b, p2, b]), tuple(&mut c, &[b, p2, d]));
        assert!(
            c.equal(&mut outside, true, &[left], &[same]),
            "the inner relation renames a: {inner_renames_a}"
        );
        assert!(
            !c.equal(&mut outside, true, &[left], &[other]),
            "the inner relation renames a: {inner_renames_a}"
        );
        assert!(c.related_shelf.is_empty() && c.relating == 0);
    }
}

/// The package arm of `subtype_rec` with a supplier that calls the
/// kernel's own relation (compiler/ml/ctype.ml:4089-4098; CHECKER_REWRITE
/// 8.6, decisions 127 and 128).
///
/// - PkgNoCstr of 8.13, `'a. (module(S), 'a)` with no completed pair:
///   the check runs `equal`, whose entry empties the scopes; the
///   constraint `(u, v)` is under no scope and forcing REFUSES.
/// - The table of subtyping: the check runs `equal` on `(x, y)`, which
///   enters the pair in ITS table and answers `false`; the walk's
///   constraint `(x, y)` is still collected.
///
/// Passed against the prototype; seen to fail there with `equal` not
/// emptying the scopes (the constraint is under scope 0) and with
/// `subtype_pair` reading `Checker::related` (no constraint).
///
/// Reaches: R3g, R3j.
#[test]
fn a_coercion_whose_inclusion_check_runs_a_relation() {
    let mut out = Coercion::default();
    let (mut c, mut outside) = relating(Mode::Success, Runs::Equal);
    let ([left, right], [u, v]) = package_and_univar(&mut c, 0, false);
    c.subtype(&mut outside, left, right, &mut out).unwrap();
    assert_subtype_left(&c, &out);
    assert_eq!((pairs(&mut c, &out), out.constraints[0].scopes), (vec![[u, v]], NONE));
    assert!(c.force_subtype(&mut outside, &out).is_err());

    let mut c = checker(Mode::Success);
    let (x, y) = (var(&mut c), var(&mut c));
    let mut outside = Relating { runs: Runs::EqualPair(x, y) };
    let (p1, p2) = (package_at(&mut c, 2, 7, 0, &[]), package_at(&mut c, 2, 8, 0, &[]));
    let (left, right) = (tuple(&mut c, &[p1, x]), tuple(&mut c, &[p2, y]));
    c.subtype(&mut outside, left, right, &mut out).unwrap();
    assert_subtype_left(&c, &out);
    assert_eq!(pairs(&mut c, &out), [[x, y]]);
}

// ---------------------------------------------------------------------------
// The twelfth turn: what the reviews of the kernel left owed
// (CHECKER_REWRITE 8.6, decisions 129 and later).
// ---------------------------------------------------------------------------

/// A walk an inclusion check starts on the checker it is handed.
#[derive(Clone, Copy, Debug)]
enum Walk {
    Unify,
    Equal,
    Moregeneral,
}

/// A supplier whose inclusion check runs the kernel's own walks over
/// PACKAGES, as `Includemod.modtypes` does when an item of the two
/// signatures has a package in its type (`!package_subtype`,
/// compiler/ml/ctype.ml:2178-2179; typemod.ml:1224-1238). Each call of
/// `compatible` or `subtype` records the two paths in `asked` and takes
/// the next entry of `plan`: the walk, its two types and the answer it
/// must give. A check that finds the plan empty runs nothing. Every
/// check answers `true`. Names are positions.
struct Nesting {
    plan: RefCell<Vec<(Walk, Ty, Ty, bool)>>,
    asked: Rc<RefCell<Vec<(u32, u32)>>>,
}

impl Nesting {
    fn check(&mut self, c: &mut Checker, left: Node, right: Node) -> bool {
        let path = |c: &Checker, node: Node| match c.extras.descriptors[node.a as usize] {
            ExtraDescriptor::Package(row) => c.extras.packages[row as usize].path,
            _ => panic!("not a package"),
        };
        self.asked.borrow_mut().push((path(c, left), path(c, right)));
        let next = {
            let mut plan = self.plan.borrow_mut();
            if plan.is_empty() { None } else { Some(plan.remove(0)) }
        };
        if let Some((walk, l, r, expected)) = next {
            let answer = match walk {
                Walk::Unify => c.unify(self, l, r).is_ok(),
                Walk::Equal => c.equal(self, false, &[l], &[r]),
                Walk::Moregeneral => c.moregeneral(self, false, l, r),
            };
            assert_eq!(answer, expected, "{walk:?} inside the check");
        }
        true
    }
}

impl Outside for Nesting {
    fn packages(&mut self, _: &mut Checker) -> Result<(), Clash> {
        Ok(())
    }
    fn compare_names(&mut self, _: &mut Checker, left: u32, right: u32) -> std::cmp::Ordering {
        left.cmp(&right)
    }
    fn complete(&mut self, _: &mut Checker, _: u32, _: u32, _: u32) -> Completion {
        Completion::Missing
    }
    fn compatible(&mut self, c: &mut Checker, left: Node, right: Node) -> bool {
        self.check(c, left, right)
    }
    fn same_path(&mut self, _: &mut Checker, _: u32, _: u32) -> bool {
        false
    }
    fn subtype(&mut self, c: &mut Checker, left: Node, right: Node) -> bool {
        self.check(c, left, right)
    }
    fn fresh_abstract(&mut self, _: &mut Checker, _: u32) -> Result<u32, Clash> {
        panic!("no pattern")
    }
    fn compare(&mut self, _: &mut Checker, _: u32, _: u32) -> DeclMatch {
        panic!("no pattern")
    }
}

/// A walk the supplier of package declarations starts finds the
/// supplier (CHECKER_REWRITE 8.6, decision 129; item 3 of the eleventh
/// turn's list). OCaml's `!package_subtype` is one global reference
/// that every `unify_package` reads, the one inside an inclusion check
/// too:
///
/// ```text
/// let eq_package_path env p1 p2 =
///   Path.same p1 p2
///   || Path.same (normalize_package_path env p1) (normalize_package_path env p2)
/// ...
///   unify_list (List.map snd ntl1) (List.map snd ntl2);
///   if
///     eq_package_path env p1 p2
///     || !package_subtype env p1 n1 tl1 p2 n2 tl2
///        && !package_subtype env p2 n2 tl2 p1 n1 tl1
///   then ()
///   else raise Not_found
/// ```
///
/// (compiler/ml/ctype.ml:2110-2112, 2175-2181.)
///
/// Witnesses, the outer walk always `unify` of `module(7)` and
/// `module(8)`, whose check is asked once and runs, by each of `unify`,
/// `equal` and `moregeneral`:
/// - two packages of ONE path, `module(9 with 0 = int)` twice:
///   accepted, and the supplier is not asked about them (`Path.same`);
/// - two packages of the paths 9 and 10: accepted, and the supplier is
///   asked about `(9, 10)` INSIDE the check of `(7, 8)`.
///
/// Seen to fail with `unify_package` and `package_end` taking a
/// supplier that the checker held out of it for their calls: every inner
/// walk answers `false`.
#[test]
fn a_walk_the_supplier_starts_finds_the_supplier() {
    for walk in [Walk::Unify, Walk::Equal, Walk::Moregeneral] {
        for other in [9, 10] {
            let mut c = checker(Mode::Success);
            let ints = [constr(&mut c, INT, &[]), constr(&mut c, INT, &[])];
            let inner = [package_at(&mut c, 2, 9, 0, &ints[..1]), package_at(&mut c, 2, other, 0, &ints[1..])];
            let asked = Rc::new(RefCell::new(Vec::new()));
            let mut outside = Nesting {
                plan: RefCell::new(vec![(walk, inner[0], inner[1], true)]),
                asked: asked.clone(),
            };
            let (left, right) = (package_at(&mut c, 2, 7, 0, &[]), package_at(&mut c, 2, 8, 0, &[]));
            assert!(c.unify(&mut outside, left, right).is_ok(), "{walk:?}, the inner paths 9 and {other}");
            let expected: &[(u32, u32)] = if other == 9 { &[(7, 8)] } else { &[(7, 8), (9, 10)] };
            assert_eq!(*asked.borrow(), expected, "{walk:?}, the inner paths 9 and {other}");
            assert!(c.frames.is_empty() && c.saved.is_empty() && c.relating == 0);
        }
    }
}

/// The nesting of inclusion checks ends where the supplier's does
/// (CHECKER_REWRITE 8.6, decision 129): the kernel adds no bound and
/// holds nothing a level of nesting, beyond the frames of each walk.
/// Witness: a chain `(7, 8)` -> `(9, 10)` -> `(11, 12)` -> `(13, 14)`,
/// each check unifying the next pair of packages and the last running
/// nothing; then the same from `subtype`, whose trial asks ONE
/// direction (`!package_subtype env p1 nl1 tl1 p2 nl2 tl2`,
/// compiler/ml/ctype.ml:4092) and whose check unifies `(9, 10)`.
/// `asked` is the order of the calls, outermost first. Seen to fail
/// with the supplier taken out for its calls (the first inner
/// unification is refused).
#[test]
fn nested_inclusion_checks_end_with_the_supplier() {
    let mut c = checker(Mode::Success);
    let package = |c: &mut Checker, path: u32| package_at(c, 2, path, 0, &[]);
    let chain: Vec<Ty> = (7..15).map(|path| package(&mut c, path)).collect();
    let asked = Rc::new(RefCell::new(Vec::new()));
    let mut outside = Nesting {
        plan: RefCell::new(vec![
            (Walk::Unify, chain[2], chain[3], true),
            (Walk::Unify, chain[4], chain[5], true),
            (Walk::Unify, chain[6], chain[7], true),
        ]),
        asked: asked.clone(),
    };
    assert!(c.unify(&mut outside, chain[0], chain[1]).is_ok());
    assert_eq!(*asked.borrow(), [(7, 8), (9, 10), (11, 12), (13, 14)]);
    assert!(c.frames.is_empty() && c.saved.is_empty());

    let mut c = checker(Mode::Success);
    let chain: Vec<Ty> = (7..11).map(|path| package(&mut c, path)).collect();
    let asked = Rc::new(RefCell::new(Vec::new()));
    let mut outside = Nesting {
        plan: RefCell::new(vec![(Walk::Unify, chain[2], chain[3], true)]),
        asked: asked.clone(),
    };
    let mut out = Coercion::default();
    c.subtype(&mut outside, chain[0], chain[1], &mut out)
        .unwrap();
    assert_eq!(*asked.borrow(), [(7, 8), (9, 10)]);
    assert!(out.constraints.is_empty() && c.subtyping.is_empty());
    // The trial was restored: the inner link is gone.
    assert_ne!(c.g.repr(chain[2]), c.g.repr(chain[3]));
}

/// One thing an inclusion check does with the checker it is handed.
type Check = Box<dyn Fn(&mut Checker)>;

/// A supplier whose `n`-th inclusion check (`compatible` or `subtype`,
/// counted together) runs the `n`-th entry of `plan` and answers
/// `true`; a check past the plan runs nothing. Names are positions and
/// no module type completes a name.
struct Checks {
    plan: Vec<Check>,
    next: std::cell::Cell<usize>,
}

impl Checks {
    fn check(&mut self, c: &mut Checker) -> bool {
        let at = self.next.get();
        self.next.set(at + 1);
        if let Some(check) = self.plan.get(at) {
            check(c);
        }
        true
    }
}

impl Outside for Checks {
    fn packages(&mut self, _: &mut Checker) -> Result<(), Clash> {
        Ok(())
    }
    fn compare_names(&mut self, _: &mut Checker, left: u32, right: u32) -> std::cmp::Ordering {
        left.cmp(&right)
    }
    fn complete(&mut self, _: &mut Checker, _: u32, _: u32, _: u32) -> Completion {
        Completion::Missing
    }
    fn compatible(&mut self, c: &mut Checker, _: Node, _: Node) -> bool {
        self.check(c)
    }
    fn same_path(&mut self, _: &mut Checker, _: u32, _: u32) -> bool {
        false
    }
    fn subtype(&mut self, c: &mut Checker, _: Node, _: Node) -> bool {
        self.check(c)
    }
    fn fresh_abstract(&mut self, _: &mut Checker, _: u32) -> Result<u32, Clash> {
        panic!("no pattern")
    }
    fn compare(&mut self, _: &mut Checker, _: u32, _: u32) -> DeclMatch {
        panic!("no pattern")
    }
}

/// A [`Checks`] at its first check.
fn with_checks(plan: Vec<Check>) -> Checks {
    Checks {
        plan,
        next: std::cell::Cell::new(0),
    }
}

/// Two packages without arguments of the module types 7 and 8.
fn two_packages(c: &mut Checker) -> [Ty; 2] {
    [package_at(c, 2, 7, 0, &[]), package_at(c, 2, 8, 0, &[])]
}

/// A polymorphic type entered INSIDE a body whose scopes were emptied
/// reads no scope below the floor (CHECKER_REWRITE 8.6, decision 127;
/// item 4 of the eleventh turn's list). OCaml's `enter_poly` computes
/// `known_univars` and the family of `univars_escape` from the list as
/// it IS, which an inclusion check has emptied
/// (compiler/ml/ctype.ml:1655-1669):
///
/// ```text
/// let enter_poly env univar_pairs t1 tl1 t2 tl2 f =
///   let old_univars = !univar_pairs in
///   let known_univars =
///     List.fold_left
///       (fun s (cl, _) -> add_univars s cl)
///       Type_set.empty old_univars
///   in
///   let tl1 = List.map repr tl1 and tl2 = List.map repr tl2 in
///   if
///     List.exists (fun t -> Type_set.mem t known_univars) tl1
///     && univars_escape env old_univars tl1 (newty (Tpoly (t2, tl2)))
///     || List.exists (fun t -> Type_set.mem t known_univars) tl2
///        && univars_escape env old_univars tl2 (newty (Tpoly (t1, tl1)))
///   then raise (Unify []);
/// ```
///
/// Witnesses, hand-built (one universal variable bound by two
/// polymorphic nodes; no source program builds them), the check of the
/// two packages emptying the scopes:
/// - `'b. (module(S), 'b. ('b, 'b))` against `'c. (module(T), 'd. ('d,
///   'b))`: ACCEPTED. The inner left type binds `b`, which the outer
///   scope knows, and `b` is free in the inner right type: with the
///   outer scope read, `known1` holds and `b` escapes. The list is
///   empty, so nothing is known.
/// - `'b. (module(S), 'b2. 'b2 'b. ('b2, 'b, 'c))` against `'c.
///   (module(T), 'd. 'e 'f. ('e, 'f, 'c))`: ACCEPTED. At the innermost
///   pair the middle scope is open and knows `b2`; the family of `{b2,
///   b}` gains `d` through it, and would gain `c` through the dead
///   outer scope (`b` is paired with `c` there), which is free in the
///   right type.
///
/// Seen to fail with `enter_poly` marking the known variables from
/// scope 0 (the first witness is refused) and with `univars_escape`
/// reading the scopes from 0 (the second is refused).
#[test]
fn a_polymorphic_type_entered_in_an_emptied_body_reads_no_dead_scope() {
    for mode in [Mode::Success, Mode::Explain] {
        let (mut c, mut outside) = relating(mode, Runs::Empties);
        let [p, q] = two_packages(&mut c);
        let [b, cc, d] = [(); 3].map(|()| univar_at(&mut c, 2));
        let (t1, t2) = (tuple(&mut c, &[b, b]), tuple(&mut c, &[d, b]));
        let (p2, q2) = (poly_of(&mut c, 2, t1, &[b]), poly_of(&mut c, 2, t2, &[d]));
        let (t1, t2) = (tuple(&mut c, &[p, p2]), tuple(&mut c, &[q, q2]));
        let (left, right) = (poly_of(&mut c, 2, t1, &[b]), poly_of(&mut c, 2, t2, &[cc]));
        assert!(
            c.unify(&mut outside, left, right).is_ok(),
            "the first witness, {mode:?}"
        );
        assert!(c.scopes.is_empty() && c.frames.is_empty() && c.scope_floor == 0);

        let (mut c, mut outside) = relating(mode, Runs::Empties);
        let [p, q] = two_packages(&mut c);
        let [b, b2, cc, d, e, f] = [(); 6].map(|()| univar_at(&mut c, 2));
        let (t1, t2) = (tuple(&mut c, &[b2, b, cc]), tuple(&mut c, &[e, f, cc]));
        let (p3, q3) = (poly_of(&mut c, 2, t1, &[b2, b]), poly_of(&mut c, 2, t2, &[e, f]));
        let (p2, q2) = (poly_of(&mut c, 2, p3, &[b2]), poly_of(&mut c, 2, q3, &[d]));
        let (t1, t2) = (tuple(&mut c, &[p, p2]), tuple(&mut c, &[q, q2]));
        let (left, right) = (poly_of(&mut c, 2, t1, &[b]), poly_of(&mut c, 2, t2, &[cc]));
        assert!(
            c.unify(&mut outside, left, right).is_ok(),
            "the second witness, {mode:?}"
        );
        assert!(c.scopes.is_empty() && c.frames.is_empty() && c.scope_floor == 0);
    }
}

/// A supplier that runs `moregeneral`, as `Includecore` does for two
/// values (includecore.ml:47): its entry empties the scopes and has a
/// table of pairs of its own (compiler/ml/ctype.ml:3088-3089, 3113-3115;
/// CHECKER_REWRITE 8.6, decisions 127 and 128):
///
/// ```text
/// let moregen inst_nongen type_pairs env patt subj =
///   current_univar_pairs () := [];
///   moregen inst_nongen type_pairs env patt subj
/// ...
///   let res =
///     try
///       moregen inst_nongen (Type_pairs.create 13) env patt subj;
/// ```
///
/// Witnesses:
/// - PkgNoCstr of 8.13 as a coercion, `'a. (module(S), 'a)` against
///   `'a. (module(T), 'a)`, no completed pair, the check running
///   `moregeneral(int, int)`: the constraint `(u, v)` is under NO
///   scope and forcing refuses.
/// - VarFirst, `'a. ('a, module(S))`: the constraint is under the
///   scope and forcing accepts.
/// - The same two by unification (UPkgFirst refused, UVarFirst
///   accepted).
/// - The outer table: `equal` of `(module(S), x)` and `(module(T),
///   y)`; the check finds the outer relation's table not empty, runs
///   `moregeneral(int, int)` and finds the same table afterwards; the
///   outer `equal` answers `false` (`x` is not `y`).
///
/// Seen to fail with `moregen` not emptying the scopes (the first
/// witness: the constraint is under scope 0) and with `moregen` not
/// calling `enter_relation` and `leave_relation` (the table witness:
/// the outer table is emptied).
#[test]
fn an_inclusion_check_that_runs_moregeneral() {
    let ints = |c: &mut Checker| -> Check {
        let (i1, i2) = (constr(c, INT, &[]), constr(c, INT, &[]));
        Box::new(move |c| assert!(c.moregeneral(&mut NoOutside, false, i1, i2)))
    };
    for (package, scopes) in [(0, NONE), (1, 0)] {
        let mut c = checker(Mode::Success);
        let plan = vec![ints(&mut c)];
        let mut outside = with_checks(plan);
        let ([left, right], [u, v]) = package_and_univar(&mut c, package, false);
        let mut out = Coercion::default();
        c.subtype(&mut outside, left, right, &mut out).unwrap();
        assert_subtype_left(&c, &out);
        assert_eq!((pairs(&mut c, &out), out.constraints[0].scopes), (vec![[u, v]], scopes));
        assert_eq!(c.force_subtype(&mut outside, &out).is_ok(), scopes != NONE);

        let mut c = checker(Mode::Success);
        let plan = vec![ints(&mut c)];
        let mut outside = with_checks(plan);
        let ([left, right], _) = package_and_univar(&mut c, package, false);
        assert_eq!(
            c.unify(&mut outside, left, right).is_ok(),
            scopes != NONE,
            "package at {package}"
        );
        assert!(c.scopes.is_empty() && c.scope_floor == 0 && c.relating == 0);
    }

    let mut c = checker(Mode::Success);
    let (i1, i2) = (constr(&mut c, INT, &[]), constr(&mut c, INT, &[]));
    let seen = Rc::new(std::cell::Cell::new(0));
    let count = seen.clone();
    let mut outside = with_checks(
        vec![Box::new(move |c| {
            let before = c.related.keys.clone();
            assert!(!before.is_empty(), "the outer relation entered its root pair");
            assert!(c.moregeneral(&mut NoOutside, false, i1, i2));
            assert!(c.related.keys == before, "the outer table after the inner relation");
            count.set(count.get() + 1);
        })],
    );
    let [p, q] = two_packages(&mut c);
    let (x, y) = (var(&mut c), var(&mut c));
    let (left, right) = (tuple(&mut c, &[p, x]), tuple(&mut c, &[q, y]));
    assert!(!c.equal(&mut outside, false, &[left], &[right]));
    assert_eq!(seen.get(), 1);
    assert!(c.related_shelf.is_empty() && c.relating == 0);
}

/// The `Leave` frame of subtyping puts back the FLOOR its entry found,
/// not only the scope it holds (`univar_pairs := old_univars`,
/// compiler/ml/ctype.ml:1675; CHECKER_REWRITE 8.6, decision 127).
///
/// Witness: `'a. ('b. (module(S with type t = int), 'b), 'c.
/// (module(S), 'c))` against the same with `T`. The first trial
/// unifies `int` with `int` under the typer's `unify`, which empties
/// the list (2773), so `(b, b')` is constrained under no scope; the
/// exit of `'b` puts the list of `'a` back; inside `'c` the second
/// trial unifies nothing and its check runs nothing, so `(c, c')` is
/// under the scope of `'c`. The constraints and their scopes (0 is the
/// scope of `'a`, 1 of `'b`, 2 of `'c`): `(int, int)` under 1, `(b,
/// b')` under none, `(c, c')` under 2.
///
/// Seen to fail with the `Leave` frame not writing the floor: the
/// floor is 2 when the walk ends (the second trial found it equal to
/// the length inside `'c`).
#[test]
fn the_leave_of_an_inner_polymorphic_type_puts_the_floor_back() {
    let (mut c, mut outside) = relating(Mode::Success, Runs::Nothing);
    let [a1, a2, b1, b2, c1, c2] = [(); 6].map(|()| univar_at(&mut c, 2));
    let side = |c: &mut Checker, path: u32, [a, b, cc]: [Ty; 3]| {
        let int = constr(c, INT, &[]);
        let (with_int, bare) = (package_at(c, 2, path, 0, &[int]), package_at(c, 2, path, 0, &[]));
        let (t1, t2) = (tuple(c, &[with_int, b]), tuple(c, &[bare, cc]));
        let (first, second) = (poly_of(c, 2, t1, &[b]), poly_of(c, 2, t2, &[cc]));
        let body = tuple(c, &[first, second]);
        poly_of(c, 2, body, &[a])
    };
    let (left, right) = (side(&mut c, 7, [a1, b1, c1]), side(&mut c, 8, [a2, b2, c2]));
    let mut out = Coercion::default();
    c.subtype(&mut outside, left, right, &mut out).unwrap();
    assert_subtype_left(&c, &out);
    let found: Vec<_> = out.constraints.iter().map(|k| (k.left, k.right, k.scopes)).collect();
    assert_eq!(found[1..], [(b1, b2, NONE), (c1, c2, 2)]);
    assert_eq!((found.len(), found[0].2), (3, 1));
    assert_eq!(out.scopes.iter().map(|held| held.parent).collect::<Vec<_>>(), [NONE, 0, 0]);
}

/// A relation that waited for an inner relation has its renaming
/// again as a LIST and with the trail length it had
/// (`Checker::unshelve_related`; `subst` is a `ref []` a call of
/// `equal`, compiler/ml/ctype.ml:3370, and `normalize_subst`,
/// 3187-3194, reads the list at every pair of variables):
///
/// ```text
/// let normalize_subst subst =
///   if
///     List.exists
///       (function
///         | {desc = Tlink _}, _ | _, {desc = Tlink _} -> true
///         | _ -> false)
///       !subst
///   then subst := List.map (fun (t1, t2) -> (repr t1, repr t2)) !subst
/// ```
///
/// Witness: `equal` with renaming of `(a, module(S), a2)` and `(b,
/// module(T), b)`. `a` is renamed to `b`; the check of the two
/// packages links `a` to `a2` (as an expansion with a constrained
/// parameter does inside an inclusion check) and THEN runs an `equal`
/// with renaming of two other variables; the pair `(a2, b)` is met
/// after it: the list is normalized, `a2` is renamed to `b`, the
/// answer is `true`. And `(a, module(S), a2)` against `(b, module(T),
/// d)` is `false`.
///
/// Seen to fail with `unshelve_related` not writing `renaming_trail`
/// (the inner relation's trail length is the current one, nothing is
/// normalized and `a2` has no row: `b` is taken, `false`), and with it
/// keeping the inner list in `renamed` (the outer pair `(a, b)` is
/// forgotten: the second witness answers `true`).
#[test]
fn the_outer_renaming_is_normalized_after_an_inner_relation() {
    for (same, expected) in [(true, true), (false, false)] {
        let mut c = checker(Mode::Success);
        let [a, a2, b, d, p, q] = [(); 6].map(|()| var(&mut c));
        let mut outside = with_checks(
            vec![Box::new(move |c| {
                c.g.link(a, a2);
                assert!(c.equal(&mut NoOutside, true, &[p], &[q]));
            })],
        );
        let [m, n] = two_packages(&mut c);
        let left = tuple(&mut c, &[a, m, a2]);
        let right = tuple(&mut c, &[b, n, if same { b } else { d }]);
        assert_eq!(
            c.equal(&mut outside, true, &[left], &[right]),
            expected,
            "same: {same}"
        );
        assert!(c.related_shelf.is_empty() && c.relating == 0);
        assert_eq!(c.g.repr(a), a, "the speculation of the outer relation is restored");
    }
}

/// `force_subtype` writes the floor of the scopes before EACH
/// constraint (`unify_pairs`: `univar_pairs := pairs`,
/// compiler/ml/ctype.ml:2769-2771, once a constraint at 4224), also
/// after a constraint whose unification emptied them:
///
/// ```text
/// let unify_pairs env ty1 ty2 pairs =
///   current_univar_pairs () := pairs;
///   unify env ty1 ty2
/// ```
///
/// Witness: `('a. (x, 'a), 'b. 'b)` coerced to `('a. (module(T), 'a),
/// 'b. 'b)`, `x` a variable: three constraints, `(x, module(T))` and
/// `(a, a')` under the scope of `'a`, `(b, b')` under that of `'b`.
/// Before the coercion is forced `x` is unified with `module(S)` (the
/// typer forces the annotation between `subtype` and the closure,
/// typecore.ml:3608): forcing the first constraint runs the inclusion
/// check of the two packages, which empties the scopes
/// ([`Runs::Empties`]). ACCEPTED: the second constraint assigns its
/// list again, and the third opens another scope.
///
/// Seen to fail with `force_subtype` writing the floor once before
/// the loop (the second constraint is refused).
#[test]
fn forcing_assigns_the_scopes_again_for_each_constraint() {
    for mode in [Mode::Success, Mode::Explain] {
        let (mut c, mut outside) = relating(mode, Runs::Empties);
        let [p, q] = two_packages(&mut c);
        let [a1, a2, b1, b2] = [(); 4].map(|()| univar_at(&mut c, 2));
        let x = var(&mut c);
        let (t1, t2) = (tuple(&mut c, &[x, a1]), tuple(&mut c, &[q, a2]));
        let (f1, f2) = (poly_of(&mut c, 2, t1, &[a1]), poly_of(&mut c, 2, t2, &[a2]));
        let (s1, s2) = (poly_of(&mut c, 2, b1, &[b1]), poly_of(&mut c, 2, b2, &[b2]));
        let (left, right) = (tuple(&mut c, &[f1, s1]), tuple(&mut c, &[f2, s2]));
        let mut out = Coercion::default();
        c.subtype(&mut outside, left, right, &mut out).unwrap();
        assert_eq!(out.constraints.iter().map(|k| k.scopes).collect::<Vec<_>>(), [0, 0, 1]);
        c.unify(&mut outside, x, p).unwrap();
        assert!(c.force_subtype(&mut outside, &out).is_ok(), "{mode:?}");
        assert_subtype_left(&c, &out);
        assert_eq!((c.g.repr(a1), c.g.repr(b1)), (c.g.repr(a2), c.g.repr(b2)));
    }
}

/// `matches` empties the scopes before its unification and puts
/// nothing back (compiler/ml/ctype.ml:3163-3174: its `unify` is the
/// typer's, `unify_pairs (ref env) ty1 ty2 []`, 2773; CHECKER_REWRITE
/// 8.6, decision 127, "Who empties").
///
/// Witness: the scope of `'a. 'a` against `'b. 'b` is entered by hand
/// (`enter_poly`), and `matches(a, b)` is asked while it is open:
/// `false` (`unify_univar` finds no entry, 1559), and the floor is the
/// length afterwards; popping the `LeavePoly` frame puts it back to 0.
/// With the scope read the two variables are a pair of it and the
/// answer is `true`.
///
/// Seen to fail with `matches` not calling `empty_scopes` (`true`).
#[test]
fn matches_with_a_scope_open_reads_no_scope() {
    let mut c = checker(Mode::Success);
    let (a, b) = (univar_at(&mut c, 2), univar_at(&mut c, 2));
    let (left, right) = (poly_of(&mut c, 2, a, &[a]), poly_of(&mut c, 2, b, &[b]));
    let (d1, d2) = (c.g.nodes[left.0 as usize], c.g.nodes[right.0 as usize]);
    c.enter_poly(d1, d2).unwrap();
    assert_eq!((c.scopes.len(), c.scope_floor), (1, 0));
    assert!(!c.matches(&mut NoOutside, a, b));
    assert_eq!((c.scopes.len(), c.scope_floor), (1, 1));
    // The pair of the bodies, then the frame that leaves the scope.
    c.frames.pop();
    let leave = c.frames.pop().unwrap();
    c.leave_poly(leave);
    assert_eq!((c.scopes.len(), c.scope_floor), (0, 0));
    assert!(c.frames.is_empty());
}

/// An attempt of pattern mode that fails AFTER an inclusion check
/// emptied the scopes inside it leaves the floor as its entry found
/// it (`Checker::recover`; `univar_pairs := old_univars; raise exn`,
/// compiler/ml/ctype.ml:1677-1679, on the way out of `enter_poly`,
/// before the handler of the attempt at 2370-2374 runs):
///
/// ```text
///   with exn ->
///     univar_pairs := old_univars;
///     raise exn
/// ```
///
/// Witness: `k2<'a. (module(S), (int, int)), 'c. 'c>` against `k2<'b.
/// (module(T), (int, int, int)), 'd. 'd>` in pattern mode, neither
/// parameter injective: each argument is an attempt. The first enters
/// a scope, its check empties the scopes ([`Runs::Empties`]), and the
/// two tuples of different lengths clash: the attempt is taken back
/// and both arguments are reified. The second attempt then enters a
/// scope of its own and pairs `c` with `d`: they are one node
/// afterwards.
///
/// Seen to fail with `recover` not calling `leave_scopes` (the floor
/// stays 1 above no scope, the second attempt's pair of universal
/// variables finds no entry, 1559, and `c` and `d` stay two nodes).
#[test]
fn an_attempt_that_fails_after_an_emptying_puts_the_floor_back() {
    for mode in [Mode::Success, Mode::Explain] {
        let mut c = pattern_checker(mode);
        let mut outside = Relating {
            runs: Runs::Empties,
        };
        let [p, q] = two_packages(&mut c);
        let ints = |c: &mut Checker, n: usize| {
            let elements: Vec<Ty> = (0..n).map(|_| constr(c, INT, &[])).collect();
            tuple(c, &elements)
        };
        let (two, three) = (ints(&mut c, 2), ints(&mut c, 3));
        let [u1, u2, w1, w2] = [(); 4].map(|()| univar_at(&mut c, 2));
        let (t1, t2) = (tuple(&mut c, &[p, two]), tuple(&mut c, &[q, three]));
        let (a1, a2) = (poly_of(&mut c, 2, t1, &[u1]), poly_of(&mut c, 2, t2, &[u2]));
        let (b1, b2) = (poly_of(&mut c, 2, w1, &[w1]), poly_of(&mut c, 2, w2, &[w2]));
        let (left, right) = (constr(&mut c, K2, &[a1, b1]), constr(&mut c, K2, &[a2, b2]));
        assert!(
            c.unify_pattern(&mut outside, 2, true, false, left, right)
                .is_ok(),
            "{mode:?}"
        );
        assert_pattern_left(&c);
        assert_eq!(c.scope_floor, 0);
        assert_eq!(c.g.repr(w1), c.g.repr(w2), "{mode:?}");
    }
}

/// `mcomp` with the scopes emptied around it enters and leaves its own
/// scopes above the floor it finds, on both answers
/// (compiler/ml/ctype.ml:1960-1962: `Tpoly (t1, tl1), Tpoly (t2, tl2)
/// -> enter_poly env (current_univar_pairs ()) t1 tl1 t2 tl2 (mcomp
/// type_pairs env)`; 1675-1679).
///
/// Witness: a scope entered by hand and then emptied (length 1, floor
/// 1); `mcomp` of `'a. 'a` and `'b. 'b` is `Ok` (the pair is found in
/// the scope `mcomp` entered) and of `'a. ('a, (int, int))` and `'b.
/// ('b, (int, int, int))` a clash; after each the length and the floor
/// are 1.
///
/// NOT seen to fail without a guard of its own: nothing `mcomp` calls
/// raises the floor (it asks no supplier), so `leave_poly` in
/// `mcomp_frames` and `leave_scopes` in `mcomp` write the floor they
/// found. Removing the `leave_scopes` of `mcomp` fails its own
/// `debug_assert_eq!` on the length, here in the second witness. The
/// floor could move inside `mcomp` only through an expansion that
/// unifies two packages (a constrained parameter); the test of that
/// is owed with the expansions (CHECKER_REWRITE 8.4, "The owed tests").
#[test]
fn mcomp_after_an_emptying_leaves_the_floor() {
    let mut c = pattern_checker(Mode::Success);
    let (a, b) = (univar_at(&mut c, 2), univar_at(&mut c, 2));
    let (left, right) = (poly_of(&mut c, 2, a, &[a]), poly_of(&mut c, 2, b, &[b]));
    let (d1, d2) = (c.g.nodes[left.0 as usize], c.g.nodes[right.0 as usize]);
    c.enter_poly(d1, d2).unwrap();
    c.frames.clear();
    c.empty_scopes();
    let [u1, u2, w1, w2] = [(); 4].map(|()| univar_at(&mut c, 2));
    let (p1, p2) = (poly_of(&mut c, 2, u1, &[u1]), poly_of(&mut c, 2, u2, &[u2]));
    assert!(c.mcomp(&mut Fresh::default(), p1, p2).is_ok());
    assert_eq!((c.scopes.len(), c.scope_floor, c.frames.len()), (1, 1, 0));
    let ints = |c: &mut Checker, n: usize| {
        let elements: Vec<Ty> = (0..n).map(|_| constr(c, INT, &[])).collect();
        tuple(c, &elements)
    };
    let (two, three) = (ints(&mut c, 2), ints(&mut c, 3));
    let (t1, t2) = (tuple(&mut c, &[w1, two]), tuple(&mut c, &[w2, three]));
    let (p1, p2) = (poly_of(&mut c, 2, t1, &[w1]), poly_of(&mut c, 2, t2, &[w2]));
    assert!(c.mcomp(&mut Fresh::default(), p1, p2).is_err());
    assert_eq!((c.scopes.len(), c.scope_floor, c.frames.len()), (1, 1, 0));
}

/// Two rows that end in universal variables and raise `Exit`
/// (compiler/ml/ctype.ml:4195-4209 under the handler of 4035-4038):
///
/// ```text
///   | Tunivar _, Tunivar _
///     when row1.row_closed = row2.row_closed && r1 = [] && r2 = [] ->
///     let cstrs = subtype_rec env ((more1, more2) :: trace) more1 more2 cstrs in
///     List.fold_left
///       (fun cstrs (_, f1, f2) ->
///         match (row_field_repr f1, row_field_repr f2) with
///         ...
///         | _ -> raise Exit)
///       cstrs pairs
/// ```
///
/// The two ends are walked BEFORE the tags, so the pair `(u, v)` is in
/// the table of pairs when a tag raises `Exit`, and the handler has
/// the list of before the row: the one constraint is the two rows.
///
/// Witnesses, `u` and `v` universal variables, `x` and `y` variables:
/// - `([#B | u], u)` against `([#B(int) | v], v)`: the FIRST tag
///   raises `Exit`. The constraints: the two rows, and nothing for the
///   second `(u, v)`: the pair was visited inside the row.
/// - `([#A | #B(x) | u], x, u)` against `([#A(int) | #B(y) | v], y,
///   v)`: the common tags are met LAST LABEL FIRST (`merge_rf` conses
///   each pair, `(l1, f1, f2) :: pairs`, ctype.ml:374), so `(x, y)` of
///   `#B` is walked inside the row before `#A` raises `Exit`: the
///   constraints are the two rows only.
/// - The same with the argument on `#A` and the mismatch on `#B`:
///   `#B` raises `Exit` first and `(x, y)` is not walked in the row:
///   the constraints are the two rows, then `(x, y)`.
///
/// Seen to fail with `subtype_row` ending the arm at once when no pair
/// was walked, whatever the ends (`walked == 0` without `&& !univars`):
/// the first witness has the second constraint `(u, v)`.
#[test]
fn rows_that_end_in_universal_variables_and_raise_exit() {
    for mode in [Mode::Success, Mode::Explain] {
        let mut c = checker(mode);
        let mut out = Coercion::default();
        let (u, v) = (univar_at(&mut c, 2), univar_at(&mut c, 2));
        let int = constr(&mut c, INT, &[]);
        let row1 = variant_at(&mut c, 2, &[("B", Tag::Present(None))], u, false, NONE);
        let row2 = variant_at(&mut c, 2, &[("B", Tag::Present(Some(int)))], v, false, NONE);
        let (left, right) = (tuple(&mut c, &[row1, u]), tuple(&mut c, &[row2, v]));
        c.subtype(&mut NoOutside, left, right, &mut out).unwrap();
        assert_subtype_left(&c, &out);
        assert_eq!(pairs(&mut c, &out), [[row1, row2]], "{mode:?}");

        for (typed, bare) in [("B", "A"), ("A", "B")] {
            let (x, y) = (var(&mut c), var(&mut c));
            let (u, v) = (univar_at(&mut c, 2), univar_at(&mut c, 2));
            let int = constr(&mut c, INT, &[]);
            let row1 =
                variant_at(&mut c, 2, &[(typed, Tag::Present(Some(x))), (bare, Tag::Present(None))], u, false, NONE);
            let row2 = variant_at(
                &mut c,
                2,
                &[(typed, Tag::Present(Some(y))), (bare, Tag::Present(Some(int)))],
                v,
                false,
                NONE,
            );
            let (left, right) = (tuple(&mut c, &[row1, x, u]), tuple(&mut c, &[row2, y, v]));
            c.subtype(&mut NoOutside, left, right, &mut out).unwrap();
            assert_subtype_left(&c, &out);
            let expected: &[[Ty; 2]] = if typed == "B" { &[[row1, row2]] } else { &[[row1, row2], [x, y]] };
            assert_eq!(pairs(&mut c, &out), expected, "{mode:?}, the argument on #{typed}");
        }
    }
}

/// The new variant of an enlarged static row takes its typed tags'
/// results by the count of typed tags the row has at the LEAVE
/// (`Checker::enlarge_variant`), which is the count its visit pushed:
/// a static row has only `Rpresent` tags and the tags `filter_row_fields
/// false` drops (compiler/ml/ctype.ml:3501-3537, quoted at
/// `enlarge_variant`; `static_row`, btype.ml:162-170), and no write of
/// the kernel turns an `Rpresent` tag into another kind or gives or
/// takes its argument, so nothing a child walk does moves the count.
///
/// Witness: the closed row `[#A({"a": int}) | #B | #C- | #D(int) |
/// #E([#F])]` (an absent tag between the typed ones, and two typed
/// tags whose own walks make new nodes: an object and a row). The
/// result is `[closed A?1 B?c0 D?1 E?1 | ']`, `#A` holds an object
/// that ends in a variable, `#D` holds the node `int` itself, `#E` a
/// new row.
///
/// Seen to fail with `enlarge_variant` counting every present tag as
/// typed (the count is above the results on the stack and the
/// subtraction that finds them overflows).
#[test]
fn an_enlarged_row_takes_the_results_of_its_typed_tags() {
    let mut c = checker(Mode::Success);
    let int = constr(&mut c, INT, &[]);
    let nil = nil_at(&mut c, 2);
    let (object, _) = obj(&mut c, &[("a", false, int)], nil);
    let (nil1, nil2) = (nil_at(&mut c, 2), nil_at(&mut c, 2));
    let inner = variant_at(&mut c, 2, &[("F", Tag::Present(None))], nil1, true, NONE);
    let row = variant_at(
        &mut c,
        2,
        &[
            ("A", Tag::Present(Some(object))),
            ("B", Tag::Present(None)),
            ("C", Tag::Absent),
            ("D", Tag::Present(Some(int))),
            ("E", Tag::Present(Some(inner))),
        ],
        nil2,
        true,
        NONE,
    );
    let (enlarged, warn) = c.enlarge_type(row);
    assert!(enlarged != row && !warn);
    assert_eq!(shape(&mut c, enlarged), "[closed A?1 B?c0 D?1 E?1 | ']");
    let (tags, _, _) = read_row(&mut c, enlarged);
    let [a, _, d, e] = &tags[..] else { panic!("{tags:?}") };
    let held = c.g.repr(a.1.first);
    assert!(held != object && c.g.nodes[held.0 as usize].tag() != VAR);
    assert_eq!(c.g.repr(d.1.first), int);
    assert_eq!(shape(&mut c, e.1.first), "[closed F?c0 | ']");
    assert!(c.enlarging.is_empty() && c.enlarged.is_empty());
}

/// A common field's type is lowered to the level of the row variable
/// before the two types are unified, while GADT instances are traced
/// (compiler/ml/ctype.ml:2483-2487; CHECKER_REWRITE 8.6, decision 131;
/// item 6 of the ninth turn's list):
///
/// ```text
///       (fun (f1, f2) ->
///         unify_mutability ~open1 ~open2 f1 f2;
///         try
///           if !(trace_gadt_instances ()) then update_level !env va.level f1.f_typ;
///           unify env f1.f_typ f2.f_typ
/// ```
///
/// The kernel's form of `{"f": y} === o` with `o: {.."f": int}` inside
/// `switch x { | Int => ... }`, which OCaml refuses (fixture
/// `gadt_instance_row_object_open_left`; CHECKER_DEPARTURES A1, "Third
/// part", p01: the field's type at 2007 is lowered to the row
/// variable's 1004 with `a` in it, and the unification of the two
/// fields then expands `a` below the level of its equation,
/// `expand_abbrev_gen`, ctype.ml:1220-1226).
///
/// Witnesses, in a case at [`CASE`] with `n0 := int`:
/// - `{.."f": n0}` whose field is at `CASE + 1` and whose row variable
///   is at `CASE - 1`, against `{"f": int}` at `CASE + 1`: REFUSED. The
///   row variable both lists end in is the left one's (`make_rowvar`
///   with `use1`); `n0` is lowered to `CASE - 1` and may not expand
///   there (`subst_traced`): no member is made. In `Mode::Explain`
///   the trace ends in the pair of the refusal: the node `n0` and a new
///   variable at `CASE - 1`.
/// - the same with the row variable at `CASE + 1`: accepted (nothing is
///   lowered), and `n0` is a member of the set afterwards.
///
/// Seen to be ACCEPTED before the change (the first witness, with the
/// lowering of `unify_field` taken out).
#[test]
fn a_field_is_lowered_to_the_row_variable_under_tracing() {
    for mode in [Mode::Success, Mode::Explain] {
        for (rest_level, accepted) in [(CASE - 1, false), (CASE + 1, true)] {
            let mut c = case_checker(mode);
            let (y, int) = (constr(&mut c, N0, &[]), constr(&mut c, INT, &[]));
            let rest = var_at(&mut c, rest_level);
            let (left, _) = obj(&mut c, &[("f", false, y)], rest);
            let nil = nil_at(&mut c, CASE + 1);
            let (right, _) = obj(&mut c, &[("f", false, int)], nil);
            assert_eq!(
                c.unify(&mut Fresh::default(), left, right).is_ok(),
                accepted,
                "{mode:?}, the row variable at {rest_level}"
            );
            assert!(c.frames.is_empty() && c.saved.is_empty());
            assert_eq!(c.gadt & GADT_TRACING, 0);
            if accepted {
                let member = c.g.repr(y);
                assert_eq!(c.instance_level(member), CASE);
            } else {
                assert_eq!(c.gadt & GADT_MEMBER, 0, "`n0` was refused its expansion, it joined no set");
                if mode == Mode::Explain {
                    let &[node, variable] = c.trace.last().expect("the pair of the refusal");
                    let variable = c.g.nodes[variable.0 as usize];
                    assert_eq!((node, variable.tag(), variable.level), (y, VAR, CASE - 1));
                }
            }
        }
    }
}

/// The row a `set_more` extends is lowered to the level of its own row
/// variable while GADT instances are traced (compiler/ml/ctype.ml:
/// 2604-2607; CHECKER_REWRITE 8.6, decision 131):
///
/// ```text
///       let rm = row_more row in
///       (*if !(trace_gadt_instances ()) && rm.desc = Tnil then () else*)
///       if !(trace_gadt_instances ()) then
///         update_level !env rm.level (newgenty (Tvariant row));
/// ```
///
/// The kernel's form of `#A(y) === v` with `v: [> #A(int)]`, which
/// OCaml refuses (fixture `gadt_instance_row_variant_open_left`;
/// CHECKER_DEPARTURES A1, "Third part", p02: the lowering of `v`'s row
/// takes its payload `int` to 1004; the payloads' unification expands
/// `a` at 2007 and unify2 then lowers `a` to 1004, which refuses the
/// member, ctype.ml:2284-2285 and 587-588).
///
/// Witnesses, in a case at [`CASE`] with `n0 := int`:
/// - `[> #A(int)]` whose payload is at `CASE + 1` and whose row
///   variable is at `CASE - 1`, against `[> #A(n0)]` at `CASE + 1`:
///   REFUSED, in both orders of the two rows.
/// - the same with the row variable at `CASE + 1`: accepted.
/// - the row's own node keeps its level: the lowering goes through a
///   new node (`newgenty`).
///
/// Seen to be ACCEPTED before the change (the first witness, with the
/// lowering of `set_more` taken out).
#[test]
fn a_row_is_lowered_to_its_row_variable_under_tracing() {
    for mode in [Mode::Success, Mode::Explain] {
        for reversed in [false, true] {
            for (more_level, accepted) in [(CASE - 1, false), (CASE + 1, true)] {
                let mut c = case_checker(mode);
                let (y, int) = (constr(&mut c, N0, &[]), constr(&mut c, INT, &[]));
                let (m1, m2) = (var_at(&mut c, more_level), var_at(&mut c, CASE + 1));
                let v = variant_at(&mut c, CASE + 1, &[("A", Tag::Present(Some(int)))], m1, false, NONE);
                let literal = variant_at(&mut c, CASE + 1, &[("A", Tag::Present(Some(y)))], m2, false, NONE);
                let result = if reversed { c.unify(&mut Fresh::default(), literal, v) } else { c.unify(&mut Fresh::default(), v, literal) };
                assert_eq!(result.is_ok(), accepted, "{mode:?}, reversed: {reversed}, the row variable at {more_level}");
                assert!(c.frames.is_empty() && c.saved.is_empty());
                assert_eq!(c.gadt & GADT_TRACING, 0);
                if !accepted {
                    assert_eq!(c.g.nodes[v.0 as usize].level, CASE + 1, "the row's own node is not lowered");
                }
            }
        }
    }
}

/// A member of an instance set that is a VARIABLE is not lowered below
/// its set's level by the binding of another variable to it
/// (compiler/ml/ctype.ml:2216-2225 and 584-589; CHECKER_REWRITE 8.6,
/// decision 132; item 6 of the ninth turn's list):
///
/// ```text
/// let unify1_var env t1 t2 =
///   assert (is_Tvar t1);
///   occur env t1 t2;
///   occur_univar env t2;
///   let d1 = t1.desc in
///   link_type t1 t2;
///   try update_level env t1.level t2
///   with Unify _ as e ->
///     t1.desc <- d1;
///     raise e
/// ...
/// let rec update_level env level expand ty =
///   let ty = repr ty in
///   if ty.level > level then (
///     (match Env.gadt_instance_level env ty with
///     | Some lv -> if level < lv then raise (Unify [(ty, newvar2 level)])
///     | None -> ());
/// ```
///
/// A variable joins a set as the expansion of a member that is an
/// abbreviation of its parameter (`Env.add_gadt_instances env lv [ty;
/// ty']`, 1227) or through `add_gadt_instance_chain` of unify2
/// (2297-2298); here it is added by hand.
///
/// Witnesses, in a case at [`CASE`], `v` a variable at `CASE + 1` that
/// is a member of the case's set:
/// - `w` at `CASE - 1` against `v` (`w` is bound: `Tvar _, _ ->
///   unify1_var !env t1 t2`, 2242): REFUSED; `w` is a variable again,
///   `v` keeps its level; in `Mode::Explain` the trace ends in `v` and
///   a new variable at `CASE - 1`.
/// - `v` against `w`: `v` is the one bound, and `w` is not above it:
///   accepted, nothing is lowered and nothing asked (the member's
///   representative is then `w`, below the set's level, as in OCaml).
/// - `w` at `CASE` against `v`: accepted, `v` is at `CASE`.
/// - a variable that is no member comes down to `CASE - 1`.
///
/// Seen to be ACCEPTED before the change (the first witness, with
/// `bind_leaf` writing the level whatever the byte `gadt` says).
#[test]
fn a_member_that_is_a_variable_is_not_lowered_below_its_set() {
    for mode in [Mode::Success, Mode::Explain] {
        let mut c = case_checker(mode);
        let (v, w) = (var_at(&mut c, CASE + 1), var_at(&mut c, CASE - 1));
        c.add_instances(CASE, &[v]);
        assert_ne!(c.gadt & GADT_MEMBER, 0);
        assert!(c.unify(&mut Fresh::default(), w, v).is_err(), "{mode:?}");
        assert_eq!((c.g.repr(w), c.g.repr(v)), (w, v));
        assert_eq!((c.g.nodes[w.0 as usize].tag(), c.g.nodes[v.0 as usize].level), (VAR, CASE + 1));
        if mode == Mode::Explain {
            let &[node, variable] = c.trace.last().expect("the pair of the refusal");
            let variable = c.g.nodes[variable.0 as usize];
            assert_eq!((node, variable.tag(), variable.level), (v, VAR, CASE - 1));
        }
        let inside = var_at(&mut c, CASE);
        assert!(c.unify(&mut Fresh::default(), inside, v).is_ok());
        let lowered = c.g.repr(v);
        assert_eq!(c.g.nodes[lowered.0 as usize].level, CASE);
        let (free, low) = (var_at(&mut c, CASE + 1), var_at(&mut c, CASE - 1));
        assert!(c.unify(&mut Fresh::default(), low, free).is_ok());
        let free = c.g.repr(free);
        assert_eq!(c.g.nodes[free.0 as usize].level, CASE - 1);

        let mut c = case_checker(mode);
        let (v, w) = (var_at(&mut c, CASE + 1), var_at(&mut c, CASE - 1));
        c.add_instances(CASE, &[v]);
        assert!(c.unify(&mut Fresh::default(), v, w).is_ok(), "{mode:?}");
        assert_eq!((c.g.repr(v), c.g.nodes[w.0 as usize].level), (w, CASE - 1));
    }
}

/// The right one of two universal variables is lowered to the left one's
/// level by `update_level !env t1.level t2` (compiler/ml/ctype.ml:2246),
/// which refuses a member of an instance set above it (586-589), before the
/// link: `u` at `CASE - 1`, `v` at `CASE + 1` a member of the case's set,
/// both bound. The type around them does not refuse first: `unify2` lowers
/// both sides to the lower ROOT level, and a child may be below its root.
///
/// - `u` against `v`: refused; no link, `v` keeps its level; in
///   `Mode::Explain` the trace ends in `v` and a variable at `CASE - 1`.
/// - `v` against `u`: accepted, `u` is not above `v`.
/// - the same with `v` in no set: accepted, `v` was lowered.
///
/// Seen to be ACCEPTED with the plain write of the level.
#[test]
fn a_member_that_is_a_universal_variable_is_not_lowered_below_its_set() {
    for mode in [Mode::Success, Mode::Explain] {
        for (member, swapped) in [(true, false), (true, true), (false, false)] {
            let mut c = case_checker(mode);
            let (u, v) = (univar_at(&mut c, CASE - 1), univar_at(&mut c, CASE + 1));
            let other = var_at(&mut c, CASE);
            c.add_instances(CASE, &[if member { v } else { other }]);
            let (first, second) = if swapped { (v, u) } else { (u, v) };
            let (left, right) =
                (poly_of(&mut c, CASE - 1, first, &[first]), poly_of(&mut c, CASE - 1, second, &[second]));
            let (left, right) = (c.g.nodes[left.0 as usize], c.g.nodes[right.0 as usize]);
            c.enter_poly(left, right).unwrap();
            let result = c.unify(&mut Fresh::default(), first, second);
            let refused = member && !swapped;
            assert_eq!(result.is_err(), refused, "{mode:?} {member} {swapped}");
            if refused {
                assert_eq!((c.g.repr(u), c.g.repr(v)), (u, v));
                assert_eq!(c.g.nodes[v.0 as usize].level, CASE + 1);
                if mode == Mode::Explain {
                    let &[node, variable] = c.trace.last().expect("the pair of the refusal");
                    let variable = c.g.nodes[variable.0 as usize];
                    assert_eq!((node, variable.tag(), variable.level), (v, VAR, CASE - 1));
                }
            } else {
                assert_eq!(c.g.repr(first), second);
                assert_eq!(c.g.nodes[second.0 as usize].level, CASE - 1);
            }
        }
    }
}

/// The two lowerings under tracing at 10,000 (CHECKER_REWRITE 8.6,
/// decision 131): the pass of `unify_fields` that gives each common
/// field's frame the row variable, the lowering of each field's type
/// (`lower_traced_field`), and the lowering of a row of n tags
/// (`lower_traced_row`). Shapes, in a case at [`CASE`]:
/// - two objects of n common fields, each field's type a node `int` of
///   its own at `CASE + 1`, the left object ending in a variable at
///   `CASE`: each of the n left types is lowered (asserted on the first
///   and the last);
/// - two open rows of n common tags, the payloads nodes `int` of their
///   own at `CASE + 1`, the left row variable at `CASE`: each left
///   payload is lowered.
///
/// For each: at most 11 times the steps from 1,000 to 10,000, and at
/// least n steps more than the same unification outside the case (no
/// tracing), which is what the loops add. Seen to fail with the pass of
/// `unify_fields` taken out (the first shape lowers nothing).
#[test]
fn the_lowerings_under_tracing_at_ten_thousand() {
    let objects = |n: u32, traced: bool| {
        let mut c = if traced {
            case_checker(Mode::Success)
        } else {
            pattern_checker(Mode::Success)
        };
        c.g.level = CASE + 1;
        let labels: Vec<String> = (0..n).map(|at| format!("f{at:05}")).collect();
        let side = |c: &mut Checker| -> Vec<(&str, bool, Ty)> {
            labels.iter().map(|label| (label.as_str(), false, constr(c, INT, &[]))).collect()
        };
        let (f1, f2) = (side(&mut c), side(&mut c));
        let (rest, nil) = (var_at(&mut c, CASE), nil_at(&mut c, CASE + 1));
        let (left, _) = obj(&mut c, &f1, rest);
        let (right, _) = obj(&mut c, &f2, nil);
        let count = steps::scope(|| c.unify(&mut Fresh::default(), left, right).unwrap());
        for at in [0, n as usize - 1] {
            let lowered = c.g.nodes[f1[at].2.0 as usize].level;
            assert_eq!(lowered, if traced { CASE } else { CASE + 1 }, "field {at}, traced: {traced}");
        }
        count
    };
    let rows = |n: u32, traced: bool| {
        let mut c = if traced {
            case_checker(Mode::Success)
        } else {
            pattern_checker(Mode::Success)
        };
        c.g.level = CASE + 1;
        let labels: Vec<String> = (0..n).map(|at| format!("T{at:05}")).collect();
        let side = |c: &mut Checker| -> Vec<(&str, Tag)> {
            labels.iter().map(|label| (label.as_str(), Tag::Present(Some(constr(c, INT, &[]))))).collect()
        };
        let (t1, t2) = (side(&mut c), side(&mut c));
        let (m1, m2) = (var_at(&mut c, CASE), var_at(&mut c, CASE + 1));
        let left = variant_at(&mut c, CASE + 1, &t1, m1, false, NONE);
        let right = variant_at(&mut c, CASE + 1, &t2, m2, false, NONE);
        let count = steps::scope(|| c.unify(&mut Fresh::default(), left, right).unwrap());
        let Tag::Present(Some(first)) = t1[0].1 else { unreachable!() };
        let first = c.g.repr(first);
        assert_eq!(c.g.nodes[first.0 as usize].level <= CASE, traced, "traced: {traced}");
        count
    };
    for (name, shape) in [("objects", &objects as &dyn Fn(u32, bool) -> u64), ("rows", &rows)] {
        let (small, large) = (shape(1_000, true), shape(10_000, true));
        assert!(large <= 11 * small, "{name}: {small} {large}");
        let plain = shape(10_000, false);
        assert!(large >= plain + 10_000, "{name}: {large} traced, {plain} plain");
    }
}

// ---------------------------------------------------------------------------
// The tests the reviews of the kernel left owed (CHECKER_REWRITE.md 8.4,
// "The owed tests (after the twelfth turn)").
// ---------------------------------------------------------------------------

/// `{"a": int}` closed, at the current level.
fn closed_object(c: &mut Checker) -> Ty {
    let (int, nil) = (constr(c, INT, &[]), nil_at(c, 2));
    obj(c, &[("a", false, int)], nil).0
}

/// Reaches the parameter loop of the arrow arm of `enlarge_visit` and
/// the parameter loop of the arrow rebuild of `enlarge_leave`, as
/// `build_subtype` maps the parameters of a `Tarrow` (compiler/ml/
/// ctype.ml:3438-3454): an arrow of n closed objects as the one
/// parameter of an outer arrow, a positive position, where each object
/// is enlarged and both arrows are rebuilt.
#[test]
fn enlarging_an_arrow_of_ten_thousand_parameters() {
    let run = |n: u32| -> u64 {
        let mut c = checker(Mode::Success);
        let objects: Vec<Ty> = (0..n).map(|_| closed_object(&mut c)).collect();
        let unit = constr(&mut c, UNIT, &[]);
        let inner = arrow(&mut c, &objects, unit);
        let outer = arrow(&mut c, &[inner], unit);
        let mut result = outer;
        let count = steps::scope(|| result = c.enlarge_type(outer).0);
        assert_ne!(result, outer);
        let result = c.g.repr(result);
        let node = c.g.nodes[result.0 as usize];
        assert_eq!((node.tag(), node.arity()), (ARROW, 1));
        let rebuilt = c.g.repr(c.g.params[node.b as usize].ty);
        assert_ne!(rebuilt, inner);
        assert_eq!(c.g.nodes[rebuilt.0 as usize].arity(), n);
        assert!(c.enlarging.is_empty() && c.enlarged.is_empty());
        count
    };
    let (small, large) = (run(1_000), run(10_000));
    assert!(large <= 11 * small, "{small} steps at 1,000, {large} at 10,000");
    assert!(small >= 1_000, "vacuous: {small}");
}

/// Reaches the slot copy of `enlarge_leave` for a tuple and for a
/// constructor, as `build_subtype` maps the members of a `Ttuple` and
/// the covariant arguments of a `Tconstr` once each (compiler/ml/
/// ctype.ml:3455-3464, 3472-3500): a tuple of n closed objects, and a
/// constructor of n covariant parameters whose arguments are closed
/// objects.
#[test]
fn enlarging_a_tuple_copies_its_slots_once() {
    use super::expand::MAY_POS;
    let run = |n: u32| -> [u64; 2] {
        let mut c = checker(Mode::Success);
        let objects: Vec<Ty> = (0..n).map(|_| closed_object(&mut c)).collect();
        let wide = tuple(&mut c, &objects);
        let mut result = wide;
        let tuple_steps = steps::scope(|| result = c.enlarge_type(wide).0);
        let result = c.g.repr(result);
        let node = c.g.nodes[result.0 as usize];
        assert_eq!((node.tag(), node.arity()), (TUPLE, n));
        for i in 0..n {
            assert_ne!(c.g.repr(c.g.lists[(node.b + i) as usize]), objects[i as usize]);
        }
        let co = declared(&mut c, &vec![MAY_POS; n as usize]);
        let objects: Vec<Ty> = (0..n).map(|_| closed_object(&mut c)).collect();
        let applied = constr(&mut c, co, &objects);
        let mut result = applied;
        let constr_steps = steps::scope(|| result = c.enlarge_type(applied).0);
        let result = c.g.repr(result);
        let node = c.g.nodes[result.0 as usize];
        assert_eq!((node.tag(), node.arity(), node.a), (CONSTR, n, co));
        for i in 0..n {
            assert_ne!(c.g.repr(c.g.lists[(node.b + 1 + i) as usize]), objects[i as usize]);
        }
        [tuple_steps, constr_steps]
    };
    let (small, large) = (run(1_000), run(10_000));
    for (at, (s, l)) in small.iter().zip(large).enumerate() {
        assert!(l <= 11 * s, "shape {at}: {s} steps at 1,000, {l} at 10,000");
        assert!(*s >= 1_000, "shape {at} is vacuous: {s}");
    }
}

/// Reaches the loop of trial unifications of `subtype_package`: two
/// packages of different paths unify their n pairs of arguments inside
/// one snapshot, ask the inclusion check, and backtrack, keeping the n
/// pairs as constraints (compiler/ml/ctype.ml:4086-4098).
#[test]
fn a_trial_of_two_packages_unifies_ten_thousand_pairs() {
    let run = |n: u32| -> u64 {
        let (mut c, mut outside) = relating(Mode::Success, Runs::Nothing);
        let vars: Vec<Ty> = (0..n).map(|_| var(&mut c)).collect();
        let ints: Vec<Ty> = (0..n).map(|_| constr(&mut c, INT, &[])).collect();
        let (left, right) = (package_at(&mut c, 2, 7, 0, &vars), package_at(&mut c, 2, 8, 0, &ints));
        let mut out = Coercion::default();
        let count = steps::scope(|| c.subtype(&mut outside, left, right, &mut out).unwrap());
        assert_subtype_left(&c, &out);
        assert_eq!(out.constraints.len(), n as usize);
        for &v in &vars {
            assert_eq!(c.g.repr(v), v, "the trial is restored");
        }
        count
    };
    let (small, large) = (run(1_000), run(10_000));
    assert!(large <= 11 * small, "{small} steps at 1,000, {large} at 10,000");
    assert!(small >= 1_000, "vacuous: {small}");
}

/// Reaches the walk of `moregen_occur` below the generic level: a
/// pattern variable at level 2 that may be instantiated
/// (`inst_nongen`) against a tuple of n distinct variables at level 3,
/// each node above the level walked once, then lowered to it
/// (compiler/ml/ctype.ml:2897-2915).
#[test]
fn moregen_occur_walks_ten_thousand_nodes() {
    let run = |n: u32| -> u64 {
        let mut c = checker(Mode::Success);
        let pattern = var_at(&mut c, 2);
        let vars: Vec<Ty> = (0..n).map(|_| var_at(&mut c, 3)).collect();
        let subject = tuple_at(&mut c, 3, &vars);
        let mut related = false;
        let count = steps::scope(|| related = c.moregen(&mut NoOutside, true, pattern, subject));
        assert!(related);
        assert_eq!(c.g.repr(pattern), subject);
        for &v in &vars {
            assert_eq!(c.g.nodes[v.0 as usize].level, 2, "`update_level env level ty`");
        }
        count
    };
    let (small, large) = (run(1_000), run(10_000));
    assert!(large <= 11 * small, "{small} steps at 1,000, {large} at 10,000");
    assert!(small >= 1_000, "vacuous: {small}");
}

/// Reaches the common tags of `moregen_row` and the arm `Reither
/// (false, tl1, _, e1), Rpresent (Some t2) when may_inst` of each in
/// `moregen_row_field`: two open rows of the same n tags, every tag of
/// the pattern made present and its type instantiated to the subject's
/// (compiler/ml/ctype.ml:3027-3085).
#[test]
fn moregen_row_walks_ten_thousand_common_tags() {
    let run = |n: u32| -> u64 {
        let mut c = checker(Mode::Success);
        let labels: Vec<String> = (0..n).map(|at| format!("T{at:05}")).collect();
        let xs: Vec<Ty> = (0..n).map(|_| var(&mut c)).collect();
        let left: Vec<(&str, Tag)> =
            labels.iter().zip(&xs).map(|(label, &x)| (label.as_str(), Tag::Either(false, Some(x), false))).collect();
        let right: Vec<(&str, Tag)> =
            labels.iter().map(|label| (label.as_str(), Tag::Present(Some(constr(&mut c, INT, &[]))))).collect();
        let (m1, m2) = (var(&mut c), var(&mut c));
        let pattern = variant_at(&mut c, 2, &left, m1, false, NONE);
        let subject = variant_at(&mut c, 2, &right, m2, false, NONE);
        let mut related = false;
        let count = steps::scope(|| related = c.moregen(&mut NoOutside, true, pattern, subject));
        assert!(related);
        for &x in &xs {
            let x = c.g.repr(x);
            let node = c.g.nodes[x.0 as usize];
            assert_eq!((node.tag(), node.a), (CONSTR, INT));
        }
        let (tags, _, _) = read_row(&mut c, pattern);
        assert!(tags.iter().all(|(_, field)| field.kind == RowFieldKind::Present));
        count
    };
    let (small, large) = (run(1_000), run(10_000));
    assert!(large <= 11 * small, "{small} steps at 1,000, {large} at 10,000");
    assert!(small >= 1_000, "vacuous: {small}");
}

/// `type u = int`, then `type t_{n-1} = last` and `type t_i = t_{i+1}`
/// below it, all nullary: returns `t_0` and `u`.
fn nullary_chain(c: &mut Checker, n: u32, last: Ty) -> (u32, u32) {
    let int = constr_at(c, GENERIC, INT, &[]);
    let u = abbreviated(c, &[], int, false);
    let body = if last.0 == NONE { constr_at(c, GENERIC, u, &[]) } else { last };
    let mut head = abbreviated(c, &[], body, false);
    for _ in 1..n {
        let body = constr_at(c, GENERIC, head, &[]);
        head = abbreviated(c, &[], body, false);
    }
    (head, u)
}

/// Reaches the parents of `ancestor`: n traced expansions of nullary
/// abbreviations, the last of which copies a node of the type the first one
/// had: the lookup walks the n rows to it, as `find_repr` walks its `Mlink`
/// chain (compiler/ml/ctype.ml:720-724, 778-798), and the copy is that node.
/// For a type none of them has no row is read (`Chains::has`).
#[test]
fn ancestor_walks_ten_thousand_parents() {
    let run = |n: u32, met: bool| -> u64 {
        let mut c = checker(Mode::Success);
        let top = declared(&mut c, &[]);
        let end = if met {
            constr_at(&mut c, GENERIC, top, &[])
        } else {
            Ty(NONE)
        };
        let (head, u) = nullary_chain(&mut c, n, end);
        let body = constr_at(&mut c, GENERIC, head, &[]);
        abbreviation(&mut c, top, &[], body);
        c.gadt |= GADT_TRACING;
        let first = constr(&mut c, top, &[]);
        let mut node = first;
        for _ in 0..n {
            let next = c.expand_once(node, ExpandMode::Unif).unwrap();
            node = c.g.repr(next);
        }
        let mut last = node;
        let count = steps::scope(|| last = c.expand_once(node, ExpandMode::Unif).unwrap());
        c.gadt &= !GADT_TRACING;
        let last = c.g.repr(last);
        if met {
            assert_eq!(last, first);
        } else {
            assert_eq!(c.g.nodes[last.0 as usize].a, u);
        }
        count
    };
    let (small, large) = (run(1_000, true), run(10_000, true));
    assert!(large <= 11 * small, "{small} steps at 1,000, {large} at 10,000");
    assert!(small >= 1_000, "vacuous: {small}");
    assert!(run(10_000, false) < 10);
}

/// `type rec u = [#Cons(t<int>)] and t<'a> = ('a, u) constraint 'a = int`, as
/// tuples: returns `u` and `t`. Each reaches the other, one without and one
/// with arguments.
fn mutual(c: &mut Checker) -> [u32; 2] {
    let (u, t) = (declared(c, &[]), declared(c, &[3]));
    let (param, int) = (var_at(c, GENERIC), constr_at(c, GENERIC, INT, &[]));
    let named = constr_at(c, GENERIC, u, &[]);
    let body = tuple_at(c, GENERIC, &[param, named]);
    abbreviation(c, t, &[param], body);
    let used = constr_at(c, GENERIC, t, &[int]);
    let body = tuple_at(c, GENERIC, &[used, int]);
    abbreviation(c, u, &[], body);
    [u, t]
}

/// While GADT instances are traced the memo of a constructor is its own, and
/// a copy its expansion makes continues with it, whichever of the two has
/// arguments (`Mlink !abbreviations`, compiler/ml/ctype.ml:793-799): the
/// type met again below itself is the node it was, and the unfolding ends.
/// Without the link every expansion makes a new one. OCaml accepts
///
/// ```text
/// type rec w<_> = W: w<int>
/// type rec u = [#Nil | #Cons(t<int>)] and t<'a> = ('a, u) constraint 'a = int
/// type rec v = [#Nil | #Cons(s<int>)] and s<'a> = ('a, v) constraint 'a = int
/// let f = (type a, w: w<a>, x: u) => switch w { | W => (x: v) }
/// ```
#[test]
fn a_type_that_reaches_itself_through_arguments_is_closed_under_tracing() {
    let mut c = checker(Mode::Success);
    let [u, t] = mutual(&mut c);
    let int = constr(&mut c, INT, &[]);
    c.gadt |= GADT_TRACING;
    for (start, first, second) in [(u, 0, 1), (t, 1, 0)] {
        let arguments: &[Ty] = if start == t { &[int] } else { &[] };
        let node = constr(&mut c, start, arguments);
        let body = c.expand_once(node, ExpandMode::Unif).unwrap();
        let other = slot_of(&mut c, body, first);
        assert_ne!(other, node);
        let body = c.expand_once(other, ExpandMode::Unif).unwrap();
        assert_eq!(slot_of(&mut c, body, second), node, "from {start}");
    }
}

/// Two such types are unified in both modes, in a case: 40 steps would not
/// do if one of them unfolded.
#[test]
fn two_types_that_reach_themselves_through_arguments_unify_in_a_case() {
    for pattern in [false, true] {
        let mut c = case_checker(Mode::Success);
        let ([u, _], [v, s]) = (mutual(&mut c), mutual(&mut c));
        let (left, right) = (constr(&mut c, u, &[]), constr(&mut c, v, &[]));
        let steps = steps::scope(|| {
            let result = if pattern {
                c.unify_pattern(&mut NoOutside, CASE, true, true, left, right)
            } else {
                c.unify(&mut NoOutside, left, right)
            };
            assert!(result.is_ok(), "pattern: {pattern}");
        });
        println!("pattern {pattern}: {steps}");
        assert!(steps < 200, "pattern {pattern}: {steps}");
        // And with a use of `s` on one side.
        let int = constr(&mut c, INT, &[]);
        let (left, right) = (constr(&mut c, s, &[int]), constr(&mut c, s, &[int]));
        assert!(c.unify(&mut NoOutside, left, right).is_ok());
    }
}

/// `type s<'p, 'q> = int constraint 'p = array<'q>`: `array` and `s`.
fn array_and_constrained(c: &mut Checker) -> [u32; 2] {
    let (array, s) = (declared(c, &[3]), declared(c, &[3, 3]));
    let second = var_at(c, GENERIC);
    let first = constr_at(c, GENERIC, array, &[second]);
    let body = constr_at(c, GENERIC, INT, &[]);
    abbreviation(c, s, &[first, second], body);
    [array, s]
}

/// `s<'y, 'y>` of [`array_and_constrained`]: the first parameter makes `'y` an
/// array of `'q`, so the second finds `'q` in its argument (`occur`,
/// compiler/ml/ctype.ml:2757). The first one is unified on the frames, which
/// remember that it was.
#[test]
fn a_parameter_unified_on_the_frames_is_searched_for_the_next_one() {
    for same in [true, false] {
        let mut c = checker(Mode::Success);
        c.types.unifies_params = true;
        let [_, s] = array_and_constrained(&mut c);
        let (one, other) = (var_at(&mut c, 2), var_at(&mut c, 2));
        let used = constr(&mut c, s, &[one, if same { one } else { other }]);
        let int = constr(&mut c, INT, &[]);
        assert_eq!(c.unify(&mut NoOutside, used, int).is_err(), same);
    }
}

/// `'y` against `('z, s<'z, 'y>)`, of [`array_and_constrained`]: `s` holds `'y`
/// and is expanded, which drops it and makes `'z` an array of `'y`. The walk has
/// passed `'z` by then, so it is made again (compiler/ml/ctype.ml:1469-1480).
#[test]
fn the_occurrence_test_walks_again_what_an_expansion_bound() {
    for same in [true, false] {
        let mut c = checker(Mode::Success);
        let [array, s] = array_and_constrained(&mut c);
        let [node, bound, other] = [(); 3].map(|()| var_at(&mut c, 2));
        let used = constr(&mut c, s, &[bound, node]);
        let first = if same { bound } else { other };
        let ty = tuple_at(&mut c, 2, &[first, used]);
        assert_eq!(c.unify(&mut NoOutside, node, ty).is_err(), same);
        let bound = c.g.repr(bound);
        assert_eq!(c.g.nodes[bound.0 as usize].a, array);
    }
}

/// `s<int, int>` against `int`, of [`array_and_constrained`]: the trace of the
/// clash of `array<'q>` with `int` has the pair that was expanded before it
/// (compiler/ml/ctype.ml:1129-1134, 2272), whether the parameters are unified
/// on the frames or not.
#[test]
fn a_clash_in_a_parameter_has_the_pair_being_expanded_in_its_trace() {
    for on_frames in [false, true] {
        let mut c = checker(Mode::Explain);
        c.types.unifies_params = on_frames;
        let [array, s] = array_and_constrained(&mut c);
        let [argument, right] = [(); 2].map(|()| constr(&mut c, INT, &[]));
        let left = constr(&mut c, s, &[argument, argument]);
        assert!(c.unify(&mut NoOutside, left, right).is_err());
        assert_eq!(c.trace.len(), 2, "on frames: {on_frames}: {:?}", c.trace);
        assert_eq!(c.trace[0], [left, right]);
        let [param, clashed] = c.trace[1];
        assert_eq!(c.g.nodes[param.0 as usize].a, array);
        assert_eq!(clashed, argument);
    }
}

/// Two nodes of one locally abstract type, the left one expanded before in the
/// same unification: OCaml goes on with that expansion (compiler/ml/
/// ctype.ml:2258-2269), so the expansion joins the set the right node is in,
/// and the left NODE does not (2289-2298): it can still be lowered below that
/// set.
#[test]
fn two_nodes_of_one_locally_abstract_type_keep_the_left_one_out_of_a_set() {
    let mut c = case_checker(Mode::Success);
    let inner = CASE + 3;
    c.enter_instance_scope(inner);
    c.g.level = inner + 1;
    let (left, right) = (constr(&mut c, N0, &[]), constr(&mut c, N0, &[]));
    c.add_instances(inner, &[right]);
    c.gadt |= GADT_TRACING;
    let expansion = c.expand_once(left, ExpandMode::Unif).unwrap();
    assert!(c.unify(&mut NoOutside, left, right).is_ok());
    assert_eq!(c.instance_level(left), CASE);
    let expansion = c.g.repr(expansion);
    assert_eq!(c.instance_level(expansion), inner);
    c.gadt &= !GADT_TRACING;
    assert!(c.lower(left, CASE + 1).is_ok());
    assert!(c.lower(right, CASE + 1).is_err());
}

/// Reaches the nodes of `inherit_own`: one traced expansion of a
/// nullary abbreviation whose body is a tuple of n nullary constructor
/// nodes of an abbreviation, each copied node one step and one lookup
/// of one row (`ref !abbrevs`, compiler/ml/ctype.ml:778-798).
#[test]
fn inherit_own_passes_ten_thousand_nodes() {
    let run = |n: u32| -> u64 {
        let mut c = checker(Mode::Success);
        let int = constr_at(&mut c, GENERIC, INT, &[]);
        let u = abbreviated(&mut c, &[], int, false);
        let elements: Vec<Ty> = (0..n).map(|_| constr_at(&mut c, GENERIC, u, &[])).collect();
        let body = tuple_at(&mut c, GENERIC, &elements);
        let w = abbreviated(&mut c, &[], body, false);
        c.gadt |= GADT_TRACING;
        let node = constr(&mut c, w, &[]);
        let mut expansion = node;
        let count = steps::scope(|| expansion = c.expand_once(node, ExpandMode::Unif).unwrap());
        c.gadt &= !GADT_TRACING;
        let expansion = c.g.repr(expansion);
        let copy = c.g.nodes[expansion.0 as usize];
        assert_eq!((copy.tag(), copy.arity()), (TUPLE, n));
        for i in 0..n {
            let element = c.g.lists[(copy.b + i) as usize];
            let element = c.g.repr(element);
            let element = c.g.nodes[element.0 as usize];
            assert_eq!((element.tag(), element.a), (CONSTR, u));
        }
        count
    };
    let (small, large) = (run(1_000), run(10_000));
    assert!(large <= 11 * small, "{small} steps at 1,000, {large} at 10,000");
    assert!(small >= 1_000, "vacuous: {small}");
}

/// Reaches the scopes of `instance_scope_at`: n nested instance scopes
/// and one addition at the outermost level, which looks the scope up
/// from the innermost outwards (`List.assoc lv env.gadt_instances`,
/// compiler/ml/env.ml:1462-1466).
#[test]
fn instance_scope_at_walks_ten_thousand_scopes() {
    let run = |n: u32| -> u64 {
        let mut c = checker(Mode::Success);
        c.g.level = CASE;
        for level in 0..n {
            c.enter_instance_scope(CASE + level);
        }
        let member = constr(&mut c, INT, &[]);
        let count = steps::scope(|| c.add_instances(CASE, &[member]));
        assert_eq!(c.instance_level(member), CASE);
        count
    };
    let (small, large) = (run(1_000), run(10_000));
    assert!(large <= 11 * small, "{small} steps at 1,000, {large} at 10,000");
    assert!(small >= 1_000, "vacuous: {small}");
}

/// Links between members of one set: `n` variables linked to one member, and a member
/// that is linked `n` times, each link a merge of two lists (`Graph::members_linked`).
#[test]
fn ten_thousand_links_of_members_are_linear() {
    let run = |n: u32, chain: bool| -> u64 {
        let mut c = checker(Mode::Success);
        c.g.level = CASE;
        c.enter_instance_scope(CASE);
        let vars: Vec<Ty> = (0..=n).map(|_| var_at(&mut c, CASE)).collect();
        c.add_instances(CASE, &vars);
        let count = steps::scope(|| {
            for at in 1..=n as usize {
                let to = if chain { vars[at - 1] } else { vars[0] };
                c.unify(&mut NoOutside, vars[at], to).unwrap();
            }
        });
        assert_eq!(c.g.repr(vars[0]), c.g.repr(vars[n as usize]));
        let ty = c.g.repr(vars[0]);
        assert_eq!(c.instance_level(ty), CASE);
        count
    };
    for chain in [false, true] {
        let (small, large) = (run(1_000, chain), run(10_000, chain));
        println!("chain {chain}: {small} {large}");
        assert!(small >= 1_000 && large <= 11 * small, "{small} {large}");
    }
}

/// Reaches the additions of `copy_in`: the copy, under a local
/// constraint, of a generic tuple of n members of a set, each copy
/// added to the set of its source (`Some lv -> Env.add_gadt_instances
/// env lv [t]`, compiler/ml/ctype.ml:770-774).
#[test]
fn copy_in_adds_ten_thousand_copies() {
    let run = |n: u32| -> u64 {
        let mut c = checker(Mode::Success);
        c.g.level = CASE;
        c.enter_instance_scope(CASE);
        c.add_local_type();
        let members: Vec<Ty> = (0..n).map(|_| constr_at(&mut c, GENERIC, INT, &[])).collect();
        c.add_instances(CASE, &members);
        let root = tuple_at(&mut c, GENERIC, &members);
        let mut copy = root;
        let count = steps::scope(|| copy = c.copy_in(root));
        let copy = c.g.repr(copy);
        assert_ne!(copy, root);
        let node = c.g.nodes[copy.0 as usize];
        for at in [0, n - 1] {
            let element = c.g.repr(c.g.lists[(node.b + at) as usize]);
            assert_ne!(element, members[at as usize]);
            assert_eq!(c.instance_level(element), CASE, "element {at}");
        }
        count
    };
    let (small, large) = (run(1_000), run(10_000));
    assert!(large <= 11 * small, "{small} steps at 1,000, {large} at 10,000");
    assert!(small >= 1_000, "vacuous: {small}");
}

/// `lower` of a tuple of n nodes that are no members, in a unit whose one scope has n
/// members, asks `instance_level` of every node it lowers. OCaml reads every member for
/// each (`Type_set.exists is_Tlink` in `Env.gadt_instance_level`,
/// compiler/ml/env.ml:1314-1323, from `update_level`, compiler/ml/ctype.ml:584-589).
#[test]
fn lowering_beside_ten_thousand_members_is_linear() {
    let run = |n: u32| -> u64 {
        let mut c = checker(Mode::Success);
        c.g.level = CASE;
        c.enter_instance_scope(CASE);
        let members: Vec<Ty> = (0..n).map(|_| constr(&mut c, INT, &[])).collect();
        c.add_instances(CASE, &members);
        let vars: Vec<Ty> = (0..n).map(|_| var_at(&mut c, CASE + 2)).collect();
        let root = tuple_at(&mut c, CASE + 2, &vars);
        let count = steps::scope(|| c.lower(root, CASE + 1).unwrap());
        assert_eq!(c.g.nodes[vars[0].0 as usize].level, CASE + 1);
        count
    };
    let (small, large) = (run(1_000), run(10_000));
    assert!(small >= 1_000 && large <= 11 * small, "{small} steps at 1,000, {large} at 10,000");
}
