//! Tests of `instances.rs` (CHECKER_REWRITE 10.29, decisions 357 and 358).

use super::decl_oracle::Rng;
use super::graph::{GENERIC, Mode, Ty};
use super::r3_tests::{CASE, INT, checker, constr, constr_at, tuple_at};
use super::steps;
use super::unify::Checker;

/// OCaml's sets: one a scope, innermost last, of nodes that are asked for their
/// representative (compiler/ml/env.ml:1314-1323).
type Sets = Vec<(u32, Vec<Ty>)>;

fn level_of(c: &mut Checker, sets: &Sets, ty: Ty) -> u32 {
    let holds =
        |(_, members): &&(u32, Vec<Ty>)| members.iter().any(|&member| c.g.repr(member) == ty);
    sets.iter().rev().find(holds).map_or(0, |&(level, _)| level)
}

/// Random additions, links, scopes and speculations, against [`Sets`]: every node is
/// asked now and then. Wrong bodies: a link moves nothing, or only when the target is in
/// no set; a scope that was left still counts; a restore leaves the additions, or the
/// moves; an addition to an outer scope hides the inner one; a member that is found in
/// a closed scope answers 0 though an open one holds it.
#[test]
fn the_lists_of_the_nodes_agree_with_a_set_a_scope() {
    let (mut inside, mut undone, mut moved) = (0, 0, 0);
    for seed in 0..1_000 {
        let mut rng = Rng(seed);
        let mut c = checker(Mode::Success);
        c.g.level = CASE;
        let nodes: Vec<Ty> = (0..8).map(|_| constr(&mut c, INT, &[])).collect();
        let mut sets: Sets = Vec::new();
        let mut marks = Vec::new();
        let mut open = Vec::new();
        for step in 0..60 {
            let node = nodes[rng.below(8) as usize];
            match rng.below(12) {
                0 | 1 if sets.len() < 4 => {
                    let level = CASE + sets.len() as u32;
                    marks.push(c.enter_instance_scope(level));
                    sets.push((level, Vec::new()));
                }
                // A speculation is closed in the scope it was opened in.
                2 if open.last().is_none_or(|&(_, depth, _)| depth < sets.len()) => {
                    if let Some(mark) = marks.pop() {
                        c.leave_case(mark);
                        sets.pop();
                    }
                }
                3 => open.push((c.g.speculate(), sets.len(), sets.clone())),
                4 | 5
                    if open
                        .last()
                        .is_some_and(|&(_, depth, _)| depth == sets.len()) =>
                {
                    let (token, _, before) = open.pop().expect("seen above");
                    if rng.below(3) == 0 {
                        c.g.keep(token);
                    } else {
                        undone += u32::from(before != sets);
                        c.restore(token);
                        sets = before;
                    }
                }
                6 | 7 => {
                    let (from, to) = (c.g.repr(node), nodes[rng.below(8) as usize]);
                    let to = c.g.repr(to);
                    moved += u32::from(from != to && level_of(&mut c, &sets, from) != 0);
                    c.g.link(from, to);
                }
                _ if !sets.is_empty() => {
                    let at = rng.below(sets.len() as u64) as usize;
                    c.add_instances(sets[at].0, &[node]);
                    sets[at].1.push(node);
                }
                _ => {}
            }
            // Not after each step: a question takes closed scopes off, so one asked
            // while no other scope is open yet hides what is still there later.
            let asked = if rng.below(3) == 0 { &nodes[..] } else { &[] };
            for &node in asked {
                let node = c.g.repr(node);
                let level = level_of(&mut c, &sets, node);
                inside += u32::from(level > CASE);
                assert_eq!(c.instance_level(node), level, "seed {seed}, step {step}");
            }
        }
        while let Some((token, ..)) = open.pop() {
            c.g.keep(token);
        }
    }
    assert!(
        inside > 1_000 && undone > 100 && moved > 100,
        "{inside} {undone} {moved}"
    );
}

/// Steps, linear: `n` links into one member, each source a member too; one node used in
/// `n` matches one after the other, which are closed when the next begins; a member
/// that is linked on `n` times; a chain of copies, each of a tuple with `n` nodes of
/// which one is a member.
#[test]
fn members_at_ten_thousand() {
    let run = |shape: u32, n: u32| {
        let mut c = checker(Mode::Success);
        c.g.level = CASE;
        let one = constr(&mut c, INT, &[]);
        let more: Vec<Ty> = (0..n).map(|_| constr(&mut c, INT, &[])).collect();
        match shape {
            0 => {
                c.enter_instance_scope(CASE);
                c.add_instances(CASE, &more);
                let count = steps::scope(|| more.iter().for_each(|&from| c.g.link(from, one)));
                assert_eq!(c.instance_level(one), CASE);
                count
            }
            1 => steps::scope(|| {
                for _ in 0..n {
                    let mark = c.enter_instance_scope(CASE);
                    c.add_instances(CASE, &[one]);
                    assert_eq!(c.instance_level(one), CASE);
                    c.leave_case(mark);
                    assert_eq!(c.instance_level(one), 0);
                }
            }),
            2 => {
                c.enter_instance_scope(CASE);
                c.add_instances(CASE, &[one]);
                let mut from = one;
                let count = steps::scope(|| {
                    for &to in &more {
                        c.g.link(from, to);
                        from = to;
                    }
                });
                assert_eq!(c.instance_level(from), CASE);
                count
            }
            _ => {
                c.enter_instance_scope(CASE);
                c.add_local_type();
                let mut elements: Vec<Ty> = (0..n)
                    .map(|_| constr_at(&mut c, GENERIC, INT, &[]))
                    .collect();
                c.add_instances(CASE, &elements[..1]);
                elements.reverse();
                let root = tuple_at(&mut c, GENERIC, &elements);
                let mut copy = root;
                let count = steps::scope(|| copy = c.copy_in(root));
                let copy = c.g.repr(copy);
                let slots = c.g.nodes[copy.0 as usize].b;
                let last = c.g.lists[(slots + n - 1) as usize];
                assert_eq!(c.instance_level(last), CASE);
                count
            }
        }
    };
    for shape in 0..4 {
        let (small, large) = (run(shape, 1_000), run(shape, 10_000));
        assert!(
            small > 0 && large <= 11 * small,
            "shape {shape}: {small} {large}"
        );
    }
}
