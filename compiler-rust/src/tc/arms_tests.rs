//! Tests of `arms.rs` (CHECKER_REWRITE 10.29, decisions 354 to 356).

use super::arms::ArmId;
use super::decl_oracle::Rng;
use super::expand::{ExpandMode, TypeInfo};
use super::graph::{Mode, NONE};
use super::r3_tests::{CASE, Fresh, INT, N0, N1, STRING, constr, pattern_checker};
use super::steps;
use super::unify::{Checker, GADT_LOCAL};

/// `count` newtypes more; the index of the first.
fn newtypes(c: &mut Checker, count: u32) -> u32 {
    let first = c.types.rows.len() as u32;
    let row = c.types.rows[N0 as usize];
    c.types.rows.extend((0..count).map(|_| row));
    first
}

/// The equation `ty = target`, both without arguments.
fn equate(c: &mut Checker, ty: u32, target: u32) {
    let target = constr(c, target, &[]);
    c.add_gadt_equation(ty, target).expect("an equation");
}

/// Whether `ty` and `target` unify where the checker stands. Both are new nodes, so
/// nothing that is read later changes.
fn same(c: &mut Checker, ty: u32, target: u32) -> bool {
    let (left, right) = (constr(c, ty, &[]), constr(c, target, &[]));
    c.unify(&mut Fresh::default(), left, right).is_ok()
}

/// `(type a, x: g<a>) => switch x { | I(_) => .. | S(_) => .. }`: `a` is an `int` in the
/// first arm, a `string` in the second and neither outside, however often each is
/// entered. Wrong bodies: the equations of the arm that is left stay; those of the arm
/// entered do not come; what was memorized in one arm is read in the next.
#[test]
fn an_arm_is_entered_again() {
    let mut c = pattern_checker(Mode::Success);
    // The match: a node below its level may not use an equation of its arms
    // (compiler/ml/ctype.ml:1226).
    c.g.level = CASE;
    c.begin_arm();
    c.enter_instance_scope(CASE);
    let base = c.end_arm();
    let before = c.types.rows.clone();
    let arm = |c: &mut Checker, target: u32| {
        c.go_to(base);
        assert_eq!((c.types.rows == before, c.arms.in_force), (true, 0));
        c.begin_arm();
        let (ty, target) = (constr(c, N0, &[]), constr(c, target, &[]));
        assert!(
            c.unify_pattern(&mut Fresh::default(), CASE, true, true, ty, target)
                .is_ok()
        );
        c.end_arm()
    };
    let first = arm(&mut c, INT);
    let second = arm(&mut c, STRING);
    // One node of `a`, expanded in each arm.
    let a = constr(&mut c, N0, &[]);
    for _ in 0..3 {
        for (arm, is) in [
            (first, Some(INT)),
            (base, None),
            (second, Some(STRING)),
            (ArmId::UNIT, None),
        ] {
            c.go_to(arm);
            assert_eq!(c.arms.in_force, u32::from(is.is_some()));
            assert_eq!(c.gadt & GADT_LOCAL != 0, is.is_some());
            for target in [INT, STRING] {
                assert_eq!(same(&mut c, N0, target), is == Some(target), "{arm:?}");
            }
            let expanded = c.expand_head(a, ExpandMode::Safe).unwrap();
            let expanded = c.g.repr(expanded);
            let head = c.g.nodes[expanded.0 as usize].a;
            assert_eq!(head, is.unwrap_or(N0), "{arm:?}");
        }
    }
    assert_eq!(c.types.rows, before);
}

/// Two equations on one type in one arm: the later is in force, and leaving the arm
/// brings back what was before both. Wrong body: they are taken out in the order made.
#[test]
fn the_equations_of_an_arm_are_taken_out_last_first() {
    let mut c = pattern_checker(Mode::Success);
    let before = c.types.rows.clone();
    c.begin_arm();
    equate(&mut c, N0, INT);
    let under_one = c.types.rows[N0 as usize];
    equate(&mut c, N0, STRING);
    let under_both = c.types.rows[N0 as usize];
    let arm = c.end_arm();
    assert_ne!(under_one, under_both);
    for _ in 0..2 {
        c.go_to(ArmId::UNIT);
        assert_eq!(c.types.rows, before);
        c.go_to(arm);
        assert_eq!(c.types.rows[N0 as usize], under_both);
    }
}

/// A bit of a row that is written while an equation of it is out of force, or in force,
/// holds in every arm. Wrong body: `Equation` keeps the whole row.
#[test]
fn a_bit_written_late_holds_in_every_arm() {
    let mut c = pattern_checker(Mode::Success);
    c.begin_arm();
    equate(&mut c, N0, INT);
    let arm = c.end_arm();
    let late = |c: &mut Checker, bit: u8| c.types.rows[N0 as usize].reserved |= bit;
    late(&mut c, 2);
    c.go_to(ArmId::UNIT);
    late(&mut c, 4);
    assert_eq!(c.types.rows[N0 as usize].reserved, 6);
    c.go_to(arm);
    assert_eq!(c.types.rows[N0 as usize].reserved, 6);
}

/// The scope of instances and the bit of local types are an arm's own: a match opens an
/// arm for its scope, and an existential type alone is a local type of its arm. Wrong
/// bodies: `go_to` leaves the scope, or the bit; `drop_arm` does.
#[test]
fn an_arm_has_its_scope_and_its_local_types() {
    let mut c = pattern_checker(Mode::Success);
    let stands = |c: &Checker| (c.g.members.scope(), c.gadt & GADT_LOCAL);
    c.begin_arm();
    c.enter_instance_scope(CASE);
    let of_match = c.end_arm();
    let scope = c.g.members.scope();
    c.begin_arm();
    c.add_local_type();
    let existential = c.end_arm();
    c.go_to(of_match);
    assert_eq!(stands(&c), (scope, 0));
    // An inner match, whose arm fails.
    c.begin_arm();
    c.enter_instance_scope(CASE + 2);
    equate(&mut c, N1, INT);
    c.drop_arm();
    assert_eq!((c.arms.current, stands(&c)), (of_match, (scope, 0)));
    assert_eq!((c.equations.len(), c.arms.in_force), (0, 0));
    c.go_to(existential);
    assert_eq!(stands(&c), (scope, GADT_LOCAL));
    c.go_to(ArmId::UNIT);
    assert_eq!(stands(&c), (NONE, 0));
}

/// Random trees of arms, moves between any two of them, and arms that are dropped,
/// against a table written anew for each arm: the unit's rows with the equations of the
/// arms on its way, in order.
#[test]
fn moving_between_arms_agrees_with_a_table_an_arm() {
    for seed in 0..300 {
        let mut rng = Rng(seed);
        let mut c = pattern_checker(Mode::Success);
        let first = newtypes(&mut c, 4);
        let mut tables: Vec<Vec<TypeInfo>> = vec![c.types.rows.clone()];
        for _ in 0..40 {
            let at = rng.below(tables.len() as u64) as u32;
            c.go_to(ArmId(at));
            assert_eq!(c.types.rows, tables[at as usize], "seed {seed}, arm {at}");
            if rng.below(2) == 0 {
                continue;
            }
            c.begin_arm();
            for _ in 0..rng.below(4) {
                let target = [INT, STRING][rng.below(2) as usize];
                let ty = first + rng.below(4) as u32;
                equate(&mut c, ty, target);
            }
            if rng.below(3) == 0 {
                c.drop_arm();
                assert_eq!(c.types.rows, tables[at as usize], "seed {seed}, dropped");
            } else {
                let table = c.types.rows.clone();
                assert_eq!(c.end_arm(), ArmId(tables.len() as u32));
                tables.push(table);
            }
        }
        // The next unit begins in none of them.
        c.arms.reset();
        assert_eq!((c.arms.current, c.arms.in_force), (ArmId::UNIT, 0));
    }
}

/// Steps, linear in the arms and equations on the way: `n` arms with an equation each,
/// visited four times as a match does; a match at the end of a chain of `n` arms, whose
/// own arms do not walk the chain; one arm of `n` equations.
#[test]
fn moving_costs_the_way() {
    let siblings = |n: u32| {
        let mut c = pattern_checker(Mode::Success);
        let arms: Vec<ArmId> = (0..n)
            .map(|_| {
                c.go_to(ArmId::UNIT);
                c.begin_arm();
                equate(&mut c, N0, INT);
                c.end_arm()
            })
            .collect();
        steps::scope(|| {
            for _ in 0..4 {
                arms.iter().for_each(|&arm| c.go_to(arm));
            }
        })
    };
    let nested = |n: u32| {
        let mut c = pattern_checker(Mode::Success);
        let first = newtypes(&mut c, n);
        for at in 0..n {
            c.begin_arm();
            equate(&mut c, first + at, INT);
            c.end_arm();
        }
        let base = c.arms.current;
        let inner: Vec<ArmId> = [INT, STRING]
            .into_iter()
            .map(|target| {
                c.go_to(base);
                c.begin_arm();
                equate(&mut c, N0, target);
                c.end_arm()
            })
            .collect();
        let between = steps::scope(|| c.go_to(inner[0]));
        assert!(between <= 6, "between two arms below {n}: {between}");
        steps::scope(|| c.go_to(ArmId::UNIT))
    };
    let wide = |n: u32| {
        let mut c = pattern_checker(Mode::Success);
        let first = newtypes(&mut c, n);
        c.begin_arm();
        (0..n).for_each(|at| equate(&mut c, first + at, INT));
        let arm = c.end_arm();
        steps::scope(|| {
            c.go_to(ArmId::UNIT);
            c.go_to(arm);
        })
    };
    for (name, count) in [
        ("siblings", &siblings as &dyn Fn(u32) -> u64),
        ("nested", &nested),
        ("wide", &wide),
    ] {
        let (small, large) = (count(1_000), count(10_000));
        assert!(small > 0 && large <= 11 * small, "{name}: {small} {large}");
    }
}
