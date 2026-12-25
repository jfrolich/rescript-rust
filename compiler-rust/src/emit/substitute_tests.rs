//! `Builder::substitute_parameters` with tests a parameter decides, and the
//! purity it writes again.
use super::tests::statements::{print_program, written};
use super::*;
use crate::emit::builder_copy::Released;

/// The parameters 1 to 9 of a function by what is passed for them: an integer
/// or a boolean, or the variable 20 more.
#[derive(Default)]
struct Arguments {
    ints: Vec<(u32, i32)>,
    bools: Vec<(u32, bool)>,
    given: Vec<Released>,
}
impl<'a> Parameters<'a> for Arguments {
    fn replaced(&mut self, b: &mut Builder<'a>, old: &Expression<'a>) -> Option<J<'a>> {
        let variable = b.row(old).payload;
        if let Some(&(_, value)) = self.ints.iter().find(|entry| entry.0 == variable) {
            return Some(b.int(value));
        }
        if let Some(&(_, value)) = self.bools.iter().find(|entry| entry.0 == variable) {
            return Some(b.boolean(value));
        }
        (1..10).contains(&variable).then(|| b.reference(variable + 20, 0))
    }
    fn truth(&mut self, b: &Builder<'a>, test: &Expression<'a>) -> Option<bool> {
        let (mut test, mut negated) = (test, false);
        while let Expression::UnaryExpression(node) = test
            && b.row(test).kind == Kind::Not
        {
            (test, negated) = (&node.argument, !negated);
        }
        let row = b.row(test);
        let of = |variable| row.kind == Kind::Var && row.payload == variable;
        let int = self.ints.iter().find(|entry| of(entry.0)).map(|entry| entry.1 != 0);
        int.or(self.bools.iter().find(|entry| of(entry.0)).map(|entry| entry.1)).map(|value| value != negated)
    }
    fn released(&mut self, given: Released) {
        self.given.push(given);
    }
}

fn v<'a>(b: &mut Builder<'a>, variable: u32) -> J<'a> {
    b.reference(variable, 0)
}
/// `statement` as it is printed without the seal.
fn text<'a>(b: &mut Builder<'a>, statement: S<'a>) -> String {
    let mark = b.stage_mark();
    b.stage(statement);
    let list = b.list(mark);
    let body = written(b, list);
    print_program(b, body, 40).trim().into()
}
fn effect<'a>(b: &mut Builder<'a>) -> J<'a> {
    let (callee, mark) = (b.reference(15, 0), b.mark());
    b.call(callee, mark, 0, false)
}
/// The row of the value of `let v10 = value;` after the substitution, which is
/// that of the value built from what is passed; every mark is gone.
fn value_after<'a>(b: &mut Builder<'a>, value: J<'a>, arguments: &mut Arguments) -> Row {
    let mut statement = b.declare(10, 0, Some(value));
    b.substitute_parameters(&mut statement, arguments);
    assert!(b.rows.iter().all(|row| !row.has(flag::GAINS)));
    assert!(b.operands.is_empty());
    let mark = b.stage_mark();
    let row = b.row(statement.value().expect("a value"));
    b.stage(statement);
    let list = b.list(mark);
    b.assert_placed(list);
    row
}

#[test]
fn a_division_is_pure_once_its_divisor_is_a_literal_that_cannot_throw() {
    for op in [BinOp::Div, BinOp::Mod, BinOp::Pow] {
        for divisor in [2, 0] {
            // `[f, (v1 op v2, 7)]` under a `typeof`, two levels above it.
            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            let (x, d) = (v(&mut b, 1), v(&mut b, 2));
            let quotient = b.bin(op, x, d);
            assert!(!quotient.row.has(flag::PURE));
            let (seven, mark) = (b.int(7), b.mark());
            let pair = b.seq(quotient, seven);
            b.push(pair);
            let list = b.array(mark, 0);
            let value = b.typeof_(list);
            let mut arguments = Arguments { ints: vec![(2, divisor)], ..Default::default() };
            let row = value_after(&mut b, value, &mut arguments);
            let (x, d) = (v(&mut b, 1), b.int(divisor));
            let direct = b.bin(op, x, d).row;
            assert_eq!(row.flags & PURITY, direct.flags & PURITY, "{op:?} {divisor}");
        }
    }
    // The divisor is a literal and something beside it still runs code.
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let (x, d) = (v(&mut b, 1), v(&mut b, 2));
    let (quotient, call) = (b.bin(BinOp::Div, x, d), effect(&mut b));
    let value = b.bin(BinOp::Plus, quotient, call);
    let mut arguments = Arguments { ints: vec![(2, 2)], ..Default::default() };
    assert_eq!(value_after(&mut b, value, &mut arguments).flags & PURITY, 0);
}

/// What the lowering said of a node itself stays when the node is read again.
#[test]
fn an_assumed_fact_stays() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let (x, d, mut call) = (v(&mut b, 1), v(&mut b, 2), effect(&mut b));
    let quotient = b.bin(BinOp::Div, x, d);
    call.row.flags |= flag::STRICT;
    b.rows[call.expr.node_id().index()] = call.row;
    let mark = b.mark();
    b.push(quotient);
    b.push(call);
    let mut value = b.array(mark, 0);
    value.row.flags |= flag::STRICT;
    b.rows[value.expr.node_id().index()] = value.row;
    let mut arguments = Arguments { ints: vec![(2, 2)], ..Default::default() };
    let row = value_after(&mut b, value, &mut arguments);
    assert!(row.has(flag::STRICT) && !row.has(flag::PURE));
}

#[test]
fn a_decided_conditional_is_its_branch_and_gives_back_the_rest() {
    let cases: [(bool, bool, &str); 4] = [
        (true, false, "let v10 = (v21, v15());"),
        (false, false, "let v10 = (v21, 5);"),
        (true, true, "let v10 = (v21, 5);"),
        (false, true, "let v10 = (v21, v15());"),
    ];
    for (passed, negated, wanted) in cases {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        // `(v1, v2 ? v15() : v3 ? 5 : v4)`, `v3` passed as `true`.
        let (first, mut test) = (v(&mut b, 1), v(&mut b, 2));
        if negated {
            test = b.not(test);
        }
        let then = effect(&mut b);
        let (inner, five, other) = (v(&mut b, 3), b.int(5), v(&mut b, 4));
        let otherwise = b.cond(inner, five, other);
        let choice = b.cond(test, then, otherwise);
        let value = b.seq(first, choice);
        let mut statement = b.declare(10, 0, Some(value));
        let mut arguments = Arguments { bools: vec![(2, passed), (3, true)], ..Default::default() };
        b.substitute_parameters(&mut statement, &mut arguments);
        let pure = passed == negated;
        assert_eq!(b.row(statement.value().unwrap()).has(PURITY), pure, "the branch that runs no code");
        let mut gone: Vec<u32> = arguments
            .given
            .iter()
            .map(|given| match given {
                Released::Var { variable, .. } => *variable,
                given => panic!("{given:?}"),
            })
            .collect();
        gone.sort_unstable();
        assert_eq!(gone, if pure { vec![2, 3, 4, 15] } else { vec![2, 3, 4] });
        assert_eq!(text(&mut b, statement), wanted);
    }
}

#[test]
fn a_decided_negation_is_a_boolean_and_a_branch_can_be_a_parameter() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    // `[!v2, v2 ? v1 : v3, !v1]`, `v2` passed as 0.
    let mark = b.mark();
    let x = v(&mut b, 2);
    let not = b.not(x);
    b.push(not);
    let [test, then, otherwise] = [2, 1, 3].map(|variable| v(&mut b, variable));
    let choice = b.cond(test, then, otherwise);
    b.push(choice);
    let x = v(&mut b, 1);
    let not = b.not(x);
    b.push(not);
    let value = b.array(mark, 0);
    let mut statement = b.declare(10, 0, Some(value));
    let mut arguments = Arguments { ints: vec![(2, 0)], ..Default::default() };
    b.substitute_parameters(&mut statement, &mut arguments);
    assert_eq!(arguments.given.len(), 3);
    assert_eq!(text(&mut b, statement), "let v10 = [\n  true,\n  v23,\n  !v21\n];");
}

/// Marks and computing again are linear: each node once, however many divisors
/// changed below it, and a statement without one pays nothing.
#[test]
fn many_divisors_under_one_node_cost_each_node_once() {
    let steps = |n: usize, deep: bool, divide: bool| {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let op = if divide { BinOp::Div } else { BinOp::Mul };
        let value = if deep {
            let mut value = v(&mut b, 1);
            for _ in 0..n {
                let d = v(&mut b, 2);
                value = b.bin(op, value, d);
            }
            value
        } else {
            let mark = b.mark();
            for _ in 0..n {
                let (x, d) = (v(&mut b, 1), v(&mut b, 2));
                let quotient = b.bin(op, x, d);
                b.push(quotient);
            }
            b.array(mark, 0)
        };
        let nodes = b.nodes() as u64;
        let mut statement = b.declare(10, 0, Some(value));
        let before = (b.steps, b.nodes());
        let mut arguments = Arguments { ints: vec![(2, 2)], ..Default::default() };
        b.substitute_parameters(&mut statement, &mut arguments);
        assert!(b.row(statement.value().unwrap()).has(PURITY));
        // The statement and its nodes are read once; the rest is the purity.
        b.steps - before.0 - (b.nodes() - before.1) as u64 - nodes - 1
    };
    for n in [1_000, 10_000] {
        assert_eq!(steps(n, true, true), n as u64);
        assert_eq!(steps(n, false, true), n as u64 + 1);
        assert_eq!(steps(n, true, false), 0);
        assert_eq!(steps(n, false, false), 0);
    }
}
