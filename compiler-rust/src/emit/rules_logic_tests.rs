//! The logical rules (THREE_TREES 11.4, "T6h: the logical rules"), in the
//! oracle form of the header of `rules_e_tests.rs`.
use super::*;
use crate::lambda::js_exp_make::js_seq;

fn two<'a>(e: Vec<J<'a>>) -> (J<'a>, J<'a>) {
    let [x, y] = <[J<'a>; 2]>::try_from(e).unwrap_or_else(|_| panic!("two"));
    (x, y)
}
fn and_oracle(x: &T, y: &T) -> String {
    oracle(&[x.clone(), y.clone()], &|a, e| E::bin(BinOp::And, e[0], e[1], a), &|b, e, pool| {
        let (x, y) = two(e);
        b.bin_rule(BinOp::And, x, y, pool)
    })
}
fn or_oracle(x: &T, y: &T) -> String {
    oracle(&[x.clone(), y.clone()], &|a, e| E::bin(BinOp::Or, e[0], e[1], a), &|b, e, pool| {
        let (x, y) = two(e);
        b.bin_rule(BinOp::Or, x, y, pool)
    })
}
fn seq_oracle(x: &T, y: &T) -> String {
    oracle(&[x.clone(), y.clone()], &|a, e| js_seq(e[0], e[1], a), &|b, e, pool| {
        let (x, y) = two(e);
        b.seq_rule(x, y, pool)
    })
}
fn cond_oracle(x: &T, y: &T, z: &T) -> String {
    oracle(&[x.clone(), y.clone(), z.clone()], &|a, e| E::cond(e[0], e[1], e[2], a), &|b, e, pool| {
        let [x, y, z] = <[J<'_>; 3]>::try_from(e).unwrap_or_else(|_| panic!("three"));
        b.cond_rule(x, y, z, pool)
    })
}
fn cond(x: T, y: T, z: T) -> T {
    Cond(x.into(), y.into(), z.into())
}
fn seq(x: T, y: T) -> T {
    Seq(x.into(), y.into())
}
fn is(x: T, y: T) -> T {
    bin(BinOp::EqEqEq, x, y)
}
fn is_not(x: T, y: T) -> T {
    bin(BinOp::NotEqEq, x, y)
}

#[test]
fn je5_je6_jm1_a_pair_is_that_of_the_rule_in_use() {
    pairs(|x, y| {
        and_oracle(x, y);
        or_oracle(x, y);
        seq_oracle(x, y);
    });
}

/// What J-E9 knows of `v1`, and the near misses.
fn facts() -> Vec<T> {
    let literals = [
        Bool(true),
        Bool(false),
        Null,
        Undefined(false),
        Int(1),
        Float("1.0"),
        Float("NaN"),
        Float("-0."),
        Big(true, "1"),
        Big(false, "1"),
        Str("a"),
        Str("boolean"),
        Template("a"),
    ];
    let mut facts = vec![
        v(1),
        not(v(1)),
        v(2),
        Import(40, "a"),
        not(Import(40, "a")),
        Global("a"),
        Global("b"),
        is(Typeof(Global("a").into()), Str("boolean")),
        is(Global("a"), Int(1)),
        is_not(Global("b"), Int(1)),
        IsArray(v(1).into()),
        IsArray(v(2).into()),
        IsArray(Import(40, "a").into()),
        IsArray(dot(v(1), "a").into()),
        is(Typeof(v(2).into()), Str("boolean")),
        is(Typeof(Import(40, "a").into()), Str("boolean")),
        is(Typeof(Import(41, "a").into()), Str("boolean")),
        is(Typeof(Import(40, "b").into()), Str("boolean")),
        is_not(Typeof(v(1).into()), Str("boolean")),
        is(Str("boolean"), Typeof(v(1).into())),
        is(Null, v(1)),
        is(Import(40, "a"), Bool(true)),
        is(v(2), Int(1)),
        is_not(v(2), Str("a")),
        bin(BinOp::Lt, v(1), Int(1)),
    ];
    for name in ["boolean", "string", "number", "object", "undefined", "function"] {
        facts.push(is(Typeof(v(1).into()), Str(name)));
    }
    for literal in literals {
        facts.push(is(v(1), literal.clone()));
        facts.push(is_not(v(1), literal));
    }
    facts
}

#[test]
fn je9_je10_two_facts_of_a_variable_join_as_in_the_rule_in_use() {
    let facts = facts();
    let mut decided = [0; 3];
    for x in &facts {
        for y in &facts {
            decided[0] += usize::from(and_oracle(x, y) != plain(&bin(BinOp::And, x.clone(), y.clone())));
            decided[1] += usize::from(or_oracle(x, y) != plain(&bin(BinOp::Or, x.clone(), y.clone())));
            let no = Bool(false);
            decided[2] += usize::from(cond_oracle(x, &no, y) != plain(&cond(x.clone(), no, y.clone())));
        }
    }
    assert!(decided.iter().all(|count| *count > 250), "{decided:?}");
}

#[test]
fn je5_je6_a_name_before_a_junction_that_has_it() {
    let names = [v(1), v(2), Import(40, "a"), Import(41, "a"), Global("a"), Global("b")];
    for x in &names {
        for y in &names {
            for op in [BinOp::And, BinOp::Or] {
                let chain = |op| bin(op, v(3), v(4));
                for other in [effect(), Int(0), v(3), chain(BinOp::And), chain(BinOp::Or)] {
                    for right in [bin(op, y.clone(), other.clone()), bin(op, other, y.clone())] {
                        and_oracle(x, &right);
                        or_oracle(x, &right);
                    }
                }
            }
            for literal in [Str("a"), Int(1), Float("1.5"), Big(true, "1"), Template("a"), Null, Bool(true), v(3)] {
                for nothing in [Undefined(false), Undefined(true), Null] {
                    and_oracle(&is_not(x.clone(), nothing.clone()), &is(y.clone(), literal.clone()));
                    or_oracle(&is_not(x.clone(), nothing.clone()), &is(y.clone(), literal.clone()));
                }
            }
        }
    }
}

/// The junction whose operands change places has the row of the new order: a
/// chain that is now to its right is one the seal turns. The text does not
/// tell, for the printer writes no parentheses in a chain of `&&` or `||`; it
/// recurses on one that is not turned.
#[test]
fn je5_je6_a_junction_turned_for_a_name_has_the_row_of_its_operands() {
    for op in [BinOp::And, BinOp::Or] {
        for (other, seal) in [(bin(op, v(3), v(4)), true), (v(3), false)] {
            let allocator = Allocator::default();
            let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
            let (l, r) = (built(&v(1), &mut b, &mut pool), built(&bin(op, other, v(1)), &mut b, &mut pool));
            assert!(!r.row.has(flag::SEAL));
            let value = b.bin_rule(op, l, r, &mut pool);
            let (first, second) = sides_of(&value.expr);
            assert_eq!(value.row, Builder::bin_row(op, b.row(first), b.row(second)));
            assert_eq!((b.row(first).payload, value.row.has(flag::SEAL)), (1, seal));
        }
    }
}

/// The two references to `v1` have two ids: one is of a copy of its binder.
#[test]
fn je5_je6_a_copied_variable_is_its_original() {
    for and in [true, false] {
        for (x, y) in [(1, COPIES + 1), (COPIES + 1, 1)] {
            let allocator = Allocator::default();
            let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
            let (l, r) = (b.reference(x, 0), b.reference(y, 0));
            let value = if and { b.and_rule(l, r, &mut pool) } else { b.or_rule(l, r, &mut pool) };
            assert_eq!((value.row.kind, value.row.payload), (Kind::Var, x));
            assert!(matches!(pool.released.as_slice(), [Released::Var { variable, .. }] if *variable == y));
        }
    }
}

/// A float OCaml cannot read (`0b1.5`) is neither equal to a number nor
/// different from it. It prints as text that is no JavaScript, so the results
/// are compared by their form.
#[test]
fn je9_nothing_is_known_of_a_float_that_ocaml_cannot_read() {
    let bad = Float("0b1.5");
    for (one, two) in [(true, true), (true, false), (false, true)] {
        for (x, y) in [(bad.clone(), Int(1)), (Int(1), bad.clone()), (bad.clone(), bad.clone())] {
            let operands = [(one, x), (two, y)].map(|(equal, literal)| if equal { is(v(1), literal) } else { is_not(v(1), literal) });
            let mut a = JsArena::default();
            let values = operands.each_ref().map(|t| legacy(t, &mut a));
            let expected = E::js_and(values[0], values[1], &mut a);
            let joined = matches!(a.ek(expected), ExprKind::Bin(BinOp::And, ..));
            let allocator = Allocator::default();
            let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
            let [l, r] = operands.each_ref().map(|t| built(t, &mut b, &mut pool));
            let value = b.and_rule(l, r, &mut pool);
            assert_eq!(is_op(value.row, BinOp::And), joined, "{operands:?}");
            assert!(joined, "{operands:?}");
        }
    }
}

#[test]
fn je7_a_conditional_is_that_of_the_rule_in_use() {
    let tests = [
        v(1),
        not(v(1)),
        effect(),
        not(effect()),
        Bool(true),
        Bool(false),
        Int(0),
        Int(1),
        Float("0."),
        Big(true, "0"),
        Array(vec![]),
        Array(vec![effect()]),
        Tuple(vec![v(1)]),
        some(v(1)),
        Null,
        Str(""),
        Fun(0),
        is(v(1), Int(1)),
        bin(BinOp::Lt, v(1), v(2)),
        bin(BinOp::And, not(v(1)), is(v(2), Null)),
    ];
    let branches = [
        Bool(true),
        Bool(false),
        Int(0),
        Float("0."),
        Undefined(false),
        Null,
        v(2),
        Str("a"),
        effect(),
        Fun(0),
        seq(effect(), Undefined(false)),
        seq(effect(), Undefined(true)),
        seq(v(3), Undefined(false)),
        seq(effect(), Int(0)),
        seq(seq(effect(), Undefined(false)), Undefined(false)),
        cond(v(3), v(2), Str("a")),
        cond(not(v(3)), Str("a"), v(2)),
        cond(effect(), Bool(false), v(2)),
        cond(v(3), Undefined(false), Int(0)),
        cond(v(3), cond(v(4), v(2), Str("a")), Str("a")),
        is(Typeof(v(1).into()), Str("number")),
    ];
    for t in &tests {
        for y in &branches {
            for n in &branches {
                cond_oracle(t, y, n);
            }
        }
    }
}

/// The `undefined` behind both branches is the plain one, whichever the
/// branches had: a later comparison tells it from the unit value.
#[test]
fn je7_the_undefined_behind_two_branches_is_plain() {
    for (y, n) in [(false, false), (false, true), (true, false), (true, true)] {
        let operands = [v(1), seq(effect(), Undefined(y)), seq(Call(v(2).into(), vec![]), Undefined(n))];
        let mut a = JsArena::default();
        let values = operands.each_ref().map(|t| legacy(t, &mut a));
        let expected = E::cond(values[0], values[1], values[2], &mut a);
        let ExprKind::Seq(_, last) = a.ek(expected) else { panic!("a sequence") };
        let ExprKind::Undefined { is_unit } = a.ek(last) else { panic!("undefined") };
        let allocator = Allocator::default();
        let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
        let [x, y, n] = operands.each_ref().map(|t| built(t, &mut b, &mut pool));
        let value = b.cond_rule(x, y, n, &mut pool);
        let [_, last] = b.parts_of_seq(&value).expect("a sequence");
        assert_eq!((last.kind, last.aux == 1), (Kind::Undefined, is_unit));
    }
}

impl Random {
    /// A test on `v1` to `v3`, at most `depth` junctions deep.
    fn test(&mut self, depth: u32, facts: &[T]) -> T {
        if depth == 0 || self.below(4) == 0 {
            return match self.below(12) {
                0 => effect(),
                1 => Bool(self.below(2) == 0),
                2 => Fun(1),
                _ => self.of(facts),
            };
        }
        let x = self.test(depth - 1, facts);
        match self.below(9) {
            0 => not(x),
            n => bin(if n % 2 == 0 { BinOp::And } else { BinOp::Or }, x, self.test(depth - 1, facts)),
        }
    }
    fn branch(&mut self, depth: u32, facts: &[T]) -> T {
        if depth == 0 {
            return self.of(&[Bool(true), Bool(false), v(1), v(2), effect(), Undefined(false), Int(0), seq(effect(), Undefined(false))]);
        }
        match self.below(6) {
            0 => self.branch(0, facts),
            1 => self.test(1, facts),
            2 | 3 => seq(self.branch(depth - 1, facts), self.branch(depth - 1, facts)),
            _ => cond(self.test(1, facts), self.branch(depth - 1, facts), self.branch(depth - 1, facts)),
        }
    }
}

#[test]
fn generated_tests_agree_with_the_rules_in_use() {
    let facts = facts();
    let mut decided = [0; 4];
    for seed in 1..=4_000u64 {
        let mut random = Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
        // Mostly of `v1`, so that the facts meet.
        let (x, y) = (random.test(3, &facts), random.test(3, &facts));
        decided[0] += usize::from(and_oracle(&x, &y) != plain(&bin(BinOp::And, x.clone(), y.clone())));
        decided[1] += usize::from(or_oracle(&x, &y) != plain(&bin(BinOp::Or, x.clone(), y)));
        let (y, n) = (random.branch(3, &facts), random.branch(3, &facts));
        decided[2] += usize::from(cond_oracle(&x, &y, &n) != plain(&cond(x, y.clone(), n.clone())));
        decided[3] += usize::from(seq_oracle(&y, &n) != plain(&seq(y, n)));
    }
    assert!(decided.iter().all(|count| *count > 250), "{decided:?}");
}

/// The locations at and below two results are those of the same nodes.
fn same_places(a: &JsArena, x: Expr, b: &Builder<'_>, y: &Expression<'_>, of: &str) -> usize {
    let place = |span: Span| (span != SPAN).then(|| place_of(span.start));
    assert_eq!(a.expr_loc(x), place(y.span()), "{of}");
    let parts: Vec<Expr> = match a.ek(x) {
        ExprKind::Bin(BinOp::Eq, ..) => vec![],
        ExprKind::Bin(_, x, y) | ExprKind::Seq(x, y) => vec![x, y],
        ExprKind::JsNot(x) | ExprKind::Typeof(x) => vec![x],
        ExprKind::Cond(x, y, z) => vec![x, y, z],
        _ => vec![],
    };
    let mut places = usize::from(a.expr_loc(x).is_some());
    for (index, part) in parts.into_iter().enumerate() {
        let Operand::Node(y) = b.operand(y, index) else { unreachable!("an operand") };
        places += same_places(a, part, b, y, of);
    }
    places
}

/// Every node a rule keeps has the location it has in the rule in use, and
/// every node it makes has none.
#[test]
fn a_location_is_where_the_rule_in_use_puts_it() {
    let facts = facts();
    let mut places = 0;
    let mut check = |operands: &[T], old: Old<'_>, new: New<'_>| {
        let (mut a, allocator) = (JsArena::default(), Allocator::default());
        PLACE.set(Option::Some(1));
        let values: Vec<Expr> = operands.iter().map(|t| legacy(t, &mut a)).collect();
        PLACE.set(Option::None);
        let expected = old(&mut a, &values);
        let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
        PLACE.set(Option::Some(1));
        let values: Vec<J<'_>> = operands.iter().map(|t| built(t, &mut b, &mut pool)).collect();
        PLACE.set(Option::None);
        let result = new(&mut b, values, &mut pool);
        places += same_places(&a, expected, &b, &result.expr, &format!("{operands:?}"));
    };
    let mut both = |x: &T, y: &T| {
        let operands = [x.clone(), y.clone()];
        check(&operands, &|a, e| E::js_and(e[0], e[1], a), &|b, e, pool| {
            let (x, y) = two(e);
            b.and_rule(x, y, pool)
        });
        check(&operands, &|a, e| E::js_or(e[0], e[1], a), &|b, e, pool| {
            let (x, y) = two(e);
            b.or_rule(x, y, pool)
        });
        check(&operands, &|a, e| js_seq(e[0], e[1], a), &|b, e, pool| {
            let (x, y) = two(e);
            b.seq_rule(x, y, pool)
        });
        for operands in [[x.clone(), y.clone(), Bool(false)], [x.clone(), Bool(false), y.clone()], [v(3), x.clone(), y.clone()]] {
            check(&operands, &|a, e| E::cond(e[0], e[1], e[2], a), &|b, e, pool| {
                let [x, y, z] = <[J<'_>; 3]>::try_from(e).unwrap_or_else(|_| panic!("three"));
                b.cond_rule(x, y, z, pool)
            });
        }
    };
    for x in &facts {
        for y in &facts {
            both(x, y);
        }
    }
    for op in [BinOp::And, BinOp::Or] {
        both(&v(1), &bin(op, v(2), v(1)));
        both(&v(1), &bin(op, v(1), v(2)));
    }
    for seed in 1..=1_500u64 {
        let mut random = Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
        both(&random.test(3, &facts), &random.test(3, &facts));
        both(&random.branch(3, &facts), &random.branch(3, &facts));
    }
    assert!(places > 20_000, "{places}");
}

/// A part the result has twice is copied, with functions of its own, and the
/// lowering is told each reference the copy has.
#[test]
fn a_part_used_twice_is_copied() {
    // `(true || true && v2) && f` is `f || f && v2`: decided on both sides of
    // the `||`.
    let left = bin(BinOp::Or, Bool(true), bin(BinOp::And, Bool(true), v(2)));
    for right in [Fun(2), dot(v(1), "a"), append(v(1), v(3)), Global("a"), append(Global("a"), v(3))] {
        let allocator = Allocator::default();
        let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
        let (l, r) = (built(&left, &mut b, &mut pool), built(&right, &mut b, &mut pool));
        let (functions, id) = (pool.functions, r.expr.node_id());
        let value = b.and_rule(l, r, &mut pool);
        assert!(is_op(value.row, BinOp::Or), "{right:?}");
        let (first, second) = sides_of(&value.expr);
        assert_eq!(first.node_id(), id, "the first use is the part");
        let (second, _) = sides_of(second);
        assert_ne!(second.node_id(), id);
        assert_eq!(b.row(first).kind, b.row(second).kind);
        assert_eq!(pool.functions - functions, u32::from(has_function(&right)));
        assert_eq!(pool.copied.len(), references_of(&right));
        and_oracle(&left, &right);
    }
}
fn sides_of<'s, 'a>(expr: &'s Expression<'a>) -> (&'s Expression<'a>, &'s Expression<'a>) {
    let Expression::LogicalExpression(node) = expr else { panic!("a junction") };
    (&node.left, &node.right)
}
fn references_of(t: &T) -> usize {
    let text = format!("{t:?}");
    ["Var(", "Global(", "Fun("].iter().map(|kind| text.matches(kind).count()).sum()
}

/// A try that copies a part allocates nothing of its own: what is left are the
/// tables that grow with the nodes.
#[test]
fn a_try_keeps_its_vectors() {
    let left = bin(BinOp::Or, Bool(true), bin(BinOp::And, Bool(true), v(2)));
    let right = append(v(1), v(3));
    let allocator = Allocator::default();
    let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
    let mut allocations = 0;
    for round in 0..200 {
        let (l, r) = (built(&left, &mut b, &mut pool), built(&right, &mut b, &mut pool));
        pool.released.clear();
        pool.copied.clear();
        let measured = allocation_counter::measure(|| {
            std::hint::black_box(b.and_rule(l, r, &mut pool));
        });
        assert_eq!(pool.copied.len(), 2);
        // The first rounds warm the builder.
        allocations += if round < 100 { 0 } else { measured.count_total };
    }
    assert!(allocations < 20, "{allocations}");
}

/// The steps of one rule on a chain of `n` parts: the walks are linear in it,
/// and J-E9 is bounded whatever its length.
#[test]
fn a_chain_of_tests_costs_its_length_on_a_small_stack() {
    std::thread::Builder::new().stack_size(512 << 10).spawn(chains).unwrap().join().unwrap();
}

fn chains() {
    type Chain = (&'static str, u64, fn(&mut Builder<'_>, &mut Pool, u32) -> u64);
    /// `v0 === 0 op v1 === 1 op ..`, nested to one side.
    fn tests<'a>(b: &mut Builder<'a>, op: BinOp, n: u32, right: bool) -> J<'a> {
        let part = |b: &mut Builder<'a>, at: u32| {
            let (x, y) = (b.reference(at, 0), b.int(at as i32));
            b.bin(BinOp::EqEqEq, x, y)
        };
        let mut value = part(b, 0);
        for at in 1..n {
            let part = part(b, at);
            value = if right { b.bin(op, part, value) } else { b.bin(op, value, part) };
        }
        value
    }
    fn conds<'a>(b: &mut Builder<'a>, n: u32) -> J<'a> {
        let mut value = b.reference(1, 0);
        for at in 0..n {
            let (test, other) = (b.reference(at + 3, 0), b.reference(1, 0));
            value = b.cond(test, value, other);
        }
        value
    }
    let cases: [Chain; 9] = [
        ("&& to the left", 0, |b, pool, n| {
            let (x, y) = (tests(b, BinOp::And, n, false), b.reference(1, 0));
            let from = b.steps;
            b.and_rule(x, y, pool);
            b.steps - from
        }),
        ("&& to the right", 0, |b, pool, n| {
            let (y, x) = (tests(b, BinOp::And, n, true), b.reference(1, 0));
            let from = b.steps;
            b.and_rule(x, y, pool);
            b.steps - from
        }),
        ("|| to the left", 3, |b, pool, n| {
            let (x, y) = (tests(b, BinOp::Or, n, false), b.reference(n, 0));
            let zero = b.int(0);
            let y = b.bin(BinOp::EqEqEq, y, zero);
            let from = b.steps;
            b.or_rule(x, y, pool);
            b.steps - from
        }),
        ("true && a chain", 1, |b, pool, n| {
            let (x, y) = (b.boolean(true), tests(b, BinOp::And, n, false));
            let from = b.steps;
            b.and_rule(x, y, pool);
            b.steps - from
        }),
        ("false && a chain, which goes", 4, |b, pool, n| {
            let (x, y) = (b.boolean(false), tests(b, BinOp::And, n, false));
            let from = b.steps;
            let value = b.and_rule(x, y, pool);
            assert_eq!(value.row.kind, Kind::Bool);
            b.steps - from
        }),
        ("a chain and itself", 34, |b, pool, n| {
            let (x, y) = (tests(b, BinOp::Or, n, true), tests(b, BinOp::Or, n, true));
            let from = b.steps;
            b.and_rule(x, y, pool);
            b.steps - from
        }),
        ("conditionals that share a branch", 8_200, |b, pool, n| {
            let (x, y, z) = (b.reference(2, 0), conds(b, n), b.reference(1, 0));
            let from = b.steps;
            b.cond_rule(x, y, z, pool);
            b.steps - from
        }),
        ("negations", 5, |b, pool, n| {
            let mut test = b.reference(2, 0);
            for _ in 0..n {
                test = b.not(test);
            }
            let (y, z) = (b.reference(1, 0), b.reference(3, 0));
            let from = b.steps;
            let value = b.cond_rule(test, y, z, pool);
            assert_eq!(value.row.kind, Kind::Cond);
            b.steps - from
        }),
        ("sequences", 16, |b, pool, n| {
            let [x, y] = [0, 1].map(|_| {
                let callee = b.reference(0, 0);
                let mark = b.mark();
                let mut value = b.call(callee, mark, 0, false);
                for _ in 0..n {
                    let last = b.undefined(false);
                    value = b.seq(value, last);
                }
                value
            });
            let from = b.steps;
            let value = b.seq_rule(x, y, pool);
            assert_eq!(value.row.kind, Kind::Seq);
            b.steps - from
        }),
    ];
    for (name, per_part, run) in cases {
        let [small, large] = [1_000, 10_000].map(|n| {
            let allocator = Allocator::default();
            run(&mut Builder::new(&allocator), &mut Pool::default(), n)
        });
        eprintln!("CHAIN {name}: {small} and {large}");
        assert!(large <= per_part * 10_000 + 15_000, "{name}: {small} and {large}");
    }
}
