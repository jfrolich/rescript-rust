//! The rules of the primitives (THREE_TREES 11.4, "T6j: the rules of the
//! primitives"), in the oracle form of the header of `rules_e_tests.rs`.
use super::*;
use crate::lambda::js_exp_make as old;
use crate::lambda::lam_compat::{Comparison, FieldRef};
use crate::string_literal::{TemplateSegment, template_from_semantic};

type OldTwo = fn(Expr, Expr, &mut JsArena) -> Expr;
type NewTwo = for<'a> fn(&mut Builder<'a>, J<'a>, J<'a>, &mut Pool) -> J<'a>;

fn two_oracle(x: &T, y: &T, rule: OldTwo, new: NewTwo) -> String {
    oracle(&[x.clone(), y.clone()], &|a, e| rule(e[0], e[1], a), &|b, mut e, pool| {
        let y = e.pop().unwrap();
        new(b, e.pop().unwrap(), y, pool)
    })
}
fn one_oracle(x: &T, rule: fn(Expr, &mut JsArena) -> Expr, new: for<'a> fn(&mut Builder<'a>, J<'a>, &mut Pool) -> J<'a>) -> String {
    oracle(std::slice::from_ref(x), &|a, e| rule(e[0], a), &|b, mut e, pool| new(b, e.pop().unwrap(), pool))
}

fn shifted(x: T, by: T) -> T {
    bin(BinOp::Lsr, x, by)
}
fn or(x: T, y: T) -> T {
    bin(BinOp::Bor, x, y)
}
fn seq(x: T, y: T) -> T {
    Seq(x.into(), y.into())
}

/// What the integer rules tell apart, and the near misses.
fn integers() -> Vec<T> {
    let mut all: Vec<T> = [0, 1, 2, 3, 31, 1 << 30, -1, -2, i32::MIN, i32::MAX].map(Int).to_vec();
    all.extend([
        v(1),
        effect(),
        Float("0."),
        Float("2"),
        Float("2.0"),
        Float("NaN"),
        Big(true, "2"),
        Undefined(false),
        Undefined(true),
        Null,
        Str("a"),
        Length(v(1).into()),
        Length(effect().into()),
        shifted(v(1), Int(0)),
        shifted(effect(), Int(0)),
        shifted(v(1), Int(3)),
        shifted(v(1), Int(-3)),
        shifted(v(1), v(2)),
        shifted(Int(0), v(1)),
        shifted(shifted(v(1), Int(0)), Int(0)),
        shifted(or(v(1), Int(0)), Int(0)),
        shifted(Int(7), Int(0)),
        or(v(1), Int(0)),
        or(Int(0), v(1)),
        or(v(1), Int(1)),
        or(or(v(1), Int(0)), Int(0)),
        or(shifted(v(1), Int(0)), Int(0)),
        or(shifted(v(1), Int(2)), Int(0)),
        or(Int(7), Int(0)),
        or(Tag(v(1).into()), Int(0)),
        or(Int(0), Tag(v(1).into())),
        or(Tag(effect().into()), Int(0)),
        or(Tag(v(1).into()), Int(1)),
        or(dot(v(1), "TAG"), Int(0)),
        Tag(v(1).into()),
        bin(BinOp::Plus, v(1), Int(2)),
        bin(BinOp::Minus, v(1), Int(2)),
        bin(BinOp::Band, v(1), Int(0)),
    ]);
    all
}

#[test]
fn jm3_to_jm8_jm13_integers_are_those_of_the_rules_in_use() {
    let integers = integers();
    for x in &integers {
        one_oracle(x, old::to_int32, |b, x, pool| b.int32_rule(x, pool));
        one_oracle(x, old::int_bnot, |b, x, pool| b.int_bnot_rule(x, pool));
        for y in &integers {
            for (rule, new) in RULES {
                two_oracle(x, y, rule, new);
            }
        }
    }
}

/// An expression whose operators are made by the rules, from the inside out.
enum Plan {
    Leaf,
    Of(usize, Box<Plan>, Box<Plan>),
}

fn plan(random: &mut Random, depth: u32, forms: &[T], leaves: &mut Vec<T>) -> Plan {
    if depth == 0 || random.below(6) == 0 {
        leaves.push(random.of(forms));
        return Plan::Leaf;
    }
    let rule = random.below(RULES.len() as u32) as usize;
    let left = plan(random, depth - 1, forms, leaves);
    Plan::Of(rule, left.into(), plan(random, depth - 1, forms, leaves).into())
}

/// What one rule leaves is what the next one reads.
#[test]
fn integers_made_by_rule_over_rule_are_those_of_the_rules_in_use() {
    fn old_value(plan: &Plan, a: &mut JsArena, leaves: &mut std::slice::Iter<'_, Expr>) -> Expr {
        let Plan::Of(rule, x, y) = plan else { return *leaves.next().unwrap() };
        let x = old_value(x, a, leaves);
        let y = old_value(y, a, leaves);
        RULES[*rule].0(x, y, a)
    }
    fn new_value<'a>(plan: &Plan, b: &mut Builder<'a>, leaves: &mut std::vec::IntoIter<J<'a>>, pool: &mut Pool) -> J<'a> {
        let Plan::Of(rule, x, y) = plan else { return leaves.next().unwrap() };
        let x = new_value(x, b, leaves, pool);
        let y = new_value(y, b, leaves, pool);
        RULES[*rule].1(b, x, y, pool)
    }
    let forms = integers();
    for seed in 1..=3_000u64 {
        let mut leaves = Vec::new();
        let plan = plan(&mut Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15)), 4, &forms, &mut leaves);
        oracle(&leaves, &|a, e| old_value(&plan, a, &mut e.iter()), &|b, e, pool| new_value(&plan, b, &mut e.into_iter(), pool));
    }
}

/// The quotient or the remainder of the compiler in use.
fn divided(check: bool, modulo: bool, x: Expr, y: Expr, a: &mut JsArena) -> Expr {
    let mut compiler = crate::lambda::lam_compile::LambdaCompiler::new();
    compiler.j = std::mem::take(a);
    compiler.check_div_by_zero = check;
    let value = if modulo { compiler.int32_mod_expr(x, y) } else { compiler.int32_div_expr(x, y) };
    *a = compiler.j;
    value
}

/// Each rule on two integers, in use and over the builder.
const RULES: [(OldTwo, NewTwo); 14] = [
    (old::int32_bor, |b, x, y, pool| b.int_or_rule(x, y, pool)),
    (old::int32_add, |b, x, y, pool| b.int_add_rule(false, x, y, pool)),
    (old::int32_minus, |b, x, y, pool| b.int_add_rule(true, x, y, pool)),
    (old::int32_mul, |b, x, y, pool| b.int_mul_rule(x, y, pool)),
    (old::int32_pow, |b, x, y, pool| b.int_pow_rule(x, y, pool)),
    (old::int32_lsl, |b, x, y, pool| b.int_lsl_rule(x, y, pool)),
    (old::int32_bxor, |b, x, y, pool| b.int_xor_rule(x, y, pool)),
    (old::int32_band, |b, x, y, pool| b.int_and_rule(x, y, pool)),
    (old::compile_int_equality, |b, x, y, pool| b.int_eq_rule(x, y, pool)),
    (|x, y, a| divided(false, false, x, y, a), |b, x, y, pool| b.int_div_rule(false, x, y, pool)),
    (|x, y, a| divided(true, false, x, y, a), |b, x, y, pool| b.int_div_rule(true, x, y, pool)),
    (|x, y, a| divided(false, true, x, y, a), |b, x, y, pool| b.int_mod_rule(false, x, y, pool)),
    (|x, y, a| divided(true, true, x, y, a), |b, x, y, pool| b.int_mod_rule(true, x, y, pool)),
    (old::int32_lsr, |b, x, y, pool| b.int_lsr_rule(x, y, pool)),
];

/// JavaScript takes a count modulo 32; OCaml's constants do not.
#[test]
fn jm7_jm8_a_count_is_taken_modulo_32() {
    for value in [1, 8, -1, i32::MIN] {
        for by in [-33, -1, 0, 1, 31, 32, 33, 64] {
            let allocator = Allocator::default();
            let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
            let (x, y) = (b.int(value), b.int(by));
            let left = b.int_lsl_rule(x, y, &mut pool);
            assert_eq!(left.row.int(), Option::Some(value << (by & 31)), "{value} << {by}");
            let (x, y) = (b.int(value), b.int(by));
            let right = b.int_lsr_rule(x, y, &mut pool);
            assert_eq!(right.row.int(), Option::Some((value as u32 >> (by & 31)) as i32), "{value} >>> {by}");
        }
    }
}

#[test]
fn jm2_jm9_jm10_values_are_those_of_the_rules_in_use() {
    let mut all = values();
    all.extend([Length(effect().into()), Template("t"), Array(vec![effect()]), Fun(2), seq(effect(), Int(1))]);
    for x in &all {
        one_oracle(x, old::ocaml_typeof_expr, |b, x, pool| b.typeof_rule(x, pool));
        one_oracle(x, old::int_bnot, |b, x, pool| b.int_bnot_rule(x, pool));
        for y in &all {
            two_oracle(x, y, old::compile_int_equality, |b, x, y, pool| b.int_eq_rule(x, y, pool));
            let nullish = |t: &T| matches!(t, Null | Undefined(_));
            if nullish(x) || nullish(y) {
                two_oracle(x, y, |x, y, a| old::compile_nullish_strict_comparison(Comparison::Eq, x, y, a), |b, x, y, pool| b.nullish_eq_rule(false, x, y, pool));
                two_oracle(x, y, |x, y, a| old::compile_nullish_strict_comparison(Comparison::Neq, x, y, a), |b, x, y, pool| b.nullish_eq_rule(true, x, y, pool));
            }
        }
    }
}

/// What is left of a comma, or nothing; a comma that stays is the node it was.
#[test]
fn jm0_what_is_left_of_a_value_is_that_of_the_rule_in_use() {
    let mut counts = [0; 3];
    let mut check = |t: &T| {
        let mut a = JsArena::default();
        PLACE.set(Option::Some(1));
        let value = legacy(t, &mut a);
        PLACE.set(Option::None);
        let wanted = old::remove_pure_subexpression(value, &mut a);
        let allocator = Allocator::default();
        let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
        PLACE.set(Option::Some(1));
        let value = built(t, &mut b, &mut pool);
        PLACE.set(Option::None);
        let (mut before, id) = (references(&mut b, &value), value.expr.node_id());
        let left = b.without_pure_rule(value, &mut pool);
        assert_eq!(wanted.is_none(), left.is_none(), "{t:?}");
        let mut after: Vec<Released> = left.iter().flat_map(|left| references(&mut b, left)).collect();
        after.append(&mut pool.released);
        before.sort_unstable();
        after.sort_unstable();
        assert_eq!(before, after, "{t:?}");
        let (Option::Some(wanted), Option::Some(left)) = (wanted, left) else {
            counts[0] += 1;
            if !has_function(t) {
                let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
                let value = substituted(t, &mut b, &mut pool);
                assert!(b.without_pure_rule(value, &mut pool).is_none(), "{t:?}, its leaves put there later");
            }
            return;
        };
        counts[if left.expr.node_id() == id { 1 } else { 2 }] += 1;
        assert_eq!(b.row(&left.expr), left.row, "{t:?}");
        assert_eq!(left.row.has(flag::PURE), expression_has_no_side_effects(&a, wanted), "{t:?}");
        assert_eq!(a.expr_loc(wanted), (left.expr.span() != SPAN).then(|| place_of(left.expr.span().start)), "{t:?}");
        // The builder does not print the place of a comma yet: once more
        // without places, on both sides, since OCaml's `=` on trees reads them.
        let mut a = JsArena::default();
        let value = legacy(t, &mut a);
        let wanted = old::remove_pure_subexpression(value, &mut a).expect("a part that says something");
        let wanted = legacy_text(&a, wanted);
        for later in [false, true] {
            if later && has_function(t) {
                continue;
            }
            let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
            let value = if later { substituted(t, &mut b, &mut pool) } else { built(t, &mut b, &mut pool) };
            let left = b.without_pure_rule(value, &mut pool).expect("a part that says something");
            assert_eq!(text(&mut b, left), wanted, "{t:?}, its leaves put there later: {later}");
        }
    };
    let all = values();
    for x in &all {
        check(x);
        for y in &all {
            check(&seq(x.clone(), y.clone()));
        }
    }
    fn comma(random: &mut Random, depth: u32) -> T {
        if depth == 0 || random.below(5) == 0 {
            return random.of(&[v(1), Str("a"), Int(1), effect(), Null, dot(v(1), "a"), Index(v(1).into(), v(2).into()), Array(vec![effect()])]);
        }
        seq(comma(random, depth - 1), comma(random, depth - 1))
    }
    for seed in 1..=1_500u64 {
        check(&comma(&mut Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15)), 4));
    }
    // A variable says nothing, and `undefined` does: here it comes later.
    for later in [Undefined(false), Null, Bool(true)] {
        check(&Index(v(1).into(), later.clone().into()));
        check(&seq(Array(vec![v(1), later]), v(2)));
    }
    assert!(counts.iter().all(|count| *count > 200), "{counts:?}");
}

#[test]
fn jm11_a_projection_is_that_of_the_rule_in_use() {
    let targets = [
        Array(vec![v(1), Int(2)]),
        Array(vec![]),
        Array(vec![v(1), effect()]),
        Tuple(vec![v(1), Str("a")]),
        Constant(vec![Int(1), Int(2)]),
        Tuple(vec![effect(), v(1)]),
        Record(vec![v(1), Undefined(false), v(2)]),
        Record(vec![Undefined(true), Undefined(false)]),
        Record(vec![effect(), v(1)]),
        // `{f0, f2}` of a record of four fields.
        Sparse(vec![(0, v(1)), (2, v(2))], 4),
        Sparse(vec![(2, effect())], 4),
        v(1),
        effect(),
        some(v(1)),
        Str("ab"),
    ];
    let mut projected = 0;
    for t in &targets {
        for index in -1..5i32 {
            let plain_index = |a: &mut JsArena, value: Expr| {
                let index = E::int(index, a);
                a.expr(ExprKind::ArrayIndex(value, index))
            };
            let by_index = oracle(
                std::slice::from_ref(t),
                &|a, e| old::pure_indexed_block_item(a, e[0], FieldRef::at(index)).unwrap_or_else(|| plain_index(a, e[0])),
                &|b, mut e, pool| match b.project_rule(e.pop().unwrap(), FieldRef::at(index), pool) {
                    Ok(value) => value,
                    Err(value) => {
                        let index = b.int(index);
                        b.index(value, index)
                    }
                },
            );
            projected += usize::from(!by_index.contains('['));
            for name in ["f0", "f1", "f2", "f3", "none"] {
                oracle(
                    std::slice::from_ref(t),
                    &|a, e| {
                        old::pure_indexed_block_item(a, e[0], FieldRef::named(index, Option::Some(name))).unwrap_or_else(|| {
                            let name = a.str(name);
                            a.expr(ExprKind::StaticIndex(e[0], name, FieldPos::new(Option::Some(index.max(0)))))
                        })
                    },
                    &|b, mut e, pool| match b.project_rule(e.pop().unwrap(), FieldRef::named(index, Option::Some(name)), pool) {
                        Ok(value) => value,
                        Err(value) => b.dot(value, name, Option::Some(index.max(0) as u32), false),
                    },
                );
            }
        }
    }
    assert!(projected > 10, "{projected}");
}

#[test]
fn jm11_a_variant_gives_its_name_and_payload() {
    for t in [Tuple(vec![Str("a"), v(1)]), Tuple(vec![Str("a"), effect()]), v(1), effect(), Array(vec![v(1), v(2)])] {
        one_oracle(&t, old::poly_var_tag_access, |b, x, pool| b.poly_var_rule(x, false, pool));
        one_oracle(&t, old::poly_var_value_access, |b, x, pool| b.poly_var_rule(x, true, pool));
    }
    // The position of the field is in no text, but two reads are one only when it is.
    for (payload, name) in [(false, "NAME"), (true, "VAL")] {
        let allocator = Allocator::default();
        let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
        let (variant, same) = (b.reference(1, 0), b.reference(1, 0));
        let read = b.poly_var_rule(variant, payload, &mut pool);
        let field = b.dot(same, name, Option::Some(u32::from(payload)), false);
        assert_eq!(read.row, field.row, "{name}");
    }
}

#[test]
fn jm12_a_template_is_that_of_the_rule_in_use() {
    let texts = ["", "a", "`", "${", "\\", "é💚", "\n", "$", "{x}"];
    let operands = [Str(""), Str("a"), Str("`"), Str("$"), Str("{"), Str("\\"), Str("é💚"), Template("t"), Template(""), Template("a\\nb"), v(1), effect(), Int(1), Undefined(true)];
    let mut merged = [0; 2];
    let mut check = |segments: &[&str], values: &[T]| {
        let segments: Vec<TemplateSegment> = segments.iter().map(|text| template_from_semantic(text)).collect();
        let text = oracle(values, &|a, e| old::interpolated_template(segments.clone(), e.to_vec(), a), &|b, e, pool| {
            let mark = b.mark();
            e.into_iter().for_each(|value| b.push(value));
            b.template_rule(&segments, mark, pool)
        });
        merged[usize::from(text.contains("${"))] += 1;
    };
    for x in texts {
        check(&[x], &[]);
        for y in texts {
            for value in &operands {
                check(&[x, y], std::slice::from_ref(value));
            }
        }
    }
    for seed in 1..=1_500u64 {
        let mut random = Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
        let count = random.below(6) as usize;
        let values: Vec<T> = (0..count).map(|_| random.of(&operands)).collect();
        let segments: Vec<&str> = (0..=count).map(|_| random.of(&texts)).collect();
        check(&segments, &values);
    }
    assert!(merged.iter().all(|count| *count > 300), "{merged:?}");
}

/// Steps on `n` nodes that go, on a small stack.
#[test]
fn what_a_rule_takes_away_costs_its_length_on_a_small_stack() {
    std::thread::Builder::new().stack_size(512 << 10).spawn(costs).unwrap().join().unwrap();
}

fn costs() {
    type Cost = (&'static str, u64, for<'a> fn(&mut Builder<'a>, &mut Pool, u32) -> u64);
    /// `v1 op 0 op 0 ...`.
    fn nested<'a>(b: &mut Builder<'a>, op: BinOp, n: u32) -> J<'a> {
        let mut value = b.reference(1, 0);
        for _ in 0..n {
            let zero = b.int(0);
            value = b.bin(op, value, zero);
        }
        value
    }
    let cases: [Cost; 9] = [
        ("a sum made by the rule", 6, |b, pool, n| {
            let (mut value, from) = (b.reference(1, 0), b.steps);
            for at in 0..n {
                let part = b.reference(at % 3, 0);
                value = b.int_add_rule(at % 2 == 0, value, part, pool);
            }
            b.steps - from
        }),
        ("a chain of `&`, `|` and `^` made by the rules", 6, |b, pool, n| {
            let (mut value, from) = (b.reference(1, 0), b.steps);
            for at in 0..n {
                let part = b.int(if at % 4 == 1 { 0 } else { at as i32 });
                value = match at % 3 {
                    0 => b.int_and_rule(value, part, pool),
                    1 => b.int_or_rule(value, part, pool),
                    _ => b.int_xor_rule(value, part, pool),
                };
            }
            b.steps - from
        }),
        ("x >>> 0 >>> 0 | y", 6, |b, pool, n| {
            let (x, y, from) = (nested(b, BinOp::Lsr, n), b.reference(2, 0), b.steps);
            b.int_or_rule(x, y, pool);
            b.steps - from
        }),
        ("(x | 0 | 0) >>> 0", 6, |b, pool, n| {
            let (x, y, from) = (nested(b, BinOp::Bor, n), b.int(0), b.steps);
            b.int_lsr_rule(x, y, pool);
            b.steps - from
        }),
        ("x ^ y >>> 0 >>> 0", 6, |b, pool, n| {
            let (y, x, from) = (nested(b, BinOp::Lsr, n), b.reference(2, 0), b.steps);
            b.int_xor_rule(x, y, pool);
            b.steps - from
        }),
        ("(x | 0 | 0) & y", 6, |b, pool, n| {
            let (x, y, from) = (nested(b, BinOp::Bor, n), b.reference(2, 0), b.steps);
            b.int_and_rule(x, y, pool);
            b.steps - from
        }),
        ("commas, every other part pure", 3, |b, pool, n| {
            let mut value = b.null();
            for at in 0..n {
                let part = if at % 2 == 0 { b.reference(1, 0) } else { b.null() };
                value = b.seq(value, part);
            }
            let from = b.steps;
            assert!(b.without_pure_rule(value, pool).is_some());
            b.steps - from
        }),
        ("the last element of an array", 3, |b, pool, n| {
            let mark = b.mark();
            for at in 0..n {
                let value = b.int(at as i32);
                b.push(value);
            }
            let (array, from) = (b.array(mark, 1), b.steps);
            let Ok(value) = b.project_rule(array, FieldRef::at(n as i32 - 1), pool) else { panic!("an element") };
            assert_eq!(value.row.int(), Option::Some(n as i32 - 1));
            b.steps - from
        }),
        ("a template, every other value a literal", 3, |b, pool, n| {
            let mark = b.mark();
            for at in 0..n {
                let value = if at % 2 == 0 { b.reference(1, 0) } else { built(&Str("a"), b, pool) };
                b.push(value);
            }
            let (segments, from) = (vec![template_from_semantic("s"); n as usize + 1], b.steps);
            let value = b.template_rule(&segments, mark, pool);
            assert_eq!(b.arity(&value.expr), n as usize / 2);
            b.steps - from
        }),
    ];
    for (name, per_part, run) in cases {
        let [small, large] = [1_000, 10_000].map(|n| {
            let allocator = Allocator::default();
            run(&mut Builder::new(&allocator), &mut Pool::default(), n)
        });
        eprintln!("COST {name}: {small} and {large}");
        assert!(large <= per_part * 10_000 + 100, "{name}: {small} and {large}");
    }
}
