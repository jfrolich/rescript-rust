//! The rules on statements (THREE_TREES 11.4, "T6i: the rules on statements"),
//! in the oracle form of the header of `rules_e_tests.rs`: `js_ir::build::stmt`
//! is the rule in use. The statements stand in a labelled loop in a function,
//! where each of them may.
use super::super::super::builder::List;
use super::super::super::builder_program::Case;
use super::super::super::builder_shape::Scalar;
use super::super::super::rules_s::IfHead;
use super::*;
use crate::js_ir::arena::{Clause, JsDepsProgram, JsProgram, Stmt, StmtKind, StringClauseInfo};
use crate::js_ir::build::stmt as St;
use crate::js_ir::op::UsedStats;
use crate::lambda::SwitchCaseTag;
use crate::lambda::lam_coercion::push_effect_expression;
use crate::lambda::lam_compat::LetKind;

/// A statement, described once.
#[derive(Clone, Debug)]
enum Q {
    Exp(T),
    Return(T),
    Throw(T),
    /// With the label of the loop around it, or without.
    Break(bool),
    Continue,
    Debugger,
    Declare(u32, T),
    Block(Vec<Q>),
    /// As given.
    RawIf(T, Vec<Q>, Vec<Q>),
    /// What J-S3 makes of it.
    If(T, Vec<Q>, Vec<Q>),
    /// J-S1.
    Effect(T),
    /// J-S4, on the integers or the strings; the keys, their statements and
    /// whether a `break` ends them; the default.
    Ints(T, Vec<(i32, Vec<Q>, bool)>, Option<Vec<Q>>),
    Strings(T, Vec<(&'static str, Vec<Q>, bool)>, Option<Vec<Q>>),
}

fn old_list(list: &[Q], a: &mut JsArena) -> Vec<Stmt> {
    list.iter().map(|q| old(q, a)).collect()
}

fn old(q: &Q, a: &mut JsArena) -> Stmt {
    let clause = |body: &[Q], should_break: bool, a: &mut JsArena| {
        let body = old_list(body, a);
        Clause { body: a.stmt_list(&body), should_break, comment: Option::None, source_loc: Option::None }
    };
    let kind = match q {
        Q::Exp(t) => StmtKind::Exp(legacy(t, a)),
        Q::Return(t) => StmtKind::Return(legacy(t, a)),
        Q::Throw(t) => StmtKind::Throw(legacy(t, a)),
        Q::Break(label) => StmtKind::Break(label.then(|| a.str("l"))),
        Q::Continue => StmtKind::Continue(Option::None),
        Q::Debugger => StmtKind::Debugger,
        Q::Declare(variable, t) => {
            let value = legacy(t, a);
            return St::define(ident(*variable), Option::Some(value), LetKind::Strict, a);
        }
        Q::Block(list) => {
            let list = old_list(list, a);
            StmtKind::Block(a.stmt_list(&list))
        }
        Q::RawIf(test, yes, no) => {
            let (test, yes, no) = (legacy(test, a), old_list(yes, a), old_list(no, a));
            return St::raw_if(test, &yes, &no, a);
        }
        Q::If(test, yes, no) => {
            let (test, yes, no) = (legacy(test, a), old_list(yes, a), old_list(no, a));
            return St::if_(test, &yes, &no, a);
        }
        Q::Effect(t) => {
            let value = legacy(t, a);
            return St::exp(value, a);
        }
        Q::Ints(t, clauses, default) => {
            let value = legacy(t, a);
            let clauses = clauses.iter().map(|(key, body, breaks)| (*key, clause(body, *breaks, a))).collect();
            let default = default.as_ref().map(|body| clause(body, false, a).body);
            return St::int_switch(value, clauses, default, a);
        }
        Q::Strings(t, clauses, default) => {
            let value = legacy(t, a);
            let clauses = clauses
                .iter()
                .map(|(key, body, breaks)| StringClauseInfo {
                    tag_type: SwitchCaseTag::String((*key).into()),
                    clause: clause(body, *breaks, a),
                })
                .collect();
            let default = default.as_ref().map(|body| clause(body, false, a).body);
            return St::string_switch(value, clauses, default, a);
        }
    };
    a.stmt(kind)
}

/// Whether a rule makes it or a statement below it.
fn has_rule(q: &Q) -> bool {
    match q {
        Q::Block(list) => list.iter().any(has_rule),
        Q::RawIf(_, yes, no) => yes.iter().chain(no).any(has_rule),
        Q::If(..) | Q::Effect(_) | Q::Ints(..) | Q::Strings(..) => true,
        _ => false,
    }
}

/// `q`, which holds no statement, with its leaves taken out
/// ([`without_leaves`]).
fn shell(q: &Q, leaves: &mut Vec<T>) -> Q {
    let mut value = |t: &T| if has_function(t) { t.clone() } else { without_leaves(t, leaves) };
    match q {
        Q::Exp(t) => Q::Exp(value(t)),
        Q::Return(t) => Q::Return(value(t)),
        Q::Throw(t) => Q::Throw(value(t)),
        // An `undefined` that is put in a declaration later is printed.
        Q::Declare(_, Undefined(_)) => q.clone(),
        Q::Declare(variable, t) => Q::Declare(*variable, value(t)),
        _ => q.clone(),
    }
}

/// The builder's side; `later`: a substitution puts the leaves there, in the
/// whole of a statement no rule makes (it enters no list of the statement, whose
/// own have had theirs), and in the operands of a rule.
fn new_list<'a>(list: &[Q], b: &mut Builder<'a>, pool: &mut Pool, later: bool) -> List {
    let mark = b.stage_mark();
    for q in list {
        let statement = new(q, b, pool, later);
        b.stage(statement);
    }
    b.list(mark)
}

fn value<'a>(t: &T, b: &mut Builder<'a>, pool: &mut Pool, later: bool) -> J<'a> {
    if later && !has_function(t) { substituted(t, b, pool) } else { built(t, b, pool) }
}

fn new<'a>(q: &Q, b: &mut Builder<'a>, pool: &mut Pool, later: bool) -> S<'a> {
    if later && !has_rule(q) {
        let mut leaves = Vec::new();
        let mut statement = match q {
            Q::Block(_) => return plain(q, b, pool, later),
            Q::RawIf(test, yes, no) => {
                let [yes, no] = [yes, no].map(|list| new_list(list, b, pool, later));
                let test = if has_function(test) { test.clone() } else { without_leaves(test, &mut leaves) };
                let test = built(&test, b, pool);
                b.if_(test, yes, no)
            }
            _ => plain(&shell(q, &mut leaves), b, pool, false),
        };
        for (index, leaf) in leaves.iter().enumerate() {
            let replaced = substitute(b, &mut statement, LATER + index as u32, 1, |b| built(leaf, b, pool));
            assert_eq!(replaced, 1, "{q:?}");
        }
        return statement;
    }
    plain(q, b, pool, later)
}

fn plain<'a>(q: &Q, b: &mut Builder<'a>, pool: &mut Pool, later: bool) -> S<'a> {
    let mut branches = |yes: &[Q], no: &[Q], b: &mut Builder<'a>| [yes, no].map(|list| new_list(list, b, pool, later));
    match q {
        Q::RawIf(test, yes, no) => {
            let [yes, no] = branches(yes, no, b);
            let test = value(test, b, pool, later);
            b.if_(test, yes, no)
        }
        Q::If(test, yes, no) => {
            let [yes, no] = branches(yes, no, b);
            let test = value(test, b, pool, later);
            b.if_rule(test, yes, no, pool)
        }
        Q::Exp(t) => {
            let t = value(t, b, pool, later);
            b.exp(t)
        }
        Q::Return(t) => {
            let t = value(t, b, pool, later);
            b.return_(t)
        }
        Q::Throw(t) => {
            let t = value(t, b, pool, later);
            b.throw(t)
        }
        Q::Declare(variable, t) => {
            let t = value(t, b, pool, later);
            let t = (t.row.kind != Kind::Undefined).then_some(t);
            b.declare(*variable, LetKind::Strict as u8 | (UsedStats::NA as u8) << 2, t)
        }
        Q::Effect(t) => {
            let t = value(t, b, pool, later);
            b.exp_rule(t, pool)
        }
        Q::Break(label) => b.break_(label.then_some(0)),
        Q::Continue => b.continue_(Option::None),
        Q::Debugger => b.debugger(),
        Q::Block(list) => {
            let list = new_list(list, b, pool, later);
            b.block(list)
        }
        Q::Ints(t, clauses, default) => {
            let clauses = clauses.iter().map(|(key, body, breaks)| (Scalar::Int(i64::from(*key)), body.as_slice(), *breaks)).collect();
            switch(t, clauses, default.as_deref(), false, b, pool, later)
        }
        Q::Strings(t, clauses, default) => {
            let clauses = clauses.iter().map(|(key, body, breaks)| (Scalar::String(key), body.as_slice(), *breaks)).collect();
            switch(t, clauses, default.as_deref(), true, b, pool, later)
        }
    }
}

fn switch<'a>(
    t: &T,
    clauses: Vec<(Scalar<'_>, &[Q], bool)>,
    default: Option<&[Q]>,
    string: bool,
    b: &mut Builder<'a>,
    pool: &mut Pool,
    later: bool,
) -> S<'a> {
    let mut cases = Vec::new();
    let mut bodies = Vec::new();
    for (key, body, breaks) in clauses {
        cases.push((Option::Some(key), breaks));
        bodies.push(body);
    }
    if let Option::Some(body) = default {
        cases.push((Option::None, false));
        bodies.push(body);
    }
    let actions: Vec<S<'a>> = bodies
        .into_iter()
        .map(|body| {
            let list = new_list(body, b, pool, later);
            b.block(list)
        })
        .collect();
    let mark = b.stage_mark();
    actions.into_iter().for_each(|action| b.stage(action));
    let actions = b.list(mark);
    let t = value(t, b, pool, later);
    let cases: Vec<Case<'_>> = cases
        .into_iter()
        .map(|(test, breaks)| Case {
            test: test.map(|test| match test {
                Scalar::Int(key) => Scalar::Int(key),
                Scalar::String(key) => Scalar::String(key),
                _ => unreachable!("a key of these tests"),
            }),
            breaks,
        })
        .collect();
    let copies = CaseIter(&cases, 0);
    b.switch_rule(t, copies, actions, 0, string, pool)
}

/// The clauses again and again, as the lowering reads them from its header.
#[derive(Clone)]
struct CaseIter<'s, 't>(&'s [Case<'t>], usize);
impl<'t> Iterator for CaseIter<'_, 't> {
    type Item = Case<'t>;
    fn next(&mut self) -> Option<Case<'t>> {
        let case = self.0.get(self.1)?;
        self.1 += 1;
        let test = case.test.as_ref().map(|test| match test {
            Scalar::Int(key) => Scalar::Int(*key),
            Scalar::String(key) => Scalar::String(key),
            _ => unreachable!("a key of these tests"),
        });
        Option::Some(Case { test, breaks: case.breaks })
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        let left = self.0.len() - self.1;
        (left, Option::Some(left))
    }
}
impl ExactSizeIterator for CaseIter<'_, '_> {}

/// `v9 = () => { l: while (v8()) { list } };`.
fn old_text(list: Vec<Stmt>, mut a: JsArena) -> String {
    let test = legacy(&Call(v(8).into(), vec![]), &mut a);
    let loop_ = St::while_(Option::Some("l"), test, &list, &mut a);
    let (params, body) = (a.ident_list(&[]), a.stmt_list(&[loop_]));
    let id = a.fun_id(FunInfo {
        is_method: false,
        params,
        loop_params: Option::None,
        body,
        return_unit: false,
        async_: false,
        directive: Option::None,
    });
    let (name, function) = (legacy(&v(9), &mut a), a.expr(ExprKind::Fun(id)));
    let value = E::raw_bin(BinOp::Eq, name, function, &mut a);
    let statement = a.stmt(StmtKind::Exp(value));
    let program = JsDepsProgram { program: JsProgram::new_in(vec![statement], vec![], a), modules: vec![], side_effect: Option::None };
    let resolver = crate::js_ir::ModulePathResolver::from_compile_options(
        Option::None,
        Option::None,
        Option::None,
        Option::None,
        Option::None,
        Option::None,
        false,
    );
    let text = crate::js_ir::program_printer::print_deps_program_with_directives_and_options(
        &program,
        Option::Some(&resolver),
        &[],
        false,
        false,
        false,
    );
    let body = text.strip_suffix("/* No side effect */\n").expect("the trailer");
    reformat(body.strip_prefix("'use strict';\n").expect("the directive"), mode()).unwrap()
}

fn new_text<'a>(b: &mut Builder<'a>, pool: &mut Pool, list: List) -> String {
    let test = built(&Call(v(8).into(), vec![]), b, pool);
    let loop_ = b.while_(Option::Some(0), test, list);
    let mark = b.stage_mark();
    b.stage(loop_);
    let (body, header) = (b.list(mark), pool.function(0, Option::None));
    let function = b.function(header, 0..0, 0, Option::None, body);
    text(b, function)
}

/// The variables and functions `given` tells of, sorted.
fn told(given: &[Released]) -> Vec<u32> {
    let mut told: Vec<u32> = given
        .iter()
        .map(|given| match given {
            Released::Var { variable, .. } => *variable,
            Released::Binder(variable) => 1_000 + variable,
            Released::Function(_) => 3_000,
            Released::Import { import, .. } => 4_000 + import,
            Released::Wrapped | Released::Counter(_) => unreachable!("nothing here is one"),
        })
        .collect();
    told.sort_unstable();
    told
}

/// The variables of every operand of `q`, sorted, as a release of each before
/// any rule tells them.
fn all_of<'a>(q: &Q, b: &mut Builder<'a>, pool: &mut Pool) -> Vec<u32> {
    // Each node as it is given, with no rule.
    let list = |list: &[Q], b: &mut Builder<'a>, pool: &mut Pool| list.iter().flat_map(|q| all_of(q, b, pool)).collect::<Vec<_>>();
    let of = |t: &T, b: &mut Builder<'a>, pool: &mut Pool| {
        let (value, mut given) = (built(t, b, pool), Vec::new());
        b.release(value, |one| given.push(one));
        told(&given)
    };
    let mut all = match q {
        Q::Exp(t) | Q::Return(t) | Q::Throw(t) | Q::Effect(t) => of(t, b, pool),
        Q::Declare(variable, t) => [vec![1_000 + variable], of(t, b, pool)].concat(),
        Q::Break(_) | Q::Continue | Q::Debugger => vec![],
        Q::Block(statements) => list(statements, b, pool),
        Q::RawIf(t, yes, no) | Q::If(t, yes, no) => [of(t, b, pool), list(yes, b, pool), list(no, b, pool)].concat(),
        Q::Ints(t, clauses, default) => {
            let bodies = clauses.iter().map(|clause| &clause.1).chain(default).flat_map(|body| list(body, b, pool)).collect();
            [of(t, b, pool), bodies].concat()
        }
        Q::Strings(t, clauses, default) => {
            let bodies = clauses.iter().map(|clause| &clause.1).chain(default).flat_map(|body| list(body, b, pool)).collect();
            [of(t, b, pool), bodies].concat()
        }
    };
    all.sort_unstable();
    all
}

/// The oracle of `rules_e_tests.rs` on statements.
fn check(q: &Q) -> String {
    let mut a = JsArena::default();
    let expected = old(q, &mut a);
    let wanted = old_text(vec![expected], a);
    for later in [false, true] {
        let allocator = Allocator::default();
        let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
        let statement = new(q, &mut b, &mut pool, later);
        assert_eq!(b.statement_row(&statement.stmt), statement.row, "{q:?}: the table row is the handle's");
        assert_eq!((b.operands.len(), b.staged.len()), (0, 0), "{q:?}: the stacks are as they were");
        let mark = b.stage_mark();
        b.stage(statement);
        let list = b.list(mark);
        assert_eq!(new_text(&mut b, &mut pool, list), wanted, "{q:?}, substitution {later}");
        // Again, to drop what is made.
        let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
        let statement = new(q, &mut b, &mut pool, later);
        let mut given = std::mem::take(&mut pool.released);
        b.release_statement(statement, |one| given.push(one));
        let mut all = [all_of(q, &mut b, &mut pool), told(&std::mem::take(&mut pool.copied))].concat();
        all.sort_unstable();
        assert_eq!(told(&given), all, "{q:?}, substitution {later}: what is kept and given back is all");
    }
    wanted
}

fn run(n: u32) -> Q {
    Q::Exp(Call(v(n).into(), vec![]))
}
fn store(n: u32, value: T) -> Q {
    Q::Exp(bin(BinOp::Eq, v(n), value))
}
fn seq(x: T, y: T) -> T {
    Seq(x.into(), y.into())
}

/// `values()`, and the pairs a value for its effect is.
fn effects() -> Vec<T> {
    let mut effects = values();
    let parts = [effect(), v(1), Int(0), Undefined(false), Undefined(true), Str("a"), bin(BinOp::Eq, v(1), Int(1))];
    for x in &parts {
        for y in &parts {
            effects.push(seq(x.clone(), y.clone()));
            effects.push(seq(seq(x.clone(), y.clone()), Undefined(false)));
            effects.push(seq(Int(1), seq(x.clone(), y.clone())));
        }
    }
    effects
}

#[test]
fn js1_the_statement_of_a_value_is_that_of_the_rule_in_use() {
    for t in effects() {
        check(&Q::Effect(t));
    }
}

/// Both the statement and the place of the store of a unit pair.
#[test]
fn jm14_an_effect_is_that_of_the_rule_in_use() {
    let mut none = 0;
    for t in effects() {
        let mut a = JsArena::default();
        PLACE.set(Option::Some(1));
        let value = legacy(&t, &mut a);
        PLACE.set(Option::None);
        let mut block = vec![];
        push_effect_expression(&mut a, &mut block, value);
        let place = match block.as_slice() {
            [statement] => match a.sk(*statement) {
                StmtKind::Exp(value) if matches!(a.ek(value), ExprKind::Bin(BinOp::Eq, ..)) => a.expr_loc(value),
                _ => Option::None,
            },
            _ => Option::None,
        };
        let allocator = Allocator::default();
        let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
        PLACE.set(Option::Some(1));
        let value = built(&t, &mut b, &mut pool);
        PLACE.set(Option::None);
        let statement = b.effect_rule(value, &mut pool);
        assert_eq!(block.is_empty(), statement.is_none(), "{t:?}");
        none += usize::from(block.is_empty());
        if let Option::Some(place) = place {
            let Option::Some(S { stmt: Statement::ExpressionStatement(node), .. }) = &statement else { panic!("{t:?}") };
            assert_eq!(place_of(node.expression.span().start), place, "{t:?}");
        }
        let mark = b.stage_mark();
        statement.into_iter().for_each(|statement| b.stage(statement));
        let list = b.list(mark);
        assert_eq!(new_text(&mut b, &mut pool, list), old_text(block, a), "{t:?}");
    }
    assert!(none > 30, "{none}");
    // The place of the pair goes with the pair, unless the store is compiled for its
    // effect (`effect_value`): then one without a place of its own takes it.
    for (own, for_effect, expected) in [
        (SPAN, false, SPAN),
        (Span::new(3, 4), false, Span::new(3, 4)),
        (SPAN, true, Span::new(7, 8)),
        (Span::new(3, 4), true, Span::new(3, 4)),
    ] {
        let allocator = Allocator::default();
        let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
        let mut store = built(&bin(BinOp::Eq, v(1), Int(1)), &mut b, &mut pool);
        *store.expr.span_mut() = own;
        let unit = b.undefined(false);
        let mut pair = b.seq(store, unit);
        *pair.expr.span_mut() = Span::new(7, 8);
        if for_effect {
            b.effect_value(&mut pair);
        }
        let statement = b.effect_rule(pair, &mut pool).expect("a statement");
        let Statement::ExpressionStatement(node) = &statement.stmt else { panic!("a store") };
        assert_eq!(node.expression.span(), expected, "{own:?} {for_effect}");
    }
}

#[test]
fn js2_js5_a_block_is_that_of_the_rules_in_use() {
    for depth in 0..4 {
        for width in 0..4 {
            let mut list = vec![run(1); width];
            for _ in 0..depth {
                list = vec![Q::Block(list)];
            }
            for unnest in [false, true] {
                let mut a = JsArena::default();
                let old = old_list(&list, &mut a);
                let old = if unnest { St::unnest_block(old, &a) } else { vec![St::block(&old, &mut a)] };
                let count = old.len();
                let allocator = Allocator::default();
                let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
                let given = new_list(&list, &mut b, &mut pool, false);
                let given = if unnest {
                    b.unnest_rule(given)
                } else {
                    let statement = b.block_rule(given);
                    let mark = b.stage_mark();
                    b.stage(statement);
                    b.list(mark)
                };
                assert_eq!(given.len(), count, "{list:?}");
                assert_eq!(new_text(&mut b, &mut pool, given), old_text(old, a), "{list:?}");
            }
        }
    }
}

/// One branch of every form J-S3 tells apart, and the near misses.
fn branches() -> Vec<Vec<Q>> {
    vec![
        vec![],
        vec![Q::Block(vec![])],
        vec![run(1)],
        vec![run(2)],
        vec![run(1), run(2)],
        vec![Q::Block(vec![]), run(1), Q::Block(vec![])],
        vec![Q::Block(vec![run(1)])],
        vec![Q::Block(vec![run(1), run(2)])],
        vec![Q::Return(Int(1))],
        vec![Q::Return(v(2))],
        vec![run(1), Q::Return(v(2))],
        vec![Q::Block(vec![Q::Return(v(2))])],
        vec![Q::Throw(v(1))],
        vec![Q::Break(false)],
        vec![Q::Break(true)],
        vec![Q::Continue],
        vec![Q::Debugger],
        vec![store(1, Int(1))],
        vec![store(1, v(2))],
        vec![store(2, Int(1))],
        vec![Q::Exp(bin(BinOp::Eq, dot(v(1), "a"), Int(1)))],
        vec![Q::Exp(bin(BinOp::Eq, dot(v(1), "a"), Int(2)))],
        vec![Q::Exp(seq(effect(), run_value(2)))],
        vec![Q::Exp(Fun(1))],
        vec![Q::Declare(30, Int(1)), run(30)],
        vec![Q::Declare(30, Undefined(false)), store(30, v(1))],
    ]
}
fn run_value(n: u32) -> T {
    Call(v(n).into(), vec![])
}

fn tests() -> Vec<T> {
    vec![
        v(3),
        not(v(3)),
        not(not(v(3))),
        not(not(run_value(3))),
        run_value(3),
        Bool(true),
        Bool(false),
        Int(0),
        seq(run_value(3), Undefined(false)),
        bin(BinOp::EqEqEq, v(3), Int(1)),
        bin(BinOp::And, v(3), not(v(4))),
    ]
}

#[test]
fn js3_an_if_is_that_of_the_rule_in_use() {
    for test in tests() {
        for yes in branches() {
            for no in branches() {
                check(&Q::If(test.clone(), yes.clone(), no));
            }
        }
    }
}

/// The `if` in a branch has each branch of the one around it, on either side,
/// and neither; it is built as given and by the rule.
#[test]
fn js3_an_if_in_an_if_joins_it_where_the_rule_in_use_does() {
    let branches = [
        vec![],
        vec![run(1), run(2)],
        vec![run(1), run(3)],
        vec![Q::Block(vec![run(1), run(2)]), run(1)],
        vec![Q::Block(vec![run(1), run(3)]), run(1)],
        vec![Q::Block(vec![run(1), run(2), run(3)]), run(1)],
        vec![run(1), Q::Break(false)],
        vec![run(1), Q::Break(true)],
        // Equal to nothing, itself neither.
        vec![Q::Declare(30, Int(1)), run(30)],
        vec![Q::Exp(append(run_value(1), v(2))), run(1)],
    ];
    let mut joined = 0;
    for test in [v(3), bin(BinOp::EqEqEq, v(3), Int(1))] {
        for inner in [v(4), not(v(3)), bin(BinOp::EqEqEq, v(3), Int(2))] {
            for x in &branches {
                for y in &branches {
                    for z in &branches {
                        let mut check = |nested: Q| {
                            let text = check(&Q::If(test.clone(), vec![nested.clone()], z.clone()));
                            joined += usize::from(text.matches("if (").count() == 1);
                            check(&Q::If(test.clone(), z.clone(), vec![nested]));
                        };
                        check(Q::If(inner.clone(), x.clone(), y.clone()));
                        // The rule in use keeps an `if` apart that no rule
                        // made and whose first branch is empty, where OCaml
                        // joins it (`js_stmt_make.ml:324`): none is given.
                        if !x.is_empty() {
                            check(Q::RawIf(inner.clone(), x.clone(), y.clone()));
                        }
                    }
                }
            }
        }
    }
    assert!(joined > 1_000, "{joined}");
}

#[test]
fn js4_a_switch_on_a_literal_is_its_clause() {
    let bodies = [
        vec![],
        vec![run(1)],
        vec![run(1), run(2)],
        vec![Q::Block(vec![run(1), run(2)])],
        vec![run(1), Q::Break(false)],
        vec![run(1), Q::Break(true)],
        vec![Q::Return(v(1))],
        vec![Q::Declare(30, v(1)), Q::Block(vec![])],
    ];
    for x in &bodies {
        for y in &bodies {
            let ends = |body: &[Q]| matches!(body.last(), Option::Some(Q::Return(_) | Q::Break(_)));
            for t in [Int(0), Int(1), Int(2), v(3), Float("1"), Str("a"), Bool(true)] {
                let clauses = vec![(0, x.clone(), !ends(x)), (1, y.clone(), !ends(y))];
                check(&Q::Ints(t.clone(), clauses.clone(), Option::Some(vec![run(5)])));
                if !matches!(t, Int(2)) {
                    check(&Q::Ints(t, clauses, Option::None));
                }
            }
            for t in [Str("a"), Str("b"), Str("é💚"), Str(""), v(3), Template("a"), Int(0)] {
                let clauses = vec![("a", x.clone(), !ends(x)), ("é💚", y.clone(), !ends(y))];
                check(&Q::Strings(t.clone(), clauses, Option::Some(vec![run(5)])));
            }
        }
    }
}

/// A default that is not last leaves the clause of the literal its place.
#[test]
fn js4_a_default_may_come_first() {
    for (key, called) in [(0, 1), (7, 5)] {
        let allocator = Allocator::default();
        let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
        let bodies = [Q::Block(vec![run(5)]), Q::Block(vec![run(1)])];
        let actions = new_list(&bodies, &mut b, &mut pool, false);
        let cases = [Option::None, Option::Some(0)].into_iter();
        let cases = cases.map(|key| Case { test: key.map(Scalar::Int), breaks: true });
        let value = b.int(key);
        let statement = b.switch_rule(value, cases, actions, 0, false, &mut pool);
        b.release_statement(statement, |_| {});
        assert_eq!(told(&pool.released), [6 - called], "{key}: the other clause is given back");
    }
}

impl Random {
    /// Statements as the lowering builds them, at most `depth` deep; mostly of
    /// a few forms, so that two branches are often equal.
    fn statements(&mut self, depth: u32, most: u32) -> Vec<Q> {
        (0..self.below(most + 1)).map(|_| self.statement(depth)).collect()
    }
    fn condition(&mut self) -> T {
        let x = self.of(&[v(3), v(4), run_value(3), bin(BinOp::EqEqEq, v(3), Int(1)), bin(BinOp::Lt, v(3), v(4)), Bool(true)]);
        match self.below(5) {
            0 => not(x),
            1 => bin(BinOp::And, x, v(4)),
            _ => x,
        }
    }
    fn statement(&mut self, depth: u32) -> Q {
        if depth == 0 || self.below(4) == 0 {
            return match self.below(12) {
                0..=2 => run(1),
                3 => run(2),
                4 => store(5, Int(self.0 as i32 & 1)),
                5 => Q::Return(self.of(&[v(1), Int(1), run_value(1)])),
                6 => Q::Throw(v(1)),
                7 => Q::Break(true),
                8 => Q::Continue,
                9 => Q::Declare(30 + self.below(4), self.of(&[v(1), run_value(1)])),
                10 => Q::Effect(seq(run_value(1), self.of(&[Undefined(false), run_value(2), Int(0)]))),
                _ => Q::Effect(self.of(&[Undefined(false), Int(1), effect()])),
            };
        }
        match self.below(10) {
            0 => Q::Block(self.statements(depth - 1, 2)),
            1 => {
                let clauses = (0..2).map(|key| (key, self.statements(depth - 1, 2), true)).collect();
                Q::Ints(self.of(&[v(3), Int(0), Int(1), Int(7)]), clauses, Option::Some(self.statements(depth - 1, 1)))
            }
            2 => {
                let clauses = ["a", "b"].map(|key| (key, self.statements(depth - 1, 2), true)).to_vec();
                Q::Strings(self.of(&[v(3), Str("a"), Str("c")]), clauses, Option::Some(self.statements(depth - 1, 1)))
            }
            n => {
                let (yes, no) = (self.statements(depth - 1, 2), self.statements(depth - 1, 2));
                match n {
                    // One side has the other in it.
                    3 | 4 => {
                        let inner = Q::If(self.condition(), yes.clone(), no.clone());
                        let other = if n == 3 { yes } else { no };
                        if self.below(2) == 0 {
                            Q::If(self.condition(), vec![inner], other)
                        } else {
                            Q::If(self.condition(), other, vec![inner])
                        }
                    }
                    5 => Q::If(self.condition(), yes, vec![]),
                    _ => Q::If(self.condition(), yes, no),
                }
            }
        }
    }
}

#[test]
fn generated_statements_agree_with_the_rules_in_use() {
    fn raw(q: &Q) -> Q {
        let list = |list: &[Q]| list.iter().map(raw).collect::<Vec<_>>();
        match q {
            Q::If(t, yes, no) => Q::RawIf(t.clone(), list(yes), list(no)),
            Q::Block(statements) => Q::Block(list(statements)),
            _ => q.clone(),
        }
    }
    let mut decided = 0;
    for seed in 1..=4_000u64 {
        let q = Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15)).statement(4);
        let mut a = JsArena::default();
        let given = old(&raw(&q), &mut a);
        decided += usize::from(check(&q) != old_text(vec![given], a));
    }
    assert!(decided > 1_000, "{decided}");
}

/// Before the seal the node of a block holds no statement: its list is
/// elsewhere (`Builder::nested`). No rule takes such a block for an empty one.
/// Each test gives one rule a block of two calls, a block with that block in it
/// and an empty one, and finds both calls or none.
mod a_block_that_is_not_sealed_is_no_empty_one {
    use super::*;

    /// How many calls `rule` leaves of each block, and of the other operands.
    fn calls(rule: impl for<'a> Fn(&mut Builder<'a>, &mut Pool, List) -> List) -> [usize; 3] {
        let full = Q::Block(vec![run(1), run(2)]);
        [full.clone(), Q::Block(vec![full]), Q::Block(vec![])].map(|block| {
            let allocator = Allocator::default();
            let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
            let list = new_list(&[block], &mut b, &mut pool, false);
            let node = &b.statement_at(list, 0).stmt;
            assert!(matches!(node, Statement::BlockStatement(node) if node.body.is_empty()), "the node holds none");
            let list = rule(&mut b, &mut pool, list);
            let text = new_text(&mut b, &mut pool, list);
            text.matches("v1()").count() + text.matches("v2()").count()
        })
    }
    fn one<'a>(b: &mut Builder<'a>, statement: S<'a>) -> List {
        let mark = b.stage_mark();
        b.stage(statement);
        b.list(mark)
    }

    #[test]
    fn js2_a_block() {
        let found = calls(|b, _, list| {
            let statement = b.block_rule(list);
            one(b, statement)
        });
        assert_eq!(found, [2, 2, 0]);
    }

    #[test]
    fn js5_a_list_that_is_unnested() {
        assert_eq!(calls(|b, _, list| b.unnest_rule(list)), [2, 2, 0]);
    }

    #[test]
    fn js3_a_branch() {
        for (first, other) in [(true, vec![]), (false, vec![]), (true, vec![run(3)]), (false, vec![run(3), run(4)])] {
            let found = calls(|b, pool, list| {
                let (test, other) = (b.reference(5, 0), new_list(&other, b, pool, false));
                let (yes, no) = if first { (list, other) } else { (other, list) };
                let statement = b.if_rule(test, yes, no, pool);
                one(b, statement)
            });
            assert_eq!(found, [2, 2, 0], "{first} {other:?}");
        }
    }

    /// The branches of an inner `if` are compared by their lists: a block that is
    /// full is not equal to an empty one, nor to another.
    #[test]
    fn js3_a_branch_that_is_compared() {
        let found = calls(|b, pool, list| {
            let (inner, outer) = (b.reference(5, 0), b.reference(6, 0));
            // A second statement, so that `J-S3` keeps the block.
            let mark = b.stage_mark();
            let block = b.take(list, 0);
            b.stage(block);
            let call = new(&run(3), b, pool, false);
            b.stage(call);
            let (yes, no) = (b.list(mark), new_list(&[run(4), run(4)], b, pool, false));
            let nested = b.if_rule(inner, yes, no, pool);
            let (nested, other) = (one(b, nested), new_list(&[Q::Block(vec![run(7)]), run(3)], b, pool, false));
            let statement = b.if_rule(outer, nested, other, pool);
            one(b, statement)
        });
        assert_eq!(found, [2, 2, 0]);
    }

    #[test]
    fn js4_the_clause_of_a_literal() {
        let found = calls(|b, pool, list| {
            let clause = b.block(list);
            let (value, clauses) = (b.int(0), one(b, clause));
            let cases = [Option::Some(0)].into_iter().map(|key| Case { test: key.map(Scalar::Int), breaks: true });
            let statement = b.switch_rule(value, cases, clauses, 0, false, pool);
            one(b, statement)
        });
        assert_eq!(found, [2, 2, 0]);
    }

    /// J-S1 and J-M14 read a value and no block; what is behind one stays.
    #[test]
    fn js1_jm14_a_block_behind_an_effect() {
        for has_effect in [false, true] {
            let found = calls(|b, pool, list| {
                let value = built(&if has_effect { effect() } else { Int(1) }, b, pool);
                let first = b.exp_rule(value, pool);
                let value = built(&if has_effect { effect() } else { Int(1) }, b, pool);
                let second = b.effect_rule(value, pool);
                assert_eq!(second.is_some(), has_effect);
                let mark = b.stage_mark();
                b.stage(first);
                second.into_iter().for_each(|second| b.stage(second));
                let block = b.take(list, 0);
                b.stage(block);
                b.list(mark)
            });
            assert_eq!(found, [2, 2, 0]);
        }
    }
}

/// The branch behind a guard is not moved, nor read but for its empty blocks.
#[test]
fn a_guard_leaves_the_other_branch_where_it_is() {
    let [small, large] = [1_000, 10_000].map(|n| {
        let allocator = Allocator::default();
        let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
        let yes = new_list(&[Q::Return(Int(1))], &mut b, &mut pool, false);
        let no = new_list(&vec![run(1); n], &mut b, &mut pool, false);
        let (test, from) = (b.reference(3, 0), b.steps);
        let Ok(IfHead { statement: Option::Some(guard), tail }) = b.if_head_of_lists(test, yes, no, &mut pool) else { panic!("a guard") };
        assert_eq!((guard.row.kind, tail), (Kind::If, no));
        b.steps - from
    });
    // One step a statement: it is looked at for an empty block.
    assert_eq!(large - small, 9_000);
    assert!(small < 1_010, "{small}");
}

/// The purity of a value into which a substitution puts an operand is out of
/// date. It is written again before J-S3 and J-M14 read it
/// ([`Builder::substitute_parameters`], what becomes pure): else they drop an effect, or keep a value that has none.
#[test]
fn a_purity_is_written_again_before_an_effect_is_dropped() {
    // The operation, what comes later, and whether it is pure then.
    for (op, later, pure) in [(BinOp::Plus, effect(), false), (BinOp::Div, Int(2), true)] {
        for is_test in [false, true] {
            let allocator = Allocator::default();
            let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
            let value = built(&bin(op, v(1), v(LATER)), &mut b, &mut pool);
            assert_ne!(value.row.has(flag::PURE), pure, "out of date after the substitution");
            let mut statement = b.exp(value);
            assert_eq!(substitute(&mut b, &mut statement, LATER, 1, |b| built(&later, b, &mut pool)), 1);
            let mut value = b.take_value(statement);
            if pure {
                assert!(value.row.has(flag::PURE), "the substitution wrote it");
            } else {
                // The lowering puts no impure value there: written by hand.
                let Expression::BinaryExpression(node) = &value.expr else { panic!("an operation") };
                value.row = Builder::bin_row(op, b.row(&node.left), b.row(&node.right));
                b.rows[value.expr.node_id().index()] = value.row;
            }
            let left = if is_test {
                let statement = b.if_rule(value, List::EMPTY, List::EMPTY, &mut pool);
                statement.row.kind == Kind::Exp
            } else {
                b.effect_rule(value, &mut pool).is_some()
            };
            assert_eq!(left, !pure, "{op:?} {later:?}");
        }
    }
}

/// `n` ifs that join around 1,000 statements read those once: the steps grow
/// with `n` and not with `n` times 1,000. On either side, with and without an
/// `else` that is compared, and with a guard at the innermost.
#[test]
fn ifs_that_join_around_a_long_branch_read_it_once() {
    const LONG: usize = 1_000;
    let long = |guard: bool| {
        let mut list = vec![run(1); LONG];
        list.extend(guard.then_some(Q::Return(Int(1))));
        list
    };
    let forms: [(&str, Vec<Q>, Vec<Q>, bool); 5] = [
        ("no else", long(false), vec![], true),
        ("an else", long(false), vec![run(6), run(7)], true),
        ("a guard", long(true), vec![], true),
        ("to the right", vec![run(6), run(7)], long(false), false),
        ("a test turned", vec![], long(false), true),
    ];
    for (name, yes, no, left) in forms {
        let steps = [10, 100, 1_000].map(|n: u32| {
            let allocator = Allocator::default();
            let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
            // What each level has of its own: the short branch, or none.
            let own = [&yes, &no].into_iter().find(|list| list.len() < 3).expect("a short branch");
            let (test, [then, otherwise]) = (b.reference(3, 0), [&yes, &no].map(|list| new_list(list, &mut b, &mut pool, false)));
            let from = b.steps;
            let mut statement = b.if_rule(test, then, otherwise, &mut pool);
            for at in 0..n {
                let own = new_list(own, &mut b, &mut pool, false);
                let mark = b.stage_mark();
                b.stage(statement);
                let (inner, test) = (b.list(mark), b.reference(4 + at % 20, 0));
                let (then, otherwise) = if left { (inner, own) } else { (own, inner) };
                statement = b.if_rule(test, then, otherwise, &mut pool);
            }
            let steps = b.steps - from;
            assert_eq!(statement.row.kind, Kind::If, "{name}");
            // One `if` is left, with the long branch in it.
            let lists = [0, 1].map(|index| b.take_body(&mut statement, index).len());
            assert!(lists.iter().any(|len| *len >= LONG), "{name}: {lists:?}");
            steps
        });
        eprintln!("JOIN {name}: {steps:?}");
        assert!(steps[0] < 10 * 280 + 6 * LONG as u64, "{name}: {steps:?}");
        assert!(steps[2] < 1_000 * 280 + 6 * LONG as u64, "{name}: {steps:?}");
    }
}

/// Steps of each rule on `n` parts, linear but where it says so; on a small
/// stack.
#[test]
fn statements_cost_their_length_on_a_small_stack() {
    std::thread::Builder::new().stack_size(512 << 10).spawn(costs).unwrap().join().unwrap();
}

fn costs() {
    type Cost = (&'static str, u64, for<'a> fn(&mut Builder<'a>, &mut Pool, u32) -> u64);
    fn called<'a>(b: &mut Builder<'a>, n: u32) -> J<'a> {
        let (callee, mark) = (b.reference(n, 0), b.mark());
        b.call(callee, mark, 0, false)
    }
    fn listed<'a>(b: &mut Builder<'a>, statement: S<'a>) -> List {
        let mark = b.stage_mark();
        b.stage(statement);
        b.list(mark)
    }
    fn two<'a>(b: &mut Builder<'a>) -> List {
        let mark = b.stage_mark();
        for n in [1, 2] {
            let value = called(b, n);
            let statement = b.exp(value);
            b.stage(statement);
        }
        b.list(mark)
    }
    let cases: [Cost; 7] = [
        ("commas that say nothing", 8, |b, pool, n| {
            let mut value = called(b, 1);
            for _ in 0..n {
                let last = b.undefined(false);
                value = b.seq(value, last);
            }
            let from = b.steps;
            b.exp_rule(value, pool);
            b.steps - from
        }),
        ("blocks in blocks", 2, |b, _, n| {
            let mut list = two(b);
            for _ in 0..n {
                let block = b.block(list);
                list = listed(b, block);
            }
            let from = b.steps;
            assert_eq!(b.block_rule(list).row.kind, Kind::Block);
            b.steps - from
        }),
        ("blocks in blocks, unnested", 3, |b, _, n| {
            let mut list = two(b);
            for _ in 0..n {
                let block = b.block(list);
                list = listed(b, block);
            }
            let from = b.steps;
            assert_eq!(b.unnest_rule(list).len(), 2);
            b.steps - from
        }),
        ("negations", 2, |b, pool, n| {
            let mut test = b.reference(3, 0);
            for _ in 0..n {
                test = b.not(test);
            }
            let (yes, value) = (two(b), called(b, 5));
            let no = b.exp(value);
            let (no, from) = (listed(b, no), b.steps);
            b.if_rule(test, yes, no, pool);
            b.steps - from
        }),
        ("clauses", 8, |b, pool, n| {
            let mark = b.stage_mark();
            for _ in 0..n {
                let value = called(b, 1);
                let statement = b.exp(value);
                let list = listed(b, statement);
                let block = b.block(list);
                b.stage(block);
            }
            let (actions, value, from) = (b.list(mark), b.int(n as i32 - 1), b.steps);
            let cases = (0..n as usize).map(|key| Case { test: Option::Some(Scalar::Int(key as i64)), breaks: true });
            b.switch_rule(value, cases, actions, 0, false, pool);
            b.steps - from
        }),
        // Each joins the one below it, whose branches are compared and moved
        // once more; the rest is J-E9 on the tests, at most 246.
        ("ifs that join, all of them", 262, |b, pool, n| {
            let value = b.reference(3, 0);
            let (yes, no) = (two(b), two_others(b));
            let mut statement = b.if_rule(value, yes, no, pool);
            let from = b.steps;
            for at in 0..n {
                let (test, no) = (b.reference(4 + at % 20, 0), two_others(b));
                let yes = listed(b, statement);
                statement = b.if_rule(test, yes, no, pool);
            }
            b.steps - from
        }),
        ("equal branches", 24, |b, pool, n| {
            fn wide<'a>(b: &mut Builder<'a>, n: u32) -> List {
                let mark = b.stage_mark();
                for _ in 0..n {
                    let value = called(b, 1);
                    let statement = b.exp(value);
                    b.stage(statement);
                }
                b.list(mark)
            }
            let (test, yes, no) = (b.reference(3, 0), two(b), wide(b, n));
            let inner = b.if_(test, yes, no);
            let (yes, no, test, from) = (listed(b, inner), wide(b, n), b.reference(4, 0), b.steps);
            let joined = b.if_rule(test, yes, no, pool);
            assert_eq!(joined.row.kind, Kind::If);
            b.steps - from
        }),
    ];
    fn two_others<'a>(b: &mut Builder<'a>) -> List {
        let mark = b.stage_mark();
        for n in [6, 7] {
            let value = called(b, n);
            let statement = b.exp(value);
            b.stage(statement);
        }
        b.list(mark)
    }
    for (name, per_part, run) in cases {
        let [small, large] = [1_000, 10_000].map(|n| {
            let allocator = Allocator::default();
            run(&mut Builder::new(&allocator), &mut Pool::default(), n)
        });
        eprintln!("COST {name}: {small} and {large}");
        assert!(large <= per_part * 10_000 + 1_000, "{name}: {small} and {large}");
    }
}
