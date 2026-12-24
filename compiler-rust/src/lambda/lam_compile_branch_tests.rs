//! The one rule for the branches of a switch
//! (`LambdaCompiler::compile_switch_branch_output`).
use super::super::js_exp_make::PURITY_STEPS;
use super::*;
use super::super::lam_compile::first_location;
use crate::ident::IdentFlags;
use crate::lambda::LamLoc;
use crate::lambda::lam_constant::Constant;
use crate::lambda::lam_primitive::Primitive;

/// `Primitive_module.init()` at `loc`.
fn call(a: &mut LamArena, loc: LamLoc) -> Lam {
    a.prim_raw(Primitive::PinitMod, &[], loc)
}

/// A sequence of `n` calls, nested to the right or to the left.
fn sequence(a: &mut LamArena, n: usize, right: bool) -> Lam {
    let mut root = call(a, LamLoc::NONE);
    for _ in 1..n {
        let part = call(a, LamLoc::NONE);
        root = if right { a.seq_raw(part, root) } else { a.seq_raw(root, part) };
    }
    root
}

/// The compiler with source maps on, and the location of `call`.
fn mapped() -> (LambdaCompiler, LamLoc) {
    let mut locations = crate::lambda::LamLocTable::located(Default::default());
    let loc = locations.intern(crate::location::Location::new(Default::default(), 1, 8));
    let mut compiler = LambdaCompiler::new();
    compiler.set_source_map_enabled(true);
    compiler.set_lam_locs(locations);
    (compiler, loc)
}

#[test]
fn a_branch_locates_its_first_statement_in_every_continuation() {
    let result = Ident::new("result", 1, IdentFlags::NONE);
    for cont in 0..3 {
        let cont = || match cont {
            0 => BranchCont::Assign(&result),
            1 => BranchCont::Return,
            _ => BranchCont::Effect,
        };
        let (mut compiler, loc) = mapped();
        let mut a = LamArena::new();
        let lam = call(&mut a, loc);
        let block = compiler.compile_switch_branch(&mut a, cont(), lam);
        assert_eq!(compiler.j.stmt_loc(block[0]), Some(loc));
        let clause = compiler.compile_switch_clause(&mut a, cont(), lam);
        assert_eq!(clause.source_loc, Some(loc));
        let first = compiler.j.stmts(clause.body)[0];
        assert_eq!(compiler.j.stmt_loc(first), Some(loc));

        // Without source maps: no location, and no node for one.
        compiler.set_source_map_enabled(false);
        let block = compiler.compile_switch_branch(&mut a, cont(), lam);
        assert_eq!(compiler.j.stmt_loc(block[0]), None);
        assert_eq!(compiler.with_block_source_loc(&a, lam, block.clone()), block);
    }
}

#[test]
fn the_break_of_a_value_clause_follows_the_located_assignment() {
    let result = Ident::new("result", 1, IdentFlags::NONE);
    let (mut compiler, loc) = mapped();
    let mut a = LamArena::new();
    let lam = call(&mut a, loc);
    let clause = compiler.compile_switch_value_clause(&mut a, &result, lam);
    let body = compiler.j.block_vec(clause.body);
    let locations: Vec<_> = body.iter().map(|s| compiler.j.stmt_loc(*s)).collect();
    assert_eq!(locations, [Some(loc), None]);
    assert!(!clause.should_break);
}

/// Whether an `if` keeps both of its effect branches.
fn keeps_both(compiler: &mut LambdaCompiler, a: &mut LamArena, then_: Lam, else_: Lam) -> bool {
    let test = a.var(Ident::new("x", 9, IdentFlags::NONE));
    let plain = a.if_raw(test, then_, else_);
    let switch = a.string_switch(test, &[("a", then_)], Some(else_));
    let kept = [plain, switch].map(|lam| {
        let block = compiler.compile_effect_block(a, lam);
        // An `if` of two expressions is a conditional until the flatten pass.
        block.len() == 1
            && match compiler.j.sk(block[0]) {
                StmtKind::If(..) => true,
                StmtKind::Exp(e) => matches!(compiler.j.ek(e), ExprKind::Cond(..)),
                _ => false,
            }
    });
    assert_eq!(kept[0], kept[1], "a plain `if` and the `if` of a switch differ");
    kept[0]
}

/// js_output.ml:127-137: the comma expression of a branch has the nesting of
/// the source, which `Js_analyzer.eq_expression` compares.
#[test]
fn two_branches_are_one_only_with_the_same_nesting() {
    let mut a = LamArena::new();
    let mut compiler = LambdaCompiler::new();
    let mut left = || sequence(&mut a, 3, false);
    let (left, left2) = (left(), left());
    let (right, right2) = (sequence(&mut a, 3, true), sequence(&mut a, 3, true));
    assert!(!keeps_both(&mut compiler, &mut a, left, left2));
    assert!(!keeps_both(&mut compiler, &mut a, right, right2));
    assert!(keeps_both(&mut compiler, &mut a, left, right));
}

/// lam_compile.ml:1654: a conditional with two pure branches is the statement
/// `S.if_ e []`, so a branch that ends in one is two statements.
#[test]
fn a_conditional_with_pure_branches_is_a_statement() {
    let mut a = LamArena::new();
    let mut compiler = LambdaCompiler::new();
    let mut branch = |value: bool| {
        let head = call(&mut a, LamLoc::NONE);
        let test = call(&mut a, LamLoc::NONE);
        let mut arm = |i| {
            if value {
                call(&mut a, LamLoc::NONE)
            } else {
                a.const_(Constant::Int { i, comment: None })
            }
        };
        let (then_, else_) = (arm(1), arm(2));
        let conditional = a.if_raw(test, then_, else_);
        let unit = a.const_(Constant::JsUndefined { is_unit: true });
        let ignored = a.seq_raw(conditional, unit);
        a.seq_raw(head, ignored)
    };
    let (pure, pure2, value) = (branch(false), branch(false), branch(true));
    assert!(keeps_both(&mut compiler, &mut a, pure, pure2));
    assert_eq!(compiler.compile_effect_block(&mut a, pure).len(), 2);
    assert_eq!(compiler.compile_effect_block(&mut a, value).len(), 1);
}

/// lam_compile.ml:1701-1716: a conditional in return position is one returned
/// value only when neither branch needs statements, and a conditional with
/// pure arms is a statement, also when its test is pure too.
#[test]
fn a_returned_conditional_is_a_value_only_without_statements() {
    for (statement, pure_test) in [(false, false), (true, false), (true, true)] {
        let mut a = LamArena::new();
        let mut compiler = LambdaCompiler::new();
        let mut branch = || {
            let head = call(&mut a, LamLoc::NONE);
            let mut lam = head;
            if statement {
                let test = if pure_test {
                    a.var(Ident::new("y", 8, IdentFlags::NONE))
                } else {
                    call(&mut a, LamLoc::NONE)
                };
                let one = a.const_(Constant::Int { i: 1, comment: None });
                let two = a.const_(Constant::Int { i: 2, comment: None });
                let conditional = a.if_raw(test, one, two);
                lam = a.seq_raw(head, conditional);
            }
            let last = call(&mut a, LamLoc::NONE);
            a.seq_raw(lam, last)
        };
        let (then_, else_) = (branch(), branch());
        let test = a.var(Ident::new("x", 9, IdentFlags::NONE));
        let lam = a.if_raw(test, then_, else_);
        let block = compiler.compile_return_output(&mut a, lam).block;
        let returned = matches!(compiler.j.sk(block[0]), StmtKind::Return(_));
        assert_eq!(returned, !statement, "statement {statement}, pure test {pure_test}");
    }
}

/// The leading expressions of a branch are one statement in every
/// continuation, so the flatten pass drops its location
/// (js_pass_flatten.ml:36-41).
#[test]
fn leading_expressions_are_one_statement_in_every_continuation() {
    let result = Ident::new("result", 1, IdentFlags::NONE);
    let mut a = LamArena::new();
    let parts: Vec<_> = (0..3).map(|_| call(&mut a, LamLoc::NONE)).collect();
    let heads = a.seq_raw(parts[0], parts[1]);
    let lam = a.seq_raw(heads, parts[2]);
    let (mut compiler, _) = mapped();
    for (cont, statements) in [
        (BranchCont::Assign(&result), 2),
        (BranchCont::Return, 2),
        (BranchCont::Effect, 1),
    ] {
        let block = compiler.compile_switch_branch(&mut a, cont, lam);
        assert_eq!(block.len(), statements);
        let StmtKind::Exp(first) = compiler.j.sk(block[0]) else { panic!("an expression") };
        assert!(matches!(compiler.j.ek(first), ExprKind::Seq(..)));
    }
}

/// The parts of a sequence are one comma expression in every branch and
/// clause, with source maps or without, at one node per joined pair
/// (js_output.ml:127-137). The value of a part is read once and not again
/// with what is joined to it, whichever way the sequence is nested.
#[test]
fn a_sequence_costs_one_comma_per_joined_pair() {
    std::thread::Builder::new()
        .stack_size(256 * 1024 * 1024)
        .spawn(|| {
            for n in [1_000, 10_000] {
                for right in [false, true] {
                    let nodes = |maps: bool, clause: bool| {
                        let mut a = LamArena::new();
                        let root = sequence(&mut a, n, right);
                        let mut compiler = LambdaCompiler::new();
                        compiler.set_source_map_enabled(maps);
                        PURITY_STEPS.set(0);
                        if clause {
                            compiler.compile_switch_clause(&mut a, BranchCont::Effect, root);
                        } else {
                            compiler.compile_switch_branch(&mut a, BranchCont::Effect, root);
                        }
                        assert!(PURITY_STEPS.get() <= 8 * n, "{} nodes read", PURITY_STEPS.get());
                        compiler.j.node_counts().0
                    };
                    let one = nodes(false, true);
                    assert!(one < 9 * n, "{one} expressions for {n} calls");
                    for (maps, clause) in [(false, false), (true, false), (true, true)] {
                        assert_eq!(nodes(maps, clause), one);
                    }
                }
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn a_branch_continuation_is_two_words() {
    assert_eq!(std::mem::size_of::<BranchCont<'_>>(), 16);
}

#[test]
fn the_location_search_reads_each_node_once_on_a_small_stack() {
    let (compiler, loc) = mapped();
    std::thread::Builder::new()
        .stack_size(128 * 1024)
        .spawn(move || {
            for n in [1_000, 10_000] {
                let mut a = LamArena::new();
                let x = a.var(Ident::new("x", 1, IdentFlags::NONE));
                let mut root = call(&mut a, loc);
                for _ in 0..n {
                    root = a.if_raw(x, root, x);
                    root = a.seq_raw(x, root);
                }
                let mut steps = 0;
                assert_eq!(first_location(&a, root, |_| steps += 1), Some(loc));
                assert_eq!(steps, 2 * n + 1);
                assert_eq!(compiler.source_loc_of_lam(&a, root), Some(loc));
            }
        })
        .unwrap()
        .join()
        .unwrap();
}
