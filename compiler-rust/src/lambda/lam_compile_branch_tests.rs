//! The one rule for the branches of a switch
//! (`LambdaCompiler::compile_switch_branch_output`).
use super::*;
use crate::ident::IdentFlags;
use crate::lambda::LamLoc;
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

#[test]
fn only_a_sequence_of_expressions_is_joined() {
    let mut compiler = LambdaCompiler::new();
    let mut a = LamArena::new();
    let joined = sequence(&mut a, 3, true);
    assert_eq!(compiler.compile_effect_branch_output(&mut a, joined).block.len(), 1);
    let one = call(&mut a, LamLoc::NONE);
    assert_eq!(expression_sequence_len(&a, one), None);
    // A conditional is a value when its branches are (lam_compile.ml:1645-1657);
    // a switch is a statement, and so is a conditional that holds one.
    let test = a.var(Ident::new("c", 2, IdentFlags::NONE));
    let (then_, else_) = (call(&mut a, LamLoc::NONE), call(&mut a, LamLoc::NONE));
    let conditional = a.if_raw(test, then_, else_);
    let value = a.seq_raw(one, conditional);
    assert_eq!(expression_sequence_len(&a, value), Some(5));
    assert_eq!(compiler.compile_effect_branch_output(&mut a, value).block.len(), 1);
    let switch = a.string_switch(test, &[("a", then_)], Some(else_));
    let nested = a.if_raw(test, then_, switch);
    for statement in [switch, nested] {
        let split = a.seq_raw(one, statement);
        assert_eq!(expression_sequence_len(&a, split), None);
        assert_eq!(compiler.compile_effect_branch_output(&mut a, split).block.len(), 2);
    }
}

#[test]
fn a_sequence_is_read_once_per_node_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(128 * 1024)
        .spawn(|| {
            for n in [1_000, 10_000] {
                for right in [false, true] {
                    let mut a = LamArena::new();
                    let root = sequence(&mut a, n, right);
                    assert_eq!(expression_sequence_len(&a, root), Some(2 * n - 1));
                }
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn the_location_search_does_not_recurse() {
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
                assert_eq!(compiler.source_loc_of_lam(&a, root), Some(loc));
            }
        })
        .unwrap()
        .join()
        .unwrap();
}
