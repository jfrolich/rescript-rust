//! JS IR pass: tree shaking.
//!
//! Removes unused top-level bindings. Also includes free variable analysis and
//! side-effect checking for JS IR statements and expressions.

use ahash::AHashSet as HashSet;

use crate::ident::Ident;
use crate::js_ir::arena::{
    Expr, ExprKind, JsArena, JsDepsProgram as DepsProgram, JsProgram as Program, Stmt, StmtKind,
    StmtList,
};
use crate::js_ir::build::expression_has_no_side_effects;
use crate::js_ir::op::UsedStats;
use crate::js_ir::walk::each_child;


pub(crate) fn apply_js_shake_pass(mut deps: DepsProgram) -> DepsProgram {
    shake_program(&mut deps.program);
    deps
}

fn shake_program(program: &mut Program) {
    // OCaml flattens the JS block once, computes the required identifiers over
    // that same list, then folds it to keep live/effectful statements
    // (`compiler/core/js_shake.ml:62-104`).
    let a = &program.arena;
    let block = flatten_toplevel_block(a, &program.block);
    let required = live_idents(a, &block, &program.export_set);

    program.block = block
        .into_iter()
        .filter(|stmt| match a.sk(*stmt) {
            StmtKind::Variable(v) => {
                let decl = a.var(v);
                required.contains(&decl.ident)
                    || decl
                        .value
                        .is_some_and(|expr| !expression_has_no_side_effects(a, expr))
            }
            _ => !js_statement_no_side_effects(a, *stmt),
        })
        .collect();
}

/// `Js_analyzer.rev_toplevel_flatten` (`compiler/core/js_shake.ml:64`):
/// splices nested blocks and drops dead declarations.
fn flatten_toplevel_block(a: &JsArena, block: &[Stmt]) -> Vec<Stmt> {
    let mut flattened = Vec::with_capacity(block.len());
    flatten_toplevel_block_into(a, block, &mut flattened);
    flattened
}

fn flatten_toplevel_block_into(a: &JsArena, block: &[Stmt], flattened: &mut Vec<Stmt>) {
    for stmt in block {
        match a.sk(*stmt) {
            StmtKind::Variable(v) => {
                let decl = a.var(v);
                match decl.ident_info.used_stats {
                    UsedStats::DeadPure => {}
                    UsedStats::DeadNonPure if decl.value.is_none() => {}
                    _ => flattened.push(*stmt),
                }
            }
            StmtKind::Block(inner) => flatten_toplevel_block_into(a, a.stmts(inner), flattened),
            _ => flattened.push(*stmt),
        }
    }
}

/// `live_idents export_set block` (js_shake.ml): the identifiers the
/// toplevel `block` needs: the exports, everything a statement with side
/// effects refers to, and transitively the free variables of the initializers
/// of needed declarations. Each initializer's free variables are computed
/// once, and a worklist follows the dependencies.
fn live_idents(a: &JsArena, block: &[Stmt], export_set: &HashSet<Ident>) -> HashSet<Ident> {
    // Free variables of the initializer of each toplevel declaration.
    let mut deps: ahash::AHashMap<Ident, HashSet<Ident>> = ahash::AHashMap::default();
    let mut live: HashSet<Ident> = HashSet::default();
    let mut worklist: Vec<Ident> = Vec::new();
    let mark = |id: Ident, live: &mut HashSet<Ident>, worklist: &mut Vec<Ident>| {
        if live.insert(id) {
            worklist.push(id);
        }
    };
    for stmt in block {
        match a.sk(*stmt) {
            StmtKind::Variable(v) => {
                let decl = a.var(v);
                if let Some(value) = decl.value {
                    let free = free_variables_of_expression(a, value);
                    deps.entry(decl.ident).or_default().extend(free);
                    if !expression_has_no_side_effects(a, value) {
                        mark(decl.ident, &mut live, &mut worklist);
                    }
                }
            }
            _ => {
                if !js_statement_no_side_effects(a, *stmt) {
                    for id in free_variables_of_statement(a, *stmt) {
                        mark(id, &mut live, &mut worklist);
                    }
                }
            }
        }
    }
    for id in export_set {
        mark(*id, &mut live, &mut worklist);
    }
    while let Some(id) = worklist.pop() {
        if let Some(free) = deps.get(&id) {
            for id in free {
                mark(*id, &mut live, &mut worklist);
            }
        }
    }
    live
}

#[derive(Default)]
struct JsIdentStats {
    used_idents: HashSet<Ident>,
    defined_idents: HashSet<Ident>,
}

impl JsIdentStats {
    fn with_defined<I>(idents: I) -> Self
    where
        I: IntoIterator<Item = Ident>,
    {
        Self {
            used_idents: HashSet::new(),
            defined_idents: idents.into_iter().collect(),
        }
    }

    fn add_used_ident(&mut self, ident: &Ident) {
        if !self.defined_idents.contains(ident) {
            self.used_idents.insert(*ident);
        }
    }

    fn free_variables(mut self) -> HashSet<Ident> {
        self.used_idents
            .retain(|ident| !self.defined_idents.contains(ident));
        self.used_idents
    }
}

fn free_variables_of_statement(a: &JsArena, stmt: Stmt) -> HashSet<Ident> {
    let mut stats = JsIdentStats::default();
    collect_statement_idents(a, stmt, &mut stats);
    stats.free_variables()
}

fn free_variables_of_expression(a: &JsArena, expr: Expr) -> HashSet<Ident> {
    let mut stats = JsIdentStats::default();
    collect_expression_idents(a, expr, &mut stats);
    stats.free_variables()
}

fn free_variables_of_block_with_defined(
    a: &JsArena,
    block: StmtList,
    defined: impl IntoIterator<Item = Ident>,
) -> HashSet<Ident> {
    let mut stats = JsIdentStats::with_defined(defined);
    collect_block_idents(a, block, &mut stats);
    stats.free_variables()
}

fn collect_block_idents(a: &JsArena, block: StmtList, stats: &mut JsIdentStats) {
    for stmt in a.stmts(block) {
        collect_statement_idents(a, *stmt, stats);
    }
}

fn collect_statement_idents(a: &JsArena, stmt: Stmt, stats: &mut JsIdentStats) {
    match a.sk(stmt) {
        StmtKind::Block(block) => collect_block_idents(a, block, stats),
        StmtKind::Variable(v) => {
            let decl = a.var(v);
            stats.defined_idents.insert(decl.ident);
            if let Some(value) = decl.value {
                collect_expression_idents(a, value, stats);
            }
        }
        StmtKind::Exp(e) | StmtKind::Return(e) | StmtKind::Throw(e) => {
            collect_expression_idents(a, e, stats)
        }
        StmtKind::If(cond, then_block, else_block) => {
            collect_expression_idents(a, cond, stats);
            collect_block_idents(a, then_block, stats);
            collect_block_idents(a, else_block, stats);
        }
        StmtKind::While(_, cond, body) => {
            collect_expression_idents(a, cond, stats);
            collect_block_idents(a, body, stats);
        }
        StmtKind::ForRange(info) => {
            let info = a.for_range(info);
            if let Some(init) = info.init {
                collect_expression_idents(a, init, stats);
            }
            collect_expression_idents(a, info.end, stats);
            // The loop uses its variable: a held first value declares it
            // before the loop, and that declaration is live while the loop
            // is (`for_ident` is `ident`, js_record_iter.ml:171-176, which
            // `free_variables` adds to the used identifiers:
            // js_analyzer.ml:59-61).
            stats.add_used_ident(&a.ident(info.ident));
            stats
                .used_idents
                .extend(free_variables_of_block_with_defined(
                    a,
                    info.body,
                    std::iter::once(a.ident(info.ident)),
                ));
        }
        StmtKind::ForOf(info) | StmtKind::ForAwaitOf(info) => {
            let info = a.for_of(info);
            collect_expression_idents(a, info.iterable, stats);
            stats
                .used_idents
                .extend(free_variables_of_block_with_defined(
                    a,
                    info.body,
                    std::iter::once(a.ident(info.ident)),
                ));
        }
        StmtKind::IntSwitch(test, info) => {
            collect_expression_idents(a, test, stats);
            let info = a.int_switch(info);
            for (_, clause) in &info.clauses {
                collect_block_idents(a, clause.body, stats);
            }
            if let Some(default) = info.default {
                collect_block_idents(a, default, stats);
            }
        }
        StmtKind::StringSwitch(test, info) => {
            collect_expression_idents(a, test, stats);
            let info = a.string_switch(info);
            for clause in &info.clauses {
                collect_block_idents(a, clause.clause.body, stats);
            }
            if let Some(default) = info.default {
                collect_block_idents(a, default, stats);
            }
        }
        StmtKind::Try(info) => {
            let info = a.try_info(info);
            collect_block_idents(a, info.body, stats);
            if let Some((catch_ident, catch_block)) = info.catch {
                stats
                    .used_idents
                    .extend(free_variables_of_block_with_defined(
                        a,
                        catch_block,
                        std::iter::once(a.ident(catch_ident)),
                    ));
            }
            if let Some(finally) = info.finally {
                collect_block_idents(a, finally, stats);
            }
        }
        StmtKind::Debugger | StmtKind::Break(_) | StmtKind::Continue(_) => {}
    }
}

fn collect_expression_idents(a: &JsArena, expr: Expr, stats: &mut JsIdentStats) {
    match a.ek(expr) {
        ExprKind::Var(ident) => stats.add_used_ident(&a.ident(ident)),
        ExprKind::Fun(f) => {
            let info = a.fun(f);
            stats
                .used_idents
                .extend(free_variables_of_block_with_defined(
                    a,
                    info.body,
                    a.ident_slice(info.params).iter().copied(),
                ));
        }
        _ => each_child(a, expr, |child| collect_expression_idents(a, child, stats)),
    }
}

fn js_block_no_side_effects(a: &JsArena, block: StmtList) -> bool {
    a.stmts(block)
        .iter()
        .all(|stmt| js_statement_no_side_effects(a, *stmt))
}

fn js_statement_no_side_effects(a: &JsArena, stmt: Stmt) -> bool {
    let expr = |e: Expr| expression_has_no_side_effects(a, e);
    let list = |b: StmtList| js_block_no_side_effects(a, b);
    match a.sk(stmt) {
        StmtKind::Throw(_)
        | StmtKind::Debugger
        | StmtKind::Break(_)
        | StmtKind::Variable(_)
        | StmtKind::Continue(_) => false,
        StmtKind::Exp(e) | StmtKind::Return(e) => expr(e),
        StmtKind::Block(block) => list(block),
        StmtKind::If(cond, then_block, else_block) => {
            expr(cond) && list(then_block) && list(else_block)
        }
        StmtKind::While(_, cond, body) => expr(cond) && list(body),
        StmtKind::ForRange(info) => {
            let info = a.for_range(info);
            info.init.is_none_or(expr) && expr(info.end) && list(info.body)
        }
        // OCaml `js_analyzer.ml` `no_side_effect_obj`: `ForOf` / `ForAwaitOf`
        // raise Not_found, i.e. always considered side-effecting (the iterator
        // protocol can run arbitrary user code).
        StmtKind::ForOf(_) | StmtKind::ForAwaitOf(_) => false,
        StmtKind::IntSwitch(test, info) => {
            let info = a.int_switch(info);
            expr(test)
                && info.clauses.iter().all(|(_, clause)| list(clause.body))
                && info.default.is_none_or(list)
        }
        StmtKind::StringSwitch(test, info) => {
            let info = a.string_switch(info);
            expr(test)
                && info.clauses.iter().all(|clause| list(clause.clause.body))
                && info.default.is_none_or(list)
        }
        StmtKind::Try(info) => {
            let info = a.try_info(info);
            list(info.body)
                && info.catch.is_none_or(|(_, block)| list(block))
                && info.finally.is_none_or(list)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::js_ir::build::{exp as E, stmt as S};
    use crate::lambda::lam_compat::LetKind;

    #[test]
    fn a_range_loop_keeps_its_held_pure_variable() {
        // `free_variables` adds the loop's `for_ident` to the used
        // identifiers (js_analyzer.ml:59-61), so the declaration is live.
        let mut program = held_range_loop(|j| {
            let cell = E::var(Ident::new("cell", 4, crate::ident::IdentFlags::NONE), j);
            E::static_index(cell, "contents", None, j)
        });
        shake_program(&mut program);
        assert_eq!(program.block.len(), 2);
        assert!(matches!(program.arena.sk(program.block[0]), StmtKind::Variable(_)));
    }

    /// `let i = <start>; for (; i <= 3; ++i) { <effect> }`: the loop's first
    /// value held before it, the body not reading `i`.
    fn held_range_loop(start: impl FnOnce(&mut JsArena) -> Expr) -> Program {
        use crate::ident::IdentFlags;
        use crate::js_ir::ForDirection;
        let mut j = JsArena::new();
        let i = Ident::new("i", 1, IdentFlags::NONE);
        let start = start(&mut j);
        let declare = S::define(i, Some(start), LetKind::Variable, &mut j);
        let end = E::int(3, &mut j);
        let g = E::var(Ident::new("g", 2, IdentFlags::NONE), &mut j);
        let call = E::call(g, &[], Default::default(), &mut j);
        let effect = j.stmt(StmtKind::Exp(call));
        let range = S::for_range(None, None, end, i, ForDirection::Upto, &[effect], &mut j);
        Program { arena: j, block: vec![declare, range], exports: vec![], export_set: Default::default() }
    }
}
