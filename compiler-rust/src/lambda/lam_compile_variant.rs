//! Variant and switch compilation.
//!
//! Port of `js_of_lam_variant.ml` + variant/switch compilation logic.
//! Extracted from `lam_compile.rs` for organization.

use super::js_exp_make::ocaml_typeof_expr;
use super::lam_coercion::push_s_if_empty;
use super::lam_compile::{
    BlockOutput, Compiled, LambdaCompiler, OutputFinished, StrSw, Sw, TailLoopState,
    return_case_needs_break,
};
use crate::ident::Ident;
use crate::js_ir::arena::{
    Block, Clause, Expr, ExprKind, JsArena, Stmt, StmtKind, StringClauseInfo, VarDecl,
};
use crate::js_ir::build::{exp as JE, stmt as JS};
use crate::js_ir::op::{IdentInfo, Number};
use crate::js_ir::walk::{Mapper, map_expression_children, map_statement_children};
use crate::js_ir::{BinOp, CallInfo};
use crate::lambda::arena::{Lam, LamArena, SwitchPayload};
use crate::lambda::lam_compat::LetKind;
use crate::lambda::untagged_dispatch::{
    Clause as UntaggedClause, Plan, Test as UntaggedTest, TestId, Tree, TreeId,
};
use crate::lambda::{SwitchCaseTag, SwitchDispatch, SwitchKey};

/// The continuation the branches of one switch are compiled in.
pub(crate) enum BranchCont<'r> {
    Assign(&'r Ident),
    Return,
    TailLoopReturn(&'r mut TailLoopState),
    Effect,
}

/// The variable the branches of a switch assign, with its kind when the
/// switch declares it.
#[derive(Clone, Copy)]
pub(crate) struct Assigned<'r> {
    pub(crate) result: &'r Ident,
    pub(crate) declaration: Option<LetKind>,
}

impl BranchCont<'_> {
    /// The same continuation for one more branch. O(1).
    pub(crate) fn reborrow(&mut self) -> BranchCont<'_> {
        match self {
            Self::Assign(result) => BranchCont::Assign(result),
            Self::Return => BranchCont::Return,
            Self::TailLoopReturn(tail_loop) => BranchCont::TailLoopReturn(tail_loop),
            Self::Effect => BranchCont::Effect,
        }
    }
}

pub(crate) struct UntaggedEmit<'m, 'e> {
    cont: BranchCont<'m>,
    scrut: Expr,
    fallback: Option<Lam>,
    plan: &'e Plan<Lam>,
    fallback_blocks: Vec<(bool, Block)>,
}

/// Copies statements, with another identity, `(old, new)`, for some variables in
/// declarations and references. No node of the copy is one of the original, as
/// JS IR is a tree. Cost: one step and one new node per node, and one step per
/// pair at each variable.
struct OwnVariables(Vec<(Ident, Ident)>);

impl OwnVariables {
    fn own(&self, id: &Ident) -> Option<Ident> {
        self.0.iter().find(|(old, _)| old.same(id)).map(|&(_, new)| new)
    }
}

impl Mapper for OwnVariables {
    fn expression(&mut self, j: &mut JsArena, e: Expr) -> Expr {
        if let ExprKind::Var(id) = j.ek(e) {
            let Some(new) = self.own(&j.ident(id)) else { return j.copy_expr(e) };
            let new = j.ident_id(new);
            return j.rekind_expr(e, ExprKind::Var(new));
        }
        let copy = map_expression_children(self, j, e);
        if copy == e { j.copy_expr(e) } else { copy }
    }

    fn statement(&mut self, j: &mut JsArena, s: Stmt) -> Stmt {
        let copy = map_statement_children(self, j, s);
        let s = if copy == s { j.copy_stmt(s) } else { copy };
        if let StmtKind::Variable(declaration) = j.sk(s)
            && let Some(ident) = self.own(&j.var(declaration).ident)
        {
            let declaration = VarDecl { ident, ..j.var(declaration).clone() };
            let declaration = j.var_id(declaration);
            return j.rekind_stmt(s, StmtKind::Variable(declaration));
        }
        s
    }
}

/// Whether the clause is the default action. O(1).
fn is_fallback(plan: &Plan<Lam>, clause: &UntaggedClause<Lam>) -> bool {
    matches!(clause, UntaggedClause::Body(body) if matches!(plan.tree(*body), Tree::Fallback))
}

fn block_last_is_return_throw_or_continue(j: &JsArena, block: &[Stmt]) -> bool {
    matches!(
        block.last().map(|stmt| j.sk(*stmt)),
        Some(StmtKind::Return(_) | StmtKind::Throw(_) | StmtKind::Continue(_) | StmtKind::Break(_))
    )
}

pub(crate) fn empty_switch_case_clause() -> Clause {
    Clause {
        source_loc: None,
        body: crate::js_ir::arena::StmtList::EMPTY,
        should_break: false,
        comment: None,
    }
}

fn named_payload_switch(
    payload: &SwitchPayload,
    const_keys: &[SwitchKey],
    block_keys: &[SwitchKey],
) -> bool {
    matches!(payload.dispatch, SwitchDispatch::Variant(_))
        && !untagged_switch(
            &payload.dispatch,
            payload.consts_full,
            const_keys.iter(),
            payload.blocks_full,
            block_keys.iter(),
        )
}

/// lambda.ml `untagged_plan`'s precondition: a switch on an untagged
/// variant (one with payload kinds) whose dispatch is not on literals
/// only, with literal constants and untagged payload cases.
fn untagged_switch<'k>(
    dispatch: &SwitchDispatch,
    consts_full: bool,
    mut const_keys: impl ExactSizeIterator<Item = &'k SwitchKey>,
    blocks_full: bool,
    mut block_keys: impl ExactSizeIterator<Item = &'k SwitchKey>,
) -> bool {
    let SwitchDispatch::Variant(facts) = dispatch else {
        return false;
    };
    !facts.block_types.is_empty()
        && ((consts_full && const_keys.len() == 0) || !(blocks_full && block_keys.len() == 0))
        && const_keys.all(|key| {
            matches!(
                key,
                SwitchKey::Constructor(crate::types::VariantConstructorCase::Constant(_))
            )
        })
        && block_keys.all(|key| {
            matches!(
                key,
                SwitchKey::Constructor(crate::types::VariantConstructorCase::Block(
                    crate::types::VariantBlock::Untagged { .. }
                ))
            )
        })
}

/// A switch node decoded for compilation: its keys paired with their
/// actions. Owned, so the arena can be borrowed mutably while cases compile.
pub(crate) struct LamSwitch {
    pub(crate) sw_consts_full: bool,
    pub(crate) sw_consts: Vec<(SwitchKey, Lam)>,
    pub(crate) sw_blocks_full: bool,
    pub(crate) sw_blocks: Vec<(SwitchKey, Lam)>,
    pub(crate) sw_failaction: Option<Lam>,
    pub(crate) sw_dispatch: SwitchDispatch,
}

impl LamSwitch {
    fn is_named(&self) -> bool {
        matches!(self.sw_dispatch, SwitchDispatch::Variant(_))
            && !untagged_switch(
                &self.sw_dispatch,
                self.sw_consts_full,
                self.sw_consts.iter().map(|(key, _)| key),
                self.sw_blocks_full,
                self.sw_blocks.iter().map(|(key, _)| key),
            )
    }
}

impl Sw {
    pub(crate) fn decode(self, a: &LamArena) -> LamSwitch {
        let p = self.payload(a);
        LamSwitch {
            sw_consts_full: p.consts_full,
            sw_consts: self.consts(a),
            sw_blocks_full: p.blocks_full,
            sw_blocks: self.blocks(a),
            sw_failaction: self.fail(a),
            sw_dispatch: p.dispatch.clone(),
        }
    }
}

/// Whether a named-variant switch reuses its scrutinee across const and
/// block dispatch, so it must be bound to a temporary first.
fn named_variant_keys_need_bound_scrutinee<'k>(
    mut consts: impl ExactSizeIterator<Item = &'k SwitchKey>,
    mut blocks: impl ExactSizeIterator<Item = &'k SwitchKey>,
    consts_full: bool,
    blocks_full: bool,
) -> bool {
    // Same as `named_const_cases`/`named_block_cases` being `Some` and
    // non-empty, without building the case vectors.
    let has_const_cases = consts.len() != 0
        && consts.all(|key| {
            matches!(
                key,
                SwitchKey::Constructor(crate::types::VariantConstructorCase::Constant(_))
            )
        });
    let has_block_cases = blocks.len() != 0
        && blocks.all(|key| {
            matches!(
                key,
                SwitchKey::Constructor(crate::types::VariantConstructorCase::Block(_))
            )
        });

    match (has_const_cases, has_block_cases) {
        // OCaml only forces a temp here when the backend needs to reuse the
        // scrutinee across both const and payload dispatch.
        (true, true) => true,
        // OCaml `compiler/core/lam_compile.ml:715-765` only bypasses the
        // const/block dispatch when the corresponding switch side is
        // saturated (`sw_*_full`) and empty. A missing failaction still
        // goes through `is_a_literal_case`, which reuses the scrutinee.
        (true, false) => !blocks_full,
        (false, true) => !consts_full,
        (false, false) => false,
    }
}

pub(crate) fn stable_group_switch_cases<T, F>(
    a: &LamArena,
    filtered: Vec<(T, Lam)>,
    merge_cases: F,
) -> Vec<(T, Lam, bool)>
where
    F: Fn(&T, &T) -> bool,
{
    let mut groups: Vec<Vec<(T, Lam)>> = Vec::new();

    // OCaml's Ext_list.stable_group walks from the tail and inserts each case
    // into the first matching group so equal bodies can be coalesced even when
    // they are separated by a different branch.
    for (tag, lam) in filtered.into_iter().rev() {
        // Groups are built in reverse; `last()` is the group's head.
        let matching = groups.iter_mut().find(|group| {
            group.last().is_some_and(|(head_tag, head_lam)| {
                merge_cases(&tag, head_tag) && a.eq_approx(lam, *head_lam)
            })
        });
        match matching {
            Some(group) => group.push((tag, lam)),
            None => groups.push(vec![(tag, lam)]),
        }
    }

    groups.reverse();

    let mut grouped = Vec::with_capacity(groups.iter().map(Vec::len).sum());
    for group in groups {
        let last_idx = group.len().saturating_sub(1);
        for (idx, (tag, lam)) in group.into_iter().rev().enumerate() {
            grouped.push((tag, lam, idx == last_idx));
        }
    }

    grouped
}

impl LambdaCompiler {
    /// lam_compile_external_call.ml `class_constructor`: the constructor of
    /// a class, read like the value of an external: a global path, such as
    /// `Intl.Locale`, is a global with properties, so that a binding that
    /// shadows the global's name is noticed; an export of a module is
    /// imported as `@module` imports it.
    fn class_constructor(&mut self, name: &crate::types::ClassName) -> Expr {
        let mut scopes: Vec<String> = name.path.split('.').map(str::to_string).collect();
        let last = scopes.pop().expect("a class path has a name");
        let module_name = name.module_.as_ref().map(|bundle| {
            crate::types::external_ffi_types::ExternalModuleName {
                bundle: bundle.clone(),
                module_bind_name: crate::types::external_ffi_types::ModuleBindName::PhintNothing,
                import_attributes: None,
            }
        });
        self.translate_scoped_module_value(module_name.as_ref(), &last, &scopes)
    }

    fn is_instance_of(&mut self, instance: &crate::types::VariantInstance, expr: Expr) -> Expr {
        match instance {
            crate::types::VariantInstance::Array(_) => {
                let array = JE::var(Ident::create_persistent("Array"), &mut self.j);
                let callee = self.static_index(array, "isArray");
                JE::call(callee, &[expr], CallInfo::default(), &mut self.j)
            }
            crate::types::VariantInstance::Class { name, .. } => {
                let class = self.class_constructor(name);
                JE::bin(BinOp::InstanceOf, expr, class, &mut self.j)
            }
        }
    }

    fn is_int_tag(&mut self, literal_tags: &[crate::types::VariantLiteralTag], expr: Expr) -> Expr {
        use crate::types::VariantLiteralTag as L;
        let has_null = literal_tags.iter().any(|tag| matches!(tag, L::Null));
        let has_undefined = literal_tags.iter().any(|tag| matches!(tag, L::Undefined));
        let has_other = literal_tags
            .iter()
            .any(|tag| !matches!(tag, L::Null | L::Undefined));
        let is_null = |j: &mut JsArena| {
            let null = JE::null(j);
            JE::bin(BinOp::EqEqEq, expr, null, j)
        };
        let is_undefined = |j: &mut JsArena| {
            let undef = JE::undefined(false, j);
            JE::bin(BinOp::EqEqEq, expr, undef, j)
        };
        let not_object = |j: &mut JsArena| {
            let (typeof_, object) = (ocaml_typeof_expr(expr, j), JE::string("object", j));
            JE::bin(BinOp::NotEqEq, typeof_, object, j)
        };
        match (has_null, has_undefined, has_other) {
            (true, false, false) => is_null(&mut self.j),
            (true, true, false) => {
                let l = is_null(&mut self.j);
                let r = is_undefined(&mut self.j);
                JE::bin(BinOp::Or, l, r, &mut self.j)
            }
            (false, true, false) => is_undefined(&mut self.j),
            (true, _, true) => {
                let l = is_null(&mut self.j);
                let r = not_object(&mut self.j);
                JE::bin(BinOp::Or, l, r, &mut self.j)
            }
            (false, _, _) => not_object(&mut self.j),
        }
    }

    fn untagged_typeof_expr(
        &mut self,
        scrut: Expr,
        block_type: &crate::types::VariantBlockType,
    ) -> Expr {
        let name = JE::string(block_type.typeof_name().expect("typeof test kind"), &mut self.j);
        let typeof_ = ocaml_typeof_expr(scrut, &mut self.j);
        JE::string_equal(typeof_, name, &mut self.j)
    }

    fn untagged_test_expr(&mut self, plan: &Plan<Lam>, scrut: Expr, test: TestId) -> Expr {
        match plan.test(test) {
            UntaggedTest::Equals(literal) => {
                let value = self.switch_case_expr(&Self::literal_tag_value(literal));
                JE::string_equal(scrut, value, &mut self.j)
            }
            UntaggedTest::Typeof(kind) => self.untagged_typeof_expr(scrut, kind),
            UntaggedTest::Instance(instance) => self.is_instance_of(instance, scrut),
            UntaggedTest::NotNull => {
                let test = self.is_null_expr(scrut);
                JE::not(test, &mut self.j)
            }
            UntaggedTest::Not(test) => {
                let test = self.untagged_test_expr(plan, scrut, *test);
                JE::not(test, &mut self.j)
            }
            UntaggedTest::And(l, r) | UntaggedTest::Or(l, r) => {
                let op = if matches!(plan.test(test), UntaggedTest::And(..)) {
                    BinOp::And
                } else {
                    BinOp::Or
                };
                let l = self.untagged_test_expr(plan, scrut, *l);
                let r = self.untagged_test_expr(plan, scrut, *r);
                JE::bin(op, l, r, &mut self.j)
            }
        }
    }

    /// One `S.if_` statement whatever the continuation, as OCaml's
    /// `compile_untagged_plan` emits it (lam_compile.ml `[S.if_ ...]`). When
    /// `S.if_` turns it into a guard and a sequence, that `Block` stays
    /// wrapped, so an enclosing `S.if_` does not see its trailing `return`
    /// and keeps its `else`.
    fn untagged_if(&mut self, cond: Expr, then_: Block, else_: Block) -> Block {
        vec![JS::if_(cond, &then_, &else_, &mut self.j)]
    }

    fn emit_untagged_tree(
        &mut self,
        a: &mut LamArena,
        emit: &mut UntaggedEmit<'_, '_>,
        tree: TreeId,
    ) -> Block {
        let plan = emit.plan;
        match plan.tree(tree) {
            Tree::Run(lam) => self.compile_switch_branch(a, emit.cont.reborrow(), *lam),
            Tree::Fallback => self.untagged_fallback_block(a, emit),
            Tree::Skip => vec![],
            Tree::If(test, then_, else_) => {
                let then_ = self.emit_untagged_tree(a, emit, *then_);
                let else_ = self.emit_untagged_tree(a, emit, *else_);
                let cond = self.untagged_test_expr(plan, emit.scrut, *test);
                self.untagged_if(cond, then_, else_)
            }
            Tree::Block(inner) => {
                let block = self.emit_untagged_tree(a, emit, *inner);
                vec![JS::block(&block, &mut self.j)]
            }
            Tree::SwitchValue(clauses, default) => self.with_switch_depth(|this| {
                let default = this.emit_untagged_tree(a, emit, *default);
                let shares = plan.value_clauses(*clauses).iter().any(|(_, clause)| is_fallback(plan, clause));
                let default = this.default_beside_fallback(emit, default, shares);
                let default = (!default.is_empty()).then(|| this.j.stmt_list(&default));
                let clauses = plan
                    .value_clauses(*clauses)
                    .iter()
                    .map(|(literal, clause)| StringClauseInfo {
                        tag_type: Self::literal_tag_value(literal),
                        clause: this.emit_untagged_clause(a, emit, clause),
                    })
                    .collect();
                vec![JS::string_switch(emit.scrut, clauses, default, &mut this.j)]
            }),
            Tree::SwitchTypeof(clauses, default)
                if clauses.len() == 1
                    && matches!(plan.typeof_clauses(*clauses)[0].1, UntaggedClause::Body(_)) =>
            {
                let (kind, clause) = &plan.typeof_clauses(*clauses)[0];
                let clause = self.emit_untagged_clause(a, emit, clause);
                let default = self.emit_untagged_tree(a, emit, *default);
                let cond = self.untagged_typeof_expr(emit.scrut, kind);
                self.untagged_if(cond, self.j.block_vec(clause.body), default)
            }
            Tree::SwitchTypeof(clauses, default) => self.with_switch_depth(|this| {
                let default = this.emit_untagged_tree(a, emit, *default);
                let shares = plan.typeof_clauses(*clauses).iter().any(|(_, clause)| is_fallback(plan, clause));
                let default = this.default_beside_fallback(emit, default, shares);
                let clauses = plan
                    .typeof_clauses(*clauses)
                    .iter()
                    .map(|(kind, clause)| StringClauseInfo {
                        tag_type: SwitchCaseTag::String(
                            kind.typeof_name().expect("typeof switch kind").to_string(),
                        ),
                        clause: this.emit_untagged_clause(a, emit, clause),
                    })
                    .collect();
                let expr = ocaml_typeof_expr(emit.scrut, &mut this.j);
                let default = this.j.stmt_list(&default);
                vec![JS::string_switch(expr, clauses, Some(default), &mut this.j)]
            }),
        }
    }

    /// The variables `block` declares in the scope it is printed in: a block
    /// in it has no braces. One step per statement.
    fn declared_in_scope(&self, block: &[Stmt]) -> Vec<Ident> {
        let mut declared = Vec::new();
        let mut work: Vec<Stmt> = block.to_vec();
        while let Some(statement) = work.pop() {
            match self.j.sk(statement) {
                StmtKind::Variable(id) => declared.push(self.j.var(id).ident),
                StmtKind::Block(inner) => work.extend_from_slice(self.j.stmts(inner)),
                _ => {}
            }
        }
        declared
    }

    /// The default of a `switch`, of which another clause is the default
    /// action when `shares`. All clauses are one scope, so a variable that the
    /// action and the default both declare there would be declared twice, and
    /// the module would not load, as OCaml's does not (THREE_TREES 11.4, item
    /// 16). The one of the default becomes a variable of its own, also in a copy
    /// of the action deeper in the default. The rest of the default is a copy
    /// too, since the action is compiled once for all its clauses. Where a later
    /// pass drops or splits the declarations, the text is OCaml's; a function is
    /// not inlined, as OCaml counts the uses of both (`twice`). O(1) unless
    /// `shares`; then one step per statement of the default and of the action,
    /// one per pair of variables they declare, and a copy of the default, which
    /// is printed a second time.
    fn default_beside_fallback(&mut self, emit: &UntaggedEmit<'_, '_>, default: Block, shares: bool) -> Block {
        let Some((_, action)) = emit.fallback_blocks.iter().find(|(in_switch, _)| shares && *in_switch) else {
            return default;
        };
        let of_action = self.declared_in_scope(action);
        let mut own = Vec::new();
        for id in self.declared_in_scope(&default) {
            if of_action.iter().any(|other| other.same(&id)) {
                let new = self.fresh_ident(id.name());
                if self.assignable.contains(&id) {
                    self.assignable.insert(new);
                }
                self.twice.extend([id, new]);
                own.push((id, new));
            }
        }
        OwnVariables(own).block_items(&mut self.j, &default)
    }

    fn emit_untagged_clause(
        &mut self,
        a: &mut LamArena,
        emit: &mut UntaggedEmit<'_, '_>,
        clause: &UntaggedClause<Lam>,
    ) -> Clause {
        let body = match clause {
            UntaggedClause::FallsThrough(lam) => {
                return Clause {
                    source_loc: lam.and_then(|lam| self.source_loc_of_lam(a, lam)),
                    ..empty_switch_case_clause()
                };
            }
            UntaggedClause::Body(body) => emit.plan.tree(*body),
        };
        match body {
            Tree::Run(lam) => self.compile_switch_clause(a, emit.cont.reborrow(), *lam),
            Tree::Fallback => {
                let block = self.untagged_fallback_block(a, emit);
                Clause {
                    should_break: !block_last_is_return_throw_or_continue(&self.j, &block),
                    body: self.j.stmt_list(&block),
                    source_loc: None,
                    comment: None,
                }
            }
            _ => unreachable!("clause body is Run or Fallback"),
        }
    }

    pub(crate) fn compile_switch(&mut self, a: &mut LamArena, scrut: Lam, sw: Sw) -> Compiled {
        // Named dispatch enters the switch context only in its general
        // switch arm, not the small conditional arms (compiler/core/lam_compile.ml:793).
        // An untagged plan enters the switch context only for the bodies of
        // its `switch` statements (lam_compile.ml `compile_untagged_plan`).
        if let Some(plan) = sw.untagged_plan(a) {
            // lam_compile.ml: the `NeedValue` temp is made before the
            // scrutinee is compiled.
            let tmp = self.fresh_tmp_ident();
            let mut prelude = vec![JS::define(tmp, None, LetKind::Strict, &mut self.j)];
            prelude.extend(self.compile_untagged_switch(
                a,
                BranchCont::Assign(&tmp),
                scrut,
                sw,
                &plan,
            ));
            return Compiled {
                prelude,
                expr: JE::var(tmp, &mut self.j),
                finished: OutputFinished::False,
            };
        }
        let switch = &sw.decode(a);
        self.compile_switch_inner(a, scrut, switch)
    }

    fn untagged_fallback_block(
        &mut self,
        a: &mut LamArena,
        emit: &mut UntaggedEmit<'_, '_>,
    ) -> Block {
        let in_switch = self.switch_depth > 0;
        if let Some((_, block)) = emit
            .fallback_blocks
            .iter()
            .find(|(key, _)| *key == in_switch)
        {
            return block.clone();
        }
        let lam = emit
            .fallback
            .expect("a plan reaches the fallback only when the switch has one");
        let block = self.compile_switch_branch(a, emit.cont.reborrow(), lam);
        emit.fallback_blocks.push((in_switch, block.clone()));
        block
    }

    /// `output_block_with_source_loc` (lam_compile.ml:719-722), the one rule
    /// for every branch of a switch, its default included: the branch is
    /// compiled in the continuation of the switch, and its first statement
    /// gets the location of its lambda. Every place that compiles a branch,
    /// a default or the handler of a static catch calls this function.
    ///
    /// The branch keeps its leading expressions in one comma expression
    /// (js_output.ml:127-137): `S.if_` compares it, and the flatten pass drops
    /// the location of a comma it splits.
    ///
    /// Cost: compiling `lam`, with one comma node per pair of its leading
    /// expressions; plus one descent along its first children
    /// (`source_loc_of_lam`) with source maps on, one test with them off.
    pub(crate) fn compile_switch_branch_output(
        &mut self,
        a: &mut LamArena,
        cont: BranchCont<'_>,
        lam: Lam,
    ) -> BlockOutput {
        let output = self.compile_in(a, cont, lam);
        BlockOutput {
            block: self.with_block_source_loc(a, lam, output.block),
            finished: output.finished,
        }
    }

    /// `compile_lambda {cxt with continuation = cont} lam` as a block
    /// (`Js_output.output_as_block`), which is opened when it is one block
    /// statement. Cost: compiling `lam`.
    fn compile_in(&mut self, a: &mut LamArena, cont: BranchCont<'_>, lam: Lam) -> BlockOutput {
        match cont {
            BranchCont::Assign(result) => {
                let output = self.compile_assign_to_target_output(a, result, lam);
                BlockOutput {
                    block: JS::unnest_block(output.block, &self.j),
                    finished: output.finished,
                }
            }
            BranchCont::Return => self.compile_return_output(a, lam),
            BranchCont::TailLoopReturn(tail_loop) => {
                self.compile_tail_loop_return_output(a, lam, tail_loop)
            }
            BranchCont::Effect => self.compile_effect_block_output(a, lam),
        }
    }

    /// [`Self::compile_switch_branch_output`] for a place that does not read
    /// whether the branch is finished. Same cost.
    pub(crate) fn compile_switch_branch(
        &mut self,
        a: &mut LamArena,
        cont: BranchCont<'_>,
        lam: Lam,
    ) -> Block {
        self.compile_switch_branch_output(a, cont, lam).block
    }

    /// The last clause of a group (lam_compile.ml:799-821): the branch, the
    /// location of its lambda on the clause itself, and `should_break` as
    /// `Js_output.to_break_block` (js_output.ml:88-100) gives it.
    ///
    /// Cost: that of [`Self::compile_switch_branch_output`], a second descent for the
    /// clause with source maps on, and in a return continuation the search for
    /// an exit in `lam`.
    pub(crate) fn compile_switch_clause(
        &mut self,
        a: &mut LamArena,
        cont: BranchCont<'_>,
        lam: Lam,
    ) -> Clause {
        let returns = matches!(cont, BranchCont::Return | BranchCont::TailLoopReturn(_));
        let output = self.compile_switch_branch_output(a, cont, lam);
        Clause {
            source_loc: self.source_loc_of_lam(a, lam),
            body: JS::list(&output.block, &mut self.j),
            should_break: if returns {
                return_case_needs_break(a, lam, output.finished)
            } else {
                output.finished != OutputFinished::True
            },
            comment: None,
        }
    }

    /// [`Self::compile_switch_clause`] for a branch that assigns `result`:
    /// the `break` is a statement of the body, after the statement that got
    /// the location. Same cost.
    pub(crate) fn compile_switch_value_clause(
        &mut self,
        a: &mut LamArena,
        result: &Ident,
        lam: Lam,
    ) -> Clause {
        let output = self.compile_switch_branch_output(a, BranchCont::Assign(result), lam);
        let mut block = output.block;
        if output.finished != OutputFinished::True {
            block.push(JS::break_(None, &mut self.j));
        }
        Clause {
            source_loc: self.source_loc_of_lam(a, lam),
            body: JS::list(&block, &mut self.j),
            should_break: false,
            comment: None,
        }
    }

    /// lam_compile.ml `compile_untagged_plan`: prints the plan, each node one
    /// statement. A body in a `switch` statement is compiled in a `switch`
    /// context, a body of an `if` is not.
    pub(crate) fn compile_untagged_plan(
        &mut self,
        a: &mut LamArena,
        cont: BranchCont<'_>,
        scrut: Expr,
        fallback: Option<Lam>,
        plan: &Plan<Lam>,
    ) -> Block {
        // The default action is compiled once and shared by every path to it,
        // per whether it is printed inside a `switch`.
        let mut emit = UntaggedEmit {
            cont,
            scrut,
            fallback,
            plan,
            fallback_blocks: Vec::new(),
        };
        self.emit_untagged_tree(a, &mut emit, plan.root())
    }

    /// lam_compile.ml `compile_switch`, the `Lambda.untagged_plan sw =
    /// Some plan` branch: compile the scrutinee in the outer context, bind it
    /// to a variable unless only payloads are dispatched, and print the plan.
    pub(crate) fn compile_untagged_switch(
        &mut self,
        a: &mut LamArena,
        cont: BranchCont<'_>,
        scrut: Lam,
        sw: Sw,
        plan: &Plan<Lam>,
    ) -> Block {
        let payload = sw.payload(a);
        let payload_only = payload.consts_full && payload.n_consts() == 0;
        let fallback = sw.fail(a);
        let scrut_compiled = self.compile_expr(a, scrut);
        let (mut block, scrut_expr) = if payload_only {
            (scrut_compiled.prelude, scrut_compiled.expr)
        } else {
            self.bind_switch_scrutinee_once(scrut_compiled.prelude, scrut_compiled.expr)
        };
        block.extend(self.compile_untagged_plan(
            a,
            cont,
            scrut_expr,
            fallback,
            plan,
        ));
        block
    }

    fn switch_literal_tags<'a>(
        &self,
        switch: &'a LamSwitch,
    ) -> &'a [crate::types::VariantLiteralTag] {
        match &switch.sw_dispatch {
            SwitchDispatch::Variant(facts) => &facts.literal_tags,
            SwitchDispatch::Direct => &[],
        }
    }

    fn compile_switch_inner(
        &mut self,
        a: &mut LamArena,
        scrut: Lam,
        switch: &LamSwitch,
    ) -> Compiled {
        // OCaml reference: compiler/core/lam_compile.ml:775-786 creates the
        // NeedValue result temp before `compile_whole`, and `compile_whole`
        // compiles the switch scrutinee at lam_compile.ml:707-713. Keep the
        // allocation order and statement order identical so any scrutinee temps
        // get later names and the result declaration precedes scrutinee prelude.
        let tmp = self.fresh_tmp_ident();
        let tmp_declaration = |j: &mut JsArena| JS::define(tmp, None, LetKind::Strict, j);

        if switch.is_named() {
            let scrut_compiled = self.compile_expr(a, scrut);
            let (scrut_prelude, scrut_expr) = if Self::decoded_switch_needs_bound_scrutinee(switch)
            {
                self.bind_switch_scrutinee_once(scrut_compiled.prelude, scrut_compiled.expr)
            } else {
                (scrut_compiled.prelude, scrut_compiled.expr)
            };
            let mut prelude = vec![tmp_declaration(&mut self.j)];
            prelude.extend(scrut_prelude);
            prelude.extend(
                self.compile_named_variant_switch_assignment_statements(
                    a, &tmp, scrut_expr, switch,
                ),
            );

            return Compiled {
                prelude,
                expr: JE::var(tmp, &mut self.j),
                finished: OutputFinished::False,
            };
        }

        let scrut_compiled = self.compile_expr(a, scrut);
        let mut prelude = vec![tmp_declaration(&mut self.j)];
        prelude.extend(scrut_compiled.prelude);

        // Only a printed `switch` is a switch context, and its scrutinee is
        // outside it (compiler/core/lam_compile.ml:792).
        let (cases, default_block) = self.with_switch_depth(|this| {
            // The default is compiled first (lam_compile.ml:793).
            let default_block = switch.sw_failaction.map(|fallback| {
                this.compile_switch_branch(a, BranchCont::Assign(&tmp), fallback)
            });
            let cases: Vec<_> = this
                .grouped_switch_cases(a, &switch.sw_consts, switch.sw_failaction, |_, _| true)
                .into_iter()
                .map(|(key, body, is_last)| {
                    (
                        match key {
                            SwitchKey::Int(value) => value,
                            SwitchKey::Constructor(_) => {
                                unreachable!("constructor with direct dispatch")
                            }
                        },
                        if is_last {
                            this.compile_switch_value_clause(a, &tmp, body)
                        } else {
                            this.empty_switch_case_clause_for(a, body)
                        },
                    )
                })
                .collect();

            // OCaml `compile_general_cases` only calls `Js_output.to_break_block`
            // for grouped cases (compiler/core/lam_compile.ml:610-624). The
            // switch default is `Js_output.output_as_block`
            // (compiler/core/lam_compile.ml:595-605), so it must not get the
            // case-only trailing `break`.
            (cases, default_block)
        });

        prelude.push(JS::int_switch(
            scrut_compiled.expr,
            cases,
            default_block.map(|b| JS::list(&b, &mut self.j)),
            &mut self.j,
        ));

        Compiled {
            prelude,
            expr: JE::var(tmp, &mut self.j),
            finished: OutputFinished::False,
        }
    }

    pub(crate) fn compile_string_switch(
        &mut self,
        a: &mut LamArena,
        scrut: Lam,
        sw: StrSw,
    ) -> Compiled {
        let cases = sw.cases(a);
        let default = sw.default(a);
        let scrut_compiled = self.compile_expr(a, scrut);
        let mut prelude = scrut_compiled.prelude;
        let tmp = self.fresh_tmp_ident();
        let borrowed_cases: Vec<_> = cases
            .iter()
            .map(|(tag, body)| (SwitchCaseTag::String(tag.clone()), *body))
            .collect();

        prelude.extend(self.compile_named_string_switch_assignment(
            a,
            Assigned { result: &tmp, declaration: Some(LetKind::Strict) },
            scrut_compiled.expr,
            &borrowed_cases,
            default,
            default.is_none(),
        ));

        Compiled {
            prelude,
            expr: JE::var(tmp, &mut self.j),
            finished: OutputFinished::False,
        }
    }

    pub(crate) fn uses_named_variant_switch(&self, a: &LamArena, sw: Sw) -> bool {
        named_payload_switch(
            sw.payload(a),
            a.switch_const_keys(sw.info),
            a.switch_block_keys(sw.info),
        )
    }

    fn literal_tag_value(tag: &crate::types::VariantLiteralTag) -> SwitchCaseTag {
        match tag {
            crate::types::VariantLiteralTag::String(value) => SwitchCaseTag::String(value.clone()),
            crate::types::VariantLiteralTag::Int(value) => {
                SwitchCaseTag::Int(i64::from(*value as i32))
            }
            crate::types::VariantLiteralTag::Float(value) => SwitchCaseTag::Float(value.clone()),
            crate::types::VariantLiteralTag::BigInt(value) => SwitchCaseTag::BigInt(value.clone()),
            crate::types::VariantLiteralTag::Bool(value) => SwitchCaseTag::Bool(*value),
            crate::types::VariantLiteralTag::Null => SwitchCaseTag::Null,
            crate::types::VariantLiteralTag::Undefined => SwitchCaseTag::Undefined,
        }
    }

    fn switch_tag_value(tag: &crate::types::VariantTag) -> SwitchCaseTag {
        Self::literal_tag_value(&tag.literal)
    }

    fn named_const_cases(&self, switch: &LamSwitch) -> Option<Vec<(SwitchCaseTag, Lam)>> {
        switch
            .sw_consts
            .iter()
            .map(|(key, body)| match key {
                SwitchKey::Constructor(crate::types::VariantConstructorCase::Constant(tag)) => {
                    Some((Self::switch_tag_value(tag), *body))
                }
                SwitchKey::Int(_) | SwitchKey::Constructor(_) => None,
            })
            .collect()
    }

    fn named_block_cases(&self, switch: &LamSwitch) -> Option<Vec<(SwitchCaseTag, Lam)>> {
        switch
            .sw_blocks
            .iter()
            .map(|(key, body)| match key {
                SwitchKey::Constructor(crate::types::VariantConstructorCase::Block(block)) => {
                    Some((Self::switch_tag_value(block.tag()), *body))
                }
                SwitchKey::Int(_) | SwitchKey::Constructor(_) => None,
            })
            .collect()
    }

    fn const_switch_default(&self, switch: &LamSwitch) -> Option<Lam> {
        if switch.sw_consts_full {
            None
        } else {
            switch.sw_failaction
        }
    }

    fn const_switch_complete(&self, switch: &LamSwitch) -> bool {
        switch.sw_consts_full || switch.sw_failaction.is_none()
    }

    fn block_switch_default(&self, switch: &LamSwitch) -> Option<Lam> {
        if switch.sw_blocks_full {
            None
        } else {
            switch.sw_failaction
        }
    }

    fn block_switch_complete(&self, switch: &LamSwitch) -> bool {
        switch.sw_blocks_full || switch.sw_failaction.is_none()
    }

    fn variant_tag_name(&self, switch: &LamSwitch) -> String {
        match &switch.sw_dispatch {
            SwitchDispatch::Variant(facts) => facts.tag_name.clone(),
            SwitchDispatch::Direct => None,
        }
        .unwrap_or_else(|| "TAG".to_string())
    }

    /// A scrutinee that is read more than once: a variable, one of another module
    /// too (`J.Var _`, lam_compile.ml:903), as it is, any other value bound to a
    /// temporary. Cost: O(1).
    pub(crate) fn bind_switch_scrutinee_once(
        &mut self,
        mut prelude: Block,
        expr: Expr,
    ) -> (Block, Expr) {
        if matches!(self.j.ek(expr), ExprKind::Var(_) | ExprKind::Qualified(_)) {
            return (prelude, expr);
        }

        let ident = self.fresh_tmp_ident();
        prelude.push(JS::variable(
            VarDecl {
                ident,
                value: Some(expr),
                property: LetKind::Strict,
                ident_info: IdentInfo::default(),
            },
            &mut self.j,
        ));
        (prelude, JE::var(ident, &mut self.j))
    }

    pub(crate) fn named_variant_switch_needs_bound_scrutinee(&self, a: &LamArena, sw: Sw) -> bool {
        let p = sw.payload(a);
        named_variant_keys_need_bound_scrutinee(
            a.switch_const_keys(sw.info).iter(),
            a.switch_block_keys(sw.info).iter(),
            p.consts_full,
            p.blocks_full,
        )
    }

    fn decoded_switch_needs_bound_scrutinee(switch: &LamSwitch) -> bool {
        named_variant_keys_need_bound_scrutinee(
            switch.sw_consts.iter().map(|(key, _)| key),
            switch.sw_blocks.iter().map(|(key, _)| key),
            switch.sw_consts_full,
            switch.sw_blocks_full,
        )
    }

    /// lam_compile.ml `compile_switch`: `S.if_ (E.is_int_tag ~literal_tags
    /// e) consts ~else_:blocks`, with `S.if_`'s empty-branch rules.
    fn dispatch_named_variant_branches(
        &mut self,
        switch: &LamSwitch,
        scrut_expr: Expr,
        const_branch: Block,
        block_branch: Block,
    ) -> Block {
        let is_int_tag = self.is_int_tag(self.switch_literal_tags(switch), scrut_expr);
        if const_branch.is_empty() {
            let test = JE::not(is_int_tag, &mut self.j);
            vec![JS::if_(test, &block_branch, &[], &mut self.j)]
        } else if block_branch.is_empty() {
            vec![JS::if_(is_int_tag, &const_branch, &[], &mut self.j)]
        } else {
            vec![JS::if_(
                is_int_tag,
                &const_branch,
                &block_branch,
                &mut self.j,
            )]
        }
    }

    /// js_exp_make.ml:1455 `tag`: a read of a block's tag is no field read,
    /// so no rule about fields sees it (a record rest, a duplicated value).
    /// O(1) and the interning of the name.
    fn variant_tag_expr(&mut self, expr: Expr, field_name: &str) -> Expr {
        let name = JE::str_id(field_name, &mut self.j);
        JE::new(ExprKind::CamlBlockTag(expr, name), &mut self.j)
    }

    pub(crate) fn switch_case_expr(&mut self, tag: &SwitchCaseTag) -> Expr {
        match tag {
            SwitchCaseTag::String(value) => {
                JE::new(ExprKind::Str(JE::str_id(value, &mut self.j)), &mut self.j)
            }
            SwitchCaseTag::Int(value) => match i32::try_from(*value) {
                Ok(value) => JE::number(Number::int(value), &mut self.j),
                Err(_) => JE::number(Number::float(value.to_string()), &mut self.j),
            },
            SwitchCaseTag::Float(value) => JE::number(Number::float(value.clone()), &mut self.j),
            // js_exp_make.ml `literal_tag`: `Bigint_utils.parse_bigint`.
            SwitchCaseTag::BigInt(value) => {
                let (positive, digits) = crate::types::typecore::parse_bigint_literal(value);
                JE::number(Number::bigint(positive, digits), &mut self.j)
            }
            SwitchCaseTag::Bool(value) => JE::bool(*value, &mut self.j),
            SwitchCaseTag::Null => JE::null(&mut self.j),
            SwitchCaseTag::Undefined => JE::undefined(false, &mut self.j),
        }
    }

    fn switch_case_test(&mut self, test: Expr, tag: &SwitchCaseTag) -> Expr {
        JE::string_equal(test, self.switch_case_expr(tag), &mut self.j)
    }

    /// The branch of a dispatch that has one: it declares `result` itself
    /// when there is a declaration (`compile_general_cases`,
    /// compiler/core/lam_compile.ml:728-737). Cost: compiling `lam`.
    fn compile_only_branch(
        &mut self,
        a: &mut LamArena,
        declaration: Option<LetKind>,
        result: &Ident,
        lam: Lam,
    ) -> Block {
        let block = self.compile_switch_branch(a, BranchCont::Assign(result), lam);
        match declaration {
            Some(kind) => self.prepend_declaration_or_fold_final_assignment(kind, result, block),
            None => block,
        }
    }

    /// `S.if_ ?declaration` on two branches that assign `result`. Cost: that
    /// of `JS::if_`.
    fn compile_test_assignment(
        &mut self,
        declaration: Option<LetKind>,
        result: &Ident,
        cond: Expr,
        then_block: Block,
        else_block: Block,
    ) -> Block {
        match declaration {
            Some(kind) => {
                self.compile_declared_if_block(kind, result, cond, then_block, else_block)
            }
            None => self.compile_test_assignment_block(result, cond, then_block, else_block),
        }
    }

    pub(crate) fn compile_small_string_switch_assignment(
        &mut self,
        a: &mut LamArena,
        assigned: Assigned<'_>,
        test: Expr,
        cases: &[(SwitchCaseTag, Lam)],
        default: Option<Lam>,
        complete: bool,
    ) -> Option<Block> {
        let Assigned { result, declaration } = assigned;
        match cases {
            [] => Some(match (default, declaration) {
                (Some(fallback), _) => self.compile_only_branch(a, declaration, result, fallback),
                (None, Some(kind)) => vec![JS::define(*result, None, kind, &mut self.j)],
                (None, None) => Vec::new(),
            }),
            [(_tag, body)] if complete && default.is_none() => {
                Some(self.compile_only_branch(a, declaration, result, *body))
            }
            [(tag, body)] => {
                let cond = self.switch_case_test(test, tag);
                // lam_compile.ml:747, 756: the else branch is compiled first.
                let else_block = default
                    .map(|fallback| {
                        self.compile_switch_branch(a, BranchCont::Assign(result), fallback)
                    })
                    .unwrap_or_default();
                let then_block = self.compile_switch_branch(a, BranchCont::Assign(result), *body);
                Some(self.compile_test_assignment(declaration, result, cond, then_block, else_block))
            }
            [(tag, then_body), (_, else_body)] if complete && default.is_none() => {
                let cond = self.switch_case_test(test, tag);
                // lam_compile.ml:747, 756: the else branch is compiled first.
                let else_block =
                    self.compile_switch_branch(a, BranchCont::Assign(result), *else_body);
                let then_block =
                    self.compile_switch_branch(a, BranchCont::Assign(result), *then_body);
                Some(self.compile_test_assignment(declaration, result, cond, then_block, else_block))
            }
            _ => None,
        }
    }

    pub(crate) fn compile_small_string_switch_return(
        &mut self,
        a: &mut LamArena,
        test: Expr,
        cases: &[(SwitchCaseTag, Lam)],
        default: Option<Lam>,
        complete: bool,
    ) -> Option<Block> {
        match cases {
            [] => Some(
                default
                    .map(|fallback| self.compile_switch_branch(a, BranchCont::Return, fallback))
                    .unwrap_or_default(),
            ),
            [(_tag, body)] if complete && default.is_none() => {
                Some(self.compile_switch_branch(a, BranchCont::Return, *body))
            }
            [(tag, body)] => {
                let cond = self.switch_case_test(test, tag);
                // lam_compile.ml:747, 756: the else branch is compiled first.
                let else_block = default
                    .map(|fallback| self.compile_switch_branch(a, BranchCont::Return, fallback))
                    .unwrap_or_default();
                let then_block = self.compile_switch_branch(a, BranchCont::Return, *body);
                Some(self.compile_test_return_block(cond, then_block, else_block))
            }
            [(tag, then_body), (_, else_body)] if complete && default.is_none() => {
                let cond = self.switch_case_test(test, tag);
                // lam_compile.ml:747, 756: the else branch is compiled first.
                let else_block = self.compile_switch_branch(a, BranchCont::Return, *else_body);
                let then_block = self.compile_switch_branch(a, BranchCont::Return, *then_body);
                Some(self.compile_test_return_block(cond, then_block, else_block))
            }
            _ => None,
        }
    }

    pub(crate) fn compile_effect_if(
        &mut self,
        cond: Expr,
        then_block: Block,
        else_block: Block,
    ) -> Block {
        if then_block.is_empty() {
            if else_block.is_empty() {
                // OCaml's `S.if_ cond [] []` keeps only a condition with side
                // effects (js_stmt_make.ml `if_`), so a switch where every
                // dispatched arm falls through to the same continuation
                // leaves no bare comparison like `tmp === null;`.
                let mut block = vec![];
                push_s_if_empty(&mut self.j, &mut block, cond);
                block
            } else {
                vec![JS::if_(
                    JE::not(cond, &mut self.j),
                    &else_block,
                    &[],
                    &mut self.j,
                )]
            }
        } else if else_block.is_empty() {
            vec![JS::if_(cond, &then_block, &[], &mut self.j)]
        } else {
            vec![JS::if_(cond, &then_block, &else_block, &mut self.j)]
        }
    }

    pub(crate) fn compile_small_string_switch_effect(
        &mut self,
        a: &mut LamArena,
        test: Expr,
        cases: &[(SwitchCaseTag, Lam)],
        default: Option<Lam>,
        complete: bool,
    ) -> Option<Block> {
        match cases {
            [] => Some(
                default
                    .map(|fallback| self.compile_switch_branch(a, BranchCont::Effect, fallback))
                    .unwrap_or_default(),
            ),
            [(_tag, body)] if complete && default.is_none() => {
                Some(self.compile_switch_branch(a, BranchCont::Effect, *body))
            }
            [(tag, body)] => {
                let cond = self.switch_case_test(test, tag);
                // lam_compile.ml:747, 756: the else branch is compiled first.
                let else_block = default
                    .map(|fallback| self.compile_switch_branch(a, BranchCont::Effect, fallback))
                    .unwrap_or_default();
                let then_block = self.compile_switch_branch(a, BranchCont::Effect, *body);
                Some(self.compile_effect_if(cond, then_block, else_block))
            }
            [(tag, then_body), (_, else_body)] if complete && default.is_none() => {
                let cond = self.switch_case_test(test, tag);
                // lam_compile.ml:747, 756: the else branch is compiled first.
                let else_block = self.compile_switch_branch(a, BranchCont::Effect, *else_body);
                let then_block = self.compile_switch_branch(a, BranchCont::Effect, *then_body);
                Some(self.compile_effect_if(cond, then_block, else_block))
            }
            _ => None,
        }
    }

    /// The general `switch` arm of `compile_general_cases` for a named string
    /// switch assigning to `result`, without trying the small-switch arms.
    fn compile_named_string_switch_assignment_general(
        &mut self,
        a: &mut LamArena,
        assigned: Assigned<'_>,
        test: Expr,
        cases: &[(SwitchCaseTag, Lam)],
        default: Option<Lam>,
    ) -> Block {
        let Assigned { result, declaration } = assigned;
        // compiler/core/lam_compile.ml:793: only actual JS switch arms
        // enter the switch context; small conditional dispatch does not.
        self.with_switch_depth(|this| {
            // The default is compiled first (lam_compile.ml:793).
            let default_block = default.map(|fallback| {
                this.compile_switch_branch(a, BranchCont::Assign(result), fallback)
            });
            let filtered_cases = this.filtered_switch_case_refs(a, cases, default);
            let clauses = stable_group_switch_cases(a, filtered_cases, |_, _| true)
                .into_iter()
                .map(|(tag, body, is_last)| StringClauseInfo {
                    tag_type: tag,
                    clause: if is_last {
                        this.compile_switch_value_clause(a, result, body)
                    } else {
                        this.empty_switch_case_clause_for(a, body)
                    },
                })
                .collect();

            let block = vec![JS::string_switch(
                test,
                clauses,
                default_block.map(|b| JS::list(&b, &mut this.j)),
                &mut this.j,
            )];
            let Some(kind) = declaration else { return block };
            // A `switch` on a constant is the statements of the taken case,
            // and declares `result` with its value when that is one
            // assignment (compiler/core/js_stmt_make.ml:166-183).
            match this.single_result_assignment(result, &block) {
                Some(value) => vec![JS::define(*result, Some(value), kind, &mut this.j)],
                None => {
                    let mut declared = vec![JS::define(*result, None, kind, &mut this.j)];
                    declared.extend(block);
                    declared
                }
            }
        })
    }

    pub(crate) fn compile_named_string_switch_assignment(
        &mut self,
        a: &mut LamArena,
        assigned: Assigned<'_>,
        test: Expr,
        cases: &[(SwitchCaseTag, Lam)],
        default: Option<Lam>,
        complete: bool,
    ) -> Block {
        // OCaml's `compile_general_cases` (lam_compile.ml:540-566) pattern-
        // matches the UNFILTERED cases list against `[(id, lam)], Default x`
        // etc. Cases that equal the default are only filtered out in the
        // `_, _` switch arm (lam_compile.ml:587-592), AFTER the small-arm
        // selection. Pre-filtering would let `[("Pow", 1), ("Sum", -1)]`
        // with `Default(-1)` collapse to `[(Pow, 1)] + Default(-1)` and
        // hit the 1-case-Default S.if_ arm, where OCaml stays in the
        // switch arm and emits `switch { case "Pow": 1; default: -1 }`.
        match self.compile_small_string_switch_assignment(
            a, assigned, test, cases, default, complete,
        )
        {
            Some(block) => block,
            None => {
                self.compile_named_string_switch_assignment_general(
                    a, assigned, test, cases, default,
                )
            }
        }
    }

    fn compile_named_string_switch_return_with_strategy(
        &mut self,
        a: &mut LamArena,
        test: Expr,
        cases: &[(SwitchCaseTag, Lam)],
        default: Option<Lam>,
        complete: bool,
        allow_small: bool,
    ) -> Block {
        if allow_small {
            if let Some(block) =
                self.compile_small_string_switch_return(a, test, cases, default, complete)
            {
                return block;
            }
        }

        // compiler/core/lam_compile.ml:793: only actual JS switch arms
        // enter the switch context; small conditional dispatch does not.
        self.with_switch_depth(|this| {
            // The default is compiled first (lam_compile.ml:793).
            let default_block = default
                .map(|fallback| this.compile_switch_branch(a, BranchCont::Return, fallback))
                .filter(|body| !body.is_empty());
            let filtered_cases = this.filtered_switch_case_refs(a, cases, default);
            let grouped_cases = stable_group_switch_cases(a, filtered_cases, |_, _| true);
            let clauses = this.grouped_return_string_clauses(a, grouped_cases, |tag| tag);
            vec![JS::string_switch(
                test,
                clauses,
                default_block.map(|b| JS::list(&b, &mut this.j)),
                &mut this.j,
            )]
        })
    }

    pub(crate) fn compile_named_string_switch_return(
        &mut self,
        a: &mut LamArena,
        test: Expr,
        cases: &[(SwitchCaseTag, Lam)],
        default: Option<Lam>,
        complete: bool,
    ) -> Block {
        self.compile_named_string_switch_return_with_strategy(
            a, test, cases, default, complete, true,
        )
    }

    pub(crate) fn compile_small_string_switch_tail_loop_return(
        &mut self,
        a: &mut LamArena,
        test: Expr,
        cases: &[(SwitchCaseTag, Lam)],
        default: Option<Lam>,
        complete: bool,
        tail_loop: &mut TailLoopState,
    ) -> Option<Block> {
        // OCaml compiler/core/lam_compile.ml:535-567 handles the same small
        // switch cases before falling back to `switch`: one non-complete case
        // becomes `S.if_`, and two complete cases become `S.if_ ... ~else_`.
        // This tail-loop-specific helper keeps those statement shapes while
        // still lowering self tail calls to assignment + `continue`.
        match cases {
            [] => Some(
                default
                    .map(|fallback| {
                        let cont = BranchCont::TailLoopReturn(tail_loop);
                        self.compile_switch_branch(a, cont, fallback)
                    })
                    .unwrap_or_default(),
            ),
            [(_tag, body)] if complete && default.is_none() => {
                Some(self.compile_switch_branch(a, BranchCont::TailLoopReturn(tail_loop), *body))
            }
            [(tag, body)] => {
                // lam_compile.ml:747, 756: the else branch is compiled first.
                let else_block = default
                    .map(|fallback| {
                        let cont = BranchCont::TailLoopReturn(tail_loop);
                        self.compile_switch_branch(a, cont, fallback)
                    })
                    .unwrap_or_default();
                let cont = BranchCont::TailLoopReturn(tail_loop);
                let then_block = self.compile_switch_branch(a, cont, *body);
                let test = self.switch_case_test(test, tag);
                Some(vec![JS::if_(test, &then_block, &else_block, &mut self.j)])
            }
            [(tag, then_body), (_, else_body)] if complete && default.is_none() => {
                // lam_compile.ml:747, 756: the else branch is compiled first.
                let cont = BranchCont::TailLoopReturn(tail_loop);
                let else_block = self.compile_switch_branch(a, cont, *else_body);
                let cont = BranchCont::TailLoopReturn(tail_loop);
                let then_block = self.compile_switch_branch(a, cont, *then_body);
                let test = self.switch_case_test(test, tag);
                Some(vec![JS::if_(test, &then_block, &else_block, &mut self.j)])
            }
            _ => None,
        }
    }

    pub(crate) fn grouped_tail_loop_return_string_clauses<T: Clone>(
        &mut self,
        a: &mut LamArena,
        grouped_cases: Vec<(T, Lam, bool)>,
        mut to_tag: impl FnMut(T) -> SwitchCaseTag,
        tail_loop: &mut TailLoopState,
    ) -> Vec<StringClauseInfo> {
        let mut clauses = Vec::with_capacity(grouped_cases.len());
        let mut group_start = 0;
        while group_start < grouped_cases.len() {
            let mut group_end = group_start;
            while !grouped_cases[group_end].2 {
                group_end += 1;
            }

            let (_, body, _) = &grouped_cases[group_end];
            // `compile_general_cases` + `Js_output.to_break_block`
            // (compiler/core/lam_compile.ml:799-821;
            // compiler/core/js_output.ml:88-100).
            let clause =
                self.compile_switch_clause(a, BranchCont::TailLoopReturn(tail_loop), *body);
            let group_falls_through = self.j.stmts(clause.body).is_empty();

            for (tag, case_lam, _) in &grouped_cases[group_start..group_end] {
                clauses.push((
                    to_tag(tag.clone()),
                    self.empty_switch_case_clause_for(a, *case_lam),
                    group_falls_through,
                ));
            }
            clauses.push((
                to_tag(grouped_cases[group_end].0.clone()),
                clause,
                group_falls_through,
            ));

            group_start = group_end + 1;
        }

        self.reorder_fallthrough_return_clauses(clauses, |(_, _, falls_through)| *falls_through)
            .into_iter()
            .map(|(tag_type, clause, _)| StringClauseInfo { tag_type, clause })
            .collect()
    }

    pub(crate) fn compile_named_string_switch_tail_loop_return(
        &mut self,
        a: &mut LamArena,
        test: Expr,
        cases: &[(SwitchCaseTag, Lam)],
        default: Option<Lam>,
        complete: bool,
        tail_loop: &mut TailLoopState,
    ) -> Block {
        // OCaml's `compile_general_cases` (lam_compile.ml:540-566) selects the
        // small `S.if_` arms against the UNFILTERED cases list. Filtering
        // happens only inside the `_, _` switch arm (lam_compile.ml:587-592).
        // Pass the original cases here so a 2-cases-with-Default that filters
        // down to 1 still emits a `switch` (matching OCaml), instead of
        // collapsing to `if/else`.
        if let Some(block) = self.compile_small_string_switch_tail_loop_return(
            a, test, cases, default, complete, tail_loop,
        ) {
            return block;
        }

        // compiler/core/lam_compile.ml:793: only actual JS switch arms
        // enter the switch context; small conditional dispatch does not.
        self.with_switch_depth(|this| {
            // The default is compiled first (lam_compile.ml:793).
            let default_block = default
                .map(|fallback| {
                    this.compile_switch_branch(a, BranchCont::TailLoopReturn(tail_loop), fallback)
                })
                .filter(|body| !body.is_empty());
            let filtered_cases = this.filtered_switch_case_refs(a, cases, default);
            let clauses = this.grouped_tail_loop_return_string_clauses(
                a,
                stable_group_switch_cases(a, filtered_cases, |_, _| true),
                |tag| tag,
                tail_loop,
            );

            vec![JS::string_switch(
                test,
                clauses,
                default_block.map(|b| JS::list(&b, &mut this.j)),
                &mut this.j,
            )]
        })
    }

    pub(crate) fn compile_named_string_switch_effect_with_strategy(
        &mut self,
        a: &mut LamArena,
        test: Expr,
        cases: &[(SwitchCaseTag, Lam)],
        default: Option<Lam>,
        complete: bool,
        allow_small: bool,
    ) -> Block {
        if allow_small {
            // OCaml's `compile_general_cases` (lam_compile.ml:540-566) selects
            // the small `S.if_` arms against the UNFILTERED cases list.
            // Filtering happens only inside the `_, _` switch arm
            // (lam_compile.ml:587-592). Pass `cases` here, not the filtered
            // list, so `[(case, body)] + Default(eq body)` shapes derived from
            // a >1-case input keep emitting a switch.
            if let Some(block) =
                self.compile_small_string_switch_effect(a, test, cases, default, complete)
            {
                return block;
            }
        }

        // compiler/core/lam_compile.ml:793: only actual JS switch arms
        // enter the switch context; small conditional dispatch does not.
        self.with_switch_depth(|this| {
            // The default is compiled first (lam_compile.ml:793).
            let default_block = default
                .map(|fallback| this.compile_switch_branch(a, BranchCont::Effect, fallback))
                .filter(|body| !body.is_empty());
            let filtered_cases = this.filtered_switch_case_refs(a, cases, default);
            let clauses: Vec<_> = stable_group_switch_cases(a, filtered_cases, |_, _| true)
                .into_iter()
                .map(|(tag, body, is_last)| {
                    let clause = if is_last {
                        this.compile_switch_clause(a, BranchCont::Effect, body)
                    } else {
                        this.empty_switch_case_clause_for(a, body)
                    };
                    StringClauseInfo {
                        tag_type: tag,
                        clause,
                    }
                })
                .collect();
            vec![JS::string_switch(
                test,
                clauses,
                default_block.map(|b| JS::list(&b, &mut this.j)),
                &mut this.j,
            )]
        })
    }

    pub(crate) fn compile_named_string_switch_effect(
        &mut self,
        a: &mut LamArena,
        test: Expr,
        cases: &[(SwitchCaseTag, Lam)],
        default: Option<Lam>,
        complete: bool,
    ) -> Block {
        self.compile_named_string_switch_effect_with_strategy(
            a, test, cases, default, complete, true,
        )
    }

    pub(crate) fn compile_named_variant_switch_assignment_statements(
        &mut self,
        a: &mut LamArena,
        result: &Ident,
        scrut_expr: Expr,
        switch: &LamSwitch,
    ) -> Block {
        let Some(const_cases) = self.named_const_cases(switch) else {
            return vec![];
        };
        let Some(block_cases) = self.named_block_cases(switch) else {
            return vec![];
        };

        let const_default = self.const_switch_default(switch);
        let block_default = self.block_switch_default(switch);
        let tag_name = self.variant_tag_name(switch);

        if const_cases.is_empty() && block_cases.is_empty() {
            return const_default
                .map(|fallback| self.compile_switch_branch(a, BranchCont::Assign(result), fallback))
                .unwrap_or_default();
        }

        let const_complete = self.const_switch_complete(switch);
        let block_complete = self.block_switch_complete(switch);
        let const_branch = if const_cases.is_empty() {
            const_default
                .map(|fallback| self.compile_switch_branch(a, BranchCont::Assign(result), fallback))
                .unwrap_or_default()
        } else {
            self.compile_named_string_switch_assignment(
                a,
                Assigned { result, declaration: None },
                scrut_expr,
                &const_cases,
                const_default,
                const_complete,
            )
        };
        let block_branch = if block_cases.is_empty() {
            block_default
                .map(|fallback| self.compile_switch_branch(a, BranchCont::Assign(result), fallback))
                .unwrap_or_default()
        } else {
            let tag_expr = self.variant_tag_expr(scrut_expr, &tag_name);
            self.compile_named_string_switch_assignment(
                a,
                Assigned { result, declaration: None },
                tag_expr,
                &block_cases,
                block_default,
                block_complete,
            )
        };

        // OCaml `compiler/core/lam_compile.ml:715-765` skips the mixed
        // const/block dispatch only for saturated empty sides. `Complete`
        // caused by `sw_failaction = None` still routes through
        // `is_a_literal_case`, preserving the object guard around TAG access.
        if const_cases.is_empty() && switch.sw_consts_full {
            block_branch
        } else if block_cases.is_empty() && switch.sw_blocks_full {
            const_branch
        } else {
            self.dispatch_named_variant_branches(switch, scrut_expr, const_branch, block_branch)
        }
    }

    pub(crate) fn compile_named_variant_switch_return_statements(
        &mut self,
        a: &mut LamArena,
        scrut_expr: Expr,
        switch: &LamSwitch,
    ) -> Block {
        let Some(const_cases) = self.named_const_cases(switch) else {
            return vec![];
        };
        let Some(block_cases) = self.named_block_cases(switch) else {
            return vec![];
        };

        let const_default = self.const_switch_default(switch);
        let block_default = self.block_switch_default(switch);
        let tag_name = self.variant_tag_name(switch);

        if const_cases.is_empty() && block_cases.is_empty() {
            return const_default
                .map(|fallback| self.compile_switch_branch(a, BranchCont::Return, fallback))
                .unwrap_or_default();
        }

        let const_complete = self.const_switch_complete(switch);
        let block_complete = self.block_switch_complete(switch);
        let const_branch = if const_cases.is_empty() {
            const_default
                .map(|fallback| self.compile_switch_branch(a, BranchCont::Return, fallback))
                .unwrap_or_default()
        } else {
            self.compile_named_string_switch_return(
                a,
                scrut_expr,
                &const_cases,
                const_default,
                const_complete,
            )
        };
        let block_branch = if block_cases.is_empty() {
            block_default
                .map(|fallback| self.compile_switch_branch(a, BranchCont::Return, fallback))
                .unwrap_or_default()
        } else {
            let tag_expr = self.variant_tag_expr(scrut_expr, &tag_name);
            self.compile_named_string_switch_return(
                a,
                tag_expr,
                &block_cases,
                block_default,
                block_complete,
            )
        };

        // OCaml `compiler/core/lam_compile.ml:715-765` skips the mixed
        // const/block dispatch only for saturated empty sides. `Complete`
        // caused by `sw_failaction = None` still routes through
        // `is_a_literal_case`, preserving the object guard around TAG access.
        if const_cases.is_empty() && switch.sw_consts_full {
            block_branch
        } else if block_cases.is_empty() && switch.sw_blocks_full {
            const_branch
        } else {
            self.dispatch_named_variant_branches(switch, scrut_expr, const_branch, block_branch)
        }
    }

    pub(crate) fn compile_named_variant_switch_tail_loop_return_statements(
        &mut self,
        a: &mut LamArena,
        scrut_expr: Expr,
        switch: &LamSwitch,
        tail_loop: &mut TailLoopState,
    ) -> Block {
        let Some(const_cases) = self.named_const_cases(switch) else {
            return vec![];
        };
        let Some(block_cases) = self.named_block_cases(switch) else {
            return vec![];
        };

        let const_default = self.const_switch_default(switch);
        let block_default = self.block_switch_default(switch);
        let tag_name = self.variant_tag_name(switch);

        if const_cases.is_empty() && block_cases.is_empty() {
            return const_default
                .map(|fallback| {
                    self.compile_switch_branch(a, BranchCont::TailLoopReturn(tail_loop), fallback)
                })
                .unwrap_or_default();
        }

        let const_complete = self.const_switch_complete(switch);
        let block_complete = self.block_switch_complete(switch);
        let const_branch = if const_cases.is_empty() {
            const_default
                .map(|fallback| {
                    self.compile_switch_branch(a, BranchCont::TailLoopReturn(tail_loop), fallback)
                })
                .unwrap_or_default()
        } else {
            self.compile_named_string_switch_tail_loop_return(
                a,
                scrut_expr,
                &const_cases,
                const_default,
                const_complete,
                tail_loop,
            )
        };
        let block_branch = if block_cases.is_empty() {
            block_default
                .map(|fallback| {
                    self.compile_switch_branch(a, BranchCont::TailLoopReturn(tail_loop), fallback)
                })
                .unwrap_or_default()
        } else {
            let tag_expr = self.variant_tag_expr(scrut_expr, &tag_name);
            self.compile_named_string_switch_tail_loop_return(
                a,
                tag_expr,
                &block_cases,
                block_default,
                block_complete,
                tail_loop,
            )
        };

        // OCaml `compiler/core/lam_compile.ml:715-765` skips the mixed
        // const/block dispatch only for saturated empty sides. `Complete`
        // caused by `sw_failaction = None` still routes through
        // `is_a_literal_case`, preserving the object guard around TAG access.
        if const_cases.is_empty() && switch.sw_consts_full {
            block_branch
        } else if block_cases.is_empty() && switch.sw_blocks_full {
            const_branch
        } else {
            self.dispatch_named_variant_branches(switch, scrut_expr, const_branch, block_branch)
        }
    }

    pub(crate) fn compile_named_variant_switch_effect_statements(
        &mut self,
        a: &mut LamArena,
        scrut_expr: Expr,
        switch: &LamSwitch,
    ) -> Block {
        let Some(const_cases) = self.named_const_cases(switch) else {
            return vec![];
        };
        let Some(block_cases) = self.named_block_cases(switch) else {
            return vec![];
        };

        let const_default = self.const_switch_default(switch);
        let block_default = self.block_switch_default(switch);
        let tag_name = self.variant_tag_name(switch);

        if const_cases.is_empty() && block_cases.is_empty() {
            return const_default
                .map(|fallback| self.compile_switch_branch(a, BranchCont::Effect, fallback))
                .unwrap_or_default();
        }

        let const_complete = self.const_switch_complete(switch);
        let block_complete = self.block_switch_complete(switch);
        let const_branch = if const_cases.is_empty() {
            const_default
                .map(|fallback| self.compile_switch_branch(a, BranchCont::Effect, fallback))
                .unwrap_or_default()
        } else {
            self.compile_named_string_switch_effect(
                a,
                scrut_expr,
                &const_cases,
                const_default,
                const_complete,
            )
        };
        let block_branch = if block_cases.is_empty() {
            block_default
                .map(|fallback| self.compile_switch_branch(a, BranchCont::Effect, fallback))
                .unwrap_or_default()
        } else {
            let tag_expr = self.variant_tag_expr(scrut_expr, &tag_name);
            self.compile_named_string_switch_effect(
                a,
                tag_expr,
                &block_cases,
                block_default,
                block_complete,
            )
        };

        // OCaml `compiler/core/lam_compile.ml:715-765` skips the mixed
        // const/block dispatch only for saturated empty sides. `Complete`
        // caused by `sw_failaction = None` still routes through
        // `is_a_literal_case`, preserving the object guard around TAG access.
        if const_cases.is_empty() && switch.sw_consts_full {
            block_branch
        } else if block_cases.is_empty() && switch.sw_blocks_full {
            const_branch
        } else {
            let test = self.is_int_tag(self.switch_literal_tags(switch), scrut_expr);
            self.compile_effect_if(test, const_branch, block_branch)
        }
    }
}

#[cfg(test)]
#[path = "lam_compile_branch_tests.rs"]
mod branch_tests;
