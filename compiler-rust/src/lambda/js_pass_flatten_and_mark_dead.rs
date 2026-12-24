//! JS IR pass: flatten and mark dead.
//!
//! This pass flattens nested block structures, substitutes caml block
//! projections, and marks dead code for elimination.

use ahash::AHashMap as HashMap;
use ahash::AHashSet as HashSet;

use crate::context::IdGenerator;
use crate::ident::Ident;
use crate::js_ir::BinOp;
use crate::js_ir::arena::{
    Block, Expr, ExprKind, JsArena, JsDepsProgram as DepsProgram, JsProgram as Program, Stmt,
    StmtKind, StmtList, VarDecl,
};
use crate::js_ir::build::{exp as E, stmt as S};
use crate::js_ir::op::{IdentInfo, MutableFlag, UsedStats};
use crate::js_ir::walk::{Mapper, map_expression_children, map_statement_children};
use crate::lambda::TagInfo;
use crate::lambda::lam_compat::LetKind;

use super::js_exp_make::{int_literal, js_expr_no_side_effects};
use super::js_pass_external_shadow::var_may_change;

pub(crate) fn apply_js_flatten_pass(mut deps: DepsProgram) -> DepsProgram {
    let program = &mut deps.program;
    let block = std::mem::take(&mut program.block);
    program.block = flatten_block(&mut program.arena, &block);
    deps
}

/// `assignable` are the variables some `Lassign` assigns: an element of a
/// block that is one of them or a JS global is bound before the block instead
/// of replacing a later read of the block's field
/// (js_pass_flatten_and_mark_dead.ml, `program ~assignable`).
pub(crate) fn apply_js_flatten_and_mark_dead_pass(
    mut deps: DepsProgram,
    assignable: &HashSet<Ident>,
    jsx_preserve: bool,
) -> DepsProgram {
    // OCaml's substitution pass allocates materialized block fields with
    // `Ext_ident.create` from the process-wide Ident counter
    // (compiler/core/js_pass_flatten_and_mark_dead.ml:188-204). Keep Rust's
    // pass generator past both the JS program and the legacy local counter so
    // newly materialized fields cannot share stamps with existing locals.
    let start_stamp = max_ident_stamp_in_program(&deps.program).max(Ident::current_local_stamp());
    let id_gen = IdGenerator::with_start_stamp(start_stamp);
    Ident::set_current_time(start_stamp);
    flatten_and_mark_dead_program(&mut deps.program, &id_gen, assignable, jsx_preserve);
    deps
}

fn flatten_and_mark_dead_program(
    program: &mut Program,
    id_gen: &IdGenerator,
    assignable: &HashSet<Ident>,
    jsx_preserve: bool,
) {
    let mut subst = Substitute {
        id_gen,
        assignable,
        substitution: HashMap::new(),
        known: Vec::new(),
        written: HashSet::new(),
        jsx_preserve,
    };
    let block = std::mem::take(&mut program.block);
    let mut substituted = subst.block_items(&mut program.arena, &block);
    // A read of a written item can stand before the assignment and run after
    // it, so the reads are left alone in a second run, which knows them all.
    // It reads the same `block`: `Substitute` changes no node in place, since
    // `rekind_expr` and `stmt_with` push another one, so the first run left
    // every statement and expression below `block` as it was. What it pushed
    // is not reachable from the second result.
    if !subst.written.is_empty() {
        subst.substitution.clear();
        subst.known.clear();
        substituted = subst.block_items(&mut program.arena, &block);
    }
    program.block = substituted;
    mark_dead_code(program);
}

/// `js_pass_flatten_and_mark_dead.ml` `subst_map`.
struct Substitute<'g> {
    id_gen: &'g IdGenerator,
    /// The variables some `Lassign` assigns (`Lam_stats.assignable`).
    assignable: &'g HashSet<Ident>,
    substitution: HashMap<Ident, Expr>,
    /// The keys of `substitution`, in the order they were entered: those of a
    /// function literal are taken out where it ends.
    known: Vec<Ident>,
    /// The items `x[i]` and `x.f` some assignment writes, for `x` in
    /// `substitution`: not the value they were built with any more. Empty but
    /// for a program that writes to an immutable value through an external.
    written: HashSet<(Ident, i32)>,
    jsx_preserve: bool,
}

impl Mapper for Substitute<'_> {
    fn statement(&mut self, j: &mut JsArena, stmt: Stmt) -> Stmt {
        let StmtKind::Variable(v) = j.sk(stmt) else {
            return map_statement_children(self, j, stmt);
        };
        let decl = j.var(v).clone();
        let cold = j.stmt_cold(stmt);
        if matches!(decl.ident_info.used_stats, UsedStats::DeadPure) {
            let empty = j.empty_block();
            return j.stmt_with(StmtKind::Block(empty), cold);
        }

        if matches!(decl.ident_info.used_stats, UsedStats::DeadNonPure) {
            return match decl.value {
                None => {
                    let empty = j.empty_block();
                    j.stmt_with(StmtKind::Block(empty), cold)
                }
                Some(value) => j.stmt_with(StmtKind::Exp(value), cold),
            };
        }

        if matches!(
            decl.property,
            LetKind::Strict | LetKind::StrictOpt | LetKind::Alias
        ) && let Some(value) = decl.value
            && let ExprKind::CamlBlock(items, MutableFlag::Immutable, tag) = j.ek(value)
        {
            let items = j.expr_vec(items);
            if should_materialize_block_binding_items(&items, j.tag(tag)) {
                let mut rewritten_items = Vec::with_capacity(items.len());
                let mut bindings = Vec::new();

                for (index, item) in items.into_iter().enumerate() {
                    if is_simple_block_binding_item(j, self.assignable, item) {
                        rewritten_items.push(item);
                    } else {
                        let rewritten = self.expression(j, item);
                        let temp = self.id_gen.create(block_substitution_name(
                            &decl.ident,
                            j.tag(tag),
                            index,
                        ));
                        rewritten_items.push(E::var(temp, j));
                        bindings.push(S::define(temp, Some(rewritten), LetKind::Strict, j));
                    }
                }

                let rewritten_items = j.expr_list(&rewritten_items);
                let rewritten_value = j.rekind_expr(
                    value,
                    ExprKind::CamlBlock(rewritten_items, MutableFlag::Immutable, tag),
                );
                self.substitution.insert(decl.ident, rewritten_value);
                self.known.push(decl.ident);

                let new_var = j.var_id(VarDecl {
                    value: Some(rewritten_value),
                    ..decl
                });
                let original = j.stmt_with(StmtKind::Variable(new_var), cold);

                if bindings.is_empty() {
                    return original;
                }

                bindings.push(original);
                let bindings = j.stmt_list(&bindings);
                // `S.block`: the location stays on the original statement
                // (compiler/core/js_pass_flatten_and_mark_dead.ml:262-268).
                return j.stmt(StmtKind::Block(bindings));
            }

            // OCaml's js_pass_flatten_and_mark_dead matches
            // `_ :: _ :: _ as ls`, which means immutable Caml blocks
            // with at least two payload elements. Polyvar wrappers stay
            // out of this path because their exported `NAME`/`VAL`
            // object shape is already materialized before this pass in
            // the OCaml backend.
            let mapped: Vec<Expr> = items.iter().map(|item| self.expression(j, *item)).collect();
            let mapped = j.expr_list(&mapped);
            let rewritten_value = j.rekind_expr(
                value,
                ExprKind::CamlBlock(mapped, MutableFlag::Immutable, tag),
            );
            let new_var = j.var_id(VarDecl {
                value: Some(rewritten_value),
                ..decl
            });
            return j.stmt_with(StmtKind::Variable(new_var), cold);
        }

        map_statement_children(self, j, stmt)
    }

    fn expression(&mut self, j: &mut JsArena, expr: Expr) -> Expr {
        let kind = j.ek(expr);
        if let ExprKind::ArrayIndex(..) | ExprKind::StaticIndex(..) = kind
            && let Some(item) = self.try_substitute_caml_block_projection(j, kind)
        {
            return item;
        }
        match kind {
            ExprKind::Bin(BinOp::Eq, target, value) => {
                let target = self.assignment_target(j, target);
                let value = self.expression(j, value);
                j.rekind_expr(expr, ExprKind::Bin(BinOp::Eq, target, value))
            }
            // In JSX preserve mode, keep a JSX tag like `M.make` as it is: the
            // field's value may be a variable with a lowercase name, which JSX
            // reads as an intrinsic element, so the printer would have to print
            // the call instead (#7432).
            ExprKind::Jsx(id)
                if self.jsx_preserve
                    && matches!(
                        j.ek(j.jsx(id).tag),
                        ExprKind::StaticIndex(..) | ExprKind::ArrayIndex(..)
                    ) =>
            {
                let jsx = j.jsx(id);
                let callee = self.expression(j, jsx.callee);
                let spread = jsx.spread.map(|e| self.expression(j, e));
                let props: Vec<_> = j.props(jsx.props).to_vec();
                let props: Vec<_> = props
                    .into_iter()
                    .map(|(name, value)| (name, self.expression(j, value)))
                    .collect();
                let props = j.prop_list(&props);
                let children = jsx.children.map(|c| {
                    let items = j.expr_vec(c);
                    let items: Vec<_> = items.into_iter().map(|e| self.expression(j, e)).collect();
                    j.expr_list(&items)
                });
                let key = jsx.key.map(|e| self.expression(j, e));
                let mapped = crate::js_ir::arena::JsxInfo {
                    callee,
                    spread,
                    props,
                    children,
                    key,
                    ..jsx
                };
                let id = j.jsx_id(mapped);
                j.rekind_expr(expr, ExprKind::Jsx(id))
            }
            // A block is known inside the function that declares it. OCaml keeps
            // it (js_pass_flatten_and_mark_dead.ml:176), and a literal that
            // stands twice (`simplify_and_`, js_exp_make.ml:893-901) then
            // reads, above its own block, the elements of the other one, which
            // are not in scope: that program does not run
            // (`copied_function_blocks`, tests/build_tests).
            ExprKind::Fun(_) => {
                let outer = self.known.len();
                let mapped = map_expression_children(self, j, expr);
                for ident in self.known.drain(outer..) {
                    self.substitution.remove(&ident);
                }
                mapped
            }
            _ => map_expression_children(self, j, expr),
        }
    }
}

impl Substitute<'_> {
    /// The left side of an assignment. An item of a literal, or of a variable
    /// bound to one, is a place and not the item's value: OCaml reads it
    /// (compiler/core/js_exp_make.ml:530 and
    /// js_pass_flatten_and_mark_dead.ml:270-289) and writes `x = 2` for
    /// `[x][0] = 2`. The object and the index are reads as any other. Cost:
    /// that of `expression` on these two; for an item or a field also that of
    /// `item_of_literal`, and one insertion when it finds one.
    fn assignment_target(&mut self, j: &mut JsArena, target: Expr) -> Expr {
        let kind = j.ek(target);
        if !matches!(kind, ExprKind::ArrayIndex(..) | ExprKind::StaticIndex(..)) {
            return self.expression(j, target);
        }
        if let Some((_, id, index)) = self.item_of_literal(j, kind) {
            self.written.insert((id, index));
        }
        match kind {
            ExprKind::ArrayIndex(object, index) => {
                let object = self.expression(j, object);
                let index = self.expression(j, index);
                j.rekind_expr(target, ExprKind::ArrayIndex(object, index))
            }
            ExprKind::StaticIndex(object, field, pos) => {
                let object = self.expression(j, object);
                j.rekind_expr(target, ExprKind::StaticIndex(object, field, pos))
            }
            _ => unreachable!("an item or a field"),
        }
    }

    /// The value that `x[i]` or `x.f` reads, unless some assignment writes it.
    /// Cost: that of `item_of_literal`, and one lookup for an item it finds in
    /// a program that writes to one.
    fn try_substitute_caml_block_projection(&self, j: &mut JsArena, kind: ExprKind) -> Option<Expr> {
        let (item, id, index) = self.item_of_literal(j, kind)?;
        if !self.written.is_empty() && self.written.contains(&(id, index)) {
            return None;
        }
        Some(item.unwrap_or_else(|| E::undefined(false, j)))
    }

    /// The item of a literal in `substitution` that `x[i]` or `x.f` names, with
    /// `x` and the position; no item for a field the literal does not write,
    /// which is `undefined`. Cost: for any other object one node read, and one
    /// lookup when it is a variable; the position and the field's name are read
    /// only for a variable that is bound to a literal, and the name is compared
    /// with the fields of one that holds only the written fields.
    fn item_of_literal(&self, j: &JsArena, kind: ExprKind) -> Option<(Option<Expr>, Ident, i32)> {
        let (ExprKind::ArrayIndex(object, _) | ExprKind::StaticIndex(object, ..)) = kind else {
            return None;
        };
        let ExprKind::Var(id) = j.ek(object) else {
            return None;
        };
        let id = j.ident(id);
        let literal = *self.substitution.get(&id)?;
        let (field, index) = match kind {
            ExprKind::ArrayIndex(_, index) => (None, int_literal(j, index)?),
            ExprKind::StaticIndex(_, field, pos) => (Some(field), pos.get()?),
            _ => unreachable!("an item or a field"),
        };
        let ExprKind::CamlBlock(items, MutableFlag::Immutable, tag) = j.ek(literal) else {
            return None;
        };
        // OCaml takes the element at the position, whatever the field is
        // named: a switch arm may read a constructor of another shape
        // (js_pass_flatten_and_mark_dead.ml:297-317).
        let at = usize::try_from(index).ok()?;
        let position = match (j.tag(tag), field) {
            // A block that holds only the written fields of a record: the
            // position is that of the record type, and a field that is not
            // written is the `undefined` OCaml's block holds there.
            (TagInfo::Record(record), Some(field)) if record.logical_field_count.is_some() => {
                let name = j.text(field);
                match record.fields.iter().position(|(written, _)| written == name) {
                    Some(position) => position,
                    None if Some(at) < record.logical_field_count => return Some((None, id, index)),
                    None => return None,
                }
            }
            _ => at,
        };
        let item = *j.exprs(items).get(position)?;
        is_simple_substituted_index_value(j, item).then_some((Some(item), id, index))
    }
}

fn should_materialize_block_binding_items(items: &[Expr], tag_info: &TagInfo) -> bool {
    // OCaml's substitution pass matches every immutable `Caml_block`
    // with at least two elements, including `Blk_poly_var`, before
    // splitting complex payload fields
    // (`compiler/core/js_pass_flatten_and_mark_dead.ml:174-221`), an alias
    // like any other binding.
    let item_count = match tag_info {
        TagInfo::Record(_) | TagInfo::RecordInlined(_) => tag_info.logical_field_count(),
        _ => items.len(),
    };
    item_count >= 2
}

fn is_simple_block_binding_item(j: &JsArena, assignable: &HashSet<Ident>, expr: Expr) -> bool {
    // Mirror OCaml's `js_pass_flatten_and_mark_dead.ml` "simple" case: only
    // `Var`, `Number`, `Str`, `Bool`, `Undefined` items stay inline;
    // everything else, including `Optional_block` and any `Caml_block`, is
    // hoisted into a fresh local binding. So is a variable that an
    // assignment may change before a later read of the block's field
    // replaced by the item (`is_changing_var`).
    if let ExprKind::Var(id) = j.ek(expr) {
        return !var_may_change(assignable, &j.ident(id));
    }
    matches!(
        j.ek(expr),
        ExprKind::Qualified(_)
            | ExprKind::Number(_)
            | ExprKind::Str(_)
            | ExprKind::TemplateLiteral(_)
            | ExprKind::Bool(_)
            | ExprKind::Undefined { .. }
    )
}

/// The elements a read is replaced by; a boolean is not one of them
/// (js_pass_flatten_and_mark_dead.ml:309).
fn is_simple_substituted_index_value(j: &JsArena, expr: Expr) -> bool {
    matches!(
        j.ek(expr),
        ExprKind::Var(_)
            | ExprKind::Qualified(_)
            | ExprKind::Number(_)
            | ExprKind::Str(_)
            | ExprKind::TemplateLiteral(_)
            | ExprKind::Undefined { .. }
    )
}

fn block_substitution_name(ident: &Ident, tag_info: &TagInfo, index: usize) -> String {
    let suffix = match tag_info {
        TagInfo::Module(fields) => fields
            .get(index)
            .cloned()
            .unwrap_or_else(|| index.to_string()),
        TagInfo::Record(record) => record
            .fields
            .get(index)
            .map(|(field, _)| field.clone())
            .unwrap_or_else(|| index.to_string()),
        _ => index.to_string(),
    };
    format!("{}_{}", ident.name(), suffix)
}

pub(crate) fn max_ident_stamp_in_program(program: &Program) -> i32 {
    program.exports.iter().fold(
        program.arena.ident_stamp_bound(),
        |max_stamp, export| max_stamp.max(export.stamp()),
    )
}

#[derive(Debug, Clone, Copy)]
enum MarkDeadInfo {
    Recursive,
    Info {
        pure: bool,
        used: bool,
        exported: bool,
    },
    /// The variable of a field the record rest declared as this identifier
    /// removes: a use of it is a use of the declaration, whose `ident_info`
    /// it has in OCaml (js_pass_flatten_and_mark_dead.ml:92-100).
    Field(Ident),
}

fn mark_dead_code(program: &mut Program) {
    let mut states = HashMap::new();
    collect_mark_dead_states_block(
        &program.arena,
        &program.block,
        &program.export_set,
        &mut states,
    );
    let block = program.block.clone();
    apply_mark_dead_states_block(&mut program.arena, &block, &states);
}

fn collect_mark_dead_states_block(
    a: &JsArena,
    block: &[Stmt],
    export_set: &HashSet<Ident>,
    states: &mut HashMap<Ident, MarkDeadInfo>,
) {
    for stmt in block {
        collect_mark_dead_states_statement(a, *stmt, export_set, states);
    }
}

fn collect_mark_dead_states_list(
    a: &JsArena,
    block: StmtList,
    export_set: &HashSet<Ident>,
    states: &mut HashMap<Ident, MarkDeadInfo>,
) {
    collect_mark_dead_states_block(a, a.stmts(block), export_set, states);
}

fn collect_mark_dead_states_statement(
    a: &JsArena,
    stmt: Stmt,
    export_set: &HashSet<Ident>,
    states: &mut HashMap<Ident, MarkDeadInfo>,
) {
    match a.sk(stmt) {
        StmtKind::Block(block) => collect_mark_dead_states_list(a, block, export_set, states),
        StmtKind::Variable(decl) => {
            collect_mark_dead_states_variable(a, a.var(decl), export_set, states)
        }
        StmtKind::Exp(expr) | StmtKind::Return(expr) | StmtKind::Throw(expr) => {
            collect_mark_dead_states_expression(a, expr, states);
        }
        StmtKind::If(cond, then_block, else_block) => {
            collect_mark_dead_states_expression(a, cond, states);
            collect_mark_dead_states_list(a, then_block, export_set, states);
            collect_mark_dead_states_list(a, else_block, export_set, states);
        }
        StmtKind::While(_, cond, body) => {
            collect_mark_dead_states_expression(a, cond, states);
            collect_mark_dead_states_list(a, body, export_set, states);
        }
        StmtKind::ForRange(info) => {
            let info = a.for_range(info);
            if let Some(start) = info.init {
                collect_mark_dead_states_expression(a, start, states);
            }
            collect_mark_dead_states_expression(a, info.end, states);
            // The loop uses its variable, which a held first value declares
            // before the loop (`for_ident`, js_record_iter.ml:171-176, is
            // `ident`, which `mark_dead_code` counts as a use:
            // js_pass_flatten_and_mark_dead.ml:44-53).
            mark_dead_ident_use(&a.ident(info.ident), states);
            collect_mark_dead_states_list(a, info.body, export_set, states);
        }
        StmtKind::ForOf(info) | StmtKind::ForAwaitOf(info) => {
            let info = a.for_of(info);
            collect_mark_dead_states_expression(a, info.iterable, states);
            collect_mark_dead_states_list(a, info.body, export_set, states);
        }
        StmtKind::IntSwitch(test, info) => {
            collect_mark_dead_states_expression(a, test, states);
            let info = a.int_switch(info);
            for (_, clause) in &info.clauses {
                collect_mark_dead_states_list(a, clause.body, export_set, states);
            }
            if let Some(default) = info.default {
                collect_mark_dead_states_list(a, default, export_set, states);
            }
        }
        StmtKind::StringSwitch(test, info) => {
            collect_mark_dead_states_expression(a, test, states);
            let info = a.string_switch(info);
            for clause in &info.clauses {
                collect_mark_dead_states_list(a, clause.clause.body, export_set, states);
            }
            if let Some(default) = info.default {
                collect_mark_dead_states_list(a, default, export_set, states);
            }
        }
        StmtKind::Try(info) => {
            let info = a.try_info(info);
            collect_mark_dead_states_list(a, info.body, export_set, states);
            if let Some((_, block)) = info.catch {
                collect_mark_dead_states_list(a, block, export_set, states);
            }
            if let Some(block) = info.finally {
                collect_mark_dead_states_list(a, block, export_set, states);
            }
        }
        StmtKind::Debugger | StmtKind::Break(_) | StmtKind::Continue(_) => {}
    }
}

fn collect_mark_dead_states_variable(
    a: &JsArena,
    decl: &VarDecl,
    export_set: &HashSet<Ident>,
    states: &mut HashMap<Ident, MarkDeadInfo>,
) {
    match decl.ident_info.used_stats {
        UsedStats::DeadPure => return,
        UsedStats::DeadNonPure => {
            if let Some(value) = decl.value {
                collect_mark_dead_states_expression(a, value, states);
            }
            return;
        }
        _ => {}
    }

    let pure = match decl.value {
        None => true,
        Some(value) => {
            collect_mark_dead_states_expression(a, value, states);
            js_expr_no_side_effects(a, value)
        }
    };
    let exported = export_set.contains(&decl.ident);
    match states.get(&decl.ident).copied() {
        Some(MarkDeadInfo::Recursive) => {
            states.insert(
                decl.ident,
                MarkDeadInfo::Info {
                    pure,
                    used: true,
                    exported,
                },
            );
        }
        Some(MarkDeadInfo::Info { .. }) => {}
        None => {
            states.insert(
                decl.ident,
                MarkDeadInfo::Info {
                    pure,
                    used: false,
                    exported,
                },
            );
        }
        Some(MarkDeadInfo::Field(_)) => {}
    }
    if let Some(value) = decl.value
        && let ExprKind::RecordRest(fields, _) = a.ek(value)
    {
        for field in a.rest(fields).iter().filter_map(|field| field.ident) {
            let used = match states.get(&field) {
                None => false,
                Some(MarkDeadInfo::Recursive) => true,
                Some(_) => continue,
            };
            states.insert(field, MarkDeadInfo::Field(decl.ident));
            if used {
                mark_dead_ident_use(&decl.ident, states);
            }
        }
    }
}

/// Every direct sub-expression of `expr`, in field order; function bodies
/// are returned separately.
/// Pending expressions of a pre-order walk; deep enough for nearly every
/// expression without spilling to the heap.
type ExprStack = smallvec::SmallVec<[Expr; 16]>;

/// Pushes the children of `expr` (see [`expression_children`]) so that they
/// pop in field order.
fn push_children_reversed(a: &JsArena, expr: Expr, stack: &mut ExprStack) -> Option<StmtList> {
    let base = stack.len();
    let body = expression_children(a, expr, stack);
    stack[base..].reverse();
    body
}

fn expression_children(a: &JsArena, expr: Expr, out: &mut ExprStack) -> Option<StmtList> {
    match a.ek(expr) {
        ExprKind::Var(_)
        | ExprKind::Qualified(_)
        | ExprKind::Undefined { .. }
        | ExprKind::Null
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::TemplateLiteral(_)
        | ExprKind::JsonLiteral(_)
        | ExprKind::RawJsCode(_)
        | ExprKind::Number(_) => {}
        ExprKind::Length(inner, _)
        | ExprKind::IsNullOrUndefined(inner)
        | ExprKind::Typeof(inner)
        | ExprKind::JsNot(inner)
        | ExprKind::JsBnot(inner)
        | ExprKind::CamlBlockTag(inner, _)
        | ExprKind::OptionalBlock(inner, _)
        | ExprKind::Await(inner)
        | ExprKind::Spread(inner)
        | ExprKind::RecordRest(_, inner)
        | ExprKind::StaticIndex(inner, _, _) => out.push(inner),
        ExprKind::StringAppend(left, right)
        | ExprKind::In(left, right)
        | ExprKind::Seq(left, right)
        | ExprKind::Bin(_, left, right)
        | ExprKind::FlatCall(left, right)
        | ExprKind::ArrayIndex(left, right) => {
            out.push(left);
            out.push(right);
        }
        ExprKind::Cond(test, consequent, alternate) => {
            out.extend([test, consequent, alternate]);
        }
        ExprKind::Call(func, args, _) | ExprKind::TaggedTemplate(func, _, args) => {
            out.push(func);
            out.extend_from_slice(a.exprs(args));
        }
        ExprKind::InterpolatedTemplate(_, values) => out.extend_from_slice(a.exprs(values)),
        ExprKind::New(target, args) => {
            out.push(target);
            if let Some(args) = args {
                out.extend_from_slice(a.exprs(args));
            }
        }
        ExprKind::Fun(f) => return Some(a.fun(f).body),
        ExprKind::Array(items, _) | ExprKind::CamlBlock(items, _, _) => {
            out.extend_from_slice(a.exprs(items))
        }
        ExprKind::Jsx(id) => out.extend(a.jsx(id).expressions(a)),
        ExprKind::Object(props) => {
            out.extend(a.props(props).iter().map(|(_, value)| *value));
        }
    }
    None
}

fn collect_mark_dead_states_expression(
    a: &JsArena,
    expr: Expr,
    states: &mut HashMap<Ident, MarkDeadInfo>,
) {
    let mut stack = ExprStack::new();
    stack.push(expr);
    while let Some(expr) = stack.pop() {
        if let ExprKind::Var(id) = a.ek(expr) {
            mark_dead_ident_use(&a.ident(id), states);
            continue;
        }
        if let Some(body) = push_children_reversed(a, expr, &mut stack) {
            for stmt in a.stmts(body) {
                collect_mark_dead_states_statement(a, *stmt, &HashSet::new(), states);
            }
        }
    }
}

fn mark_dead_ident_use(id: &Ident, states: &mut HashMap<Ident, MarkDeadInfo>) {
    match states.get_mut(id) {
        None => {
            states.insert(*id, MarkDeadInfo::Recursive);
        }
        Some(MarkDeadInfo::Recursive) => {}
        Some(MarkDeadInfo::Info { used, .. }) => {
            *used = true;
        }
        Some(&mut MarkDeadInfo::Field(declared)) => {
            if let Some(MarkDeadInfo::Info { used, .. }) = states.get_mut(&declared) {
                *used = true;
            }
        }
    }
}

fn apply_mark_dead_states_block(
    j: &mut JsArena,
    block: &[Stmt],
    states: &HashMap<Ident, MarkDeadInfo>,
) {
    for stmt in block {
        apply_mark_dead_states_statement(j, *stmt, states);
    }
}

fn apply_mark_dead_states_list(
    j: &mut JsArena,
    block: StmtList,
    states: &HashMap<Ident, MarkDeadInfo>,
) {
    for i in 0..j.stmts(block).len() {
        let stmt = j.stmts(block)[i];
        apply_mark_dead_states_statement(j, stmt, states);
    }
}

/// Write the status of every declaration in `stmt`, those of the functions in
/// its expressions included: a test, a bound, an iterable
/// (`mark_dead_code` writes the shared `ident_info` of each declaration,
/// js_pass_flatten_and_mark_dead.ml:151-160). Cost: one step per statement and
/// per expression node, one lookup per declaration.
fn apply_mark_dead_states_statement(
    j: &mut JsArena,
    stmt: Stmt,
    states: &HashMap<Ident, MarkDeadInfo>,
) {
    match j.sk(stmt) {
        StmtKind::Block(block) => apply_mark_dead_states_list(j, block, states),
        StmtKind::Variable(decl) => {
            apply_mark_dead_states_variable(j, decl, states);
            if let Some(value) = j.var(decl).value {
                apply_mark_dead_states_expression(j, value, states);
            }
        }
        StmtKind::Exp(expr) | StmtKind::Return(expr) | StmtKind::Throw(expr) => {
            apply_mark_dead_states_expression(j, expr, states);
        }
        StmtKind::If(test, then_block, else_block) => {
            apply_mark_dead_states_expression(j, test, states);
            apply_mark_dead_states_list(j, then_block, states);
            apply_mark_dead_states_list(j, else_block, states);
        }
        StmtKind::While(_, test, body) => {
            apply_mark_dead_states_expression(j, test, states);
            apply_mark_dead_states_list(j, body, states)
        }
        StmtKind::ForRange(info) => {
            let (init, end, body) = {
                let info = j.for_range(info);
                (info.init, info.end, info.body)
            };
            if let Some(init) = init {
                apply_mark_dead_states_expression(j, init, states);
            }
            apply_mark_dead_states_expression(j, end, states);
            apply_mark_dead_states_list(j, body, states)
        }
        StmtKind::ForOf(info) | StmtKind::ForAwaitOf(info) => {
            let (iterable, body) = {
                let info = j.for_of(info);
                (info.iterable, info.body)
            };
            apply_mark_dead_states_expression(j, iterable, states);
            apply_mark_dead_states_list(j, body, states)
        }
        StmtKind::IntSwitch(test, info) => {
            apply_mark_dead_states_expression(j, test, states);
            let info = j.int_switch(info).clone();
            for (_, clause) in &info.clauses {
                apply_mark_dead_states_list(j, clause.body, states);
            }
            if let Some(default) = info.default {
                apply_mark_dead_states_list(j, default, states);
            }
        }
        StmtKind::StringSwitch(test, info) => {
            apply_mark_dead_states_expression(j, test, states);
            let bodies: Vec<StmtList> = j
                .string_switch(info)
                .clauses
                .iter()
                .map(|clause| clause.clause.body)
                .collect();
            let default = j.string_switch(info).default;
            for body in bodies {
                apply_mark_dead_states_list(j, body, states);
            }
            if let Some(default) = default {
                apply_mark_dead_states_list(j, default, states);
            }
        }
        StmtKind::Try(info) => {
            let info = j.try_info(info);
            apply_mark_dead_states_list(j, info.body, states);
            if let Some((_, block)) = info.catch {
                apply_mark_dead_states_list(j, block, states);
            }
            if let Some(block) = info.finally {
                apply_mark_dead_states_list(j, block, states);
            }
        }
        StmtKind::Debugger | StmtKind::Break(_) | StmtKind::Continue(_) => {}
    }
}

fn apply_mark_dead_states_variable(
    j: &mut JsArena,
    decl: crate::js_ir::arena::VarId,
    states: &HashMap<Ident, MarkDeadInfo>,
) {
    let Some(MarkDeadInfo::Info {
        pure,
        used,
        exported,
    }) = states.get(&j.var(decl).ident).copied()
    else {
        return;
    };

    let status = if exported {
        UsedStats::Exported
    } else if used {
        UsedStats::Used
    } else if pure {
        UsedStats::DeadPure
    } else {
        UsedStats::DeadNonPure
    };
    update_used_stats(j.var_ident_info_mut(decl), status);
}

fn apply_mark_dead_states_expression(
    j: &mut JsArena,
    expr: Expr,
    states: &HashMap<Ident, MarkDeadInfo>,
) {
    let mut stack = ExprStack::new();
    stack.push(expr);
    while let Some(expr) = stack.pop() {
        if let Some(body) = push_children_reversed(j, expr, &mut stack) {
            apply_mark_dead_states_list(j, body, states);
        }
    }
}

fn update_used_stats(info: &mut IdentInfo, status: UsedStats) {
    if matches!(
        info.used_stats,
        UsedStats::DeadPure | UsedStats::DeadNonPure | UsedStats::Exported
    ) {
        return;
    }
    info.used_stats = status;
}

// ---- js_pass_flatten ------------------------------------------------------

/// `js_pass_flatten.ml`.
struct Flatten;

fn flatten_block(j: &mut JsArena, block: &[Stmt]) -> Block {
    Flatten.block_items(j, block)
}

impl Mapper for Flatten {
    fn block(&mut self, j: &mut JsArena, block: StmtList) -> StmtList {
        crate::js_ir::walk::map_block_with_items(self, j, block)
    }

    fn block_items(&mut self, j: &mut JsArena, block: &[Stmt]) -> Vec<Stmt> {
        let mut flattened = Vec::new();
        for stmt in block {
            let stmt = self.statement(j, *stmt);
            match j.sk(stmt) {
                StmtKind::Block(inner) => flattened.extend_from_slice(j.stmts(inner)),
                _ => flattened.push(stmt),
            }
        }
        flattened
    }

    fn statement(&mut self, j: &mut JsArena, stmt: Stmt) -> Stmt {
        let cold = j.stmt_cold(stmt);
        match j.sk(stmt) {
            StmtKind::Exp(expr) => match j.ek(expr) {
                ExprKind::Seq(_, _) => {
                    let block = flatten_sequence_statements(self, j, expr);
                    // OCaml uses `S.block` here, not a raw `Block`
                    // (compiler/core/js_pass_flatten.ml:43-47), so a single
                    // empty flattened effect is normalized before printing.
                    S::block(&block, j)
                }
                ExprKind::CamlBlock(args, _, _) => {
                    let args = j.expr_vec(args);
                    let block: Vec<Stmt> = args
                        .into_iter()
                        .map(|arg| {
                            let s = S::exp(arg, j);
                            self.statement(j, s)
                        })
                        .collect();
                    // OCaml's Caml_block flattening also goes through
                    // `S.block` (compiler/core/js_pass_flatten.ml:48-53).
                    S::block(&block, j)
                }
                ExprKind::Cond(test, consequent, alternate) => {
                    // js_pass_flatten.ml:54-61 / 79-86 take the condition
                    // expression's `source_loc`. OCaml keeps the conditional
                    // predicate untouched here; only the consequent/alternate
                    // are re-entered as statements. A branch whose value is
                    // pure leaves nothing to run.
                    let branch = |this: &mut Self, j: &mut JsArena, e: Expr| {
                        if crate::js_ir::build::expression_has_no_side_effects(j, e) {
                            vec![]
                        } else {
                            let s = S::exp(e, j);
                            vec![this.statement(j, s)]
                        }
                    };
                    let ifso = branch(self, j, consequent);
                    let ifnot = branch(self, j, alternate);
                    let kind = match (ifso.is_empty(), ifnot.is_empty()) {
                        (true, true) => {
                            if crate::js_ir::build::expression_has_no_side_effects(j, test) {
                                StmtKind::Block(j.empty_block())
                            } else {
                                StmtKind::Exp(test)
                            }
                        }
                        (true, false) => {
                            let not = E::not(test, j);
                            let (t, e) = (j.stmt_list(&ifnot), j.empty_block());
                            StmtKind::If(not, t, e)
                        }
                        (false, _) => {
                            let (t, e) = (j.stmt_list(&ifso), j.stmt_list(&ifnot));
                            StmtKind::If(test, t, e)
                        }
                    };
                    let loc = j.expr_loc(expr);
                    j.stmt_with(
                        kind,
                        crate::js_ir::arena::Cold {
                            comment: cold.comment,
                            source_loc: loc,
                        },
                    )
                }
                ExprKind::Bin(BinOp::Eq, target, value)
                    if matches!(j.ek(value), ExprKind::Seq(_, _)) =>
                {
                    let mut exprs = Vec::new();
                    flatten_sequence_expressions(j, value, &mut exprs);
                    let last = exprs
                        .pop()
                        .expect("sequence flattening must produce at least one expression");
                    let mut block: Block = exprs
                        .into_iter()
                        .map(|expr| {
                            let s = S::exp(expr, j);
                            self.statement(j, s)
                        })
                        .collect();
                    let assign = E::bin(BinOp::Eq, target, last, j);
                    let assign = S::exp(assign, j);
                    block.push(self.statement(j, assign));
                    // Match OCaml's `S.block` in
                    // compiler/core/js_pass_flatten.ml:63-77.
                    S::block(&block, j)
                }
                _ => {
                    let e = self.expression(j, expr);
                    j.rekind_stmt(stmt, StmtKind::Exp(e))
                }
            },
            StmtKind::Return(expr) => match j.ek(expr) {
                ExprKind::Cond(test, consequent, alternate) => {
                    // Same predicate preservation as OCaml's Return(Cond)
                    // flatten arm (compiler/core/js_pass_flatten.ml:79-86).
                    let c = S::return_(consequent, j);
                    let c = self.statement(j, c);
                    let a = S::return_(alternate, j);
                    let a = self.statement(j, a);
                    let (c, a) = (j.stmt_list(&[c]), j.stmt_list(&[a]));
                    let loc = j.expr_loc(expr);
                    j.stmt_with(
                        StmtKind::If(test, c, a),
                        crate::js_ir::arena::Cold {
                            comment: cold.comment,
                            source_loc: loc,
                        },
                    )
                }
                ExprKind::Seq(_, _) => {
                    let mut exprs = Vec::new();
                    flatten_sequence_expressions(j, expr, &mut exprs);
                    let last = exprs
                        .pop()
                        .expect("return sequence flattening must produce at least one expression");
                    let mut block: Block = exprs
                        .into_iter()
                        .map(|expr| {
                            let s = S::exp(expr, j);
                            self.statement(j, s)
                        })
                        .collect();
                    block.push(S::return_(last, j));
                    // OCaml passes the flattened block through
                    // `super.statement` (compiler/core/js_pass_flatten.ml:88-96),
                    // which maps every statement once more. That second visit
                    // walks into the predicate of an `If` the first visit
                    // built from `Exp (Cond ...)`, so closures there are
                    // flattened too.
                    let block = S::block(&block, j);
                    map_statement_children(self, j, block)
                }
                _ => {
                    let e = self.expression(j, expr);
                    j.rekind_stmt(stmt, StmtKind::Return(e))
                }
            },
            StmtKind::Block(block) if j.stmts(block).len() == 1 => {
                let inner = j.stmts(block)[0];
                self.statement(j, inner)
            }
            _ => map_statement_children(self, j, stmt),
        }
    }
}

fn flatten_sequence_statements(f: &mut Flatten, j: &mut JsArena, expr: Expr) -> Block {
    let mut exprs = Vec::new();
    flatten_sequence_expressions(j, expr, &mut exprs);
    exprs
        .into_iter()
        .map(|expr| {
            let s = S::exp(expr, j);
            f.statement(j, s)
        })
        .collect()
}

fn flatten_sequence_expressions(j: &mut JsArena, expr: Expr, out: &mut Vec<Expr>) {
    match j.ek(expr) {
        ExprKind::Seq(left, right) => {
            flatten_sequence_expressions(j, left, out);
            flatten_sequence_expressions(j, right, out);
        }
        _ => out.push(expr),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The program `let t = [x, 1]; <body>` after the pass.
    fn after_a_tuple(body: impl FnOnce(&mut JsArena, Ident, Ident) -> Vec<Stmt>) -> String {
        around_a_tuple(|_, _| vec![], body)
    }
    /// The program `<before>; let t = [x, 1]; <body>` after the pass.
    fn around_a_tuple(
        before: impl FnOnce(&mut JsArena, Ident) -> Vec<Stmt>,
        body: impl FnOnce(&mut JsArena, Ident, Ident) -> Vec<Stmt>,
    ) -> String {
        let mut j = JsArena::new();
        let (x, t) = (Ident::create_local("x"), Ident::create_local("t"));
        let items = [E::var(x, &mut j), E::int(1, &mut j)];
        let tuple = E::caml_block(&items, MutableFlag::Immutable, TagInfo::Tuple, &mut j);
        let mut block = before(&mut j, t);
        block.push(S::define(t, Some(tuple), LetKind::Strict, &mut j));
        block.extend(body(&mut j, x, t));
        let mut program = Program::new_in(block, vec![], j);
        let id_gen = IdGenerator::with_start_stamp(Ident::current_local_stamp());
        flatten_and_mark_dead_program(&mut program, &id_gen, &HashSet::new(), false);
        crate::js_ir::printer::print_stmts(&program.arena, &program.block)
    }
    /// `object[index]`.
    fn item(j: &mut JsArena, object: Expr, index: i32) -> Expr {
        let index = E::int(index, j);
        j.expr(ExprKind::ArrayIndex(object, index))
    }
    /// `target = value;`.
    fn write(j: &mut JsArena, target: Expr, value: i32) -> Stmt {
        let value = E::int(value, j);
        let assignment = E::bin(BinOp::Eq, target, value, j);
        S::exp(assignment, j)
    }

    /// js_exp_make.ml:530 reads the target: OCaml writes `x = 2`.
    #[test]
    fn an_item_of_a_literal_is_assigned_and_not_read() {
        let text = after_a_tuple(|j, x, _| {
            let x = E::var(x, j);
            let items = E::list(&[x], j);
            let array = j.expr(ExprKind::Array(items, MutableFlag::Mutable));
            let inner = E::list(&[array], j);
            let nested = j.expr(ExprKind::Array(inner, MutableFlag::Mutable));
            let direct = item(j, array, 0);
            // A read of a literal is its item where it is built.
            let zero = E::int(0, j);
            let object = crate::lambda::js_exp_make::array_index(nested, zero, j);
            let below = item(j, object, 0);
            vec![write(j, direct, 2), write(j, below, 3)]
        });
        assert!(text.contains("[x][0] = 2;"), "{text}");
        assert!(text.contains("[x][0] = 3;"), "{text}");
    }

    /// js_pass_flatten_and_mark_dead.ml:270-289 does so for a variable. Only
    /// the reads of the written item stay, before the write too.
    #[test]
    fn an_item_of_a_bound_literal_is_assigned_and_read_after_it() {
        let text = after_a_tuple(|j, _, t| {
            let t = E::var(t, j);
            let reads = |j: &mut JsArena| {
                [0, 1].map(|index| {
                    let read = item(j, t, index);
                    let f = E::var(Ident::create_persistent("f"), j);
                    let call = E::call(f, &[read], Default::default(), j);
                    S::exp(call, j)
                })
            };
            let mut body = reads(j).to_vec();
            let target = item(j, t, 0);
            body.push(write(j, target, 5));
            body.extend(reads(j));
            body
        });
        assert_eq!(text.matches("f(t[0]);").count(), 2, "{text}");
        assert_eq!(text.matches("f(1);").count(), 2, "{text}");
        assert!(text.contains("t[0] = 5;"), "{text}");
    }

    /// The object of a target is a read, for which OCaml's text is right.
    #[test]
    fn the_object_of_an_assigned_field_is_read() {
        let text = after_a_tuple(|j, _, t| {
            let t = E::var(t, j);
            let object = item(j, t, 0);
            let field = E::static_index(object, "p", None, j);
            vec![write(j, field, 3)]
        });
        assert!(text.contains("x.p = 3;"), "{text}");
    }

    /// What the first run found is not known before its definition in the
    /// second either.
    #[test]
    fn the_second_run_starts_without_the_literals_of_the_first() {
        let text = around_a_tuple(
            |j, t| {
                let t = E::var(t, j);
                let read = item(j, t, 1);
                let f = E::var(Ident::create_persistent("f"), j);
                let call = E::call(f, &[read], Default::default(), j);
                vec![S::exp(call, j)]
            },
            |j, _, t| {
                let t = E::var(t, j);
                let target = item(j, t, 0);
                vec![write(j, target, 5)]
            },
        );
        assert!(text.contains("f(t[1]);"), "{text}");
        assert!(text.contains("t[0] = 5;"), "{text}");
    }

    #[test]
    fn a_range_loop_uses_its_held_variable() {
        // `mark_dead_code` counts the loop's `for_ident` visit as a use
        // (js_pass_flatten_and_mark_dead.ml:44-53).
        let mut program = held_range_loop(call_f);
        mark_dead_code(&mut program);
        let StmtKind::Variable(v) = program.arena.sk(program.block[0]) else { panic!("a declaration") };
        assert_eq!(program.arena.var(v).ident_info.used_stats, UsedStats::Used);
    }

    /// `let {a: <a>, ...rest} = s;` with a use of `<a>` after it, before it,
    /// or nowhere: the field's variable shares the `ident_info` of the
    /// declaration (js_pass_flatten_and_mark_dead.ml:92-100).
    #[test]
    fn a_use_of_a_removed_field_is_a_use_of_its_rest() {
        use crate::ident::IdentFlags;
        use crate::js_ir::RecordRestField;
        use crate::js_ir::build::{exp as E, stmt as S};
        let status = |before: bool, after: bool| {
            let mut j = JsArena::new();
            let ident = |name: &str, stamp| Ident::new(name, stamp, IdentFlags::NONE);
            let source = E::var(ident("s", 1), &mut j);
            let fields = j.rest_id(vec![RecordRestField { label: "a".into(), ident: Some(ident("a", 2)) }]);
            let value = j.expr(ExprKind::RecordRest(fields, source));
            let rest = S::define(ident("rest", 3), Some(value), LetKind::Strict, &mut j);
            let mut read = || {
                let read = E::var(ident("a", 2), &mut j);
                j.stmt(StmtKind::Exp(read))
            };
            let mut block = vec![rest];
            if before { block.insert(0, read()) }
            if after { block.push(read()) }
            let mut program = Program { arena: j, block, exports: vec![], export_set: Default::default(), name_reservations: vec![] };
            mark_dead_code(&mut program);
            let StmtKind::Variable(v) = program.arena.sk(program.block[usize::from(before)]) else { panic!("a declaration") };
            program.arena.var(v).ident_info.used_stats
        };
        assert_eq!([status(false, false), status(false, true), status(true, false)], [UsedStats::DeadNonPure, UsedStats::Used, UsedStats::Used]);
    }

    /// `let i = <start>; for (; i <= 3; ++i) { <effect> }`: the loop's first
    /// value held before it, the body not reading `i`.
    fn held_range_loop(start: impl FnOnce(&mut JsArena) -> Expr) -> Program {
        use crate::ident::IdentFlags;
        use crate::js_ir::ForDirection;
        use crate::js_ir::build::{exp as E, stmt as S};
        let mut j = JsArena::new();
        let i = Ident::new("i", 1, IdentFlags::NONE);
        let start = start(&mut j);
        let declare = S::define(i, Some(start), LetKind::Variable, &mut j);
        let end = E::int(3, &mut j);
        let g = E::var(Ident::new("g", 2, IdentFlags::NONE), &mut j);
        let call = E::call(g, &[], Default::default(), &mut j);
        let effect = j.stmt(StmtKind::Exp(call));
        let range = S::for_range(None, None, end, i, ForDirection::Upto, &[effect], &mut j);
        Program { arena: j, block: vec![declare, range], exports: vec![], export_set: Default::default(), name_reservations: vec![] }
    }

    /// `f()`.
    fn call_f(j: &mut JsArena) -> Expr {
        use crate::js_ir::build::exp as E;
        let f = E::var(Ident::new("f", 3, crate::ident::IdentFlags::NONE), j);
        E::call(f, &[], Default::default(), j)
    }
}
