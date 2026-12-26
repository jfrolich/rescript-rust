//! The end of a unit's top level in the old lowering: a value used for its
//! effects gives its statements. What `lam_coercion.ml` does with the exports is
//! done on Lambda (`lam_compile_main.rs`, `handle_exports`).

use crate::js_ir::arena::{Block, Expr, ExprKind, JsArena};
use crate::js_ir::build::{expression_has_no_side_effects, stmt as S};
use crate::lambda::TagInfo;

/// Whether the right spine of `Seq`s of `expr` ends in a module-export block.
fn ends_in_module_export(a: &JsArena, mut expr: Expr) -> bool {
    loop {
        match a.ek(expr) {
            ExprKind::CamlBlock(_, _, tag) => {
                return matches!(a.tag(tag), TagInfo::ModuleExport(_));
            }
            ExprKind::Seq(_, right) => expr = right,
            _ => return false,
        }
    }
}

/// The statements of a unit's last value `expr`, used for its effects: those
/// before the export block, or the value itself when it is no such block (after
/// a throw). The block gives nothing: the exports of the unit are read from the
/// program (`module_export` of `lam_compile_main.rs`). O(nodes of the effects),
/// and one step per comma.
pub(crate) fn push_unit_value(j: &mut JsArena, block: &mut Block, mut expr: Expr) {
    if ends_in_module_export(j, expr) {
        while let ExprKind::Seq(left, right) = j.ek(expr) {
            let left = effect_value_without_unit(j, left);
            push_effect_expression(j, block, left);
            expr = right;
        }
    } else {
        let expr = effect_value_without_unit(j, expr);
        push_effect_expression(j, block, expr);
    }
}

/// js_output.ml:64 `block_with_opt_expr`: the statement of a value used for
/// its effect, or nothing for a pure one. The value stays whole: purity is
/// not asked of the operands of a sequence, and `js_pass_flatten` splits it
/// after `S.if_` has seen one statement. A store that was compiled as a value
/// is a pair with `undefined`, and its location goes with the pair
/// (js_stmt_make.ml:47): [`effect_value_without_unit`] is for a store that is
/// compiled for its effect. O(nodes of the value).
pub(crate) fn push_effect_expression(j: &mut JsArena, block: &mut Block, expr: Expr) {
    if expression_has_no_side_effects(j, expr) {
        return;
    }
    push_s_exp(j, block, expr);
}

/// Mirrors OCaml's `S.exp` (js_stmt_make.ml:45-53): keeps pure expressions as
/// `Exp` statements except for literal `Number`/`Undefined` payloads, which
/// are silently dropped (along with the Number/Undefined side of a top-level
/// `Seq`). Use this wherever OCaml would construct `S.exp e` — e.g. the
/// empty-branches reduction inside `S.if_` (js_stmt_make.ml:242), and the
/// all-empty switch collapses.
pub(crate) fn push_s_if_empty(j: &mut JsArena, block: &mut Block, cond: Expr) {
    if matches!(j.ek(cond), ExprKind::Bool(_))
        || expression_has_no_side_effects(j, cond)
    {
        return;
    }
    push_s_exp(j, block, cond);
}

pub(crate) fn push_s_exp(j: &mut JsArena, block: &mut Block, expr: Expr) {
    let trivial =
        |a: &JsArena, e: Expr| matches!(a.ek(e), ExprKind::Number(_) | ExprKind::Undefined { .. });
    match j.ek(expr) {
        ExprKind::Number(_) | ExprKind::Undefined { .. } => {}
        ExprKind::Seq(left, _) if trivial(j, left) => {
            let ExprKind::Seq(_, right) = j.ek(expr) else {
                unreachable!()
            };
            push_s_exp(j, block, right);
        }
        ExprKind::Seq(left, right) if trivial(j, right) => push_s_exp(j, block, left),
        _ => block.push(S::exp(expr, j)),
    }
}

/// lam_compile_primitive.ml:30-36 `ensure_value_unit`: in effect position
/// (`EffectCall Not_tail`) a field or array store is the bare assignment, so
/// the primitive's `with_source_loc` lands on the assignment itself rather
/// than on a `(assignment, undefined)` sequence.
pub(crate) fn effect_value_without_unit(j: &mut JsArena, expr: Expr) -> Expr {
    let ExprKind::Seq(left, right) = j.ek(expr) else {
        return expr;
    };
    let cold = j.expr_cold(expr);
    let Some(loc) = cold.source_loc else {
        return expr;
    };
    if !matches!(j.ek(right), ExprKind::Undefined { is_unit: false })
        || j.expr_loc(left).is_some()
        || !matches!(j.ek(left), ExprKind::Bin(crate::js_ir::BinOp::Eq, _, _))
    {
        return expr;
    }
    let mut left_cold = j.expr_cold(left);
    left_cold.source_loc = Some(loc);
    if left_cold.comment.is_none() {
        left_cold.comment = cold.comment;
    }
    j.with_expr_cold(left, left_cold)
}
