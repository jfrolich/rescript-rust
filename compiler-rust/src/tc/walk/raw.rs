//! The code of `%raw` (CHECKER_REWRITE.md 10.22, decision 137). (R5b-6)

use super::super::decl::variable;
use super::super::graph::NONE;
use super::{ErrorKind, Flow, NONEXPANSIVE, Typed, Walk, Walker};
use crate::parse_arena::{CoreTypeIdx, ExprIdx, ModExprIdx};
use crate::parser::ast::{
    ArgLabel, Constant, CoreTypeDesc, ExpressionDesc, ModuleExprDesc, PrimitiveRepr, StringLoc,
    StructureItemDesc,
};
use crate::parser::longident::Longident;

/// The primitive of the code of a `%raw`.
const RAW: &str = "#raw_expr";

impl<'a> Walker<'a> {
    /// Whether the `let module` of these parts is what the pass before the checker
    /// makes of `%raw("..")` (compiler/frontend/ast_external_mk.ml:25):
    ///
    /// ```text
    /// {
    ///   module J = {external unsafe_expr: _ => _ = "#raw_expr"}
    ///   J.unsafe_expr("..")
    /// }
    /// ```
    ///
    /// The external's primitive and the whole shape are asked for, and that the names
    /// are the same twice, not which they are. So a program that writes this itself
    /// has the same type; one whose module has more, or an external with another
    /// type or primitive, is an ordinary `let module`; and a module `J` around it is
    /// not asked for anything. O(1).
    pub(super) fn is_raw(&self, module: &StringLoc, body: ModExprIdx, below: ExprIdx) -> bool {
        let arena = self.annot.arena;
        let ModuleExprDesc::Pmod_structure(items) = &arena.get_mod_expr(body).pmod_desc else {
            return false;
        };
        let [item] = &items[..] else {
            return false;
        };
        let StructureItemDesc::Pstr_primitive(value) = &item.pstr_desc else {
            return false;
        };
        let Some(PrimitiveRepr::PrimName(primitive)) = &value.pval_prim else {
            return false;
        };
        arena.get_string(*primitive) == RAW
            && value.pval_attributes.is_empty()
            && self.is_any_to_any(value.pval_type)
            && self.calls_with_text(below, module, &value.pval_name)
    }

    /// Whether a type is `_ => _`. O(1).
    fn is_any_to_any(&self, ty: CoreTypeIdx) -> bool {
        let arena = self.annot.arena;
        let any = |ty: CoreTypeIdx| {
            let ty = arena.get_core_type(ty);
            matches!(ty.ptyp_desc, CoreTypeDesc::Ptyp_any) && ty.ptyp_attributes.is_empty()
        };
        let ty = arena.get_core_type(ty);
        match &ty.ptyp_desc {
            CoreTypeDesc::Ptyp_arrow(arrow) => {
                let parameter = &arrow.0;
                parameter.lbl.is_nolabel()
                    && parameter.fixed.is_none()
                    && any(parameter.typ)
                    && any(arrow.1)
            }
            _ => false,
        }
    }

    /// Whether an expression is `M.f("..")`. O(1), and the bytes of the names.
    fn calls_with_text(&self, node: ExprIdx, module: &StringLoc, function: &StringLoc) -> bool {
        let arena = self.annot.arena;
        let expression = arena.get_expr(node);
        let ExpressionDesc::Pexp_apply(apply) = &expression.pexp_desc else {
            return false;
        };
        let called = arena.get_expr(apply.funct);
        let ExpressionDesc::Pexp_ident(path) = &called.pexp_desc else {
            return false;
        };
        let Longident::Ldot(before, name) = arena.get_longident(path.txt) else {
            return false;
        };
        let [(ArgLabel::Nolabel, text)] = arena.apply_args(apply.args) else {
            return false;
        };
        !apply.partial
            && expression.pexp_attributes.is_empty()
            && called.pexp_attributes.is_empty()
            && matches!(&**before, Longident::Lident(before)
                if arena.get_string(*before) == arena.get_string(module.txt))
            && arena.get_string(*name) == arena.get_string(function.txt)
            && matches!(
                arena.get_expr(*text).pexp_desc,
                ExpressionDesc::Pexp_constant(Constant::String(_))
            )
    }

    /// Code of any type: the type of its answer is a variable nobody has seen, so no
    /// unification can fail. `function` says that it is the code of a function, which
    /// does nothing when it is made (`internal.expansive`, whose name says the
    /// opposite, compiler/ml/typecore.ml:2037). One node at most.
    pub(super) fn raw(&mut self, node: ExprIdx, function: bool, walk: Walk) -> Flow {
        self.w.rows.unbridged = true;
        let ty = match walk.expected.0 {
            NONE => variable(&mut self.annot.c.g),
            _ => self.instance_of(walk.expected),
        };
        let flags = if function { NONEXPANSIVE } else { 0 };
        self.done(node, Typed { ty, flags }, NONE)
    }

    /// The pass before the checker rewrites `%raw`, `%todo` and a regular expression;
    /// one that is met here is `Uninterpreted extension` (3820-3827). O(1).
    #[cold]
    pub(super) fn uninterpreted(&mut self, loc: u32) -> super::Stop {
        self.refuse(ErrorKind::Uninterpreted, loc, NONE)
    }
}
