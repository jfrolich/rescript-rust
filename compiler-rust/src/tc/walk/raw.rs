//! The code of `%raw` (CHECKER_REWRITE.md 10.22, decision 137). (R5b-6)

use super::super::decl::variable;
use super::super::graph::NONE;
use super::{ErrorKind, Flow, NONEXPANSIVE, Typed, Walk, Walker};
use crate::parse_arena::{CoreTypeIdx, ExprIdx, ModExprIdx, ParseArena};
use crate::parser::ast::{
    ArgLabel, Constant, CoreTypeDesc, ExpressionDesc, ModuleExprDesc, PrimitiveRepr, StringLoc,
    StructureItemDesc, ValueDescription,
};
use crate::parser::longident::Longident;

/// The primitive of the code of a `%raw`.
const RAW: &str = "#raw_expr";

/// The parts of a `%raw` that is written as [`raw_code`] says.
#[derive(Clone, Copy)]
pub(in crate::tc) struct RawCode<'a> {
    pub external: &'a ValueDescription,
    /// `J.unsafe_expr("..")`, `J.unsafe_expr` and `".."`.
    pub call: ExprIdx,
    pub called: ExprIdx,
    pub text: ExprIdx,
}

/// The parts of a `let module` that is what the pass before the checker makes of
/// `%raw("..")` (compiler/frontend/ast_external_mk.ml:25), `None` for any other:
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
pub(in crate::tc) fn raw_code<'a>(
    arena: &'a ParseArena,
    (module, body, below): &(StringLoc, ModExprIdx, ExprIdx),
) -> Option<RawCode<'a>> {
    let ModuleExprDesc::Pmod_structure(items) = &arena.get_mod_expr(*body).pmod_desc else {
        return None;
    };
    let [item] = &items[..] else {
        return None;
    };
    let StructureItemDesc::Pstr_primitive(value) = &item.pstr_desc else {
        return None;
    };
    let Some(PrimitiveRepr::PrimName(primitive)) = &value.pval_prim else {
        return None;
    };
    let (called, text) = called_with_text(arena, *below, module, &value.pval_name)?;
    let raw = arena.get_string(*primitive) == RAW
        && value.pval_attributes.is_empty()
        && is_any_to_any(arena, value.pval_type);
    raw.then_some(RawCode {
        external: value,
        call: *below,
        called,
        text,
    })
}

/// Whether a type is `_ => _`. O(1).
fn is_any_to_any(arena: &ParseArena, ty: CoreTypeIdx) -> bool {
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

/// `M.f` and the text of an expression that is `M.f("..")`. O(1), and the bytes of the
/// names.
fn called_with_text(
    arena: &ParseArena,
    node: ExprIdx,
    module: &StringLoc,
    function: &StringLoc,
) -> Option<(ExprIdx, ExprIdx)> {
    let expression = arena.get_expr(node);
    let ExpressionDesc::Pexp_apply(apply) = &expression.pexp_desc else {
        return None;
    };
    let called = arena.get_expr(apply.funct);
    let ExpressionDesc::Pexp_ident(path) = &called.pexp_desc else {
        return None;
    };
    let Longident::Ldot(before, name) = arena.get_longident(path.txt) else {
        return None;
    };
    let [(ArgLabel::Nolabel, text)] = arena.apply_args(apply.args) else {
        return None;
    };
    let shape = !apply.partial
        && expression.pexp_attributes.is_empty()
        && called.pexp_attributes.is_empty()
        && matches!(&**before, Longident::Lident(before)
            if arena.get_string(*before) == arena.get_string(module.txt))
        && arena.get_string(*name) == arena.get_string(function.txt)
        && matches!(
            arena.get_expr(*text).pexp_desc,
            ExpressionDesc::Pexp_constant(Constant::String(_))
        );
    shape.then_some((apply.funct, *text))
}

impl<'a> Walker<'a> {
    /// Code of any type: the type of its answer is a variable nobody has seen, so no
    /// unification can fail. `function` says that it is the code of a function, which
    /// does nothing when it is made (`internal.expansive`, whose name says the
    /// opposite, compiler/ml/typecore.ml:2037). One node at most.
    ///
    /// The type `_ => _` of the external is generalized (compiler/ml/typetexp.ml:756),
    /// which forgets the expansions of names without arguments (ctype.ml:519). O(1).
    pub(super) fn raw(&mut self, node: ExprIdx, function: bool, walk: Walk) -> Flow {
        self.annot.c.forget_simple_memo();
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
