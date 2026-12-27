//! The code of `%raw` (CHECKER_REWRITE.md 10.24).

use super::super::super::walk::raw::RawCode;
use super::builder::Builder;
use super::{core_type, text};
use crate::parse_arena::{LocIdx, Located};
use crate::parser::ast::{ExpressionDesc as Parsed, StringLoc};
use crate::types::asttypes::ArgLabel;
use crate::types::decl::{ModuleType, SignatureItem, ValueDescription, ValueKind};
use crate::types::path::Path;
use crate::types::type_expr::{TypeArg, TypeDesc, TypeExprRef};
use crate::types::typedtree::{
    ApplyArg, ExpressionDesc, ModuleExpr, ModuleExprDesc, Structure, StructureItem,
    StructureItemDesc, TypedValueDescription,
};
use crate::types::typemod::primitive_description_from_value_decl;
use std::sync::Arc;

impl<'b, 'a: 'b> Builder<'b, 'a> {
    /// The code of a `%raw` of type `ty`: a module with the external, and the call of
    /// it, which the walk typed as one node (`walk::raw::raw_code`). O(the text).
    pub(super) fn raw(
        &mut self,
        module: &StringLoc,
        code: RawCode<'_>,
        ty: TypeExprRef,
    ) -> ExpressionDesc {
        let parsed = self.parsed;
        let argument = parsed.get_expr(code.text);
        let Parsed::Pexp_constant(constant) = &argument.pexp_desc else {
            unreachable!("the code of a raw is a text");
        };
        let Ok((_, constant)) = super::super::super::pattern::literal(parsed, *constant) else {
            unreachable!("the text of a raw is read before the checker");
        };
        let string = self.initial.type_string(self.ctx);
        let constant = ExpressionDesc::Texp_constant(self.constant(constant));
        let text_of = self.node(constant, argument.pexp_loc, string);

        // Of one parameter, also when the code is a function: `new_arrow_simple` would take
        // the parameters of that for the external's, which then has too few arguments.
        let of_external = self.ctx.new_type(TypeDesc::Tarrow {
            args: self.ctx.new_type_args(&[TypeArg::new(ArgLabel::Nolabel, string)]),
            ret: ty,
        });
        let external = code.external;
        let primitive = primitive_description_from_value_decl(
            parsed,
            self.ctx,
            self.initial,
            external.pval_prim.as_ref().expect("a primitive"),
            external.pval_type,
            of_external,
        );
        let value = ValueDescription {
            val_kind: ValueKind::ValPrim(Arc::new(primitive)),
            ..super::regular(of_external)
        };
        let name = text(parsed, external.pval_name);
        let ident = self.ctx.create_ident(name.txt.as_str());
        let module_name = text(parsed, *module);
        let module_ident = self.ctx.create_ident(module_name.txt.as_str());

        let Parsed::Pexp_ident(lid) = &parsed.get_expr(code.called).pexp_desc else {
            unreachable!("the external of a raw is called");
        };
        let path = Path::pdot(Path::pident(module_ident), name.txt.as_str());
        let called = ExpressionDesc::Texp_ident(path, *lid, Arc::new(value.clone()));
        let called = self.node(called, parsed.get_expr(code.called).pexp_loc, of_external);
        let args = self.typed.push_apply_args([ApplyArg {
            label: ArgLabel::Nolabel,
            expression: Some(text_of),
        }]);
        let call = ExpressionDesc::Texp_apply {
            funct: called,
            args,
            partial: false,
            transformed_jsx: false,
        };
        let call = self.node(call, parsed.get_expr(code.call).pexp_loc, ty);

        let item = TypedValueDescription {
            val_id: ident,
            val_name: name,
            val_desc: core_type(self.typed, of_external),
            val_prim: external.pval_prim.clone(),
            val_kind: value.val_kind.clone(),
            val_loc: external.pval_loc,
            val_attributes: external.pval_attributes.clone(),
        };
        let item = StructureItem {
            str_desc: StructureItemDesc::Tstr_primitive(self.typed.push_value_description(item)),
            str_loc: external.pval_loc,
            str_env: self.env,
        };
        let signature = vec![SignatureItem::SigValue(ident, value)];
        let structure = Structure {
            str_items: self.typed.push_structure_items([item]),
            str_type: signature.clone(),
            str_final_env: self.env,
        };
        let structure = self.typed.push_module_expr(ModuleExpr {
            mod_desc: ModuleExprDesc::Tmod_structure(structure),
            mod_loc: LocIdx(0),
            mod_type: ModuleType::MtySignature(Arc::new(signature)),
            mod_env: self.env,
            mod_attributes: Default::default(),
        });
        let name = Located {
            txt: module_name.txt,
            loc: module.loc,
        };
        ExpressionDesc::Texp_letmodule(module_ident, name, structure, call)
    }
}
