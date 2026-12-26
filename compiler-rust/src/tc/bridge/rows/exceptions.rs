//! The exceptions of a unit, and the code of `%raw`, as today's lowering reads them
//! (CHECKER_REWRITE.md 10.24, decision 166). (R5b-6)

use super::super::super::graph::NONE;
use super::super::super::scope::{Binder, BinderKind};
use super::super::super::walk::raw::RawCode;
use super::builder::Builder;
use super::{core_type, text};
use crate::parse_arena::{LocIdx, Located};
use crate::parser::ast::{ExpressionDesc as Parsed, ExtensionConstructorKind, StringLoc};
use crate::types::asttypes::{ArgLabel, PrivateFlag};
use crate::types::decl::{
    ConstructorArguments, ConstructorDescription, ConstructorKind, ExtensionConstructor,
    ModuleType, SignatureItem, ValueDescription, ValueKind,
};
use crate::types::decl_loc::DeclLoc;
use crate::types::path::Path;
use crate::types::predef;
use crate::types::type_expr::TypeExprRef;
use crate::types::typedtree::{
    self, ApplyArg, ConstructorArgument, ExpressionDesc, ExtensionConstructorKind as TypedKind,
    ModuleExpr, ModuleExprDesc, Structure, StructureItem, StructureItemDesc, TExtIdx,
    TypedValueDescription,
};
use crate::types::typemod::primitive_description_from_value_decl;
use std::sync::Arc;

impl<'b, 'a: 'b> Builder<'b, 'a> {
    /// The binder of the exception `member`, of this unit or a predefined one. O(1); the
    /// first time a fill of a table by member and 1 step a binder.
    fn exception_binder(&mut self, member: u32) -> Binder {
        if self.exceptions.is_empty() {
            let binders = &self.held.scopes.binders;
            self.exceptions = vec![(NONE, None); self.held.decls.members.len()];
            for (binder, kind) in binders.kind.iter().enumerate() {
                #[cfg(test)]
                crate::tc::steps::tick();
                if *kind == BinderKind::Extension {
                    self.exceptions[binders.payload[binder] as usize].0 = binder as u32;
                }
            }
        }
        let binder = self.exceptions[member as usize].0;
        debug_assert_ne!(binder, NONE, "an exception of another unit");
        Binder(binder)
    }

    /// `Datarepr.extension_descr` (compiler/ml/datarepr.ml:190-214) of the exception
    /// `member`. Its location and its attributes nobody reads after the checker.
    /// [`Builder::exception_binder`]; the first time 1 step an argument and
    /// `Types::convert`.
    pub(super) fn exception(&mut self, member: u32) -> Arc<ConstructorDescription> {
        let binder = self.exception_binder(member);
        if let Some(known) = &self.exceptions[member as usize].1 {
            return known.clone();
        }
        let args = self.exception_arguments(member);
        let path = self.types.exception_path(binder);
        let description = Arc::new(ConstructorDescription {
            cstr_name: path.last().to_string(),
            cstr_res: (self.ctx).new_generic_predef_constr(predef::path_exn(), vec![]),
            cstr_existentials: Vec::new(),
            cstr_arity: args.len() as i32,
            cstr_args: args,
            cstr_kind: ConstructorKind::Extension(path),
            cstr_generalized: false,
            cstr_private: PrivateFlag::Public,
            cstr_loc: DeclLoc::none(),
            cstr_attributes: Vec::new(),
            cstr_inlined: None,
        });
        self.exceptions[member as usize].1 = Some(description.clone());
        description
    }

    fn exception_arguments(&mut self, member: u32) -> Vec<TypeExprRef> {
        let decls = self.held.decls;
        let types = decls.members[member as usize].types();
        let mut args = Vec::with_capacity(types.len());
        for &ty in &decls.types[types] {
            #[cfg(test)]
            crate::tc::steps::tick();
            args.push(self.types.convert(ty));
        }
        args
    }

    /// The exception `member` of a `let exception`, which nothing publishes.
    /// [`Builder::extension`].
    pub(super) fn local_exception(
        &mut self,
        tree: &crate::parser::ast::ExtensionConstructor,
        member: u32,
    ) -> TExtIdx {
        let args = self.exception_arguments(member);
        let declared = ExtensionConstructor {
            ext_type_path: predef::path_exn(),
            ext_type_params: Vec::new(),
            ext_args: ConstructorArguments::CstrTuple(args),
            ext_ret_type: None,
            ext_private: PrivateFlag::Public,
            ext_loc: DeclLoc::none(),
            ext_attributes: Vec::new(),
            ext_is_exception: true,
        };
        self.extension(tree, member, declared)
    }

    /// The declaration `tree` of the exception `member`, whose types are those of
    /// `declared` (`transl_exception`, compiler/ml/typedecl.ml:1898-1918). 1 step an
    /// argument; of `exception F = E` a binary search and [`Builder::exception`] of `E`.
    pub(super) fn extension(
        &mut self,
        tree: &crate::parser::ast::ExtensionConstructor,
        member: u32,
        declared: ExtensionConstructor,
    ) -> TExtIdx {
        let kind = match &tree.pext_kind {
            ExtensionConstructorKind::Pext_rebind(lid) => {
                let rebinds = &self.held.w.rows.rebinds;
                let at = rebinds.binary_search_by_key(&member, |row| row[0]);
                let [_, source, _] = rebinds[at.expect("a row a rebinding")];
                let source = self.exception_binder(source);
                TypedKind::Text_rebind(self.types.exception_path(source), *lid)
            }
            ExtensionConstructorKind::Pext_decl(..) => {
                let ConstructorArguments::CstrTuple(args) = &declared.ext_args else {
                    unreachable!("the walk declined an inline record");
                };
                let args: Vec<_> = args.iter().map(|&ty| core_type(self.typed, ty)).collect();
                let args = self.typed.push_core_type_list(&args);
                TypedKind::Text_decl(ConstructorArgument::Cstr_tuple(args), None)
            }
        };
        let binder = self.exception_binder(member);
        self.typed
            .push_extension_constructor(typedtree::ExtensionConstructor {
                ext_id: self.types.ident(binder),
                ext_name: text(self.parsed, tree.pext_name),
                ext_type: declared,
                ext_kind: kind,
                ext_loc: tree.pext_loc,
                ext_attributes: tree.pext_attributes.clone(),
            })
    }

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

        let of_external = self.ctx.new_arrow_simple(string, ty);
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
