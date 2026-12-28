//! The exceptions a unit declares and names as today's lowering reads them
//! (CHECKER_REWRITE.md 10.24, decision 166).

use super::super::super::decl::{Decls, EXN, MEMBER_MUTABLE, MEMBER_OPTIONAL, MEMBER_RENAMED};
use super::super::super::foreign::ForeignTypes;
use super::super::super::graph::NONE;
use super::super::super::scope::{Binder, BinderKind, Scopes};
use super::super::forms::Missing;
use super::builder::Builder;
use super::{core_type, text, unlocated};
use crate::ident::Ident;
use crate::parse_arena::LocIdx;
use crate::parser::ast::{self, ExtensionConstructorKind};
use crate::types::asttypes::{MutableFlag, PrivateFlag};
use crate::types::decl::{
    ConstructorArguments, ConstructorDescription, ExtStatus, ExtensionConstructor,
    LabelDeclaration, SignatureItem,
};
use crate::types::decl_loc::DeclLoc;
use crate::types::env_lazy::extension_descr;
use crate::types::path::Path;
use crate::types::predef;
use crate::types::typedtree::{
    self, ConstructorArgument, ExtensionConstructorKind as TypedKind, TExtIdx,
};
use std::sync::Arc;

/// By row of `Decls::extensions`: the binder of an exception of the unit, also of a row it
/// has under an alias, or of a predefined one; [`NONE`] for one of another unit. 1 step a
/// binder, and a binary search an exception and a row under an alias. Nothing by the members
/// of the unit: one that reads a record of another unit has a row for each of its labels.
fn binders(scopes: &Scopes, decls: &Decls) -> Vec<u32> {
    #[cfg(test)]
    let tick = crate::tc::steps::tick;
    #[cfg(not(test))]
    let tick = || ();
    let binders = &scopes.binders;
    let mut found = vec![NONE; decls.extensions.len()];
    for (binder, kind) in binders.kind.iter().enumerate() {
        tick();
        if *kind == BinderKind::Extension {
            found[decls.extension(binders.payload[binder])] = binder as u32;
        }
    }
    for &[row, declared, _] in &decls.aliased_exceptions {
        tick();
        found[decls.extension(row)] = found[decls.extension(declared)];
    }
    found
}

/// [`Missing::UnknownException`] when a row of an exception leads neither to a binder nor to
/// another unit: [`Builder::exception`] could not name it. O(1) for a unit that names none
/// but predefined ones; else [`binders`], and 1 step and a binary search an exception.
pub(in crate::tc) fn missing(
    scopes: &Scopes,
    decls: &Decls,
    foreign: &ForeignTypes,
) -> Option<Missing> {
    debug_assert!(
        (0..decls.members.len() as u32)
            .filter(|&member| decls.is_extension(member))
            .eq(decls.extensions.iter().copied()),
        "a row of an exception is not in `Decls::extensions`"
    );
    let kept = decls.kept.extensions as usize;
    if decls.extensions.len() == kept {
        return None;
    }
    let known = binders(scopes, decls);
    let unknown = decls
        .extensions
        .iter()
        .zip(known)
        .skip(kept)
        .any(|(&member, binder)| {
            #[cfg(test)]
            crate::tc::steps::tick();
            binder == NONE && foreign.exception_of(member).is_none()
        });
    unknown.then_some(Missing::UnknownException)
}

impl<'b, 'a: 'b> Builder<'b, 'a> {
    /// The binder of the exception `member`, also of a row it has under an alias, or `None`
    /// for one of another unit. A binary search; the first time [`binders`].
    fn exception_binder(&mut self, member: u32) -> Option<Binder> {
        if self.exceptions.is_empty() {
            let binders = binders(self.held.scopes, self.held.decls);
            self.exceptions = binders.into_iter().map(|at| (at, 0, None)).collect();
        }
        let binder = self.exceptions[self.held.decls.extension(member)].0;
        (binder != NONE).then_some(Binder(binder))
    }

    /// The path an exception is written by, with the aliases in it: a match compares the
    /// paths (`Path.same`, compiler/ml/types.ml:301), so `E` and `A.E` are two cases of it
    /// though they are one exception. [`Builder::exception_binder`], then
    /// [`Builder::through_alias`] for one found through an alias of the unit, else for one of
    /// the unit [`Builder::own_path`] and `Types::exception_path` for one that is not. A
    /// binary search.
    fn exception_path(&mut self, member: u32) -> Path {
        let binder = self.exception_binder(member);
        let foreign = self.held.foreign;
        if let Some(binder) = binder
            && binder.0 >= self.held.scopes.frozen.binders
        {
            let aliased = &self.held.decls.aliased_exceptions;
            let Ok(at) = aliased.binary_search_by_key(&member, |row| row[0]) else {
                return self.own_path(binder);
            };
            let module = self.through_alias(aliased[at][2]);
            let module = module.expect("an exception of the unit is behind an alias of it");
            let position = self.position(binder);
            return Path::pdot_pos(module, self.types.ident(binder).name(), position);
        }
        if binder.is_none()
            && let Some(row) = foreign.exception_of(member)
            && let Some(module) = self.through_alias(row.instance)
        {
            let position = self.types.exception_position(row);
            let name = self.held.decls.members[member as usize].name;
            return Path::pdot_pos(module, self.held.scopes.names.text(name), position);
        }
        let name = self.held.decls.members[member as usize].name;
        self.types.exception_path(binder, member, name)
    }

    /// `Datarepr.extension_descr` (compiler/ml/datarepr.ml:190-214) of the exception
    /// `member`. Its location and its attributes nobody reads after the checker.
    /// A binary search; the first time, and for one of the unit the first time after a module has
    /// ended, [`Builder::exception_path`], 1 step an argument and `Types::convert`.
    pub(super) fn exception(&mut self, member: u32) -> Arc<ConstructorDescription> {
        let at = self.held.decls.extension(member);
        if let Some((binder, ended, Some(known))) = self.exceptions.get(at)
            && (*binder == NONE || *ended == self.ended)
        {
            return known.clone();
        }
        let path = self.exception_path(member);
        let declared = self.unpublished(member);
        let exn = predef::path_exn();
        let description = extension_descr(path, path.last(), &declared, exn, self.ctx);
        let description = Arc::new(description);
        let row = &mut self.exceptions[at];
        (row.1, row.2) = (self.ended, Some(description.clone()));
        description
    }

    /// The inline record of an exception has the path of the exception
    /// (compiler/ml/datarepr.ml:218-226), as the unit's own structure writes it. Before
    /// the first type is made. 1 step such an exception and [`Builder::exception_path`].
    pub(super) fn name_exception_records(&mut self) {
        let decls = self.held.decls;
        for &[record, member, owner] in &decls.inlined {
            #[cfg(test)]
            crate::tc::steps::tick();
            if owner == EXN {
                let path = self.exception_path(member);
                self.types.name_type(record, path);
            }
        }
    }

    /// The arguments of the exception `member`, or the fields of its inline record. 1 step
    /// each and `Types::convert`.
    fn exception_arguments(&mut self, member: u32) -> ConstructorArguments {
        let decls = self.held.decls;
        let (types, fields) = self.types.declared_types(member);
        let mut args = Vec::with_capacity(types.len());
        for &ty in &decls.types[types] {
            #[cfg(test)]
            crate::tc::steps::tick();
            args.push(self.types.convert(ty));
        }
        if !fields {
            return ConstructorArguments::CstrTuple(args);
        }
        let record = decls.rows[self.types.inline_type(member) as usize];
        let text = |name| self.held.scopes.names.text(name);
        let labels = args.into_iter().zip(record.members..).map(|(ty, label)| {
            let row = decls.members[label as usize];
            let renamed = row.flags & MEMBER_RENAMED != 0;
            LabelDeclaration {
                ld_id: self.ctx.create_ident(text(row.name)),
                ld_runtime_name: renamed.then(|| text(decls.runtime_name(label)).to_string()),
                ld_mutable: match row.flags & MEMBER_MUTABLE {
                    0 => MutableFlag::Immutable,
                    _ => MutableFlag::Mutable,
                },
                ld_optional: row.flags & MEMBER_OPTIONAL != 0,
                ld_type: ty,
                ld_loc: DeclLoc::none(),
                ld_attributes: Vec::new(),
            }
        });
        ConstructorArguments::CstrRecord(labels.collect())
    }

    /// The exception `binder` of the unit, the row `member`, that nothing publishes. 1 step an
    /// argument and `Types::convert`.
    pub(super) fn unpublished_exception(&mut self, binder: Binder, member: u32) -> SignatureItem {
        let ident = self.types.ident(binder);
        let declared = self.unpublished(member);
        SignatureItem::SigTypext(ident, declared, ExtStatus::TextException)
    }

    /// The exception `member` of a `let exception`, which nothing publishes.
    /// [`Builder::extension`].
    pub(super) fn local_exception(
        &mut self,
        tree: &ast::ExtensionConstructor,
        member: u32,
    ) -> TExtIdx {
        let binder = self.exception_binder(member).expect("of the unit");
        let ident = self.types.ident(binder);
        let declared = self.unpublished(member);
        self.extension(tree, ident, member, declared)
    }

    fn unpublished(&mut self, member: u32) -> ExtensionConstructor {
        ExtensionConstructor {
            ext_type_path: predef::path_exn(),
            ext_type_params: Vec::new(),
            ext_args: self.exception_arguments(member),
            ext_ret_type: None,
            ext_private: PrivateFlag::Public,
            ext_loc: DeclLoc::none(),
            ext_attributes: Vec::new(),
            ext_is_exception: true,
        }
    }

    /// The declaration `tree` of the exception `member`, `ident`, whose types are those of
    /// `declared` (`transl_exception`, compiler/ml/typedecl.ml:1898-1918). 1 step an
    /// argument; of `exception F = E` a binary search and [`Builder::exception_path`] of `E`.
    pub(super) fn extension(
        &mut self,
        tree: &ast::ExtensionConstructor,
        ident: Ident,
        member: u32,
        declared: ExtensionConstructor,
    ) -> TExtIdx {
        let kind = match &tree.pext_kind {
            ExtensionConstructorKind::Pext_rebind(lid) => {
                let rebinds = &self.held.w.rows.rebinds;
                let at = rebinds.binary_search_by_key(&member, |row| row[0]);
                let [_, source, _] = rebinds[at.expect("a row a rebinding")];
                TypedKind::Text_rebind(self.exception_path(source), *lid)
            }
            ExtensionConstructorKind::Pext_decl(..) => {
                let args = match &declared.ext_args {
                    ConstructorArguments::CstrTuple(args) => {
                        let args = args.iter().map(|&ty| core_type(self.typed, ty));
                        let args: Vec<_> = args.collect();
                        ConstructorArgument::Cstr_tuple(self.typed.push_core_type_list(&args))
                    }
                    ConstructorArguments::CstrRecord(labels) => {
                        let labels = labels.iter().map(|label| typedtree::LabelDeclaration {
                            ld_id: label.ld_id,
                            ld_name: unlocated(label.ld_id),
                            ld_runtime_name: label.ld_runtime_name.clone(),
                            ld_mutable: match label.ld_mutable {
                                MutableFlag::Mutable => ast::MutableFlag::Mutable,
                                MutableFlag::Immutable => ast::MutableFlag::Immutable,
                            },
                            ld_optional: label.ld_optional,
                            ld_type: core_type(self.typed, label.ld_type),
                            ld_loc: LocIdx(0),
                            ld_attributes: ast::Attributes::EMPTY,
                        });
                        ConstructorArgument::Cstr_record(labels.collect())
                    }
                };
                TypedKind::Text_decl(args, None)
            }
        };
        self.typed
            .push_extension_constructor(typedtree::ExtensionConstructor {
                ext_id: ident,
                ext_name: text(self.parsed, tree.pext_name),
                ext_type: declared,
                ext_kind: kind,
                ext_loc: tree.pext_loc,
                ext_attributes: tree.pext_attributes.clone(),
            })
    }
}
