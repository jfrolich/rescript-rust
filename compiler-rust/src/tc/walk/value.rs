//! The values a unit declares without a body: an external, as the frontend
//! resolved it, and `let x: t` of an interface (CHECKER_REWRITE.md 10.23, and
//! 10.25, decisions 180 to 183).

use super::super::Stop;
use super::super::decl::bind_declaration;
use super::super::expand::ExpandMode;
use super::super::graph::{ARROW, CONSTR, Ty};
use super::super::report::read_deprecation;
use super::super::scope::{BinderKind, Key, Namespace, USED, WarningKind};
use super::super::unify::Checker;
use super::{Scheme, UNUSED, Walker, rules};
use crate::binary_ast::ppx::check_resolved_attributes;
use crate::parser::ast::{PrimitiveRepr, ValueDescription};

/// A row of `WalkState::arities` for an external with the scheme `ty`:
/// `Ctype.get_arity` (compiler/ml/ctype.ml:4582-4585), shifted by one, and in
/// bit 0 `prim_from_constructor`: the type is written as a constructor and
/// expands to the arrow. `None` when it is no arrow. One `Checker::expand_head`.
pub(in crate::tc) fn arity(c: &mut Checker, ty: Ty) -> Result<Option<u32>, Stop> {
    let head = c
        .expand_head(ty, ExpandMode::Safe)
        .map_err(|_| Stop::Error)?;
    let head = c.g.nodes[head.0 as usize];
    if head.tag() != ARROW {
        return Ok(None);
    }
    let written = c.g.repr(ty);
    let constructor = c.g.nodes[written.0 as usize].tag() == CONSTR;
    Ok(Some(head.arity() << 1 | u32::from(constructor)))
}

impl<'a> Walker<'a> {
    /// `transl_value_decl env loc valdecl` (compiler/ml/typedecl.ml:1928-2003):
    /// the scheme of the type, and the binder with its unused warning
    /// (`enter_value ~check`, 1990). `loc` is the item's (`val_loc`).
    ///
    /// An external is resolved first (1939): the frontend did it, and what it
    /// found is reported here. `Stop::Error` is, in this order: the name kept for
    /// `@inline` constants, an external the frontend refused, one with an
    /// attribute it may not have, an error of the type, and `Null_arity_external`
    /// (1970-1975): an intrinsic whose type is no arrow and whose name starts
    /// with neither `%` nor `#`.
    ///
    /// An external with a path relative to its unit is a value to the items
    /// after it and to other units (1982; compiler/ml/typemod.ml:1476).
    ///
    /// Cost: 2 steps, `Annot::transl_type_scheme`, [`arity`] of an external, one
    /// comparison an attribute, and of an external with a description
    /// `check_resolved_attributes`: O(its attributes and its type).
    pub fn declared_value(&mut self, value: &'a ValueDescription, loc: u32) -> Result<(), Stop> {
        #[cfg(test)]
        super::super::steps::tick();
        let arena = self.annot.arena;
        // The name of an external that is no value, and whether it is an
        // intrinsic.
        let mut external = None;
        match &value.pval_prim {
            None => {}
            Some(prim) if prim.has_reserved_name(arena) => return Err(Stop::Error),
            Some(PrimitiveRepr::PrimName(name)) => external = Some((arena.get_string(*name), true)),
            Some(PrimitiveRepr::PrimRefused { error, .. }) => {
                let first = self.w.external.len();
                self.w.external.extend_from_slice(error.warnings());
                self.warn_external(first);
                return Err(Stop::Error);
            }
            Some(PrimitiveRepr::PrimInlineConst(_)) => external = Some(("", false)),
            Some(PrimitiveRepr::PrimFfi {
                name,
                spec,
                warnings,
            }) => {
                let first = self.w.external.len();
                self.w
                    .external
                    .extend(warnings.iter().flat_map(|list| list.iter().cloned()));
                let refused = check_resolved_attributes(value, arena, &mut self.w.external);
                self.warn_external(first);
                if refused.is_some() {
                    return Err(Stop::Error);
                }
                if !spec.is_relative(name) {
                    external = Some((name, false));
                }
            }
        }
        let ty = self.annot.transl_type_scheme(value.pval_type)?;
        let mut kind = match value.pval_prim {
            None => BinderKind::Let,
            Some(_) => BinderKind::RelativeExternal,
        };
        let mut rule = 0;
        if let Some((primitive, intrinsic)) = external {
            kind = BinderKind::External;
            rule = rules::of_primitive(primitive);
            let first = primitive.as_bytes().first();
            let arity = arity(self.annot.c, ty)?;
            if primitive == "%makeref" && arity.is_some_and(|arity| arity >> 1 == 1) {
                rule = rules::MAKE_REF;
            }
            if arity.is_none() && intrinsic && !matches!(first, Some(b'%' | b'#')) {
                return Err(Stop::Error);
            }
            if self.in_unit() {
                self.w.arities.push(arity.unwrap_or(0));
            }
        }
        let name = self.name(value.pval_name.txt);
        let scheme = self.w.schemes.len() as u32;
        self.w.schemes.push(Scheme {
            ty,
            template: UNUSED,
        });
        self.w.set_rule(scheme, rule);
        let scopes = &mut *self.annot.scopes;
        let key = Key::new(name, Namespace::Value);
        let binder = scopes.binders.push(key, scheme, loc, kind);
        if kind == BinderKind::RelativeExternal {
            // The inclusion that makes a value of it uses it
            // (compiler/ml/includemod.ml:61).
            scopes.binders.used[binder.0 as usize] |= USED;
        }
        read_deprecation(arena, scopes, binder, &value.pval_attributes)?;
        bind_declaration(arena, scopes, binder);
        if self.in_unit() {
            self.w.exports.push(binder);
            self.w.item_ends.push(self.w.exports.len() as u32);
        }
        self.set_environment();
        Ok(())
    }

    /// The rows of `WalkState::external` from `first` on are warnings, each where
    /// the frontend found it. O(1) a row.
    fn warn_external(&mut self, first: usize) {
        for at in first..self.w.external.len() {
            let said = &self.w.external[at];
            let (loc, number) = (said.loc.0, said.warning.number() as u32);
            let kind = WarningKind::External;
            self.annot.scopes.warn(kind, loc, at as u32, number);
        }
    }
}
