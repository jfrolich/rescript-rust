//! The values a unit declares without a body: an external the resolver leaves
//! as written, and `let x: t` of an interface (R5a-9, CHECKER_REWRITE.md
//! 10.23).

use super::super::Stop;
use super::super::decl::bind_declaration;
use super::super::expand::ExpandMode;
use super::super::graph::{ARROW, CONSTR, Ty};
use super::super::scope::{BinderKind, DEPRECATED, Key, Namespace};
use super::super::unify::Checker;
use super::{Scheme, UNUSED, Walker, rules};
use crate::parser::ast::{PrimitiveRepr, ValueDescription};

/// A row of `WalkState::arities` for an external with the scheme `ty`:
/// `Ctype.get_arity` (compiler/ml/ctype.ml:4582-4585), shifted by one, and in
/// bit 0 `prim_from_constructor`: the type is written as a constructor and
/// expands to the arrow. `None` when it is no arrow. One `Checker::expand_head`.
fn arity(c: &mut Checker, ty: Ty) -> Result<Option<u32>, Stop> {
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
    /// `Null_arity_external` (1970-1975) is `Stop::Error`: an external whose
    /// type is no arrow and whose name starts with neither `%` nor `#`.
    ///
    /// Cost: 2 steps, `Annot::transl_type_scheme`, [`arity`] of an external and
    /// one comparison an attribute.
    pub fn declared_value(&mut self, value: &'a ValueDescription, loc: u32) -> Result<(), Stop> {
        #[cfg(test)]
        super::super::steps::tick();
        let ty = self.annot.transl_type_scheme(value.pval_type)?;
        let arena = self.annot.arena;
        let mut kind = BinderKind::Let;
        let mut rule = 0;
        if let Some(PrimitiveRepr::PrimName(primitive)) = &value.pval_prim {
            kind = BinderKind::External;
            let primitive = arena.get_string(*primitive);
            rule = rules::of_primitive(primitive);
            let first = primitive.as_bytes().first();
            let arity = arity(self.annot.c, ty)?;
            if primitive == "%makeref" && arity.is_some_and(|arity| arity >> 1 == 1) {
                rule = rules::MAKE_REF;
            }
            if arity.is_none() && !matches!(first, Some(b'%' | b'#')) {
                return Err(Stop::Error);
            }
            self.w.arities.push(arity.unwrap_or(0));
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
        if value
            .pval_attributes
            .iter()
            .any(|(name, _)| arena.get_string(name.txt) == "deprecated")
        {
            scopes.binders.used[binder.0 as usize] |= DEPRECATED;
        }
        bind_declaration(arena, scopes, binder);
        self.w.exports.push(binder);
        self.set_environment();
        Ok(())
    }
}
