//! A derived item as today's lowering reads it: the rows of `tc::derived` in the tables
//! of `types::derived`, which `Tstr_derived` names (R6g, CHECKER_REWRITE.md 10.26,
//! decision 231).

use super::super::super::scope;
use super::builder::Builder;
use crate::binary_ast::derive::plan::{BindingIdx, DerivedIdx, Obligation, ObligationIdx, Span};
use crate::parser::ast::ExpressionDesc;
use crate::types::decl::ValueKind;
use crate::types::derived::{Bound, Resolved};
use crate::types::typecore::convert_constant;

impl<'b, 'a: 'b> Builder<'b, 'a> {
    /// Fill the tables for an item. 1 step an obligation, a binding and an argument of a
    /// constructor, and what `Builder::value`, `Types::convert` and the descriptions cost.
    pub(super) fn derived(&mut self, idx: DerivedIdx) {
        let plans = self.parsed.plans();
        self.typed.derived.reserve(plans);
        let item = plans.item(idx);
        let mut obligations = Span { start: 0, len: 0 };
        for (at, binding) in item.bindings.range().zip(plans.bindings(item)) {
            #[cfg(test)]
            crate::tc::steps::tick();
            for at in binding.obligations.range() {
                #[cfg(test)]
                crate::tc::steps::tick();
                self.discharged(
                    ObligationIdx(at as u32),
                    plans.obligation(ObligationIdx(at as u32)),
                );
            }
            // They follow each other.
            if obligations.len == 0 {
                obligations.start = binding.obligations.start;
            }
            obligations.len += binding.obligations.len;
            let binder = self.held.w.derived.bindings[at];
            let scheme = self.held.scopes.binders.payload[binder.0 as usize];
            let bound = Bound {
                ident: self.types.ident(binder),
                ty: self.types.convert(self.held.w.schemes[scheme as usize].ty),
                env: self.env,
                obligations: binding.obligations,
            };
            self.typed.derived.set_bound(BindingIdx(at as u32), bound);
        }
        self.typed.derived.set_item(idx, item.bindings, obligations);
    }

    /// What one obligation resolved to.
    fn discharged(&mut self, idx: ObligationIdx, obligation: Obligation) {
        let row = self.held.w.derived.obligations[idx.index()];
        let resolved = match obligation {
            Obligation::Equal { .. } | Obligation::NotJsonIdentity { .. } => Resolved::Equation,
            Obligation::Value { name, .. } => {
                let (path, description) = self.value(scope::Resolved(row.resolved), name);
                let instance = self.types.convert(row.ty);
                if let ValueKind::ValPrim(_) = description.val_kind {
                    self.typed.derived.set_primitive(idx, description);
                }
                Resolved::Value { path, instance }
            }
            Obligation::Type { .. } => Resolved::Type(self.types.path(row.resolved)),
            // The record has no parameters, so the types of the declaration are those of
            // the use.
            Obligation::Label { .. } => {
                let label = self.label(row.resolved);
                self.typed.derived.push_label(label)
            }
            Obligation::Constructor { args, .. } => {
                let description = self.constructor(row.resolved);
                let res = self.types.convert(row.ty);
                let first = row.types as usize;
                let held = &self.held.w.derived.types[first..first + usize::from(args)];
                let mut types = Vec::with_capacity(held.len());
                for &ty in held {
                    #[cfg(test)]
                    crate::tc::steps::tick();
                    types.push(self.types.convert(ty));
                }
                self.typed
                    .derived
                    .push_constructor(description, &types, res)
            }
            Obligation::Literal { expr, .. } => {
                let expr = self.parsed.get_expanded_expr(expr);
                let ExpressionDesc::Pexp_constant(constant) = &expr.pexp_desc else {
                    unreachable!("the obligation held")
                };
                let constant = convert_constant(constant, expr.pexp_loc, self.parsed)
                    .unwrap_or_else(|_| unreachable!("the obligation held"));
                self.typed.derived.push_constant(constant)
            }
        };
        self.typed.derived.set_resolved(idx, resolved);
    }
}
