//! `async` functions and `await` as the rest of the compile reads them (R5c,
//! CHECKER_REWRITE.md 10.24, decision 166): calls of two externals of the runtime, which
//! OCaml's front end writes (compiler/ml/ast_async.ml:8, ast_await.ml:5) and the walk only
//! asks the unit of (decision 134).

use super::super::super::graph::NONE;
use super::super::super::scope::Scopes;
use super::super::super::segment::{ExportKind, Segment};
use super::super::to_old::Externals;
use super::builder::Builder;
use crate::ident::Ident;
use crate::parse_arena::{ExprIdx, LocIdx, Located};
use crate::parser::ast::{ExpressionDesc as Parsed, FunParam, PatternDesc, ValueBinding};
use crate::types::asttypes::ArgLabel;
use crate::types::decl::{ValueDescription, ValueKind};
use crate::types::path::{NOPOS, Path};
use crate::types::predef::path_promise;
use crate::types::type_expr::{TypeArg, TypeDesc, TypeExprRef};
use crate::types::typedtree::{ApplyArg, ExpressionDesc, TExprIdx};
use std::sync::Arc;

const UNIT: &str = "Primitive_promise";

/// One of the two.
#[derive(Clone, Copy)]
pub(super) enum Primitive {
    Async,
    Await,
}

impl Primitive {
    fn name(self) -> &'static str {
        match self {
            Primitive::Async => "unsafe_async",
            Primitive::Await => "unsafe_await",
        }
    }
}

/// The row of `primitive` in the segment of its unit, which the walk has read. `None` when
/// that unit has no external of the name. 1 step a unit read and a value of that unit.
fn find(scopes: &Scopes, primitive: Primitive) -> Option<(&Segment, u32)> {
    let read = scopes.read_units.iter().copied();
    let mut units = read.inspect(|_| tick());
    let unit = units.find(|&unit| scopes.names.text(scopes.units[unit as usize].name) == UNIT)?;
    let segment = &*scopes.units[unit as usize].segment;
    let root = segment.children.first()?;
    let items = &segment.items[root.start as usize..(root.start + root.len) as usize];
    let mut items = items.iter().inspect(|_| tick());
    let value = items.find(|item| {
        item.kind == ExportKind::Value && segment.text(item.name) == primitive.name()
    })?;
    let row = segment.signature.values[value.payload as usize].primitive;
    (row != NONE).then_some((segment, row))
}

#[inline]
fn tick() {
    #[cfg(test)]
    crate::tc::steps::tick();
}

/// Whether both have a tree. The cost of [`find`].
pub(super) fn known(scopes: &Scopes) -> bool {
    [Primitive::Async, Primitive::Await]
        .iter()
        .all(|&primitive| find(scopes, primitive).is_some())
}

impl<'b, 'a: 'b> Builder<'b, 'a> {
    /// `await operand`, whose type is `ty`. The call stands where `operand` does, and an
    /// attribute of the `await` is nobody's (compiler/ml/ast_await.ml:1-7). O(1).
    pub(super) fn awaited(
        &mut self,
        source: ExprIdx,
        operand: TExprIdx,
        ty: TypeExprRef,
    ) -> TExprIdx {
        let source = self.parsed.get_expanded_expr(source);
        let loc = match &source.pexp_desc {
            // Of an `await` in it, where that one's operand does.
            Parsed::Pexp_await(_) => self.typed.expr(operand).exp_loc,
            _ => source.pexp_loc,
        };
        let lid = Located {
            txt: self.parsed.promise_await_lident(),
            loc: self.parsed.ghost_location(loc),
        };
        self.promise_call(Primitive::Await, lid, operand, ty)
    }

    /// The body of an `async` function, at the pattern of its first parameter
    /// (compiler/ml/ast_async.ml:17-31), which with a default is the variable made for it.
    /// O(1).
    pub(super) fn async_body(
        &mut self,
        first: &FunParam,
        prepared: Option<&(FunParam, Option<ValueBinding>)>,
        body: TExprIdx,
    ) -> TExprIdx {
        let pattern = match first.p_default {
            None => first.p_pat,
            Some(_) => prepared.expect("prepared before the walk").0.p_pat,
        };
        let pattern = self.parsed.get_pat(pattern);
        let loc = match &pattern.ppat_desc {
            PatternDesc::Ppat_var(name) => name.loc,
            _ => pattern.ppat_loc,
        };
        let lid = Located {
            txt: self.parsed.promise_async_lident(),
            loc,
        };
        let ty = self.typed.expr(body).exp_type;
        let promise = self.ctx.new_predef_constr(path_promise(), vec![ty]);
        self.promise_call(Primitive::Async, lid, body, promise)
    }

    /// The call `lid(operand)` of type `ty`. O(1), and once a unit [`find`] of each.
    fn promise_call(
        &mut self,
        primitive: Primitive,
        lid: Located<crate::parse_arena::LidentIdx>,
        operand: TExprIdx,
        ty: TypeExprRef,
    ) -> TExprIdx {
        let loc: LocIdx = lid.loc;
        let argument = self.typed.expr(operand).exp_type;
        let arrow = self.ctx.new_type(TypeDesc::Tarrow {
            args: self
                .ctx
                .new_type_args_from([TypeArg::new(ArgLabel::Nolabel, argument)]),
            ret: ty,
        });
        let known = self.promises[primitive as usize].clone();
        let value = known.unwrap_or_else(|| {
            let (segment, row) = find(self.held.scopes, primitive).expect("`promises::known`");
            let external = Externals::new(segment).primitive(row);
            let value = Arc::new(ValueDescription {
                val_kind: ValueKind::ValPrim(Arc::new(external)),
                ..super::regular(arrow)
            });
            self.promises[primitive as usize] = Some(value.clone());
            value
        });
        let unit = Path::pident(Ident::create_persistent(UNIT));
        let path = Path::pdot_pos(unit, primitive.name(), NOPOS);
        let funct = self.node(ExpressionDesc::Texp_ident(path, lid, value), loc, arrow);
        let args = self.typed.push_apply_args([ApplyArg {
            label: ArgLabel::Nolabel,
            expression: Some(operand),
        }]);
        let call = ExpressionDesc::Texp_apply {
            funct,
            args,
            partial: false,
            transformed_jsx: false,
        };
        self.node(call, loc, ty)
    }
}
