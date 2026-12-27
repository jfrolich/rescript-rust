//! `async` functions and `await` (CHECKER_REWRITE.md 10.22, decision 134). (R5b-6)

use super::super::decl::{predefined_index, variable};
use super::super::graph::{NONE, Ty};
use super::super::name_table::Name;
use super::super::names::{PathError, PathErrorKind};
use super::super::pattern::constructor;
use super::super::scope::{Namespace, ResolvedKind};
use super::super::{Declined, Stop};
use super::rows::PromiseRow;
use super::{ErrorKind, Flow, FrameKind, Typed, Walk, Walker};
use crate::parse_arena::{ExprIdx, PatIdx};
use crate::parser::ast::ExpressionDesc;

const PROMISE: u32 = predefined_index("promise");

impl<'a> Walker<'a> {
    /// The unit whose `unsafe_async: 'a => promise<'a>` and `unsafe_await:
    /// promise<'a> => 'a` OCaml's checker is given (compiler/ml/ast_async.ml:8,
    /// ast_await.ml:5) is looked up as any name is, so that the unit depends on it;
    /// without such a unit that is an error at `loc`, where the call stands. A module
    /// of the program by that name declines. `Scopes::lookup_path` of one component.
    fn promise_unit(&mut self, loc: u32) -> Result<(), Stop> {
        let annot = &mut self.annot;
        let name = [Name(annot.st.promise_unit)];
        let modules = &mut annot.st.modules;
        let found = annot
            .scopes
            .lookup_path(Namespace::Module, &name, modules, annot.units);
        match found.map(|found| found.item.kind()) {
            Ok(ResolvedKind::Unit(_)) => Ok(()),
            // A module of the unit, or of one it opens.
            Ok(ResolvedKind::Binder(_) | ResolvedKind::Import(_)) => {
                Err(Stop::Declined(Declined::Module))
            }
            Err(_unbound) => {
                let error = PathError {
                    kind: PathErrorKind::UnboundModule,
                    component: 0,
                };
                Err(self.refuse(ErrorKind::UnboundModule, loc, error.word()))
            }
        }
    }

    /// `promise<ty>` at the current level. One node.
    pub(super) fn promise(&mut self, ty: Ty) -> Ty {
        constructor(&mut self.annot.c.g, PROMISE, &[ty])
    }

    /// What the body of an `async` function is to be when its result is `result`
    /// ([`NONE`] when that is not known). The function that OCaml puts around the
    /// body stands at the first parameter's pattern `first` and is typed before the
    /// body (compiler/ml/typecore.ml:2816-2826), so a result that is no promise is an
    /// error there. The call has the expected type itself (4906), which can be another name
    /// of the promise. [`Walker::promise_unit`]; two nodes, one unification and
    /// [`Walker::instance_of`].
    pub(super) fn async_body(
        &mut self,
        node: ExprIdx,
        first: PatIdx,
        result: Ty,
    ) -> Result<Ty, Stop> {
        let loc = self.annot.arena.get_pat(first).ppat_loc.0;
        self.promise_unit(loc)?;
        if result.0 == NONE {
            return Ok(result);
        }
        let body = variable(&mut self.annot.c.g);
        let promise = self.promise(body);
        match self.annot.c.unify(promise, result) {
            Ok(()) => {
                let (part, call) = (body, self.instance_of(result));
                self.w.rows.promises.push(PromiseRow { node, part, call });
                Ok(body)
            }
            Err(_clash) => Err(self.refuse(ErrorKind::ExprTypeClash, loc, NONE)),
        }
    }

    /// `await e`: `e` is a promise. Slot: what it is a promise of.
    /// [`Walker::promise_unit`] and two nodes.
    pub(super) fn enter_await(
        &mut self,
        node: ExprIdx,
        operand: ExprIdx,
        walk: Walk,
    ) -> Result<Flow, Stop> {
        let loc = self.location(operand);
        self.promise_unit(loc)?;
        self.push_frame(node, FrameKind::Await, walk);
        let ty = variable(&mut self.annot.c.g);
        self.w.values.push(ty.0);
        let promise = self.promise(ty);
        Ok(self.child(operand, walk.expect(promise)))
    }

    /// The promise is typed. The call OCaml has here stands where `e` does
    /// (ast_await.ml:2), so a clash with the expected type is there. It is a call:
    /// expansive. One unification.
    pub(super) fn resume_await(&mut self) -> Result<Flow, Stop> {
        let frame = *self.w.frames.last().expect("the frame resumed");
        let expression = &self.annot.arena.get_expanded_expr(frame.node).pexp_desc;
        let ExpressionDesc::Pexp_await(operand) = expression else {
            unreachable!("the frame of an await");
        };
        let ty = Ty(self.w.values[frame.base as usize]);
        if frame.walk.expected.0 != NONE {
            let expected = self.instance_of(frame.walk.expected);
            self.unify_exp(*operand, ty, expected)?;
        }
        self.pop_frame();
        let row = PromiseRow {
            node: frame.node,
            part: ty,
            call: ty,
        };
        self.w.rows.promises.push(row);
        Ok(self.done(frame.node, Typed { ty, flags: 0 }, NONE))
    }
}
