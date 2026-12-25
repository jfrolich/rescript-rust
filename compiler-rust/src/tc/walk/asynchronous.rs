//! `async` functions and `await` (CHECKER_REWRITE.md 10.22, decision 134). (R5b-6)

use super::super::decl::{predefined_index, variable};
use super::super::graph::{ARROW, NONE, Ty};
use super::super::name_table::Name;
use super::super::names::{PathError, PathErrorKind};
use super::super::pattern::constructor;
use super::super::scope::{Namespace, ResolvedKind};
use super::super::{Declined, Stop};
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
    /// error there. [`Walker::promise_unit`]; two nodes and one unification.
    pub(super) fn async_body(&mut self, first: PatIdx, result: Ty) -> Result<Ty, Stop> {
        let loc = self.annot.arena.get_pat(first).ppat_loc.0;
        self.promise_unit(loc)?;
        if result.0 == NONE {
            return Ok(result);
        }
        let body = variable(&mut self.annot.c.g);
        let promise = self.promise(body);
        match self.annot.c.unify(promise, result) {
            Ok(()) => Ok(body),
            Err(_clash) => Err(self.refuse(ErrorKind::ExprTypeClash, loc, NONE)),
        }
    }

    /// Whether `member`, a value named `unsafe_async`, is written
    /// `Primitive_promise.unsafe_async` in OCaml's path of it (`extract_function_name`,
    /// compiler/ml/typecore.ml:2516): it is a value of that unit, found by the unit's name or
    /// an open of it and not by an alias, whose path has the alias's name. The modules of the
    /// path are in `AnnotState::modules`. Two loads and [`Walker::spelling`].
    pub(super) fn is_promise_member(&mut self, member: u32, layer: u32) -> bool {
        let scopes = &self.annot.scopes;
        let (unit, _) = scopes.imported_value(member);
        scopes.units[unit as usize].name.0 == self.annot.st.promise_unit
            && self.spelling(layer) == NONE
    }

    /// `should_unify_expected_result_before_typing_lowered_apply`
    /// (compiler/ml/typecore.ml:2534) for a call the source writes: the result of
    /// `function`, the type of `unsafe_async`, is unified with the type expected of the
    /// call before its argument is typed, also when the call is partial. So the argument
    /// knows its type, and a clash is at the whole call though the argument has an error
    /// too. One unification, none when nothing is expected.
    pub(super) fn async_call(
        &mut self,
        node: ExprIdx,
        function: Ty,
        walk: Walk,
    ) -> Result<(), Stop> {
        let g = &mut self.annot.c.g;
        let function = g.repr(function);
        let arrow = g.nodes[function.0 as usize];
        // A unit by that name with another `unsafe_async`: `filter_arrow_n` stops OCaml
        // (2821), and here the call is an ordinary one.
        let expected = arrow.tag() == ARROW
            && arrow.arity() == 1
            && g.params[arrow.b as usize].label == NONE
            && walk.expected.0 != NONE;
        if !expected {
            return Ok(());
        }
        let expected = self.instance_of(walk.expected);
        self.unify_exp(node, Ty(arrow.a), expected)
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
        Ok(self.done(frame.node, Typed { ty, flags: 0 }, NONE))
    }
}
