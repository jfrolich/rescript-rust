//! Identifiers, constants and functions (CHECKER_REWRITE.md 10.22).

use super::super::decl::{predefined_index, variable};
use super::super::exhaust::Case;
use super::super::expand::ExpandMode;
use super::super::graph::{ARROW, CONSTR, NONE, Node, Param, Ty};
use super::super::pattern::{is_var, literal};
use super::super::scope::{Key, Namespace, ResolvedKind, USED};
use super::super::{Declined, Stop};
use super::{ErrorKind, Flow, FrameKind, NONEXPANSIVE, Typed, Walk, Walker};
use crate::parse_arena::{ExprIdx, LidentIdx};
use crate::parser::ast::{Constant, ExpressionDesc, Loc, PexpFun};
use crate::parser::longident::Longident;

pub(super) const BOOL: u32 = predefined_index("bool");
pub(super) const UNIT: u32 = predefined_index("unit");

impl<'a> Walker<'a> {
    /// `Pexp_ident` (compiler/ml/typecore.ml:2633-2683): the value found, its
    /// uses, and an instance of its type. No name is `Stop::Error`
    /// (`Unbound_value`). A path, and a value of another unit, decline.
    ///
    /// Cost: 3 steps (`Scopes::find`, `use_found`, `mark`), and
    /// [`Walker::use_scheme`].
    pub(super) fn enter_ident(
        &mut self,
        node: ExprIdx,
        lid: &Loc<LidentIdx>,
        walk: Walk,
    ) -> Result<Flow, Stop> {
        let Longident::Lident(text) = self.annot.arena.get_longident(lid.txt) else {
            return Err(Stop::Declined(Declined::ForeignValue));
        };
        let key = Key::new(self.name(*text), Namespace::Value);
        let Some(found) = self.annot.scopes.find(key) else {
            return Err(self.refuse(ErrorKind::UnboundValue, lid.loc.0, key.name().0));
        };
        let scopes = &mut *self.annot.scopes;
        let ResolvedKind::Binder(binder) = found.item.kind() else {
            return Err(Stop::Declined(Declined::ForeignValue));
        };
        scopes.use_found(found, key, lid.loc.0);
        scopes.mark(binder, USED);
        let scheme = scopes.binders.payload[binder.0 as usize];
        let typed = Typed {
            ty: self.use_scheme(scheme),
            flags: NONEXPANSIVE,
        };
        self.result(node, walk, typed, found.item.0)
    }

    /// `Pexp_constant` (compiler/ml/typecore.ml:2684-2695), with the errors of
    /// `constant` (346-364): an integer that does not fit, an unknown suffix.
    /// O(digits), no step.
    pub(super) fn enter_constant(
        &mut self,
        node: ExprIdx,
        constant: Constant,
        walk: Walk,
    ) -> Result<Flow, Stop> {
        let (type_index, _) = match literal(self.annot.arena, constant) {
            Ok(literal) => literal,
            Err(kind) => {
                let loc = self.location(node);
                return Err(self.refuse(kind, loc, NONE));
            }
        };
        self.predefined(node, type_index, NONEXPANSIVE, walk)
    }

    /// `rue` of an expression of a predefined type without parameters
    /// (`instance_def (Predef.type_int ())`), with the [`Typed::flags`] `flags`. When that very type is expected,
    /// at a level that needs no lowering, it is the answer: no node is made and
    /// nothing unified. O(1), else [`Walker::result`].
    pub(super) fn predefined(
        &mut self,
        node: ExprIdx,
        type_index: u32,
        flags: u32,
        walk: Walk,
    ) -> Result<Flow, Stop> {
        let g = &mut self.annot.c.g;
        if walk.expected.0 != NONE {
            let ty = g.repr(walk.expected);
            let known = g.nodes[ty.0 as usize];
            if known.head == CONSTR && known.a == type_index && known.level <= g.level {
                return Ok(self.done(node, Typed { ty, flags }, NONE));
            }
        }
        let ty = self.nullary(type_index);
        self.result(node, walk, Typed { ty, flags }, NONE)
    }

    /// A predefined type without parameters, at the current level. O(1).
    pub(super) fn nullary(&mut self, type_index: u32) -> Ty {
        let g = &mut self.annot.c.g;
        let b = g.lists.len() as u32;
        g.lists.push(Ty(NONE));
        let level = g.level;
        g.push(Node {
            head: CONSTR,
            level,
            a: type_index,
            b,
        })
    }

    /// `Pexp_ifthenelse` and `Pexp_ternary` (compiler/ml/typecore.ml:3292-3331).
    ///
    /// State 0 is the condition, 1 the first branch, 2 the second. Slots, from
    /// state 2 on: the type and the flags of the first branch.
    ///
    /// Cost: 1 node for the condition and, without a second branch, 1 for
    /// `unit`; with one, one unification.
    pub(super) fn enter_if(
        &mut self,
        node: ExprIdx,
        condition: ExprIdx,
        walk: Walk,
    ) -> Result<Flow, Stop> {
        self.push_frame(node, FrameKind::If, walk);
        let bool = self.nullary(BOOL);
        Ok(self.child(condition, walk.expect(bool)))
    }

    /// The condition or a branch is typed.
    ///
    /// When no type is expected OCaml makes a variable for the branches. The
    /// first one's type is linked to it, so that type, lowered as the variable
    /// would lower it, is what the second is expected to have (decision 79).
    pub(super) fn resume_if(&mut self, frame: usize, child: Typed) -> Result<Flow, Stop> {
        let open = self.w.frames[frame];
        let (first, second) = match &self.annot.arena.get_expanded_expr(open.node).pexp_desc {
            ExpressionDesc::Pexp_ifthenelse(parts) => (parts.1, parts.2),
            ExpressionDesc::Pexp_ternary(parts) => (parts.1, Some(parts.2)),
            _ => unreachable!("the frame of an if"),
        };
        self.w.frames[frame].state += 1;
        match (open.state, second) {
            (0, Some(_)) => Ok(self.child(first, open.walk.expect(open.walk.expected))),
            (0, None) => {
                let unit = self.nullary(UNIT);
                Ok(self.child(first, open.walk.expect(unit)))
            }
            (1, None) => {
                self.pop_frame();
                self.result(open.node, open.walk, child, NONE)
            }
            (1, Some(second)) => {
                self.w.values.push(child.ty.0);
                self.w.values.push(child.flags);
                let expected = if open.walk.expected.0 == NONE {
                    self.lower(first, child.ty)?;
                    child.ty
                } else {
                    open.walk.expected
                };
                Ok(self.child(second, open.walk.expect(expected)))
            }
            (_, second) => {
                let base = open.base as usize;
                let ty = Ty(self.w.values[base]);
                let flags = child.flags & self.w.values[base + 1];
                self.unify_exp(second.expect("a second branch"), child.ty, ty)?;
                self.pop_frame();
                Ok(self.done(open.node, Typed { ty, flags }, NONE))
            }
        }
    }

    /// `type_function` (compiler/ml/typecore.ml:3888-4250) for parameters
    /// without label and default.
    ///
    /// Slots: the arrow the expected type was committed to ([`NONE`] when none
    /// is expected), then the type of each parameter. The body is typed in one
    /// scope with the parameters, against the arrow's result.
    ///
    /// Cost: [`Walker::commit_function`] or one variable a parameter; 3 steps a
    /// parameter (its pattern, its binder, bound), [`Walker::parameter`]; for an
    /// `async` one [`Walker::async_body`].
    pub(super) fn enter_function(
        &mut self,
        node: ExprIdx,
        fun: &'a PexpFun,
        walk: Walk,
    ) -> Result<Flow, Stop> {
        let arena = self.annot.arena;
        if !arena.nary_fun_newtypes(fun).is_empty() {
            return Err(Stop::Declined(Declined::Newtype));
        }
        // Owned, and so allocated, for a function the parser did not group: the
        // `_` of a call, or a tree read back from a ppx.
        let params = arena.nary_fun_params(fun);
        for param in params.iter() {
            if !param.p_lbl.is_nolabel() {
                return Err(Stop::Declined(Declined::Labels));
            }
            if param.p_default.is_some() {
                return Err(Stop::Declined(Declined::Expression));
            }
        }
        self.push_frame(node, FrameKind::Function, walk);
        let first = self.w.values.len() + 1;
        let result = if walk.expected.0 == NONE {
            self.w.values.push(NONE);
            for _ in params.iter() {
                let ty = variable(&mut self.annot.c.g);
                self.w.values.push(ty.0);
            }
            Ty(NONE)
        } else {
            self.commit_function(node, walk.expected, params.len() as u32)?
        };
        self.annot.scopes.enter();
        for (at, param) in params.iter().enumerate() {
            let ty = Ty(self.w.values[first + at]);
            let mark = self.w.variables.len() as u32;
            self.parameter(param.p_pat, ty)?;
            self.arm_variables(mark);
            self.bind_variables(mark);
        }
        let body = if fun.is_async {
            let first = params.first().expect("a function has a parameter");
            self.async_body(first.p_pat, result)?
        } else {
            result
        };
        Ok(self.child(arena.nary_fun_body(fun), walk.in_function().expect(body)))
    }

    /// The expected type of a function with `arity` parameters, committed to an
    /// arrow of that shape (compiler/ml/typecore.ml:3949-3990): its slots are
    /// pushed, its result is returned. A label where the function has none is
    /// `Stop::Error` (`Abstract_wrong_label`), and so is another shape.
    ///
    /// OCaml unifies a new arrow of new variables with it. When it is an arrow
    /// of the arity, that only lowers its parts to the current level, and they
    /// are taken as they are. Cost: one head expansion and the lowering, or
    /// `arity + 2` nodes and one unification; no step of its own.
    fn commit_function(&mut self, owner: ExprIdx, expected: Ty, arity: u32) -> Result<Ty, Stop> {
        let head = self
            .annot
            .c
            .expand_head(expected, ExpandMode::Safe)
            .map_err(|_clash| self.clash(owner))?;
        let node = self.annot.c.g.nodes[head.0 as usize];
        let shape = ARROW | arity << 8;
        if node.head == shape {
            let first = node.b as usize;
            let params = first..first + arity as usize;
            let labels = &self.annot.c.g.params[params.clone()];
            if let Some(at) = labels.iter().position(|param| param.label != NONE) {
                let loc = self.location(owner);
                return Err(self.refuse(ErrorKind::AbstractWrongLabel, loc, at as u32));
            }
            self.lower(owner, expected)?;
            self.lower(owner, head)?;
            self.w.values.push(head.0);
            for at in params {
                self.w.values.push(self.annot.c.g.params[at].ty.0);
            }
            return Ok(Ty(node.a));
        }
        let slot = self.w.values.len();
        self.w.values.push(NONE);
        for _ in 0..arity {
            let ty = variable(&mut self.annot.c.g);
            self.w.values.push(ty.0);
        }
        let result = variable(&mut self.annot.c.g);
        let arrow = self.arrow(slot + 1, result);
        self.w.values[slot] = arrow.0;
        self.unify_exp(owner, arrow, expected)?;
        Ok(result)
    }

    /// A new arrow at the current level whose parameters, without labels, are
    /// the values from slot `first` on. O(parameters), no step.
    pub(super) fn arrow(&mut self, first: usize, result: Ty) -> Ty {
        let g = &mut self.annot.c.g;
        let b = g.params.len() as u32;
        let params = &self.w.values[first..];
        g.params.extend(params.iter().map(|&ty| Param {
            ty: Ty(ty),
            label: NONE,
            loc: NONE,
        }));
        let level = g.level;
        g.push(Node {
            head: ARROW | (params.len() as u32) << 8,
            level,
            a: result.0,
            b,
        })
    }

    /// The checks of the parameters that are no variables, each a match of one
    /// case (4205-4240), after the body. `types` is the slot of the first one's
    /// type. 1 step a parameter and [`Walker::check_cases`].
    fn check_parameters(&mut self, node: ExprIdx, types: usize) -> Result<(), Stop> {
        let arena = self.annot.arena;
        let ExpressionDesc::Pexp_fun(fun) = &arena.get_expanded_expr(node).pexp_desc else {
            unreachable!("the frame of a function");
        };
        for (at, param) in arena.nary_fun_params(fun).iter().enumerate() {
            if is_var(arena, param.p_pat) {
                continue;
            }
            let first = self.w.cases.len() as u32;
            self.w.cases.push(Case {
                pat: self.w.rows.pats[param.p_pat.0 as usize].pat,
                guard: NONE,
                loc: arena.get_pat(param.p_pat).ppat_loc.0,
            });
            let ty = Ty(self.w.values[types + at]);
            let warnings = self.w.frames.last().expect("a frame is open").walk.warnings;
            self.check_cases(node, ty, first..first + 1, true, warnings)?;
        }
        Ok(())
    }

    /// The body is typed: the parameters go out of scope, and the function's
    /// type is the arrow it was committed to, or a new one, to a promise of the
    /// body's type when it is `async`. A function does
    /// nothing when it is made (compiler/ml/typecore.ml:2050).
    pub(super) fn resume_function(&mut self, body: Typed) -> Result<Flow, Stop> {
        self.leave_scope();
        let frame = *self.w.frames.last().expect("the frame resumed");
        let base = frame.base as usize;
        self.check_parameters(frame.node, base + 1)?;
        let ty = match self.w.values[base] {
            NONE => {
                let expression = &self.annot.arena.get_expanded_expr(frame.node).pexp_desc;
                let result = match expression {
                    ExpressionDesc::Pexp_fun(fun) if fun.is_async => self.promise(body.ty),
                    _ => body.ty,
                };
                self.arrow(base + 1, result)
            }
            arrow => Ty(arrow),
        };
        self.pop_frame();
        let flags = NONEXPANSIVE;
        Ok(self.done(frame.node, Typed { ty, flags }, NONE))
    }
}
