//! Identifiers, constants and functions (CHECKER_REWRITE.md 10.22).

use super::super::decl::{predefined_index, variable};
use super::super::exhaust::Case;
use super::super::expand::ExpandMode;
use super::super::foreign::Origin;
use super::super::graph::{ARROW, CONSTR, NONE, Node, Param, Ty};
use super::super::name_table::Name;
use super::super::names::PathErrorKind;
use super::super::pattern::literal;
use super::super::scope::{Binder, Key, Namespace, RECURSIVE, ResolvedKind, WarningKind};
use super::super::{Declined, Stop};
use super::typetexp::AnnotState;
use super::{
    ErrorKind, Flow, FrameKind, JSX_COMPONENT, NONEXPANSIVE, Scheme, Typed, UNUSED, Walk, Walker,
    rules,
};
use crate::parse_arena::{CoreTypeIdx, ExprIdx, LidentIdx};
use crate::parser::ast::{Constant, ExpressionDesc, Loc, PexpFun};
use crate::parser::longident::Longident;
use crate::parser::parsetree_viewer::boolean_match_arms;

pub(super) const BOOL: u32 = predefined_index("bool");
pub(super) const UNIT: u32 = predefined_index("unit");

impl<'a> Walker<'a> {
    /// `Pexp_ident` (compiler/ml/typecore.ml:2633-2683): the value found, its
    /// uses, and an instance of its type. No value is `Stop::Error`
    /// (`Unbound_value`, or the module of the path that is not there). A value
    /// that is deprecated, or in a deprecated module, declines, for the unit's
    /// warnings are not reported yet (R5b-5).
    ///
    /// Cost: 3 steps (`Scopes::find`, `use_found`, `mark`) for a name of the
    /// unit; for a path `Annot::find_path`; for a value of another unit
    /// [`Walker::foreign_scheme`]; and [`Walker::use_scheme`].
    pub(super) fn enter_ident(
        &mut self,
        node: ExprIdx,
        lid: &Loc<LidentIdx>,
        walk: Walk,
    ) -> Result<Flow, Stop> {
        let loc = lid.loc.0;
        let path = self.annot.arena.get_longident(lid.txt);
        let (Longident::Lident(text) | Longident::Ldot(_, text)) = path else {
            return Err(Stop::Declined(Declined::FunctorApplication));
        };
        let key = Key::new(self.name(*text), Namespace::Value);
        let reported = self.annot.scopes.warnings.len();
        let found = if let Longident::Lident(_) = path {
            self.annot.st.modules.clear();
            match self.annot.scopes.find(key) {
                Some(found) => found,
                None => return Err(self.refuse(ErrorKind::UnboundValue, loc, key.name().0)),
            }
        } else {
            match self.annot.find_path(Namespace::Value, path, loc) {
                Ok(found) => found,
                Err(Stop::Error) => return Err(self.unbound_path(loc, key, walk)),
                Err(declined) => return Err(declined),
            }
        };
        self.annot.scopes.use_found(found, key, loc);
        // `check_deprecated` (compiler/ml/typetexp.ml:98-123).
        if self.annot.scopes.warnings[reported..]
            .iter()
            .any(|warning| warning.kind == WarningKind::Deprecated)
        {
            return Err(Stop::Declined(Declined::WarningAttribute));
        }
        let scheme = match found.item.kind() {
            ResolvedKind::Binder(binder) => {
                if self.annot.scopes.binders.used[binder.0 as usize] & RECURSIVE != 0 {
                    self.recursive_use(binder);
                } else {
                    self.annot.scopes.mark_used(binder);
                }
                if found.layer != NONE || !self.annot.st.modules.is_empty() {
                    let spelling = self.spelling(found.layer);
                    if spelling != NONE {
                        return Err(Stop::Declined(Declined::AliasedLocalType));
                    }
                }
                let scheme = self.annot.scopes.binders.payload[binder.0 as usize];
                if self.w.speculations.len() > 1 {
                    let ty = self.w.schemes[scheme as usize].ty;
                    self.used_in_first_attempt(binder, ty);
                }
                scheme
            }
            ResolvedKind::Import(member) => self.foreign_scheme(member, key.name(), found.layer)?,
            ResolvedKind::Unit(_) => unreachable!("a unit is no value"),
        };
        let rule = self.w.rules.get(scheme as usize).copied().unwrap_or(0);
        let typed = Typed {
            ty: self.use_scheme(scheme),
            flags: NONEXPANSIVE | rules::flags(rule),
        };
        self.result(node, walk, typed, found.item.0)
    }

    /// The error of a path to a value that `Annot::find_path` refused. That a
    /// module has no `make` is an error of its own for the component of a JSX
    /// element (compiler/ml/typecore.ml:2636-2642). O(1).
    #[cold]
    fn unbound_path(&mut self, loc: u32, key: Key, walk: Walk) -> Stop {
        let unbound = self.annot.st.unbound.expect("written with the error");
        match unbound.error.kind {
            PathErrorKind::Unbound
                if walk.flags & JSX_COMPONENT != 0
                    && self.annot.scopes.names.text(key.name()) == "make" =>
            {
                self.refuse(ErrorKind::JsxWithoutMake, loc, NONE)
            }
            PathErrorKind::Unbound => self.refuse(ErrorKind::UnboundValue, loc, key.name().0),
            _ => self.refuse(ErrorKind::UnboundModule, loc, unbound.error.word()),
        }
    }

    /// `ForeignTypes::module_spelling` of the path just found, its modules in
    /// `AnnotState::modules`.
    fn spelling(&mut self, layer: u32) -> u32 {
        let AnnotState {
            foreign, modules, ..
        } = &mut *self.annot.st;
        foreign.module_spelling(self.annot.scopes, self.annot.units, modules, layer)
    }

    /// The row of [`super::WalkState::schemes`] of a value of another unit, found
    /// as `name`, made at its first use in this unit, with its rule
    /// ([`rules::rule_of`]). A value whose type has a part that is not
    /// built declines. Cost: `ForeignTypes::module_spelling` and one load, and
    /// the first time `ForeignTypes::value`.
    fn foreign_scheme(&mut self, member: u32, name: Name, layer: u32) -> Result<u32, Stop> {
        let spelling = self.spelling(layer);
        let known = self.annot.st.foreign.known_value(member, spelling);
        if known != NONE {
            return Ok(known);
        }
        let (unit, value) = self.annot.scopes.imported_value(member);
        let AnnotState {
            foreign, declared, ..
        } = &mut *self.annot.st;
        let origin = Origin { unit, spelling };
        let ty = foreign
            .value(
                self.annot.c,
                declared,
                self.annot.scopes,
                self.annot.units,
                origin,
                value,
            )
            .map_err(Stop::Declined)?;
        let scheme = self.w.schemes.len() as u32;
        self.w.schemes.push(Scheme {
            ty,
            template: UNUSED,
        });
        foreign.set_value(member, spelling, scheme);
        let rule = rules::rule_of(self.annot.scopes, unit, value, name, spelling == NONE);
        self.w.set_rule(scheme, rule);
        Ok(scheme)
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
    /// (`instance_def (Predef.type_int ())`), with the [`Typed::flags`] `flags`. When
    /// that very type is expected, at a level that needs no lowering, it is the
    /// answer: no node is made and nothing unified. O(1), else [`Walker::result`].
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

    /// `Pexp_ifthenelse` and `Pexp_ternary` (compiler/ml/typecore.ml:3292-3331),
    /// and a `switch` of the cases `true` and `false`, which the front end rewrites
    /// to one (`boolean_match_arms`; compiler/frontend/bs_builtin_ppx.ml:210-243).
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
            ExpressionDesc::Pexp_match((_, cases)) => {
                let (yes, no) =
                    boolean_match_arms(self.annot.arena, *cases).expect("entered as an if");
                (yes, Some(no))
            }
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
                let flags = child.flags & NONEXPANSIVE;
                self.result(open.node, open.walk, Typed { flags, ..child }, NONE)
            }
            (1, Some(second)) => {
                self.w.values.push(child.ty.0);
                self.w.values.push(child.flags & NONEXPANSIVE);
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
                let flags = child.flags & self.w.values[base + 1] & NONEXPANSIVE;
                self.unify_exp(second.expect("a second branch"), child.ty, ty)?;
                self.pop_frame();
                Ok(self.done(open.node, Typed { ty, flags }, NONE))
            }
        }
    }

    /// `Pexp_constraint` (compiler/ml/typecore.ml:3541-3565): the annotation is
    /// translated one level up and its structure generalized. The expression is
    /// expected to have it, and is then unified with one instance; the answer is
    /// another. Both are made before the expression is typed, which may lower the
    /// annotation's own nodes.
    ///
    /// Slots: the two instances. Cost: `Annot::transl_simple_type`, 1 step a node
    /// for the generalization and each instance, one unification.
    pub(super) fn enter_constraint(
        &mut self,
        node: ExprIdx,
        inner: ExprIdx,
        annotation: CoreTypeIdx,
        walk: Walk,
    ) -> Result<Flow, Stop> {
        self.push_frame(node, FrameKind::Constraint, walk);
        self.annot.c.g.begin_def();
        let ty = self.annot.transl_simple_type(annotation, false);
        let ty = self.annotated(ty)?;
        let ty = self.leave_annotation(ty);
        let answer = self.instance_of(ty);
        let then = self.instance_of(ty);
        self.w.values.extend_from_slice(&[then.0, answer.0]);
        Ok(self.child(inner, walk.expect(ty)))
    }

    /// The level of an annotation is left and its structure generalized
    /// (3549-3550, 1867-1868). 1 step a node.
    pub fn leave_annotation(&mut self, ty: Ty) -> Ty {
        if self.w.speculations.len() > 1 {
            // Its type variables are those of the whole item.
            self.used_in_first_attempt(Binder(0), ty);
        }
        let c = &mut *self.annot.c;
        c.g.end_def();
        c.generalize_structure(ty, c.g.level);
        ty
    }

    /// The expression of an annotation is typed.
    pub(super) fn resume_constraint(&mut self, child: Typed) -> Result<Flow, Stop> {
        let frame = *self.w.frames.last().expect("the frame resumed");
        let base = frame.base as usize;
        let (then, ty) = (Ty(self.w.values[base]), Ty(self.w.values[base + 1]));
        let ExpressionDesc::Pexp_constraint(parts) =
            &self.annot.arena.get_expanded_expr(frame.node).pexp_desc
        else {
            unreachable!("the frame of an annotation");
        };
        self.unify_exp(parts.0, child.ty, then)?;
        self.pop_frame();
        let flags = child.flags;
        self.result(frame.node, frame.walk, Typed { ty, flags }, NONE)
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
            let pat = self.w.rows.pats[param.p_pat.0 as usize].pat;
            if self.matches_all(pat) {
                continue;
            }
            let first = self.w.cases.len() as u32;
            self.w.cases.push(Case {
                pat,
                guard: NONE,
                loc: self.w.pats.locs[pat as usize],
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
