//! Identifiers, constants and functions (CHECKER_REWRITE.md 10.22).

use super::super::decl::{predefined_index, variable};
use super::super::exhaust::{Case, Partial};
use super::super::expand::ExpandMode;
use super::super::foreign::Origin;
use super::super::graph::{ARROW, CONSTR, NONE, Node, Param, Ty, VAR};
use super::super::name_table::Name;
use super::super::names::PathErrorKind;
use super::super::pattern::{constructor, is_var, literal};
use super::super::scope::{Binder, BinderKind, Key, Namespace, RECURSIVE, Resolved, ResolvedKind};
use super::super::unify::GADT_LOCAL;
use super::super::{Declined, Stop};
use super::typetexp::AnnotState;
use super::{
    ErrorKind, Flow, FrameKind, JSX_COMPONENT, NEWTYPES_ENTERED, NONEXPANSIVE, Scheme, Typed,
    UNUSED, Walk, Walker, rules,
};
use crate::parse_arena::{CoreTypeIdx, ExprIdx, LidentIdx, PatIdx};
use crate::parser::ast::{Constant, ExpressionDesc, FunParam, Loc, PexpFun};
use crate::parser::longident::Longident;
use crate::parser::parsetree_viewer::boolean_match_arms;

pub(super) const BOOL: u32 = predefined_index("bool");
pub(super) const UNIT: u32 = predefined_index("unit");
const OPTION: u32 = predefined_index("option");

/// The slots of a function's frame before the types of its parameters.
const PARAMETERS: usize = 2;

impl<'a> Walker<'a> {
    /// `Pexp_ident` (compiler/ml/typecore.ml:2633-2683): the value found, its
    /// uses, and an instance of its type. No value is `Stop::Error`
    /// (`Unbound_value`, or the module of the path that is not there).
    ///
    /// Cost: 3 steps (`Scopes::find`, `use_found`, `mark`) for a name of the
    /// unit; for a path `Annot::find_path`; for a value of another unit
    /// [`Walker::foreign_value`]; and [`Walker::use_scheme`].
    pub(super) fn enter_ident(
        &mut self,
        node: ExprIdx,
        lid: &Loc<LidentIdx>,
        walk: Walk,
    ) -> Result<Flow, Stop> {
        let (item, scheme) = self.used_value(lid.txt, lid.loc.0, walk.flags)?;
        let rule = self.w.rules.get(scheme as usize).copied().unwrap_or(0);
        let typed = Typed {
            ty: self.use_scheme(scheme),
            flags: NONEXPANSIVE | rules::flags(rule),
        };
        self.result(node, walk, typed, item.0)
    }

    /// The value a name or a path stands for, as `ExprRow::resolved` has it, its uses at
    /// `loc`, and its row of [`super::WalkState::schemes`]; the errors and the declines of
    /// [`Walker::enter_ident`], with its cost but the instance. `flags` are
    /// `Walk::flags`.
    pub fn used_value(
        &mut self,
        lid: LidentIdx,
        loc: u32,
        flags: u32,
    ) -> Result<(Resolved, u32), Stop> {
        let path = self.annot.arena.get_longident(lid);
        let (Longident::Lident(text) | Longident::Ldot(_, text)) = path else {
            return Err(Stop::Declined(Declined::FunctorApplication));
        };
        let key = Key::new(self.name(*text), Namespace::Value);
        let found = if let Longident::Lident(_) = path {
            self.annot.st.modules.clear();
            match self.annot.scopes.find(key) {
                Some(found) => found,
                None => return Err(self.refuse(ErrorKind::UnboundValue, loc, key.name().0)),
            }
        } else {
            match self.annot.find_path(Namespace::Value, path, loc) {
                Ok(found) => found,
                Err(Stop::Error) => return Err(self.unbound_path(loc, key, flags)),
                Err(declined) => return Err(declined),
            }
        };
        self.annot
            .scopes
            .use_path(&self.annot.st.modules, found, key, loc);
        let scheme = match found.item.kind() {
            ResolvedKind::Binder(binder) => {
                if self.annot.scopes.binders.used[binder.0 as usize] & RECURSIVE != 0 {
                    self.recursive_use(binder);
                } else {
                    self.annot.scopes.mark_used(binder);
                }
                let scheme = self.annot.scopes.binders.payload[binder.0 as usize];
                if self.w.speculations.len() > 1 {
                    let ty = self.w.schemes[scheme as usize].ty;
                    self.used_in_first_attempt(binder, ty);
                }
                match found.layer != NONE || !self.annot.st.modules.is_empty() {
                    true => self.scheme_through(binder.0, scheme, found.layer)?,
                    false => scheme,
                }
            }
            ResolvedKind::Import(member) => {
                let row = self.foreign_value(member, key.name(), found.layer)?;
                let scheme = self.annot.st.foreign.values[row as usize].scheme;
                return Ok((Resolved::import(row), scheme));
            }
            ResolvedKind::Unit(_) => unreachable!("a unit is no value"),
        };
        Ok((found.item, scheme))
    }

    /// The error of a path to a value that `Annot::find_path` refused. That a
    /// module has no `make` is an error of its own for the component of a JSX
    /// element (compiler/ml/typecore.ml:2636-2642). O(1).
    #[cold]
    fn unbound_path(&mut self, loc: u32, key: Key, flags: u32) -> Stop {
        let unbound = self.annot.st.unbound.expect("written with the error");
        match unbound.error.kind {
            PathErrorKind::Unbound
                if flags & JSX_COMPONENT != 0
                    && self.annot.scopes.names.text(key.name()) == "make" =>
            {
                self.refuse(ErrorKind::JsxWithoutMake, loc, NONE)
            }
            PathErrorKind::Unbound => self.refuse(ErrorKind::UnboundValue, loc, key.name().0),
            _ => self.refuse(ErrorKind::UnboundModule, loc, unbound.error.word()),
        }
    }

    /// `ForeignTypes::module_instance` of the path just found, its modules in
    /// `AnnotState::modules`.
    fn instance(&mut self, layer: u32) -> u32 {
        let AnnotState {
            foreign, modules, ..
        } = &mut *self.annot.st;
        foreign.module_instance(self.annot.scopes, self.annot.units, modules, layer)
    }

    /// The row of [`super::WalkState::schemes`] of the value `binder` of this unit as the
    /// path just found names it: `scheme`, or below an alias one of its own when the alias
    /// renames a type in it, made at its first use. Its rule is that of the value. Cost:
    /// `ForeignTypes::module_instance` and a probe, and the first time
    /// `ForeignTypes::own_value`.
    fn scheme_through(&mut self, binder: u32, scheme: u32, layer: u32) -> Result<u32, Stop> {
        let instance = self.instance(layer);
        if instance == NONE {
            return Ok(scheme);
        }
        let AnnotState {
            foreign, declared, ..
        } = &mut *self.annot.st;
        let known = foreign.instances.value(instance, binder);
        if known != NONE {
            return Ok(known);
        }
        let renamed = foreign
            .own_value(
                self.annot.c,
                declared,
                self.annot.scopes,
                self.annot.units,
                instance,
                self.w.schemes[scheme as usize].ty,
            )
            .map_err(Stop::Declined)?;
        let scheme = match renamed {
            None => scheme,
            Some(ty) => {
                let rule = self.w.rules.get(scheme as usize).copied().unwrap_or(0);
                let own = self.w.schemes.len() as u32;
                self.w.schemes.push(Scheme {
                    ty,
                    template: UNUSED,
                });
                self.w.set_rule(own, rule);
                own
            }
        };
        foreign.instances.set_value(instance, binder, scheme);
        Ok(scheme)
    }

    /// The row of `ForeignTypes::values` of a value of another unit, found
    /// as `name`, made at its first use in this unit, with its rule
    /// ([`rules::rule_of`]). A value whose type has a part that is not
    /// built declines. Cost: `ForeignTypes::module_instance` and one load, and
    /// the first time `ForeignTypes::value`.
    fn foreign_value(&mut self, member: u32, name: Name, layer: u32) -> Result<u32, Stop> {
        let instance = self.instance(layer);
        let known = self.annot.st.foreign.known_value(member, instance);
        if known != NONE {
            return Ok(known);
        }
        let (unit, value) = self.annot.scopes.imported_value(member);
        let AnnotState {
            foreign, declared, ..
        } = &mut *self.annot.st;
        let origin = Origin { unit, instance };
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
        let row = foreign.set_value(member, instance, scheme);
        let rule = rules::rule_of(self.annot.scopes, unit, value, name, instance == NONE);
        self.w.set_rule(scheme, rule);
        Ok(row)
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

    /// `type_function` (compiler/ml/typecore.ml:3888-4250).
    ///
    /// Slots: the arrow the expected type was committed to and its result
    /// ([`NONE`] both when none is expected), then the type of each parameter; while
    /// a default is typed, those of [`Walker::open_default`] above them. State 0 is
    /// the body, `n` the default of parameter `n - 1`. The body is typed in one
    /// scope with the parameters, against the arrow's result.
    ///
    /// Cost: [`Walker::commit_function`] or the types of the parameters; 3 steps a
    /// parameter (its pattern, its binder, bound), [`Walker::parameter`] or
    /// [`Walker::open_default`]; for an `async` one [`Walker::async_body`].
    pub(super) fn enter_function(
        &mut self,
        node: ExprIdx,
        fun: &'a PexpFun,
        walk: Walk,
    ) -> Result<Flow, Stop> {
        let arena = self.annot.arena;
        let newtypes = arena.nary_fun_newtypes(fun);
        if walk.flags & NEWTYPES_ENTERED == 0 && !newtypes.is_empty() {
            return self.enter_function_newtypes(node, newtypes, walk);
        }
        // Owned, and so allocated, for a function the parser did not group: the
        // `_` of a call, or a tree read back from a ppx.
        let params = arena.nary_fun_params(fun);
        self.push_frame(node, FrameKind::Function, walk);
        if walk.expected.0 == NONE {
            self.w.values.extend_from_slice(&[NONE, NONE]);
            self.parameter_types(&params);
        } else {
            self.commit_function(node, walk.expected, &params)?;
            if self.annot.c.gadt & GADT_LOCAL != 0 {
                self.separate_function(node, &params)?;
            }
        }
        if self.w.stated_matches && self.parameters_contain_gadt(&params)? {
            let slot = self.w.values.len() - params.len() - 1;
            if self.w.values[slot] == NONE {
                self.w.values[slot] = variable(&mut self.annot.c.g).0;
            }
            let result = Ty(self.w.values[slot]);
            self.enter_stated_function(arena.nary_fun_body(fun), result);
        }
        self.annot.scopes.enter();
        self.parameters(fun, &params, 0)
    }

    /// `has_gadts` (4076) of the parameters without a default.
    fn parameters_contain_gadt(&mut self, params: &[FunParam]) -> Result<bool, Stop> {
        for param in params.iter().filter(|param| param.p_default.is_none()) {
            if self.contains_gadt(param.p_pat)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The parameters from `first` on, each in the scope of those before it
    /// (4041-4180), up to one with a default, whose expression is the next child,
    /// or all, and then the body is.
    fn parameters(
        &mut self,
        fun: &'a PexpFun,
        params: &[FunParam],
        first: usize,
    ) -> Result<Flow, Stop> {
        let frame = self.w.frames.len() - 1;
        let open = self.w.frames[frame];
        let base = open.base as usize;
        for (at, param) in params.iter().enumerate().skip(first) {
            let mut ty = Ty(self.w.values[base + PARAMETERS + at]);
            if param.p_lbl.is_optional() {
                ty = self.instance_of(ty);
            }
            if let Some(default) = param.p_default {
                self.w.frames[frame].state = at as u32 + 1;
                let ty = self.open_default(param.p_pat, default, ty)?;
                return Ok(self.child(default, open.walk.in_function().expect(ty)));
            }
            // The pattern has an `option` of its own around the same part (4003), which
            // the published type of a function that returns it shows.
            let ty = if param.p_lbl.is_optional() {
                let part = self.option_part(open.node, ty)?;
                constructor(&mut self.annot.c.g, OPTION, &[part])
            } else {
                ty
            };
            let mark = self.w.variables.len() as u32;
            if self.is_stated_function(frame) {
                self.stated_parameter(param.p_pat, ty)?;
            } else {
                self.parameter(param.p_pat, ty)?;
            }
            self.arm_variables(mark);
            self.bind_variables(mark);
        }
        self.w.frames[frame].state = 0;
        let mut result = match self.is_stated_function(frame) {
            true => self.stated_function_body(),
            false => Ty(self.w.values[base + 1]),
        };
        if fun.is_async {
            let first = params.first().expect("a function has a parameter");
            result = self.async_body(first.p_pat, result)?;
        }
        Ok(self.child(
            self.annot.arena.nary_fun_body(fun),
            open.walk.in_function().expect(result),
        ))
    }

    /// The pattern of a parameter of type `ty` with a `default`, and the type
    /// expected of the default. OCaml types
    ///
    /// ```text
    /// let pattern = switch opt { | Some(sth) => sth | None => default }
    /// ```
    ///
    /// with `opt` the parameter (3899-3947, 4087-4097). No node of it is written:
    /// `Some(sth)` cannot fail, and neither name can be found. What is left is
    /// the type of `sth` unified with that of the pattern, at the default, and
    /// the levels of the `let`. The pattern's variables warn as parameters do.
    ///
    /// Slots pushed: those of `Walker::open_bindings` for one binding. Cost:
    /// [`Walker::pattern`] and one unification.
    fn open_default(&mut self, pattern: PatIdx, default: ExprIdx, ty: Ty) -> Result<Ty, Stop> {
        let given = self.option_part(default, ty)?;
        self.annot.c.g.begin_def();
        self.begin_patterns();
        let mark = self.w.variables.len() as u32;
        let pool = self.w.pats.rows.len() as u32;
        // The variable OCaml makes for a pattern that is one is bound to `given`.
        let simple = is_var(self.annot.arena, pattern);
        let expected = if simple { given } else { Ty(NONE) };
        let pat = self.pattern(pattern, expected, BinderKind::Let)?;
        let forced = self.annot.force();
        self.annotated(forced)?;
        self.arm_binding(mark);
        for binder in &self.w.variables[mark as usize..] {
            self.annot.scopes.binders.kind[binder.0 as usize] = BinderKind::Variable;
        }
        self.w.values.extend_from_slice(&[mark, pool, pat]);
        let ty = self.w.pats.rows[pat as usize].ty;
        if !simple {
            self.unify_exp(default, given, ty)?;
        }
        Ok(ty)
    }

    /// The types of new parameters, pushed as slots: a variable, or an `option` of
    /// one (3991-4001). O(parameters), no step.
    fn parameter_types(&mut self, params: &[FunParam]) {
        for param in params {
            let g = &mut self.annot.c.g;
            let mut ty = variable(g);
            if param.p_lbl.is_optional() {
                ty = constructor(g, OPTION, &[ty]);
            }
            self.w.values.push(ty.0);
        }
    }

    /// The expected type of a function, committed to an arrow with its parameters
    /// (compiler/ml/typecore.ml:3949-4001): its slots are pushed. Another label
    /// than the expected one is `Stop::Error` (`Abstract_wrong_label`), and so is
    /// another shape.
    ///
    /// OCaml unifies a new arrow of new variables with it. When it is an arrow
    /// with these labels, that only lowers its parts to the current level, and they
    /// are taken as they are. Cost: one head expansion and the lowering, or
    /// `parameters + 2` nodes and one unification; one name a label; no step of its
    /// own.
    fn commit_function(
        &mut self,
        owner: ExprIdx,
        expected: Ty,
        params: &[FunParam],
    ) -> Result<(), Stop> {
        let head = self
            .annot
            .c
            .expand_head(expected, ExpandMode::Safe)
            .map_err(|_clash| self.clash(owner))?;
        let node = self.annot.c.g.nodes[head.0 as usize];
        let shape = ARROW | (params.len() as u32) << 8;
        let traced = self.is_traced(expected);
        if node.head == shape {
            let first = node.b as usize;
            for (at, param) in params.iter().enumerate() {
                let label = self.annot.label(&param.p_lbl).0;
                if self.annot.c.g.params[first + at].label != label {
                    let loc = self.location(owner);
                    return Err(self.refuse(ErrorKind::AbstractWrongLabel, loc, at as u32));
                }
            }
        }
        if node.head == shape && !traced {
            let first = node.b as usize;
            self.lower(owner, expected)?;
            self.lower(owner, head)?;
            self.w.values.extend_from_slice(&[head.0, node.a]);
            for (at, param) in params.iter().enumerate() {
                let ty = self.annot.c.g.params[first + at].ty;
                if param.p_lbl.is_optional() {
                    self.make_option(owner, ty)?;
                }
                self.w.values.push(ty.0);
            }
            return Ok(());
        }
        let slot = self.w.values.len();
        self.w.values.extend_from_slice(&[NONE, NONE]);
        self.parameter_types(params);
        let result = variable(&mut self.annot.c.g);
        let arrow = self.arrow(params, slot + PARAMETERS, result);
        self.w.values[slot] = arrow.0;
        self.w.values[slot + 1] = result.0;
        self.unify_exp(owner, arrow, expected)
    }

    /// The committed function under the equations of a match (`separate`, 3987-4010):
    /// the types of its slots become copies, generic but for their variables, so that a
    /// use of a parameter does not change the type of the function. The walk over its
    /// type. (R6c)
    fn separate_function(&mut self, owner: ExprIdx, params: &[FunParam]) -> Result<(), Stop> {
        let slot = self.w.values.len() - params.len() - PARAMETERS;
        let arrow = Ty(self.w.values[slot]);
        let c = &mut *self.annot.c;
        c.g.begin_def();
        let copied = c.copy_in(arrow);
        // An abbreviation when the expected type is one (3992).
        let arrow = c.expand_head(copied, ExpandMode::Safe).map_err(|_clash| self.clash(owner))?;
        let c = &mut *self.annot.c;
        let node = c.g.nodes[arrow.0 as usize];
        debug_assert_eq!(node.tag(), ARROW);
        self.w.values[slot] = arrow.0;
        self.w.values[slot + 1] = node.a;
        for (at, param) in params.iter().enumerate() {
            let ty = self.annot.c.g.params[node.b as usize + at].ty;
            if param.p_lbl.is_optional() {
                self.make_option(owner, ty)?;
            }
            self.w.values[slot + PARAMETERS + at] = ty.0;
        }
        let c = &mut *self.annot.c;
        c.g.end_def();
        c.generalize_structure(arrow, c.g.level);
        Ok(())
    }

    /// The type of an optional parameter is an `option`: one that a call
    /// `f(~a=?x)` of an unknown function made is still a variable. O(1), or one
    /// unification.
    fn make_option(&mut self, owner: ExprIdx, ty: Ty) -> Result<(), Stop> {
        let ty = self.annot.c.g.repr(ty);
        if self.annot.c.g.nodes[ty.0 as usize].tag() != VAR {
            return Ok(());
        }
        let g = &mut self.annot.c.g;
        let part = variable(g);
        let option = constructor(g, OPTION, &[part]);
        self.unify_exp(owner, ty, option)
    }

    /// A new arrow at the current level with the labels of `params`, whose types
    /// are the values from slot `first` on. O(parameters) and one name a label, no
    /// step.
    fn arrow(&mut self, params: &[FunParam], first: usize, result: Ty) -> Ty {
        let b = self.annot.c.g.params.len() as u32;
        for (at, param) in params.iter().enumerate() {
            let (label, loc) = self.annot.label(&param.p_lbl);
            let ty = Ty(self.w.values[first + at]);
            self.annot.c.g.params.push(Param { ty, label, loc });
        }
        let g = &mut self.annot.c.g;
        let level = g.level;
        g.push(Node {
            head: ARROW | (params.len() as u32) << 8,
            level,
            a: result.0,
            b,
        })
    }

    /// The checks of the parameters that are no variables, each a match of one
    /// case (4205-4240), after the body. One with a default is the variable of its
    /// option. `types` is the slot of the first one's type. The first of those that can
    /// fail in `Rows::partial`, or [`NONE`]. 1 step a parameter and
    /// [`Walker::check_cases`].
    fn check_parameters(
        &mut self,
        node: ExprIdx,
        params: &[FunParam],
        types: usize,
    ) -> Result<u32, Stop> {
        let mut partial = NONE;
        for (at, param) in params.iter().enumerate() {
            let pat = self.w.rows.pats[param.p_pat.0 as usize].pat;
            if param.p_default.is_some() || self.matches_all(pat) {
                continue;
            }
            let first = self.w.cases.len() as u32;
            self.w.cases.push(Case {
                pat,
                guard: NONE,
                loc: self.w.pats.locs[pat as usize],
            });
            let ty = Ty(self.w.values[types + at]);
            if self.check_cases(node, ty, first..first + 1, true)? == Partial::Partial {
                partial = partial.min(self.w.rows.partial.len() as u32);
                self.w.rows.partial.push(param.p_pat);
            }
        }
        Ok(partial)
    }

    /// A default is typed: the end of its `let`, and its pattern is in scope for the
    /// parameters after it. Or the body is: the parameters go out of scope, and
    /// the function's type is the arrow it was committed to, or a new one, to a promise
    /// of the body's type when it is `async`. A function does nothing when it is made
    /// (compiler/ml/typecore.ml:2050).
    pub(super) fn resume_function(&mut self, child: Typed) -> Result<Flow, Stop> {
        let frame = *self.w.frames.last().expect("the frame resumed");
        let arena = self.annot.arena;
        let ExpressionDesc::Pexp_fun(fun) = &arena.get_expanded_expr(frame.node).pexp_desc else {
            unreachable!("the frame of a function");
        };
        let params = arena.nary_fun_params(fun);
        let base = frame.base as usize;
        let types = base + PARAMETERS;
        if frame.state != 0 {
            let slots = types + params.len();
            let mark = self.w.values[slots];
            self.close_default(slots)?;
            self.w.values.truncate(slots);
            self.bind_variables(mark);
            return self.parameters(fun, &params, frame.state as usize);
        }
        self.leave_scope();
        let stated = self.is_stated_function(self.w.frames.len() - 1);
        let (partial, body) = if stated {
            let body = arena.nary_fun_body(fun);
            (NONE, self.leave_stated_function(frame.node, body)?)
        } else {
            (self.check_parameters(frame.node, &params, types)?, child.ty)
        };
        let ty = match self.w.values[base] {
            NONE => {
                // That of a function of `enter_stated_function` is the promise already.
                let result = match fun.is_async && !stated {
                    true => self.promise(body),
                    false => body,
                };
                self.arrow(&params, types, result)
            }
            arrow => self.instance_of(Ty(arrow)),
        };
        self.pop_frame();
        let flags = NONEXPANSIVE;
        Ok(self.done(frame.node, Typed { ty, flags }, partial))
    }
}
