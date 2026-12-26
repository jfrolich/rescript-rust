//! Matches with constructors that state their result (CHECKER_REWRITE 10.29, decisions
//! 359 to 361). (R6c, slice 3b)

use super::super::Stop;
use super::super::arms::ArmId;
use super::super::decl::{MEMBER_RESULT, variable};
use super::super::declarations::Declarations;
use super::super::exhaust::{self, Partial};
use super::super::expand::PLAIN_PARAMS;
use super::super::foreign::declined;
use super::super::graph::{NONE, Ty, VAR};
use super::super::name_table::Name;
use super::super::names::{ModuleShape, PathErrorKind};
use super::super::pattern::constructor;
use super::super::scope::{BinderKind, Key, Namespace, ResolvedKind};
use super::super::tag_pattern::{Taken, any_pattern};
use super::super::unify::Clash;
use super::cases::{FIRST, MATCHED, POOLED, RESULT, Run};
use super::typetexp::AnnotState;
use super::{Scheme, UNUSED, Walker};
use crate::intern::StrIdx;
use crate::parse_arena::{ExprIdx, LidentIdx, PatIdx};
use crate::parser::ast::{Case, FunParam, PatternDesc};
use crate::parser::longident::Longident;
use crate::types::typecore::collect_lident_idents_in_expression;
use smallvec::SmallVec;

/// An open match with GADTs (`has_gadts`, compiler/ml/typecore.ml:4798), the innermost
/// last.
#[derive(Clone, Copy, Debug)]
pub struct StatedMatch {
    /// The arm the match stands in.
    pub outer: ArmId,
    /// The arm of its scope, without an equation. That of its case `n` is `n + 1` rows
    /// after it.
    pub base: ArmId,
    /// Where the types of its bodies start in `WalkState::values`, one a case.
    pub bodies: u32,
    /// Its first row of `WalkState::stated_values`.
    pub values: u32,
    /// The type that is expected of the body being typed.
    pub body: Ty,
    /// Of a function: its frame, and [`Ty`] of its result. Else [`NONE`] both.
    pub function: u32,
    pub result: Ty,
}

impl StatedMatch {
    /// The arm of case `at` of the run. O(1).
    pub(super) fn arm(self, at: u32) -> ArmId {
        ArmId(self.base.0 + 1 + at)
    }
}

impl Walker<'_> {
    /// `contains_gadt` (2372-2388): some constructor in scope with a name written in
    /// `pattern` states its result, also when another is chosen. A `let` with one is a
    /// `switch` (2675-2699). `false` in a unit that does not ask ([`WalkState::asks_stated`]).
    ///
    /// O(1) in such a unit, else 1 step a pattern, and one a candidate of a name that
    /// some constructor of the worker's units states a result under
    /// ([`Scopes::may_state_result`]); for a name with a path [`Walker::path_states`].
    pub(super) fn contains_gadt(&mut self, pattern: PatIdx) -> Result<bool, Stop> {
        if !self.w.asks_stated {
            return Ok(false);
        }
        let arena = self.annot.arena;
        let named = std::cell::RefCell::new(SmallVec::<[LidentIdx; 2]>::new());
        let work = &mut self.w.pats.work;
        any_pattern(arena, std::iter::once(pattern), work, |pattern| {
            if let PatternDesc::Ppat_construct(lid, _) = pattern {
                named.borrow_mut().push(lid.txt);
            }
            false
        });
        for lid in named.into_inner() {
            let states = match arena.get_longident(lid) {
                Longident::Lident(name) => self.name_states(*name),
                _ => self.path_states(lid)?,
            };
            if states {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether a constructor `name` in scope states its result. An exception states
    /// none, and one that cannot be read is met again where it is chosen.
    fn name_states(&mut self, name: StrIdx) -> bool {
        let name = self.name(name);
        if !self.annot.scopes.may_state_result(name) {
            return false;
        }
        let key = Key::new(name, Namespace::Constructor);
        let mut candidates = self.annot.scopes.candidates_of(None, key);
        while let Some(found) = self.annot.scopes.next_candidate(&mut candidates) {
            let member = self
                .resolve(found)
                .and_then(|(owner, position)| self.member(owner, position));
            if member.is_ok_and(|at| self.decls.members[at as usize].flags & MEMBER_RESULT != 0) {
                return true;
            }
        }
        false
    }

    /// Whether a constructor of the name in the module that the path `lid` names states
    /// its result. Nothing is used: that is where the pattern is typed, and so is the
    /// error of a module that is not there. The module is looked up before the name is
    /// asked for, as its unit may be read here for the first time. `Scopes::lookup_path`
    /// and 1 step a candidate.
    fn path_states(&mut self, lid: LidentIdx) -> Result<bool, Stop> {
        let Longident::Ldot(module, name) = self.annot.arena.get_longident(lid) else {
            unreachable!("a path");
        };
        let name = self.name(*name);
        self.annot.spell(module)?;
        let annot = &mut self.annot;
        let AnnotState { path, modules, .. } = &mut *annot.st;
        modules.clear();
        let shape = annot
            .scopes
            .lookup_path(Namespace::Module, path, modules, annot.units)
            .and_then(|found| annot.scopes.module_shape(found.item, annot.units));
        let table = match shape {
            Ok(ModuleShape::Structure(table)) => table,
            Ok(_) => return Ok(false),
            Err(error) => {
                return match error.kind {
                    PathErrorKind::Abstract
                    | PathErrorKind::Application
                    | PathErrorKind::Unsupported => Err(Stop::Declined(declined(error.kind))),
                    _ => Ok(false),
                };
            }
        };
        if !self.annot.scopes.may_state_result(name) {
            return Ok(false);
        }
        let key = Key::new(name, Namespace::Constructor);
        let mut candidates = self.annot.scopes.candidates_of(Some(table), key);
        while let Some(found) = self.annot.scopes.next_candidate(&mut candidates) {
            let (owner, position) = self.resolve(found)?;
            let member = self.member(owner, position)?;
            if self.decls.members[member as usize].stated().is_some() {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `has_gadts` (4798) of the cases of `run`.
    pub(super) fn run_contains_gadt(&mut self, cases: &[Case], run: Run) -> Result<bool, Stop> {
        for case in cases {
            if let Some(pattern) = run.pattern(self.annot.arena, case)
                && self.contains_gadt(pattern)?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `type_cases` up to the bodies (4798-4874) with `has_gadts`; the slots are those of
    /// [`Walker::match_patterns`]. Each pattern is typed in an arm of its own against an
    /// instance of its own, and all are unified with one variable and then with one
    /// instance, each in its arm. Tags are closed between, at the match.
    ///
    /// Cost: a copy of the two types; a case an instance, [`Walker::pattern`], two
    /// unifications and three moves between arms.
    pub(super) fn match_stated(
        &mut self,
        cases: &[Case],
        run: Run,
        matched: Ty,
        slots: usize,
    ) -> Result<(), Stop> {
        let arena = self.annot.arena;
        let written = || cases.iter().filter_map(|case| run.pattern(arena, case));
        self.w.rows.unbridged = true;
        let (matched, taken) = match self.type_to_take(written(), matched) {
            (matched, Taken::Whole) => (self.annot.c.duplicate_type(matched), Taken::Whole),
            opened => opened,
        };
        let c = &mut *self.annot.c;
        let result = match self.w.values[slots + RESULT] {
            NONE => variable(&mut c.g),
            result => c.duplicate_type(Ty(result)),
        };
        self.w.values[slots + RESULT] = result.0;
        let values = self.w.stated_values.len() as u32;
        for case in cases {
            if let Some(pattern) = run.pattern(arena, case)
                && self.contains_gadt(pattern)?
            {
                self.copy_values(case.pc_guard.into_iter().chain([case.pc_rhs]));
            }
        }
        let (outer, base) = self.enter_match_scope();
        self.annot.c.g.begin_def();
        let mut open = StatedMatch {
            outer,
            base,
            bodies: NONE,
            values,
            body: Ty(NONE),
            function: NONE,
            result: Ty(NONE),
        };

        let tags = self.w.pats.tags.len() as u32;
        self.w.values.push(self.w.variables.len() as u32);
        let ends = self.w.values.len();
        let rows = self.w.pats.rows.len();
        let first = self.w.cases.len();
        for pattern in written() {
            #[cfg(test)]
            super::super::steps::tick();
            self.annot.c.begin_arm();
            let expected = match taken {
                Taken::Whole => self.annot.c.copy_in(matched),
                Taken::Opened => self.annot.c.instance_partial(matched),
            };
            self.begin_patterns();
            let mark = self.w.variables.len() as u32;
            let made = (self.w.pats.rows.len(), self.w.pats.tags.len());
            let pat = self.pattern(pattern, expected, BinderKind::Variable)?;
            self.keep_variants(made.0, made.1);
            self.arm_variables(mark);
            self.w.values.push(self.w.variables.len() as u32);
            self.w.cases.push(exhaust::Case {
                pat,
                guard: NONE,
                loc: self.w.pats.locs[pat as usize],
            });
            self.annot.c.end_arm();
            self.annot.c.go_to(base);
        }
        let one = variable(&mut self.annot.c.g);
        self.unify_arms(open, written(), first, ends, one)?;
        let end = self.w.pats.tags.len() as u32;
        self.close_tags(first as u32..self.w.cases.len() as u32, tags..end)?;
        self.keep_tags(self.w.cases[first].pat, tags, (matched, taken));
        let forced = self.annot.force();
        self.annotated(forced)?;
        let instance = self.annot.c.copy_in(matched);
        self.unify_arms(open, written(), first, ends, instance)?;
        self.leave_patterns(rows);
        open.bodies = self.w.values.len() as u32;
        self.w.stated.push(open);
        Ok(())
    }

    /// `duplicate_ident_types` (2424-2428): each value that a case with a GADT names has a
    /// copy of its type until the match is left, made before anything of the match is
    /// typed. So a use may see a type through an equation where the value's own, which is
    /// of an outer level, may not:
    ///
    /// ```text
    /// (type a b, q: eq<a, b>, y: b, x) =>
    ///   switch q { | Refl if x == y => switch q { | Refl => (x: a) } | _ => 1 }
    /// ```
    ///
    /// A name copied before in this match is copied again, which nothing can tell. Cost:
    /// the expressions of these cases, so a match in n others is read n times, as in
    /// OCaml, and a copy of the type of each name in them.
    fn copy_values(&mut self, parts: impl Iterator<Item = ExprIdx>) {
        let arena = self.annot.arena;
        let mut names = Vec::new();
        for part in parts {
            let part = arena.get_expanded_expr(part);
            collect_lident_idents_in_expression(arena, part, &mut names);
        }
        names.sort_unstable();
        names.dedup();
        for name in names {
            #[cfg(test)]
            super::super::steps::tick();
            let name = self.annot.scopes.names.intern(&name);
            // A value of another unit has no variable that can be bound.
            let found = self.annot.scopes.find(Key::new(name, Namespace::Value));
            let Some(ResolvedKind::Binder(binder)) = found.map(|found| found.item.kind()) else {
                continue;
            };
            let index = self.annot.scopes.binders.payload[binder.0 as usize];
            let scheme = self.w.schemes[index as usize];
            self.w.stated_values.push((index, scheme));
            self.w.schemes[index as usize] = Scheme {
                ty: self.annot.c.duplicate_type(scheme.ty),
                template: UNUSED,
            };
        }
    }

    /// The values have their own types again from the row `first` of
    /// `WalkState::stated_values` on. 1 step a value, not counted.
    fn restore_values(&mut self, first: u32) {
        for (index, scheme) in self.w.stated_values.drain(first as usize..).rev() {
            self.w.schemes[index as usize] = scheme;
        }
    }

    /// `init_env` (4095-4102, 4817-4825): one level up, an arm without equations for the
    /// scope of a match. The arm around it, and the new one, in which the caller
    /// stands. O(1).
    fn enter_match_scope(&mut self) -> (ArmId, ArmId) {
        let c = &mut *self.annot.c;
        c.g.begin_def();
        let outer = c.arms.current;
        c.begin_arm();
        c.enter_instance_scope(c.g.level);
        (outer, c.end_arm())
    }

    /// `type_function` up to its parameters, when a pattern of one contains a GADT
    /// (4075-4104): a function has one scope for all of them. `parameters` have no
    /// default: the pattern of one that has stands in a `let`. `result` is the function's
    /// and a copy of it is the match's. [`Walker::copy_values`] of the body.
    pub(super) fn enter_stated_function(&mut self, body: ExprIdx, result: Ty) {
        self.w.rows.unbridged = true;
        let values = self.w.stated_values.len() as u32;
        self.copy_values(std::iter::once(body));
        let result = self.annot.c.duplicate_type(result);
        let (outer, base) = self.enter_match_scope();
        self.w.stated.push(StatedMatch {
            outer,
            base,
            bodies: NONE,
            values,
            body: Ty(NONE),
            function: self.w.frames.len() as u32 - 1,
            result,
        });
    }

    /// The function of `frame` is one of [`Walker::enter_stated_function`]. O(1).
    #[inline]
    pub(super) fn is_stated_function(&self, frame: usize) -> bool {
        let open = self.w.stated.last();
        open.is_some_and(|open| open.function == frame as u32)
    }

    /// [`Walker::parameter`] in such a function (4109-4146), in an arm of its own inside
    /// that of the parameter before it, where the walk stays: what follows sees the
    /// equations of all before it.
    pub(super) fn stated_parameter(&mut self, pattern: PatIdx, ty: Ty) -> Result<(), Stop> {
        self.begin_patterns();
        let (ty, taken) = match self.type_to_take(std::iter::once(pattern), ty) {
            (ty, Taken::Whole) => (self.annot.c.duplicate_type(ty), Taken::Whole),
            opened => opened,
        };
        let c = &mut *self.annot.c;
        c.g.begin_def();
        let rows = self.w.pats.rows.len();
        let tags = self.w.pats.tags.len() as u32;
        let before = c.arms.current;
        c.begin_arm();
        let expected = match taken {
            Taken::Whole => c.copy_in(ty),
            Taken::Opened => c.instance_partial(ty),
        };
        let mark = self.w.variables.len() as u32;
        let pat = self.pattern(pattern, expected, BinderKind::Variable)?;
        self.keep_variants(rows, tags as usize);
        let arm = self.annot.c.end_arm();
        self.annot.c.go_to(before);
        self.close_tags_of(pat, tags..self.w.pats.tags.len() as u32)?;
        self.keep_tags(pat, tags, (ty, taken));
        let forced = self.annot.force();
        self.annotated(forced)?;
        let instance = self.annot.c.copy_in(ty);
        self.annot.c.go_to(arm);
        let own = self.w.pats.rows[pat as usize].ty;
        self.with_variables(mark, self.w.variables.len() as u32);
        self.unify_pat(pattern, own, instance)?;
        self.set_environment();
        self.leave_patterns(rows);
        Ok(())
    }

    /// What is expected of the body of such a function (4192): one more copy. The walk
    /// over the type.
    pub(super) fn stated_function_body(&mut self) -> Ty {
        let open = self.w.stated.last_mut().expect("an open function");
        open.body = self.annot.c.duplicate_type(open.result);
        open.body
    }

    /// `type_function` after its body (4193-4248): as [`Walker::leave_stated`], with
    /// `Walker::check_parameters` in between. Its answer, and the type of the result.
    pub(super) fn leave_stated_function(
        &mut self,
        node: ExprIdx,
        body: ExprIdx,
        params: &[FunParam],
        types: usize,
    ) -> Result<(u32, Ty), Stop> {
        let typed = self.w.stated.last().expect("an open function").body;
        let typed = self.annot.c.copy_in(typed);
        let open = self.w.stated.pop().expect("an open function");
        self.annot.c.go_to(open.base);
        self.set_environment();
        self.restore_values(open.values);
        let expected = self.annot.c.copy_in(open.result);
        self.unify_exp(body, typed, expected)?;
        let partial = self.check_parameters(node, params, types, true)?;
        self.leave_match_scope(node, open)?;
        Ok((partial, open.result))
    }

    /// The level and the arm of a match are left, and its type is brought to the level
    /// around it, which an existential of it is not (4245-4248, 4933-4936).
    fn leave_match_scope(&mut self, node: ExprIdx, open: StatedMatch) -> Result<(), Stop> {
        self.annot.c.g.end_def();
        let ty = self.annot.c.copy_in(open.result);
        self.lower(node, ty)?;
        self.annot.c.go_to(open.outer);
        Ok(())
    }

    /// Whether `member`, which states its result, has an existential. As
    /// `Checker::existentials`.
    pub fn has_existentials(&mut self, member: u32) -> bool {
        let row = self.decls.members[member as usize];
        let mut found = SmallVec::new();
        let arguments = &self.decls.types[row.types()];
        self.annot.c.existentials(arguments, row.result, &mut found);
        !found.is_empty()
    }

    /// `unify_pats` (4855-4858): the type of each pattern with `ty`, in its arm. The
    /// caller stands at the match, before and after.
    fn unify_arms(
        &mut self,
        open: StatedMatch,
        written: impl Iterator<Item = PatIdx>,
        first: usize,
        ends: usize,
        ty: Ty,
    ) -> Result<(), Stop> {
        for (at, pattern) in written.enumerate() {
            let own = self.w.pats.rows[self.w.cases[first + at].pat as usize].ty;
            self.annot.c.go_to(open.arm(at as u32));
            self.pattern_environment(ends + at - 1);
            self.unify_pat(pattern, own, ty)?;
        }
        self.annot.c.go_to(open.base);
        self.set_environment();
        Ok(())
    }

    /// The arm of the case that is typed next, whose pattern is `pattern`, and what is
    /// expected of its body: the match's type, for a pattern with a GADT a copy of it
    /// (4880-4883). `slots` is where those of the match's frame start.
    pub(super) fn enter_stated_body(&mut self, pattern: PatIdx, slots: usize) -> Result<(), Stop> {
        let result = Ty(self.w.values[slots + RESULT]);
        let at = self.w.values[slots + POOLED] - self.w.values[slots + FIRST];
        let copied = self.contains_gadt(pattern)?;
        let open = self.w.stated.last_mut().expect("an open match");
        let c = &mut *self.annot.c;
        c.go_to(open.arm(at));
        open.body = if copied {
            c.duplicate_type(result)
        } else {
            result
        };
        Ok(())
    }

    /// A body is typed: its type is the instance of what was expected (4897).
    pub(super) fn leave_stated_body(&mut self) {
        let body = self.w.stated.last().expect("an open match").body;
        let ty = self.annot.c.copy_in(body);
        self.w.values.push(ty.0);
    }

    /// `type_cases` after the bodies (4900-4936), at the match: every body's type is
    /// unified with one instance of the match's, and then that type is brought to the
    /// level around the match, which an existential of it is not.
    ///
    /// In between, whether the cases are all, and with `checked` whether each is needed:
    /// `Walker::check_stated_cases`.
    pub(super) fn leave_stated(
        &mut self,
        node: ExprIdx,
        cases: &[Case],
        run: Run,
        slots: usize,
        checked: bool,
    ) -> Result<Partial, Stop> {
        let arena = self.annot.arena;
        let open = self.w.stated.pop().expect("an open match");
        self.annot.c.go_to(open.base);
        self.set_environment();
        self.restore_values(open.values);
        let result = Ty(self.w.values[slots + RESULT]);
        let expected = self.annot.c.copy_in(result);
        let typed = cases
            .iter()
            .filter(|case| run.pattern(arena, case).is_some());
        for (at, case) in typed.enumerate() {
            let body = Ty(self.w.values[open.bodies as usize + at]);
            self.unify_exp(case.pc_rhs, body, expected)?;
        }
        let rows = self.w.values[slots + FIRST]..self.w.values[slots + POOLED];
        let matched = Ty(self.w.values[slots + MATCHED]);
        let mut partial = Partial::Total;
        if run == Run::Exceptions {
            if checked {
                self.delay_check(matched, rows);
            }
        } else if checked || self.guarded(cases, run) {
            partial = self.check_stated_cases(node, matched, rows, checked)?;
        }
        self.leave_match_scope(node, StatedMatch { result, ..open })?;
        Ok(partial)
    }

    /// `unify_head_only` (1285-1294): `expected` with the head of the result that
    /// `member` states, over new variables. This refuses a variable of a function and
    /// an abstract type, which the equations would take. O(parameters of the type) and
    /// the unification.
    pub fn stated_head(&mut self, member: u32, expected: Ty) -> Result<(), Clash> {
        let result = self.decls.members[member as usize].result;
        let node = self.node_of(result);
        let g = &mut self.annot.c.g;
        let arguments: SmallVec<[Ty; 4]> = (0..node.arity()).map(|_| variable(g)).collect();
        let head = constructor(g, node.a, &arguments);
        if self.annot.c.types.info(node.a).reserved & PLAIN_PARAMS == 0 {
            // `enforce_constraints`.
            let mark = self.annot.st.values.len();
            self.annot.st.values.extend_from_slice(&arguments);
            let fits = self.annot.unify_params(node.a, mark as u32, head);
            self.annot.st.values.truncate(mark);
            fits.map_err(|_| Clash)?;
        }
        self.unify(head, expected)
    }

    /// The instance of a constructor that states its result, in the open arm
    /// (`instance_constructor ~in_pattern`, compiler/ml/typecore.ml:1593-1599): the
    /// types of its arguments pushed on `WalkState::values`, each existential a new
    /// abstract type of the match, and its result unified with `expected` in pattern
    /// mode, inside an or-pattern in plain mode. One walk over the member's types, one
    /// copy and one unification.
    pub fn stated_types(&mut self, member: u32, expected: Ty, plain: bool) -> Result<(), Clash> {
        let row = self.decls.members[member as usize];
        // Without an arm, in a `let`, the member has no existential.
        let level = match self.annot.c.in_arm() {
            true => self.annot.c.arm_level(),
            false => 0,
        };
        let c = &mut *self.annot.c;
        let arguments = &self.decls.types[row.types()];
        let mut found = SmallVec::<[Ty; 4]>::new();
        c.existentials(arguments, row.result, &mut found);
        let mut replaced = SmallVec::<[[Ty; 2]; 4]>::new();
        for ty in found {
            let node = c.g.nodes[ty.0 as usize];
            debug_assert_eq!(node.tag(), VAR);
            let variable = (node.a != NONE).then_some(Name(node.a));
            let names = &mut self.annot.scopes.names;
            let given = &mut self.annot.st.vars.abstract_names;
            let name = given.existential(names, variable, row.name);
            let type_index = self.decls.abstract_row(c, name);
            let at = c.g.level;
            replaced.push([ty, c.abstract_type(type_index, level, at)]);
        }
        let mut copies = std::mem::take(&mut self.decls.uses.copies);
        copies.clear();
        let arguments = &self.decls.types[row.types()];
        let result = c.instance_replacing(&replaced, arguments, row.result, &mut copies);
        self.w.values.extend(copies.iter().map(|ty| ty.0));
        self.decls.uses.copies = copies;
        if plain {
            return self.unify(result, expected);
        }
        let mut outside = Declarations {
            scopes: &mut *self.annot.scopes,
            decls: &mut *self.decls,
            st: &mut *self.annot.st,
            units: &mut *self.annot.units,
            arena: self.annot.arena,
        };
        self.annot
            .c
            .unify_gadt(&mut outside, level, result, expected)
    }
}
