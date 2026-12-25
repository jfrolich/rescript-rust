//! `let` (CHECKER_REWRITE.md 10.22).

use super::super::exhaust::{Case, check_binding};
use super::super::graph::{NONE, Ty};
use super::super::scope::BinderKind;
use super::super::{Declined, Stop};
use super::{DeprecatedLet, ErrorKind, Flow, FrameKind, NONEXPANSIVE, START, Typed, Walk, Walker};
use crate::parse_arena::ExprIdx;
use crate::parser::ast::{ExpressionDesc, ValueBinding};

/// The bit of a binding's slot: its body is expansive.
const EXPANSIVE: u32 = 1 << 31;

impl<'a> Walker<'a> {
    /// `Pexp_let` that is not recursive (compiler/ml/typecore.ml:2717-2737).
    ///
    /// Slots: those of [`Walker::open_bindings`]. State `i` is the body of
    /// binding `i`, the state after the last one the expression below.
    ///
    /// Cost: that of [`Walker::open_bindings`] and
    /// [`Walker::close_bindings`]; 2 steps a variable, bound and taken back.
    pub(super) fn enter_let(
        &mut self,
        node: ExprIdx,
        bindings: &'a [ValueBinding],
        walk: Walk,
    ) -> Result<Flow, Stop> {
        self.push_frame(node, FrameKind::Let, walk);
        let base = self.w.values.len();
        self.open_bindings(bindings, None)?;
        let ty = self.body_type(base, 0);
        Ok(self.child(bindings[0].pvb_expr, walk.expect(ty)))
    }

    /// A binding's body or the expression below is typed.
    pub(super) fn resume_let(&mut self, frame: usize, child: Typed) -> Result<Flow, Stop> {
        let arena = self.annot.arena;
        let open = self.w.frames[frame];
        let ExpressionDesc::Pexp_let((_, bindings, below)) =
            &arena.get_expanded_expr(open.node).pexp_desc
        else {
            unreachable!("the frame of a let");
        };
        let bindings = arena.vb_list(*bindings);
        let at = open.state as usize;
        let base = open.base as usize;
        if at == bindings.len() {
            // The type is that of the expression below, which was expected to
            // have the same. Its one slot says whether the bodies are expansive.
            self.leave_scope();
            let flags = child.flags & self.w.values[base];
            self.pop_frame();
            let ty = child.ty;
            return Ok(self.done(open.node, Typed { ty, flags }, NONE));
        }
        self.bound(base, at, bindings, child)?;
        self.w.frames[frame].state += 1;
        if let Some(next) = bindings.get(at + 1) {
            let ty = self.body_type(base, at + 1);
            return Ok(self.child(next.pvb_expr, open.walk.expect(ty)));
        }
        self.check_bindings(base, bindings)?;
        let variables = self.w.values[base];
        let flags = self.close_bindings(base, bindings.len());
        self.w.values.truncate(base);
        self.w.values.push(flags);
        self.annot.scopes.enter();
        self.bind_variables(variables);
        Ok(self.child(*below, open.walk.expect(open.walk.expected)))
    }

    /// `type_binding` (compiler/ml/typecore.ml:5164-5175): a `let` that is an
    /// item. Its variables are bound in the current scope, and
    /// `WalkState::weak` is set when one of its types is not closed. The cost of
    /// [`Walker::enter_let`], and when a body is expansive one walk of the types of
    /// the item's patterns, each node once.
    pub fn value_item(&mut self, bindings: &'a [ValueBinding]) -> Result<(), Stop> {
        self.annot.st.vars.reset(self.annot.c.g.level);
        let base = self.w.values.len();
        let pool = self.w.pats.rows.len();
        let exported = self.w.exports.len() as u32;
        self.open_bindings(bindings, Some(exported))?;
        let end = self.w.pats.rows.len();
        for (at, binding) in bindings.iter().enumerate() {
            let ty = self.body_type(base, at);
            let body = self.expression(binding.pvb_expr, START.expect(ty))?;
            self.bound(base, at, bindings, body)?;
        }
        self.check_bindings(base, bindings)?;
        let variables = self.w.values[base];
        let flags = self.close_bindings(base, bindings.len());
        self.w.values.truncate(base);
        // Every variable was generalized but those `generalize_expansive`
        // lowered.
        if flags & NONEXPANSIVE == 0 {
            let types = self.w.pats.rows[pool..end].iter().map(|pat| pat.ty);
            self.w.weak = self.w.weak || !self.annot.c.closed_schema(types);
        }
        let bound = &self.w.variables[variables as usize..];
        self.w.exports.extend_from_slice(bound);
        self.bind_variables(variables);
        Ok(())
    }

    /// `type_let` up to the bodies (compiler/ml/typecore.ml:4943-5062): one level
    /// more, then every pattern. The variables are made and armed, not bound.
    ///
    /// Slots pushed: the length of `WalkState::variables`, that of the pool,
    /// and a binding's pattern, to which [`Walker::bound`] adds
    /// [`EXPANSIVE`].
    ///
    /// Of an item, whose variables will stand from `exported` on in
    /// `WalkState::exports`, the bindings that are `@deprecated` are kept.
    ///
    /// Cost: 1 step a binding, one comparison an attribute, and
    /// [`Walker::pattern`].
    fn open_bindings(
        &mut self,
        bindings: &[ValueBinding],
        exported: Option<u32>,
    ) -> Result<(), Stop> {
        // 4963.
        self.annot.c.g.begin_def();
        self.begin_patterns();
        let variables = self.w.variables.len() as u32;
        self.w.values.push(variables);
        self.w.values.push(self.w.pats.rows.len() as u32);
        for (at, binding) in bindings.iter().enumerate() {
            #[cfg(test)]
            super::super::steps::tick();
            let first = self.w.variables.len() as u32;
            self.no_warning_scope(&binding.pvb_attributes)?;
            if binding.pvb_jsx_component.is_some() {
                return Err(Stop::Declined(Declined::Jsx));
            }
            if self.annot.arena.value_constraint(binding.pvb_pat).is_some() {
                return Err(Stop::Declined(Declined::Newtype));
            }
            let pat = self.pattern(binding.pvb_pat, Ty(NONE), BinderKind::Let)?;
            self.w.values.push(pat);
            let arena = self.annot.arena;
            let mut attributes = binding.pvb_attributes.iter();
            if let Some(exported) = exported
                && attributes.any(|(name, _)| arena.get_string(name.txt) == "deprecated")
            {
                self.w.deprecated.push(DeprecatedLet {
                    start: exported + first - variables,
                    end: exported + self.w.variables.len() as u32 - variables,
                    binding: at as u32,
                });
            }
        }
        // 5000.
        let forced = self.annot.force();
        self.annotated(forced)?;
        self.arm_variables(variables);
        Ok(())
    }

    /// The body of binding `at` of the bindings whose slots start at `base` is
    /// typed. A pattern that is a variable or `_` has its type: OCaml unifies
    /// the body's with the variable it made for the pattern, at this level
    /// (decision 79). Any other was the type expected of the body; of a polymorphic
    /// one the variables must still be general (`check_univars`, 5100). O(1) and
    /// the lowering, or the walks over the body's type.
    fn bound(
        &mut self,
        base: usize,
        at: usize,
        bindings: &[ValueBinding],
        body: Typed,
    ) -> Result<(), Stop> {
        let binding = &bindings[at];
        let slot = base + 2 + at;
        let pat = self.w.values[slot];
        if self.w.pats.rows[pat as usize].ty.0 == NONE {
            self.lower(binding.pvb_expr, body.ty)?;
            self.settle_pattern(binding.pvb_pat, pat, body.ty);
        } else if self.polymorphic(self.pattern_type(base, at)).is_some() {
            // 5100-5101.
            self.annot.c.g.end_def();
            if body.flags & NONEXPANSIVE == 0 {
                self.annot.c.generalize_expansive(body.ty);
            }
            let vars = base + 2 + bindings.len();
            if !self.stay_general(vars) {
                let loc = self.typed_location(binding.pvb_expr);
                return Err(self.refuse(ErrorKind::LessGeneral, loc, NONE));
            }
            self.w.values.truncate(vars);
        }
        if body.flags & NONEXPANSIVE == 0 {
            self.w.values[slot] |= EXPANSIVE;
        }
        Ok(())
    }

    /// The type the pattern of binding `at` has before its body is typed:
    /// `Ty(NONE)` for a variable. O(1).
    fn pattern_type(&self, base: usize, at: usize) -> Ty {
        self.w.pats.rows[self.w.values[base + 2 + at] as usize].ty
    }

    /// The type expected of the body of binding `at`. When the pattern has a
    /// polymorphic type (5096-5098) it is an instance, one level up, whose
    /// variables are pushed as slots until [`Walker::bound`]. O(1), and for a
    /// polymorphic one `Checker::instance_poly`.
    fn body_type(&mut self, base: usize, at: usize) -> Ty {
        let ty = self.pattern_type(base, at);
        let Some(poly) = self.polymorphic(ty) else {
            return ty;
        };
        self.annot.c.g.begin_def();
        self.instance_poly(true, poly)
    }

    /// `check_binding` of each pattern that is no variable (5118-5137), at the
    /// pattern. O(1) for a variable, whose value matches.
    fn check_bindings(&mut self, base: usize, bindings: &[ValueBinding]) -> Result<(), Stop> {
        for at in 0..bindings.len() {
            let pat = self.w.values[base + 2 + at] & !EXPANSIVE;
            if self.matches_all(pat) {
                continue;
            }
            let loc = self.w.pats.locs[pat as usize];
            let first = self.w.cases.len() as u32;
            self.w.cases.push(Case {
                pat,
                guard: NONE,
                loc,
            });
            let ty = self.w.pats.rows[pat as usize].ty;
            check_binding(self, ty, loc, first)?;
        }
        Ok(())
    }

    /// `type_let` after the bodies (compiler/ml/typecore.ml:5138-5145): the level
    /// is left, `generalize_expansive` of the patterns whose body is expansive,
    /// then `generalize` of all. Whether every body is [`NONEXPANSIVE`].
    ///
    /// Cost: the walks over the types, a node of several patterns once; no step of
    /// its own.
    fn close_bindings(&mut self, base: usize, count: usize) -> u32 {
        self.annot.c.g.end_def();
        let first = self.w.values[base + 1];
        let mut flags = NONEXPANSIVE;
        let mut start = first;
        let generation = self.annot.c.begin_expansive();
        for at in base + 2..base + 2 + count {
            let end = (self.w.values[at] & !EXPANSIVE) + 1;
            if self.w.values[at] & EXPANSIVE != 0 {
                flags = 0;
                for pat in start..end {
                    let ty = self.w.pats.rows[pat as usize].ty;
                    self.annot.c.generalize_expansive_in(generation, ty);
                }
            }
            start = end;
        }
        for pat in first..start {
            let ty = self.w.pats.rows[pat as usize].ty;
            self.annot.c.generalize(ty);
        }
        flags
    }
}
