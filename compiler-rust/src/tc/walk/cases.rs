//! `switch` (CHECKER_REWRITE.md 10.22, decisions 82 and 101). (R5b-2)

use super::super::Stop;
use super::super::decl::predefined_index;
use super::super::exhaust::{self, Case, DelayedMatch, Partial};
use super::super::graph::{GENERIC, NONE, Ty};
use super::super::pattern::{constructor, is_var};
use super::super::scope::{BinderKind, USED};
use super::super::tag_pattern::Taken;
use super::super::unify::Checker;
use super::{Flow, FrameKind, NONEXPANSIVE, Typed, Walk, Walker};
use crate::parse_arena::{ExprIdx, PatIdx};
use crate::parser::ast;
use crate::parser::ast::ExpressionDesc;
use std::ops::Range;

const BOOL: u32 = predefined_index("bool");

// The slots of the frame.
/// The flags of the answer so far.
const FLAGS: usize = 0;
/// The type of what is matched, generalized.
const MATCHED: usize = 1;
/// The type of the bodies: the expected one, else the first body's.
const RESULT: usize = 2;
/// The first case's row in `WalkState::cases`.
const FIRST: usize = 3;
/// One a case and one more: where its variables start in
/// `WalkState::variables`, and where those of the last end.
const VARIABLES: usize = 4;

/// The bit of a [`Frame::state`](super::Frame): the guard of the case is typed.
/// Below it, 0 is what is matched and `n` case `n - 1`.
const GUARDED: u32 = 1 << 31;

/// The cases of a `switch`.
enum Cases<'a> {
    Written(&'a [ast::Case]),
    Let([ast::Case; 1]),
}

impl std::ops::Deref for Cases<'_> {
    type Target = [ast::Case];
    fn deref(&self) -> &[ast::Case] {
        match self {
            Cases::Written(cases) => cases,
            Cases::Let(case) => case,
        }
    }
}

impl<'a> Walker<'a> {
    /// `Pexp_match` (compiler/ml/typecore.ml:2864-2870): what is matched is typed
    /// one level up.
    pub(super) fn enter_switch(&mut self, node: ExprIdx, matched: ExprIdx, walk: Walk) -> Flow {
        self.push_frame(node, FrameKind::Switch, walk);
        self.annot.c.g.begin_def();
        self.child(matched, walk.infer())
    }

    /// The cases of a `switch`, or the one that a `let` of a record is
    /// (`parsetree_viewer::single_record_binding`). O(1).
    fn cases_of(&self, node: ExprIdx) -> Cases<'a> {
        let arena = self.annot.arena;
        match &arena.get_expanded_expr(node).pexp_desc {
            ExpressionDesc::Pexp_match((_, cases)) => Cases::Written(arena.case_list(*cases)),
            ExpressionDesc::Pexp_let((_, bindings, below)) => Cases::Let([ast::Case {
                pc_bar: None,
                pc_lhs: arena.vb_list(*bindings)[0].pvb_pat,
                pc_guard: None,
                pc_rhs: *below,
            }]),
            _ => unreachable!("a switch"),
        }
    }

    /// What is matched, a guard or a body is typed.
    pub(super) fn resume_switch(&mut self, frame: usize, child: Typed) -> Result<Flow, Stop> {
        let open = self.w.frames[frame];
        let base = open.base as usize;
        let cases = &*self.cases_of(open.node);
        if open.state == 0 {
            self.annot.c.g.end_def();
            if child.flags & NONEXPANSIVE == 0 {
                self.annot.c.generalize_expansive(child.ty);
            }
            self.annot.c.generalize(child.ty);
            let first = self.w.cases.len() as u32;
            self.w.values.extend_from_slice(&[
                child.flags & NONEXPANSIVE,
                child.ty.0,
                open.walk.expected.0,
                first,
            ]);
            self.match_patterns(cases, child.ty)?;
            self.w.frames[frame].state = 1;
            return Ok(self.enter_case(cases, 0));
        }
        self.w.values[base + FLAGS] &= child.flags;
        let at = (open.state & !GUARDED) as usize - 1;
        if open.state & GUARDED != 0 {
            self.guard_uses(base, at);
            self.w.frames[frame].state = open.state & !GUARDED;
            return Ok(self.body(cases, at));
        }
        self.leave_scope();
        if self.w.values[base + RESULT] == NONE {
            self.w.values[base + RESULT] = child.ty.0;
        }
        if at + 1 < cases.len() {
            self.w.frames[frame].state += 1;
            return Ok(self.enter_case(cases, at + 1));
        }
        self.leave_switch(open.node, cases)
    }

    /// `type_cases` up to the bodies (4783-4872): every pattern against an instance
    /// of the type matched, then all against each other, then against one more
    /// instance; then the types of all rows are generalized. Patterns that name
    /// a tag can take a copy of the type (`Walker::type_to_take`), and settle their tags
    /// before that last instance (`Walker::close_tags`).
    ///
    /// The instances of a type that is not generic are the type itself, and then
    /// the last two steps have nothing to do. OCaml's `unify_var` with a new
    /// variable (4872) changes no level that is read again and is left out.
    ///
    /// Cost: 1 step a case and [`Walker::pattern`]; a unification a case and an
    /// instance when the type is generic, each quadratic in the DEPTH of the type
    /// (`Checker::occur` once a pair, as in OCaml); the generalization of each row.
    fn match_patterns(&mut self, cases: &[ast::Case], matched: Ty) -> Result<(), Stop> {
        let (matched, taken) = self.type_to_take(cases.iter().map(|case| case.pc_lhs), matched);
        let generic = self.node_of(matched).level == GENERIC;
        let propagate = generic || !self.one_variable(cases);
        let tags = self.w.pats.tags.len() as u32;
        if propagate {
            self.annot.c.g.begin_def();
        }
        let variables = self.w.variables.len() as u32;
        self.w.values.push(variables);
        let rows = self.w.pats.rows.len();
        let first = self.w.cases.len();
        let one = match generic && cases.len() > 1 {
            true => self.take_once(cases.iter().map(|case| case.pc_lhs), matched, taken),
            false => None,
        };
        for case in cases {
            #[cfg(test)]
            super::super::steps::tick();
            let expected = one.unwrap_or_else(|| self.take(matched, taken));
            self.begin_patterns();
            let mark = self.w.variables.len() as u32;
            let pat = self.pattern(case.pc_lhs, expected, BinderKind::Variable)?;
            self.arm_pattern(case.pc_lhs, mark)?;
            let end = self.w.variables.len() as u32;
            self.w.values.push(end);
            let loc = self.w.pats.locs[pat as usize];
            self.w.cases.push(Case {
                pat,
                guard: NONE,
                loc,
            });
        }
        // 4860-4869. Every row of `cases` has the first one's type from here on.
        let type_of =
            |w: &super::WalkState, at: usize| w.pats.rows[w.cases[first + at].pat as usize].ty;
        let one = type_of(self.w, 0);
        for (at, case) in cases.iter().enumerate().skip(1) {
            let ty = type_of(self.w, at);
            // A variable that the first pattern bound is one with its type.
            let g = &mut self.annot.c.g;
            if g.repr(ty) != g.repr(one) && !self.annot.c.unify_uses(ty, one) {
                self.unify_pat(case.pc_lhs, ty, one)?;
            }
        }
        let end = self.w.pats.tags.len() as u32;
        self.close_tags(first as u32..(first + cases.len()) as u32, tags..end)?;
        self.keep_tags(self.w.cases[first].pat, tags, (matched, taken));
        let forced = self.annot.force();
        self.annotated(forced)?;
        // The copy is generic, so that this is 4871's `erase_either` too.
        if generic {
            let instance = self.instance_of(matched);
            self.unify_pat(cases[0].pc_lhs, one, instance)?;
        }
        if propagate {
            self.leave_patterns(rows);
        }
        Ok(())
    }

    /// The level the patterns were typed at is left, and the types of the rows
    /// from `rows` on are generalized (4873-4874). The walks over the types.
    fn leave_patterns(&mut self, rows: usize) {
        self.annot.c.g.end_def();
        for at in rows..self.w.pats.rows.len() {
            let ty = self.w.pats.rows[at].ty;
            self.annot.c.generalize(ty);
        }
    }

    /// The pattern of a parameter of type `ty` (4056-4090): what
    /// [`Walker::match_patterns`] does for one case. Its variables are made, not
    /// bound. [`Walker::pattern`], and for one that is no variable the
    /// generalization of its rows.
    pub(super) fn parameter(&mut self, pattern: PatIdx, ty: Ty) -> Result<(), Stop> {
        self.begin_patterns();
        let generic = self.node_of(ty).level == GENERIC;
        if !generic {
            if self.leaf(pattern, ty, BinderKind::Variable)?.is_some() {
                return Ok(());
            }
            if is_var(self.annot.arena, pattern) {
                self.pattern(pattern, ty, BinderKind::Variable)?;
                return Ok(());
            }
        }
        let (ty, taken) = self.type_to_take(std::iter::once(pattern), ty);
        let generic = generic || taken == Taken::Opened;
        self.annot.c.g.begin_def();
        let rows = self.w.pats.rows.len();
        let tags = self.w.pats.tags.len() as u32;
        let expected = self.take(ty, taken);
        let pat = self.pattern(pattern, expected, BinderKind::Variable)?;
        self.close_tags_of(pat, tags..self.w.pats.tags.len() as u32)?;
        self.keep_tags(pat, tags, (ty, taken));
        let forced = self.annot.force();
        self.annotated(forced)?;
        if generic {
            let instance = self.instance_of(ty);
            let own = self.w.pats.rows[pat as usize].ty;
            self.unify_pat(pattern, own, instance)?;
        }
        self.leave_patterns(rows);
        Ok(())
    }

    /// [`Walker::close_tags`] for the one pattern `pat`, whose tags are
    /// `tags`.
    pub(super) fn close_tags_of(&mut self, pat: u32, tags: Range<u32>) -> Result<(), Stop> {
        if tags.is_empty() {
            return Ok(());
        }
        let first = self.w.cases.len() as u32;
        self.w.cases.push(Case {
            pat,
            guard: NONE,
            loc: self.w.pats.locs[pat as usize],
        });
        self.close_tags(first..first + 1, tags)?;
        self.w.cases.pop();
        Ok(())
    }

    /// `needs_exhaust_check` is false (4803-4813): the one case is a variable or
    /// `_`.
    fn one_variable(&self, cases: &[ast::Case]) -> bool {
        matches!(cases, [only] if is_var(self.annot.arena, only.pc_lhs))
    }

    /// The scope of case `at` with its variables, then its guard or its body.
    /// 1 step a variable.
    fn enter_case(&mut self, cases: &[ast::Case], at: usize) -> Flow {
        let frame = *self.w.frames.last().expect("a frame is open");
        let slot = frame.base as usize + VARIABLES + at;
        let (first, end) = (self.w.values[slot], self.w.values[slot + 1]);
        self.annot.scopes.enter();
        self.bind_case(first, end);
        let Some(guard) = cases[at].pc_guard else {
            return self.body(cases, at);
        };
        self.w.frames.last_mut().expect("a frame is open").state |= GUARDED;
        let bool = constructor(&mut self.annot.c.g, BOOL, &[]);
        self.child(guard, frame.walk.expect(bool))
    }

    /// The body of case `at` is typed next. O(1).
    fn body(&mut self, cases: &[ast::Case], at: usize) -> Flow {
        let frame = *self.w.frames.last().expect("a frame is open");
        let result = Ty(self.w.values[frame.base as usize + RESULT]);
        self.child(cases[at].pc_rhs, frame.walk.expect(result))
    }

    /// The variables of case `at` that its guard uses, for warning 57
    /// (`all_rhs_idents`, compiler/ml/parmatch.ml:2835): no other use of one was met
    /// yet. O(variables of the case), no step.
    fn guard_uses(&mut self, base: usize, at: usize) {
        let slot = base + VARIABLES + at;
        let (first, end) = (self.w.values[slot], self.w.values[slot + 1]);
        let lists = &mut self.w.pats.lists;
        let run = lists.len();
        lists.push(0);
        for at in first..end {
            let binder = self.w.variables[at as usize];
            if self.annot.scopes.binders.used[binder.0 as usize] & USED != 0 {
                lists.push(binder.0);
            }
        }
        lists[run] = (lists.len() - run - 1) as u32;
        let case = self.w.values[base + FIRST] as usize + at;
        self.w.cases[case].guard = run as u32;
    }

    /// `type_cases` after the bodies. The row of the node says what was found:
    /// [`switch_row`].
    fn leave_switch(&mut self, node: ExprIdx, cases: &[ast::Case]) -> Result<Flow, Stop> {
        let frame = *self.w.frames.last().expect("a frame is open");
        let base = frame.base as usize;
        let first = self.w.values[base + FIRST];
        let end = first + cases.len() as u32;
        let matched = Ty(self.w.values[base + MATCHED]);
        let checked = !self.one_variable(cases);
        let mut partial = Partial::Total;
        if checked || cases[0].pc_guard.is_some() {
            partial = self.check_cases(node, matched, first..end, checked)?;
        }
        let flags = self.w.values[base + FLAGS];
        let ty = Ty(self.w.values[base + RESULT]);
        let variables = self.w.values[base + VARIABLES];
        self.drop_variables(variables);
        self.pop_frame();
        let ty = self.instance_of(ty);
        Ok(self.done(node, Typed { ty, flags }, switch_row(first, partial)))
    }

    /// The two checks of a match at `node` (4911-4934): are all values of `ty`
    /// matched, now; and with `delayed` whether every case is needed, at the end
    /// of the unit. [`kept_type`] and `exhaust::check_partial`.
    pub(super) fn check_cases(
        &mut self,
        node: ExprIdx,
        ty: Ty,
        cases: Range<u32>,
        delayed: bool,
    ) -> Result<Partial, Stop> {
        if let [only] = self.w.cases[cases.start as usize..cases.end as usize]
            && only.guard == NONE
            && self.matches_all(only.pat)
        {
            return Ok(Partial::Total);
        }
        self.annot.c.g.begin_def();
        let ty = self.checked_type(self.w.cases[cases.start as usize].pat, ty);
        let ty = kept_type(self.annot.c, ty);
        let loc = self.location(node);
        let partial = exhaust::check_partial(self, ty, loc, cases.clone())?;
        if delayed {
            let row = self.w.delayed.len() as u32;
            self.w.delayed.push(DelayedMatch {
                ty,
                first: cases.start,
                len: cases.end - cases.start,
            });
            self.annot.scopes.arm_match(row);
        }
        self.annot.c.g.end_def();
        Ok(partial)
    }
}

/// The type matched as it is now (`Subst.for_saving`,
/// compiler/ml/typecore.ml:4908-4913): the check at the end of the unit does not see
/// what its variables become later. A type without a variable that can be bound is
/// itself, but not while a speculation is open: undone, the type may have variables
/// again. The walks over the type.
fn kept_type(c: &mut Checker, ty: Ty) -> Ty {
    if c.g.speculation_depth == 0 && c.closed_schema([ty]) {
        return ty;
    }
    let token = c.g.speculate();
    let level = std::mem::replace(&mut c.g.level, 0);
    c.generalize(ty);
    c.g.level = level;
    let kept = c.copy(ty);
    c.restore(token);
    kept
}

/// `ExprRow::resolved` of a `switch`: its first case in `WalkState::cases`, and
/// whether a value matches none (bit 31).
pub fn switch_row(first: u32, partial: Partial) -> u32 {
    match partial {
        Partial::Total => first,
        Partial::Partial => first | 1 << 31,
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::graph::{Mode, VAR};
    use super::super::super::r3_tests::{INT, checker, constr_at, var_at};
    use super::*;

    /// The type a `switch` matched in an attempt that was undone stays what it was,
    /// for the check at the end of the unit.
    #[test]
    fn a_kept_type_outlives_an_attempt() {
        let c = &mut checker(Mode::Success);
        let matched = var_at(c, 1);
        let int = constr_at(c, 1, INT, &[]);
        let token = c.g.speculate();
        c.unify(matched, int).unwrap();
        let kept = kept_type(c, matched);
        c.restore(token);
        assert_eq!(c.g.nodes[matched.0 as usize].tag(), VAR);
        let kept = c.g.repr(kept);
        assert_eq!(c.g.nodes[kept.0 as usize].a, INT);
    }
}
