//! `switch` and `try` (CHECKER_REWRITE.md 10.22, decisions 82, 101, 132 and 133).
//! (R5b-2, R5b-6)

use super::super::Stop;
use super::super::decl::{EXN, predefined_index};
use super::super::exhaust::{self, Case, DelayedMatch, Partial};
use super::super::graph::{GENERIC, NONE, Ty};
use super::super::outside::Declines;
use super::super::pattern::{constructor, is_var};
use super::super::scope::{BinderKind, USED, environment_of};
use super::super::tag_pattern::Taken;
use super::super::unify::Checker;
use super::{ErrorKind, Flow, Frame, FrameKind, NONEXPANSIVE, Typed, Walk, Walker};
use crate::parse_arena::{ExprIdx, ParseArena, PatIdx};
use crate::parser::ast;
use crate::parser::ast::{ExpressionDesc, PatternDesc};
use std::ops::Range;

const BOOL: u32 = predefined_index("bool");

// The slots of the frame.
/// The flags of the answer so far.
const FLAGS: usize = 0;
/// The type of what is matched by the run, generalized.
pub(super) const MATCHED: usize = 1;
/// The type of the bodies: the expected one, else the first body's.
pub(super) const RESULT: usize = 2;
/// The `ExprRow::resolved` of the node: [`switch_row`].
const ROW: usize = 3;
/// The first case of the run in `WalkState::cases`.
pub(super) const FIRST: usize = 4;
/// The case of the run that is being typed, in `WalkState::cases`.
pub(super) const POOLED: usize = 5;
/// One a case of the run and one more: where its variables start in
/// `WalkState::variables`, and where those of the last end.
pub(super) const VARIABLES: usize = 6;

// The parts of a [`Frame::state`].
/// 0 is what is matched, or the body of a `try`, and `n` case `n - 1` as it is
/// written.
const CASE: u32 = (1 << 27) - 1;
/// The run is a match with GADTs, the last of `WalkState::stated`. (R6c)
const STATED: u32 = 1 << 27;
/// The `finally` of a `try`.
const FINALLY: u32 = 1 << 28;
/// The second run of a `switch`: its exceptions.
const SECOND: u32 = 1 << 29;
/// A `switch` with a case of an exception.
const SPLIT: u32 = 1 << 30;
/// The guard of the case is typed.
const GUARDED: u32 = 1 << 31;

/// Which of the cases that are written are typed together. OCaml makes two lists
/// (`split_cases`, compiler/ml/typecore.ml:2870-2876): the values, all of them, come
/// before the exceptions. (R5b-6)
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Run {
    /// Of a `try`, or of a `switch` without `exception`.
    All,
    Values,
    Exceptions,
}

impl Run {
    fn of(frame: Frame) -> Run {
        match (frame.state & SPLIT, frame.state & SECOND) {
            (0, _) => Run::All,
            (_, 0) => Run::Values,
            _ => Run::Exceptions,
        }
    }

    /// The pattern `case` has in this run, when it is one of it. O(1).
    pub(super) fn pattern(self, arena: &ParseArena, case: &ast::Case) -> Option<PatIdx> {
        let written = case.pc_lhs;
        match self {
            Run::All => Some(written),
            Run::Values => exception(arena, written).is_none().then_some(written),
            Run::Exceptions => exception(arena, written),
        }
    }

    /// The first case of this run from `at` on. 1 step a case looked at, so each is
    /// looked at once a run.
    fn next(self, arena: &ParseArena, cases: &[ast::Case], at: usize) -> Option<usize> {
        let found = cases[at..].iter().position(|case| {
            #[cfg(test)]
            super::super::steps::tick();
            self.pattern(arena, case).is_some()
        });
        found.map(|skipped| at + skipped)
    }
}

/// `p` of the pattern `exception p`.
fn exception(arena: &ParseArena, pattern: PatIdx) -> Option<PatIdx> {
    match arena.get_pat(pattern).ppat_desc {
        PatternDesc::Ppat_exception(below) => Some(below),
        _ => None,
    }
}

/// The cases of a `switch` or a `try`.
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

    /// `Pexp_try` (compiler/ml/typecore.ml:2909-2940): the body, the handlers, then
    /// `finally`. So the body says what the handlers are to be.
    pub(super) fn enter_try(&mut self, node: ExprIdx, body: ExprIdx, walk: Walk) -> Flow {
        self.w.rows.unbridged = true;
        self.push_frame(node, FrameKind::Try, walk);
        self.child(body, walk.expect(walk.expected))
    }

    /// The cases of a `switch` or a `try`, or the one that a `let` of a record is
    /// (`parsetree_viewer::single_record_binding`). O(1).
    fn cases_of(&self, node: ExprIdx) -> Cases<'a> {
        let arena = self.annot.arena;
        match &arena.get_expanded_expr(node).pexp_desc {
            ExpressionDesc::Pexp_match((_, cases)) | ExpressionDesc::Pexp_try((_, cases, _)) => {
                Cases::Written(arena.case_list(*cases))
            }
            ExpressionDesc::Pexp_let((_, bindings, below)) => Cases::Let([ast::Case {
                pc_bar: None,
                pc_lhs: arena.vb_list(*bindings)[0].pvb_pat,
                pc_guard: None,
                pc_rhs: *below,
            }]),
            _ => unreachable!("a switch or a try"),
        }
    }

    /// What is matched, a guard or a body is typed. The first time 1 step a case:
    /// is it one of an exception.
    pub(super) fn resume_switch(&mut self, frame: usize, child: Typed) -> Result<Flow, Stop> {
        let open = self.w.frames[frame];
        let cases = &*self.cases_of(open.node);
        if open.state != 0 {
            return self.resume_case(cases, child);
        }
        self.annot.c.g.end_def();
        if child.flags & NONEXPANSIVE == 0 {
            self.annot.c.generalize_expansive(child.ty);
        }
        self.annot.c.generalize(child.ty);
        let expected = open.walk.expected.0;
        let slots = [child.flags & NONEXPANSIVE, NONE, expected, NONE, NONE, NONE];
        self.w.values.extend_from_slice(&slots);
        let arena = self.annot.arena;
        if Run::Exceptions.next(arena, cases, 0).is_some() {
            if Run::Values.next(arena, cases, 0).is_none() {
                let loc = self.location(open.node);
                return Err(self.refuse(ErrorKind::NoValueClauses, loc, NONE));
            }
            self.w.frames[frame].state = SPLIT;
        }
        self.start_run(cases, child.ty)
    }

    /// The body, a guard, a handler or `finally` is typed. The answer is
    /// expansive, whatever is in it (the last case of `is_nonexpansive`, 2133).
    pub(super) fn resume_try(&mut self, frame: usize, child: Typed) -> Result<Flow, Stop> {
        let open = self.w.frames[frame];
        let cases = &*self.cases_of(open.node);
        let expression = &self.annot.arena.get_expanded_expr(open.node).pexp_desc;
        let ExpressionDesc::Pexp_try((body, _, finally)) = expression else {
            unreachable!("the frame of a try");
        };
        if open.state & FINALLY != 0 {
            let finally = finally.expect("a finally");
            // One that always throws ends the `try`: no warning 21 (2914-2920).
            self.leave_statement(finally, child, false)?;
            return Ok(self.leave_cases());
        }
        if open.state != 0 {
            return self.resume_case(cases, child);
        }
        let result = if open.walk.expected.0 == NONE {
            self.lower(*body, child.ty)?;
            child.ty.0
        } else {
            open.walk.expected.0
        };
        let slots = [0, NONE, result, NONE, NONE, NONE];
        self.w.values.extend_from_slice(&slots);
        if cases.is_empty() {
            return Ok(self.finally());
        }
        let exn = self.exn();
        self.start_run(cases, exn)
    }

    /// What a handler is matched against: a generic `exn` (`Predef.type_exn ()`, 2897
    /// and 2912), so that each use of a variable bound to all of it has a type of its
    /// own. One node.
    fn exn(&mut self) -> Ty {
        let ty = self.nullary(EXN);
        self.annot.c.g.nodes[ty.0 as usize].level = GENERIC;
        ty
    }

    /// The `finally` of the innermost frame, a `try`, or its answer: outside of
    /// every loop around it, since a `break` there would cancel how the `try` was
    /// left (2914-2924). O(1).
    fn finally(&mut self) -> Flow {
        let frame = self.w.frames.last_mut().expect("a frame is open");
        let expression = &self.annot.arena.get_expanded_expr(frame.node).pexp_desc;
        let ExpressionDesc::Pexp_try((_, _, finally)) = expression else {
            unreachable!("the frame of a try");
        };
        let Some(finally) = *finally else {
            return self.leave_cases();
        };
        frame.state = FINALLY;
        let walk = frame.walk.in_finally();
        self.statement(finally, walk)
    }

    /// The patterns of a run of the innermost frame's cases against `matched`, then
    /// its first case. [`Walker::match_patterns`].
    fn start_run(&mut self, cases: &[ast::Case], matched: Ty) -> Result<Flow, Stop> {
        let frame = *self.w.frames.last().expect("a frame is open");
        let run = Run::of(frame);
        let base = frame.base as usize;
        let first = self.w.cases.len() as u32;
        self.w.values.truncate(base + VARIABLES);
        self.w.values[base + MATCHED] = matched.0;
        self.w.values[base + FIRST] = first;
        self.w.values[base + POOLED] = first;
        if self.w.stated_matches && self.run_contains_gadt(cases, run)? {
            self.w.frames.last_mut().expect("a frame is open").state |= STATED;
            self.match_stated(cases, run, matched, base)?;
        } else {
            self.match_patterns(cases, run, matched)?;
        }
        if run == Run::Values {
            self.w.rows.unbridged = true;
            // The row after the values says where the exceptions start.
            self.w.cases.push(Case {
                pat: NONE,
                guard: NONE,
                loc: NONE,
            });
        }
        let at = run.next(self.annot.arena, cases, 0);
        self.enter_case(cases, at.expect("a run has a case"))
    }

    /// A guard or a body of the innermost frame's run is typed.
    fn resume_case(&mut self, cases: &[ast::Case], child: Typed) -> Result<Flow, Stop> {
        let frame = self.w.frames.last_mut().expect("a frame is open");
        let open = *frame;
        let base = open.base as usize;
        frame.state &= !GUARDED;
        self.w.values[base + FLAGS] &= child.flags;
        let at = (open.state & CASE) as usize - 1;
        if open.state & GUARDED != 0 {
            self.guard_uses(base);
            return Ok(self.body(cases, at));
        }
        self.leave_scope();
        if open.state & STATED != 0 {
            self.leave_stated_body();
        } else if self.w.values[base + RESULT] == NONE {
            self.w.values[base + RESULT] = child.ty.0;
        }
        self.w.values[base + POOLED] += 1;
        match Run::of(open).next(self.annot.arena, cases, at + 1) {
            Some(next) => self.enter_case(cases, next),
            None => self.leave_run(cases),
        }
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
    fn match_patterns(&mut self, cases: &[ast::Case], run: Run, matched: Ty) -> Result<(), Stop> {
        let arena = self.annot.arena;
        let written = || cases.iter().filter_map(|case| run.pattern(arena, case));
        let (matched, taken) = self.type_to_take(written(), matched);
        let generic = self.node_of(matched).level == GENERIC;
        let propagate = generic || !self.one_variable(cases, run);
        let tags = self.w.pats.tags.len() as u32;
        if propagate {
            self.annot.c.g.begin_def();
        }
        let variables = self.w.variables.len() as u32;
        self.w.values.push(variables);
        // The slot of the end of the first case's variables, after that of their start.
        let ends = self.w.values.len();
        let rows = self.w.pats.rows.len();
        let first = self.w.cases.len();
        let instance = match generic && cases.len() > 1 {
            true => self.take_once(written(), matched, taken),
            false => None,
        };
        for case in cases {
            #[cfg(test)]
            super::super::steps::tick();
            let Some(pattern) = run.pattern(arena, case) else {
                continue;
            };
            let expected = instance.map_or_else(|| self.take(matched, taken), |(ty, _)| ty);
            self.begin_patterns();
            let mark = self.w.variables.len() as u32;
            let pat = self.pattern(pattern, expected, BinderKind::Variable)?;
            self.arm_variables(mark);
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
        let first_pattern = written().next().expect("a run has a case");
        for (at, pattern) in written().enumerate().skip(1) {
            let ty = type_of(self.w, at);
            // A variable that the first pattern bound is one with its type.
            let g = &mut self.annot.c.g;
            if g.repr(ty) != g.repr(one) {
                self.pattern_environment(ends + at - 1);
                if !self.annot.c.unify_uses(&mut Declines, ty, one) {
                    self.unify_pat(pattern, ty, one)?;
                }
            } else if let Some((_, true)) = instance {
                // They are two types in OCaml, and unifying them expands.
                self.pattern_environment(ends + at - 1);
                self.annot.c.check_env();
            }
        }
        self.set_environment();
        let end = self.w.pats.tags.len() as u32;
        self.close_tags(first as u32..self.w.cases.len() as u32, tags..end)?;
        self.keep_tags(self.w.cases[first].pat, tags, (matched, taken));
        let forced = self.annot.force();
        self.annotated(forced)?;
        // The copy is generic, so that this is 4871's `erase_either` too.
        if generic {
            let instance = self.instance_of(matched);
            self.pattern_environment(ends - 1);
            self.unify_pat(first_pattern, one, instance)?;
            self.set_environment();
        }
        if propagate {
            self.leave_patterns(rows);
        }
        Ok(())
    }

    /// The kernel is given the environment with the variables between the slots `at` and
    /// `at + 1` of `WalkState::values`, a pattern's, which are not in scope yet
    /// (`ext_env`, 4861). O(1).
    pub(super) fn pattern_environment(&mut self, at: usize) {
        let [first, end] = [self.w.values[at], self.w.values[at + 1]];
        self.with_variables(first, end);
    }

    /// The same of the variables from `first` to `end`: that of the last, or the one
    /// that is there without any. O(1).
    pub(super) fn with_variables(&mut self, first: u32, end: u32) {
        if first != end {
            let last = self.w.variables[end as usize - 1];
            self.annot.c.set_env(environment_of(last));
        } else {
            self.set_environment();
        }
    }

    /// The level the patterns were typed at is left, and the types of the rows
    /// from `rows` on are generalized (4873-4874). The walks over the types.
    pub(super) fn leave_patterns(&mut self, rows: usize) {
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
        let mark = self.w.variables.len() as u32;
        let pat = self.pattern(pattern, expected, BinderKind::Variable)?;
        self.close_tags_of(pat, tags..self.w.pats.tags.len() as u32)?;
        self.keep_tags(pat, tags, (ty, taken));
        let forced = self.annot.force();
        self.annotated(forced)?;
        if generic {
            let instance = self.instance_of(ty);
            let own = self.w.pats.rows[pat as usize].ty;
            self.with_variables(mark, self.w.variables.len() as u32);
            self.unify_pat(pattern, own, instance)?;
            self.set_environment();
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

    /// `needs_exhaust_check` is false (4803-4813): the one case of the run is a
    /// variable or `_`. No step; at worst O(cases), for a run of one.
    fn one_variable(&self, cases: &[ast::Case], run: Run) -> bool {
        let arena = self.annot.arena;
        let mut patterns = cases.iter().filter_map(|case| run.pattern(arena, case));
        let first = patterns.next().expect("a run has a case");
        is_var(arena, first) && patterns.next().is_none()
    }

    /// Whether the first case of the run has a guard. As
    /// [`Walker::one_variable`].
    pub(super) fn guarded(&self, cases: &[ast::Case], run: Run) -> bool {
        let arena = self.annot.arena;
        let mut run = cases
            .iter()
            .filter(|case| run.pattern(arena, case).is_some());
        run.next().expect("a run has a case").pc_guard.is_some()
    }

    /// The scope of case `at` with its variables, then its guard or its body.
    /// 1 step a variable.
    fn enter_case(&mut self, cases: &[ast::Case], at: usize) -> Result<Flow, Stop> {
        let frame = self.w.frames.last_mut().expect("a frame is open");
        frame.state = frame.state & !(CASE | GUARDED) | (at as u32 + 1);
        if cases[at].pc_guard.is_some() {
            frame.state |= GUARDED;
        }
        let frame = *frame;
        if frame.state & STATED != 0 {
            let written = Run::of(frame).pattern(self.annot.arena, &cases[at]);
            self.enter_stated_body(written.expect("of the run"), frame.base as usize)?;
        }
        let (first, end) = self.case_variables(frame.base as usize);
        self.annot.scopes.enter();
        self.bind_case(first, end);
        let Some(guard) = cases[at].pc_guard else {
            return Ok(self.body(cases, at));
        };
        let bool = constructor(&mut self.annot.c.g, BOOL, &[]);
        Ok(self.child(guard, frame.walk.expect(bool)))
    }

    /// The variables of the case that is typed, in `WalkState::variables`. O(1).
    fn case_variables(&self, base: usize) -> (u32, u32) {
        let slots = &self.w.values[base..];
        let slot = VARIABLES + (slots[POOLED] - slots[FIRST]) as usize;
        (slots[slot], slots[slot + 1])
    }

    /// The body of case `at` is typed next. O(1).
    fn body(&mut self, cases: &[ast::Case], at: usize) -> Flow {
        let frame = *self.w.frames.last().expect("a frame is open");
        let result = match frame.state & STATED {
            0 => Ty(self.w.values[frame.base as usize + RESULT]),
            _ => self.w.stated.last().expect("an open match").body,
        };
        self.child(cases[at].pc_rhs, frame.walk.expect(result))
    }

    /// The variables of the case that is typed that its guard uses, for warning 57
    /// (`all_rhs_idents`, compiler/ml/parmatch.ml:2835): no other use of one was met
    /// yet. O(variables of the case), no step.
    fn guard_uses(&mut self, base: usize) {
        let (first, end) = self.case_variables(base);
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
        let case = self.w.values[base + POOLED] as usize;
        self.w.cases[case].guard = run as u32;
    }

    /// `type_cases` after the bodies of a run, then what comes after it: the
    /// exceptions, `finally` or the answer. Of exceptions nobody asks whether they are
    /// all of them (`partial_flag`, 2898 and 2913).
    fn leave_run(&mut self, cases: &[ast::Case]) -> Result<Flow, Stop> {
        let frame = *self.w.frames.last().expect("a frame is open");
        let (node, base) = (frame.node, frame.base as usize);
        let run = Run::of(frame);
        let (first, end) = (self.w.values[base + FIRST], self.w.values[base + POOLED]);
        let matched = Ty(self.w.values[base + MATCHED]);
        let checked = !self.one_variable(cases, run);
        let handlers = frame.kind == FrameKind::Try;
        if frame.state & STATED != 0 {
            let partial = self.leave_stated(node, cases, run, base, checked)?;
            self.w.values[base + ROW] = switch_row(first, partial);
        } else if handlers || run == Run::Exceptions {
            if checked {
                self.delay_check(matched, first..end);
            }
            if handlers {
                self.w.values[base + ROW] = first;
            }
        } else {
            let mut partial = Partial::Total;
            if checked || self.guarded(cases, run) {
                partial = self.check_cases(node, matched, first..end, checked)?;
            }
            self.w.values[base + ROW] = switch_row(first, partial);
        }
        let variables = self.w.values[base + VARIABLES];
        self.drop_variables(variables);
        if run == Run::Values {
            self.w.cases[end as usize].pat = self.w.cases.len() as u32;
            self.w.frames.last_mut().expect("a frame is open").state = SPLIT | SECOND;
            self.w.values[base + FLAGS] = 0;
            let exn = self.exn();
            return self.start_run(cases, exn);
        }
        Ok(if handlers {
            self.finally()
        } else {
            self.leave_cases()
        })
    }

    /// The answer of the innermost frame, a `switch` or a `try`. The copy of the
    /// type's generic part.
    fn leave_cases(&mut self) -> Flow {
        let frame = self.w.frames.last().expect("a frame is open");
        let (node, base) = (frame.node, frame.base as usize);
        let slots = &self.w.values[base..];
        let (flags, ty, row) = (slots[FLAGS], Ty(slots[RESULT]), slots[ROW]);
        self.pop_frame();
        let ty = self.instance_of(ty);
        self.done(node, Typed { ty, flags }, row)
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
        let partial = self.check_cases_here(node, ty, cases, delayed)?;
        self.annot.c.g.end_def();
        Ok(partial)
    }

    /// [`Walker::check_cases`] of a match on a GADT, which has its level already.
    pub(super) fn check_stated_cases(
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
        self.check_cases_here(node, ty, cases, delayed)
    }

    fn check_cases_here(
        &mut self,
        node: ExprIdx,
        ty: Ty,
        cases: Range<u32>,
        delayed: bool,
    ) -> Result<Partial, Stop> {
        let ty = self.checked_type(self.w.cases[cases.start as usize].pat, ty);
        let ty = kept_type(self.annot.c, ty);
        let loc = self.location(node);
        let partial = exhaust::check_partial(self, ty, loc, cases.clone())?;
        if delayed {
            self.delay_check(ty, cases);
        }
        Ok(partial)
    }

    /// Whether every case of a match is needed is asked at the end of the unit
    /// (`Delayed_checks`, 4925-4931). O(1).
    pub(super) fn delay_check(&mut self, ty: Ty, cases: Range<u32>) {
        let row = self.w.delayed.len() as u32;
        self.w.delayed.push(DelayedMatch {
            ty,
            first: cases.start,
            len: cases.end - cases.start,
            arm: self.annot.c.arms.current,
            level: self.annot.c.g.level,
        });
        self.annot.scopes.arm_match(row);
    }
}

/// The type matched as it is now (`Subst.for_saving`,
/// compiler/ml/typecore.ml:4908-4913): the check at the end of the unit does not see
/// what its variables become later. A type without a variable that can be bound is
/// itself, but not while a speculation is open: undone, the type may have variables
/// again. No memorized expansion is forgotten: OCaml only copies here, so the graph's own
/// walks are used and not the checker's. The walks over the type.
fn kept_type(c: &mut Checker, ty: Ty) -> Ty {
    if c.g.speculation_depth == 0 && c.arms.is_empty() && c.closed_schema([ty]) {
        return ty;
    }
    copied_type(c, ty)
}

/// A copy of `ty` as it is now at the current level, its variables too. The walks over the
/// type.
pub fn copied_type(c: &mut Checker, ty: Ty) -> Ty {
    let token = c.g.speculate();
    let level = std::mem::replace(&mut c.g.level, 0);
    c.g.generalize(ty);
    c.g.level = level;
    let kept = c.copy(ty);
    c.g.restore(token);
    kept
}

/// `ExprRow::resolved` of a `switch`: its first case in `WalkState::cases`, and
/// whether a value matches none (bit 31). When it has cases of exceptions, the row
/// after those of the values has as `pat` the first row of the exceptions. Of a `try`
/// it is the first handler's row, [`NONE`] without one.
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
        c.unify(&mut Declines, matched, int).unwrap();
        let kept = kept_type(c, matched);
        c.restore(token);
        assert_eq!(c.g.nodes[matched.0 as usize].tag(), VAR);
        let kept = c.g.repr(kept);
        assert_eq!(c.g.nodes[kept.0 as usize].a, INT);
    }
}
