//! `Parmatch` on the pool of patterns (CHECKER_REWRITE.md 10.22, decision
//! 88): which values no case matches, and which cases match nothing. (R5b-4)

pub(crate) mod check;
mod host;
pub(crate) mod matrix;
pub(crate) mod print;

#[cfg(test)]
mod compare_tests;
#[cfg(test)]
mod generate;
#[cfg(test)]
mod matrix_tests;

use self::check::Exhaust;
use self::host::Asked;
use super::arms::ArmId;
use super::Stop;
use super::decl::predefined_index;
use super::graph::{NONE, Ty};
use super::scope::{ARMED_IGNORED, ARMED_MATCH, ARMED_OPEN};
use super::walk::Walker;
use std::ops::Range;

/// A case of a match: 12 bytes. The cases of one match are a run of
/// `WalkState::cases`, which live until the delayed checks have run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Case {
    /// Its pattern in the pool.
    pub pat: u32,
    /// `NONE` for a case without a guard; else the start of a run of
    /// `Pats::lists`: a count, then the variables of the case that its guard
    /// uses (`all_rhs_idents`, compiler/ml/parmatch.ml:2835). The arm of the
    /// cases writes it when it leaves the guard: a variable of the case has
    /// no use before.
    pub guard: u32,
    /// Where the case's pattern is.
    pub loc: u32,
}

/// A match whose [`check_unused`] waits for the end of the unit
/// (`add_delayed_check`, compiler/ml/typecore.ml:4918-4928): 20 bytes, a row of
/// `WalkState::delayed`. `Scopes::arm_match` gives it its place among the
/// unused binders, which decides the order of the warnings.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct DelayedMatch {
    pub ty: Ty,
    /// Its cases, a run of `WalkState::cases`.
    pub first: u32,
    pub len: u32,
    /// Where it stands: its patterns are typed under the equations of this arm (`env`,
    /// compiler/ml/typecore.ml:4925-4931). (R6c)
    pub arm: ArmId,
    /// The level it was typed at, that of the existential types of its patterns.
    pub level: u32,
}

/// `Typedtree.partial`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Partial {
    Total,
    Partial,
}

/// `check_partial` (compiler/ml/typecore.ml:1943-1952), at once: warning 8
/// when a value of `ty` matches none of `cases`. (R5b-4)
///
/// The steps of `Exhaust::partial`; the tables are the worker's.
pub fn check_partial(
    w: &mut Walker<'_>,
    ty: Ty,
    loc: u32,
    cases: Range<u32>,
) -> Result<Partial, Stop> {
    partial(w, ty, loc, cases, None)
}

/// [`check_partial`] of the pattern of a `let` (compiler/ml/typecore.ml:
/// 5113-5137): one of an option or a result says that `let?` would do, when
/// the unit may use it. The steps of [`Walker::concrete`] then.
pub fn check_binding(w: &mut Walker<'_>, ty: Ty, loc: u32, case: u32) -> Result<Partial, Stop> {
    const OPTION: u32 = predefined_index("option");
    const RESULT: u32 = predefined_index("result");
    let unwraps = w.w.let_unwrap
        && w.concrete(ty)
            .is_some_and(|ty| matches!(ty.declaration, OPTION | RESULT));
    let hint = "Hint: You can use `let?` to automatically unwrap this expression.";
    partial(w, ty, loc, case..case + 1, unwraps.then_some(hint))
}

fn partial(
    w: &mut Walker<'_>,
    ty: Ty,
    loc: u32,
    cases: Range<u32>,
    hint: Option<&str>,
) -> Result<Partial, Stop> {
    let level = w.annot.c.g.level;
    check(w, ty, level, cases, |checks, host, cases| {
        checks.partial(host, loc, cases, hint)
    })
}

/// `Parmatch.pressure_variants` (compiler/ml/parmatch.ml:1808) of the patterns of
/// `cases`: their polymorphic variants are closed where the patterns leave
/// nothing out. (R6b)
///
/// The steps of `Exhaust::close_variants`.
pub fn close_variants(w: &mut Walker<'_>, cases: Range<u32>) -> Result<(), Stop> {
    // No counterexample is typed, so no type is asked for.
    check(w, Ty(NONE), 0, cases, |checks, host, cases| {
        checks.close_variants(host, cases);
        Ok(())
    })
}

/// `check_unused` (compiler/ml/typecore.ml:1954-1959) and
/// `Parmatch.check_ambiguous_bindings` of a match, at once or from the list of
/// delayed checks: warnings 11, 12 and 57. (R5b-4)
///
/// The steps of `Exhaust::unused` and `Exhaust::ambiguous`.
pub fn check_unused(w: &mut Walker<'_>, ty: Ty, level: u32, cases: Range<u32>) -> Result<(), Stop> {
    check(w, ty, level, cases, |checks, host, cases| {
        checks.unused(host, cases)?;
        checks.ambiguous(host, cases);
        Ok(())
    })
}

/// What waits for the end of the unit, in the order it was armed
/// (`force_delayed_checks`, compiler/ml/delayed_checks.ml:8): the matches, the
/// arguments of `ignore`, and the binders and opens nobody used. Each is asked under
/// the set of warnings it was armed in. What the unit exports is marked before
/// (`Scopes::mark_exported`).
///
/// 1 step an entry, [`check_unused`] of a match, and `Scopes::keep_used_patterns`.
pub fn check_delayed(w: &mut Walker<'_>) -> Result<(), Stop> {
    w.annot.scopes.keep_used_patterns();
    let mut run = 0;
    for at in 0..w.annot.scopes.armed.len() {
        let scopes = &mut *w.annot.scopes;
        scopes.warning_sets.enter_armed(at as u32, &mut run);
        let entry = scopes.armed[at];
        if entry & ARMED_OPEN != 0 || entry & (ARMED_MATCH | ARMED_IGNORED) == 0 {
            scopes.finish_entry(entry);
            continue;
        }
        #[cfg(test)]
        super::steps::tick();
        if entry & ARMED_MATCH != 0 {
            let row = w.w.delayed[(entry & !ARMED_MATCH) as usize];
            w.annot.c.go_to(row.arm);
            // 4926: before the unused cases of the same match.
            w.check_absent(w.w.cases[row.first as usize])?;
            // OCaml's level is above every name by then (`init_def`, typecore.ml:4038), so
            // that a new variable can be a locally abstract type.
            let level = std::mem::replace(&mut w.annot.c.g.level, row.level);
            let checked = check_unused(w, row.ty, row.level, row.first..row.first + row.len);
            w.annot.c.g.level = level;
            checked?;
        } else {
            w.check_ignored(entry & !ARMED_IGNORED);
        }
    }
    w.annot.c.go_to(ArmId::UNIT);
    w.annot.scopes.warning_sets.current = 0;
    Ok(())
}

/// Run `checks` with the worker's tables, which are put back. O(1) around it.
fn check<T>(
    w: &mut Walker<'_>,
    ty: Ty,
    level: u32,
    range: Range<u32>,
    checks: impl FnOnce(&mut Exhaust, &mut Asked<'_, '_>, &[Case]) -> Result<T, Stop>,
) -> Result<T, Stop> {
    let mut tables = w.w.exhaust.take().unwrap_or_default();
    // No case is added while one match is checked.
    let cases = std::mem::take(&mut w.w.cases);
    let mut host = Asked::new(w, ty, level);
    let range = range.start as usize..range.end as usize;
    let result = checks(&mut tables, &mut host, &cases[range]);
    let stopped = host.stopped.get();
    w.w.cases = cases;
    w.w.exhaust = Some(tables);
    match stopped {
        Some(stop) => Err(stop),
        None => result,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<Case>(), 12);
        assert_eq!(std::mem::size_of::<DelayedMatch>(), 20);
        assert_eq!(std::mem::size_of::<Partial>(), 1);
        assert_eq!(std::mem::size_of::<Result<Partial, Stop>>(), 2);
    }
}
