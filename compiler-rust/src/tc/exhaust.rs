//! `Parmatch` on the pool of patterns (CHECKER_REWRITE.md 10.22, decision
//! 88): which values no case matches, and which cases match nothing. R5b-4 owns
//! the file; until it is built both functions decline.

pub(crate) mod check;
pub(crate) mod matrix;
pub(crate) mod print;

#[cfg(test)]
mod compare_tests;
#[cfg(test)]
mod generate;
#[cfg(test)]
mod matrix_tests;

use super::graph::Ty;
use super::walk::Walker;
use super::{Declined, Stop};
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
/// (`add_delayed_check`, compiler/ml/typecore.ml:4918-4928): 16 bytes, a row of
/// `WalkState::delayed`. `Scopes::arm_match` gives it its place among the
/// unused binders, which decides the order of the warnings.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct DelayedMatch {
    pub ty: Ty,
    /// Its cases, a run of `WalkState::cases`.
    pub first: u32,
    pub len: u32,
    /// The set of warnings that was on.
    pub warnings: u32,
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
pub fn check_partial(
    _w: &mut Walker<'_>,
    _ty: Ty,
    _loc: u32,
    _cases: Range<u32>,
) -> Result<Partial, Stop> {
    Err(Stop::Declined(Declined::Exhaustiveness))
}

/// `Parmatch.pressure_variants` (compiler/ml/parmatch.ml:1808) of the patterns of
/// `cases`: their polymorphic variants are closed where the patterns leave
/// nothing out. (R6b)
///
/// The steps of `Exhaust::close_variants`.
pub fn close_variants(_w: &mut Walker<'_>, _cases: Range<u32>) -> Result<(), Stop> {
    Err(Stop::Declined(Declined::Exhaustiveness))
}

/// `check_unused` (compiler/ml/typecore.ml:1954-1959) and
/// `Parmatch.check_ambiguous_bindings` of a match, at once or from the list of
/// delayed checks: warnings 11, 12 and 57. (R5b-4)
pub fn check_unused(_w: &mut Walker<'_>, _ty: Ty, _cases: Range<u32>) -> Result<(), Stop> {
    Err(Stop::Declined(Declined::Exhaustiveness))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<Case>(), 12);
        assert_eq!(std::mem::size_of::<DelayedMatch>(), 16);
        assert_eq!(std::mem::size_of::<Partial>(), 1);
        assert_eq!(std::mem::size_of::<Result<Partial, Stop>>(), 2);
    }
}
