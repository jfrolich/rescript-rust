//! `Parmatch` on the pool of patterns (CHECKER_REWRITE.md 10.22, decision
//! 88): which values no case matches, and which cases match nothing.

pub(crate) mod check;
pub(crate) mod matrix;
pub(crate) mod print;

#[cfg(test)]
mod generate;
#[cfg(test)]
mod matrix_tests;
#[cfg(test)]
mod tests;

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

/// `Typedtree.partial`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Partial {
    Total,
    Partial,
}
