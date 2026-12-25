//! Converters between the old checker's published units and segments. Old
//! checker types are named only in these files; they are deleted with the
//! last reader of the old representation.

pub mod from_old;

pub mod to_old;

// The fork of R5c calls it (CHECKER_REWRITE.md 10.24).
#[allow(dead_code)]
pub(crate) mod members;
#[allow(dead_code)]
pub(crate) mod types;

pub(crate) mod units;
