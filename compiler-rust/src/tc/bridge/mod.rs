//! Converters between the old checker's published units and segments. Old
//! checker types are named only in these files; they are deleted with the
//! last reader of the old representation.

pub mod from_old;

pub mod to_old;

// The expressions of a unit will ask for both (CHECKER_REWRITE.md 10.24).
#[allow(dead_code)]
pub(crate) mod forms;
pub(crate) mod members;
pub(crate) mod rows;
#[allow(dead_code)]
pub(crate) mod types;

pub(crate) mod units;
