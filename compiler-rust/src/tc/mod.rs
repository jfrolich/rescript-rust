//! New checker boundary. R0 deliberately cannot produce a checked unit.

#[cfg(test)]
pub(crate) mod steps;

use std::convert::Infallible;

/// Closed set of reasons a unit must take the old road, before any effects.
/// One variant per feature a slice does not build (CHECKER_REWRITE.md 10.5,
/// which gives the syntax that reaches each and the slice that takes it).
/// The driver logs the variant's name as `Debug` prints it.
// Only `NotBuilt` is made until the slices of R5a build their walks.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum Declined {
    NotBuilt,
    /// More than 65,535 parameters, or arguments of one constructor.
    Arity,
    Expression,
    GadtConstructor,
    PrivateRow,
    ExtensibleType,
    Unboxed,
    VariantRuntime,
    InlineRecord,
    RecordSpread,
    VariantSpread,
    Reexport,
    Constraint,
    /// A recursive group that gives one of its members to an earlier
    /// abbreviation whose parameters are tied to each other or to a type.
    TiedRecursion,
    PrivateType,
    ObjectType,
    PolyVariantType,
    PolyType,
    PackageType,
    ExtensionType,
    /// A path of a type goes through a module of a named module type or a
    /// functor's parameter: the declaration found is the module type's, not
    /// the module's own. (R6d)
    AbstractModule,
    /// A path of a type applies a functor. (R6d)
    FunctorApplication,
    /// A type of another unit has a parameter that is no variable, or two
    /// that are one. (R5a-8)
    ForeignConstraint,
    /// A type of this unit is named through an alias of a module of this
    /// unit: its spelling needs the manifest of a declaration that is still a
    /// graph here. (R6d, which builds the modules of a unit)
    AliasedLocalType,
    /// The manifest of a type of another unit names a type that is not there.
    MissingType,
    /// A published alias has more components waiting than
    /// `names::Scopes::module_shape` keeps.
    ModulePath,
    AliasType,
    RecordAttribute,
    TypeAttribute,
    FfiExternal,
    DerivedItem,
    DictType,
}

/// Why a function of the new checker did not finish: the unit has a
/// feature that is not built, or it has an error. Either way the unit
/// takes the old road and today's checker reports (CHECKER_REWRITE.md
/// 10.2, decision 1); nothing is kept for the error.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Stop {
    Declined(Declined),
    Error,
}

/// O(1), with no allocations, warnings, writes or publication.
/// The uninhabited success type prevents a stub from pretending to check a unit.
pub(crate) fn check_unit() -> Result<Infallible, Declined> {
    Err(Declined::NotBuilt)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn not_built_cannot_publish() {
        assert_eq!(check_unit(), Err(Declined::NotBuilt));
        assert_eq!(std::mem::size_of::<Declined>(), 1);
        assert_eq!(std::mem::size_of::<Stop>(), 1);
    }
}

pub mod graph;
pub mod level;
pub mod template;

pub mod segment;
pub mod publish;
pub mod bridge;

pub mod canonical;

// R3: each build slice removed the skeleton's allowance (unused parameters,
// an output vector that looks like a slice to clippy) from the module it
// completed (CHECKER_REWRITE.md, "R3 as designed"). `expand` and `relate`
// are complete; `rows` and `unify` still carry theirs.
pub mod expand;
pub mod partial;
pub mod relate;
#[allow(dead_code, unused_variables, clippy::ptr_arg)]
pub mod rows;
#[allow(dead_code, unused_variables, clippy::ptr_arg)]
pub mod unify;

// R4 skeleton: bodies are `todo!`. Each build slice removes the allowance
// from the module it completes (CHECKER_REWRITE.md, "R4 as designed").
pub mod name_table;
pub mod names;
pub mod scope;

// R5a: type declarations and annotations (CHECKER_REWRITE.md, "R5a as
// designed" and what follows it). Nothing calls them outside tests until
// `check_unit` takes a unit (R5a-10), so they are dead code to a build.
#[allow(dead_code)]
pub(crate) mod decl;
pub(crate) mod decl_checks;
pub(crate) mod decl_properties;
#[allow(dead_code)]
pub(crate) mod walk;
#[allow(dead_code)]
pub(crate) mod foreign;

// The old environment's report of its bindings, opens and lookups, for the
// R4 oracle. Not compiled without debug assertions.
#[cfg(debug_assertions)]
pub(crate) mod scope_trace;
// The R4 oracle: the trace replayed on `Scopes`, under `RESCRIPT_CHECKER=both`
// in builds with debug assertions.
#[cfg(debug_assertions)]
pub(crate) mod scope_oracle;

#[cfg(test)]
mod differential;
#[cfg(test)]
mod owed_tests;
#[cfg(test)]
mod partial_tests;
#[cfg(test)]
mod r3_tests;
// The R4 tests read the old environment's trace, which exists with debug
// assertions only.
#[cfg(all(test, debug_assertions))]
mod r4_tests;
// The R5a oracle of generated declaration groups, and the R5a tests (which
// read today's checker through the helpers of the R4 tests).
#[cfg(test)]
mod decl_oracle;
#[cfg(all(test, debug_assertions))]
mod r5a_tests;
#[cfg(all(test, debug_assertions))]
mod r5a2_tests;
#[cfg(all(test, debug_assertions))]
mod r5a3_tests;
#[cfg(all(test, debug_assertions))]
mod r5a4_tests;
#[cfg(all(test, debug_assertions))]
mod r5a5_tests;
#[cfg(test)]
mod r5a2b_tests;
#[cfg(test)]
mod corpus_tests;
#[cfg(all(test, debug_assertions))]
mod r5a6_tests;
#[cfg(all(test, debug_assertions))]
mod r5a7_tests;
