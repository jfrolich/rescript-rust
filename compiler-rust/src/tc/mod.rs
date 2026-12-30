//! The new checker (CHECKER_REWRITE.md). `unit::Worker::check_unit` checks a
//! unit or says why today's checker takes it.

#[cfg(test)]
pub(crate) mod steps;

/// Closed set of reasons a unit must take the old road, before any effects.
/// One variant per feature a slice does not build (CHECKER_REWRITE.md 10.5,
/// which gives the syntax that reaches each and the slice that takes it).
/// The driver logs the variant's name as `Debug` prints it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Declined {
    /// More than 65,535 parameters, or arguments of one constructor.
    Arity,
    /// An expression that stands alone, a default, an annotation in an expression.
    /// (R5b-1)
    Expression,
    /// The value of a polymorphic field that would be typed again too often
    /// (`walk::record::Repeats`).
    RepeatedField,
    /// An expression or a pattern stands in two places of the unit, which a
    /// rewrite of the frontend can make: there is one row a node.
    /// (`walk::rows::Rows::shared_node`)
    SharedNode,
    /// JSX, and a component. (R5b-3)
    Jsx,
    /// `(e :> t)`. (R6b)
    Coercion,
    /// `(type t) => ..`. (R6c)
    Newtype,
    /// `module(M)`, built or matched. (R6d)
    Pack,
    /// `module M = ..`. (R5b, functors R6d)
    Module,
    /// `module rec`. (R6d)
    RecursiveModule,
    /// `module type`. (R6d)
    ModuleType,
    /// `open`. (R5b)
    /// `include`. (R6d)
    Include,
    /// `%%ext` that no ppx took: today's checker refuses it. (R8c)
    ExtensionItem,
    /// What only a PPX or a hand writes: an attribute whose template does not decode, or
    /// `internal.expansive` on what no `%raw` made. (R5b-5)
    UnreadAttribute,
    /// An operand of a unified operator that has no base type by itself and has
    /// one when it is expected: not known to happen
    /// (`Walker::resume_operator`).
    CalleeRule,
    /// The unit has an interface it must be included in; every item of it is
    /// built. (R6f)
    Interface,
    /// A match with a pattern that names a constructor which states its result, and
    /// an exception that does, `exception E('a): exn`, wherever it is named. (R6c)
    GadtMatch,
    PrivateRow,
    ExtensibleType,
    ObjectType,
    PolyVariantType,
    PolyType,
    /// `module(S)` in a type. (R6d)
    ///
    /// Stays until `Checker::lower_scoped_loop` refuses a package whose module type
    /// is bound above the level (compiler/ml/ctype.ml:609-614; CHECKER_REWRITE.md
    /// 10.28, decision 299): without that one leaves its scope, and a number can be
    /// typed as a string.
    PackageType,
    ExtensionType,
    /// A path of a type goes through a module of a named module type or a
    /// functor's parameter: the declaration found is the module type's, not
    /// the module's own. (R6d)
    AbstractModule,
    /// A path of a type applies a functor. (R6d)
    FunctorApplication,
    /// `type c<'a> = 'a constraint 'a = [#b]` or `type tag<'a> = [#b]` in a module of
    /// this unit (`foreign::needs_a_name`): outside the module its variant is named
    /// `M.c`, inside it has no name. (R6d)
    NamedVariant,
    /// The manifest of a type of another unit names a type that is not there.
    MissingType,
    /// A published alias has more components waiting than
    /// `names::Scopes::module_shape` keeps.
    ModulePath,
    /// The expansions of a declaration's parameters need more steps or more
    /// parts than the checks of a group take (`decl_checks::LIMIT`, `PARTS`).
    ExpansionLimit,
    /// A recursive group in which a declaration has a constraint, or that names
    /// or declares a type whose parameters are no distinct variables: OCaml's
    /// verdict, or its error, depends on the order in which its checks expand
    /// the types of the group, which the checks here do not follow. (10.21,
    /// decision 74)
    ConstrainedRecursion,
}

/// Why a function of the new checker did not finish: the unit has a
/// feature that is not built, or it has an error. Either way the unit
/// takes the old road and today's checker reports (CHECKER_REWRITE.md
/// 10.2, decision 1); nothing is kept for the error. `General`: the plan of a
/// derived item does not hold, and the unit says something only with its derived
/// items as syntax (10.26, decision 221).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stop {
    Declined(Declined),
    Error,
    General,
}

/// An error has no such way: who answers `Stop::Error` has written it down.
impl From<Declined> for Stop {
    fn from(declined: Declined) -> Stop {
        Stop::Declined(declined)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<Declined>(), 1);
        assert_eq!(std::mem::size_of::<Stop>(), 1);
    }

    /// `REASONS` of `scripts/tc_coverage.py` are the variants of [`Declined`]
    /// in their order, read from the two texts.
    #[test]
    fn the_ratchet_knows_every_reason() {
        let between = |text: &'static str, from: &str, to: &str| {
            let start = text.find(from).expect(from) + from.len();
            &text[start..start + text[start..].find(to).expect(to)]
        };
        let script = include_str!("../../../scripts/tc_coverage.py");
        let listed: Vec<&str> = between(script, "REASONS = [", "]")
            .split('"')
            .skip(1)
            .step_by(2)
            .collect();
        let variants: Vec<&str> = between(include_str!("mod.rs"), "enum Declined {", "\n}")
            .lines()
            .map(str::trim)
            .filter(|line| !line.is_empty() && !line.starts_with("//"))
            .map(|line| line.trim_end_matches(','))
            .collect();
        assert_eq!(listed, variants);
    }
}

mod aliased;
pub mod graph;
pub mod level;
pub mod template;

pub mod segment;
pub(crate) mod segment_writer;
pub mod publication;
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
mod rest;
#[allow(dead_code, unused_variables, clippy::ptr_arg)]
pub mod rows;
#[allow(dead_code, unused_variables, clippy::ptr_arg)]
pub mod unify;

// R4 skeleton: bodies are `todo!`. Each build slice removes the allowance
// from the module it completes (CHECKER_REWRITE.md, "R4 as designed").
pub mod module_place;
pub mod name_table;
pub mod names;
pub mod scope;

// R5a: type declarations and annotations (CHECKER_REWRITE.md, "R5a as
// designed" and what follows it). `allow(dead_code)`: what a later slice
// calls first (externals, uses of members, the forms R5b reads).
#[allow(dead_code)]
pub(crate) mod decl;
pub(crate) mod decl_checks;
pub(crate) mod declared;
pub(crate) mod decl_constraints;
pub(crate) mod decl_cycle;
pub(crate) mod decl_properties;
pub(crate) mod decl_regular;
pub(crate) mod decl_runtime;
#[allow(dead_code)]
pub(crate) mod walk;
#[allow(dead_code)]
pub(crate) mod foreign;
// R6f: inclusion (CHECKER_REWRITE.md 10.27). Called by the tests only until the end
// of a unit asks for it.
#[allow(dead_code)]
pub(crate) mod include;
#[allow(dead_code)]
pub(crate) mod same_declaration;
// R5b: expressions, patterns, structures (CHECKER_REWRITE.md 10.22). The
// allowance is for what a later slice reads first; the slice that owns a file
// takes it off.
#[allow(dead_code)]
pub(crate) mod members;
#[allow(dead_code)]
pub(crate) mod pattern;
pub(crate) mod tag_pattern;
#[allow(dead_code)]
pub(crate) mod possible;
#[allow(dead_code)]
pub(crate) mod exhaust;
#[allow(dead_code)]
pub(crate) mod module;
// R6d: modules made from a signature (CHECKER_REWRITE.md 10.28). Read first by the
// inclusion of signatures (R6f).
#[allow(dead_code)]
pub(crate) mod instance;
pub mod warnings;
mod report;
pub(crate) mod nested_values;
mod generalize;
pub mod unit;
// R6g: derived items (CHECKER_REWRITE.md 10.26). What it leaves is read by the
// bridge (R5c).
#[allow(dead_code)]
pub(crate) mod derived;

// The old environment's report of its bindings, opens and lookups, for the
// R4 oracle. Not compiled without debug assertions.
#[cfg(debug_assertions)]
pub(crate) mod scope_trace;
// The R4 oracle: the trace replayed on `Scopes`, under `RESCRIPT_CHECKER=both`
// in builds with debug assertions.
#[cfg(debug_assertions)]
pub(crate) mod scope_oracle;

#[cfg(test)]
mod derived_road_tests;
#[cfg(test)]
pub(crate) mod derived_tests;
#[cfg(test)]
mod differential;
#[cfg(test)]
mod owed_tests;
#[cfg(test)]
mod unit_tests;
// The oracle of generated units with values, and the tests of the walk.
#[cfg(test)]
mod walk_oracle;
#[cfg(test)]
mod walk_tests;
// Loops, statements, templates and the other small constructs. (R5b-6)
#[cfg(test)]
mod small_tests;
// Annotations that are refused. (R6b)
#[cfg(test)]
mod refused_tests;
// The same for constructors, records, patterns and `switch`. (R5b-2)
#[cfg(test)]
mod member_oracle;
#[cfg(test)]
mod member_tests;
#[cfg(test)]
mod rest_match_tests;
#[cfg(test)]
mod rest_tests;
#[cfg(test)]
mod driver_tests;
// The bridge from a checked unit to today's lowering. (R5c)
#[cfg(test)]
mod r5c_tests;
#[cfg(test)]
mod r5c_fork_tests;
#[cfg(test)]
mod memo_tests;
#[cfg(test)]
mod shared_nodes;
#[cfg(test)]
mod r5c_gentype_module_tests;
#[cfg(test)]
mod r5c_gentype_tests;
#[cfg(test)]
mod r5c_hidden_tests;
#[cfg(test)]
mod r5c_joined_tests;
#[cfg(test)]
mod r5c_coercion_tests;
#[cfg(test)]
mod r5c_object_tests;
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
#[cfg(all(test, debug_assertions))]
mod r5a8_tests;
#[cfg(all(test, debug_assertions))]
mod r6b_oracle;
#[cfg(all(test, debug_assertions))]
mod r6b_tests;
#[cfg(test)]
mod r5a9_tests;
#[cfg(test)]
mod r6e_tests;
#[cfg(test)]
mod r6e_member_tests;
#[cfg(test)]
mod r6e_coercion_tests;
#[cfg(all(test, debug_assertions))]
mod r6c_tests;
#[cfg(test)]
mod report_tests;
#[cfg(test)]
mod include_tests;
#[cfg(test)]
mod module_include_tests;
#[cfg(test)]
mod r6e_annotation_tests;
#[cfg(test)]
mod attribute_places_tests;
#[cfg(test)]
mod attribute_tests;
#[cfg(test)]
mod structure_tests;
#[cfg(test)]
mod structure_oracle;
