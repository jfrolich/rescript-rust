//! What a relation of the kernel asks of the unit: its declarations and its module
//! types, which the kernel does not have (CHECKER_REWRITE 10.28, decision 299).
//!
//! An argument of the relations (`Checker::unify`, `equal`, `moregeneral`, `subtype`,
//! ..) and not a field of the [`Checker`]: who answers borrows the scopes and
//! declarations beside the checker, and is handed the checker with each question. An
//! expansion unifies too, the parameters of an abbreviation with its arguments
//! (compiler/ml/ctype.ml:1129-1130), and all that expands has no such argument: it asks
//! [`Declines`].

use std::cmp::Ordering;

use super::Declined;
use super::graph::{Node, Ty};
use super::unify::{Checker, Clash};

/// What a module type answers for one type name a package of it does not
/// list (`complete_type_list`, compiler/ml/ctype.ml:2135-2169).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Completion {
    /// A public abstract type without parameters that has a manifest: an
    /// instance of the manifest, free of the module type's own names, at
    /// the level asked for (`(n, nondep_instance env' lv2 id2 t2)`,
    /// ctype.ml:2155).
    Type(Ty),
    /// A public abstract type without parameters and without a manifest
    /// (ctype.ml:2156-2163): skipped with `allow_absent` (subtyping, R3j),
    /// incompatible otherwise.
    Abstract,
    /// The module type has no type of that name (`Not_found`, ctype.ml:
    /// 2166): skipped with `allow_absent`, incompatible otherwise.
    Missing,
    /// Any other declaration, or a manifest that cannot be freed of the
    /// module type's own names (`raise Exit`, ctype.ml:2164):
    /// incompatible.
    Other,
}

/// What two declarations answer when `mcomp` compares them
/// (`mcomp_type_decl`, compiler/ml/ctype.ml:2011-2039).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeclMatch {
    /// The kinds, the representations, the names, flags and number of the
    /// members agree; the pairs of member types were pushed
    /// ([`Checker::push_compatible`]).
    Members,
    /// They cannot be one type (`raise (Unify [])`).
    Clash,
}

/// The questions. A question that cannot be answered is [`Checker::decline`] and the
/// answer that makes the relation fail.
///
/// An answer may run relations of its own on the checker it is handed, with itself as
/// their argument: every `unify_package` of OCaml reads the one `!package_subtype`
/// (compiler/ml/ctype.ml:2115, 2178-2179). How deep they nest is bounded by who answers
/// alone (8.6, decision 129).
pub trait Outside {
    /// Asked once for a pair of package types, before the other questions about them:
    /// whether those can be answered. An `Err` is a clash of the pair, in pattern mode
    /// one that [`Checker::package_fallback`] takes.
    fn packages(&mut self, c: &mut Checker) -> Result<(), Clash>;
    /// `Longident.cmp` (compiler/ml/longident.ml:17-28) of two names of
    /// package rows. A name is a POSITION in the pool that
    /// `PackageRow::longidents` ranges over (`SignaturePools::indices` for
    /// the rows of a segment): `row.longidents.start + i` for the `i`-th
    /// name. The kernel never reads that pool. O(components).
    fn compare_names(&mut self, c: &mut Checker, left: u32, right: u32) -> Ordering;
    /// The answer of module type `path` (a `PackageRow::path`) for the
    /// type name `name`, as [`Completion`]; an instance is made in `c` at
    /// `level`. Asked once per name one package lists and the other
    /// does not.
    fn complete(&mut self, c: &mut Checker, path: u32, name: u32, level: u32) -> Completion;
    /// For two packages of different paths, after their completed lists
    /// are unified: `eq_package_path env p1 p2 || (!package_subtype env p1
    /// n1 tl1 p2 n2 tl2 && !package_subtype env p2 n2 tl2 p1 n1 tl1)`
    /// (ctype.ml:2175-2180), without the `Path.same` the kernel has
    /// already tested. `left` and `right` are the two descriptors; the
    /// arguments are their slots.
    fn compatible(&mut self, c: &mut Checker, left: Node, right: Node) -> bool;
    /// `eq_package_path env p1 p2` (compiler/ml/ctype.ml:2110-2112) for
    /// two `PackageRow::path` that are not one index: whether the two
    /// module type paths are one after `normalize_package_path`.
    /// Subtyping asks it apart from the test below (ctype.ml:4084).
    /// (R3j)
    fn same_path(&mut self, c: &mut Checker, left: u32, right: u32) -> bool;
    /// `!package_subtype env p1 nl1 tl1 p2 nl2 tl2`
    /// (compiler/ml/ctype.ml:4092; typemod.ml:1224-1238): whether the
    /// module type of the left package is included in the right one's,
    /// in that ONE direction, after the completed lists were unified
    /// under a speculation the caller restores. `left` and `right` are
    /// the two descriptors. (R3j)
    fn subtype(&mut self, c: &mut Checker, left: Node, right: Node) -> bool;
    /// A new locally abstract type for `reify` (`create_fresh_constr`,
    /// compiler/ml/ctype.ml:1815-1826): the identifier is made
    /// (`get_new_abstract_name` of `"$'" ^ name`, or `"$"` when `name` is
    /// `NONE`; `name` is the variable's name index) with whatever the
    /// declarations' tables hold for it, and its type index returned. The
    /// kernel writes the [`TypeTable`](super::expand::TypeTable) row
    /// (abstract, [`NEWTYPE`](super::expand::NEWTYPE), both newtype levels
    /// the current one). O(1) amortized.
    fn fresh_abstract(&mut self, c: &mut Checker, name: u32) -> Result<u32, Clash>;
    /// `mcomp_type_decl` for two DIFFERENT types that are both data types
    /// (a record, a variant or an open type) and not both names of the
    /// unit being checked (ctype.ml:2026-2037): `Clash` unless both are
    /// records of one representation, both variants, or both open; for
    /// records and variants every pair of member types is pushed with
    /// [`Checker::push_compatible`], in declaration order, the result
    /// before the arguments, and a difference in names, mutability,
    /// optionality, argument shape or number of members is a `Clash`
    /// (`mcomp_variant_description`, `mcomp_record_description`,
    /// ctype.ml:2047-2078). The member types are nodes of `c`'s graph:
    /// the declarations' own types, not instances for the two argument
    /// lists, as in OCaml. O(members).
    fn compare(&mut self, c: &mut Checker, left: u32, right: u32) -> DeclMatch;
}

/// Who answers nothing: each question sends the unit to today's checker. What an
/// expansion asks, for good; and the walk, until packages (R6d) and the patterns of
/// GADTs (R6c, slice 3b) are built, which decline before a relation meets them.
pub struct Declines;

impl Outside for Declines {
    fn packages(&mut self, c: &mut Checker) -> Result<(), Clash> {
        Err(c.decline(Declined::PackageType))
    }

    fn compare_names(&mut self, _: &mut Checker, _: u32, _: u32) -> Ordering {
        unreachable!("`packages` refused the pair")
    }

    fn complete(&mut self, _: &mut Checker, _: u32, _: u32, _: u32) -> Completion {
        unreachable!("`packages` refused the pair")
    }

    fn compatible(&mut self, _: &mut Checker, _: Node, _: Node) -> bool {
        unreachable!("`packages` refused the pair")
    }

    fn same_path(&mut self, _: &mut Checker, _: u32, _: u32) -> bool {
        unreachable!("`packages` refused the pair")
    }

    fn subtype(&mut self, _: &mut Checker, _: Node, _: Node) -> bool {
        unreachable!("`packages` refused the pair")
    }

    fn fresh_abstract(&mut self, c: &mut Checker, _: u32) -> Result<u32, Clash> {
        Err(c.decline(Declined::GadtMatch))
    }

    fn compare(&mut self, c: &mut Checker, _: u32, _: u32) -> DeclMatch {
        c.decline(Declined::GadtMatch);
        DeclMatch::Clash
    }
}

/// For a test whose types ask nothing: a question stops it with its name.
#[cfg(test)]
pub struct NoOutside;

#[cfg(test)]
impl Outside for NoOutside {
    fn packages(&mut self, _: &mut Checker) -> Result<(), Clash> {
        panic!("NoOutside::packages")
    }

    fn compare_names(&mut self, _: &mut Checker, _: u32, _: u32) -> Ordering {
        panic!("NoOutside::compare_names")
    }

    fn complete(&mut self, _: &mut Checker, _: u32, _: u32, _: u32) -> Completion {
        panic!("NoOutside::complete")
    }

    fn compatible(&mut self, _: &mut Checker, _: Node, _: Node) -> bool {
        panic!("NoOutside::compatible")
    }

    fn same_path(&mut self, _: &mut Checker, _: u32, _: u32) -> bool {
        panic!("NoOutside::same_path")
    }

    fn subtype(&mut self, _: &mut Checker, _: Node, _: Node) -> bool {
        panic!("NoOutside::subtype")
    }

    fn fresh_abstract(&mut self, _: &mut Checker, _: u32) -> Result<u32, Clash> {
        panic!("NoOutside::fresh_abstract")
    }

    fn compare(&mut self, _: &mut Checker, _: u32, _: u32) -> DeclMatch {
        panic!("NoOutside::compare")
    }
}
