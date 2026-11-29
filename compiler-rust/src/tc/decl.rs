//! R5a skeleton: the type declarations of the unit being checked
//! (`transl_type_decl`, compiler/ml/typedecl.ml:1488-1682). Bodies are
//! built by slices R5a-1 (the predefined types) and R5a-3 to R5a-10
//! (CHECKER_REWRITE.md, "R5a as designed"); every signature, size and
//! stated cost here is fixed for the slices whose prompt is written
//! (R5a-1); the design turn of a later slice may change that slice's own
//! signatures before its tests are written.
//!
//! A type of the unit is a *type index*: a row of `expand::TypeTable`,
//! the payload of its binder and the `a` of its constructor nodes. The
//! predefined types come first ([`PREDEFINED`]), then the unit's
//! declarations in the order entered. Nothing here is found by path.

use super::Declined;
use super::Stop;
use super::graph::Ty;
use super::name_table::Name;
use super::scope::Scopes;
use super::template::Template;
use super::unify::Checker;
use super::walk::typetexp::{Annot, AnnotState};
use crate::parse_arena::ParseArena;
use crate::parser::ast::{Structure, TypeDeclaration};

/// [`DeclRow::kind`].
pub const ABSTRACT: u8 = 0;
pub const RECORD: u8 = 1;
pub const VARIANT: u8 = 2;
pub const OPEN: u8 = 3;

/// [`DeclRow::flags`]: `type_private = Private`.
pub const PRIVATE: u8 = 1;
/// `type_immediate`, after the fixpoint.
pub const IMMEDIATE: u8 = 2;
/// The declaration has a row variable (`is_fixed_type`,
/// compiler/ml/typedecl.ml:122-136). No slice of R5a sets it.
pub const FIXED: u8 = 4;
/// The declaration is the `t#row` type entered before a fixed
/// declaration (compiler/ml/typedecl.ml:1490-1503); its `members` field
/// is the type index of that declaration. Read by the kernel's
/// `duplicate_type` once R6b builds fixed types (CHECKER_REWRITE 8.6,
/// decision 135). No slice of R5a sets it.
pub const ROW_OF: u8 = 8;
/// The group is recursive and the declaration has no final row yet: its
/// `TypeInfo` is the stub of `enter_type` (compiler/ml/typedecl.ml:67-103).
pub const STUB: u8 = 16;

/// [`MemberRow::flags`]: a mutable label.
pub const MEMBER_MUTABLE: u32 = 1;
/// The scheme holds an opened row (CHECKER_REWRITE 8.6, decision 36). No
/// slice of R5a sets it: rows decline.
pub const MEMBER_OPEN_ROW: u32 = 2;
/// The number of arguments of a constructor starts at this bit.
pub const MEMBER_ARGS_SHIFT: u32 = 8;

/// One type declaration of the unit being checked. Read by index, never
/// cloned to be read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct DeclRow {
    /// [`ABSTRACT`], [`RECORD`], [`VARIANT`] or [`OPEN`].
    pub kind: u8,
    pub flags: u8,
    pub arity: u16,
    /// The first of `arity` nodes in [`Decls::params`].
    pub params: u32,
    /// The manifest's node, or `Ty(NONE)`.
    pub manifest: Ty,
    /// The first of `member_len` rows of [`Decls::members`].
    pub members: u32,
    pub member_len: u32,
    pub name: Name,
    /// `ptype_loc`.
    pub loc: u32,
    /// The first of `arity` bytes in [`Decls::variance`].
    pub variance: u32,
}

/// One constructor or label of a declaration of the unit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct MemberRow {
    pub name: Name,
    /// A row of [`Decls::schemes`]: the template of the tuple
    /// `(parameters.., arguments.., result)`.
    pub scheme: u32,
    /// A constructor's tag or a label's position.
    pub tag_or_pos: u32,
    pub flags: u32,
}

/// The predefined types in the order of their type indices, with their
/// arity and whether `Predef` declares them as a variant, a record or an
/// open type (compiler/ml/predef.ml:260-420, `common_initial_env`).
pub const PREDEFINED: [(&str, u16, bool); 18] = [
    ("int", 0, false),
    ("char", 0, false),
    ("float", 0, false),
    ("bool", 0, true),
    ("unit", 0, true),
    ("exn", 0, true),
    ("array", 1, false),
    ("iterable", 1, false),
    ("asyncIterable", 1, false),
    ("list", 1, true),
    ("option", 1, true),
    ("result", 2, true),
    ("dict", 1, false),
    ("bigint", 0, false),
    ("string", 0, false),
    ("unknown", 0, true),
    ("promise", 1, false),
    ("taggedTemplate", 2, false),
];

/// The declarations of the unit being checked: parallel pools, emptied
/// between units.
#[derive(Default)]
pub struct Decls {
    /// The type index of row 0 of `rows`: the number of predefined types.
    pub first: u32,
    pub rows: Vec<DeclRow>,
    pub members: Vec<MemberRow>,
    pub schemes: Vec<Template>,
    /// The parameter nodes of every declaration.
    pub params: Vec<Ty>,
    /// One byte a parameter: `Variance.t` as `types/variance.rs` has it.
    pub variance: Vec<u8>,
    /// Per row of the group being translated: the variable `enter_type`
    /// gave a declaration with a manifest, or `Ty(NONE)`.
    pub stubs: Vec<Ty>,
    /// The first row of the group being translated; `rows.len()` when
    /// none is.
    pub group: u32,
}

impl Decls {
    /// The predefined types of a worker, once: for each row of
    /// [`PREDEFINED`], in order, a row of `Checker::types` (the arity,
    /// `expand::DATATYPE` where the table says so,
    /// `expand::PLAIN_PARAMS` (the parameters of every predefined type
    /// are distinct `newgenvar ()`, compiler/ml/predef.ml:260-420),
    /// `TypeTable::set_predefined`, `TypeTable::set_local`) and a binder
    /// of kind `BinderKind::Type` with the type index as payload, bound in
    /// the current scope (scope 0, entered by the caller, frozen by the
    /// caller afterwards); [`AnnotState::option`] and [`Decls::first`]
    /// are written. `c.types.rows` must be empty. O(18): 2 steps a type
    /// (`Binders::push`, `Scopes::bind`) and one `NameTable::intern`.
    /// The members of the predefined variants are R5a-5's. (R5a-1)
    pub fn predefine(&mut self, c: &mut Checker, scopes: &mut Scopes, st: &mut AnnotState) {
        todo!("R5a-1")
    }

    /// O(1): the row of a type of this unit. One subtraction, one load.
    /// `type_index` is not a predefined type. (R5a-3)
    #[inline]
    pub fn row_of(&self, type_index: u32) -> DeclRow {
        todo!("R5a-3")
    }

    /// O(1) plus the truncation of the pools: forget the unit's
    /// declarations; the predefined types stay. (R5a-3)
    pub fn reset(&mut self) {
        todo!("R5a-3")
    }

    /// Steps 2 to 4 of CHECKER_REWRITE 10.3 (compiler/ml/typedecl.ml:
    /// 1514-1546, `enter_type` 67-103): a [`DeclRow`], a `TypeInfo` row
    /// and a binder per declaration, `begin_def`; the binders of a
    /// recursive group are bound. 3 steps a declaration. (R5a-3)
    pub fn enter(&mut self, annot: &mut Annot<'_>, recursive: bool, group: &[TypeDeclaration]) -> Result<(), Stop> {
        todo!("R5a-3")
    }

    /// Step 5: `transl_declaration` of declaration `row` of the group
    /// (compiler/ml/typedecl.ml:1548-1555). 1 step, 2 a member, 1 an
    /// annotation node. (R5a-3 for an abstract type and an abbreviation;
    /// R5a-4 the labels; R5a-5 the constructors)
    pub fn translate(&mut self, annot: &mut Annot<'_>, row: u32, declaration: &TypeDeclaration) -> Result<(), Stop> {
        todo!("R5a-3")
    }

    /// Step 7: `check_duplicates` (compiler/ml/typedecl.ml:1575) over the
    /// members of the group, with a mark by [`Name`]; the binders of a
    /// nonrecursive group are bound. 1 step a member. (R5a-4, R5a-5)
    pub fn duplicates(&mut self, scopes: &mut Scopes) -> Result<(), Stop> {
        todo!("R5a-4")
    }

    /// Step 8: `update_type` of each stub (compiler/ml/typedecl.ml:
    /// 105-119, called at 1588-1593, recursive groups only), after the
    /// group's final rows are in the table: for a row of
    /// [`Decls::stubs`] that holds a variable, one constructor node of
    /// the declaration's type index over `arity` new variables at the
    /// current level (`Ctype.newconstr path params`, 111-118), unified
    /// with the stub's variable. It does not touch the declaration's
    /// manifest. A clash is `Stop::Error` (`Type_clash`, at
    /// `ptype_loc`; OCaml's comment at 112-117 holds it dead). 1 step a
    /// declaration and 1 a parameter, plus the unifications. (R5a-3)
    pub fn close_stubs(&mut self, c: &mut Checker) -> Result<(), Stop> {
        todo!("R5a-3")
    }

    /// Step 9: `end_def`, `generalize_decl` of each declaration
    /// (compiler/ml/typedecl.ml:794-799, 1594-1595), then the final
    /// `TypeInfo` rows with their templates and [`Decls::mark_group`].
    /// `expand::PLAIN_PARAMS` is set on the row of a declaration whose
    /// parameters, after `repr`, are variables no two of which are one
    /// node (one pass over the parameters with a mark by node; all of
    /// them, with no limit of 32); a declaration without it gets its
    /// parameter nodes in `AnnotState::params` and its row of
    /// `AnnotState::params_of`. 1 step a node generalized, 1 a node
    /// captured, 1 a parameter. (R5a-3)
    pub fn install(&mut self, c: &mut Checker, st: &mut AnnotState) {
        todo!("R5a-3")
    }

    /// `expand::INHERITS` and `expand::OPEN_ROW` on the rows of the
    /// group: the pass of `TypeTable::mark_manifests` over the graph's
    /// own template pool. O(nodes of the group's manifests). (R5a-3)
    pub fn mark_group(&mut self, c: &mut Checker) {
        todo!("R5a-3")
    }

    /// Steps 10 and 11: `check_well_founded_manifest`,
    /// `check_well_founded_decl`, `check_abbrev_recursion`,
    /// `closed_type_decl`, in that order (compiler/ml/typedecl.ml:
    /// 1597-1623). 1 step a node visited. (R5a-6)
    pub fn well_founded(&mut self, c: &mut Checker) -> Result<(), Stop> {
        todo!("R5a-6")
    }

    /// Step 13: `check_constraints` (compiler/ml/typedecl.ml:1648-1652).
    /// (R5a-8)
    pub fn constraints(&mut self, c: &mut Checker) -> Result<(), Stop> {
        todo!("R5a-8")
    }

    /// Step 15: `compute_properties_fixpoint` (compiler/ml/typedecl.ml:
    /// 1383-1428) to its end, then the required variances and
    /// `@immediate` with every row final; `TypeTable::variances`,
    /// `occurs` and `injective_bits` written. 1 step a node a round; no
    /// bound on the rounds (CHECKER_REWRITE 10.2, decision 7). (R5a-7)
    pub fn properties(&mut self, c: &mut Checker) -> Result<(), Stop> {
        todo!("R5a-7")
    }
}

/// The pre-scan of a unit (CHECKER_REWRITE 10.2, decision 2): the first
/// feature of CHECKER_REWRITE 10.5 the unit has, in source order, before
/// any node is made. O(nodes of the declarations and annotations), 1 step
/// a node; an item that is not a declaration ends it with
/// `Declined::Expression`. (R5a-10)
pub fn scan_unit(arena: &ParseArena, unit: &Structure) -> Result<(), Declined> {
    todo!("R5a-10")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<DeclRow>(), 32);
        assert_eq!(std::mem::size_of::<MemberRow>(), 16);
    }

    /// The names of [`PREDEFINED`] are distinct: a type index names one
    /// type.
    #[test]
    fn predefined_names_are_distinct() {
        for (at, (name, _, _)) in PREDEFINED.iter().enumerate() {
            assert!(PREDEFINED[..at].iter().all(|(other, _, _)| other != name));
        }
    }
}
