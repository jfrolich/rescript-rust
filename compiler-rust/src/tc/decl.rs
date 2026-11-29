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
use super::expand::{DATATYPE, PLAIN_PARAMS, TypeInfo};
use super::graph::{NONE, Ty};
use super::name_table::Name;
use super::scope::{BinderKind, Key, Namespace, Scopes};
use super::template::Template;
use super::unify::Checker;
use super::walk::typetexp::{Annot, AnnotState};
use crate::parse_arena::ParseArena;
use crate::parser::ast::{Structure, TypeDeclaration};

/// [`DeclRow::kind`].
pub const ABSTRACT: u8 = 0;
/// The slot of a type index that is not a declaration of the unit: a
/// predefined type, a type of another unit.
pub const NOT_LOCAL: u8 = 255;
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

/// [`MemberRow::flags`]: a mutable label. (An optional label declines in
/// R5a, `Declined::RecordAttribute`: there is no bit for it yet.)
pub const MEMBER_MUTABLE: u32 = 1;
/// The scheme holds an opened row (CHECKER_REWRITE 8.6, decision 36). No
/// slice of R5a sets it: rows decline.
pub const MEMBER_OPEN_ROW: u32 = 2;
/// The number of arguments of a constructor starts at this bit.
pub const MEMBER_ARGS_SHIFT: u32 = 8;

/// One type declaration of the unit being checked, at its TYPE INDEX in
/// [`Decls::rows`]. Read by index, never cloned to be read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct DeclRow {
    /// [`ABSTRACT`], [`RECORD`], [`VARIANT`], [`OPEN`], or [`NOT_LOCAL`]
    /// for a slot that is no declaration of the unit ([`NO_DECL`]).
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

/// The row of a type index that is not a declaration of the unit.
pub const NO_DECL: DeclRow = DeclRow {
    kind: NOT_LOCAL,
    flags: 0,
    arity: 0,
    params: super::graph::NONE,
    manifest: Ty(super::graph::NONE),
    members: 0,
    member_len: 0,
    name: Name(super::graph::NONE),
    loc: super::graph::NONE,
    variance: super::graph::NONE,
};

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

/// Warning 30 (`Warnings.Duplicate_definitions`, compiler/ml/typedecl.ml:
/// 1451, 1463): two declarations of one group have a constructor, or a
/// label, of one name. A row, printed by nobody before the unit's end.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct DeclWarning {
    /// `Scopes::warnings.len()` when it was raised: its place among the
    /// unit's warnings.
    pub at: u32,
    /// The second member's location (`pcd_loc`, `pld_loc`).
    pub loc: u32,
    /// The member's name.
    pub name: Name,
    /// The row of the declaration that had the name first.
    pub first: u32,
    /// The row of the declaration that has it again; bit 31 is set for a
    /// label and clear for a constructor.
    pub second: u32,
}

/// The predefined types in the order of their type indices, with their
/// arity and whether `Predef` declares them as a variant, a record or an
/// open type (compiler/ml/predef.ml:260-420, `common_initial_env`;
/// `char` is added by `build_initial_env`, 445).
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
    /// The number of predefined types: the length every table by type
    /// index is cut back to between units.
    pub first: u32,
    /// By TYPE INDEX, parallel to `Checker::types.rows`: the row of a
    /// declaration of the unit, [`NO_DECL`] in the slot of a predefined
    /// type or of a type of another unit (which gets its type index when
    /// an annotation first names it, R5a-2, in the middle of the unit's
    /// own). A type index beyond the end is no declaration of the unit.
    /// A group's declarations are consecutive: all are entered before
    /// any annotation of the group is translated. The 32 bytes a slot
    /// of another unit's type costs buy one load for
    /// [`Decls::row_of`] and no second table.
    pub rows: Vec<DeclRow>,
    pub members: Vec<MemberRow>,
    pub schemes: Vec<Template>,
    /// The parameter nodes of every declaration.
    pub params: Vec<Ty>,
    /// One byte a parameter: `Variance.t` as `types/variance.rs` has it.
    pub variance: Vec<u8>,
    /// Per declaration of the group being translated, from `group` on:
    /// the variable `enter_type` gave a declaration with a manifest, or
    /// `Ty(NONE)`.
    pub stubs: Vec<Ty>,
    /// The type index of the first declaration of the group being
    /// translated; `NONE` when none is.
    pub group: u32,
    /// The number of declarations of that group.
    pub group_len: u32,
    /// Warning 30 of the unit so far, in the order raised.
    pub warnings: Vec<DeclWarning>,
    /// By [`Name`]: the row of the declaration of the group that first
    /// had a constructor of that name, or `NONE`; a name beyond the end
    /// has none. Empty of entries between groups.
    pub first_constructor: Vec<u32>,
    /// The same for labels.
    pub first_label: Vec<u32>,
    /// By node: the generation of [`Decls::cyclic_abbrev`] that met it.
    pub cycle_marks: Vec<u32>,
    pub cycle_generation: u32,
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
        debug_assert!(c.types.rows.is_empty(), "the predefined types come first");
        for (name, arity, datatype) in PREDEFINED {
            let type_index = c.types.rows.len() as u32;
            c.types.rows.push(TypeInfo {
                manifest: NONE,
                scope: 0,
                newtype: NONE,
                arity,
                flags: if datatype { DATATYPE } else { 0 },
                reserved: PLAIN_PARAMS,
            });
            c.types.set_predefined(type_index);
            c.types.set_local(type_index);
            let key = Key::new(scopes.names.intern(name), Namespace::Type);
            let binder = scopes.binders.push(key, type_index, NONE, BinderKind::Type);
            scopes.bind(binder);
            if name == "option" {
                st.option = type_index;
            }
        }
        self.first = PREDEFINED.len() as u32;
    }

    /// O(1): the row of a type index; [`NO_DECL`] for a predefined type,
    /// a type of another unit and an index beyond the end. One bounds
    /// test and one load of 32 bytes. (R5a-3)
    #[inline]
    pub fn row_of(&self, type_index: u32) -> DeclRow {
        todo!("R5a-3")
    }

    /// Forget the unit: everything the new checker wrote for it, whether
    /// the unit was checked to its end or declined half-way
    /// (CHECKER_REWRITE 10.2, decision 1, has the list this function
    /// must cover). In this order:
    ///
    /// - `self`: every pool truncated, `rows` to `first`; the entries of
    ///   `first_constructor`, `first_label` are already taken back.
    /// - `c.types`: `rows`, `variances` to `first`; `manifests`, `roots`,
    ///   `occurs`, `newtypes` to the lengths `predefine` left (0 until
    ///   R5a-5 gives predefined variants members); `injective_bits`,
    ///   `constrained_bits` to at most `first`; `scoped` to 0.
    /// - `c.g`: `Graph::clear_instances` (the nodes, lists and
    ///   parameters), and the template pools truncated to the lengths
    ///   `predefine` left.
    /// - `scopes`: `Scopes::reset` (binders, used bits, warnings, read
    ///   logs, back to the frozen prefix; names stay for the worker).
    /// - `st`: `rows`, `frames`, `values`, `params`, `params_of` (to
    ///   `first`) cleared; `StrNames::reset`; `TypeVars::reset`.
    ///
    /// The memos and scratch tables of `Checker` (`memo`, `extras`,
    /// `marks`, `pairs`) are the kernel's own per-unit state; the
    /// function that empties them is named by the design turn of
    /// R5a-3, which reads them, and called here.
    ///
    /// O(1) per pool, plus `Scopes::reset` (O(bindings above the prefix
    /// and reads of the unit)) and `TypeVars::reset` (O(variables of the
    /// last item)). No pool is freed. (R5a-3)
    pub fn reset(&mut self, c: &mut Checker, scopes: &mut Scopes, st: &mut AnnotState) {
        todo!("R5a-3")
    }

    /// Steps 2 to 4 of CHECKER_REWRITE 10.3 (compiler/ml/typedecl.ml:
    /// 1514-1548, `enter_type` 67-103): a [`DeclRow`], a `TypeInfo` row
    /// and a binder per declaration, `begin_def`; the binders of a
    /// recursive group are bound. 3 steps a declaration. (R5a-3)
    pub fn enter(&mut self, annot: &mut Annot<'_>, recursive: bool, group: &[TypeDeclaration]) -> Result<(), Stop> {
        todo!("R5a-3")
    }

    /// Step 5: `transl_declaration` of declaration `row` of the group
    /// (compiler/ml/typedecl.ml:1549-1557), with its own errors in the
    /// order it meets them: `Repeated_parameter` (168; R5a-3), a
    /// constructor name twice in the declaration (487-488; R5a-5), a
    /// label name twice (176, 683; R5a-4), `Inconsistent_constraint`
    /// (757-763; R5a-8), then [`Decls::cyclic_abbrev`] of the manifest
    /// (773-778; R5a-3). Each is `Stop::Error`. 1 step, 2 a member, 1 an
    /// annotation node, plus the chain of `cyclic_abbrev`. (R5a-3 for an
    /// abstract type and an abbreviation; R5a-4 the labels; R5a-5 the
    /// constructors)
    pub fn translate(&mut self, annot: &mut Annot<'_>, row: u32, declaration: &TypeDeclaration) -> Result<(), Stop> {
        todo!("R5a-3")
    }

    /// Step 7: `check_duplicates` (compiler/ml/typedecl.ml:1441-1470,
    /// called at 1577) over the members of the group. It raises nothing:
    /// when a constructor (or a label) has the name of a constructor (a
    /// label) of an EARLIER declaration of the group, or of an earlier
    /// member of its own, OCaml prints warning 30 (`Duplicate_definitions`,
    /// 1451, 1463) at the second member's location, and the name stays
    /// with the first declaration. Here that is a [`DeclWarning`] pushed
    /// on [`Decls::warnings`], with `scopes.warnings.len()` as its `at`;
    /// nothing is printed (CHECKER_REWRITE 10.3, "Warnings and a later
    /// decline"). The first declaration of a name is a dense table by
    /// [`Name`] per kind ([`Decls::first_constructor`],
    /// [`Decls::first_label`]), taken back member by member at the end:
    /// 1 step a member, no hashing. (R5a-4 the labels, R5a-5 the
    /// constructors)
    pub fn duplicates(&mut self, scopes: &Scopes) {
        todo!("R5a-4")
    }

    /// `Ctype.cyclic_abbrev env id ty` (compiler/ml/ctype.ml:4259-4274),
    /// called at the end of `transl_declaration` for a declaration with
    /// a manifest (compiler/ml/typedecl.ml:773-778; true is
    /// `Recursive_abbrev` at `ptype_loc`): from `manifest`, while the
    /// node is a constructor: true when its type index is `type_index`
    /// or the node is on the path so far (`List.memq ty seen`, 4267);
    /// else go on with `Checker::expand_once` in `ExpandMode::Opt`
    /// (`expand_abbrev_opt`): no expansion is false, a clash is true. A
    /// node that is not a constructor is false. The path is a mark by
    /// node in [`Decls::cycle_marks`] with [`Decls::cycle_generation`]:
    /// the chain never branches, so the nodes on the path are the nodes
    /// marked. It is not `Checker::marks`, which `Checker::lower` holds
    /// during an expansion. 1 step a link of the chain, plus the
    /// expansions. (R5a-3)
    pub fn cyclic_abbrev(&mut self, c: &mut Checker, type_index: u32, manifest: Ty) -> bool {
        todo!("R5a-3")
    }

    /// Step 8: `update_type` of each stub (compiler/ml/typedecl.ml:
    /// 105-119, called at 1588-1593, recursive groups only; OCaml runs it
    /// in the environment that holds the declarations before they are
    /// generalized, and what the table holds for them here is the open
    /// part of CHECKER_REWRITE 10.2, decision 6): for a row of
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

    /// Step 11: `end_def`, `generalize_decl` of each declaration
    /// (compiler/ml/typedecl.ml:794-799, 1595-1596), then the final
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

    /// Steps 12 to 15: `check_well_founded_manifest`,
    /// `check_well_founded_decl`, `check_abbrev_recursion`,
    /// `closed_type_decl`, in that order (compiler/ml/typedecl.ml:
    /// 1601-1625). 1 step a node visited. (R5a-6)
    pub fn well_founded(&mut self, c: &mut Checker) -> Result<(), Stop> {
        todo!("R5a-6")
    }

    /// Step 18: `check_constraints` of each declaration
    /// (compiler/ml/typedecl.ml:1654; `check_constraints_rec` 806-822:
    /// `Unavailable_type_constructor` 817, `Constraint_failed` 819).
    /// Step 17, `check_manifest_annotation` (1650-1653), is not built in
    /// R5a: it reads attributes that decline. 1 step a node visited
    /// (OCaml's `visited` is a set that stays, typedecl.ml:808-810: a
    /// mark, not a path), plus one `matches` a constructor. (R5a-8)
    pub fn constraints(&mut self, c: &mut Checker) -> Result<(), Stop> {
        todo!("R5a-8")
    }

    /// Steps 20 to 23: `compute_properties_fixpoint` (compiler/ml/
    /// typedecl.ml:1383-1428, called at 1668-1672 on the environment
    /// BEFORE the group, to which it adds the declarations itself each
    /// round) to its end, then the required variances and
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
        assert_eq!(std::mem::size_of::<DeclWarning>(), 20);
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
