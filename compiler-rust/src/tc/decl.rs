//! The type declarations of the unit being checked (`transl_type_decl`,
//! compiler/ml/typedecl.ml:1488-1682). Built so far (CHECKER_REWRITE.md
//! 10.7, 10.13 to 10.15): the predefined types (R5a-1), the life of a group
//! of abstract types and abbreviations (R5a-3): entered, translated,
//! generalized, installed, and forgotten with its unit; records (R5a-4)
//! and variants (R5a-5) with their members and warning 30. The checks of a generalized group
//! (steps 12 to 23 of 10.3) are R5a-6's to R5a-8's and are called from
//! [`Decls::check_group`].
//!
//! A type of the unit is a *type index*: a row of `expand::TypeTable`,
//! the payload of its binder and the `a` of its constructor nodes. The
//! predefined types come first ([`PREDEFINED`]), then the unit's
//! declarations in the order entered. Nothing here is found by path.

use super::{Declined, Stop};
use super::decl_checks::Checks;
use super::decl_constraints::{Constraints, declared_instance};
use super::decl_properties::Stated as Written;
use super::decl_properties::{
    CONTRAVARIANT, COVARIANT, Definition, FULL, INJECTIVE, Properties, is_immediate, of_parameter,
};
use super::decl_runtime::{Represented, Stated, has_tag_name};
use super::expand::{
    self, ABBREV, DATATYPE, ExpandMode, IMMEDIATE_TYPE, LOCAL, Manifest, PLAIN_PARAMS, PREDEF, Scope,
    TypeInfo,
};
use super::graph::{CONSTR, GENERIC, Graph, NONE, Node, TUPLE, Ty, VAR};
use super::members::Members;
use super::name_table::Name;
use super::report::{read_deprecation, reads_a_reason};
use super::scope::{Binder, BinderKind, Key, Namespace, Scopes, WarningKind};
use super::segment::{EXTENDED, ExtraDescriptor, RowFieldKind};
use super::template::Template;
use super::unify::{Checker, Prefix};
use super::walk::{Error, ErrorKind};
use super::walk::attributes::Messages;
use super::walk::typetexp::{Annot, AnnotState, Refusal};
use crate::intern::StrIdx;
use crate::parse_arena::{CoreTypeIdx, ParseArena};
use crate::parser::ast::{
    ClosedFlag, ConstructorArguments, ConstructorDeclaration, CoreTypeDesc, LabelDeclaration,
    MutableFlag, PrivateFlag, TypeDeclaration, TypeKind,
};
use crate::parser::longident::Longident;
use crate::types::record_runtime::extra_as_attribute;
use crate::types::typemod::{TypeModError, parsed_tag_name};
use crate::types::variant_runtime::{Configuration, LiteralTag};

/// The exceptions every unit starts with (`common_initial_env`,
/// compiler/ml/predef.ml:442-458).
const PREDEFINED_EXCEPTIONS: [(&str, ExceptionArgument); 9] = [
    ("Match_failure", ExceptionArgument::Place),
    ("Invalid_argument", ExceptionArgument::Text),
    ("Failure", ExceptionArgument::Text),
    ("JsExn", ExceptionArgument::Unknown),
    ("Not_found", ExceptionArgument::Nothing),
    ("End_of_file", ExceptionArgument::Nothing),
    ("Division_by_zero", ExceptionArgument::Nothing),
    ("Assert_failure", ExceptionArgument::Place),
    ("Undefined_recursive_module", ExceptionArgument::Place),
];

/// What a predefined exception carries.
#[derive(Clone, Copy)]
enum ExceptionArgument {
    Nothing,
    /// A `string`.
    Text,
    /// An `unknown`.
    Unknown,
    /// One argument, the tuple `(string, int, int)`.
    Place,
}

/// The type of exceptions.
pub const EXN: u32 = predefined_index("exn");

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
/// compiler/ml/typedecl.ml:122-136), or did: it is `t#row` now. Its type
/// expands like a public one (`has_constr_row`, compiler/ml/env.ml:1038).
pub const FIXED: u8 = 4;
/// The declaration is the `t#row` type entered before a fixed
/// declaration (compiler/ml/typedecl.ml:1490-1503); its `members` field
/// is the type index of that declaration.
pub const ROW_OF: u8 = 8;
/// The group is recursive and the declaration has no final row yet: its
/// `TypeInfo` is the stub of `enter_type` (compiler/ml/typedecl.ml:67-103).
pub const STUB: u8 = 16;
/// `@immediate` is written on it: with [`IMMEDIATE`] after the fixpoint, or
/// the declaration is refused. (R5a-7)
pub const MARKED_IMMEDIATE: u8 = 64;
/// It states what its values are at run time: an abstract type or an
/// abbreviation has a row of [`Decls::stated`]; a variant with `@unboxed`,
/// `@tag` or `@as`, and a record with `@unboxed`, one of
/// [`Decls::represented`]. (R6e)
pub const STATED: u8 = 128;
/// A record represented as a JavaScript array (`Record_array`,
/// compiler/ml/record_runtime.ml:29-34); any other is `Record_regular`. Says
/// nothing of a record that is [`STATED`], which is unboxed.
/// (R5a-4)
pub const RECORD_ARRAY: u8 = 32;
/// Of a variant, with the bit of [`RECORD_ARRAY`], which only a record has: a
/// constructor of it states its result ([`MEMBER_RESULT`]). Read by
/// [`DeclRow::states_results`]. (R6c)
const RESULTS: u8 = RECORD_ARRAY;

/// [`MemberRow::flags`]: a mutable label.
pub const MEMBER_MUTABLE: u32 = 1;
/// The constructor states its result (`cd_res`, a GADT's):
/// [`MemberRow::result`] is that type and not the declaration's over its parameters,
/// and a variable of its arguments that the type has not is an existential.
/// (R5a-5, R6c)
pub const MEMBER_RESULT: u32 = 4;
/// A label written with `?` (`lbl_optional`): its type is `option<t>` of the
/// `option` in scope (`Annot::transl_optional`). (R5b-2)
pub const MEMBER_OPTIONAL: u32 = 8;
/// A constructor with `@deprecated`: a use warns (`check_deprecated`,
/// compiler/ml/typecore.ml:1559, 4691). (R5b-2)
pub const MEMBER_WARNS: u32 = 16;
/// A constructor of the unit whose `@deprecated` is a record without a `reason`: a use
/// does not warn, an inclusion does. (R6f)
pub const MEMBER_WARNS_QUIETLY: u32 = 64;
/// A constructor with `@warn_on_literal_pattern`: warning 52 for a constant as
/// its argument in a pattern (1580-1584). (R5b-2)
pub const MEMBER_LITERAL: u32 = 32;
/// A label that `@as` renames: it has a row of [`Decls::renamed`]. (R6e)
pub const MEMBER_RENAMED: u32 = 64;
/// A constructor whose argument is an inline record, while its group is checked:
/// its types are those of the fields, whose rows [`Decls::fields`] has. (R6e)
pub const MEMBER_FIELDS: u32 = 2;
/// The same from the end of its group on ([`Decls::lift`]): its one argument is the
/// type of [`Decls::inlined`]. (R6e)
pub const MEMBER_INLINE: u32 = 128;
/// The number of types of the member starts at this bit: 1 for a label,
/// the arity of a constructor. A constructor is a constant when it is 0,
/// and that is all its plain layout says of it besides its name
/// (`Variant_runtime.plain_layout`; CHECKER_REWRITE 10.15). (R5a-5)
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
}

impl DeclRow {
    /// O(1): whether it is a variant with a constructor that states its result.
    /// (R6c)
    pub fn states_results(self) -> bool {
        self.kind == VARIANT && self.flags & RESULTS != 0
    }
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
};

/// One constructor or label of a declaration of the unit. Its position in
/// the declaration, which is all OCaml knows it by (`lbl_pos`, `position`,
/// compiler/ml/datarepr.ml:160-161, 273), is its index less
/// [`DeclRow::members`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct MemberRow {
    pub name: Name,
    /// The type a use of it belongs to (`lbl_res`, `cstr_res`,
    /// compiler/ml/datarepr.ml:269, 178): the generic node of the
    /// declaration's type over its own parameters, one node a declaration,
    /// written by [`Decls::install`]. With the member's nodes in
    /// [`Decls::types`], generic too, it is the member's scheme:
    /// `Checker::instance_label` and `Checker::instance_constructor` copy
    /// them in one session (CHECKER_REWRITE 10.14, decision 32).
    pub result: Ty,
    /// The first of its types in [`Decls::types`]; `flags` has their number.
    /// A stated result follows them ([`MemberRow::stated`]).
    pub types: u32,
    pub flags: u32,
}

impl MemberRow {
    /// O(1): the range of its types in [`Decls::types`].
    pub fn types(self) -> std::ops::Range<usize> {
        let first = self.types as usize;
        first..first + (self.flags >> MEMBER_ARGS_SHIFT) as usize
    }

    /// O(1): the place of the result it states in [`Decls::types`]. (R6c)
    pub fn stated(self) -> Option<usize> {
        (self.flags & MEMBER_RESULT != 0).then(|| self.types().end)
    }

    /// O(1): where the types of the next member start.
    fn end(self) -> usize {
        self.types().end + usize::from(self.flags & MEMBER_RESULT != 0)
    }
}

/// Warning 30 (`Warnings.Duplicate_definitions`, compiler/ml/typedecl.ml:
/// 1451, 1463): two declarations of one group have a constructor, or a
/// label, of one name. What a
/// row of `Scopes::warnings` with `WarningKind::DuplicateMember` names, whose
/// place is the second member's (`pcd_loc`, `pld_loc`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct DeclWarning {
    /// The member's name.
    pub name: Name,
    /// The row of the declaration that had the name first.
    pub first: u32,
    /// The row of the declaration that has it again; bit 31 is set for a
    /// label and clear for a constructor.
    pub second: u32,
    /// Where it stands there: a constructor a spread gives is written elsewhere. (R6e)
    pub origin: LabelOrigin,
}

/// A row of [`Decls::deprecated_exceptions`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeprecatedException {
    pub member: u32,
    pub text: Box<str>,
    /// It has a template to migrate a use with.
    pub migrates: bool,
}

/// [`DeclWarning::second`] bit of a label.
pub const LABEL_WARNING: u32 = 1 << 31;

/// What `Predef` declares of one type (compiler/ml/predef.ml:215-445).
/// Its `type_shape` is `decl_runtime::predefined_shape`.
#[derive(Clone, Copy, Debug)]
pub struct Predefined {
    pub name: &'static str,
    /// Its kind is a variant, a record or an open type.
    pub datatype: bool,
    /// `type_immediate`.
    pub immediate: bool,
    /// `type_variance`, one of each parameter: `Variance.t` as
    /// `types/variance.rs` has it.
    pub variance: &'static [u8],
    /// The predefined type its manifest names, by name: `char` only.
    pub manifest: Option<&'static str>,
    /// The constructors of a variant, with their arguments. (R5a-5)
    pub constructors: &'static [(&'static str, &'static [PredefinedArg])],
}

/// The type of an argument of a predefined constructor. (R5a-5)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PredefinedArg {
    /// Parameter `i` of its type.
    Param(u8),
    /// Its type over its own parameters: the tail of `list`.
    Itself,
    /// A variable that is no parameter: `Unknown` (compiler/ml/predef.ml:
    /// 345-365), whose result is stated ([`MEMBER_RESULT`]).
    Existential,
}
use PredefinedArg::{Existential, Itself, Param};

const fn predefined(
    name: &'static str,
    datatype: bool,
    immediate: bool,
    variance: &'static [u8],
) -> Predefined {
    Predefined {
        name,
        datatype,
        immediate,
        variance,
        manifest: None,
        constructors: &[],
    }
}

/// [`predefined`] for a variant.
const fn predefined_variant(
    name: &'static str,
    immediate: bool,
    variance: &'static [u8],
    constructors: &'static [(&'static str, &'static [PredefinedArg])],
) -> Predefined {
    Predefined {
        constructors,
        ..predefined(name, true, immediate, variance)
    }
}

/// The predefined types in the order of their type indices
/// (`common_initial_env`, compiler/ml/predef.ml:215-438). `char` is an
/// abbreviation of `int` (`build_initial_env`, 440-445).
pub const PREDEFINED: [Predefined; 18] = [
    predefined("int", false, true, &[]),
    Predefined {
        manifest: Some("int"),
        ..predefined("char", false, false, &[])
    },
    predefined("float", false, false, &[]),
    predefined_variant("bool", true, &[], &[("false", &[]), ("true", &[])]),
    predefined_variant("unit", true, &[], &[("()", &[])]),
    predefined("exn", true, false, &[]),
    predefined("array", false, false, &[FULL]),
    predefined("iterable", false, false, &[COVARIANT]),
    predefined("asyncIterable", false, false, &[COVARIANT]),
    predefined_variant(
        "list",
        false,
        &[COVARIANT],
        &[("[]", &[]), ("::", &[Param(0), Itself])],
    ),
    predefined_variant(
        "option",
        false,
        &[COVARIANT],
        &[("None", &[]), ("Some", &[Param(0)])],
    ),
    predefined_variant(
        "result",
        false,
        &[COVARIANT, COVARIANT],
        &[("Ok", &[Param(0)]), ("Error", &[Param(1)])],
    ),
    predefined("dict", false, false, &[FULL]),
    predefined("bigint", false, false, &[]),
    predefined("string", false, false, &[]),
    predefined_variant("unknown", false, &[], &[("Unknown", &[Existential])]),
    predefined("promise", false, false, &[COVARIANT]),
    predefined("taggedTemplate", false, false, &[CONTRAVARIANT, COVARIANT]),
];

/// The type index of the predefined type `name`: its place in
/// [`PREDEFINED`]. For constants: a name that is not there does not compile.
pub const fn predefined_index(name: &str) -> u32 {
    let name = name.as_bytes();
    let mut index = 0;
    loop {
        let other = PREDEFINED[index].name.as_bytes();
        let mut at = 0;
        while at < name.len() && at < other.len() && name[at] == other[at] {
            at += 1;
        }
        if at == name.len() && at == other.len() {
            return index as u32;
        }
        index += 1;
    }
}

/// The lengths of [`Decls::members`], [`Decls::types`] and [`Decls::extensions`] when the
/// predefined types were made. One a worker. (R5a-5)
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct KeptMembers {
    pub members: u32,
    pub types: u32,
    pub extensions: u32,
}

/// The declarations of the unit being checked: parallel pools, cut back
/// between units to what the predefined types have in them.
#[derive(Default)]
pub struct Decls {
    /// The number of predefined types: the length every table by type
    /// index is cut back to between units.
    pub first: u32,
    /// The lengths of the checker's pools when the predefined types were
    /// made: what [`Decls::reset`] hands to `Checker::reset`.
    pub prefix: Prefix,
    /// The same for the pools of members here. (R5a-5)
    pub kept: KeptMembers,
    /// By TYPE INDEX, parallel to `Checker::types.rows`: the row of a
    /// declaration of the unit; of a predefined variant, a row of kind
    /// [`VARIANT`] with its members and nothing of a declaration
    /// ([`Decls::predefined_members`]); [`NO_DECL`] in the slot of any other
    /// predefined type and of a type of another unit (which gets its type index when
    /// an annotation first names it, R5a-2b, in the middle of the unit's
    /// own). A type index beyond the end is no declaration of the unit.
    /// A group's declarations are consecutive: all are entered before
    /// any annotation of the group is translated. The 28 bytes a slot
    /// of another unit's type costs buy one load for
    /// [`Decls::row_of`] and no second table.
    pub rows: Vec<DeclRow>,
    pub members: Vec<MemberRow>,
    /// The generic node of `exn`, which is the [`MemberRow::result`] of every
    /// exception: their rows are its members, from row 0 on, at their own index.
    /// Written once a worker. (R5b-6)
    pub exn: u32,
    /// How a written name finds a member. (R5b-2)
    pub uses: Members,
    /// The nodes of the types of every member, in order. (R5a-4)
    pub types: Vec<Ty>,
    /// The parameter nodes of every declaration.
    pub params: Vec<Ty>,
    /// Per declaration of the group being translated, from `group` on:
    /// the variable `enter_type` gave a declaration with a manifest, or
    /// `Ty(NONE)`. Empty for a group that is not recursive.
    pub stubs: Vec<Ty>,
    /// The type index of the first declaration of the last group entered,
    /// and the number of its declarations.
    pub group: u32,
    pub group_len: u32,
    /// The type index of the first `t#row` of that group, which come before it:
    /// `group` when it has none. (R6b)
    pub group_rows: u32,
    /// How many `t#row` the unit has. (R6b)
    pub row_types: u32,
    /// Scratch of `enter_row_types`: the text of a name. (R6b)
    row_name: String,
    /// The binder of the first declaration of that group; the others
    /// follow it.
    pub group_binder: u32,
    /// Warning 30 of the unit so far, in the order raised.
    pub warnings: Vec<DeclWarning>,
    /// What `@deprecated` says of an exception of the unit, by member row,
    /// ascending. (R5b-6)
    pub deprecated_exceptions: Vec<DeprecatedException>,
    /// `[row, declared, instance]`: the row an exception of the unit has under an alias, that
    /// of its declaration, and the module it is found in (`Instances::instances`). The first
    /// ascend.
    pub aliased_exceptions: Vec<[u32; 3]>,
    /// The rows of `members` that are an exception ([`Decls::is_extension`]), ascending: the
    /// predefined ones, those of the unit, of another one and under an alias.
    pub extensions: Vec<u32>,
    /// By [`Name`]: the row of the declaration of the group that first
    /// had a constructor of that name, or `NONE`; a name beyond the end
    /// has none. Empty of entries but inside [`Decls::duplicates`].
    pub first_constructor: Vec<u32>,
    /// The same for labels.
    pub first_label: Vec<u32>,
    /// By [`Name`]: the generation of the declaration that last had a
    /// member of that name; one generation a declaration with members, so
    /// that a name met twice in one is found with one load. (R5a-4)
    pub member_marks: Vec<u32>,
    pub member_generation: u32,
    /// By node: the last mark a walk over types gave it ([`Decls::marks`]),
    /// and the next one no walk has used.
    pub node_marks: Vec<u32>,
    pub next_mark: u32,
    /// What the checks of a generalized group know and use
    /// (`decl_checks`). (R5a-6)
    pub checks: Checks,
    /// The two sides of each constraint of the declaration being
    /// translated, and its location. (R5a-8)
    pub written: Vec<(Ty, Ty, u32)>,
    /// Scratch of step 18 (`decl_constraints`). (R5a-8)
    pub constraints: Constraints,
    /// Written with the `Stop::Error` of a constraint, of a cycle and of a use
    /// with other parameters. (R5a-8)
    pub error: Option<DeclError>,
    /// The group is recursive and names or declares a type whose parameters are
    /// no distinct variables, so that an expansion can bind variables of it and
    /// clash. (R5a-8)
    pub tied: bool,
    /// The scratch of [`Decls::name_cycle`]. (R5a-8)
    pub cycle: super::decl_cycle::Walk,
    /// The scratch of the variances and immediacies of a group. (R5a-7)
    pub properties: Properties,
    /// A test asks for the verdict on a [`Declined::ConstrainedRecursion`].
    #[cfg(test)]
    pub decides_constrained_recursion: bool,
    /// What the declarations with [`STATED`] state, in the order of their type
    /// indices. (R6e)
    pub stated: Vec<Stated>,
    /// How the values of the records and variants with [`STATED`] are
    /// represented, in the order of their type indices. (R6e)
    pub represented: Vec<Represented>,
    /// By type index, whether the type is known not to hold `undefined`: the
    /// answers of `Types::never_undefined`, so that a unit asks a type once.
    /// (R6e)
    pub defined: Vec<bool>,
    /// Of the labels with [`MEMBER_RENAMED`], in their order: the row of
    /// `members`, and the name at run time (`ld_runtime_name`). (R6e)
    pub renamed: Vec<(u32, Name)>,
    /// Of every label of a record with a spread and every constructor of a variant
    /// with one, in their order: the row of `members`, and where it is written. (R6e)
    pub origins: Vec<(u32, LabelOrigin)>,
    /// Of the group being checked, in their order: the row of a constructor with
    /// [`MEMBER_FIELDS`] and that of its first field. (R6e)
    pub fields: Vec<[u32; 2]>,
    /// The constructors of the variants of the group that have a spread, by their
    /// positions in the group ([`Decls::expand_spreads`]). (R6e)
    pub(super) expansions: Vec<(u32, Vec<Spelled>)>,
    /// The attributes and the place of each label written in the inline record of an
    /// exception, which one that rebinds it has too. (R6e)
    pub kept_labels: Vec<(crate::parser::ast::Attributes, u32)>,
    /// The types of the inline records, in the order of their type indices: such a
    /// type, the row of the constructor it is the argument of, and the type that has the
    /// constructor. (R6e)
    pub inlined: Vec<[u32; 3]>,
    /// A record of the group being checked was only spreads and is an object
    /// (`type_record_as_object`, compiler/ml/typedecl.ml:1549). (R6e)
    pub record_as_object: bool,
    /// Written with the `Stop::Error` of [`DeclErrorKind::Annotation`]: the
    /// error of an attribute that says what values are. (R6e)
    pub annotation_error: Option<Box<TypeModError>>,
    /// The error of the annotation that refused the group: [`Decls::annotated`].
    pub refused: Option<Error>,
}

impl Spelled {
    /// O(1): it is not the spread itself.
    pub(super) fn is_constructor(&self) -> bool {
        !matches!(self, Spelled::Spread(..))
    }
}

/// Where a label of a record with a spread, or a constructor of a variant with one, is
/// written: what publication and an error say of it. (R6e)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LabelOrigin {
    /// In the declaration itself, at this position.
    Written(u32),
    /// In another declaration of the unit, a type index, at the position there.
    Own(u32, u32),
    /// In another unit, by its handle: a row of its `labels` or `constructors`.
    Published(u32, u32),
    /// In an exception of the unit: a row of [`Decls::kept_labels`].
    Kept(u32),
    /// Of the inline record of this constructor of the unit, at the position there.
    Inline(u32, u32),
}

/// A constructor of a variant with a spread, in the order the declaration has them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Spelled {
    /// It is written, at this position.
    Written(u32),
    /// The spread at this position itself, called `...a`: no constructor, but a
    /// name warning 30 knows.
    Spread(u32, Name),
    /// The row of `members` of the constructor a spread gives, and where the spread
    /// is.
    Given(u32, u32),
}

/// What the fields between braces are.
enum Braces {
    /// The labels from this row of [`Decls::members`] to the last one, whose types are
    /// the last of [`Decls::types`]; `array`: their names are `0`, `1`, ..
    Record { first: u32, array: bool },
    /// Spreads alone, of which one is no record.
    Object(Ty),
}

/// A label while the spreads of its record are expanded.
struct Expanded {
    name: Name,
    runtime: Option<Name>,
    /// [`MEMBER_MUTABLE`] and [`MEMBER_OPTIONAL`].
    flags: u32,
    ty: Ty,
    origin: LabelOrigin,
}

/// Which error of a group [`DeclError`] is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum DeclErrorKind {
    /// `Inconsistent_constraint` (compiler/ml/typedecl.ml:757-763): the two
    /// sides of a constraint, at the constraint.
    InconsistentConstraint,
    /// `Constraint_failed` (819): a use whose arguments are no instance of
    /// its declaration, and an instance of the declaration, at the type of
    /// the member the use is in; or the same found by `check_recursion`
    /// (1046), at the declaration.
    ConstraintFailed,
    /// `Parameters_differ` (1020-1026): a use of the declaration at the
    /// location in the expansion of its manifest, and that type with its own
    /// parameters.
    ParametersDiffer,
    /// `Recursive_abbrev` (938-944) of a type that a constraint names: that
    /// type, twice, at its declaration; and of a type whose walk comes back to
    /// what it began at ([`Decls::name_cycle`]).
    RecursiveAbbrev,
    /// `Cycle_in_def` (938-944): the type the walk began at last, which leads
    /// back to itself in the definition of [`DeclError::definition`], at that.
    CycleInDefinition,
    /// A runtime annotation that is ill-formed or disagrees with the type it
    /// abbreviates, at the declaration: [`Decls::annotation_error`]. (R6e)
    Annotation,
    /// `Nonrec_gadt` (73-77): a constructor that states its result in a group
    /// that is not recursive, at the constructor. (R6c)
    NonrecGadt,
    /// `Varying_anonymous` (1304-1305), at the declaration
    /// ([`Decls::check_anonymous`]). (R6c)
    VaryingAnonymous,
}

/// What the reporter (R8c) is told of an error of a group.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct DeclError {
    pub kind: DeclErrorKind,
    pub loc: u32,
    pub left: Ty,
    pub right: Ty,
    /// The type "in the definition of" which `left` stands
    /// ([`DeclErrorKind::ParametersDiffer`],
    /// [`DeclErrorKind::CycleInDefinition`]), else `NONE`.
    pub definition: u32,
}

/// How the manifest of a declaration of kind `kind` with the flags `flags` is expanded
/// (`find_type_expansion`, compiler/ml/env.ml:944-957): a private one only where private
/// types are, but one of a private row and one that a definition repeats always. O(1).
pub(super) fn expansion_flag(kind: u8, flags: u8) -> u8 {
    match kind == ABSTRACT && flags & (PRIVATE | FIXED) == PRIVATE {
        true => expand::PRIVATE,
        false => ABBREV,
    }
}

impl Decls {
    /// The predefined types of a worker, once: for each row of
    /// [`PREDEFINED`], in order, a row of `Checker::types` (the arity,
    /// `expand::DATATYPE` and `expand::IMMEDIATE_TYPE` where the table says
    /// so, `expand::PREDEF`, `expand::LOCAL`, `expand::PLAIN_PARAMS`: the
    /// parameters of every predefined type are distinct `newgenvar ()`,
    /// compiler/ml/predef.ml:232-352), its variance in
    /// `TypeTable::{variances, occurs, injective_bits}`, for `char` the
    /// manifest `int` (440-445), and a binder of kind `BinderKind::Type`
    /// with the type index as payload, bound in the current scope (scope 0,
    /// entered by the caller, frozen by the caller afterwards).
    /// [`AnnotState::option`], its name, [`AnnotState::underscore`],
    /// [`Decls::first`], [`Decls::prefix`] and [`Decls::kept`] are written;
    /// the worker is then as [`Decls::reset`] leaves it. The nodes made
    /// here stay ([`Prefix::nodes`]): all are generic, so a unit copies
    /// them and writes none.
    /// `c.types.rows` must be empty. O(18): 2 steps a type (`Binders::push`,
    /// `Scopes::bind`), one `NameTable::intern`, the capture of one
    /// manifest, and [`Decls::predefined_members`] of the six variants.
    /// (R5a-1; variance, immediacy and `char`'s manifest R5a-3; members
    /// R5a-5)
    pub fn predefine(&mut self, c: &mut Checker, scopes: &mut Scopes, st: &mut AnnotState) {
        debug_assert!(c.types.rows.is_empty(), "the predefined types come first");
        for (type_index, declared) in PREDEFINED.iter().enumerate() {
            let type_index = type_index as u32;
            let manifest = match declared.manifest {
                Some(target) => {
                    // A type of the table above this one.
                    let target = PREDEFINED.iter().position(|row| row.name == target);
                    let target = target.expect("a predefined type") as u32;
                    let b = c.g.lists.len() as u32;
                    c.g.lists.push(Ty(NONE));
                    let body = c.g.push(Node {
                        head: CONSTR,
                        level: GENERIC,
                        a: target,
                        b,
                    });
                    capture_manifest(c, &[], body, NONE)
                }
                None => NONE,
            };
            c.types.rows.push(TypeInfo {
                manifest,
                scope: Scope::NONE,
                newtype: NONE,
                arity: declared.variance.len() as u16,
                flags: LOCAL
                    | if declared.datatype { DATATYPE } else { 0 }
                    | if manifest != NONE { ABBREV } else { 0 },
                reserved: PREDEF
                    | PLAIN_PARAMS
                    | if declared.immediate {
                        IMMEDIATE_TYPE
                    } else {
                        0
                    },
            });
            c.types.variances.push(c.types.occurs.len() as u32);
            let mut injective = 0;
            for (parameter, &variance) in declared.variance.iter().enumerate() {
                c.types.occurs.push(variance);
                injective |= u32::from(variance & INJECTIVE != 0) << parameter;
            }
            c.types.injective_bits.push(injective);
            let name = scopes.names.intern(declared.name);
            self.predefined_members(c, scopes, type_index, name, declared);
            let key = Key::new(name, Namespace::Type);
            let binder = scopes.binders.push(key, type_index, NONE, BinderKind::Type);
            scopes.bind(binder);
            self.bind_members(None, scopes, type_index, binder);
            st.foreign.set_predefined(name, type_index);
            if declared.name == "option" {
                st.option = type_index;
                st.option_name = name.0;
            }
        }
        self.predefined_exceptions(c, scopes);
        st.underscore = scopes.names.intern("_").0;
        st.promise_unit = scopes.names.intern("Primitive_promise").0;
        self.first = PREDEFINED.len() as u32;
        self.prefix = c.prefix();
        self.kept = KeptMembers {
            members: self.members.len() as u32,
            types: self.types.len() as u32,
            extensions: self.extensions.len() as u32,
        };
        self.reset_checker(c);
    }

    /// The exceptions every unit starts with: `add_exception`
    /// (compiler/ml/predef.ml:393-408, 422-433), each with
    /// `@warn_on_literal_pattern`. O(9): 4 steps each. (R5b-6)
    fn predefined_exceptions(&mut self, c: &mut Checker, scopes: &mut Scopes) {
        let exn = &mut self.rows[EXN as usize];
        exn.kind = OPEN;
        exn.members = 0;
        self.exn = own_type(&mut c.g, EXN, &[]).0;
        let [string, int, unknown] = ["string", "int", "unknown"]
            .map(|name| own_type(&mut c.g, predefined_index(name), &[]));
        let b = c.g.lists.len() as u32;
        c.g.lists.extend([string, int, int]);
        let place = tuple_from(&mut c.g, b);
        for (name, argument) in PREDEFINED_EXCEPTIONS {
            let types = self.types.len() as u32;
            let argument = match argument {
                ExceptionArgument::Nothing => None,
                ExceptionArgument::Text => Some(string),
                ExceptionArgument::Unknown => Some(unknown),
                ExceptionArgument::Place => Some(place),
            };
            self.types.extend(argument);
            let flags = MEMBER_LITERAL | u32::from(argument.is_some()) << MEMBER_ARGS_SHIFT;
            let name = scopes.names.intern(name);
            let row = self.exception(name, types, flags);
            scopes.bind_extension(name, row, NONE);
        }
    }

    /// Amortized O(1), no step: the row of an exception. (R5b-6)
    pub fn exception(&mut self, name: Name, types: u32, flags: u32) -> u32 {
        self.members.push(MemberRow {
            name,
            result: Ty(self.exn),
            types,
            flags,
        });
        let row = self.members.len() as u32 - 1;
        self.extensions.push(row);
        row
    }

    /// Whether a member is a constructor of an extensible type. One load. (R5b-6)
    pub fn is_extension(&self, member: u32) -> bool {
        self.members[member as usize].result.0 == self.exn
    }

    /// The place of the exception `member` in [`Decls::extensions`]. A binary search.
    pub fn extension(&self, member: u32) -> usize {
        let found = self.extensions.binary_search(&member);
        found.expect("every row of an exception is listed")
    }

    /// The row of a predefined type in [`Decls::rows`], and for a variant
    /// its members with their nodes, as [`Decls::install`] leaves those of
    /// a declaration of the unit: one reader serves both. O(1): at most 2
    /// constructors and 2 parameters. (R5a-5)
    fn predefined_members(
        &mut self,
        c: &mut Checker,
        scopes: &mut Scopes,
        type_index: u32,
        name: Name,
        declared: &Predefined,
    ) {
        self.rows.push(NO_DECL);
        if declared.constructors.is_empty() {
            return;
        }
        let arity = declared.variance.len();
        self.start_members(type_index, VARIANT);
        let row = &mut self.rows[type_index as usize];
        row.name = name;
        row.arity = arity as u16;
        row.member_len = declared.constructors.len() as u32;
        let params: Vec<Ty> = (0..arity).map(|_| generic_variable(&mut c.g)).collect();
        let result = own_type(&mut c.g, type_index, &params);
        for &(name, args) in declared.constructors {
            let mut flags = (args.len() as u32) << MEMBER_ARGS_SHIFT;
            let types = self.types.len() as u32;
            for arg in args {
                self.types.push(match *arg {
                    Param(at) => params[usize::from(at)],
                    // A node of its own (compiler/ml/predef.ml:313): what the tail is
                    // called says nothing of the list.
                    Itself => own_type(&mut c.g, type_index, &params),
                    Existential => {
                        flags |= MEMBER_RESULT;
                        generic_variable(&mut c.g)
                    }
                });
            }
            if flags & MEMBER_RESULT != 0 {
                self.types.push(result);
            }
            self.members.push(MemberRow {
                name: scopes.names.intern(name),
                result,
                types,
                flags,
            });
        }
    }

    /// O(1): the row of a type index ([`Decls::rows`]); [`NO_DECL`] for a
    /// type of another unit and an index beyond the end. One bounds
    /// test and one load of 28 bytes. (R5a-3)
    #[inline]
    pub fn row_of(&self, type_index: u32) -> DeclRow {
        self.rows
            .get(type_index as usize)
            .copied()
            .unwrap_or(NO_DECL)
    }

    /// `Checker::reset` to the worker's predefined types. O(1) a pool.
    fn reset_checker(&self, c: &mut Checker) {
        c.reset(&self.prefix);
    }

    /// Forget the unit: everything the new checker wrote for it, whether
    /// the unit was checked to its end or left in the middle of a group,
    /// declined or refused (CHECKER_REWRITE 10.13, decision 25, has the
    /// list). The one function that does it: the declarations here,
    /// `Checker::reset` (graph, type table, memos, scratch, the level and
    /// `unexplained_failure`), `Scopes::reset` and `AnnotState::reset`.
    /// Each names every field of what it empties, so a field added later
    /// does not compile until it is decided there. The next unit is checked
    /// as a new worker with the same predefined types and the same names
    /// would check it. O(1) a pool, plus `Scopes::reset` (O(bindings above
    /// the prefix and reads of the unit)) and `TypeVars::reset`
    /// (O(variables of the last item)). No pool is freed. (R5a-3)
    pub fn reset(&mut self, c: &mut Checker, scopes: &mut Scopes, st: &mut AnnotState) {
        self.reset_checker(c);
        scopes.reset();
        st.reset();
        let Decls {
            first,
            prefix: _,
            kept,
            rows,
            members,
            uses,
            types,
            exn: _,
            params,
            stubs,
            group,
            group_len,
            group_rows,
            row_types,
            row_name: _,
            group_binder,
            warnings,
            deprecated_exceptions,
            aliased_exceptions,
            extensions,
            first_constructor: _,
            first_label: _,
            member_marks: _,
            member_generation: _,
            node_marks: _,
            next_mark: _,
            checks,
            written,
            constraints,
            error,
            tied,
            cycle: _,
            properties,
            stated,
            represented,
            defined,
            renamed,
            origins,
            fields,
            expansions,
            kept_labels,
            inlined,
            record_as_object: _,
            annotation_error,
            refused,
            #[cfg(test)]
                decides_constrained_recursion: _,
        } = self;
        rows.truncate(*first as usize);
        members.truncate(kept.members as usize);
        uses.reset(*first);
        types.truncate(kept.types as usize);
        params.clear();
        stubs.clear();
        *group = 0;
        *group_len = 0;
        *group_rows = 0;
        *row_types = 0;
        *group_binder = 0;
        warnings.clear();
        deprecated_exceptions.clear();
        aliased_exceptions.clear();
        extensions.truncate(kept.extensions as usize);
        checks.reset();
        written.clear();
        constraints.reset();
        *error = None;
        *tied = false;
        properties.clear();
        stated.clear();
        represented.clear();
        defined.clear();
        renamed.clear();
        origins.clear();
        fields.clear();
        expansions.clear();
        kept_labels.clear();
        inlined.clear();
        *annotation_error = None;
        *refused = None;
    }

    /// The answer of an annotation of a declaration, whose error becomes the group's.
    /// One test.
    fn annotated<T>(&mut self, answer: Result<T, Refusal>) -> Result<T, Stop> {
        answer.map_err(|refusal| match refusal {
            Refusal::Declined(declined) => Stop::Declined(declined),
            Refusal::Error(error) => {
                self.refused = Some(error);
                Stop::Error
            }
        })
    }

    /// `Stop::Error` of the labels of a record or of an inline record, that of an
    /// exception too, with its kind and place in [`Decls::refused`]. O(1).
    #[cold]
    fn refuse_label(&mut self, kind: ErrorKind, loc: u32, a: u32) -> Stop {
        self.refused = Some(Error { kind, loc, a });
        Stop::Error
    }

    /// No label is left with a second `@as` of a name (`extra_as_attribute`,
    /// compiler/ml/record_runtime.ml:57). One comparison an attribute.
    fn one_runtime_name(
        &mut self,
        arena: &ParseArena,
        label: &LabelDeclaration,
    ) -> Result<(), Stop> {
        match extra_as_attribute(arena, label) {
            Ok(None) => Ok(()),
            Ok(Some(loc)) => Err(self.refuse_label(ErrorKind::RepeatedRuntimeName, loc.0, NONE)),
            Err(_) => Err(Stop::Declined(Declined::UnreadAttribute)),
        }
    }

    /// `Stop::Error` with its [`DeclError`] written. O(1). (R5a-8)
    #[cold]
    pub(super) fn refuse(&mut self, kind: DeclErrorKind, loc: u32, left: Ty, right: Ty) -> Stop {
        self.error = Some(DeclError {
            kind,
            loc,
            left,
            right,
            definition: NONE,
        });
        Stop::Error
    }

    /// `transl_type_decl env rec_flag sdecl_list` (compiler/ml/typedecl.ml:
    /// 1488-1682) as far as it is built: steps 2 to 23 but 18 of CHECKER_REWRITE
    /// 10.3 for one group, in their order. Afterwards every declaration of
    /// the group has its final `TypeInfo` row and its binder is bound in
    /// the current scope.
    ///
    /// On `Err` the graph's level and the usage slot are what they were at
    /// entry, and no group is open (`TypeTable::open_group`); nodes, rows and binders of the group stay until
    /// [`Decls::reset`], and the unit is dropped.
    ///
    /// A recursive group in which a constraint is written is declined before
    /// anything of it is made ([`Declined::ConstrainedRecursion`]), and one that
    /// names or declares a type with tied parameters ([`Decls::tied`]) before
    /// anything of it is checked, whatever its translation found.
    ///
    /// Cost: the sum of the steps it calls, and two loads a declaration of a
    /// recursive group. A group of n declarations is
    /// linear in n plus its annotations' nodes. (R5a-3)
    pub fn check_group(
        &mut self,
        annot: &mut Annot<'_>,
        recursive: bool,
        group: &[TypeDeclaration],
    ) -> Result<(), Stop> {
        let constrained = recursive
            && group
                .iter()
                .any(|declaration| !declaration.ptype_cstrs.is_empty());
        #[cfg(test)]
        let constrained = constrained && !self.decides_constrained_recursion;
        if constrained {
            return Err(Stop::Declined(Declined::ConstrainedRecursion));
        }
        let level = annot.c.g.level;
        let mut result = self.group_steps(annot, recursive, group);
        // `enter_type` refuses it before anything is translated.
        if result == Err(Stop::Error)
            && !recursive
            && let Some(loc) = first_stated(group)
        {
            result = Err(self.refuse(DeclErrorKind::NonrecGadt, loc, Ty(NONE), Ty(NONE)));
        }
        if result.is_err() {
            annot.c.g.level = level;
            annot.c.types.open_group = false;
            annot.scopes.declared();
        }
        debug_assert_eq!(annot.c.g.level, level, "a group leaves the level it found");
        result
    }

    /// The steps of [`Decls::check_group`], which states their cost.
    fn group_steps(
        &mut self,
        annot: &mut Annot<'_>,
        recursive: bool,
        group: &[TypeDeclaration],
    ) -> Result<(), Stop> {
        self.record_as_object = false;
        self.fields.clear();
        self.expand_spreads(annot, group)?;
        self.enter(annot, recursive, group)?;
        let translated: Result<(), Stop> = group.iter().enumerate().try_for_each(|(at, each)| {
            annot.open_warnings(&each.ptype_attributes, Messages::Say)?;
            self.translate(annot, recursive, at as u32, each)?;
            annot.close_warnings(&each.ptype_attributes);
            Ok(())
        });
        self.tied = annot.st.tied;
        self.decline_tied()?;
        translated?;
        // Step 7: `current_slot := None` (1575).
        annot.scopes.declared();
        self.duplicates(annot.scopes, group);
        if recursive {
            self.close_stubs(annot.c)?;
        }
        // Step 9: `newenv` (1582-1586).
        self.bind_group(annot.arena, annot.scopes, recursive);
        annot.c.g.end_def();
        self.install(annot.c, annot.st);
        let own = self.group as usize..(self.group + self.group_len) as usize;
        self.tied |= recursive
            && annot.c.types.rows[own]
                .iter()
                .any(|info| info.reserved & PLAIN_PARAMS == 0);
        self.decline_tied()?;
        if let Err(stop) = self.check_recursion(annot.c, &annot.st.foreign) {
            if stop == Stop::Error && recursive && !self.tied {
                self.recursion_error(annot, group);
                return Err(stop);
            }
            let Some(at) = self.checks.cyclic.checked_sub(self.group) else {
                return Err(stop);
            };
            let Some(declaration) = group.get(at as usize) else {
                return Err(stop);
            };
            let ty = declared_instance(annot, self.group + at);
            let kind = DeclErrorKind::RecursiveAbbrev;
            return Err(self.refuse(kind, declaration.ptype_loc.0, ty, ty));
        }
        self.check_loops(annot)?;
        // Steps 14 and 15, the annotations and step 18. Which of them refuses
        // decides nothing but the error, so that is asked when one does.
        let regular = self.same_parameters(annot.c);
        self.stop_expansions(annot.c);
        let checked = match self.checks.unbound {
            true => Err(Stop::Error),
            false => {
                let annotations = match regular {
                    Ok(()) => self.check_annotations(annot, group),
                    Err(_) => Ok(()),
                };
                annotations.and_then(|()| self.check_constraints(annot, group))
            }
        };
        if let Err(stop) = regular.and(checked) {
            match recursive && !self.tied {
                true => self.recursion_error(annot, group),
                false => self.irregular(annot, group),
            }
            return Err(stop);
        }
        if self.stopped_expansions() {
            debug_assert!(false, "a use that is no instance passed step 18");
            return Err(Stop::Error);
        }
        // Before the parameters are settled: a variable of the body that a use
        // in a parameter binds is still one there (`fvl`, typedecl.ml:1190).
        self.properties(annot.c, annot.arena, group)?;
        self.settle_parameters(annot)?;
        for type_index in self.group..self.group + self.group_len {
            self.install_projection(annot.c, type_index);
        }
        for at in 0..self.fields.len() {
            let [member, first] = self.fields[at];
            let result = annot.c.g.repr(self.members[member as usize].result);
            let owner = annot.c.g.nodes[result.0 as usize].a;
            let private = self.rows[owner as usize].flags & PRIVATE != 0;
            let unboxed = self.representation(owner).is_some_and(|row| row.unboxed);
            self.lift(annot, member, first, [private, unboxed], None);
        }
        Ok(())
    }

    /// The variants of a group with a spread (`expand_variant_spreads`,
    /// compiler/ml/variant_type_spread.ml:33-135), before the group has names: a spread
    /// is of a variant declared before it, without parameters, and none of its
    /// constructors is there already. `bool` and `unit` are none, and both types say the
    /// same with `@unboxed` and `@tag`.
    ///
    /// Cost: a comparison a constructor of the group; for a variant with a spread 1 step
    /// a constructor, `Annot::find_type` a spread and [`Decls::member_at`] a constructor it
    /// gives. (R6e)
    fn expand_spreads(
        &mut self,
        annot: &mut Annot<'_>,
        group: &[TypeDeclaration],
    ) -> Result<(), Stop> {
        self.expansions.clear();
        let arena = annot.arena;
        let is_spread = |constructor: &ConstructorDeclaration| {
            arena.get_string(constructor.pcd_name.txt) == "..."
        };
        for (at, declaration) in group.iter().enumerate() {
            let TypeKind::Ptype_variant(constructors) = &declaration.ptype_kind else {
                continue;
            };
            if !constructors.iter().any(is_spread) {
                continue;
            }
            self.new_member_names();
            for constructor in constructors
                .iter()
                .filter(|constructor| !is_spread(constructor))
            {
                #[cfg(test)]
                super::steps::tick();
                let name = annot
                    .scopes
                    .names
                    .intern(arena.get_string(constructor.pcd_name.txt));
                self.is_marked(annot, name);
                self.member_marks[name.0 as usize] = self.member_generation;
            }
            let attributes = &declaration.ptype_attributes;
            let says = |name: &str| {
                let mut attributes = attributes.iter();
                attributes.any(|(attribute, _)| arena.get_string(attribute.txt) == name)
            };
            let own = Configuration {
                unboxed: says("unboxed"),
                tag_name: parsed_tag_name(arena, attributes.iter())
                    .map_err(|_error| Stop::Error)?,
            };
            let mut spelled = Vec::with_capacity(constructors.len());
            for (place, constructor) in constructors.iter().enumerate() {
                #[cfg(test)]
                super::steps::tick();
                if !is_spread(constructor) {
                    spelled.push(Spelled::Written(place as u32));
                    continue;
                }
                let ConstructorArguments::Pcstr_tuple(arguments) = &constructor.pcd_args else {
                    return Err(Stop::Error);
                };
                let [ty] = arguments[..] else {
                    return Err(Stop::Error);
                };
                let ty = arena.get_core_type(ty);
                // OCaml stops with `Not_found` at any other type.
                let CoreTypeDesc::Ptyp_constr((lid, _)) = &ty.ptyp_desc else {
                    return Err(Stop::Error);
                };
                let lid = arena.get_longident(lid.txt);
                // `CouldNotFindType`, whatever the path lacks (compiler/ml/variant_type_spread.ml:38-40).
                let found = annot.find_type(lid, ty.ptyp_loc.0);
                let (_, owner) = found.map_err(|refusal| match refusal {
                    Refusal::Declined(declined) => Stop::Declined(declined),
                    Refusal::Error(_) => Stop::Error,
                })?;
                let run = self.members_of(annot, owner);
                if run.kind != VARIANT
                    || run.len == 0
                    || [predefined_index("bool"), predefined_index("unit")].contains(&owner)
                    || annot.c.types.info(owner).arity != 0
                    || self.configuration(annot, owner) != own
                {
                    return Err(Stop::Error);
                }
                let mut path = Vec::new();
                spell(arena, lid, &mut path);
                let name = annot.scopes.names.intern(&format!("...{}", path.join(".")));
                spelled.push(Spelled::Spread(place as u32, name));
                for position in 0..run.len {
                    #[cfg(test)]
                    super::steps::tick();
                    let member = self.member_at(annot, owner, position)?;
                    let name = self.members[member as usize].name;
                    if self.is_marked(annot, name) {
                        return Err(Stop::Error);
                    }
                    self.member_marks[name.0 as usize] = self.member_generation;
                    spelled.push(Spelled::Given(member, place as u32));
                }
            }
            self.expansions.push((at as u32, spelled));
        }
        Ok(())
    }

    /// `Stop::Declined` for a group with [`Decls::tied`]. O(1).
    fn decline_tied(&self) -> Result<(), Stop> {
        let tied = self.tied;
        #[cfg(test)]
        let tied = tied && !self.decides_constrained_recursion;
        if tied {
            return Err(Stop::Declined(Declined::ConstrainedRecursion));
        }
        Ok(())
    }

    /// The constructors of the variant at `at` of the group when it has a spread. O(1),
    /// or a binary search.
    pub(super) fn spelled(&self, at: u32) -> Option<&[Spelled]> {
        let found = self.expansions.binary_search_by_key(&at, |row| row.0);
        found.ok().map(|row| &self.expansions[row].1[..])
    }

    /// The error of a refused recursive group: a cycle, which OCaml looks for
    /// first (compiler/ml/typedecl.ml:1601-1617), or the one of
    /// [`Decls::irregular`]. The cost of the two walks.
    #[cold]
    fn recursion_error(&mut self, annot: &mut Annot<'_>, group: &[TypeDeclaration]) {
        if !self.name_cycle(annot, group) {
            self.irregular(annot, group);
        }
    }

    /// Steps 2 to 4 of CHECKER_REWRITE 10.3 (compiler/ml/typedecl.ml:
    /// 1514-1548, `enter_type` 67-103): `begin_def`, then a [`DeclRow`], a
    /// `TypeInfo` row and a binder per declaration, all rows with
    /// `expand::PLAIN_PARAMS` (the parameters of a stub are distinct
    /// `newgenvar ()`, 85). In a recursive group the binders are bound now,
    /// each armed for its unused warning, and the row of a declaration with
    /// a manifest is a stub: an abbreviation whose body is a new variable
    /// at the current level (89-92), kept in [`Decls::stubs`]
    /// (CHECKER_REWRITE 10.13, decision 22). A group that is not recursive
    /// enters nothing a name can find (78-81).
    ///
    /// A feature a later slice builds has declined before: `unit::scan_unit`
    /// (or `unit::scan_group`) has answered for the group.
    ///
    /// Cost: 2 steps a declaration, 3 in a recursive group (the binder
    /// pushed, bound), and for a stub with parameters the capture of
    /// their tuple: 2 steps a parameter. (R5a-3)
    pub fn enter(
        &mut self,
        annot: &mut Annot<'_>,
        recursive: bool,
        group: &[TypeDeclaration],
    ) -> Result<(), Stop> {
        annot.c.g.begin_def();
        annot.c.types.open_group = recursive;
        annot.st.tied = false;
        self.enter_row_types(annot, group);
        self.group = annot.c.types.rows.len() as u32;
        self.group_len = group.len() as u32;
        self.group_binder = annot.scopes.binders.len();
        self.rows.resize(self.group as usize, NO_DECL);
        self.stubs.clear();
        for declaration in group {
            #[cfg(test)]
            super::steps::tick();
            // The scan has declined a longer list.
            let arity = declaration.ptype_params.len() as u16;
            let type_index = annot.c.types.rows.len() as u32;
            let name = annot.st.strs.name(
                annot.arena,
                &mut annot.scopes.names,
                declaration.ptype_name.txt,
            );
            let private = match declaration.ptype_private {
                PrivateFlag::Public => 0,
                PrivateFlag::Private if is_fixed(annot.arena, declaration) => PRIVATE | FIXED,
                PrivateFlag::Private => PRIVATE,
            };
            // Abstract until its kind is known, as OCaml's (`enter_type`,
            // compiler/ml/typedecl.ml:76-103).
            let expands = expansion_flag(ABSTRACT, private);
            let mut manifest = NONE;
            if recursive {
                let stub = match declaration.ptype_manifest {
                    Some(_) => {
                        let body = variable(&mut annot.c.g);
                        manifest = stub_manifest(annot.c, arity, body);
                        body
                    }
                    None => Ty(NONE),
                };
                self.stubs.push(stub);
            }
            annot.c.types.rows.push(TypeInfo {
                manifest,
                scope: Scope::NONE,
                newtype: NONE,
                arity,
                flags: LOCAL | if manifest != NONE { expands } else { 0 },
                reserved: PLAIN_PARAMS,
            });
            let marked = match is_immediate(annot.arena, &declaration.ptype_attributes) {
                true => MARKED_IMMEDIATE,
                false => 0,
            } | private;
            self.rows.push(DeclRow {
                kind: ABSTRACT,
                flags: if recursive { STUB } else { 0 } | marked,
                arity,
                params: NONE,
                manifest: Ty(NONE),
                members: self.members.len() as u32,
                member_len: 0,
                name,
                loc: declaration.ptype_loc.0,
            });
            let key = Key::new(name, Namespace::Type);
            let binder = annot.scopes.binders.push(
                key,
                type_index,
                declaration.ptype_loc.0,
                BinderKind::Type,
            );
            read_deprecation(
                annot.arena,
                annot.scopes,
                binder,
                &declaration.ptype_attributes,
            )?;
            if recursive {
                bind_declaration(annot.arena, annot.scopes, binder);
            }
        }
        Ok(())
    }

    /// The abstract types `t#row` of the fixed declarations of a group, before its
    /// own rows (compiler/ml/typedecl.ml:1488-1503): parameters and their written
    /// variances of `t`, which for an abstract type are its variances. They are no
    /// part of the group: a program cannot write the name, so their binder, which
    /// gives the identifier in the publication, is never in scope, and nothing of
    /// theirs is checked again. `Decls::group_rows` is the first,
    /// or the group itself. 1 step a declaration, and 1 a parameter of a fixed
    /// one. (R6b)
    fn enter_row_types(&mut self, annot: &mut Annot<'_>, group: &[TypeDeclaration]) {
        self.group_rows = annot.c.types.rows.len() as u32;
        let count = group
            .iter()
            .filter(|each| is_fixed(annot.arena, each))
            .count() as u32;
        if count == 0 {
            return;
        }
        self.row_types += count;
        self.rows.resize(self.group_rows as usize, NO_DECL);
        for (owner, declaration) in (self.group_rows + count..).zip(group) {
            #[cfg(test)]
            super::steps::tick();
            if is_fixed(annot.arena, declaration) {
                let name = annot.arena.get_string(declaration.ptype_name.txt);
                self.row_name.clear();
                self.row_name.push_str(name);
                self.row_name.push_str("#row");
                let name = annot.scopes.names.intern(&self.row_name);
                let arity = declaration.ptype_params.len() as u16;
                let types = &mut annot.c.types;
                let at = types.rows.len();
                types.rows.push(TypeInfo {
                    manifest: NONE,
                    scope: Scope::NONE,
                    newtype: NONE,
                    arity,
                    flags: LOCAL,
                    reserved: PLAIN_PARAMS,
                });
                types.variances.resize(at, NONE);
                types.variances.push(types.occurs.len() as u32);
                types.injective_bits.resize(at + 1, 0);
                for &(_, written) in &declaration.ptype_params {
                    #[cfg(test)]
                    super::steps::tick();
                    types.occurs.push(of_parameter(
                        0,
                        Written {
                            written,
                            definition: Definition::None,
                            variable: true,
                            private: true,
                        },
                    ));
                }
                self.rows.push(DeclRow {
                    kind: ABSTRACT,
                    flags: PRIVATE | ROW_OF,
                    arity,
                    params: NONE,
                    manifest: Ty(NONE),
                    members: owner,
                    member_len: 0,
                    name,
                    loc: declaration.ptype_loc.0,
                });
                let key = Key::new(name, Namespace::Type);
                let binders = &mut annot.scopes.binders;
                let binder =
                    binders.push(key, at as u32, declaration.ptype_loc.0, BinderKind::Type);
                self.uses.bound(at as u32, binder, binders.len());
            }
        }
    }

    /// `set_fixed_row` (compiler/ml/typedecl.ml:139-158): the row of the manifest is
    /// fixed and ends in `t#row<params>`, no longer in a variable. A row without a
    /// variable is `Bad_fixed_type`. `private [..]` is written with the row, so the
    /// expanded node is the annotation's own. O(tags or fields). (R6b)
    fn set_fixed_row(&mut self, c: &mut Checker, type_index: u32) -> Result<(), Stop> {
        let owned = self.rows[self.group_rows as usize..self.group as usize]
            .iter()
            .position(|row| row.members == type_index);
        let row_type = self.group_rows + owned.expect("a fixed type has a row type") as u32;
        let row = self.rows[type_index as usize];
        let head = c
            .expand_head(row.manifest, ExpandMode::Safe)
            .map_err(|_clash| Stop::Error)?;
        let head = c.g.repr(head);
        let node = c.g.nodes[head.0 as usize];
        let end = c.row_rest(head).ok_or(Stop::Error)?;
        if c.is_variant(node) {
            let mut settled = true;
            let read = c.read_row(node, |_, field| {
                settled &= !matches!(field.kind, RowFieldKind::Either { .. });
            });
            if settled && read.is_some_and(|(closed, _)| closed) {
                return Err(Stop::Error);
            }
            // The flag of a chain of rows is the last one's (`row_repr`).
            let mut last = node;
            loop {
                let ExtraDescriptor::Variant(at) = c.extras.descriptors[last.a as usize] else {
                    unreachable!("a variant");
                };
                let below = c.g.lists[(last.b + c.extras.variants[at as usize].more) as usize];
                let below = c.g.repr(below);
                if below == end {
                    c.extras.variants[at as usize].fixed = true;
                    break;
                }
                last = c.g.nodes[below.0 as usize];
            }
        }
        let variable = c.g.nodes[end.0 as usize];
        if variable.tag() != VAR {
            return Err(Stop::Error);
        }
        let params = row.params as usize..row.params as usize + usize::from(row.arity);
        let own = own_type(&mut c.g, row_type, &self.params[params]);
        c.g.nodes[own.0 as usize].level = variable.level;
        c.g.link(end, own);
        Ok(())
    }

    /// Step 9 (compiler/ml/typedecl.ml:1582-1586): the binders of a group that
    /// is not recursive bound and armed, those of a recursive one are
    /// (`enter`); then each declaration's members ([`Decls::bind_members`]).
    /// The fold runs from the RIGHT, so the last declaration's unused warnings
    /// are asked for first and printed first (`type a = int and b = string`, both
    /// unused: OCaml reports `b`, then `a`), and of two members of one name
    /// in a group the first declaration's is found. 1 step a declaration, 2 a
    /// member. (R5a-3, R5b-2)
    fn bind_group(&mut self, arena: &ParseArena, scopes: &mut Scopes, recursive: bool) {
        for at in (0..self.group_len).rev() {
            let binder = Binder(self.group_binder + at);
            if !recursive {
                bind_declaration(arena, scopes, binder);
            }
            self.bind_members(Some(arena), scopes, self.group + at, binder);
        }
    }

    /// `store_type` (compiler/ml/env.ml:1801-1842): the constructors or labels of
    /// a type bound in the current scope, their binders one after another in the
    /// order of the declaration. The constructors are armed for warning 37 at the
    /// type's location, but for a type whose name starts with `_` and one with a
    /// ghost location; a predefined type (no `arena`) arms nothing. 2 steps a
    /// member. (R5b-2)
    fn bind_members(
        &mut self,
        arena: Option<&ParseArena>,
        scopes: &mut Scopes,
        type_index: u32,
        binder: Binder,
    ) {
        let row = self.rows[type_index as usize];
        self.uses.bound(type_index, binder, scopes.binders.len());
        let (kind, namespace) = match row.kind {
            RECORD => (BinderKind::Label, Namespace::Label),
            VARIANT => (BinderKind::Constructor, Namespace::Constructor),
            _ => return,
        };
        let named = !matches!(
            scopes.names.text(row.name).as_bytes().first(),
            None | Some(b'_')
        );
        let arms = kind == BinderKind::Constructor
            && named
            && arena.is_some_and(|arena| !arena.loc_ghost(crate::parse_arena::LocIdx(row.loc)));
        for member in row.members..row.members + row.member_len {
            let key = Key::new(self.members[member as usize].name, namespace);
            let binder = scopes.binders.push(key, member, row.loc, kind);
            scopes.bind(binder);
            if arms {
                scopes.arm(binder);
            }
        }
    }

    /// Step 5: `transl_declaration` of declaration `at` of the group
    /// (compiler/ml/typedecl.ml:414-792, called at 1549-1557) for an
    /// abstract type, an abbreviation, a record and a variant, in its
    /// order: `reset_type_variables` and `begin_def` (420-421), the
    /// parameters (422, `make_params` 165-170,
    /// [`Annot::transl_type_param`]), the members ([`Decls::labels`],
    /// [`Decls::constructors`]), the manifest under the fixed policy
    /// (732-738: `no_row` is true for all but a fixed type), `end_def`
    /// (764), and for a manifest of a recursive group
    /// [`Decls::cyclic_abbrev`] (773-778). Uses of the group's own types
    /// are recorded for the declaration
    /// (`Scopes::declare`). An error of any of them is `Stop::Error`.
    ///
    /// A group that is not recursive skips `cyclic_abbrev`: its manifests
    /// name finished types only, and no expansion of those leads to a type
    /// that has no name yet, so the answer is false; OCaml walks the whole
    /// chain to give it, which over a unit of n aliases one on the other is
    /// n * n / 2 expansions.
    ///
    /// Cost: 1 step, 1 a parameter, the members', the annotation's, and the
    /// chain of `cyclic_abbrev`. (R5a-3 to R5a-5)
    pub fn translate(
        &mut self,
        annot: &mut Annot<'_>,
        recursive: bool,
        at: u32,
        declaration: &TypeDeclaration,
    ) -> Result<(), Stop> {
        #[cfg(test)]
        super::steps::tick();
        let type_index = self.group + at;
        self.state(annot.arena, type_index, declaration)?;
        if recursive {
            annot
                .scopes
                .declare(Binder(self.group_binder), Binder(self.group_binder + at));
        }
        annot.st.vars.reset(annot.c.g.level);
        annot.c.g.begin_def();
        self.rows[type_index as usize].params = self.params.len() as u32;
        for &(param, _) in &declaration.ptype_params {
            let param = self.annotated(annot.transl_type_param(param))?;
            self.params.push(param);
        }
        // Both sides of every constraint now, unified after the manifest
        // (424-430, 755-763).
        self.written.clear();
        for &(left, right, loc) in &declaration.ptype_cstrs {
            #[cfg(test)]
            super::steps::tick();
            let left = self.annotated(annot.transl_simple_type(left, false))?;
            let right = self.annotated(annot.transl_simple_type(right, false))?;
            self.written.push((left, right, loc.0));
        }
        let unboxed = self.says_unboxed(annot.arena, declaration)?;
        match &declaration.ptype_kind {
            TypeKind::Ptype_record(labels) => {
                match self.braces(annot, labels, true, Some(declaration.ptype_loc.0))? {
                    Braces::Record { first, array } => {
                        let row = &mut self.rows[type_index as usize];
                        row.kind = RECORD;
                        row.members = first;
                        row.member_len = self.members.len() as u32 - first;
                        if array {
                            row.flags |= RECORD_ARRAY;
                        }
                    }
                    Braces::Object(ty) => {
                        self.rows[type_index as usize].manifest = ty;
                        self.record_as_object = true;
                    }
                }
                if unboxed && self.rows[type_index as usize].kind == RECORD {
                    self.represent(type_index, true);
                }
            }
            TypeKind::Ptype_variant(constructors) => {
                let stated = unboxed || has_tag_name(annot.arena, &declaration.ptype_attributes);
                if let Some((_, _, loc)) = declaration.ptype_cstrs.first()
                    && constructors.iter().any(|row| row.pcd_res.is_some())
                {
                    // 470-474.
                    annot
                        .scopes
                        .warn(WarningKind::ConstraintOnGadt, loc.0, NONE, 0);
                }
                match self.spelled(at) {
                    None => self.constructors(
                        annot,
                        recursive,
                        type_index,
                        constructors,
                        unboxed,
                        stated,
                    )?,
                    Some(spelled) => {
                        let spelled = spelled.to_vec();
                        self.spread_constructors(
                            annot,
                            recursive,
                            type_index,
                            constructors,
                            &spelled,
                        )?;
                    }
                }
                if self.rows[type_index as usize].flags & STATED != 0 {
                    let attributes = declaration.ptype_attributes.iter();
                    let tag_name = parsed_tag_name(annot.arena, attributes);
                    let row = self.represented.last_mut().expect("the variant's row");
                    row.tag_name = tag_name.unwrap_or(None);
                }
            }
            TypeKind::Ptype_abstract | TypeKind::Ptype_open => {}
        }
        if let Some(root) = declaration.ptype_manifest {
            // `no_row` (732-738): a fixed type may leave its row open.
            let fixed = self.rows[type_index as usize].flags & FIXED != 0;
            self.rows[type_index as usize].manifest =
                self.annotated(annot.transl_simple_type(root, !fixed))?;
        }
        for at in 0..self.written.len() {
            #[cfg(test)]
            super::steps::tick();
            let (left, right, loc) = self.written[at];
            if annot.c.unify(left, right).is_err() {
                return Err(self.refuse(DeclErrorKind::InconsistentConstraint, loc, left, right));
            }
        }
        annot.c.g.end_def();
        if self.rows[type_index as usize].flags & FIXED != 0 {
            self.set_fixed_row(annot.c, type_index)?;
        }
        let manifest = self.rows[type_index as usize].manifest;
        if recursive && manifest.0 != NONE && self.cyclic_abbrev(annot.c, type_index, manifest) {
            let row = self.rows[type_index as usize];
            let params = &self.params[row.params as usize..][..usize::from(row.arity)];
            let ty = own_type(&mut annot.c.g, type_index, params);
            let kind = DeclErrorKind::RecursiveAbbrev;
            return Err(self.refuse(kind, declaration.ptype_loc.0, ty, ty));
        }
        Ok(())
    }

    /// The fields of a record or of a constructor (compiler/ml/typedecl.ml:239-283,
    /// 660-728), `fixed` as [`Annot::transl_simple_type`] has it. `unique`: a name a
    /// spread gives twice is refused at this place, which nothing asks of a constructor;
    /// there the first one is found. [`Decls::labels`] or [`Decls::spread_labels`]. (R6e)
    fn braces(
        &mut self,
        annot: &mut Annot<'_>,
        labels: &[LabelDeclaration],
        fixed: bool,
        unique: Option<u32>,
    ) -> Result<Braces, Stop> {
        self.new_member_names();
        if labels.iter().any(|label| is_spread(annot.arena, label)) {
            return self.spread_labels(annot, labels, fixed, unique);
        }
        let first = self.members.len() as u32;
        let array = self.labels(annot, labels, fixed)?;
        Ok(Braces::Record { first, array })
    }

    /// `transl_labels` of a record (compiler/ml/typedecl.ml:172-229): first
    /// `Record_runtime.check_duplicated_labels` over all the names
    /// (record_runtime.ml:38-59; `Stop::Error`, `Duplicate_label`, before
    /// any type is translated), a [`MemberRow`] a label on the way; then
    /// the type of each field under the fixed policy. OCaml wraps a type
    /// that is not polymorphic in `Ptyp_poly []` (`force_poly`, 194) and
    /// takes a `Tpoly` without variables off again (217-219): here nothing
    /// is wrapped, and what is left to take off is a binder none of whose
    /// variables occurs (`{m: 'a. int}`).
    ///
    /// Answers whether the record is [`RECORD_ARRAY`]: when its names at run time, those `@as`
    /// gives, are `0`, `1`, .. in order (`Record_runtime.is_array`), optional or
    /// not. A second `@as` with a name is an error (`extra_as_attribute`). A
    /// record with a spread is [`Decls::spread_labels`]'.
    ///
    /// The type of an optional field is under a constructor when an empty
    /// binder would be taken off: `{m?: 'a. int}` keeps it.
    ///
    /// Cost: 2 steps a label and its annotation's, 1 more for a renamed one, one
    /// comparison an attribute; the text of a name is compared with its position
    /// while every one before it was equal. (R5a-4)
    fn labels(
        &mut self,
        annot: &mut Annot<'_>,
        labels: &[LabelDeclaration],
        fixed: bool,
    ) -> Result<bool, Stop> {
        let mut array = !labels.is_empty();
        for (at, label) in labels.iter().enumerate() {
            let mutable = match label.pld_mutable {
                MutableFlag::Mutable => MEMBER_MUTABLE,
                MutableFlag::Immutable => 0,
            };
            let types = (self.types.len() + at) as u32;
            let optional = if label.pld_optional {
                MEMBER_OPTIONAL
            } else {
                0
            };
            let flags = mutable | optional | 1 << MEMBER_ARGS_SHIFT;
            let arena = annot.arena;
            let mut name = arena.get_string(label.pld_name.txt);
            let (own, own_loc) = (label.pld_name.txt, label.pld_name.loc.0);
            let own = annot.st.strs.name(arena, &mut annot.scopes.names, own);
            if self.is_marked(annot, own) {
                return Err(self.refuse_label(ErrorKind::DuplicateLabel, own_loc, own.0));
            }
            // Compared with the names before this label: `@as("x") x` keeps its
            // name (record_runtime.ml:53-55).
            let renamed = match &label.pld_runtime_name {
                Some(runtime) => {
                    name = runtime.txt.semantic(arena);
                    let name = annot.scopes.names.intern(name);
                    if self.is_marked(annot, name) {
                        let loc = runtime.loc.0;
                        return Err(self.refuse_label(ErrorKind::DuplicateLabel, loc, name.0));
                    }
                    let runtime = name;
                    Some(runtime)
                }
                None => None,
            };
            self.member(annot, label.pld_name.txt, types, flags)?;
            if let Some(runtime) = renamed {
                #[cfg(test)]
                super::steps::tick();
                let member = self.members.len() - 1;
                self.member_marks[runtime.0 as usize] = self.member_generation;
                self.members[member].flags |= MEMBER_RENAMED;
                self.renamed.push((member as u32, runtime));
            }
            array = array && is_position(name, at);
        }
        for label in labels {
            #[cfg(test)]
            super::steps::tick();
            self.one_runtime_name(annot.arena, label)?;
            annot.open_warnings(&label.pld_attributes, Messages::Say)?;
            let ty = if label.pld_optional {
                self.annotated(annot.transl_optional(label.pld_type, fixed))?
            } else {
                self.annotated(annot.transl_simple_type(label.pld_type, fixed))?
            };
            annot.close_warnings(&label.pld_attributes);
            let ty = without_empty_binder(annot.c, ty);
            self.types.push(ty);
        }
        Ok(array)
    }

    /// The labels of a record with a spread (compiler/ml/typedecl.ml:660-728):
    /// those written, translated as [`Decls::labels`] does, a spread's type too;
    /// then `expand_labels_with_type_spreads` (compiler/ml/record_type_spread.ml:
    /// 109-166) and the names of all once more (671-693). A spread label keeps what
    /// its record says of it, its name at run time too, which is compared with no
    /// other: only the written ones are (`check_duplicated_labels`).
    ///
    /// When a spread is of no record, which one of the same group is not yet
    /// either, a label beside it is refused, and the spreads alone are an object:
    /// the declaration is an abbreviation then.
    ///
    /// Cost: that of the written labels; a spread's `Checker::concrete`; and for a
    /// label it gives 2 steps, [`Decls::member_at`] and
    /// `Checker::substitute_parameters`. (R6e)
    fn spread_labels(
        &mut self,
        annot: &mut Annot<'_>,
        labels: &[LabelDeclaration],
        fixed: bool,
        unique: Option<u32>,
    ) -> Result<Braces, Stop> {
        let arena = annot.arena;
        let mut written = Vec::with_capacity(labels.len());
        for label in labels {
            #[cfg(test)]
            super::steps::tick();
            let name = annot
                .scopes
                .names
                .intern(arena.get_string(label.pld_name.txt));
            let spread = is_spread(arena, label);
            if self.is_marked(annot, name) && !spread {
                let loc = label.pld_name.loc.0;
                return Err(self.refuse_label(ErrorKind::DuplicateLabel, loc, name.0));
            }
            // Before its own name is marked: `@as("x") x` keeps it.
            let runtime = match &label.pld_runtime_name {
                Some(runtime) => {
                    let name = annot.scopes.names.intern(runtime.txt.semantic(arena));
                    if self.is_marked(annot, name) {
                        let loc = runtime.loc.0;
                        return Err(self.refuse_label(ErrorKind::DuplicateLabel, loc, name.0));
                    }
                    Some(name)
                }
                None => None,
            };
            for name in [Some(name), runtime].into_iter().flatten() {
                self.member_marks[name.0 as usize] = self.member_generation;
            }
            let flag = |on: bool, flag: u32| if on { flag } else { 0 };
            let mutable = flag(label.pld_mutable == MutableFlag::Mutable, MEMBER_MUTABLE);
            written.push(Expanded {
                name,
                runtime,
                flags: mutable | flag(label.pld_optional, MEMBER_OPTIONAL),
                ty: Ty(NONE),
                origin: LabelOrigin::Written(written.len() as u32),
            });
        }
        for (label, row) in labels.iter().zip(&mut written) {
            #[cfg(test)]
            super::steps::tick();
            self.one_runtime_name(arena, label)?;
            annot.open_warnings(&label.pld_attributes, Messages::Say)?;
            row.ty = if label.pld_optional {
                self.annotated(annot.transl_optional(label.pld_type, fixed))?
            } else {
                self.annotated(annot.transl_simple_type(label.pld_type, fixed))?
            };
            annot.close_warnings(&label.pld_attributes);
        }
        let mut expanded = Vec::with_capacity(written.len());
        for (label, mut row) in labels.iter().zip(written) {
            if !is_spread(arena, label) {
                row.ty = without_empty_binder(annot.c, row.ty);
                expanded.push(row);
            } else if !self.spread_record(annot, row.ty, &mut expanded)? {
                if let Some(field) = labels.iter().find(|label| !is_spread(arena, label)) {
                    let name = annot
                        .scopes
                        .names
                        .intern(arena.get_string(field.pld_name.txt));
                    let kind = ErrorKind::ObjectSpreadWithField;
                    return Err(self.refuse_label(kind, field.pld_loc.0, name.0));
                }
                let spread: Vec<_> = labels.iter().map(|label| label.pld_type).collect();
                let object = annot.transl_spread_object(&spread, fixed);
                return Ok(Braces::Object(self.annotated(object)?));
            }
        }
        // A member of another unit was filled on the way: the record's own rows
        // start after those.
        self.new_member_names();
        let first = self.members.len() as u32;
        let mut array = !expanded.is_empty();
        for (at, row) in expanded.iter().enumerate() {
            #[cfg(test)]
            super::steps::tick();
            let given = self.is_marked(annot, row.name);
            if let Some(loc) = unique
                && given
            {
                return Err(self.refuse_label(ErrorKind::DuplicateLabel, loc, row.name.0));
            }
            self.member_marks[row.name.0 as usize] = self.member_generation;
            let member = self.members.len() as u32;
            let mut flags = row.flags | 1 << MEMBER_ARGS_SHIFT;
            if let Some(runtime) = row.runtime {
                flags |= MEMBER_RENAMED;
                self.renamed.push((member, runtime));
            }
            self.members.push(MemberRow {
                name: row.name,
                result: Ty(NONE),
                types: self.types.len() as u32,
                flags,
            });
            self.types.push(row.ty);
            self.origins.push((member, row.origin));
            array =
                array && is_position(annot.scopes.names.text(row.runtime.unwrap_or(row.name)), at);
        }
        Ok(Braces::Record { first, array })
    }

    /// The labels of the record `ty` is, with its arguments for the parameters
    /// (`process_lbls`, compiler/ml/record_type_spread.ml:139-160), pushed on
    /// `out`; `false` when it is none. The arguments are those of the type as it is
    /// written, whatever abbreviations are between it and the record. The cost of
    /// [`Decls::spread_labels`] for one spread. (R6e)
    fn spread_record(
        &mut self,
        annot: &mut Annot<'_>,
        ty: Ty,
        out: &mut Vec<Expanded>,
    ) -> Result<bool, Stop> {
        let Some(found) = annot.c.concrete(ty) else {
            return Ok(false);
        };
        let owner = found.declaration;
        let run = self.members_of(annot, owner);
        if run.kind != RECORD {
            return Ok(false);
        }
        let node = annot.c.g.repr(ty);
        let node = annot.c.g.nodes[node.0 as usize];
        let arguments = node.b as usize + 1..(node.b + 1 + node.arity()) as usize;
        let arguments = annot.c.g.lists[arguments].to_vec();
        for position in 0..run.len {
            #[cfg(test)]
            super::steps::tick();
            let at = self.member_at(annot, owner, position)?;
            let member = self.members[at as usize];
            let published = (run.row != NONE).then(|| {
                let row = annot.st.foreign.rows[run.row as usize];
                let segment = &*annot.scopes.units[row.unit as usize].segment;
                let first = segment.type_declarations[row.declaration as usize].members;
                let label = segment.members[(first + position) as usize].args;
                (row.unit, label)
            });
            let (runtime, origin) = match published {
                Some((unit, label)) => {
                    let Scopes { names, units, .. } = &mut *annot.scopes;
                    let segment = &*units[unit as usize].segment;
                    let runtime = match segment.signature.labels[label as usize].runtime_name {
                        NONE => None,
                        text => Some(names.intern(segment.text(text))),
                    };
                    (runtime, LabelOrigin::Published(unit, label))
                }
                None => {
                    let renamed = member.flags & MEMBER_RENAMED != 0;
                    let owner = annot.st.foreign.own.declared(owner);
                    let at = self.rows[owner as usize].members + position;
                    let origin = match self.origin(owner, position) {
                        LabelOrigin::Written(position) => LabelOrigin::Own(owner, position),
                        other => other,
                    };
                    (renamed.then(|| self.runtime_name(at)), origin)
                }
            };
            let declared = self.types[member.types().start];
            out.push(Expanded {
                name: member.name,
                runtime,
                flags: member.flags & (MEMBER_MUTABLE | MEMBER_OPTIONAL),
                ty: annot
                    .c
                    .substitute_parameters(declared, member.result, &arguments),
                origin,
            });
        }
        Ok(true)
    }

    /// Where the label at `position` of the unit's record `type_index` is written.
    /// O(1), and a binary search in a unit with a spread. (R6e)
    pub fn origin(&self, type_index: u32, position: u32) -> LabelOrigin {
        let member = self.rows[type_index as usize].members + position;
        origin_of(&self.origins, member, position)
    }

    /// The constructors of a variant (compiler/ml/typedecl.ml:474-644):
    /// every name first (`Duplicate_constructor`, 484-490, at the
    /// declaration's location, before any type is translated), a
    /// [`MemberRow`] a constructor on the way; then the arguments of each
    /// in order under the fixed policy (`make_constructor` without a
    /// result, 309-311, and `transl_constructor_arguments env true`,
    /// 239-242), or [`Decls::stated_constructor`]. No type of an argument is
    /// polymorphic: the grammar has no binder there.
    ///
    /// The plain layout (step 16 of CHECKER_REWRITE 10.3) needs nothing
    /// more: `check_invariant` tells constructors apart by their names, and
    /// they differ. With `stated`, or an attribute of a constructor that says what
    /// it is at run time, there is a row of [`Decls::represented`]; `unboxed`:
    /// the declaration has `@unboxed`.
    ///
    /// Cost: 1 step a constructor, 1 an argument, and its annotation's; one
    /// comparison an attribute.
    /// (R5a-5)
    fn constructors(
        &mut self,
        annot: &mut Annot<'_>,
        recursive: bool,
        type_index: u32,
        constructors: &[ConstructorDeclaration],
        unboxed: bool,
        mut stated: bool,
    ) -> Result<(), Stop> {
        self.start_members(type_index, VARIANT);
        let mut types = self.types.len() as u32;
        let mut braces = false;
        for constructor in constructors {
            let len = match &constructor.pcd_args {
                ConstructorArguments::Pcstr_tuple(arguments) => arguments.len() as u32,
                // Known once the fields are translated.
                ConstructorArguments::Pcstr_record(_) => {
                    braces = true;
                    0
                }
            };
            let (flags, says) = self.written_flags(annot, recursive, type_index, constructor)?;
            let flags = flags | len << MEMBER_ARGS_SHIFT;
            stated |= says;
            types += len + u32::from(flags & MEMBER_RESULT != 0);
            let first = types - len - u32::from(flags & MEMBER_RESULT != 0);
            self.member(annot, constructor.pcd_name.txt, first, flags)?;
        }
        self.rows[type_index as usize].member_len = constructors.len() as u32;
        if stated {
            self.represent_variant(annot.arena, type_index, constructors, unboxed)?;
        }
        let first = self.rows[type_index as usize].members;
        for (member, constructor) in (first..).zip(constructors) {
            // Around the arguments and the result (compiler/ml/typedecl.ml:638).
            annot.open_warnings(&constructor.pcd_attributes, Messages::Say)?;
            if stated {
                self.constructor_tag(annot.arena, constructor)?;
            }
            if braces {
                self.members[member as usize].types = self.types.len() as u32;
            }
            match constructor.pcd_res {
                Some(result) => {
                    self.stated_constructor(annot, type_index, member, constructor, result)?;
                }
                None => self.arguments(annot, member, constructor, true)?,
            }
            annot.close_warnings(&constructor.pcd_attributes);
        }
        Ok(())
    }

    /// The flags of a constructor as it is written, without the number of its arguments,
    /// and whether it says what it is at run time. One comparison an attribute.
    fn written_flags(
        &mut self,
        annot: &Annot<'_>,
        recursive: bool,
        type_index: u32,
        constructor: &ConstructorDeclaration,
    ) -> Result<(u32, bool), Stop> {
        let mut flags = 0;
        let mut stated = constructor.pcd_runtime_tag.is_some();
        for (name, _) in &constructor.pcd_attributes {
            let name = annot.arena.get_string(name.txt);
            stated |= matches!(name, "as" | "tag" | "unboxed");
            flags |= super::foreign::attribute_flag(name);
        }
        if flags & MEMBER_WARNS != 0 && !reads_a_reason(annot.arena, constructor)? {
            flags ^= MEMBER_WARNS | MEMBER_WARNS_QUIETLY;
        }
        if constructor.pcd_res.is_some() {
            if !recursive {
                return Err(Stop::Error);
            }
            self.rows[type_index as usize].flags |= RESULTS;
            flags |= MEMBER_RESULT;
        }
        Ok((flags, stated))
    }

    /// [`Decls::constructors`] of a variant with a spread (compiler/ml/typedecl.ml:
    /// 535-642): a constructor a spread gives is the one of its type, with that one's
    /// types, attributes, tag and stated result, which is then no type of this variant.
    /// Its inline record is one of this variant. The type of a spread is translated in
    /// its place, for the uses.
    ///
    /// Cost: 2 steps a constructor, 1 a type of a given one, and that of
    /// [`Decls::constructors`] for the written ones. (R6e)
    fn spread_constructors(
        &mut self,
        annot: &mut Annot<'_>,
        recursive: bool,
        type_index: u32,
        constructors: &[ConstructorDeclaration],
        spelled: &[Spelled],
    ) -> Result<(), Stop> {
        self.start_members(type_index, VARIANT);
        let first = self.members.len() as u32;
        let mut tags = Vec::with_capacity(spelled.len());
        for &row in spelled {
            match row {
                Spelled::Spread(..) => continue,
                Spelled::Written(at) => {
                    let constructor = &constructors[at as usize];
                    let (flags, _) =
                        self.written_flags(annot, recursive, type_index, constructor)?;
                    let len = match &constructor.pcd_args {
                        ConstructorArguments::Pcstr_tuple(arguments) => arguments.len() as u32,
                        ConstructorArguments::Pcstr_record(_) => 0,
                    };
                    let flags = flags | len << MEMBER_ARGS_SHIFT;
                    let origin = (self.members.len() as u32, LabelOrigin::Written(at));
                    self.origins.push(origin);
                    self.member(annot, constructor.pcd_name.txt, NONE, flags)?;
                    tags.push(None);
                }
                Spelled::Given(from, _) => {
                    #[cfg(test)]
                    super::steps::tick();
                    let row = self.members[from as usize];
                    let (origin, tag) = self.given(annot, from);
                    self.origins.push((self.members.len() as u32, origin));
                    if row.flags & MEMBER_RESULT != 0 {
                        self.rows[type_index as usize].flags |= RESULTS;
                    }
                    let kept = MEMBER_WARNS | MEMBER_WARNS_QUIETLY | MEMBER_LITERAL | MEMBER_RESULT;
                    let mut flags = row.flags & kept;
                    if let LabelOrigin::Published(unit, row) = origin {
                        // A row of a use has only a deprecation that a use tells.
                        let segment = &annot.scopes.units[unit as usize].segment;
                        let attributes = segment.signature.constructors[row as usize].attributes;
                        if flags & MEMBER_WARNS == 0
                            && super::foreign::is_deprecated(segment, attributes)
                        {
                            flags |= MEMBER_WARNS_QUIETLY;
                        }
                    }
                    self.members.push(MemberRow {
                        name: row.name,
                        result: Ty(NONE),
                        types: NONE,
                        flags,
                    });
                    tags.push(tag);
                }
            }
        }
        let len = self.members.len() as u32 - first;
        self.rows[type_index as usize].member_len = len;
        // Two constructors at least, or a spread around one: never the value of its
        // argument. What the constructors a spread gives are at run time is stated.
        self.represent_variant(annot.arena, type_index, constructors, false)?;
        let mut members = first..first + len;
        for &row in spelled {
            if let Spelled::Spread(at, _) = row {
                let ConstructorArguments::Pcstr_tuple(ty) = &constructors[at as usize].pcd_args
                else {
                    unreachable!("`expand_spreads`");
                };
                let attributes = &constructors[at as usize].pcd_attributes;
                annot.open_warnings(attributes, Messages::Say)?;
                self.annotated(annot.transl_simple_type(ty[0], true))?;
                annot.close_warnings(attributes);
                continue;
            }
            let member = members.next().expect("a row a constructor");
            self.members[member as usize].types = self.types.len() as u32;
            match row {
                Spelled::Spread(..) => unreachable!("left above"),
                Spelled::Written(at) => {
                    let constructor = &constructors[at as usize];
                    annot.open_warnings(&constructor.pcd_attributes, Messages::Say)?;
                    self.constructor_tag(annot.arena, constructor)?;
                    match constructor.pcd_res {
                        Some(result) => {
                            self.stated_constructor(annot, type_index, member, constructor, result)?
                        }
                        None => self.arguments(annot, member, constructor, true)?,
                    }
                    annot.close_warnings(&constructor.pcd_attributes);
                }
                Spelled::Given(from, _) => {
                    let tag = tags[(member - first) as usize].take();
                    let row = self.represented.last_mut().expect("the variant's row");
                    row.tags.push(tag);
                    self.give(annot, from, member);
                }
            }
        }
        Ok(())
    }

    /// The types of the constructor `from`, which a spread gives, are those of `member`
    /// too. 1 step a type.
    fn give(&mut self, annot: &mut Annot<'_>, from: u32, member: u32) {
        let row = self.members[from as usize];
        let (types, flags) = if row.flags & MEMBER_INLINE != 0 {
            let labels = self.published_labels(annot, from);
            let (types, first) = self.copied_fields(annot, from, labels);
            self.fields.push([member, first]);
            (types, MEMBER_FIELDS)
        } else {
            let first = self.types.len();
            for at in row.types() {
                #[cfg(test)]
                super::steps::tick();
                self.types.push(self.types[at]);
            }
            (first..self.types.len(), 0)
        };
        if let Some(stated) = row.stated() {
            self.types.push(self.types[stated]);
        }
        let row = &mut self.members[member as usize];
        row.types = types.start as u32;
        row.flags |= flags | (types.len() as u32) << MEMBER_ARGS_SHIFT;
    }

    /// The inline record of a constructor of another unit there: the unit and the first
    /// row of its `labels`. `None` for one of this unit. A binary search.
    pub(super) fn published_labels(&self, annot: &Annot<'_>, member: u32) -> Option<[u32; 2]> {
        let (unit, row) = self.published_constructor(annot, member)?;
        let pools = &annot.scopes.units[unit as usize].segment.signature;
        let arguments = pools.constructors[row as usize].arguments;
        match pools.constructor_arguments[arguments as usize] {
            super::segment::ConstructorArgumentsRow::Record(labels) => Some([unit, labels.start]),
            super::segment::ConstructorArgumentsRow::Tuple(_) => unreachable!("an inline record"),
        }
    }

    /// The unit of a constructor of a variant of another unit and its row of
    /// `constructors` there. A binary search.
    fn published_constructor(&self, annot: &Annot<'_>, member: u32) -> Option<(u32, u32)> {
        let (owner, position) = self.place_of(&annot.c.g, member);
        let run = self.known_members(owner);
        if run.row == NONE {
            return None;
        }
        let row = annot.st.foreign.rows[run.row as usize];
        let segment = &*annot.scopes.units[row.unit as usize].segment;
        let first = segment.type_declarations[row.declaration as usize].members;
        Some((row.unit, segment.members[(first + position) as usize].args))
    }

    /// Where the constructor `member`, which a spread gives, is written, and its tag at
    /// run time when it has one of its own (`cd_runtime_tag`). Two binary searches.
    pub(super) fn given(&self, annot: &Annot<'_>, member: u32) -> (LabelOrigin, Option<LiteralTag>) {
        if let Some((unit, row)) = self.published_constructor(annot, member) {
            let segment = &*annot.scopes.units[unit as usize].segment;
            let tag = segment.signature.constructors[row as usize].runtime_tag;
            let tag = (tag != NONE).then(|| segment.literal(tag));
            return (LabelOrigin::Published(unit, row), tag);
        }
        let (owner, position) = self.place_of(&annot.c.g, member);
        let owner = annot.st.foreign.own.declared(owner);
        let origin = match self.origin(owner, position) {
            LabelOrigin::Written(position) => LabelOrigin::Own(owner, position),
            other => other,
        };
        let represented = self.representation(owner);
        let tag = represented.and_then(|row| row.tags[position as usize].clone());
        (origin, tag)
    }

    /// What the declaration of the variant `owner` says of all its constructors, which
    /// a layout does not have when none has an argument. O(1) and two binary searches; of
    /// another unit one comparison an attribute.
    fn configuration(&self, annot: &Annot<'_>, owner: u32) -> Configuration {
        let run = self.known_members(owner);
        if run.row != NONE {
            let row = annot.st.foreign.rows[run.row as usize];
            let segment = &*annot.scopes.units[row.unit as usize].segment;
            return segment.configuration(row.declaration);
        }
        let owner = annot.st.foreign.own.declared(owner);
        let row = match self.row_of(owner).flags & STATED {
            0 => None,
            _ => self.representation(owner),
        };
        Configuration {
            unboxed: row
                .is_some_and(|row| row.layout.as_ref().is_some_and(|layout| layout.unboxed)),
            tag_name: row.and_then(|row| row.tag_name.clone()),
        }
    }

    /// The types of the arguments of `member` (`transl_constructor_arguments`,
    /// compiler/ml/typedecl.ml:239-283). Spreads alone, one of no record, are one
    /// argument, an object. 1 step an argument and its annotation's, or
    /// [`Decls::braces`].
    fn arguments(
        &mut self,
        annot: &mut Annot<'_>,
        member: u32,
        constructor: &ConstructorDeclaration,
        fixed: bool,
    ) -> Result<(), Stop> {
        let labels = match &constructor.pcd_args {
            ConstructorArguments::Pcstr_tuple(arguments) => {
                for &argument in arguments {
                    #[cfg(test)]
                    super::steps::tick();
                    let ty = self.annotated(annot.transl_simple_type(argument, fixed))?;
                    self.types.push(ty);
                }
                return Ok(());
            }
            ConstructorArguments::Pcstr_record(labels) => labels,
        };
        let (len, flags) = self.payload(annot, member, labels, fixed)?;
        let row = &mut self.members[member as usize];
        row.types = self.types.len() as u32 - len;
        row.flags |= flags;
        Ok(())
    }

    /// The types of an inline record, the last of [`Decls::types`]: how many, and the
    /// flags of its constructor, which has or gets the row `member`.
    /// [`Decls::braces`]. (R6e)
    pub(super) fn payload(
        &mut self,
        annot: &mut Annot<'_>,
        member: u32,
        labels: &[LabelDeclaration],
        fixed: bool,
    ) -> Result<(u32, u32), Stop> {
        Ok(match self.braces(annot, labels, fixed, None)? {
            Braces::Record { first, .. } => {
                let len = self.members.len() as u32 - first;
                self.fields.push([member, first]);
                (len, MEMBER_FIELDS | len << MEMBER_ARGS_SHIFT)
            }
            Braces::Object(ty) => {
                self.types.push(ty);
                (1, 1 << MEMBER_ARGS_SHIFT)
            }
        })
    }

    /// The inline record of the constructor `member` becomes a type, whose labels are
    /// the rows from `first` on and which is then the constructor's one argument
    /// (`constructor_args`, compiler/ml/datarepr.ml:64-97). Its parameters are the
    /// variables of its fields, in the order they were made. `target`: the same type of
    /// the declaration this one is an alias's spelling of.
    ///
    /// No name finds it: its labels are met through its type alone. Cost: 2 steps a
    /// field, 1 a parameter and [`Decls::variables_of`]. (R6e)
    pub(super) fn lift(
        &mut self,
        annot: &mut Annot<'_>,
        member: u32,
        first: u32,
        [private, unboxed]: [bool; 2],
        target: Option<u32>,
    ) {
        let row = self.members[member as usize];
        let (types, stated) = (row.types(), row.stated().map(|at| self.types[at]));
        debug_assert!(row.flags & MEMBER_FIELDS != 0);
        let c = &mut *annot.c;
        let params = self.variables_of(c, types.clone());
        let type_index = match target {
            Some(target) => super::foreign::alias_row(c, target),
            None => super::foreign::inline_row(c, params.len()),
        };
        let (plain, constrained) = shape_of_params(c, &params);
        if !plain {
            c.types.rows[type_index as usize].reserved &= !PLAIN_PARAMS;
            annot.st.declared.add(type_index, &params);
        }
        if let Some(bits) = constrained {
            c.types.set_constrained(type_index, bits);
        }
        annot.st.foreign.own.inlined(type_index);
        let own = own_type(&mut c.g, type_index, &params);
        for at in 0..types.len() {
            #[cfg(test)]
            super::steps::tick();
            let label = &mut self.members[first as usize + at];
            label.types = (types.start + at) as u32;
            label.result = own;
        }
        self.rows.resize(type_index as usize, NO_DECL);
        self.rows.push(DeclRow {
            kind: RECORD,
            flags: if private { PRIVATE } else { 0 },
            arity: params.len() as u16,
            params: self.params.len() as u32,
            manifest: Ty(NONE),
            members: first,
            member_len: types.len() as u32,
            name: row.name,
            loc: NONE,
        });
        if unboxed {
            self.represent(type_index, true);
        }
        self.params.extend_from_slice(&params);
        let owner = c.g.nodes[row.result.0 as usize].a;
        self.inlined.push([type_index, member, owner]);
        let types = self.types.len() as u32;
        self.types.push(own);
        self.types.extend(stated);
        let kept = row.flags & ((1 << MEMBER_ARGS_SHIFT) - 1) & !MEMBER_FIELDS;
        self.members[member as usize] = MemberRow {
            types,
            flags: kept | MEMBER_INLINE | 1 << MEMBER_ARGS_SHIFT,
            ..row
        };
    }

    /// `free_vars ~param:true` (compiler/ml/datarepr.ml:21-41) of the types `types` of
    /// [`Decls::types`]: a row that can grow is itself one, and not its variable. In the
    /// order of the nodes. 1 step a node and 1 a child.
    fn variables_of(&mut self, c: &mut Checker, types: std::ops::Range<usize>) -> Vec<Ty> {
        let met = self.marks(1);
        let mut waiting = self.types[types].to_vec();
        let mut found = Vec::new();
        while let Some(ty) = waiting.pop() {
            #[cfg(test)]
            super::steps::tick();
            let ty = c.g.repr(ty);
            if std::mem::replace(self.mark(c, ty), met) == met {
                continue;
            }
            let node = c.g.nodes[ty.0 as usize];
            if node.tag() == VAR || c.is_variant(node) && c.children_of_row(node, &mut waiting) {
                found.push(ty);
                continue;
            }
            if c.is_variant(node) {
                continue;
            }
            let mut at = 0;
            while let Some(child) = c.child(node, at) {
                waiting.push(child);
                at += 1;
            }
        }
        found.sort_unstable_by_key(|ty| ty.0);
        found
    }

    /// Whether a type is an inline record. O(1): the declaration of one alone has no
    /// place.
    pub fn is_inline(&self, type_index: u32) -> bool {
        let row = self.row_of(type_index);
        row.kind == RECORD && row.loc == NONE
    }

    /// The constructor the inline record `type_index` is the argument of, if it is one.
    /// A binary search.
    pub fn constructor_of(&self, type_index: u32) -> Option<u32> {
        self.inlined(type_index).map(|[_, member, _]| member)
    }

    /// The row of the inline record `type_index` in [`Decls::inlined`]. A binary search.
    pub(super) fn inlined(&self, type_index: u32) -> Option<[u32; 3]> {
        let rows = &self.inlined;
        let at = rows.binary_search_by_key(&type_index, |row| row[0]).ok()?;
        Some(rows[at])
    }

    /// The row of the exception `member` in [`Decls::aliased_exceptions`] when an alias
    /// leads to it. A binary search.
    pub(super) fn aliased_exception(&self, member: u32) -> Option<[u32; 3]> {
        let rows = &self.aliased_exceptions;
        let at = rows.binary_search_by_key(&member, |row| row[0]).ok()?;
        Some(rows[at])
    }

    /// The type that is the argument of `member`, which has [`MEMBER_INLINE`]. O(1).
    pub fn inline_type(&self, g: &Graph, member: u32) -> u32 {
        let row = self.members[member as usize];
        debug_assert!(row.flags & MEMBER_INLINE != 0);
        g.nodes[self.types[row.types().start].0 as usize].a
    }

    /// The labels from row `first` on are those of an exception, written `labels`: what
    /// a publication says of them is kept ([`Decls::kept_labels`]). 1 step a label.
    pub(super) fn keep_labels(&mut self, first: u32, labels: &[LabelDeclaration]) {
        for at in 0..self.members.len() as u32 - first {
            #[cfg(test)]
            super::steps::tick();
            let LabelOrigin::Written(written) = origin_of(&self.origins, first + at, at) else {
                continue;
            };
            let label = &labels[written as usize];
            let kept = LabelOrigin::Kept(self.kept_labels.len() as u32);
            self.kept_labels
                .push((label.pld_attributes.clone(), label.pld_loc.0));
            match self
                .origins
                .binary_search_by_key(&(first + at), |row| row.0)
            {
                Ok(row) => self.origins[row].1 = kept,
                Err(end) => self.origins.insert(end, (first + at, kept)),
            }
        }
    }

    /// The fields of the inline record of `member` once more, for a rebound exception and
    /// for the variant it is spread in, whose record is a type of its own
    /// (compiler/ml/typedecl.ml:1755-1770, 570-600): the range of their types and the first
    /// of their labels. `published`: the unit it is declared in, another one, and the
    /// first row of its `labels` there. 1 step a field.
    pub(super) fn copied_fields(
        &mut self,
        annot: &mut Annot<'_>,
        member: u32,
        published: Option<[u32; 2]>,
    ) -> (std::ops::Range<usize>, u32) {
        let (types, _) = self.declared_types(&annot.c.g, member);
        let record = self.rows[self.inline_type(&annot.c.g, member) as usize];
        let Scopes { names, units, .. } = &mut *annot.scopes;
        let (first, first_type) = (self.members.len() as u32, self.types.len());
        for at in 0..types.len() {
            #[cfg(test)]
            super::steps::tick();
            let from = record.members + at as u32;
            let mut label = self.members[from as usize];
            let (origin, runtime) = match published {
                Some([unit, first]) => {
                    let segment = &*units[unit as usize].segment;
                    let row = first + at as u32;
                    let runtime = match segment.signature.labels[row as usize].runtime_name {
                        NONE => None,
                        text => Some(names.intern(segment.text(text))),
                    };
                    (LabelOrigin::Published(unit, row), runtime)
                }
                None => {
                    let renamed = label.flags & MEMBER_RENAMED != 0;
                    let origin = match origin_of(&self.origins, from, at as u32) {
                        LabelOrigin::Written(at) => LabelOrigin::Inline(member, at),
                        other => other,
                    };
                    (origin, renamed.then(|| self.runtime_name(from)))
                }
            };
            let to = self.members.len() as u32;
            self.origins.push((to, origin));
            if let Some(runtime) = runtime {
                label.flags |= MEMBER_RENAMED;
                self.renamed.push((to, runtime));
            }
            self.members.push(label);
            self.types.push(self.types[types.start + at]);
        }
        (first_type..self.types.len(), first)
    }

    /// The types the constructor `member` was declared with: those of the fields of
    /// an inline record. Their range in [`Decls::types`], and whether they are fields.
    /// O(1).
    pub fn declared_types(&self, g: &Graph, member: u32) -> (std::ops::Range<usize>, bool) {
        let row = self.members[member as usize];
        if row.flags & MEMBER_INLINE == 0 {
            return (row.types(), row.flags & MEMBER_FIELDS != 0);
        }
        let record = self.rows[self.inline_type(g, member) as usize];
        let first = match record.member_len {
            0 => 0,
            _ => self.members[record.members as usize].types as usize,
        };
        (first..first + record.member_len as usize, true)
    }

    /// Where the field at `position` of the inline record of `member` is written, while
    /// its group is checked. The cost of [`Decls::is_mutable_field`]. (R6e)
    pub(super) fn field_origin(&self, member: u32, position: u32) -> LabelOrigin {
        let row = self.fields.binary_search_by_key(&member, |row| row[0]);
        let first = self.fields[row.expect("a row for each flag")][1];
        origin_of(&self.origins, first + position, position)
    }

    /// Whether the type at `at` of the arguments of `member` is that of a mutable field,
    /// while its group is checked. O(1), and of an inline record a binary search of those
    /// of the group.
    pub(super) fn is_mutable_field(&self, member: u32, at: usize) -> bool {
        if self.members[member as usize].flags & MEMBER_FIELDS == 0 {
            return false;
        }
        let row = self.fields.binary_search_by_key(&member, |row| row[0]);
        let first = self.fields[row.expect("a row for each flag")][1] as usize;
        self.members[first + at].flags & MEMBER_MUTABLE != 0
    }

    /// The arguments of a constructor and the result it states
    /// (`make_constructor`, compiler/ml/typedecl.ml:312-333): one set of type
    /// variables of its own for both, whatever the declaration has of these names.
    /// `Constraint_failed` for a result that is another type, as it is written:
    /// no abbreviation is expanded.
    ///
    /// Cost: 1 step an argument, its annotation's, the result's, and
    /// `TypeVars::narrow` and `TypeVars::widen`. (R6c)
    fn stated_constructor(
        &mut self,
        annot: &mut Annot<'_>,
        type_index: u32,
        member: u32,
        constructor: &ConstructorDeclaration,
        result: CoreTypeIdx,
    ) -> Result<(), Stop> {
        let global_level = annot.st.vars.global_level;
        let aside = annot.st.vars.narrow();
        annot.st.vars.reset(annot.c.g.level);
        self.arguments(annot, member, constructor, false)?;
        let ty = self.annotated(annot.transl_simple_type(result, false))?;
        let head = annot.c.g.repr(ty);
        let node = annot.c.g.nodes[head.0 as usize];
        if node.tag() != CONSTR || node.a != type_index {
            let row = self.rows[type_index as usize];
            let params = row.params as usize..row.params as usize + usize::from(row.arity);
            let own = own_type(&mut annot.c.g, type_index, &self.params[params]);
            let loc = annot.arena.get_core_type(result).ptyp_loc.0;
            return Err(self.refuse(DeclErrorKind::ConstraintFailed, loc, ty, own));
        }
        self.types.push(ty);
        annot.st.vars.widen(global_level, aside);
        Ok(())
    }

    /// The members of declaration `type_index`, of kind `kind`, start here:
    /// its row, and a new generation of [`Decls::member_marks`]. O(1). (R5a-4)
    fn start_members(&mut self, type_index: u32, kind: u8) {
        let row = &mut self.rows[type_index as usize];
        row.kind = kind;
        row.members = self.members.len() as u32;
        self.new_member_names();
    }

    /// No name is marked in [`Decls::member_marks`]. O(1) amortized.
    fn new_member_names(&mut self) {
        self.member_generation = match self.member_generation.checked_add(1) {
            Some(generation) => generation,
            None => {
                self.member_marks.clear();
                1
            }
        };
    }

    /// Whether a member of the declaration before this one has the name. O(1); the
    /// table grows to every name.
    fn is_marked(&mut self, annot: &Annot<'_>, name: Name) -> bool {
        let at = name.0 as usize;
        if at >= self.member_marks.len() {
            self.member_marks
                .resize(annot.scopes.names.len() as usize, 0);
        }
        self.member_marks[at] == self.member_generation
    }

    /// The name of the unit's label `member` at run time
    /// (`Record_runtime.declaration_name`). O(1), and of a renamed one a binary
    /// search of those.
    pub fn runtime_name(&self, member: u32) -> Name {
        let row = self.members[member as usize];
        if row.flags & MEMBER_RENAMED == 0 {
            return row.name;
        }
        let at = self
            .renamed
            .binary_search_by_key(&member, |row| row.0)
            .expect("a row for each flag");
        self.renamed[at].1
    }

    /// One member more of the declaration of the last
    /// [`Decls::start_members`]; `Stop::Error` when it has one of that name
    /// (`Duplicate_label`, `Duplicate_constructor`). 1 step: one
    /// `StrNames::name`, one mark. (R5a-4)
    fn member(
        &mut self,
        annot: &mut Annot<'_>,
        name: StrIdx,
        types: u32,
        flags: u32,
    ) -> Result<(), Stop> {
        #[cfg(test)]
        super::steps::tick();
        let name = annot
            .st
            .strs
            .name(annot.arena, &mut annot.scopes.names, name);
        if self.is_marked(annot, name) {
            return Err(Stop::Error);
        }
        self.member_marks[name.0 as usize] = self.member_generation;
        self.members.push(MemberRow {
            name,
            result: Ty(NONE),
            types,
            flags,
        });
        Ok(())
    }

    /// Step 7: `check_duplicates` of the group (compiler/ml/typedecl.ml:
    /// 1441-1470, called at 1577). A member whose name a member of the same
    /// kind of an earlier declaration has is warning 30, at the SECOND
    /// member and against the FIRST declaration that has the name, however
    /// many had it since: a [`DeclWarning`] row, after every warning the
    /// translation of the group raised. No declaration has a name twice
    /// ([`Decls::member`]). `group` is read for the location only.
    ///
    /// Cost: 2 steps a member: one to look and write, one to empty the
    /// table, by the group's own members. (R5a-4, R5a-5)
    pub fn duplicates(&mut self, scopes: &mut Scopes, group: &[TypeDeclaration]) {
        for (index, declaration) in group.iter().enumerate() {
            let type_index = self.group + index as u32;
            if !self.expansions.is_empty() && self.spelled(index as u32).is_some() {
                self.duplicates_of_spread(scopes, index as u32, declaration);
                continue;
            }
            let row = self.rows[type_index as usize];
            let members = row.members as usize..(row.members + row.member_len) as usize;
            let table = match row.kind {
                RECORD => &mut self.first_label,
                _ => &mut self.first_constructor,
            };
            for (at, member) in self.members[members].iter().enumerate() {
                #[cfg(test)]
                super::steps::tick();
                // The labels as they are written (1457-1469): a spread one is in no
                // record of the group.
                let row = row.members + at as u32;
                let LabelOrigin::Written(at) = origin_of(&self.origins, row, at as u32) else {
                    continue;
                };
                let name = member.name.0 as usize;
                if name >= table.len() {
                    table.resize(scopes.names.len() as usize, NONE);
                }
                let first = table[name];
                if first == NONE {
                    table[name] = type_index;
                    continue;
                }
                let (loc, second) = match &declaration.ptype_kind {
                    TypeKind::Ptype_record(labels) => {
                        (labels[at as usize].pld_loc, type_index | LABEL_WARNING)
                    }
                    TypeKind::Ptype_variant(constructors) => {
                        (constructors[at as usize].pcd_loc, type_index)
                    }
                    TypeKind::Ptype_abstract | TypeKind::Ptype_open => continue,
                };
                let warning = self.warnings.len() as u32;
                scopes.warn(WarningKind::DuplicateMember, loc.0, warning, 0);
                self.warnings.push(DeclWarning {
                    name: member.name,
                    first,
                    second,
                    origin: LabelOrigin::Written(at),
                });
            }
        }
        for type_index in self.group..self.group + self.group_len {
            let row = self.rows[type_index as usize];
            let members = row.members as usize..(row.members + row.member_len) as usize;
            let table = match row.kind {
                RECORD => &mut self.first_label,
                _ => &mut self.first_constructor,
            };
            for member in &self.members[members] {
                #[cfg(test)]
                super::steps::tick();
                // A label of a spread was not entered.
                if let Some(first) = table.get_mut(member.name.0 as usize) {
                    *first = NONE;
                }
            }
        }
        for (_, spelled) in &self.expansions {
            for row in spelled {
                if let Spelled::Spread(_, name) = row {
                    self.first_constructor[name.0 as usize] = NONE;
                }
            }
        }
    }

    /// [`Decls::duplicates`] of the variant at `at` of the group, which has a spread: the
    /// spread has a name there too (compiler/ml/variant_type_spread.ml:61), and a
    /// constructor it gives has the place of its own declaration. 1 step a constructor.
    fn duplicates_of_spread(
        &mut self,
        scopes: &mut Scopes,
        at: u32,
        declaration: &TypeDeclaration,
    ) {
        let TypeKind::Ptype_variant(constructors) = &declaration.ptype_kind else {
            unreachable!("a variant");
        };
        let type_index = self.group + at;
        let mut members = self.rows[type_index as usize].members..;
        for at in 0..self.spelled(at).expect("asked").len() {
            #[cfg(test)]
            super::steps::tick();
            let row = self.spelled(type_index - self.group).expect("asked")[at];
            let (place, name, origin) = match row {
                Spelled::Spread(place, name) => (place, name, LabelOrigin::Written(place)),
                Spelled::Written(place) | Spelled::Given(_, place) => {
                    let member = members.next().expect("a row a constructor");
                    let name = self.members[member as usize].name;
                    (place, name, origin_of(&self.origins, member, NONE))
                }
            };
            if name.0 as usize >= self.first_constructor.len() {
                self.first_constructor
                    .resize(scopes.names.len() as usize, NONE);
            }
            let first = self.first_constructor[name.0 as usize];
            if first == NONE {
                self.first_constructor[name.0 as usize] = type_index;
                continue;
            }
            let warning = self.warnings.len() as u32;
            let loc = constructors[place as usize].pcd_loc.0;
            scopes.warn(WarningKind::DuplicateMember, loc, warning, 0);
            self.warnings.push(DeclWarning {
                name,
                first,
                second: type_index,
                origin,
            });
        }
    }

    /// `Ctype.cyclic_abbrev env id ty` (compiler/ml/ctype.ml:4259-4274),
    /// called at the end of `transl_declaration` for a declaration with
    /// a manifest (compiler/ml/typedecl.ml:773-778; true is
    /// `Recursive_abbrev` at `ptype_loc`): from `manifest`, while the
    /// node is a constructor: true when its type index is `type_index`
    /// or the node is on the path so far (`List.memq ty seen`, 4267);
    /// else go on with `Checker::expand_once` in `ExpandMode::Opt`
    /// (`expand_abbrev_opt`): no expansion is false, a clash is true. A
    /// node that is not a constructor is false: the variable of a stub, so
    /// a cycle through another member of the group is not seen here but by
    /// `check_well_founded` (R5a-6). The path is a mark by
    /// node ([`Decls::mark`]):
    /// the chain never branches, so the nodes on the path are the nodes
    /// marked. It is not `Checker::marks`, which `Checker::lower` holds
    /// during an expansion. 1 step a link of the chain, plus the
    /// expansions. (R5a-3)
    pub fn cyclic_abbrev(&mut self, c: &mut Checker, type_index: u32, manifest: Ty) -> bool {
        let met = self.marks(1);
        let mut ty = c.g.repr(manifest);
        loop {
            #[cfg(test)]
            super::steps::tick();
            let node = c.g.nodes[ty.0 as usize];
            if node.tag() != CONSTR {
                return false;
            }
            if node.a == type_index {
                return true;
            }
            if std::mem::replace(self.mark(c, ty), met) == met {
                return true;
            }
            match c.expand_once(ty, ExpandMode::Opt) {
                Ok(Ty(NONE)) => return false,
                Ok(next) => ty = c.g.repr(next),
                Err(_clash) => return true,
            }
        }
    }

    /// Steps 9 and 10 for a recursive group: `newenv` holds the
    /// declarations before they are generalized (compiler/ml/typedecl.ml:
    /// 1582-1586), then `update_type` of each stub in it (105-119, called
    /// at 1588-1593).
    ///
    /// First the row of every declaration with a manifest gets the
    /// declaration's own parameters and manifest in place of the stub's,
    /// as NODES: none is generic yet, so an instance of them
    /// (`instance_parameterized_type`) is themselves, and an expansion
    /// unifies the declaration's parameters with the arguments
    /// (CHECKER_REWRITE 10.13, decision 23). The memos are forgotten: they
    /// hold expansions of stubs (`check_abbrev_env`, compiler/ml/ctype.ml:
    /// 1165-1170).
    ///
    /// Then per stub one constructor node of the type over new variables
    /// (`Ctype.newconstr path params`, 111-118), unified with the stub's
    /// variable. A variable nothing touched is bound and that is all. One
    /// that an alias bound inside the group (`(b as 'x, int as 'x)`) makes
    /// the unification compare that type with the declaration, which can
    /// refuse the group (`Stop::Error`: `Type_clash`, at `ptype_loc`; not
    /// dead, whatever the comment at 112-117 says) or bind a parameter.
    ///
    /// Cost: 2 steps a declaration, 1 a parameter, and the unifications.
    /// (R5a-3)
    pub fn close_stubs(&mut self, c: &mut Checker) -> Result<(), Stop> {
        for at in self.group..self.group + self.group_len {
            #[cfg(test)]
            super::steps::tick();
            let row = self.rows[at as usize];
            let manifest = c.types.info(at).manifest;
            // Also a record that is an object: its stub has none until `newenv`.
            if row.manifest.0 == NONE || manifest == NONE {
                continue;
            }
            let roots = c.types.manifests[manifest as usize].params as usize;
            let (first, arity) = (row.params as usize, usize::from(row.arity));
            c.types.roots[roots..roots + arity].copy_from_slice(&self.params[first..first + arity]);
            c.types.manifests[manifest as usize] = Manifest {
                template: held(row.manifest),
                params: roots as u32,
                body: row.manifest,
            };
        }
        c.cleanup_abbrev();
        for at in 0..self.group_len {
            #[cfg(test)]
            super::steps::tick();
            let stub = self.stubs[at as usize];
            if stub.0 == NONE {
                continue;
            }
            let type_index = self.group + at;
            let first = c.g.nodes.len() as u32;
            let arity = u32::from(self.rows[type_index as usize].arity);
            for _ in 0..arity {
                #[cfg(test)]
                super::steps::tick();
                variable(&mut c.g);
            }
            let b = c.g.lists.len() as u32;
            c.g.lists.push(Ty(NONE));
            c.g.lists.extend((first..first + arity).map(Ty));
            let level = c.g.level;
            let fresh = c.g.push(Node {
                head: CONSTR | arity << 8,
                level,
                a: type_index,
                b,
            });
            c.unify(fresh, stub).map_err(|_clash| Stop::Error)?;
        }
        Ok(())
    }

    /// Step 11 after `end_def`: `generalize_decl` of each declaration
    /// (compiler/ml/typedecl.ml:794-799, 1595-1596), then the final
    /// `TypeInfo` rows with their templates and [`Decls::mark_group`].
    /// `expand::PLAIN_PARAMS` stays on the row of a declaration whose
    /// parameters, after `repr`, are variables no two of which are one
    /// node (one pass over the parameters with a mark by node; all of
    /// them, with no limit of 32). A declaration without it gets its
    /// parameter nodes in `AnnotState::declared`, and when a parameter is no variable,
    /// whatever its position, a row of `TypeTable::constrained_bits`. An alias can make one without a `constraint` (`type
    /// t<'a> = int as 'a`), and so can step 10. The memos are forgotten
    /// with the rows they were made from.
    ///
    /// The members of a declaration are generalized after its parameters
    /// and before its manifest. Nothing is captured of them: their own nodes
    /// are their schemes, and what two fields share, or a field and a
    /// parameter, is one node. They get their [`MemberRow::result`] here.
    ///
    /// Cost: 2 steps a declaration, 1 a node generalized, 1 a parameter,
    /// 1 a member and 1 a member's type; of a manifest, 1 a node and 1 a
    /// slot captured. (R5a-3, R5a-4)
    pub fn install(&mut self, c: &mut Checker, st: &mut AnnotState) {
        c.cleanup_abbrev();
        let group = self.group..self.group + self.group_len;
        for type_index in group.clone() {
            #[cfg(test)]
            super::steps::tick();
            let row = self.rows[type_index as usize];
            for at in row.params..row.params + u32::from(row.arity) {
                c.generalize(self.params[at as usize]);
            }
            for &ty in &self.types[self.types_of(row)] {
                #[cfg(test)]
                super::steps::tick();
                c.generalize(ty);
            }
            if row.manifest.0 != NONE {
                c.generalize(row.manifest);
            }
        }
        for type_index in group {
            #[cfg(test)]
            super::steps::tick();
            let row = &mut self.rows[type_index as usize];
            row.flags &= !STUB;
            let row = *row;
            let params = row.params as usize..row.params as usize + usize::from(row.arity);
            let (plain, constrained) = shape_of_params(c, &self.params[params.clone()]);
            if !plain {
                c.types.rows[type_index as usize].reserved &= !PLAIN_PARAMS;
                st.declared.add(type_index, &self.params[params.clone()]);
            }
            if let Some(bits) = constrained {
                c.types.set_constrained(type_index, bits);
            }
            if row.kind != ABSTRACT {
                c.types.rows[type_index as usize].flags |= DATATYPE;
            }
            if row.member_len != 0 {
                let result = own_type(&mut c.g, type_index, &self.params[params.clone()]);
                let members = row.members as usize..(row.members + row.member_len) as usize;
                for member in &mut self.members[members] {
                    #[cfg(test)]
                    super::steps::tick();
                    member.result = match member.stated() {
                        Some(at) => c.g.repr(self.types[at]),
                        None => result,
                    };
                }
            }
            if row.manifest.0 != NONE {
                let slot = c.types.info(type_index).manifest;
                let slot = capture_manifest(c, &self.params[params], row.manifest, slot);
                let info = &mut c.types.rows[type_index as usize];
                info.manifest = slot;
                info.flags =
                    info.flags & !(ABBREV | expand::PRIVATE) | expansion_flag(row.kind, row.flags);
            }
        }
        self.mark_group(c);
        c.types.open_group = false;
    }

    /// O(1): the range of the types of every member of a declaration in
    /// [`Decls::types`], stated results too: they are translated one after the
    /// other. The labels of another unit's record, filled when a constructor spreads
    /// it, can stand between; they are generic, and no use of this range minds them.
    pub(super) fn types_of(&self, row: DeclRow) -> std::ops::Range<usize> {
        if row.member_len == 0 {
            return 0..0;
        }
        let first = self.members[row.members as usize];
        let last = self.members[(row.members + row.member_len) as usize - 1];
        first.types as usize..last.end()
    }

    /// `expand::INHERITS` and `expand::OPEN_ROW` on the rows of the
    /// group: `TypeTable::mark_rows` over the graph's own template pool.
    /// O(nodes of the group's manifests), 1 step a node. (R5a-3)
    pub fn mark_group(&mut self, c: &mut Checker) {
        let group = self.group as usize..(self.group + self.group_len) as usize;
        c.types.mark_rows(
            group,
            &c.g.template_nodes,
            &c.g.template_lists,
            &c.g.template_pools,
            &c.extras.descriptors,
        );
    }
}

/// `is_fixed_type` (compiler/ml/typedecl.ml:122-136): a private abbreviation
/// whose row is open as it is written. O(aliases around it).
pub fn is_fixed(arena: &ParseArena, declaration: &TypeDeclaration) -> bool {
    declaration.ptype_private == PrivateFlag::Private
        && declaration.ptype_kind == TypeKind::Ptype_abstract
        && declaration
            .ptype_manifest
            .is_some_and(|root| has_row_variable(arena, root))
}

/// `has_row_var` of `is_fixed_type` (compiler/ml/typedecl.ml:123-131):
/// below its aliases the type is an open object, an open variant, or a
/// variant with a lower bound. O(aliases), a loop.
fn has_row_variable(arena: &ParseArena, mut root: CoreTypeIdx) -> bool {
    loop {
        match &arena.get_core_type(root).ptyp_desc {
            CoreTypeDesc::Ptyp_alias(alias) => root = alias.0,
            CoreTypeDesc::Ptyp_object(object) => return object.1 == ClosedFlag::Open,
            CoreTypeDesc::Ptyp_variant(variant) => {
                return variant.1 == ClosedFlag::Open || variant.2.is_some();
            }
            _ => return false,
        }
    }
}

/// O(1): a variable without a name at the current level (`newvar ()`),
/// whose serial is its index.
pub(super) fn variable(g: &mut Graph) -> Ty {
    let (level, serial) = (g.level, g.nodes.len() as u32);
    g.push(Node {
        head: VAR,
        level,
        a: NONE,
        b: serial,
    })
}

/// A generic variable without a name (`newgenvar ()`). O(1).
fn generic_variable(g: &mut Graph) -> Ty {
    let serial = g.nodes.len() as u32;
    g.push(Node {
        head: VAR,
        level: GENERIC,
        a: NONE,
        b: serial,
    })
}

/// The generic node of a declaration's type over its own parameters. O(1)
/// plus the copy of the list. (R5a-4)
pub(super) fn own_type(g: &mut Graph, type_index: u32, params: &[Ty]) -> Ty {
    let b = g.lists.len() as u32;
    g.lists.push(Ty(NONE));
    g.lists.extend_from_slice(params);
    g.push(Node {
        head: CONSTR | (params.len() as u32) << 8,
        level: GENERIC,
        a: type_index,
        b,
    })
}

/// The first constructor of a group that states its result (`enter_type`,
/// compiler/ml/typedecl.ml:67-77). O(constructors): asked when a group is refused.
#[cold]
fn first_stated(group: &[TypeDeclaration]) -> Option<u32> {
    group
        .iter()
        .find_map(|declaration| match &declaration.ptype_kind {
            TypeKind::Ptype_variant(constructors) => constructors
                .iter()
                .find(|constructor| constructor.pcd_res.is_some())
                .map(|constructor| constructor.pcd_loc.0),
            _ => None,
        })
}

/// O(1), no allocation beyond the pool: a generic node of the tuple whose
/// components are the list slots from `b` to the end of the pool: the root
/// a manifest's template is captured from.
pub(super) fn tuple_from(g: &mut Graph, b: u32) -> Ty {
    let arity = g.lists.len() as u32 - b;
    g.push(Node {
        head: TUPLE | arity << 8,
        level: GENERIC,
        a: 0,
        b,
    })
}

/// `Tpoly (t, []) -> t` (compiler/ml/typedecl.ml:217-219): the type of a
/// field below a binder none of whose variables it holds. O(1): two loads,
/// and for a polymorphic type its descriptor. (R5a-4)
fn without_empty_binder(c: &mut Checker, ty: Ty) -> Ty {
    let found = c.g.repr(ty);
    let node = c.g.nodes[found.0 as usize];
    let empty = node.head & EXTENDED != 0
        && node.arity() == 1
        && c.extras.descriptors[node.a as usize] == ExtraDescriptor::Poly;
    if empty {
        c.g.lists[node.b as usize]
    } else {
        ty
    }
}

/// `name = string_of_int position` (compiler/ml/record_runtime.ml:29-34).
/// O(digits), no allocation.
fn is_position(name: &str, position: usize) -> bool {
    let canonical = name == "0" || !name.starts_with('0');
    canonical && name.bytes().all(|byte| byte.is_ascii_digit()) && name.parse() == Ok(position)
}

/// [`Decls::origin`] of the row `member` of `Decls::members`.
fn origin_of(origins: &[(u32, LabelOrigin)], member: u32, position: u32) -> LabelOrigin {
    match origins.binary_search_by_key(&member, |row| row.0) {
        Ok(at) => origins[at].1,
        Err(_) => LabelOrigin::Written(position),
    }
}

/// O(1): whether the "label" is `...t`.
fn is_spread(arena: &ParseArena, label: &LabelDeclaration) -> bool {
    arena.get_string(label.pld_name.txt) == "..."
}

/// O(1): the template that holds `ty`, a node that is not generic, and no
/// node of its own (`Graph::instance` of it is `ty`).
fn held(ty: Ty) -> Template {
    Template {
        nodes: ty.0,
        node_len: 0,
        pools: 0,
        list_len: 0,
    }
}

/// The manifest row of a stub of `arity` parameters whose body is `body`
/// (`enter_type`, compiler/ml/typedecl.ml:84-92): the parameters are
/// distinct generic variables, the body is the node itself, named without
/// `Graph::instance`'s relative bit, so the arm of the expansion that reads
/// every manifest (`Checker::subst`) reads this one. O(1) for no
/// parameter; else 2 steps a parameter, in the capture of their tuple.
fn stub_manifest(c: &mut Checker, arity: u16, body: Ty) -> u32 {
    let params = c.types.roots.len() as u32;
    let mut template = held(body);
    if arity != 0 {
        let first = c.g.nodes.len() as u32;
        let b = c.g.lists.len() as u32;
        for _ in 0..arity {
            let param = generic_variable(&mut c.g);
            c.g.lists.push(param);
        }
        let root = tuple_from(&mut c.g, b);
        template = c.g.capture(root);
        for param in first..first + u32::from(arity) {
            c.types.roots.push(Ty(c.g.forward[param as usize].target));
        }
    }
    c.types.manifests.push(Manifest {
        template,
        params,
        body,
    });
    c.types.manifests.len() as u32 - 1
}

/// The template of the tuple of `types`, all generic, as a new manifest row
/// without parameters. The cost of [`capture_manifest`]. (R5a-8)
pub(super) fn capture_types(c: &mut Checker, types: &[Ty]) -> u32 {
    let b = c.g.lists.len() as u32;
    c.g.lists.extend_from_slice(types);
    let body = tuple_from(&mut c.g, b);
    capture_manifest(c, &[], body, NONE)
}

/// The final manifest row of a declaration: the template of the tuple
/// `(params.., body)`, all generic, captured once, with the references of
/// the parameters and of the body in it. Written in row `slot` of
/// `TypeTable::manifests` with that row's roots (a stub's, whose arity is
/// the same), or in a new row when `slot` is `NONE`; answers the row. Cost:
/// `Graph::capture` of the tuple, 1 step a node and 1 a slot. (R5a-3)
pub(super) fn capture_manifest(c: &mut Checker, params: &[Ty], body: Ty, slot: u32) -> u32 {
    let b = c.g.lists.len() as u32;
    c.g.lists.extend_from_slice(params);
    c.g.lists.push(body);
    let root = tuple_from(&mut c.g, b);
    let template = c.g.capture(root);
    let slot = if slot == NONE {
        let params = c.types.roots.len() as u32;
        c.types.roots.resize(
            params as usize + (c.g.lists.len() - b as usize - 1),
            Ty(NONE),
        );
        c.types.manifests.push(Manifest {
            template,
            params,
            body,
        });
        c.types.manifests.len() as u32 - 1
    } else {
        slot
    };
    let roots = c.types.manifests[slot as usize].params;
    for (at, &param) in params.iter().enumerate() {
        let param = c.g.repr(param);
        c.types.roots[roots as usize + at] = Ty(c.g.forward[param.0 as usize].target);
    }
    let body = c.g.repr(body);
    c.types.manifests[slot as usize] = Manifest {
        template,
        params: roots,
        body: Ty(c.g.forward[body.0 as usize].target),
    };
    slot
}

/// What the parameters of a generalized declaration are: whether they are
/// pairwise distinct variables, and, when one of them is no variable, their
/// row of `TypeTable::constrained_bits`: a bit for each of the first 32
/// that is none (a parameter past the 32nd reads as constrained in a type
/// that has a row, so the row is made for it too). 1 step a parameter: a mark by node (`Checker::marks`, which
/// no walk holds here) finds a node met twice. (R5a-3)
pub(super) fn shape_of_params(c: &mut Checker, params: &[Ty]) -> (bool, Option<u32>) {
    let generation = c.fresh_marks();
    let (mut plain, mut constrained) = (true, None);
    for (at, &param) in params.iter().enumerate() {
        #[cfg(test)]
        super::steps::tick();
        let param = c.g.repr(param);
        let variable = c.g.nodes[param.0 as usize].tag() == VAR;
        if !variable {
            *constrained.get_or_insert(0) |= 1u32.checked_shl(at as u32).unwrap_or(0);
        }
        plain &= variable && c.marks[param.0 as usize] != generation;
        c.marks[param.0 as usize] = generation;
    }
    (plain, constrained)
}

/// The components of a path (`Longident.flatten`). A path of a type has no application.
/// O(components).
fn spell<'a>(arena: &'a ParseArena, mut lid: &'a Longident, out: &mut Vec<&'a str>) {
    loop {
        match lid {
            Longident::Lident(name) => {
                out.push(arena.get_string(*name));
                break;
            }
            Longident::Ldot(prefix, name) => {
                out.push(arena.get_string(*name));
                lid = prefix;
            }
            Longident::Lapply(..) => unreachable!("the type was found"),
        }
    }
    out.reverse();
}

/// Bind a declaration in the current scope and ask for its unused warning
/// (`Env.add_type ~check:true`, compiler/ml/typedecl.ml:101, 1584;
/// `check_usage`, compiler/ml/env.ml:1774-1788): not for a ghost location,
/// and not for a name that starts with `_` or `#`. Whether warning 34 is on
/// is the reporter's to ask (R5c). O(1), 1 step.
pub(super) fn bind_declaration(arena: &ParseArena, scopes: &mut Scopes, binder: Binder) {
    scopes.bind(binder);
    let at = binder.0 as usize;
    let name = scopes.names.text(Key(scopes.binders.key[at]).name());
    let warns = !matches!(name.as_bytes().first(), None | Some(b'_' | b'#'));
    if warns && !arena.loc_ghost(crate::parse_arena::LocIdx(scopes.binders.loc[at])) {
        scopes.arm(binder);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::variance::Variance;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<DeclRow>(), 28);
        assert_eq!(std::mem::size_of::<MemberRow>(), 16);
        assert_eq!(std::mem::size_of::<DeclWarning>(), 24);
        assert_eq!(std::mem::size_of::<DeclError>(), 20);
    }

    /// The variances of [`PREDEFINED`] are those of `types/variance.rs`.
    #[test]
    fn variances() {
        assert_eq!(FULL, Variance::full().bits());
        assert_eq!(COVARIANT, Variance::covariant().bits());
        assert_eq!(CONTRAVARIANT, Variance::contravariant().bits());
        assert_eq!(
            INJECTIVE,
            Variance::single(crate::types::variance::VarianceFlag::Inj).bits()
        );
    }

    /// The names of [`PREDEFINED`] are distinct: a type index names one
    /// type.
    #[test]
    fn predefined_names_are_distinct() {
        for (at, row) in PREDEFINED.iter().enumerate() {
            assert!(PREDEFINED[..at].iter().all(|other| other.name != row.name));
        }
    }
}
