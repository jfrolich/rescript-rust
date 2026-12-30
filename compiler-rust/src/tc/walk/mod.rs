//! The walk of the new checker over a unit's parse tree: the annotations
//! ([`typetexp`], CHECKER_REWRITE.md, "R5a as designed") and the expressions
//! (10.22).
//!
//! An expression is entered once and left once. A construct with children
//! pushes a [`Frame`], asks for a child ([`Walker::child`], then
//! [`Flow::Child`]) and is resumed with the child's answer. No function of the
//! walk calls itself: how deep a program nests costs frames and no stack.
//!
//! A construct is two functions in the file of its family, `enter_x` and,
//! when it has children, `resume_x`. The dispatch here has an arm for every
//! kind of node; one that no slice has built declines with its family's reason.

use super::decl::Decls;
use super::declared::Places;
use super::derived::DerivedRows;
use super::exhaust::check::{Exhaust, Found};
use super::exhaust::{Case, DelayedMatch};
use super::graph::{ARROW, CONSTR, GENERIC, NONE, Ty};
use super::module::JsNames;
use super::name_table::Name;
use super::pattern::{Pats, is_var};
use super::possible::Possible;
use super::relate::Coercion;
use super::same_declaration::Declarations;
use super::scope::{Binder, TableId};
use super::template::Template;
use super::unify::GADT_MEMBER;
use super::unit::{Group, Item, Items};
use super::{Declined, Stop};
use crate::binary_ast::ppx::PpxWarning;
use crate::intern::StrIdx;
use crate::parse_arena::{ExprIdx, PatIdx};
use crate::parser::ast::{ExpressionDesc, RecFlag};
use crate::parser::parsetree_viewer::{boolean_match_arms, single_record_binding};
use apply::Matching;
use attributes::marked_expansive;
use record::{FirstAttempt, Repeats};
use rows::{ExprRow, Rows};
use structure::OpenStructure;
use typetexp::{Annot, Refusal};

mod apply;
mod asynchronous;
pub mod attributes;
mod bind;
mod cases;
mod coerce;
mod construct;
mod exception;
mod expr;
mod loops;
mod object;
mod operators;
pub(in crate::tc) mod raw;
mod record;
pub mod recursive;
pub mod rows;
pub mod rowtype;
pub mod rules;
mod small;
pub mod structure;
pub mod typetexp;
pub mod value;
mod variant;

/// [`Walk::flags`]: `recarg = Allowed`: an inline record may stand here.
pub const RECORD_ALLOWED: u32 = 1;
/// [`Walk::flags`]: `recarg = Required`: an inline record must.
pub const RECORD_REQUIRED: u32 = 2;
/// [`Walk::flags`]: the node is called (`deprecated_context =
/// FunctionCall`).
pub const CALLEE: u32 = 4;
/// [`Walk::flags`]: `match_context = Function`: a match that stands for a
/// parameter.
pub const FUNCTION_MATCH: u32 = 8;
/// [`Walk::flags`]: a loop is around the node, inside the innermost function
/// (`loop_depth`, compiler/ml/typecore.ml:179-202, is not 0).
pub const IN_LOOP: u32 = 16;
/// [`Walk::flags`]: a `finally` is around the node, inside the innermost function
/// (`in_finally`).
pub const IN_FINALLY: u32 = 32;
/// [`Walk::flags`]: the component of a JSX element (`context = JsxComponent`).
pub const JSX_COMPONENT: u32 = 64;

/// What a node is walked with: 12 bytes, by value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Walk {
    /// The expected type, or `Ty(NONE)`: none is known (`type_exp`,
    /// compiler/ml/typecore.ml:2569), and the answer is its type.
    pub expected: Ty,
    /// `type_argument`'s second type (4361-4364), unified with the answer, or
    /// `Ty(NONE)`.
    pub then: Ty,
    /// [`RECORD_ALLOWED`] and those after it.
    pub flags: u32,
}

impl Walk {
    /// O(1): nothing is known of the type; the rest is as [`Walk::expect`]'s.
    #[inline]
    pub fn infer(self) -> Walk {
        self.expect(Ty(NONE))
    }

    /// O(1): the type is to be `ty`; whether a loop or a `finally` is around it is
    /// as for `self`.
    #[inline]
    pub fn expect(self, ty: Ty) -> Walk {
        Walk {
            expected: ty,
            then: Ty(NONE),
            flags: self.flags & (IN_LOOP | IN_FINALLY),
        }
    }

    /// O(1): with `flags` too.
    #[inline]
    pub fn with(self, flags: u32) -> Walk {
        Walk {
            flags: self.flags | flags,
            ..self
        }
    }

    /// O(1): for the body of a loop.
    #[inline]
    pub fn in_loop(self) -> Walk {
        self.with(IN_LOOP)
    }

    /// O(1): for the body and the defaults of a function, which start outside of
    /// every loop (`with_reset_control_flow`, compiler/ml/typecore.ml:202).
    #[inline]
    pub fn in_function(self) -> Walk {
        Walk {
            flags: self.flags & !(IN_LOOP | IN_FINALLY),
            ..self
        }
    }

    /// O(1): for a `finally`, which starts outside of every loop too
    /// (compiler/ml/typecore.ml:2923).
    #[inline]
    pub fn in_finally(self) -> Walk {
        self.in_function().with(IN_FINALLY)
    }
}

/// How the walk of an item's expression starts.
pub const START: Walk = Walk {
    expected: Ty(NONE),
    then: Ty(NONE),
    flags: 0,
};

/// [`Typed::flags`]: `is_nonexpansive` (compiler/ml/typecore.ml:2036-2170).
pub const NONEXPANSIVE: u32 = 1;

/// The answer for a node: 8 bytes, by value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Typed {
    pub ty: Ty,
    /// [`NONEXPANSIVE`]; bits 8 to 15 are the rule of the value the node is
    /// ([`rules`]).
    pub flags: u32,
}

/// Which construct a [`Frame`] is of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum FrameKind {
    Braces,
    Function,
    Apply,
    /// A call of a unified operator, once its callee is typed.
    Operator,
    Let,
    If,
    /// A tuple, an array, a constructor or a polymorphic variant.
    Parts,
    Record,
    /// `e.l`.
    Field,
    /// `e.l = e`.
    SetField,
    Switch,
    /// `e; e`.
    Sequence,
    While,
    For,
    /// `for .. of` and `for await .. of`.
    ForOf,
    Template,
    Tagged,
    Assert,
    LetException,
    Try,
    Await,
    ObjectLiteral,
    /// `e["l"]`.
    ObjectGet,
    /// `e["l"] = e`.
    ObjectSet,
    Coercion,
    /// `(e: t)`.
    Constraint,
    /// The items of the unit or of a module; the row is the last of
    /// [`WalkState::structures`] and `node` is none.
    Structure,
    /// The bindings of a `let` that is an item; `node` is none.
    Bindings,
    /// `let module`: its module, then its body.
    LetModule,
    /// A local `open`.
    Open,
    /// The scope of the warnings of `node`, whose own frame is above it: it hands the
    /// answer on.
    Warnings,
}

/// A construct whose children are being typed: 28 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Frame {
    pub node: ExprIdx,
    pub kind: FrameKind,
    /// The construct's own: which child was asked for.
    pub state: u32,
    pub walk: Walk,
    /// Its first slot in [`WalkState::values`]; it takes them off when it is
    /// left.
    pub base: u32,
}

/// What an arm did: 12 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Flow {
    /// It asked for a child with [`Walker::child`].
    Child,
    /// The node is typed.
    Done(Typed),
}

/// What the name of a value stands for: 8 bytes, the payload of its binder is
/// its index in [`WalkState::schemes`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Scheme {
    /// Its type; generic parts are copied at each use.
    pub ty: Ty,
    /// [`UNUSED`], [`COPIED`], [`ROWS`], or its template in
    /// [`WalkState::templates`] (decision 83).
    pub template: u32,
}

/// [`Scheme::template`]: no use was copied.
pub const UNUSED: u32 = NONE;
/// [`Scheme::template`]: one use was copied; the next one captures.
pub const COPIED: u32 = NONE - 1;
/// [`Scheme::template`]: every use is a copy, for the type has a row a template
/// does not tell apart ([`Checker::copies_rows`]).
pub const ROWS: u32 = NONE - 2;

/// Which error of a unit [`Error`] is: the constructor of `Typecore.error` or
/// `Typemod.error`. A slice adds those its constructs raise.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum ErrorKind {
    /// `a`: the last component of the path, a `Name`.
    UnboundValue,
    /// A module of a path (compiler/ml/typetexp.ml:65-85). `a`:
    /// which one and why, `names::PathError::word`.
    UnboundModule,
    // Annotations (`Typetexp.error`).
    /// `a`: `names::PathError::word`.
    UnboundType,
    /// The same of a module type.
    UnboundModuleType,
    TypeArityMismatch,
    UnboundTypeVariable,
    InvalidVariableName,
    TypeMismatch,
    AliasTypeMismatch,
    CannotQuantify,
    /// `@as(..) _` outside an external.
    FixedArgument,
    LiteralOverflow,
    UnknownLiteral,
    /// `a`: the `Name`.
    MultiplyBoundVariable,
    ExprTypeClash,
    PatternTypeClash,
    /// `loc` is the function's; OCaml's starts at the pattern of parameter
    /// `a` instead (compiler/ml/typecore.ml:3957-3963).
    AbstractWrongLabel,
    ApplyNonFunction,
    /// `a`: how many arguments the call has.
    UncurriedArityMismatch,
    /// `a`: the label of the argument as `graph::Param` has it.
    ApplyWrongLabel,
    /// `a`: the binder of the value.
    NonGeneralizable,
    /// `a`: the binder of the module.
    NonGeneralizableModule,
    /// `a`: the binder of the later value.
    JsNameClash,
    /// A type or a module of a name its structure has already. `a`: the `Key`.
    RepeatedName,
    /// `open` of a functor.
    StructureExpected,
    /// `Scoping_let_module`: the answer has a type of the local module. `a`: the type.
    ScopingLetModule,
    // Constructors, labels and what is built of them. (R5b-2)
    /// `a`: the `Key`, as of the next three.
    UnboundConstructor,
    UnboundLabel,
    /// The type that is expected has no such member.
    WrongName,
    /// The path names a member of another type; [`NONE`] for the `Some` of an
    /// optional field (decision 99), which has no place either.
    NameTypeMismatch,
    /// `a`: how many arguments are written.
    ConstructorArityMismatch,
    /// `Inlined_record_escape` and `Inlined_record_expected`. (R6e)
    InlinedRecordEscape,
    InlinedRecordExpected,
    InvalidInterval,
    /// `a`: the `Name`, as of the next.
    OrPatternVariables,
    OrPatternTypeClash,
    /// `a`: the member row.
    FieldNotOptional,
    // `...T as rest` (compiler/ml/typecore_record_rest.ml:4-22); `a`: the first
    // field's `Name` where one is meant.
    RestInvalidType,
    RestWithoutType,
    RestNotRecord,
    RestFieldNotOptional,
    RestFieldMissing,
    RestExtraField,
    RestRuntimeName,
    RestUnboxed,
    RestArray,
    RestMutableSource,
    /// `a`: the member row in a pattern, the `Name` in an expression.
    LabelMultiplyDefined,
    /// `a`: the `Name`, as of the next two.
    PolymorphicLabel,
    LabelMismatch,
    LabelNotMutable,
    LabelsMissing,
    EmptyRecordLiteral,
    LessGeneral,
    /// `Illegal_letrec_pat`.
    RecursivePattern,
    /// `Rec_check.Illegal_letrec_expr`.
    RecursiveValue,
    PrivateType,
    RecordSyntaxOnDict,
    FieldAccessOnDict,
    // The small constructs. (R5b-6)
    /// The second of two equal keys of a dict pattern. `a`: its `Name`.
    DictKeyMultiplyDefined,
    BreakOutsideLoop,
    ContinueOutsideLoop,
    BreakOutOfFinally,
    ContinueOutOfFinally,
    /// A `switch` whose cases are all of exceptions; at the whole.
    NoValueClauses,
    /// `exception p` but as a whole case of a `switch`.
    ExceptionPatternBelowToplevel,
    /// `%raw`, `%todo` or a regular expression that no pass has rewritten; at its
    /// name.
    Uninterpreted,
    InvalidForLoopIndex,
    /// At the text between two values of a template.
    InvalidStringEscape,
    /// At the tag of a tagged template.
    TaggedTemplateNonTag,
    /// `exception F = C` where `C` is no exception; at `C`.
    RebindWrongType,
    /// `exception X([> #a])`, and a variable a spread leaves; at the exception.
    UnboundVariableInExtension,
    /// A second exception of one name among the items of a unit; `a`: the `Name`.
    RepeatedExtension,
    // Polymorphic variants and objects. (R6b)
    /// An annotation (compiler/ml/typetexp.ml), as the next eight. `a`: the `Name` of the
    /// tag or the field, where there is one.
    PresentHasConjunction,
    PresentHasNoType,
    ConstructorMismatch,
    MethodMismatch,
    NotAVariant,
    NotAnObject,
    OpenedObject,
    /// `Unbound_type_constructor_2`: what is inherited is the name of a variable.
    NameOfVariable,
    /// `Repeated_parameter`.
    RepeatedParameter,
    // The labels of a declaration (compiler/ml/typedecl.ml:172-229). (R6e)
    /// `Duplicate_label`, a name at run time too. `a`: the `Name`.
    DuplicateLabel,
    /// `Duplicated_bs_as`: a second `@as` of a name.
    RepeatedRuntimeName,
    /// `Object_spread_with_record_field`, at the field. `a`: its `Name`.
    ObjectSpreadWithField,
    PolyvarLiteralOverflow,
    /// `a`: the `Name`, as of the next.
    UndefinedMethod,
    ObjectFieldNotMutable,
    NotSubtype,
    /// `#...t` and `...t`.
    NotAVariantType,
    TypeParamsNotSupported,
    /// `Definition_mismatch` of a type that repeats another with its members, at the
    /// declaration. `a`: the type; `WalkState::repeated` has the differences.
    NotRepeated,
    /// A value has the `t#row` of a fixed type in its type. `a`: its binder.
    RowTypeInSignature,
    /// The unit is not what its interface says (`Includemod.Error`). `a`: the binder
    /// that differs, or [`NONE`] when items are missing; `Worker::includes` has the rest.
    NotIncluded,
    /// `Jsx_unboxed_props`, at the element: its props are an unboxed record.
    JsxUnboxedProps,
    /// `Jsx_component_without_make`: the path of the element is a module without
    /// `make`.
    JsxWithoutMake,
}

/// Why the walk refused the unit: 12 bytes. What the error says of the types
/// is the reporter's (R8c).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Error {
    pub kind: ErrorKind,
    /// Where OCaml reports it (a `locations` handle of the unit).
    pub loc: u32,
    /// By [`ErrorKind`], else [`NONE`].
    pub a: u32,
}

impl Error {
    /// Which component of the path of a type or a module names nothing. O(1).
    #[cfg(test)]
    pub fn component(self) -> Option<usize> {
        matches!(self.kind, ErrorKind::UnboundType | ErrorKind::UnboundModule)
            .then_some((self.a >> 8) as usize)
    }
}

/// An argument of `ignore` whose type was a variable: 8 bytes, a row of
/// [`WalkState::ignored`] (compiler/ml/typecore.ml:4503-4505).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Ignored {
    pub ty: Ty,
    pub loc: u32,
}

/// The rows of the items of the modules that ended, for their publication: those of one
/// module are together, in the order of its items. (R6d; CHECKER_REWRITE.md 10.28,
/// decision 302)
#[derive(Default)]
pub struct Ended {
    /// By the end of the module, so that `table` rises.
    pub structures: Vec<EndedStructure>,
    pub exports: Vec<Binder>,
    pub item_ends: Vec<u32>,
    pub extensions: Vec<Binder>,
    pub modules: Vec<Binder>,
    pub arities: Vec<u32>,
    pub deprecated: Vec<DeprecatedLet>,
}

/// A module that ended.
#[derive(Clone, Copy, Debug)]
pub struct EndedStructure {
    /// Its members.
    pub table: TableId,
    /// Its syntax (`Items::inside`).
    pub node: u32,
    /// The first binder made in it; that of the module comes after the last.
    pub first_binder: u32,
    /// Where its rows begin; they go up to those of the next one.
    pub first: BoundLens,
}

/// A length of each pool of [`Ended`], or of the same pools of [`WalkState`].
#[derive(Clone, Copy, Debug, Default)]
pub struct BoundLens {
    pub exports: u32,
    pub item_ends: u32,
    pub extensions: u32,
    pub modules: u32,
    pub arities: u32,
    pub deprecated: u32,
}

/// A binding of a `let` item that has a `@deprecated`: 12 bytes.
#[derive(Clone, Copy, Debug)]
pub struct DeprecatedLet {
    /// Its variables: `WalkState::exports[start..end]`.
    pub start: u32,
    pub end: u32,
    /// Its place in the item.
    pub binding: u32,
}

/// The buffers of what looks at the values a module or the unit leaves with a
/// variable: `Walker::close_weak` and `Worker::check_exports`.
#[derive(Default)]
pub(super) struct Leaving {
    /// The binders of values.
    pub values: Vec<u32>,
    /// A value or a module, and the end of its run in `values`.
    pub runs: Vec<(u32, u32)>,
    /// `Scopes::values_in`'s.
    pub tables: Vec<TableId>,
}

/// The `t#row` of a fixed type of the unit. 8 bytes.
pub struct FixedRow {
    pub binder: u32,
    /// The binders there were when the module that declares it ended, so that a value
    /// from there on names it through the module; [`NONE`]: of the unit itself, or the
    /// module is open.
    pub end: u32,
}

/// What the walk keeps for a worker. The pools are emptied between units and
/// keep their capacity.
#[derive(Default)]
pub struct WalkState {
    /// The explicit stack of [`Walker::expression`].
    pub frames: Vec<Frame>,
    /// The slots of the frames: types, pool indices, counts, as the construct
    /// says.
    pub values: Vec<u32>,
    pub rows: Rows,
    /// What its derived items left.
    pub derived: DerivedRows,
    pub pats: Pats,
    /// The cases of every match (`exhaust::Case`).
    pub cases: Vec<Case>,
    /// The variables of the patterns typed and not bound yet.
    pub variables: Vec<Binder>,
    /// Scratch of a call.
    pub matching: Matching,
    /// The structures being checked, that of the unit first.
    pub structures: Vec<OpenStructure>,
    /// The members of the structure left last.
    pub table: TableId,
    /// The groups of types of the unit and its modules, in the order checked.
    pub groups: Vec<Group>,
    /// What the modules that ended left. The six pools below are of the open structures,
    /// the innermost last; at the end only the unit's are in them.
    pub ended: Ended,
    /// For each item that binds values, in order: the length of `exports` after it.
    pub item_ends: Vec<u32>,
    /// The binder of each exception, in the order of the items. (R5b-6)
    pub extensions: Vec<Binder>,
    /// The binder of each module, in the order of the items.
    pub modules: Vec<Binder>,
    /// The binder of each alias of this unit whose path goes through another alias, or is
    /// one, and the instance that is its path. The binders rise.
    pub alias_names: Vec<(u32, u32)>,
    pub js_names: JsNames,
    /// The comparison of the last re-export with what it repeats. (R6f)
    pub repeated: Declarations,
    /// The `t#row` of the fixed types, their binders ascending. (R6b)
    pub fixed_rows: Vec<FixedRow>,
    /// Kept from one use to the next, its content for none.
    pub(super) leaving: Leaving,
    /// The unit has something no publication is built for: an alias that is a `let
    /// module`, through which a type can be spelled.
    pub unpublished: bool,
    /// The unit exports a value whose name is not [`NameTable::is_plain`], which can be
    /// that of another in JavaScript.
    ///
    /// [`NameTable::is_plain`]: super::name_table::NameTable::is_plain
    pub odd_names: bool,
    /// The values the items bound, in order.
    pub exports: Vec<Binder>,
    /// The bindings of items that are `@deprecated`, in order.
    pub deprecated: Vec<DeprecatedLet>,
    /// By external of `exports`, in order: `prim_arity`, shifted by one, and
    /// `prim_from_constructor` ([`value::arity`]).
    pub arities: Vec<u32>,
    pub schemes: Vec<Scheme>,
    /// By index into `schemes`: the rule of an external ([`rules`]). A scheme
    /// beyond the end has none.
    pub rules: Vec<u8>,
    /// What `let rec` keeps.
    pub recursion: recursive::Recursion,
    pub templates: Vec<Template>,
    /// By [`Name`]: the group of patterns that last had a variable of the
    /// name. Kept for the worker with `pattern_group`, which only grows.
    pub named: Vec<u32>,
    pub pattern_group: u32,
    /// An item left a type with a variable that is not generic: such a type
    /// is an error at the end of the unit, and the types declared after it
    /// have a scope (compiler/ml/typemod.ml:1696, 1051-1061).
    pub weak: bool,
    /// The first error of the walk, written with its `Stop::Error`
    /// ([`Walker::refuse`]).
    pub error: Option<Error>,
    /// The matches whose checks wait for the end of the unit, by the index in
    /// their entry of `Scopes::armed`.
    pub delayed: Vec<DelayedMatch>,
    /// The arguments of `ignore` whose type was a variable, for warning 5 at the
    /// end of the unit.
    pub ignored: Vec<Ignored>,
    /// The speculations of the frames, innermost last: the first attempts at the
    /// value of a polymorphic field (decision 85).
    pub speculations: Vec<FirstAttempt>,
    /// The first binder used since the innermost first attempt began whose type
    /// is not settled ([`Repeats`]); [`NONE`]: none.
    pub outside: u32,
    /// Where the value stands that is typed a second time, the innermost of them;
    /// else [`NONE`]. An error there is reported as [`Walker::refuse`] says.
    pub again_at: u32,
    pub repeats: Repeats,
    /// Scratch of `Walker::possible`.
    pub possible: Possible,
    /// Scratch of a coercion.
    pub coercion: Coercion,
    /// Scratch of `Known`.
    pub places: Places,
    /// `exhaust`'s tables; `None` while a match is checked and before the first.
    pub exhaust: Option<Box<Exhaust>>,
    /// What rows of `WarningKind::Match` say.
    pub found: Vec<Found>,
    /// What rows of `WarningKind::External` say.
    pub external: Vec<PpxWarning>,
    /// `let?` may be used (`Experimental_features.LetUnwrap`). The unit's to set.
    pub let_unwrap: bool,
    /// The child asked for.
    next: Option<(ExprIdx, Walk)>,
    /// Make a variable for each expected type that is not known, as OCaml
    /// does (decision 79).
    #[cfg(test)]
    pub always_expect: bool,
    /// Type each value of a polymorphic field as often as OCaml does, to compare
    /// what `Repeats` reports without typing.
    #[cfg(test)]
    pub always_again: bool,
}

impl Ended {
    /// Forget the unit. O(1) a pool.
    fn reset(&mut self) {
        let Ended {
            structures,
            exports,
            item_ends,
            extensions,
            modules,
            arities,
            deprecated,
        } = self;
        structures.clear();
        exports.clear();
        item_ends.clear();
        extensions.clear();
        modules.clear();
        arities.clear();
        deprecated.clear();
    }
}

/// The rows of the items of one structure.
pub struct Bound<'a> {
    /// Those of more than this structure: its own begin at `first_export`, and
    /// `item_ends` and `deprecated` count in all.
    pub exports: &'a [Binder],
    pub first_export: u32,
    pub item_ends: &'a [u32],
    pub extensions: &'a [Binder],
    pub modules: &'a [Binder],
    pub arities: &'a [u32],
    pub deprecated: &'a [DeprecatedLet],
}

impl WalkState {
    /// The rows of row `at` of `Ended::structures`, or for [`NONE`] of the unit, which is
    /// checked to its end. O(1).
    pub fn bound(&self, at: u32) -> Bound<'_> {
        let ended = &self.ended;
        let Some(row) = ended.structures.get(at as usize) else {
            return Bound {
                exports: &self.exports,
                first_export: 0,
                item_ends: &self.item_ends,
                extensions: &self.extensions,
                modules: &self.modules,
                arities: &self.arities,
                deprecated: &self.deprecated,
            };
        };
        let first = row.first;
        let next = ended.structures.get(at as usize + 1).map(|row| row.first);
        fn run<T>(pool: &[T], first: u32, next: Option<u32>) -> &[T] {
            &pool[first as usize..next.map_or(pool.len(), |next| next as usize)]
        }
        Bound {
            exports: &ended.exports,
            first_export: first.exports,
            item_ends: run(
                &ended.item_ends,
                first.item_ends,
                next.map(|at| at.item_ends),
            ),
            extensions: run(
                &ended.extensions,
                first.extensions,
                next.map(|at| at.extensions),
            ),
            modules: run(&ended.modules, first.modules, next.map(|at| at.modules)),
            arities: run(&ended.arities, first.arities, next.map(|at| at.arities)),
            deprecated: run(
                &ended.deprecated,
                first.deprecated,
                next.map(|at| at.deprecated),
            ),
        }
    }

    /// Where the rows of the next item will stand. O(1).
    fn bound_lens(&self) -> BoundLens {
        BoundLens {
            exports: self.exports.len() as u32,
            item_ends: self.item_ends.len() as u32,
            extensions: self.extensions.len() as u32,
            modules: self.modules.len() as u32,
            arities: self.arities.len() as u32,
            deprecated: self.deprecated.len() as u32,
        }
    }

    /// The structure `node`, whose rows are those from `from` on and whose members are
    /// `table`, ends: they are `ended`'s when it is `published`, else dropped. 1 step a
    /// row moved, each once.
    fn end_bound(&mut self, node: u32, first_binder: u32, from: BoundLens, published: bool) {
        if published {
            let ended = &mut self.ended;
            let first = BoundLens {
                exports: ended.exports.len() as u32,
                item_ends: ended.item_ends.len() as u32,
                extensions: ended.extensions.len() as u32,
                modules: ended.modules.len() as u32,
                arities: ended.arities.len() as u32,
                deprecated: ended.deprecated.len() as u32,
            };
            #[cfg(test)]
            (from.exports as usize..self.exports.len()).for_each(|_| super::steps::tick());
            let table = self.table;
            ended.structures.push(EndedStructure {
                table,
                node,
                first_binder,
                first,
            });
            // Both count in `exports`.
            let moved = |at: u32| at - from.exports + first.exports;
            let ends = &self.item_ends[from.item_ends as usize..];
            ended.item_ends.extend(ends.iter().map(|&end| moved(end)));
            let runs = &self.deprecated[from.deprecated as usize..];
            ended
                .deprecated
                .extend(runs.iter().map(|run| DeprecatedLet {
                    start: moved(run.start),
                    end: moved(run.end),
                    binding: run.binding,
                }));
            ended
                .exports
                .extend_from_slice(&self.exports[from.exports as usize..]);
            ended
                .extensions
                .extend_from_slice(&self.extensions[from.extensions as usize..]);
            ended
                .modules
                .extend_from_slice(&self.modules[from.modules as usize..]);
            ended
                .arities
                .extend_from_slice(&self.arities[from.arities as usize..]);
        }
        self.exports.truncate(from.exports as usize);
        self.item_ends.truncate(from.item_ends as usize);
        self.extensions.truncate(from.extensions as usize);
        self.modules.truncate(from.modules as usize);
        self.arities.truncate(from.arities as usize);
        self.deprecated.truncate(from.deprecated as usize);
    }

    /// Give the last scheme its rule. Amortized O(1).
    fn set_rule(&mut self, scheme: u32, rule: u8) {
        debug_assert_eq!(scheme as usize + 1, self.schemes.len());
        if rule != 0 {
            self.rules.resize(scheme as usize, 0);
            self.rules.push(rule);
        }
    }

    /// Forget the unit. O(1) a pool. The pattern names every field.
    pub fn reset(&mut self) {
        let WalkState {
            frames,
            values,
            rows,
            derived,
            pats,
            cases,
            variables,
            matching: _,
            structures,
            table: _,
            groups,
            ended,
            item_ends,
            extensions,
            modules,
            alias_names,
            js_names: _,
            repeated,
            fixed_rows,
            leaving: _,
            unpublished,
            odd_names,
            // `Checker::subtype` empties it.
            coercion: _,
            places: _,
            exports,
            deprecated,
            arities,
            schemes,
            rules,
            recursion,
            templates,
            named: _,
            pattern_group: _,
            weak,
            error,
            delayed,
            ignored,
            speculations,
            outside,
            again_at,
            repeats,
            possible,
            exhaust: _,
            found,
            external,
            let_unwrap,
            next,
            #[cfg(test)]
                always_expect: _,
            #[cfg(test)]
                always_again: _,
        } = self;
        frames.clear();
        values.clear();
        rows.reset();
        derived.reset();
        pats.reset();
        cases.clear();
        variables.clear();
        structures.clear();
        groups.clear();
        item_ends.clear();
        extensions.clear();
        modules.clear();
        alias_names.clear();
        ended.reset();
        repeated.reset();
        fixed_rows.clear();
        *unpublished = false;
        *odd_names = false;
        exports.clear();
        deprecated.clear();
        arities.clear();
        schemes.clear();
        rules.clear();
        recursion.reset();
        templates.clear();
        *weak = false;
        *error = None;
        delayed.clear();
        ignored.clear();
        debug_assert!(speculations.is_empty(), "each is closed by its frame");
        *outside = NONE;
        *again_at = NONE;
        repeats.reset();
        possible.reset();
        found.clear();
        external.clear();
        *let_unwrap = false;
        *next = None;
    }
}

/// The walk over a unit, borrowed for it.
pub struct Walker<'a> {
    pub annot: Annot<'a>,
    pub decls: &'a mut Decls,
    pub w: &'a mut WalkState,
    /// The items of the unit.
    pub unit: Items<'a>,
    /// The item of the innermost structure that is being checked.
    pub item: Item<'a>,
}

impl<'a> Walker<'a> {
    /// `type_expect` (compiler/ml/typecore.ml:2578): the walk of `root` to its
    /// end, a row written for each node.
    ///
    /// On `Err` the frames, their slots and the graph's level are what they
    /// were. Scopes, nodes and rows stay: the unit is dropped, and
    /// `unit::Worker::reset` forgets them.
    ///
    /// Cost: 1 step a node entered, and what each construct says.
    pub fn expression(&mut self, root: ExprIdx, walk: Walk) -> Result<Typed, Stop> {
        let bottom = self.w.frames.len();
        let values = self.w.values.len();
        let level = self.annot.c.g.level;
        let flow = self.child(root, walk);
        let result = self.run(bottom, flow);
        if result.is_err() {
            self.give_back(bottom);
            self.w.values.truncate(values);
            self.w.next = None;
            self.annot.c.g.level = level;
        }
        debug_assert_eq!(self.w.frames.len(), bottom);
        debug_assert_eq!(self.w.values.len(), values);
        debug_assert_eq!(self.annot.c.g.level, level);
        result
    }

    /// The unit stopped: the frames above `bottom` are taken off, the innermost
    /// first, and what one holds that `unit::Worker::reset` cannot put back is
    /// given back: a speculation (decision 92). O(frames).
    fn give_back(&mut self, bottom: usize) {
        while self.w.frames.len() > bottom {
            let frame = self.w.frames.pop().expect("above the bottom");
            match frame.kind {
                FrameKind::Braces
                | FrameKind::Function
                | FrameKind::Apply
                | FrameKind::Operator
                | FrameKind::Let
                | FrameKind::If
                | FrameKind::Parts
                | FrameKind::Field
                | FrameKind::Switch
                | FrameKind::Sequence
                | FrameKind::While
                | FrameKind::For
                | FrameKind::ForOf
                | FrameKind::Template
                | FrameKind::Tagged
                | FrameKind::Assert
                | FrameKind::LetException
                | FrameKind::Try
                | FrameKind::Await
                | FrameKind::ObjectLiteral
                | FrameKind::ObjectGet
                | FrameKind::ObjectSet
                | FrameKind::Coercion
                | FrameKind::Constraint
                | FrameKind::Structure
                | FrameKind::Bindings
                | FrameKind::LetModule
                | FrameKind::Open
                | FrameKind::Warnings => {}
                // An assignment has its slots once its record is typed.
                FrameKind::SetField if frame.state == 0 => {}
                FrameKind::Record | FrameKind::SetField => {
                    self.give_back_value(frame.base as usize);
                }
            }
        }
    }

    /// `Stop::Error` with its [`Error`], unless one was written before. While the
    /// value of a polymorphic field is typed a second time, the error is that of
    /// the first, unless it is `Less_general` itself (compiler/ml/typecore.ml:
    /// 4354-4357). O(1).
    #[cold]
    pub fn refuse(&mut self, kind: ErrorKind, loc: u32, a: u32) -> Stop {
        let error = match self.w.again_at {
            again_at if again_at != NONE && kind != ErrorKind::LessGeneral => Error {
                kind: ErrorKind::LessGeneral,
                loc: again_at,
                a: NONE,
            },
            _ => Error { kind, loc, a },
        };
        self.w.error.get_or_insert(error);
        Stop::Error
    }

    /// The loop of [`Walker::expression`] over the frames above `bottom`.
    fn run(&mut self, bottom: usize, mut flow: Flow) -> Result<Typed, Stop> {
        loop {
            flow = match flow {
                Flow::Child => {
                    let (node, walk) = self.w.next.take().expect("a child was asked for");
                    self.enter(node, walk)?
                }
                Flow::Done(typed) => match self.w.frames.len() {
                    len if len == bottom => return Ok(typed),
                    len => self.resume(len - 1, typed)?,
                },
            };
        }
    }

    /// Type `node` next: an arm answers with this. O(1).
    #[inline]
    pub fn child(&mut self, node: ExprIdx, walk: Walk) -> Flow {
        #[cfg(test)]
        let walk = if self.w.always_expect && walk.expected.0 == NONE {
            let expected = super::decl::variable(&mut self.annot.c.g);
            Walk { expected, ..walk }
        } else {
            walk
        };
        self.w.next = Some((node, walk));
        Flow::Child
    }

    /// `rue` (compiler/ml/typecore.ml:2607-2610) and [`Walker::done`]: the type
    /// of `node` unified with the one expected, the type on the left. One
    /// unification, none when nothing is expected.
    #[inline]
    pub fn result(
        &mut self,
        node: ExprIdx,
        walk: Walk,
        typed: Typed,
        resolved: u32,
    ) -> Result<Flow, Stop> {
        if walk.expected.0 != NONE {
            let expected = self.instance_of(walk.expected);
            self.unify_exp(node, typed.ty, expected)?;
        }
        Ok(self.done(node, typed, resolved))
    }

    /// `node` has its type: its row is written. O(1).
    #[inline]
    pub fn done(&mut self, node: ExprIdx, typed: Typed, resolved: u32) -> Flow {
        let scope = self.annot.scopes.current;
        let before = self.w.rows.set_expr(
            node,
            ExprRow {
                ty: typed.ty,
                scope,
                resolved,
            },
        );
        self.met_before(before);
        Flow::Done(typed)
    }

    /// The body of a function or of a case, which was expected to have the type `expected`,
    /// has an instance of that in the tree, whatever it was typed as: `{exp with exp_type =
    /// instance env ty_res'}` (compiler/ml/typecore.ml:4169 and 4906). The two are equal, but
    /// can have different names. [`Walker::instance_of`].
    pub(super) fn give_type(&mut self, body: ExprIdx, expected: Ty) {
        let ty = self.instance_of(expected);
        self.w.rows.set_type(body, ty);
    }

    /// A node was typed, `before` when it had a row: it stands in two places, unless
    /// it is in a value that is typed again. O(1).
    #[inline]
    pub(super) fn met_before(&mut self, before: bool) {
        self.w.rows.shared_node |= before && self.w.again_at == NONE;
    }

    /// Enter `node` (1 step): a leaf is typed, any other construct pushes its
    /// frame and asks for a child.
    fn enter(&mut self, node: ExprIdx, walk: Walk) -> Result<Flow, Stop> {
        #[cfg(test)]
        super::steps::tick();
        let arena = self.annot.arena;
        let expression = arena.get_expanded_expr(node);
        // The attributes of an `await` are nobody's: a call stands in its place
        // (compiler/frontend/bs_builtin_ppx.ml:450, compiler/ml/ast_await.ml:1-9).
        if !expression.pexp_attributes.is_empty()
            && !matches!(expression.pexp_desc, ExpressionDesc::Pexp_await(_))
        {
            let more = match &expression.pexp_desc {
                ExpressionDesc::Pexp_let((recursive, bindings, _)) => {
                    single_record_binding(arena, *recursive, *bindings)
                        .map_or(&[][..], |binding| &binding.pvb_attributes)
                }
                _ => &[],
            };
            self.expression_attributes(node, &expression.pexp_attributes, more, walk)?;
        }
        let reason = match &expression.pexp_desc {
            ExpressionDesc::Pexp_braces(braces) => {
                self.push_frame(node, FrameKind::Braces, walk);
                return Ok(self.child(braces.expr, walk));
            }
            ExpressionDesc::Pexp_ident(lid) => return self.enter_ident(node, lid, walk),
            ExpressionDesc::Pexp_constant(constant) => {
                return self.enter_constant(node, *constant, walk);
            }
            ExpressionDesc::Pexp_let((recursive, bindings, _)) => {
                // compiler/frontend/bs_builtin_ppx.ml:373-400.
                if let Some(binding) = single_record_binding(arena, *recursive, *bindings) {
                    if expression.pexp_attributes.is_empty() {
                        self.expression_attributes(node, &[], &binding.pvb_attributes, walk)?;
                    }
                    return Ok(self.enter_switch(node, binding.pvb_expr, walk));
                }
                let bindings = arena.vb_list(*bindings);
                if let ([only], RecFlag::Nonrecursive) = (bindings, *recursive)
                    && !is_var(arena, only.pvb_pat)
                    && self.names_stated(only.pvb_pat)
                {
                    return Err(Stop::Declined(Declined::GadtMatch));
                }
                return self.enter_let(node, *recursive, bindings, walk);
            }
            ExpressionDesc::Pexp_fun(fun) => return self.enter_function(node, fun, walk),
            ExpressionDesc::Pexp_apply(apply) => return self.enter_apply(node, *apply, walk),
            ExpressionDesc::Pexp_ifthenelse(parts) => return self.enter_if(node, parts.0, walk),
            ExpressionDesc::Pexp_ternary(parts) => return self.enter_if(node, parts.0, walk),
            ExpressionDesc::Pexp_sequence(first, _) => {
                return Ok(self.enter_sequence(node, *first, walk));
            }
            ExpressionDesc::Pexp_constraint(parts) => {
                return self.enter_constraint(node, parts.0, parts.1, walk);
            }
            ExpressionDesc::Pexp_match((condition, cases))
                if boolean_match_arms(self.annot.arena, *cases).is_some() =>
            {
                return self.enter_if(node, *condition, walk);
            }
            ExpressionDesc::Pexp_match((matched, _)) => {
                return Ok(self.enter_switch(node, *matched, walk));
            }
            ExpressionDesc::Pexp_construct(..) => return self.enter_construct(node, walk),
            ExpressionDesc::Pexp_record((_, spread)) => {
                return self.enter_record(node, *spread, walk);
            }
            ExpressionDesc::Pexp_field(record, _) => {
                return Ok(self.enter_access(node, FrameKind::Field, *record, walk));
            }
            ExpressionDesc::Pexp_setfield(set) => {
                return Ok(self.enter_access(node, FrameKind::SetField, set.0, walk));
            }
            ExpressionDesc::Pexp_tuple(parts) => {
                return self.enter_tuple(node, arena.expr_list(*parts), walk);
            }
            ExpressionDesc::Pexp_array(parts) => {
                return self.enter_array(node, arena.expr_list(*parts), walk);
            }
            ExpressionDesc::Pexp_jsx_element(_) => Declined::Jsx,
            ExpressionDesc::Pexp_template(template) => {
                return self.enter_template(node, template, walk);
            }
            ExpressionDesc::Pexp_tagged_template(template) => {
                return Ok(self.enter_tagged(node, template, walk));
            }
            ExpressionDesc::Pexp_dict(entries) => return self.enter_dict(node, entries, walk),
            ExpressionDesc::Pexp_spread(kind, elements) => {
                return self.enter_spread(node, *kind, arena.spread_element_list(*elements), walk);
            }
            ExpressionDesc::Pexp_await(operand) => return self.enter_await(node, *operand, walk),
            ExpressionDesc::Pexp_break => {
                let (outside, finally) =
                    (ErrorKind::BreakOutsideLoop, ErrorKind::BreakOutOfFinally);
                return self.enter_jump(node, outside, finally, walk);
            }
            ExpressionDesc::Pexp_continue => {
                let outside = ErrorKind::ContinueOutsideLoop;
                return self.enter_jump(node, outside, ErrorKind::ContinueOutOfFinally, walk);
            }
            ExpressionDesc::Pexp_while(condition, _) => {
                return Ok(self.enter_while(node, *condition, walk));
            }
            ExpressionDesc::Pexp_for(parts) => return Ok(self.enter_for(node, parts.1, walk)),
            ExpressionDesc::Pexp_for_of(parts) | ExpressionDesc::Pexp_for_await_of(parts) => {
                return Ok(self.enter_for_of(node, parts.1, walk));
            }
            ExpressionDesc::Pexp_raw(raw) => return Err(self.uninterpreted(raw.name_loc.0)),
            ExpressionDesc::Pexp_todo(todo) => return Err(self.uninterpreted(todo.name_loc.0)),
            ExpressionDesc::Pexp_regexp(_) => {
                return Err(self.uninterpreted(expression.pexp_loc.0));
            }
            ExpressionDesc::Pexp_try((body, _, _)) => return Ok(self.enter_try(node, *body, walk)),
            ExpressionDesc::Pexp_assert(condition) => {
                return Ok(self.enter_assert(node, *condition, walk));
            }
            ExpressionDesc::Pexp_letexception(parts) => {
                return self.enter_let_exception(node, &parts.0, parts.1, walk);
            }
            ExpressionDesc::Pexp_variant(tag) => return self.enter_variant(node, tag, walk),
            ExpressionDesc::Pexp_object_get(get) => {
                self.push_frame(node, FrameKind::ObjectGet, walk);
                return Ok(self.child(get.0, walk.infer()));
            }
            ExpressionDesc::Pexp_object_set(set) => {
                self.push_frame(node, FrameKind::ObjectSet, walk);
                return Ok(self.child(set.0, walk.infer()));
            }
            ExpressionDesc::Pexp_object_literal(fields) => {
                return self.enter_object_literal(node, fields, walk);
            }
            ExpressionDesc::Pexp_coerce(coerce) => {
                // The parser writes no source type.
                let (source, None, target) = **coerce else {
                    return Err(Stop::Declined(Declined::Coercion));
                };
                return self.enter_coercion(node, source, target, walk);
            }
            ExpressionDesc::Pexp_newtype(_) => Declined::Newtype,
            ExpressionDesc::Pexp_pack(_) => Declined::Pack,
            ExpressionDesc::Pexp_letmodule(parts) => {
                if raw::raw_code(arena, parts).is_some() {
                    let function = marked_expansive(arena, &expression.pexp_attributes);
                    return Ok(self.raw(node, function, walk));
                }
                return self.enter_let_module(node, parts, walk);
            }
            ExpressionDesc::Pexp_open(parts) => return self.enter_open(node, parts, walk),
            // `error_of_extension`: today's checker refuses it.
            ExpressionDesc::Pexp_extension(_) => Declined::ExtensionItem,
        };
        Err(Stop::Declined(reason))
    }

    /// Resume the innermost frame, at `frame`, with the type of the child it
    /// asked for.
    fn resume(&mut self, frame: usize, child: Typed) -> Result<Flow, Stop> {
        match self.w.frames[frame].kind {
            // compiler/ml/typecore.ml:2627-2632: the type is the inner one's,
            // which was expected to have the same.
            FrameKind::Braces => {
                let node = self.pop_frame().node;
                Ok(self.done(node, child, NONE))
            }
            FrameKind::Function => self.resume_function(child),
            FrameKind::Apply => self.resume_apply(frame, child),
            FrameKind::Operator => self.resume_operator(frame, child),
            FrameKind::Let => self.resume_let(frame, child),
            FrameKind::If => self.resume_if(frame, child),
            FrameKind::Parts => self.resume_parts(frame, child),
            FrameKind::Record => self.resume_record(frame, child),
            FrameKind::Field => self.resume_field(child),
            FrameKind::SetField => self.resume_set_field(frame, child),
            FrameKind::Switch => self.resume_switch(frame, child),
            FrameKind::Try => self.resume_try(frame, child),
            FrameKind::Await => self.resume_await(),
            FrameKind::Sequence => self.resume_sequence(frame, child),
            FrameKind::While => self.resume_while(frame, child),
            FrameKind::For => self.resume_for(frame, child),
            FrameKind::ForOf => self.resume_for_of(frame, child),
            FrameKind::Template => self.resume_template(frame),
            FrameKind::Tagged => self.resume_tagged(frame, child),
            FrameKind::Assert => self.resume_assert(child),
            FrameKind::LetException => Ok(self.resume_let_exception(child)),
            FrameKind::ObjectLiteral => self.resume_object_literal(frame, child),
            FrameKind::ObjectGet => self.resume_object_get(child),
            FrameKind::ObjectSet => self.resume_object_set(frame, child),
            FrameKind::Coercion => self.resume_coercion(child),
            FrameKind::Constraint => self.resume_constraint(child),
            FrameKind::Structure => self.resume_structure(child),
            FrameKind::Bindings => self.resume_bindings(frame, child),
            FrameKind::LetModule => self.resume_let_module(frame, child),
            FrameKind::Open => Ok(self.resume_open(child)),
            FrameKind::Warnings => {
                self.pop_frame();
                self.annot.scopes.warning_sets.leave();
                Ok(Flow::Done(child))
            }
        }
    }

    /// Amortized O(1): the frame of `node`, in state 0, whose slots start at
    /// the top of [`WalkState::values`].
    #[inline]
    pub fn push_frame(&mut self, node: ExprIdx, kind: FrameKind, walk: Walk) {
        self.w.frames.push(Frame {
            node,
            kind,
            state: 0,
            walk,
            base: self.w.values.len() as u32,
        });
    }

    /// O(1): the innermost frame is left, and its slots are taken off.
    #[inline]
    pub fn pop_frame(&mut self) -> Frame {
        let frame = self.w.frames.pop().expect("a frame is open");
        self.w.values.truncate(frame.base as usize);
        frame
    }

    /// `unify_exp_types` (compiler/ml/typecore.ml:440-444): a clash is an error
    /// at `node`, whose location is read only then.
    #[inline]
    pub fn unify_exp(&mut self, node: ExprIdx, left: Ty, right: Ty) -> Result<(), Stop> {
        match self.annot.c.unify(left, right) {
            Ok(()) => Ok(()),
            Err(_clash) => Err(self.clash(node)),
        }
    }

    /// `unify_pat_types` (compiler/ml/typecore.ml:435-437), as
    /// [`Walker::unify_exp`].
    #[inline]
    pub fn unify_pat(&mut self, node: PatIdx, left: Ty, right: Ty) -> Result<(), Stop> {
        match self.annot.c.unify(left, right) {
            Ok(()) => Ok(()),
            Err(_clash) => {
                // `pat_loc`: under an annotation that of the pattern in it.
                let pat = self.w.rows.pats[node.0 as usize].pat;
                let loc = self.w.pats.locs[pat as usize];
                Err(self.refuse(ErrorKind::PatternTypeClash, loc, NONE))
            }
        }
    }

    /// The end of `type_argument` (compiler/ml/typecore.ml:4361) for `node`, typed as `ty`
    /// against `expected`: the arrow of a function becomes another name of an expected
    /// abbreviation. Any other type is the expected one already. Two loads, and one
    /// unification for a function where an abbreviation is expected.
    #[inline]
    pub(super) fn leave_argument(
        &mut self,
        node: ExprIdx,
        ty: Ty,
        expected: Ty,
    ) -> Result<(), Stop> {
        if self.node_of(ty).tag() == ARROW && self.node_of(expected).tag() == CONSTR {
            return self.unify_exp(node, ty, expected);
        }
        Ok(())
    }

    /// A type of `node` lowered to the current level, which is what unifying it
    /// with a new variable does; a type that would leave its scope is a clash at
    /// `node`.
    #[inline]
    pub fn lower(&mut self, node: ExprIdx, ty: Ty) -> Result<(), Stop> {
        let level = self.annot.c.g.level;
        match self.annot.c.lower(ty, level) {
            Ok(()) => Ok(()),
            Err(_clash) => Err(self.clash(node)),
        }
    }

    /// `Expr_type_clash` at `node`: where the outermost annotation of it is, else
    /// where it is itself (`proper_exp_loc`, compiler/ml/typecore.ml:2461-2467).
    #[cold]
    pub fn clash(&mut self, node: ExprIdx) -> Stop {
        let node = self.unwrapped(node, false);
        let loc = self.location(node);
        self.refuse(ErrorKind::ExprTypeClash, loc, NONE)
    }

    /// Where `node` stands (`exp_loc`). An `await e` is a call that stands where `e`
    /// does (compiler/ml/ast_await.ml:2). One step an `await` around another.
    pub fn location(&self, mut node: ExprIdx) -> u32 {
        loop {
            let expression = self.annot.arena.get_expanded_expr(node);
            let ExpressionDesc::Pexp_await(operand) = &expression.pexp_desc else {
                return expression.pexp_loc.0;
            };
            node = *operand;
        }
    }

    /// `exp_loc` of what `node` is typed to: braces, an annotation and a local `open`
    /// leave the expression in them (compiler/ml/typecore.ml:2627, 3561, 3812).
    pub fn typed_location(&self, node: ExprIdx) -> u32 {
        self.location(self.unwrapped(node, true))
    }

    /// The expression in the braces and opens around it, and with `annotations` in
    /// those too. O(those around it).
    fn unwrapped(&self, mut node: ExprIdx, annotations: bool) -> ExprIdx {
        loop {
            node = match &self.annot.arena.get_expanded_expr(node).pexp_desc {
                ExpressionDesc::Pexp_braces(braces) => braces.expr,
                ExpressionDesc::Pexp_open(parts) => parts.2,
                ExpressionDesc::Pexp_constraint(parts) if annotations => parts.0,
                ExpressionDesc::Pexp_coerce(parts) if annotations => parts.0,
                _ => return node,
            };
        }
    }

    /// The answer of an annotation, whose error becomes the unit's. One test.
    #[inline]
    pub fn annotated<T>(&mut self, answer: Result<T, Refusal>) -> Result<T, Stop> {
        answer.map_err(|refusal| self.annotation_refused(refusal))
    }

    /// O(1).
    #[cold]
    fn annotation_refused(&mut self, refusal: Refusal) -> Stop {
        match refusal {
            Refusal::Declined(declined) => Stop::Declined(declined),
            Refusal::Error(error) => self.refuse(error.kind, error.loc, error.a),
        }
    }

    /// `instance env ty`: the type itself when its root is not generic, one
    /// load; else a copy of its generic part.
    #[inline]
    pub fn instance_of(&mut self, ty: Ty) -> Ty {
        let ty = self.annot.c.g.repr(ty);
        if self.annot.c.g.nodes[ty.0 as usize].level != GENERIC {
            return ty;
        }
        self.annot.c.copy(ty)
    }

    /// `instance env desc.val_type` of a use of a value of the unit
    /// (compiler/ml/typecore.ml:2676). A type that is not generic is itself. The
    /// first use of a generic one is a copy, 1 step a node; the second captures a
    /// template, and it and those after it are instances of that (decision 83).
    /// So is every use of a type with a row of its own ([`ROWS`]).
    /// No template is captured while a speculation is open: such a use is a copy.
    /// After a member entered a set of GADT instances a use is always a copy:
    /// the copy of a member is a member (compiler/ml/ctype.ml:747-760).
    pub fn use_scheme(&mut self, index: u32) -> Ty {
        let Scheme { ty, template } = self.w.schemes[index as usize];
        let c = &mut *self.annot.c;
        let ty = c.g.repr(ty);
        if c.g.nodes[ty.0 as usize].level != GENERIC {
            return ty;
        }
        let template = match template {
            _ if c.gadt & GADT_MEMBER != 0 => return c.copy(ty),
            ROWS => return c.copy(ty),
            UNUSED => {
                self.w.schemes[index as usize].template = COPIED;
                return c.copy(ty);
            }
            // A template lives as long as the unit, what a speculation wrote
            // does not: its external nodes would be those of the attempt.
            COPIED if c.g.speculation_depth != 0 => return c.copy(ty),
            COPIED => {
                let captured = c.g.capture(ty);
                if c.copies_rows(captured) {
                    self.w.schemes[index as usize].template = ROWS;
                    return c.copy(ty);
                }
                self.w.schemes[index as usize].template = self.w.templates.len() as u32;
                self.w.templates.push(captured);
                captured
            }
            known => self.w.templates[known as usize],
        };
        c.instance(template)
    }

    /// The worker's name of a string of the unit: one load, one hash the
    /// first time.
    #[inline]
    pub fn name(&mut self, text: StrIdx) -> Name {
        self.annot
            .st
            .strs
            .name(self.annot.arena, &mut self.annot.scopes.names, text)
    }

    /// Hand the number of the environment to the kernel, whose memorized
    /// expansions hold in one (`check_abbrev_env`, compiler/ml/ctype.ml:1163;
    /// decision 81). After every change of the scope. One compare.
    #[inline]
    pub fn set_environment(&mut self) {
        self.annot.c.set_env(self.annot.scopes.environment);
    }

    /// Leave the current scope: 1 step a binding made in it.
    pub fn leave_scope(&mut self) {
        self.annot.scopes.leave();
        self.set_environment();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<Walk>(), 12);
        assert_eq!(std::mem::size_of::<Typed>(), 8);
        assert_eq!(std::mem::size_of::<Ignored>(), 8);
        assert_eq!(std::mem::size_of::<Frame>(), 28);
        assert_eq!(std::mem::size_of::<Flow>(), 12);
        assert_eq!(std::mem::size_of::<Scheme>(), 8);
        assert_eq!(std::mem::size_of::<Error>(), 12);
        assert_eq!(std::mem::size_of::<ExprRow>(), 12);
        assert_eq!(std::mem::size_of::<rows::PatRow>(), 12);
        assert_eq!(std::mem::size_of::<rows::CallRow>(), 12);
        assert_eq!(std::mem::size_of::<rows::PromiseRow>(), 12);
    }
}
