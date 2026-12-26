//! Binders, scopes, opened layers and member tables (R4).
//!
//! Everything a name can mean while a unit is checked is a row here, and
//! [`Scopes`] is the one mutable structure the walk holds for names. Nothing
//! in it is cloned, shared or reference counted; an environment that has to
//! be remembered is a scope index.
//!
//! - A **binder** is a dense index into parallel arrays ([`Binders`]). It is
//!   never reused within a unit, so a row of the walk can keep it.
//! - The **head table** maps a [`Key`] (interned name and namespace) to the
//!   innermost binder of that key, or [`NONE`]. Binding writes the head and
//!   remembers the binder it hid in `Binders::previous`; the **log** lists the
//!   binders bound in the active scopes so that leaving a scope restores the
//!   heads. A lookup of a local name is one load.
//! - A **member table** is a sorted run of [`Member`] rows: the members of a
//!   module of this unit, or one export table of a dependency's segment
//!   imported into this worker's names. An **opened layer** points at a
//!   member table. Layers are probed only when they are younger than the
//!   head binder (`Layer::mark`).
//!
//! The fields are public inside the crate: `tc::names`, the walk (R5b) and
//! the tests read the rows directly.
//!
//! Step counts (`tc::steps`, test builds): one tick per binder pushed, per
//! binding written, per binding undone, per head load, per comparison of a
//! table search, per member written to a table (local or imported), per
//! log entry `seal` reads, per candidate produced, per alias followed, per
//! component of a path, per answer of `unit_by_name` and of `import_table`
//! that was known before, per `mark`, per `use_found`, per module of
//! `use_modules`, per armed entry `finish` reads, per `read_unit` and
//! `read_item`. `enter`, `open`, `arm` and the other O(1) calls that are
//! in none of these tick nothing.

use std::sync::Arc;

use super::name_table::{Name, NameTable};
use super::segment::{
    AttributePayloadRow, DeclarationKind, EXTENSION_PAYLOAD, ExportItem, ExportKind, Segment, SemanticStringValue,
};
use super::warnings::{UNSET, WarningSets};

pub use super::graph::NONE;

/// The table a name is looked up in (compiler/ml/env.ml:416-431). A unit is
/// not a namespace: units are looked up in `Scopes::unit_heads`. The
/// discriminants are `segment::ExportKind`'s, so an export item's kind is
/// its namespace; [`Namespace::Extension`] has none.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Namespace {
    Value = 0,
    Type = 1,
    Constructor = 2,
    Label = 3,
    Module = 4,
    ModuleType = 5,
    /// The constructors of extensible types, a second time: each is bound as a
    /// `Constructor` and here. When such a type is expected the answer is the
    /// innermost of its own, past the constructors of variants
    /// (`disambiguate_by_type`, compiler/ml/typecore.ml:1011-1016), which are not
    /// here. (R5b-6)
    Extension = 6,
}

/// An interned name with its namespace: `name << 3 | namespace`. Indexes the
/// head table and orders a member table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Key(pub u32);

impl Key {
    /// O(1).
    pub const fn new(name: Name, namespace: Namespace) -> Key {
        Key(name.0 << 3 | namespace as u32)
    }

    /// O(1).
    pub const fn name(self) -> Name {
        Name(self.0 >> 3)
    }

    /// O(1): the namespace bits, as [`Namespace`]'s discriminant.
    pub const fn namespace(self) -> u32 {
        self.0 & 7
    }
}

/// Index of a bound name in [`Binders`]. Below 2^30.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Binder(pub u32);

/// What a binder is. It decides the namespace, what `Binders::payload` holds
/// and which unused warning the binder can raise (compiler/ml/warnings.ml:
/// 26 and 27 for a variable, 32 for a value, 34 for a type, 35 for an index, 37
/// for a constructor, 38 for an exception, 60 for a module).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum BinderKind {
    /// A `let`-bound value. Payload: its type (`Ty`).
    Let,
    /// A function parameter or a pattern variable. Payload: its type.
    Variable,
    /// A variable that `as` binds in a pattern of a function or a match: its
    /// warning is 26, that of a [`BinderKind::Variable`] 27 (compiler/ml/
    /// typecore.ml:1961-1989). In a `let` both are [`BinderKind::Let`].
    /// Payload: its type.
    Alias,
    /// The index of a loop: its warning is 35, and its location that of the
    /// loop. Payload: its type. (R5b-6)
    Index,
    /// An `external`. Payload: its type.
    External,
    /// An `external` with a path relative to its unit: a value to the items after
    /// it and to other units (compiler/ml/typemod.ml:1476), but one that is
    /// deprecated in its own structure too. Payload: its type.
    RelativeExternal,
    /// A type declaration. Payload: its index in `expand::TypeTable`.
    Type,
    /// A constructor of a variant. Payload: its member row.
    Constructor,
    /// An extension constructor or exception. Payload: its member row.
    Extension,
    /// The same under [`Namespace::Extension`]. Payload: the binder of kind
    /// [`BinderKind::Extension`], which is the one that is marked and armed.
    ExtensionName,
    /// A record label. Payload: its member row.
    Label,
    /// A module with members. Payload: its [`TableId`], or [`NONE`] for a
    /// functor.
    Module,
    /// `module N = M`. Payload: the [`Resolved`] of `M`.
    ModuleAlias,
    /// A functor's parameter. Payload: its [`TableId`].
    FunctorParameter,
    /// A module type. Payload: its row.
    ModuleType,
}

impl BinderKind {
    /// O(1): a constructor of a variant, or an exception.
    pub const fn is_constructor(self) -> bool {
        matches!(self, BinderKind::Constructor | BinderKind::Extension)
    }

    /// O(1): the namespace a binder of this kind is bound in.
    pub const fn namespace(self) -> Namespace {
        match self {
            BinderKind::Let
            | BinderKind::Variable
            | BinderKind::Alias
            | BinderKind::Index
            | BinderKind::External
            | BinderKind::RelativeExternal => Namespace::Value,
            BinderKind::Type => Namespace::Type,
            BinderKind::Constructor | BinderKind::Extension => Namespace::Constructor,
            BinderKind::ExtensionName => Namespace::Extension,
            BinderKind::Label => Namespace::Label,
            BinderKind::Module | BinderKind::ModuleAlias | BinderKind::FunctorParameter => {
                Namespace::Module
            }
            BinderKind::ModuleType => Namespace::ModuleType,
        }
    }
}

/// `Binders::used` bit: a lookup or an inclusion check used the binder
/// (`Env.mark_value_used`, `mark_type_used`, `mark_module_used`,
/// compiler/ml/env.ml:947-950, 1080-1088).
pub const USED: u8 = 1;
/// `Binders::used` bits of a constructor (`constructor_usages`,
/// compiler/ml/env.ml:38-47): built, matched, exported through a private type.
pub const POSITIVE: u8 = 2;
pub const PATTERN: u8 = 4;
pub const PRIVATIZE: u8 = 8;
/// `Binders::used` bit: the declaration carries `@deprecated`.
pub const DEPRECATED: u8 = 16;
/// `Binders::used` bit: a `let` inside an expression bound the value, so
/// nobody using it is warning 26 and not 32. (R5b-5)
pub const LOCAL_VALUE: u8 = 32;
/// `Binders::used` bit: the module `%%private(..)` stands for. It is in scope and
/// no member of its structure (`rescript_hide`, compiler/ml/typemod.ml:58).
pub const HIDDEN: u8 = 64;
/// `Binders::used` bit of a value whose `let rec` has bodies still to be typed: a
/// use of it waits. (R5b-1)
pub const RECURSIVE: u8 = 128;

/// The number of the environment that ends in the binding of `binder`
/// (`Scopes::environment`): a pattern's is known before its variables are in scope
/// (`ext_env`, compiler/ml/typecore.ml:4861). A binder is bound in one place, and
/// what an open numbers is below. O(1).
pub fn environment_of(binder: Binder) -> u32 {
    1 << 31 | binder.0
}

/// The bound names of one unit: parallel arrays indexed by [`Binder`], 18
/// bytes a binder. Append-only while a unit is checked; truncated to the
/// frozen prefix by [`Scopes::reset`].
#[derive(Default)]
pub struct Binders {
    /// The binder's [`Key`].
    pub key: Vec<u32>,
    /// By [`BinderKind`]: a type, a type index, a member row, a table, the
    /// target of an alias. Written by the slice that makes the binder.
    pub payload: Vec<u32>,
    /// The location of the declaration (a `locations` handle of the unit).
    pub loc: Vec<u32>,
    /// The binder of the same key this one hid when it was bound, or
    /// [`NONE`]. Written by [`Scopes::bind`]; it is the undo datum of the
    /// log and the chain [`Scopes::next_candidate`] follows.
    pub previous: Vec<u32>,
    pub kind: Vec<BinderKind>,
    /// [`USED`], [`POSITIVE`], [`PATTERN`], [`PRIVATIZE`], [`DEPRECATED`],
    /// [`LOCAL_VALUE`], [`HIDDEN`], [`RECURSIVE`].
    pub used: Vec<u8>,
    /// The unit has bound a [`JsField::Other`], in an expression too.
    pub js_others: bool,
}

/// What a binder of a structure is in the JavaScript of the structure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JsField {
    /// Nothing.
    No,
    /// A value: a later one of the same name takes its place.
    Value,
    /// Something else, which can have the name of a value as it is written:
    /// `exception E` and `let \"E" = 1`.
    Other,
}

impl BinderKind {
    /// `check_js_names` (compiler/ml/typemod.ml:656-664). A new kind says here whether
    /// it has a name in JavaScript, and [`Binders::push`] then has the names of its unit
    /// compared. O(1).
    #[inline]
    pub const fn js_field(self) -> JsField {
        match self {
            BinderKind::Let
            | BinderKind::Variable
            | BinderKind::Alias
            | BinderKind::RelativeExternal => JsField::Value,
            BinderKind::Module | BinderKind::ModuleAlias | BinderKind::Extension => JsField::Other,
            BinderKind::External
            | BinderKind::Type
            | BinderKind::Constructor
            | BinderKind::ExtensionName
            | BinderKind::Index
            | BinderKind::Label
            | BinderKind::FunctorParameter
            | BinderKind::ModuleType => JsField::No,
        }
    }
}

impl Binders {
    /// Amortized O(1), 1 step: one row in each array. The binder is not in
    /// scope until [`Scopes::bind`]. `previous` starts at [`NONE`] and
    /// `used` at 0. Panics at 2^30 binders.
    pub fn push(&mut self, key: Key, payload: u32, loc: u32, kind: BinderKind) -> Binder {
        #[cfg(test)]
        super::steps::tick();
        let binder = self.len();
        assert!(binder < 1 << 30, "more than 2^30 binders");
        self.key.push(key.0);
        self.payload.push(payload);
        self.loc.push(loc);
        self.previous.push(NONE);
        self.kind.push(kind);
        self.used.push(0);
        self.js_others |= matches!(kind.js_field(), JsField::Other);
        Binder(binder)
    }

    /// O(rows removed): drop every binder from `len` on, in all six arrays.
    fn truncate(&mut self, len: u32) {
        let len = len as usize;
        self.key.truncate(len);
        self.payload.truncate(len);
        self.loc.truncate(len);
        self.previous.truncate(len);
        self.kind.truncate(len);
        self.used.truncate(len);
    }

    /// O(1): how many binders exist; the age a layer is compared with.
    pub fn len(&self) -> u32 {
        self.key.len() as u32
    }

    /// O(1).
    pub fn is_empty(&self) -> bool {
        self.key.is_empty()
    }
}

/// One scope: 12 bytes. Scopes are entered and left in stack order; a row
/// stays after its scope is left, so a remembered index stays meaningful
/// (parent chain, first binder, innermost layer), but a lookup by name is
/// only possible in the current scope.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Scope {
    /// The enclosing scope, or [`NONE`] for scope 0.
    pub parent: u32,
    /// `Binders::len` when the scope was entered.
    pub first_binder: u32,
    /// The innermost opened layer visible in the scope, or [`NONE`].
    pub opens: u32,
}

/// A member table: 4 bytes. Bit 31 set: an imported table (`Scopes::
/// imported_tables`, kept for the worker); clear: a table of this unit
/// (`Scopes::tables`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TableId(pub u32);

impl Default for TableId {
    /// No table.
    fn default() -> Self {
        TableId(NONE)
    }
}

/// [`TableId`] bit of an imported table.
pub const IMPORTED: u32 = 1 << 31;

/// A run of [`Member`] rows sorted by key: 12 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Table {
    /// First row, in `Scopes::members` or `Scopes::imported_members`.
    pub first: u32,
    pub len: u32,
    /// The unit an imported table was read from; [`NONE`] for a local one.
    pub unit: u32,
}

/// `Member::origin` of a member of this unit.
pub const LOCAL: u32 = NONE;
/// `Member::origin` bits 0..24 of an imported member: its unit's index.
pub const UNIT_MASK: u32 = (1 << 24) - 1;
/// `Member::origin` bit of an imported member whose declaration carries
/// `@deprecated`.
pub const MEMBER_DEPRECATED: u32 = 1 << 24;

/// One member of a table: 12 bytes. Rows of one table are sorted by `key`;
/// rows of one key (constructors, labels) are in candidate order, the one a
/// lookup finds first coming first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Member {
    /// The member's [`Key`].
    pub key: u32,
    /// Local: the member's [`Binder`]. Imported: the index of its
    /// `ExportItem` in the unit's `Segment::items`.
    pub target: u32,
    /// [`LOCAL`], or the unit index with [`MEMBER_DEPRECATED`].
    pub origin: u32,
}

/// One opened layer: 12 bytes. Layers of a scope chain are a list through
/// `older`, innermost first. Layer `i` belongs to `Scopes::opens[i]`: an
/// open makes one of each.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Layer {
    pub table: TableId,
    /// `Binders::len` when the layer was opened: the layer hides exactly the
    /// binders below it.
    pub mark: u32,
    /// The next older visible layer, or [`NONE`].
    pub older: u32,
}

/// `Open::flags` bit: a lookup went through the layer (the `used_slot` of
/// `Env.open_signature`, compiler/ml/env.ml:1881).
pub const OPEN_USED: u32 = 1;
/// `Open::flags` bit: `open!`; the layer reports no shadowing
/// (compiler/ml/env.ml:1884, `ovf = Fresh`).
pub const OPEN_OVERRIDE: u32 = 2;
/// `Open::flags` bit: the module is of a unit with a type that repeats another
/// ([`UnitSlot::repeats`]). (R6f)
pub const OPEN_REPEATS: u32 = 4;

/// One `open`: 20 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Open {
    /// The location of the `open`, where its warnings are reported.
    pub loc: u32,
    /// The spelling of the opened path when it goes through a module alias
    /// (`foreign::ForeignTypes::module_instance`), else [`NONE`]: a name
    /// found through the open has the opened path before it. R4 stores it;
    /// the lookup of a type reads it (R5a-2b).
    pub root: u32,
    /// First [`ShadowNote`] of this open, or [`NONE`].
    pub shadowed: u32,
    /// [`OPEN_USED`], [`OPEN_OVERRIDE`], [`OPEN_REPEATS`].
    pub flags: u32,
    /// The opened path, a row of `Scopes::paths`, or [`NONE`]: what a warning
    /// says before a name found through the open.
    pub path: u32,
}

/// A path as a warning says it, one component a row: 8 bytes. Made for an
/// `open`, and for a use that is reported. (R5b-5)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct PathStep {
    /// The path before it, or [`NONE`].
    pub parent: u32,
    pub name: Name,
}

/// What `@deprecated` says on a declaration of this unit. Few units have one.
/// (R5b-5)
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Deprecation {
    pub binder: Binder,
    pub text: Box<str>,
    /// It has a template to migrate a use with.
    pub migrates: bool,
}

/// One name an open was already reported to shadow: 8 bytes. The list of an
/// open is `shadowed` of compiler/ml/env.ml:1883.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct ShadowNote {
    pub key: u32,
    pub next: u32,
}

/// A run of layers without a key, so that a name no open has is searched for
/// once in each and not at every use: 16 bytes. It says nothing of the binder
/// in scope, so binding the key and leaving a scope change no row; a layer's
/// index is not used again in a unit and what is older than it does not
/// change, so a row stays true. (R5b-5; CHECKER_REWRITE 10.22, decision 114)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Passed {
    pub key: u32,
    /// The innermost layer of the run.
    pub from: u32,
    /// The layer to look at next, or [`NONE`]: the first beyond the run.
    pub to: u32,
    /// The run of the key remembered before, or [`NONE`]; `from` falls along
    /// the chain.
    pub older: u32,
}

/// What a name resolved to: 4 bytes, the value the walk stores in a row
/// (`ExprRow::resolved`). Bits 31..30: `00` a [`Binder`] of this unit; `10`
/// a row of `Scopes::imported_members` (an item of a dependency); `11` a
/// unit as a whole (`Scopes::units`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Resolved(pub u32);

/// What kind of thing a [`Resolved`] names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResolvedKind {
    Binder(Binder),
    /// A row of `Scopes::imported_members`.
    Import(u32),
    /// An index of `Scopes::units`.
    Unit(u32),
}

impl Resolved {
    /// O(1).
    pub const fn binder(binder: Binder) -> Resolved {
        Resolved(binder.0)
    }

    /// O(1).
    pub const fn import(row: u32) -> Resolved {
        Resolved(row | 2 << 30)
    }

    /// O(1).
    pub const fn unit(unit: u32) -> Resolved {
        Resolved(unit | 3 << 30)
    }

    /// O(1).
    pub const fn kind(self) -> ResolvedKind {
        match self.0 >> 30 {
            2 => ResolvedKind::Import(self.0 & !(3 << 30)),
            3 => ResolvedKind::Unit(self.0 & !(3 << 30)),
            _ => ResolvedKind::Binder(Binder(self.0)),
        }
    }
}

/// The answer of a lookup by name: 8 bytes. Passed to `Scopes::use_found`,
/// which needs the layer for the open's usage and shadowing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Found {
    pub item: Resolved,
    /// The opened layer the item was found through (also the index of its
    /// open), or [`NONE`].
    pub layer: u32,
}

/// Where a walk over the candidates of a key is: 24 bytes.
#[derive(Clone, Copy, Debug)]
pub struct Candidates {
    key: Key,
    /// The next binder of the key.
    binder: u32,
    /// The next layer.
    older: u32,
    /// The next row of the key in `table`, a member of `layer`; [`NONE`]: none.
    table: TableId,
    row: u32,
    layer: u32,
}

/// A dependency this worker has read: 24 bytes. Kept for the worker.
pub struct UnitSlot {
    pub segment: Arc<Segment>,
    pub name: Name,
    /// First of the unit's `Segment::children.len()` slots in
    /// `Scopes::table_index`.
    pub tables: u32,
    /// First of the unit's `SignaturePools::strings.len()` slots in
    /// `Scopes::segment_names`.
    pub strings: u32,
    /// Whether one of its types repeats the members of another (`type t = M.t = ..`).
    /// (R6f)
    pub repeats: bool,
}

/// The [`Name`] of each string of the segments a worker has read: 4 bytes a
/// string. A segment's strings and a worker's names have no index in common, so
/// a string is hashed once, when its name is first asked. Kept for the worker,
/// and never stale: a segment has its own slots, from [`UnitSlot::strings`], and
/// a unit compiled again is another segment.
#[derive(Default)]
pub struct SegmentNames {
    by_string: Vec<u32>,
}

impl SegmentNames {
    /// The name of string `string` of `unit`'s segment. No step, a compare and
    /// two loads when it was asked before, else [`SegmentNames::intern`]. The
    /// compare is for a release build too: the slot after a unit's last is
    /// another unit's name.
    #[inline]
    pub fn name(&mut self, names: &mut NameTable, unit: &UnitSlot, string: u32) -> Name {
        assert!((string as usize) < unit.segment.signature.strings.len());
        match self.by_string[(unit.strings + string) as usize] {
            NONE => self.intern(names, unit, string),
            name => Name(name),
        }
    }

    /// 1 step, once a string and worker: one `NameTable::intern`.
    #[cold]
    fn intern(&mut self, names: &mut NameTable, unit: &UnitSlot, string: u32) -> Name {
        #[cfg(test)]
        super::steps::tick();
        let name = names.intern(unit.segment.text(string));
        self.by_string[(unit.strings + string) as usize] = name.0;
        name
    }

    /// Amortized O(strings), a fill, once a segment and worker: empty slots for
    /// the strings of `segment`; the first of them.
    fn add(&mut self, segment: &Segment) -> u32 {
        let first = self.by_string.len();
        let end = first + segment.signature.strings.len();
        assert!(end <= NONE as usize, "more than 2^32 strings");
        self.by_string.resize(end, NONE);
        first as u32
    }

    /// How many slots there are.
    #[cfg(test)]
    pub fn slots(&self) -> usize {
        self.by_string.len()
    }
}

/// `Scopes::unit_heads` value of a name no unit has (asked once a unit).
pub const MISSING: u32 = NONE - 1;

/// Where a worker gets the units a unit names. The checker asks once per
/// name and unit checked, because what a unit can see, and what a name means,
/// may differ from the last one's: a package sees its dependencies only, and
/// a build that watches compiles a unit again. A segment the worker has read
/// before is known by its identity and not imported again
/// (CHECKER_REWRITE 10.19, decision 63). `bridge::units` implements it over
/// the world; tests implement it over a list.
pub trait UnitSource {
    /// The published segment of the unit `name`, or `None` when there is no
    /// such unit. Not on a per-lookup path.
    fn segment(&mut self, name: &str) -> Option<Arc<Segment>>;

    /// The interface of the unit being checked, `name`, which its own code cannot name.
    /// Once a unit that has one. (R6f)
    fn interface(&mut self, name: &str) -> Option<Arc<Segment>> {
        self.segment(name)
    }
}

/// The lengths that [`Scopes::freeze`] records and [`Scopes::reset`]
/// restores: everything before them is the prefix every unit starts with.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Frozen {
    pub binders: u32,
    pub scopes: u32,
    pub log: u32,
    pub layers: u32,
    pub opens: u32,
    pub tables: u32,
    pub members: u32,
    /// `Scopes::last_environment`.
    pub environments: u32,
}

/// One warning a lookup raised or the end of the unit found: 16 bytes, in
/// the order raised; [`Scopes::warn`] makes the rows. The text is made by `tc::report`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Warning {
    pub kind: WarningKind,
    /// It is configured as an error.
    pub error: bool,
    /// Where it is reported: the use (deprecation), the `open` (shadowing,
    /// unused open), the declaration (unused binder). [`NONE`]: no place, for what the
    /// check of a match reports of a pattern it made.
    pub loc: u32,
    /// `Deprecated`: the [`Resolved`] used. `OpenShadows`: the [`Key`]
    /// shadowed. `Unused`: the [`Binder`]. `UnusedOpen`: the open's index.
    pub a: u32,
    /// `OpenShadows`: the open's index. `Deprecated`: the path used, a row of
    /// `Scopes::paths`. `DeprecatedMember`: the type of the constructor.
    /// `MissingFields`: the type of the record. `Match`: the warning's number.
    /// Otherwise 0.
    pub b: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum WarningKind {
    /// Warning 3, raised by `Scopes::deprecated` at the use.
    Deprecated,
    /// Warnings 44 (value, type, module, module type) and 45 (constructor,
    /// label). 44 is raised by `Scopes::use_found` at the first use that
    /// goes through the open and hides something; 45 by `Scopes::shadows`,
    /// when the walk found that the two result types differ.
    OpenShadows,
    /// Warnings 26, 27, 32, 34, 35, 37, 38, 60 by the binder's kind, raised by
    /// `exhaust::check_delayed`.
    Unused,
    /// Warning 33, raised by `exhaust::check_delayed`.
    UnusedOpen,
    /// Warning 20, raised by the walk at an argument of a function that does
    /// not return. (R5b-1)
    UnusedArgument,
    /// Warning 39, raised by the walk at the first pattern of the group. (R5b-1)
    UnusedRecFlag,
    /// Warning 43, raised by the walk at an argument given with `?` to a
    /// parameter that is not optional; `a` is its label.
    NonoptionalLabel,
    /// Warning 5, raised by the walk at the argument of `ignore` that is a
    /// function: in a partial application at once, else when its type was a variable
    /// and is a function at the end of the unit.
    PartialApplication,
    // Raised by the walk at constructors, records and their patterns. (R5b-2)
    /// Warning 3 for a constructor. `a`: its member row.
    DeprecatedMember,
    /// Warning 9. `a`: the record's row in `Pats::rows`, which says what it
    /// has.
    MissingFields,
    /// Warning 23.
    UselessSpread,
    /// Warning 28.
    WildcardOfConstant,
    /// Warning 41. `a`: its run in `Members::ambiguous`.
    AmbiguousName,
    /// Warning 109, raised at an expression that is an item. `a`: its type; `b`:
    /// 1 when it is a call. (R5b-1)
    ToplevelExpression,
    /// Warning 52.
    FragileLiteral,
    /// Warning 111. `a`: the label's `Name`.
    PrivateMutation,
    /// Warning 112, at the `...rest`. `a`: its run in `Pats::overlaps`.
    RestOverlap,
    /// Warning 21, raised by the walk at the last expression of a statement that
    /// does not return, or that leaves the loop before more code. (R5b-6)
    NonreturningStatement,
    /// Warning 30, two declarations of a group with a member of one name. `a`:
    /// its row in `Decls::warnings`.
    DuplicateMember,
    /// Warning 62, at the first constraint of a type a constructor of which states
    /// its result. (R6c)
    ConstraintOnGadt,
    /// Warnings 4, 8, 11, 12, 25, 56 and 57, of a match. `a`: its text in
    /// `WalkState::found`. (R5b-4)
    Match,
    /// What the frontend found in an external, and warning 101 for its
    /// attributes. `a`: its row in `WalkState::external`, `b`: its
    /// number. (R6e)
    External,
    /// Warning 3 of an inclusion: an item is deprecated and what is asked for does not say
    /// so. At the file for the interface of the unit, at the declaration for a re-export.
    /// `a`: the binder of the item, or of what repeats it. (R6f)
    DeprecatedInclusion,
    // Raised by attributes. (R5b-5)
    /// Warning 47, at the attribute's name. `a`: 0 for a list that is ill
    /// formed, 1 for a payload that is no string.
    IllegalPayload,
    /// Warning 22, `@ppwarning`, at the payload.
    Preprocessor,
}

/// One use of a type of a recursive group while a declaration of that
/// group was being translated: 8 bytes, a list by `next` from
/// `Scopes::uses_of`. (R5a-3)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct GroupUse {
    /// The binder of the type used.
    pub used: u32,
    /// The use recorded before it for the same declaration, or [`NONE`].
    pub next: u32,
}

/// `Scopes::armed` bit of an entry that is an open's index, not a binder.
pub const ARMED_OPEN: u32 = 1 << 31;
/// `Scopes::armed` bit of an entry that is a row of `WalkState::delayed`: a
/// match whose cases are checked at the end. A binder is below
/// [`ARMED_IGNORED`]. (R5b)
pub const ARMED_MATCH: u32 = 1 << 30;
/// `Scopes::armed` bit of an entry that is a row of `WalkState::ignored`, when
/// the two above are not set.
pub const ARMED_IGNORED: u32 = 1 << 29;

/// Everything about names for one worker. One value per worker; a unit
/// starts with [`Scopes::reset`].
///
/// Kept for the worker: `names`, `units`, `known_units`, `imported_tables`,
/// `imported_members`, `table_index`, `segment_names`, `stated`, and the frozen prefix
/// of the rest.
/// Per unit: everything else.
#[derive(Default)]
pub struct Scopes {
    pub names: NameTable,
    pub binders: Binders,

    /// Every scope of the unit, in the order entered.
    pub scopes: Vec<Scope>,
    /// The current scope; [`NONE`] before scope 0 is entered.
    pub current: u32,
    /// `log.len()` when each active scope was entered, outermost first.
    pub entered: Vec<u32>,
    /// The number of the environment, for `Checker::set_env`
    /// (compiler/ml/ctype.ml:1163). A binding gives [`environment_of`] its binder, an
    /// open a new one; a scope that is left gives the old one back. A value gives one
    /// too, though no type means another after it: a use of an expansion can name a part
    /// of it, and which uses share the expansion says where that name is seen.
    /// (R5b-1; CHECKER_REWRITE 10.22, decision 81)
    pub environment: u32,
    /// `environment` when each active scope was entered, outermost first.
    pub environments: Vec<u32>,
    /// The last number given in the unit but for those of [`environment_of`].
    pub last_environment: u32,
    /// The binders bound in the active scopes, in binding order: 4 bytes a
    /// binding. Leaving a scope pops its part.
    pub log: Vec<u32>,
    /// By [`Key`]: the innermost binder of the key, or [`NONE`]. A key
    /// beyond the end has no binder. Never cleared: leaving every scope
    /// restores it.
    pub heads: Vec<u32>,

    pub layers: Vec<Layer>,
    pub opens: Vec<Open>,
    pub notes: Vec<ShadowNote>,
    /// Per unit.
    pub paths: Vec<PathStep>,
    /// By binder, ascending. Per unit.
    pub deprecations: Vec<Deprecation>,
    /// The binders whose `@deprecated` says nothing at a use, being a record without a
    /// `reason`, but does in an inclusion (`deprecated_of_attrs`,
    /// compiler/ml/builtin_attributes.ml:60). In order, once
    /// `Worker::tell_deprecated_lets` has put those of `let`s with them. (R6f)
    pub quiet_deprecations: Vec<Binder>,
    /// Runs of layers without a key. Per unit.
    pub passed: Vec<Passed>,
    /// By [`Key`]: the newest row of `passed`, or [`NONE`]; a key beyond the
    /// end has none. [`Scopes::reset`] empties it by `passed`.
    pub passed_heads: Vec<u32>,
    /// Member tables of this unit and their rows.
    pub tables: Vec<Table>,
    pub members: Vec<Member>,

    /// The dependencies this worker has read.
    pub units: Vec<UnitSlot>,
    /// By [`Name`]: the unit's index, [`NONE`] when the unit being checked
    /// has not asked, [`MISSING`]. [`Scopes::reset`] empties it by
    /// `read_units` and `missing_units`.
    pub unit_heads: Vec<u32>,
    /// By [`Name`]: the unit last read under the name by this worker, or
    /// [`NONE`].
    pub known_units: Vec<u32>,
    /// The names that are [`MISSING`] in `unit_heads`.
    pub missing_units: Vec<Name>,
    pub imported_tables: Vec<Table>,
    /// Parallel to `imported_tables`: the signature of the unit whose export
    /// table it is (`Segment::children`). (R5a-2b)
    pub imported_signatures: Vec<u32>,
    pub imported_members: Vec<Member>,
    /// `table_index[unit.tables + s]`: the imported [`TableId`] of export
    /// table `s` of the unit, or [`NONE`] while this worker has not
    /// imported it.
    pub table_index: Vec<u32>,
    pub segment_names: SegmentNames,
    /// A bit a [`Name`], set when a constructor of that name states its result in a
    /// unit this worker has read or checked. Kept for the worker: a bit says only that
    /// asking the constructors in scope is worth it ([`Scopes::may_state_result`]).
    /// (R6c)
    stated: Vec<u32>,

    /// Binders and opens (with [`ARMED_OPEN`]) whose unused warning is
    /// wanted, in the order armed (`Env.add_delayed_check_forced`).
    pub armed: Vec<u32>,
    /// The warnings raised so far, in order.
    pub warnings: Vec<Warning>,
    /// Which warnings are on. (R5b-5)
    pub warning_sets: WarningSets,
    /// The first and the last binder of each pattern with several variables in a
    /// `let` inside an expression, in the order made ([`Scopes::local_values`]);
    /// at the end of the unit those with a used one (`Scopes::keep_used_patterns`).
    pub local_patterns: Vec<(u32, u32)>,

    /// The recursive group whose declarations are being translated: its
    /// first binder, or [`NONE`]. (R5a-3)
    pub group: u32,
    /// `current_slot` (compiler/ml/typedecl.ml:1528): the binder of the
    /// declaration of `group` being translated. (R5a-3)
    pub declaring: u32,
    /// The uses inside recursive groups that wait for their declaration to
    /// be used ([`Scopes::mark_type`]). (R5a-3)
    pub group_uses: Vec<GroupUse>,
    /// By [`Binder`]: the newest row of `group_uses` recorded while the
    /// declaration of the binder was translated, or [`NONE`]; a binder
    /// beyond the end has none. (R5a-3)
    pub uses_of: Vec<u32>,
    /// Scratch of [`Scopes::mark_type`]. Empty between calls. (R5a-3)
    pub marking: Vec<u32>,

    /// Units read by this unit, in the order first read.
    pub read_units: Vec<u32>,
    /// By unit index: `READ` or `READ_WEAK` bits of this unit's reads.
    pub unit_read: Vec<u8>,
    /// Rows of `imported_members` read by this unit, in the order first read.
    pub read_items: Vec<u32>,
    /// By row of `imported_members`: one bit, set while the row is in
    /// `read_items`.
    pub item_read: Vec<u64>,

    pub frozen: Frozen,
}

impl Scopes {
    /// O(1): an empty structure with no scope entered. (`Default` would make
    /// scope 0 current before it exists.)
    pub fn new() -> Scopes {
        Scopes {
            current: NONE,
            group: NONE,
            declaring: NONE,
            ..Scopes::default()
        }
    }

    // ----- R4b: scopes, the head table, the undo log -----

    /// O(1), no step: enter a scope inside the current one and make it
    /// current. Its `opens` is the parent's. Returns its index.
    pub fn enter(&mut self) -> u32 {
        let index = self.scopes.len() as u32;
        let opens = match self.current {
            NONE => NONE,
            parent => self.scopes[parent as usize].opens,
        };
        self.scopes.push(Scope {
            parent: self.current,
            first_binder: self.binders.len(),
            opens,
        });
        self.entered.push(self.log.len() as u32);
        self.environments.push(self.environment);
        self.current = index;
        index
    }

    /// O(bindings made in the scope), 1 step a binding: restore the head of
    /// every binding made since the scope was entered, innermost first
    /// (`heads[key] = previous`), pop the log, make the parent current. The
    /// scope's layers stop being visible because `opens` is per scope; no
    /// layer row is touched. Panics when no scope is entered.
    pub fn leave(&mut self) {
        let mark = self.entered.pop().expect("leave with no scope entered");
        self.undo_to(mark);
        self.environment = self.environments.pop().expect("one a scope entered");
        self.current = self.scopes[self.current as usize].parent;
    }

    /// O(1), no step: what a type means may change: `environment` gets a new
    /// number. Called by [`Scopes::open`], and by the walk for a local constraint
    /// (R6c). (R5b-1)
    pub fn new_environment(&mut self) {
        self.last_environment += 1;
        self.environment = self.last_environment;
    }

    /// O(log entries above `mark`), 1 step an entry: pop the log down to
    /// `mark`, restoring `heads[key] = previous` for each binder popped,
    /// innermost first.
    fn undo_to(&mut self, mark: u32) {
        while self.log.len() as u32 > mark {
            #[cfg(test)]
            super::steps::tick();
            let binder = self.log.pop().expect("the log is above the mark") as usize;
            let key = self.binders.key[binder] as usize;
            self.heads[key] = self.binders.previous[binder];
        }
    }

    /// Amortized O(1), 1 step: put a binder in scope. Writes
    /// `previous[binder] = heads[key]`, `heads[key] = binder` and one log
    /// entry; grows `heads` to the name table's size when the key is beyond
    /// it. Ages compare by index: no layer visible now may have a mark above
    /// the binder (a binder is pushed after every open that is to hide
    /// nothing of it), checked by a debug assertion on the innermost layer.
    pub fn bind(&mut self, binder: Binder) {
        #[cfg(test)]
        super::steps::tick();
        debug_assert!(self.current != NONE, "bind with no scope entered");
        debug_assert!(
            match self.scopes[self.current as usize].opens {
                NONE => true,
                layer => self.layers[layer as usize].mark <= binder.0,
            },
            "a binder older than a visible layer is bound"
        );
        let key = self.binders.key[binder.0 as usize] as usize;
        if key >= self.heads.len() {
            // Every key of a name below `names.len()` is below this.
            self.heads.resize(8 * self.names.len() as usize, NONE);
        }
        self.binders.previous[binder.0 as usize] = self.heads[key];
        self.heads[key] = binder.0;
        self.log.push(binder.0);
        self.environment = environment_of(binder);
    }

    /// A new exception `name` with the member row `row` in the current scope,
    /// under both its keys: its binder. 4 steps. (R5b-6)
    pub fn bind_extension(&mut self, name: Name, row: u32, loc: u32) -> Binder {
        let key = Key::new(name, Namespace::Constructor);
        let binder = self.binders.push(key, row, loc, BinderKind::Extension);
        self.bind(binder);
        let key = Key::new(name, Namespace::Extension);
        let second = self
            .binders
            .push(key, binder.0, loc, BinderKind::ExtensionName);
        self.bind(second);
        binder
    }

    /// 1 step, one load: the innermost binder of `key`, ignoring opened
    /// layers; [`NONE`] when the key has none or is beyond the table.
    pub fn head(&self, key: Key) -> u32 {
        #[cfg(test)]
        super::steps::tick();
        self.heads.get(key.0 as usize).copied().unwrap_or(NONE)
    }

    /// O(1): the length of the log now. Taken when a structure is entered
    /// and given to [`Scopes::seal`] when it ends.
    pub fn log_mark(&self) -> u32 {
        self.log.len() as u32
    }

    /// O(1): record the current lengths as the prefix every unit starts
    /// with (predefined types, the initially opened modules). Called once
    /// per worker, with scope 0 current.
    pub fn freeze(&mut self) {
        debug_assert_eq!(self.entered.len(), 1, "freeze outside scope 0");
        // The predefined exceptions are no items of a unit.
        self.binders.js_others = false;
        self.frozen = Frozen {
            binders: self.binders.len(),
            scopes: self.scopes.len() as u32,
            log: self.log.len() as u32,
            layers: self.layers.len() as u32,
            opens: self.opens.len() as u32,
            tables: self.tables.len() as u32,
            members: self.members.len() as u32,
            environments: self.last_environment,
        };
    }

    /// O(bindings above the prefix + reads of the last unit): leave every
    /// scope above scope 0, truncate the per-unit arrays to the frozen
    /// lengths, clear `armed`, `warnings` and the read marks by walking
    /// `read_units` and `read_items` (not the whole bit sets), and with the
    /// former what the names of units mean. Names, units and imported tables
    /// stay.
    pub fn reset(&mut self) {
        let frozen = self.frozen;
        while self.entered.len() > 1 {
            self.leave();
        }
        // Bindings made in scope 0 after the freeze.
        self.undo_to(frozen.log);
        self.last_environment = frozen.environments;
        self.environment = frozen.environments;
        // Layers scope 0 opened after the freeze: one load each through
        // `older` (layers are appended, so an older layer has a lower index).
        if self.current != NONE {
            let scope = &mut self.scopes[self.current as usize];
            while scope.opens != NONE && scope.opens >= frozen.layers {
                scope.opens = self.layers[scope.opens as usize].older;
            }
        }
        // The opens of the prefix start the next unit unused and with no
        // name reported: one write per open of the prefix, a per-worker
        // constant. Notes are written by lookups, which come after the
        // freeze, so the prefix has none and `notes` is emptied.
        for open in &mut self.opens[..frozen.opens as usize] {
            open.shadowed = NONE;
            open.flags &= !OPEN_USED;
        }
        self.binders.truncate(frozen.binders);
        self.binders.js_others = false;
        self.scopes.truncate(frozen.scopes as usize);
        self.layers.truncate(frozen.layers as usize);
        self.opens.truncate(frozen.opens as usize);
        self.notes.clear();
        self.paths.clear();
        self.deprecations.clear();
        self.quiet_deprecations.clear();
        for row in self.passed.drain(..) {
            self.passed_heads[row.key as usize] = NONE;
        }
        self.tables.truncate(frozen.tables as usize);
        self.members.truncate(frozen.members as usize);
        self.armed.clear();
        self.warnings.clear();
        self.local_patterns.clear();
        self.warning_sets.start(UNSET);
        self.group = NONE;
        self.declaring = NONE;
        self.group_uses.clear();
        self.uses_of.clear();
        self.marking.clear();
        for &unit in &self.read_units {
            self.unit_read[unit as usize] = 0;
            self.unit_heads[self.units[unit as usize].name.0 as usize] = NONE;
        }
        for name in self.missing_units.drain(..) {
            self.unit_heads[name.0 as usize] = NONE;
        }
        self.read_units.clear();
        for &row in &self.read_items {
            self.item_read[row as usize / 64] &= !(1 << (row % 64));
        }
        self.read_items.clear();
    }

    // ----- R4c: member tables of this unit, opened layers, lookup -----

    /// O(n log n) comparisons, n steps (one a member written): a local
    /// member table of `(key, binder)` pairs. The sort is stable: members
    /// of one key keep the order given, which must be candidate order.
    pub fn table_from(&mut self, members: &[(Key, Binder)]) -> TableId {
        let first = self.members.len() as u32;
        for &(key, binder) in members {
            #[cfg(test)]
            super::steps::tick();
            self.members.push(Member {
                key: key.0,
                target: binder.0,
                origin: LOCAL,
            });
        }
        self.close_table(first)
    }

    /// O(n log n) comparisons, n steps for the n log entries since `from`:
    /// the member table of a structure that ends now, from the bindings
    /// made since [`Scopes::log_mark`] returned `from` that are still in
    /// scope. A value, type, module or module type is a member when it is
    /// the head of its key (a later binding of the name replaced it); every
    /// constructor and label is a member, the younger first within a key
    /// (`comp_constrs` and `comp_labels` are lists, compiler/ml/env.ml:
    /// 1480-1500). A [`HIDDEN`] module is none. Must be called before the structure's scopes are left.
    pub fn seal(&mut self, from: u32) -> TableId {
        let first = self.members.len() as u32;
        // Younger first, so that the stable sort leaves the rows of one
        // constructor or label key in candidate order.
        for &binder in self.log[from as usize..].iter().rev() {
            #[cfg(test)]
            super::steps::tick();
            let key = self.binders.key[binder as usize];
            let ns = Key(key).namespace();
            // A value, type, module or module type is a member unless a
            // later binding of its name in the structure replaced it.
            let member = ns == Namespace::Constructor as u32
                || ns == Namespace::Label as u32
                || ns == Namespace::Extension as u32
                || self.heads[key as usize] == binder;
            if member && self.binders.used[binder as usize] & HIDDEN == 0 {
                self.members.push(Member {
                    key,
                    target: binder,
                    origin: LOCAL,
                });
            }
        }
        self.close_table(first)
    }

    /// Amortized O(1): a use of `binder` is reported with `text`, the newest
    /// binder that is.
    pub fn deprecate(&mut self, binder: Binder, text: &str, migrates: bool) {
        self.binders.used[binder.0 as usize] |= DEPRECATED;
        debug_assert!(
            self.deprecations
                .last()
                .is_none_or(|row| row.binder.0 < binder.0)
        );
        self.deprecations.push(Deprecation {
            binder,
            text: text.into(),
            migrates,
        });
    }

    /// O(1), no step: open `table` in the current scope. Pushes one
    /// [`Open`] and one [`Layer`] (at the same index) with
    /// `mark = Binders::len()` and makes it the scope's innermost layer.
    /// Returns that index
    /// (compiler/ml/env.ml:1874-1911).
    pub fn open(&mut self, table: TableId, loc: u32, root: u32, flags: u32) -> u32 {
        debug_assert!(self.current != NONE, "open with no scope entered");
        debug_assert_eq!(self.layers.len(), self.opens.len());
        let index = self.layers.len() as u32;
        let scope = &mut self.scopes[self.current as usize];
        self.layers.push(Layer {
            table,
            mark: self.binders.len(),
            older: scope.opens,
        });
        scope.opens = index;
        self.new_environment();
        let repeats = table.0 & IMPORTED != 0 && {
            let unit = self.imported_tables[(table.0 & !IMPORTED) as usize].unit;
            self.units[unit as usize].repeats
        };
        self.opens.push(Open {
            loc,
            root,
            shadowed: NONE,
            flags: flags | if repeats { OPEN_REPEATS } else { 0 },
            path: NONE,
        });
        index
    }

    /// At most floor(log2 n) + 1 steps (one a comparison) for a table of n
    /// members, no allocation: the first row of `key` in `table`, as an
    /// index into `members` or `imported_members`, or `None`.
    pub fn search(&self, table: TableId, key: Key) -> Option<u32> {
        let (pool, first) = self.rows(table);
        let rows = &pool[first..];
        // The lower bound of `key`: `hi` is always a row whose key is at
        // least `key` (or the end), and `hit` says whether the comparison
        // that last moved `hi` saw `key` itself, so the bound is known to
        // hold the key without one more comparison.
        let (mut lo, mut hi, mut hit) = (0usize, rows.len(), false);
        while lo < hi {
            #[cfg(test)]
            super::steps::tick();
            let mid = lo + (hi - lo) / 2;
            match rows[mid].key.cmp(&key.0) {
                std::cmp::Ordering::Less => lo = mid + 1,
                order => {
                    hi = mid;
                    hit = order == std::cmp::Ordering::Equal;
                }
            }
        }
        hit.then_some((first + lo) as u32)
    }

    /// O(1): the row `search` or a [`Resolved`] names, from the pool
    /// `table` selects.
    pub fn member(&self, table: TableId, row: u32) -> Member {
        if table.0 & IMPORTED != 0 {
            self.imported_members[row as usize]
        } else {
            self.members[row as usize]
        }
    }

    /// The keys of a table and what they name, in the table's order.
    #[cfg(test)]
    pub fn members_of(&self, table: TableId) -> Vec<(Key, u32)> {
        let (pool, first) = self.rows(table);
        pool[first..]
            .iter()
            .map(|row| (Key(row.key), row.target))
            .collect()
    }

    /// The lookup of `key` among the binder `head` (or [`NONE`]) and the
    /// layers from `layer` through `older`: one [`Scopes::search`] per
    /// layer whose mark is above `head` (every layer when `head` is
    /// [`NONE`]), innermost first, stopping at the first that has the key;
    /// no other step, no write. A layer's mark is never above a younger
    /// layer's, so the first layer not above `head` ends the walk
    /// (compiler/ml/env.ml:272-289: `current` before `components` before
    /// `next`).
    fn find_from(&self, key: Key, head: u32, mut layer: u32) -> Option<Found> {
        while layer != NONE {
            let row = self.layers[layer as usize];
            if head != NONE && row.mark <= head {
                break;
            }
            if let Some(member) = self.search(row.table, key) {
                return Some(Found {
                    item: self.resolved(row.table, member),
                    layer,
                });
            }
            layer = row.older;
        }
        (head != NONE).then_some(Found {
            item: Resolved::binder(Binder(head)),
            layer: NONE,
        })
    }

    /// O(1), no step: what row `row` of `table` names: its binder for a
    /// local table, the row itself for an imported one.
    pub(super) fn resolved(&self, table: TableId, row: u32) -> Resolved {
        if table.0 & IMPORTED != 0 {
            Resolved::import(row)
        } else {
            Resolved::binder(Binder(self.members[row as usize].target))
        }
    }

    /// O(n log n) comparisons for the n rows of `members` from `first` on,
    /// no step: sort that run by key with a stable sort (rows of one key
    /// keep the order they were appended in) and push it as a local
    /// [`Table`].
    fn close_table(&mut self, first: u32) -> TableId {
        self.members[first as usize..].sort_by_key(|member| member.key);
        let id = self.tables.len() as u32;
        debug_assert!(id < IMPORTED, "more than 2^31 local tables");
        self.tables.push(Table {
            first,
            len: self.members.len() as u32 - first,
            unit: NONE,
        });
        TableId(id)
    }

    /// O(1), no step: the pool `table` lives in, cut at the table's last
    /// row, and the index of the table's first row in it.
    fn rows(&self, table: TableId) -> (&[Member], usize) {
        let (pool, row) = if table.0 & IMPORTED != 0 {
            (
                &self.imported_members,
                self.imported_tables[(table.0 & !IMPORTED) as usize],
            )
        } else {
            (&self.members, self.tables[table.0 as usize])
        };
        let first = row.first as usize;
        (&pool[..first + row.len as usize], first)
    }

    /// The binding a lookup of `key` finds (`IdTbl.find_name`,
    /// compiler/ml/env.ml:272-289): the innermost of the head binder and
    /// the members of the visible layers. 1 step for the head, then innermost
    /// first one [`Scopes::search`] a layer younger than the head binder,
    /// stopping at the first that has the key; a run of layers an earlier
    /// lookup of the key went past in vain is passed over in 1 step
    /// ([`Passed`]). Writes a row only after a layer without the key.
    pub fn find(&mut self, key: Key) -> Option<Found> {
        let head = self.head(key);
        let first = self.scopes[self.current as usize].opens;
        let at = key.0 as usize;
        // The innermost run of the key that is still in scope, once met.
        let mut run = NONE;
        let mut missed = false;
        let mut layer = first;
        let mut found = None;
        while layer != NONE {
            let row = self.layers[layer as usize];
            if head != NONE && row.mark <= head {
                break;
            }
            if run == NONE {
                // The indices of visible layers fall on the way out, so a run
                // that starts above this layer was not met: its scope is left.
                while let Some(&top) = self.passed_heads.get(at)
                    && top != NONE
                    && self.passed[top as usize].from >= layer
                {
                    #[cfg(test)]
                    super::steps::tick();
                    let passed = self.passed[top as usize];
                    if passed.from == layer {
                        run = top;
                        break;
                    }
                    self.passed_heads[at] = passed.older;
                }
                if run != NONE {
                    layer = self.passed[run as usize].to;
                    continue;
                }
            }
            if let Some(member) = self.search(row.table, key) {
                found = Some(Found {
                    item: self.resolved(row.table, member),
                    layer,
                });
                break;
            }
            missed = true;
            layer = row.older;
        }
        if missed {
            self.remember(key, first, layer);
        } else {
            debug_assert!(run == NONE || self.passed[run as usize].from == first);
        }
        found.or_else(|| {
            (head != NONE).then_some(Found {
                item: Resolved::binder(Binder(head)),
                layer: NONE,
            })
        })
    }

    /// Amortized O(1), no step: no layer from `from` out to `to` has `key`.
    /// `from` is no layer of an older run: the lookup would have gone on from
    /// that one's end, and there it stopped. For what ended that run, a layer
    /// with the key or the binder in scope, is in scope while its layers are.
    fn remember(&mut self, key: Key, from: u32, to: u32) {
        let at = key.0 as usize;
        if at >= self.passed_heads.len() {
            // Every key of a name below `names.len()` is below this.
            self.passed_heads
                .resize(8 * self.names.len() as usize, NONE);
        }
        let older = self.passed_heads[at];
        debug_assert!(older == NONE || self.passed[older as usize].from < from);
        self.passed.push(Passed {
            key: key.0,
            from,
            to,
            older,
        });
        self.passed_heads[at] = self.passed.len() as u32 - 1;
    }

    /// What `layer`'s member hides: the lookup of `key` restricted to
    /// everything older than `layer` (`find_name false name next`,
    /// compiler/ml/env.ml:284-287). Same cost as [`Scopes::find`] from the
    /// layer's `older`, with the head binder counted only when below the
    /// layer's mark (else its `previous` chain is followed, 1 step a
    /// binder).
    pub fn find_below(&self, key: Key, layer: u32) -> Option<Found> {
        let row = self.layers[layer as usize];
        let mut head = self.head(key);
        // The bindings made after the open are `current` of the opened
        // table, not part of `next`.
        while head != NONE && head >= row.mark {
            #[cfg(test)]
            super::steps::tick();
            head = self.binders.previous[head as usize];
        }
        self.find_from(key, head, row.older)
    }

    /// The candidates of `key`, innermost first, for
    /// [`Scopes::next_candidate`] (`TycompTbl.find_all`,
    /// compiler/ml/env.ml:202-213); of a module's `table` only those there, each
    /// with `layer` [`NONE`] (the qualified case of `lookup_all_simple`,
    /// 1039-1045). O(1), and for a table one [`Scopes::search`].
    pub fn candidates_of(&self, table: Option<TableId>, key: Key) -> Candidates {
        let (binder, older) = match table {
            Some(_) => (NONE, NONE),
            None => (
                // No head step: every binder of the chain is a candidate and
                // counted as one.
                self.heads.get(key.0 as usize).copied().unwrap_or(NONE),
                self.scopes[self.current as usize].opens,
            ),
        };
        Candidates {
            key,
            binder,
            older,
            table: table.unwrap_or(TableId(NONE)),
            row: table.map_or(NONE, |table| self.search(table, key).unwrap_or(NONE)),
            layer: NONE,
        }
    }

    /// The next candidate: the binders of the key through `previous` and the
    /// members of every visible layer, merged by age (a layer comes before the
    /// binders below its mark). 1 step, plus one [`Scopes::search`] a layer
    /// reached; a caller that stops early pays for no candidate after. No
    /// allocation.
    pub fn next_candidate(&self, candidates: &mut Candidates) -> Option<Found> {
        loop {
            if candidates.row != NONE {
                let (table, row) = (candidates.table, candidates.row);
                let (pool, _) = self.rows(table);
                let member = pool.get(row as usize);
                if member.is_some_and(|member| member.key == candidates.key.0) {
                    #[cfg(test)]
                    super::steps::tick();
                    candidates.row += 1;
                    return Some(Found {
                        item: self.resolved(table, row),
                        layer: candidates.layer,
                    });
                }
                candidates.row = NONE;
            }
            let (binder, layer) = (candidates.binder, candidates.older);
            if layer != NONE {
                let row = self.layers[layer as usize];
                // The layer is younger than the binder: its members first
                // (`components` before `next`, compiler/ml/env.ml:207-213).
                if binder == NONE || row.mark > binder {
                    candidates.table = row.table;
                    candidates.row = self.search(row.table, candidates.key).unwrap_or(NONE);
                    candidates.layer = layer;
                    candidates.older = row.older;
                    continue;
                }
            }
            if binder == NONE {
                return None;
            }
            // `current` before the opened layer: the binder is younger.
            #[cfg(test)]
            super::steps::tick();
            candidates.binder = self.binders.previous[binder as usize];
            return Some(Found {
                item: Resolved::binder(Binder(binder)),
                layer: NONE,
            });
        }
    }

    /// [`Scopes::find`] without what it remembers.
    #[cfg(test)]
    pub fn find_in_every_layer(&self, key: Key) -> Option<Found> {
        self.find_from(
            key,
            self.head(key),
            self.scopes[self.current as usize].opens,
        )
    }

    /// Every candidate of the scope, appended to `out`.
    #[cfg(test)]
    pub fn candidates(&self, key: Key, out: &mut Vec<Found>) {
        let mut candidates = self.candidates_of(None, key);
        out.extend(std::iter::from_fn(|| self.next_candidate(&mut candidates)));
    }

    /// Every candidate of a module's table, appended to `out`.
    #[cfg(test)]
    pub fn candidates_in(&self, table: TableId, key: Key, out: &mut Vec<Found>) {
        let mut candidates = self.candidates_of(Some(table), key);
        out.extend(std::iter::from_fn(|| self.next_candidate(&mut candidates)));
    }

    // ----- R4d: dependencies as member tables -----

    /// Amortized O(strings), a fill: register a unit this worker has not seen, with
    /// `Segment::children.len()` empty slots in `table_index` and one a string in
    /// `segment_names`, and point
    /// `known_units[name]` at it. Returns its index. One `Arc` clone per
    /// worker and unit, never per lookup. Panics at 2^24 units.
    pub fn add_unit(&mut self, name: Name, segment: Arc<Segment>) -> u32 {
        let unit = self.units.len() as u32;
        assert!(unit <= UNIT_MASK, "more than 2^24 units");
        let tables = self.table_index.len() as u32;
        let slots = self.table_index.len() + segment.children.len();
        self.table_index.resize(slots, NONE);
        let strings = self.segment_names.add(&segment);
        let repeats = segment
            .type_declarations
            .iter()
            .any(|row| row.manifest != NONE && row.kind != DeclarationKind::Abstract);
        self.units.push(UnitSlot {
            segment,
            name,
            tables,
            strings,
            repeats,
        });
        self.grow_unit_heads(name);
        self.known_units[name.0 as usize] = unit;
        self.read_stated(unit);
        unit
    }

    /// The constructors and exceptions of a new unit, its modules' too, that state their
    /// result. No step: two loads an item that is a constructor, once a unit and worker,
    /// as `repeats`.
    fn read_stated(&mut self, unit: u32) {
        let segment = self.units[unit as usize].segment.clone();
        let pools = &segment.signature;
        for item in &segment.items {
            if item.kind != ExportKind::Constructor {
                continue;
            }
            let result = if item.payload & EXTENSION_PAYLOAD != 0 {
                pools.extensions[(item.payload & !EXTENSION_PAYLOAD) as usize].result
            } else {
                let member = segment.members[item.payload as usize];
                pools.constructors[member.args as usize].result
            };
            if result != NONE {
                let slot = &self.units[unit as usize];
                let name = self.segment_names.name(&mut self.names, slot, item.name);
                self.states_result(name);
            }
        }
    }

    /// A constructor `name` states its result. Amortized O(1).
    pub fn states_result(&mut self, name: Name) {
        let at = name.0 as usize;
        if self.stated.len() <= at / 32 {
            self.stated.resize(at / 32 + 1, 0);
        }
        self.stated[at / 32] |= 1 << (at % 32);
    }

    /// Whether a constructor of the worker's units states its result. One load.
    #[inline]
    pub fn any_states_result(&self) -> bool {
        !self.stated.is_empty()
    }

    /// `false`: no constructor `name` in scope states its result. `true`: one may.
    /// One load.
    #[inline]
    pub fn may_state_result(&self, name: Name) -> bool {
        let word = self.stated.get(name.0 as usize / 32);
        word.is_some_and(|word| word >> (name.0 % 32) & 1 != 0)
    }

    /// Amortized O(1), no step: make the tables by name cover `name`, growing them
    /// to the name table's size with [`NONE`] (every name is below it).
    fn grow_unit_heads(&mut self, name: Name) {
        if name.0 as usize >= self.unit_heads.len() {
            self.unit_heads.resize(self.names.len() as usize, NONE);
            self.known_units.resize(self.names.len() as usize, NONE);
        }
    }

    /// Amortized O(1), no step: no unit has `name` until [`Scopes::reset`]. The
    /// unit being checked is hidden so from its own code, whatever its source
    /// knows of an earlier one (compiler/ml/env.ml:1094, 1134).
    pub fn hide_unit(&mut self, name: Name) {
        self.grow_unit_heads(name);
        debug_assert!(
            matches!(self.unit_heads[name.0 as usize], NONE | MISSING),
            "found before"
        );
        self.unit_heads[name.0 as usize] = MISSING;
        self.missing_units.push(name);
    }

    /// The index of `segment`, which `name` names: the one this worker has, or a new
    /// one ([`Scopes::add_unit`]). The unit is neither found by its name for that nor
    /// logged as read. O(1).
    pub fn known_unit(&mut self, name: Name, segment: Arc<Segment>) -> u32 {
        self.grow_unit_heads(name);
        let known = self.known_units[name.0 as usize];
        match self.units.get(known as usize) {
            Some(slot) if Arc::ptr_eq(&slot.segment, &segment) => known,
            _ => self.add_unit(name, segment),
        }
    }

    /// 2 steps, one load when this unit asked before (the second is the read
    /// it logs); otherwise one call of `source`, and
    /// [`Scopes::add_unit`] when the worker has not read that segment, or
    /// `MISSING` recorded. `None` when no unit has the name
    /// (`find_pers_struct`, compiler/ml/env.ml:646-691).
    pub fn unit_by_name(&mut self, name: Name, source: &mut dyn UnitSource) -> Option<u32> {
        self.grow_unit_heads(name);
        match self.unit_heads[name.0 as usize] {
            NONE => match source.segment(self.names.text(name)) {
                Some(segment) => {
                    let unit = self.known_unit(name, segment);
                    self.unit_heads[name.0 as usize] = unit;
                    self.read_unit(unit, super::names::READ);
                    Some(unit)
                }
                None => {
                    self.unit_heads[name.0 as usize] = MISSING;
                    self.missing_units.push(name);
                    None
                }
            },
            MISSING => {
                #[cfg(test)]
                super::steps::tick();
                None
            }
            known => {
                #[cfg(test)]
                super::steps::tick();
                self.read_unit(known, super::names::READ);
                Some(known)
            }
        }
    }

    /// The imported table of export table `signature` of `unit`
    /// (`Segment::children[signature]`). 1 step, one load when this worker
    /// imported it before. The first time: one row per export item, n
    /// steps, [`SegmentNames::name`] of each item (1 step more), a stable sort
    /// by key (O(n log n) comparisons), and for each item a scan of its
    /// declaration's attributes for `@deprecated` (`MEMBER_DEPRECATED`).
    /// An item's namespace is its `ExportKind`, and an extension constructor
    /// has a second row in [`Namespace::Extension`], 1 step more; items of one key
    /// keep the segment's order.
    pub fn import_table(&mut self, unit: u32, signature: u32) -> TableId {
        let slot = (self.units[unit as usize].tables + signature) as usize;
        let known = self.table_index[slot];
        if known != NONE {
            #[cfg(test)]
            super::steps::tick();
            return TableId(known | IMPORTED);
        }
        let Scopes {
            names,
            units,
            imported_tables,
            imported_signatures,
            imported_members,
            table_index,
            segment_names,
            ..
        } = self;
        let slot_of_unit = &units[unit as usize];
        let segment = &*slot_of_unit.segment;
        let range = segment.children[signature as usize];
        let first = imported_members.len() as u32;
        imported_members.reserve(range.len as usize);
        for index in range.start..range.start + range.len {
            #[cfg(test)]
            super::steps::tick();
            let item = segment.items[index as usize];
            let name = segment_names.name(names, slot_of_unit, item.name);
            // `ExportKind`'s discriminants are `Namespace`'s.
            imported_members.push(Member {
                key: name.0 << 3 | item.kind as u32,
                target: index,
                origin: unit | deprecated_bit(segment, item),
            });
            if item.kind == ExportKind::Constructor && item.payload & EXTENSION_PAYLOAD != 0 {
                #[cfg(test)]
                super::steps::tick();
                imported_members.push(Member {
                    key: Key::new(name, Namespace::Extension).0,
                    target: index,
                    origin: unit,
                });
            }
        }
        // Stable: items of one key keep the segment's order.
        imported_members[first as usize..].sort_by_key(|member| member.key);
        let id = imported_tables.len() as u32;
        debug_assert!(id < IMPORTED, "more than 2^31 imported tables");
        imported_tables.push(Table {
            first,
            len: imported_members.len() as u32 - first,
            unit,
        });
        imported_signatures.push(signature);
        table_index[slot] = id;
        TableId(id | IMPORTED)
    }

    /// [`SegmentNames::name`] of string `string` of `unit`'s segment, its cost.
    #[inline]
    pub fn segment_name(&mut self, unit: u32, string: u32) -> Name {
        let Scopes {
            names,
            units,
            segment_names,
            ..
        } = self;
        segment_names.name(names, &units[unit as usize], string)
    }

    /// O(1), three loads: the segment and export item a row of
    /// `imported_members` names.
    pub fn item(&self, row: u32) -> (&Segment, &ExportItem) {
        let member = self.imported_members[row as usize];
        let segment = &*self.units[(member.origin & UNIT_MASK) as usize].segment;
        (segment, &segment.items[member.target as usize])
    }
}

/// O(attributes of the item's declaration), no step, no allocation:
/// [`MEMBER_DEPRECATED`] when the declaration an export item names is
/// deprecated, else 0. Constructors and labels get no bit here.
///
/// `Builtin_attributes.check_deprecated` (compiler/ml/builtin_attributes.ml:
/// 61-125) reads the first attribute named `deprecated` of `val_attributes`,
/// `type_attributes`, `md_attributes` or `mtd_attributes`: a plain payload
/// (`@deprecated("why")`, `@deprecated`) is deprecated; the record form is
/// deprecated only when it has a `reason` field that is a string
/// (`deprecated_of_attrs_with_migrate`, lines 68-108), which the segment
/// keeps as a `DeprecatedRow` whose reason is not `Missing`. A reason that
/// raises when read counts as deprecated: the use reports it.
fn deprecated_bit(segment: &Segment, item: ExportItem) -> u32 {
    let pools = &segment.signature;
    let range = match item.kind {
        ExportKind::Value => pools.values[item.payload as usize].attributes,
        ExportKind::Type => pools.type_details[item.payload as usize].attributes,
        ExportKind::Module | ExportKind::ModuleType => {
            pools.modules[item.payload as usize].attributes
        }
        ExportKind::Constructor | ExportKind::Label => return 0,
    };
    let attributes = &pools.attributes[range.start as usize..(range.start + range.len) as usize];
    let Some(attribute) = attributes
        .iter()
        .find(|attribute| segment_bytes(segment, attribute.name) == b"deprecated")
    else {
        return 0;
    };
    match pools.attribute_payloads[attribute.payload as usize] {
        // A module is deprecated without a reason too (`deprecated_of_attrs`,
        // compiler/ml/builtin_attributes.ml:59-62).
        AttributePayloadRow::Deprecated(row)
            if item.kind != ExportKind::Module
                && pools.deprecations[row as usize].reason == SemanticStringValue::Missing =>
        {
            0
        }
        _ => MEMBER_DEPRECATED,
    }
}

/// O(1), no allocation: the bytes of string `index` of a segment's string
/// pool.
fn segment_bytes(segment: &Segment, index: u32) -> &[u8] {
    let range = segment.signature.strings[index as usize];
    &segment.signature.bytes[range.start as usize..(range.start + range.len) as usize]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        macro_rules! sizes {
            ($($ty:ty => $n:expr),* $(,)?) => { $(assert_eq!(std::mem::size_of::<$ty>(), $n, stringify!($ty));)* };
        }
        sizes!(
            Namespace => 1, Key => 4, Binder => 4, BinderKind => 1, Scope => 12,
            TableId => 4, Table => 12, Member => 12, Layer => 12, Open => 20, PathStep => 8,
            ShadowNote => 8, Passed => 16, Resolved => 4, Found => 8, UnitSlot => 24,
            Warning => 16, WarningKind => 1, Frozen => 32, GroupUse => 8,
        );
        // What the walk passes down or stores per node.
        assert!(std::mem::size_of::<Found>() <= 16);
        assert!(std::mem::size_of::<Option<Found>>() <= 16);
    }

    #[test]
    fn keys_and_resolutions_round_trip() {
        let key = Key::new(Name(12345), Namespace::Label);
        assert_eq!(
            (key.name(), key.namespace()),
            (Name(12345), Namespace::Label as u32)
        );
        assert!(Key::new(Name(1), Namespace::Value) < Key::new(Name(1), Namespace::Type));
        use crate::tc::segment::ExportKind;
        for (ns, kind) in [
            (Namespace::Value, ExportKind::Value),
            (Namespace::Type, ExportKind::Type),
            (Namespace::Constructor, ExportKind::Constructor),
            (Namespace::Label, ExportKind::Label),
            (Namespace::Module, ExportKind::Module),
            (Namespace::ModuleType, ExportKind::ModuleType),
        ] {
            assert_eq!(ns as u8, kind as u8);
        }
        assert!(Key::new(Name(1), Namespace::Label) < Key::new(Name(2), Namespace::Value));
        assert_eq!(
            Resolved::binder(Binder(7)).kind(),
            ResolvedKind::Binder(Binder(7))
        );
        assert_eq!(Resolved::import(7).kind(), ResolvedKind::Import(7));
        assert_eq!(Resolved::unit(7).kind(), ResolvedKind::Unit(7));
        assert_eq!(BinderKind::ModuleAlias.namespace(), Namespace::Module);
    }
}
