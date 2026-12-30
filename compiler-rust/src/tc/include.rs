//! The inclusion of one signature in another (`Includemod`, `Includecore`;
//! CHECKER_REWRITE.md 10.27): whether a structure has what a published
//! signature asks for, and where each runtime item of that signature is found
//! in it. Built so far: values, externals, types and exceptions (`same_declaration`), and
//! modules, also an alias of one of the unit or of another, and module types: two are
//! equal when each is included in the other (`check_modtype_equiv`). One of those
//! comparisons declines still: two different signatures, of which the wanted one is not
//! written out in the interface.
//!
//! The types of the wanted signature stand for those of the structure: before
//! anything is compared, the entry of each in `ForeignTypes::slots` gets the type
//! index the structure has for the name (decision 261). What is translated from
//! the signature afterwards names the structure's types, so nothing is
//! substituted and no signature is copied.

use super::bridge::to_old::Externals;
use super::decl::Decls;
use super::expand::{ABBREV, ALIAS, PRIVATE, TypeInfo};
use super::foreign::{Named, Origin, declined, is_deprecated};
use super::graph::{NONE, Ty};
use super::module::Structure;
use super::name_table::Name;
use super::names::{ModulePlace, ModuleTypePlace, TypeTarget};
use super::same_declaration::{Declarations, Have, HaveException, says_deprecated};
use super::scope::{
    Binder, BinderKind, Binders, HIDDEN, Key, Namespace, POSITIVE, Resolved, ResolvedKind, Scopes,
    TableId, UNIT_MASK, UnitSource, WarningKind,
};
use super::segment::{
    EXTENSION_PAYLOAD, ModuleRow, ModuleTypeRow, PathRow, Range, Segment, SignatureKind,
};
use super::unify::Checker;
use super::unit::{Item, Items};
use super::walk::WalkState;
use super::walk::typetexp::AnnotState;
use super::walk::value::arity;
use super::{Declined, Stop};
use crate::fast_hash::AHashMap;
use crate::parse_arena::ParseArena;
use crate::parser::ast::PrimitiveRepr;
use crate::types::decl::{PrimKind, PrimitiveDescription};
use crate::types::external_ffi_types::inclusion_compatible;
use std::sync::Arc;

/// What an inclusion reads and writes: the kernel asks for one too, between two
/// packages, where no walk is on the way. Marks go to `scopes`, links to `c`, types
/// of other units to `st`; the coercion and the error stay in [`Includes`].
pub struct Tables<'a> {
    pub c: &'a mut Checker,
    pub scopes: &'a mut Scopes,
    pub decls: &'a mut Decls,
    pub st: &'a mut AnnotState,
    /// The schemes of its values, and what its modules left.
    pub w: &'a WalkState,
    pub units: &'a mut dyn UnitSource,
    /// The syntax of the unit, for its externals.
    pub arena: &'a ParseArena,
    pub items: Items<'a>,
}

/// The interface of the unit being checked, as it was published, in the unit's own
/// numbering. For nothing else: it is compared once, and no slot of its types is
/// filled before (the unit's own name is hidden while it is checked, `Scopes::hide_unit`,
/// so a type of it that another unit names is not found). `module M: Dep.S` can be
/// compared with one signature twice, and slots may hold its types by then.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Wanted {
    /// An index of `Scopes::units`.
    pub unit: u32,
    /// A row of its `SignaturePools::signatures`.
    pub signature: u32,
}

/// Two signatures that are compared, those of the unit first: 36 bytes. A module of the
/// wanted one that is a signature itself is a row too, before anything is compared,
/// since an item after it can name its types.
#[derive(Clone, Copy)]
struct Level {
    /// The members of the module that is compared; [`NONE`]: the unit, whose scope is
    /// open.
    table: u32,
    /// That module when it is one of another unit: an index of [`Includes::units`], or
    /// [`NONE`], and its row of `SignaturePools::signatures`.
    unit: u32,
    given: u32,
    /// A row of `SignaturePools::signatures`.
    signature: u32,
    /// Its [`Includes::pairs`].
    pairs: Range,
    /// The wanted items that are missing: how many, and the first.
    missing: u32,
    first_missing: u32,
    /// Those of a module type, or of a module in one: compared both ways.
    exact: bool,
    /// Of such: an item of it is not wanted.
    left_over: bool,
    /// Of a module type: it was compared, and told nothing.
    equal: bool,
    /// Of an alias: it leads through a hidden module ([`Includes::leads_through_hidden`]).
    unbound: bool,
}

impl Level {
    fn new(table: u32, signature: u32) -> Level {
        Level {
            table,
            unit: NONE,
            given: NONE,
            signature,
            pairs: Range::default(),
            missing: 0,
            first_missing: NONE,
            exact: false,
            left_over: false,
            equal: false,
            unbound: false,
        }
    }
}

/// The item `name` of `table`, or of the unit for [`NONE`]; a hidden module is none. 1 step,
/// or `Scopes::search`.
fn member_of(
    scopes: &Scopes,
    have: Structure,
    table: u32,
    name: Name,
    namespace: Namespace,
) -> Option<Resolved> {
    let key = Key::new(name, namespace);
    if table == NONE {
        let found = scopes.declared_in(have, key);
        let shown = found.filter(|found| scopes.binders.used[found.0 as usize] & HIDDEN == 0);
        return shown.map(Resolved::binder);
    }
    let table = TableId(table);
    let row = scopes.search(table, key)?;
    Some(scopes.resolved(table, row))
}

/// In [`Includes::pairs`]: the wanted module is an alias.
const WANTED_ALIAS: u32 = NONE - 1;

/// In [`Includes::pairs`]: a module type, and one of the two is a name or abstract.
const NAMED_TYPE: u32 = NONE - 2;

/// In [`Includes::pairs`]: two modules of a module type of which one is an alias.
const ONE_ALIAS: u32 = NONE - 3;

/// How a module or module type of the unit stands to its hidden modules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Behind {
    No,
    /// In one, or one itself.
    Inside,
    /// An alias or a name that leads through one.
    Through,
}

/// The path of a module that no hidden one is on, or none that is an alias or comes before
/// one: what it leads to says the rest.
const SHOWN: u32 = 0;

/// The path of a module in a hidden one, or of that itself, with no alias on it: what is in
/// it is what it declares.
const DIRECT: u32 = 1;

/// A [`Level`] whose items are being compared.
#[derive(Clone, Copy)]
struct Open {
    level: u32,
    /// The pair to do next.
    next: u32,
    /// How many runtime items the module has.
    runtime: u32,
    /// The places of those of another unit's, in [`Includes::given_places`].
    places: Range,
    /// Where its rows begin in [`Includes::rows`].
    first_row: u32,
    /// The wanted side is the one that has the items.
    reverse: bool,
    pass: Pass,
    /// Where those of the module type begin in [`Includes::turned`] and
    /// [`Includes::turned_names`].
    turned: [u32; 2],
}

/// Why a [`Level`] is open. A module type is compared both ways, and `warned` is how many
/// warnings there were before.
#[derive(Clone, Copy)]
enum Pass {
    Module,
    First { warned: u32 },
    Second { warned: u32 },
}

/// An external of the unit or of a module of it: 16 bytes.
#[derive(Clone, Copy)]
struct OwnExternal {
    binder: u32,
    /// The structure it is an item of (`Items::inside`), and which.
    node: u32,
    item: u32,
    /// Its row of `WalkState::arities`.
    arity: u32,
}

/// Another unit whose modules are compared.
struct Given {
    /// Its index of `Scopes::units`.
    unit: u32,
    segment: Arc<Segment>,
}

/// A wanted item and the one that gives it.
#[derive(Clone, Copy)]
struct Pair<'s> {
    segment: &'s Segment,
    unit: u32,
    /// A row of `ordered_items`.
    item: u32,
    have: Side<'s>,
}

/// What gives a wanted item.
#[derive(Clone, Copy)]
enum Side<'s> {
    Own(Binder),
    /// An item of another unit.
    Import(Import<'s>),
}

#[derive(Clone, Copy)]
struct Import<'s> {
    item: Resolved,
    unit: u32,
    segment: &'s Segment,
    /// The declaration, in the pool of its kind.
    row: u32,
}

impl Side<'_> {
    fn item(self) -> Resolved {
        match self {
            Side::Own(binder) => Resolved::binder(binder),
            Side::Import(import) => import.item,
        }
    }
}

impl Import<'_> {
    /// Its types are those of its unit, however the module is reached.
    fn origin(&self) -> Origin {
        Origin {
            unit: self.unit,
            instance: NONE,
        }
    }

    /// [`deprecated`] of it. O(attributes).
    fn deprecated(
        &self,
        scopes: &mut Scopes,
        own: Range,
        segment: &Segment,
        wanted: Range,
        reverse: bool,
    ) {
        let own = is_deprecated(self.segment, own);
        if own != reverse && is_deprecated(segment, wanted) == reverse {
            scopes.warn(WarningKind::DeprecatedInclusion, NONE, self.item.0, 0);
        }
    }
}

/// The member row of `item` and what it names: its unit and the payload. O(1).
fn import_of(scopes: &Scopes, row: u32) -> (u32, u32) {
    let member = scopes.imported_members[row as usize];
    let unit = member.origin & UNIT_MASK;
    let item = scopes.units[unit as usize].segment.items[member.target as usize];
    (unit, item.payload & !EXTENSION_PAYLOAD)
}

/// Warning 3 at the file when `binder` is deprecated and the wanted item, which has
/// `attributes`, is not, or with `reverse` the other way round (`check_deprecated_inclusion`,
/// compiler/ml/builtin_attributes.ml:122-125). O(1), and the attributes of a wanted
/// item whose binder is.
fn deprecated(
    scopes: &mut Scopes,
    binder: Binder,
    segment: &Segment,
    attributes: Range,
    reverse: bool,
) {
    let own = says_deprecated(scopes, binder);
    if own != reverse && is_deprecated(segment, attributes) == reverse {
        scopes.warn(WarningKind::DeprecatedInclusion, NONE, binder.0, 0);
    }
}

/// `t` when item `item` of a signature is the `t#row` of a private row. O(1).
fn row_owner(segment: &Segment, item: u32) -> Option<&str> {
    let row = segment.signature.ordered_items[item as usize];
    let is_abstract = row.kind == SignatureKind::Type
        && segment.type_declarations[row.declaration as usize].manifest == NONE;
    let name = segment.signature.identifiers[row.ident as usize].name;
    is_abstract
        .then(|| segment.text(name).strip_suffix("#row"))
        .flatten()
}

/// Whether module `have` is declared as an alias. O(1).
fn is_alias(scopes: &Scopes, have: Resolved) -> bool {
    match have.kind() {
        ResolvedKind::Binder(binder) => {
            scopes.binders.kind[binder.0 as usize] == BinderKind::ModuleAlias
        }
        ResolvedKind::Import(row) => {
            let (unit, row) = import_of(scopes, row);
            let pools = &scopes.units[unit as usize].segment.signature;
            let module_type = pools.modules[row as usize].module_type;
            matches!(
                pools.module_types[module_type as usize],
                ModuleTypeRow::Alias { .. }
            )
        }
        ResolvedKind::Unit(_) => unreachable!("an item of a module"),
    }
}

/// Whether module type `have` is declared as the name of another. O(1).
fn is_type_name(scopes: &Scopes, have: Resolved) -> bool {
    match have.kind() {
        ResolvedKind::Binder(binder) => {
            scopes.binders.kind[binder.0 as usize] == BinderKind::ModuleTypeName
        }
        ResolvedKind::Import(row) => {
            let (unit, row) = import_of(scopes, row);
            scopes.units[unit as usize].segment.signature.modules[row as usize].module_type != NONE
        }
        ResolvedKind::Unit(_) => unreachable!("an item of a module"),
    }
}

/// What `binder` of the unit is a name of: a module that is an alias, or a module type
/// `T = S`. `None` for one that is written out or abstract, whose payload is a table. No
/// other place reads a payload as what a name leads to. O(1).
fn leads_to(binders: &Binders, binder: u32) -> Option<Resolved> {
    match binders.kind[binder as usize] {
        BinderKind::ModuleAlias | BinderKind::ModuleTypeName => {
            Some(Resolved(binders.payload[binder as usize]))
        }
        _ => None,
    }
}

/// Module type `have` as it is declared, its name not followed: [`NONE`] and its binder, or
/// its unit and the row of `SignaturePools::modules`. O(1).
fn declared_at(scopes: &Scopes, have: Resolved) -> [u32; 2] {
    match have.kind() {
        ResolvedKind::Binder(binder) => [NONE, binder.0],
        ResolvedKind::Import(row) => import_of(scopes, row).into(),
        ResolvedKind::Unit(_) => unreachable!("an item of a module"),
    }
}

/// The module type that the one `at` ([`declared_at`]) is declared as a name of; `None`
/// when it is none, or a name of a unit's. `Scopes::published_place` of the module on the path.
fn named_by(tables: &mut Tables<'_>, at: [u32; 2]) -> Result<Option<[u32; 2]>, Stop> {
    let Tables { scopes, units, .. } = tables;
    let [unit, row] = at;
    if unit == NONE {
        let target = leads_to(&scopes.binders, row);
        return Ok(target.map(|target| declared_at(scopes, target)));
    }
    let pools = &scopes.units[unit as usize].segment.signature;
    let module_type = pools.modules[row as usize].module_type;
    let Some(&ModuleTypeRow::Ident(path)) = pools.module_types.get(module_type as usize) else {
        return Ok(None);
    };
    let (parent, name) = match pools.paths[path as usize] {
        PathRow::Ident(ident) => {
            let item = pools.identifiers[ident as usize].scope;
            let item = pools.ordered_items.get(item as usize);
            return Ok(item.map(|item| [unit, item.declaration]));
        }
        PathRow::Dot { parent, name, .. } => (parent, name),
        PathRow::Apply { .. } => return Err(Stop::Declined(Declined::FunctorApplication)),
    };
    let place = scopes.published_place(unit, parent, &mut **units);
    let place = place.map_err(|error| Stop::Declined(declined(error.kind)))?;
    let (of, signature) = match place {
        ModulePlace::Own(_) | ModulePlace::Hidden(_) => unreachable!("a path of another unit"),
        ModulePlace::Unit(of) => (of, 0),
        ModulePlace::Declared { unit: of, row } => {
            let pools = &scopes.units[of as usize].segment.signature;
            let module_type = pools.modules[row as usize].module_type;
            match pools.module_types[module_type as usize] {
                ModuleTypeRow::Signature(signature) => (of, signature),
                _ => return Err(Stop::Declined(Declined::AbstractModule)),
            }
        }
    };
    let table = scopes.import_table(of, signature);
    let key = Key::new(scopes.segment_name(unit, name), Namespace::ModuleType);
    let found = scopes.search(table, key).expect("its path was followed");
    let found = scopes.resolved(table, found);
    Ok(Some(declared_at(scopes, found)))
}

/// Where the module type `at` ([`declared_at`]) leads to. The cost of
/// `Scopes::module_type_place`. That of a name of the unit itself says [`Includes::place_at`].
fn followed_at(tables: &mut Tables<'_>, at: [u32; 2]) -> Result<ModuleTypePlace, Stop> {
    let Tables { scopes, units, .. } = tables;
    let [unit, row] = at;
    let place = if unit == NONE {
        scopes.module_type_place(Resolved::binder(Binder(row)), &mut **units)
    } else {
        let pools = &scopes.units[unit as usize].segment.signature;
        let module_type = pools.modules[row as usize].module_type;
        let items = match pools.module_types.get(module_type as usize) {
            None => NONE,
            Some(&ModuleTypeRow::Signature(items)) => items,
            Some(&ModuleTypeRow::Ident(path)) => {
                return scopes
                    .published_type_place(unit, path, &mut **units)
                    .map_err(|error| Stop::Declined(declined(error.kind)));
            }
            Some(_) => return Err(Stop::Declined(Declined::ModuleType)),
        };
        Ok(ModuleTypePlace {
            place: ModulePlace::Declared { unit, row },
            items,
        })
    };
    place.map_err(|error| Stop::Declined(declined(error.kind)))
}

/// The type index of type `have`; one of another unit is entered. O(1), or
/// `ForeignTypes::enter`.
fn type_of(tables: &mut Tables<'_>, have: Resolved) -> Result<u32, Stop> {
    let row = match have.kind() {
        ResolvedKind::Binder(binder) => {
            // Of a type.
            return Ok(tables.scopes.binders.payload[binder.0 as usize]);
        }
        ResolvedKind::Import(row) => row,
        ResolvedKind::Unit(_) => unreachable!("an item of a module"),
    };
    let (unit, declaration) = import_of(tables.scopes, row);
    let named = Named {
        target: TypeTarget::Declared { unit, declaration },
        instance: NONE,
    };
    let foreign = &mut tables.st.foreign;
    foreign
        .enter(
            tables.c,
            &mut tables.st.declared,
            tables.scopes,
            tables.units,
            named,
        )
        .map_err(Stop::Declined)
}

/// `ForeignTypes::value`.
fn published_value(tables: &mut Tables<'_>, origin: Origin, value: u32) -> Result<Ty, Stop> {
    tables
        .st
        .foreign
        .value(
            tables.c,
            &mut tables.st.declared,
            tables.scopes,
            tables.units,
            origin,
            value,
        )
        .map_err(Stop::Declined)
}

/// The arity of a published external as its type `ty` has it (`normalize_primitive`).
fn arity_of(tables: &mut Tables<'_>, ty: Ty, own: &PrimitiveDescription) -> Result<i32, Stop> {
    Ok(match arity(tables.c, ty)? {
        Some(arity) => (arity >> 1) as i32,
        None => own.prim_arity,
    })
}

/// What becomes of an item on the way to the wanted signature (`module_coercion`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum How {
    AsIs,
    /// An external that is wanted as a value, with the wanted type
    /// (`Tcoerce_primitive`).
    External(Ty),
    /// A module of which not every item stays in its place: the row of
    /// [`Includes::modules`] with those of the wanted one.
    Module(u32),
    /// An alias that is wanted as a structure (`Tcoerce_alias`): the same row of the module it
    /// leads to, or [`NONE`] when that stays as it is.
    Alias(u32),
}

/// A runtime item of the wanted signature: 20 bytes, in the order of that
/// signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Included {
    /// Its row of `SignaturePools::ordered_items`.
    pub item: u32,
    /// The item of the structure that gives it.
    pub have: Resolved,
    /// The place of that item among the runtime items of its structure;
    /// [`NONE`] for an external, which has none.
    pub position: u32,
    pub how: How,
}

/// Why a structure is not included.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mismatch {
    /// `Missing_field`: how many items are missing, and the first of them, a row of
    /// `ordered_items`. All are one error, before any comparison.
    Missing { count: u32, first: u32 },
    /// `Value_descriptions`: the item and the row of `ordered_items`.
    Value { have: Resolved, item: u32 },
    /// `Type_declarations`: the same; `Includes::declarations` has the differences.
    Type { have: Resolved, item: u32 },
    /// `Extension_constructors`: the same. Its place is the file.
    Exception { have: Resolved, item: u32 },
    /// `Module_types`: an alias is wanted, and the module is no alias or one of another
    /// module; or `Unbound_module_path`, an alias that leads through a hidden module. Its
    /// place is the file.
    Module { have: Resolved, item: u32 },
    /// `Modtype_infos`, for a reason that is no item of it, and `Modtype_permutation`. Its
    /// place is the file.
    ModuleType { have: Resolved, item: u32 },
}

/// What the inclusions of a unit found, and their scratch.
#[derive(Default)]
pub struct Includes {
    /// The coercion. While items are compared, the rows of each open level.
    pub rows: Vec<Included>,
    /// The rows of the modules that change ([`How::Module`]), and the run of each.
    pub inner: Vec<Included>,
    pub modules: Vec<Range>,
    /// Whether it changes nothing (`simplify_structure_coercion`,
    /// compiler/ml/includemod.ml:172-180).
    pub identity: bool,
    /// Written with the `Stop::Error` of an inclusion.
    pub mismatch: Option<Mismatch>,
    /// It is below a module: one item of a signature inside.
    pub in_module: bool,
    levels: Vec<Level>,
    open: Vec<Open>,
    /// Each wanted item with what gives it, in order, and the level of a module, or
    /// [`WANTED_ALIAS`].
    pairs: Vec<(u32, Resolved, u32)>,
    /// By row of `SignaturePools::modules` of the wanted unit: the [`Resolved`] it is
    /// paired with.
    paired_modules: Vec<u32>,
    /// The wanted unit.
    unit: u32,
    /// The types whose rows say what the wanted declarations do, and what they said.
    turned: Vec<(u32, TypeInfo)>,
    /// The module types that are compared the other way, as [`declared_at`] has them, and
    /// the wanted row of each. Sorted for one module type.
    turned_names: Vec<([u32; 2], u32)>,
    /// The units of the levels of other units' modules.
    units: Vec<Given>,
    /// Of each level that is such a module, once it was open: its runtime items by kind
    /// and declaration, and the place of each.
    given_places: Vec<[u32; 3]>,
    /// The unit's first binder.
    first: u32,
    /// By binder, from the unit's first on, how it stands to the hidden modules of the unit;
    /// empty for a unit without one. [`Includes::hide`].
    behind: Vec<Behind>,
    /// The types that are abstract meanwhile, and what they were.
    hidden_rows: Vec<(u32, TypeInfo)>,
    /// By instance: the path at which its module stops, or [`SHOWN`].
    stopped: Vec<u32>,
    /// The paths that stop at a hidden module, numbered above [`DIRECT`]: the path before the last
    /// component, and the unit and declaration of that. The first is an alias.
    hidden_paths: AHashMap<(u32, [u32; 2]), u32>,
    /// By binder, from the unit's first on: its place among the runtime items of its
    /// structure, or [`NONE`].
    positions: Vec<u32>,
    /// Scratch: the runtime items of a module.
    places: Vec<u32>,
    /// The externals of the unit and its modules by binder, listed for the first that the
    /// signature has as one too.
    externals: Vec<OwnExternal>,
    /// The comparison of the last two declarations.
    pub declarations: Declarations,
}

impl Includes {
    /// Forget the unit. O(1) a pool. The pattern names every field.
    pub fn reset(&mut self) {
        let Includes {
            rows,
            inner,
            modules,
            identity,
            mismatch,
            in_module,
            levels,
            open,
            pairs,
            paired_modules,
            unit,
            turned,
            turned_names,
            units,
            given_places,
            first,
            behind,
            hidden_rows,
            stopped,
            hidden_paths,
            positions,
            places,
            externals,
            declarations,
        } = self;
        rows.clear();
        inner.clear();
        modules.clear();
        *identity = false;
        *mismatch = None;
        *in_module = false;
        levels.clear();
        open.clear();
        pairs.clear();
        paired_modules.clear();
        *unit = 0;
        turned.clear();
        turned_names.clear();
        units.clear();
        given_places.clear();
        *first = 0;
        behind.clear();
        debug_assert!(hidden_rows.is_empty(), "shown again");
        stopped.clear();
        hidden_paths.clear();
        positions.clear();
        places.clear();
        externals.clear();
        declarations.reset();
    }

    /// Whether `have`, the structure whose scope is the current one, is included in
    /// `want` (`signatures`, compiler/ml/includemod.ml:280-383).
    ///
    /// The order is OCaml's: every wanted item is looked up, and those that are
    /// missing are one error; then the items are compared in the order of the
    /// WANTED signature, and the first that differs is the error. The order
    /// decides verdicts, because a comparison gives a weak variable of the
    /// structure the type that is wanted. A module is one item: what it misses is told
    /// when it is reached.
    ///
    /// Cost: 1 step a binding of the structure and a member of a module compared, which are
    /// sorted, 2 an item of the signature and one name interned; for a type `Declarations::include`, for a value `ForeignTypes::value` and
    /// `Checker::moregeneral`.
    pub fn include(
        &mut self,
        tables: &mut Tables<'_>,
        have: Structure,
        want: Wanted,
    ) -> Result<(), Stop> {
        self.reset();
        self.first = have.first;
        self.hide(tables);
        let answer = self.include_shown(tables, have, want);
        self.show(tables.c);
        answer
    }

    /// [`Includes::include`] once nothing leads through a hidden module.
    fn include_shown(
        &mut self,
        tables: &mut Tables<'_>,
        have: Structure,
        want: Wanted,
    ) -> Result<(), Stop> {
        self.pair(tables, have, want)?;
        self.positions
            .resize((tables.scopes.binders.len() - have.first) as usize, NONE);
        let segment = tables.scopes.units[want.unit as usize].segment.clone();
        let units = std::mem::take(&mut self.units);
        self.enter(tables, have, &units, 0, false, Pass::Module)?;
        while let Some(open) = self.open.last_mut() {
            let level = self.levels[open.level as usize];
            if open.next == level.pairs.start + level.pairs.len {
                let warned = tables.scopes.warnings.len() as u32;
                if let Some((level, reverse, pass)) = self.finish(tables, warned)? {
                    self.enter(tables, have, &units, level, reverse, pass)?;
                }
                continue;
            }
            let reverse = open.reverse;
            let (item, resolved, inner) = self.pairs[open.next as usize];
            open.next += 1;
            let side = match resolved.kind() {
                ResolvedKind::Binder(binder) => Side::Own(binder),
                ResolvedKind::Import(row) => {
                    let (unit, row) = import_of(tables.scopes, row);
                    Side::Import(Import {
                        item: resolved,
                        unit,
                        segment: &units[level.unit as usize].segment,
                        row,
                    })
                }
                ResolvedKind::Unit(_) => unreachable!("an item of a module"),
            };
            let pair = Pair {
                segment: &segment,
                unit: want.unit,
                item,
                have: side,
            };
            let row = segment.signature.ordered_items[item as usize];
            if row.kind == SignatureKind::ModuleType {
                let warned = tables.scopes.warnings.len() as u32;
                self.told(tables, pair, row.declaration, reverse);
                if inner == NAMED_TYPE {
                    self.named_type(tables, pair, row.declaration, reverse)?;
                } else if !self.levels[inner as usize].equal {
                    self.enter(tables, have, &units, inner, reverse, Pass::First { warned })?;
                }
                continue;
            }
            if inner == NONE {
                self.compare(tables, pair, reverse)?;
                continue;
            }
            // `module_declarations` (compiler/ml/includemod.ml:412-420).
            #[cfg(test)]
            super::steps::tick();
            let module = segment.signature.modules[row.declaration as usize];
            self.told(tables, pair, row.declaration, reverse);
            if inner == ONE_ALIAS {
                let have = resolved;
                return Err(self.refuse(Mismatch::Module { have, item }));
            }
            if inner == WANTED_ALIAS && reverse {
                continue;
            }
            if inner == WANTED_ALIAS {
                self.same_module(tables, pair, module.module_type)?;
                self.rows.push(Included {
                    item,
                    have: resolved,
                    position: self.position(tables.scopes, resolved),
                    how: How::AsIs,
                });
                continue;
            }
            self.enter(tables, have, &units, inner, reverse, Pass::Module)?;
        }
        Ok(())
    }

    /// Nothing leads through a hidden module of the unit (`rescript_hide`,
    /// compiler/ml/typemod.ml:58) while the unit is compared: OCaml compares in the
    /// environment of the signature, which does not have it (compiler/ml/includemod.ml:280).
    /// A type in one is abstract until [`Includes::show`], and so is one spelled through an
    /// alias that is one or is in one; [`Includes::behind`] says it of modules and module
    /// types.
    ///
    /// Cost: O(1) for a unit without a hidden module. Else 1 step a binder, an instance and a
    /// type spelled through an alias.
    fn hide(&mut self, tables: &mut Tables<'_>) {
        let hidden = &tables.scopes.hidden_modules;
        if hidden.is_empty() {
            return;
        }
        let binders = &tables.scopes.binders;
        // The binders in each, with its own last. Of those in one another the outermost.
        let mut runs: Vec<[u32; 2]> = Vec::new();
        for &Binder(module) in hidden {
            #[cfg(test)]
            super::steps::tick();
            let first = match binders.kind[module as usize] {
                BinderKind::Module => {
                    // It is written out: no unit with a functor of its own is built (R6d).
                    let table = binders.payload[module as usize];
                    let structures = &tables.w.ended.structures;
                    let at = structures.partition_point(|row| row.table.0 < table);
                    structures[at].first_binder
                }
                _ => module,
            };
            while runs.last().is_some_and(|inner| inner[0] >= first) {
                runs.pop();
            }
            runs.push([first, module]);
        }
        let unit = binders.len() as usize - self.first as usize;
        self.behind.resize(unit, Behind::No);
        for [first, module] in runs {
            for binder in first..=module {
                #[cfg(test)]
                super::steps::tick();
                self.behind[(binder - self.first) as usize] = Behind::Inside;
            }
        }
        // A path comes after those of the modules on it, as they are written.
        let foreign = &tables.st.foreign;
        for row in &foreign.instances.instances {
            #[cfg(test)]
            super::steps::tick();
            let around = match row.outer {
                NONE => SHOWN,
                outer => self.stopped[outer as usize],
            };
            let module = foreign.instances.modules[row.module as usize];
            let own = module.unit == NONE;
            let stopped = if around > DIRECT {
                self.hidden_path(around, [module.unit, module.item])
            } else if own {
                self.stops_module(binders, tables.w, module.item)
            } else {
                SHOWN
            };
            self.stopped.push(stopped);
        }
        let mut types: Vec<(u32, u32)> = Vec::new();
        for at in 0..self.behind.len() {
            #[cfg(test)]
            super::steps::tick();
            let binder = self.first + at as u32;
            if self.behind[at] == Behind::Inside {
                if binders.kind[binder as usize] == BinderKind::Type {
                    types.push((binders.payload[binder as usize], NONE));
                }
            } else if let Some(target) = leads_to(binders, binder)
                && (self.leads_through_hidden(target) || self.written(tables.w, binder) != SHOWN)
            {
                self.behind[at] = Behind::Through;
            }
        }
        // The first type of a path, by the path.
        let mut first: AHashMap<u32, u32> = AHashMap::default();
        let own = foreign.own.rows.iter();
        let own = own.map(|row| (row.instance, [NONE, row.declared], row.type_index));
        let other = foreign.rows.iter();
        let other = other.map(|row| (row.instance, [row.unit, row.declaration], row.type_index));
        for (instance, declared, type_index) in own.chain(other) {
            #[cfg(test)]
            super::steps::tick();
            let around = match instance {
                NONE => SHOWN,
                instance => self.stopped[instance as usize],
            };
            if around != SHOWN {
                let one = match around {
                    DIRECT => declared[1],
                    _ => {
                        let path = self.hidden_path(around, declared);
                        *first.entry(path).or_insert(type_index)
                    }
                };
                types.push((type_index, if one == type_index { NONE } else { one }));
            }
        }
        for (at, same) in types {
            let row = &mut tables.c.types.rows[at as usize];
            self.hidden_rows.push((at, *row));
            row.manifest = same;
            row.flags &= !(ABBREV | PRIVATE | ALIAS);
            if same != NONE {
                row.flags |= ALIAS;
            }
        }
        if !self.hidden_rows.is_empty() {
            tables.c.cleanup_abbrev();
        }
    }

    /// Where the path stops that the alias `binder`, or the modules in the path that the name
    /// of a module type `binder`, is written with: a row of [`Includes::stopped`], [`SHOWN`]
    /// when no alias is on it. One binary search.
    fn written(&self, w: &WalkState, binder: u32) -> u32 {
        let names = &w.alias_names;
        let at = names.binary_search_by_key(&binder, |row| row.0);
        at.map_or(SHOWN, |at| self.stopped[names[at].1 as usize])
    }

    /// Where the path of module `binder` of the unit stops, that no path comes before. One
    /// binary search.
    fn stops_module(&mut self, binders: &Binders, w: &WalkState, binder: u32) -> u32 {
        let target = leads_to(binders, binder);
        if self.is_inside(binder) {
            return match target {
                Some(_) => self.hidden_path(SHOWN, [NONE, binder]),
                None => DIRECT,
            };
        }
        let written = self.written(w, binder);
        if written != SHOWN {
            return written;
        }
        match target {
            // An alias would be on the path as it is written.
            Some(target) if self.leads_through_hidden(target) => DIRECT,
            _ => SHOWN,
        }
    }

    /// The path of `item`, a unit and what it declares, in the module of path `around`.
    /// Amortized O(1).
    fn hidden_path(&mut self, around: u32, item: [u32; 2]) -> u32 {
        let around = if around == DIRECT { SHOWN } else { around };
        let next = self.hidden_paths.len() as u32 + DIRECT + 1;
        *self.hidden_paths.entry((around, item)).or_insert(next)
    }

    /// Whether `binder` is a hidden module of the unit, or in one. O(1).
    fn is_inside(&self, binder: u32) -> bool {
        self.behind[(binder - self.first) as usize] == Behind::Inside
    }

    /// The end of [`Includes::hide`]. An expansion that was kept meanwhile is one still: a
    /// type of two spellings leads to its first. 1 step a type.
    fn show(&mut self, c: &mut Checker) {
        for (at, row) in self.hidden_rows.drain(..) {
            #[cfg(test)]
            super::steps::tick();
            c.types.rows[at as usize] = row;
        }
    }

    /// Whether the module or module type `binder` is in a hidden module, or leads through
    /// one: `Env.normalize_path` stops there (compiler/ml/env.ml:991-1019). O(1).
    fn is_behind(&self, binder: u32) -> bool {
        let at = binder.checked_sub(self.first);
        let behind = at.and_then(|at| self.behind.get(at as usize));
        behind.is_some_and(|&behind| behind != Behind::No)
    }

    /// [`Includes::is_behind`] of a module that is compared.
    fn leads_through_hidden(&self, have: Resolved) -> bool {
        matches!(have.kind(), ResolvedKind::Binder(have) if self.is_behind(have.0))
    }

    /// Where module type `binder` of the unit stops, a name that is [`Includes::is_behind`]:
    /// its path, when that goes through a hidden module as it is written, and no other name
    /// comes before that. Two are one when the aliases on them that are shown lead to one
    /// (`Env.normalize_path_prefix None`, compiler/ml/includemod.ml:270). One binary search.
    fn stops_at(&mut self, tables: &Tables<'_>, binder: u32) -> Option<u32> {
        if !self.is_behind(binder) {
            return None;
        }
        let target = leads_to(&tables.scopes.binders, binder)?;
        let around = self.written(tables.w, binder);
        let item = declared_at(tables.scopes, target);
        let stops = around != SHOWN || item[0] == NONE && self.is_inside(item[1]);
        stops.then(|| self.hidden_path(around, item))
    }

    /// Two aliases (compiler/ml/includemod.ml:204-228): whether they lead to one module. A
    /// structure of the unit itself is none, but one inside of a module is an alias of itself
    /// (`strengthen_decl`, compiler/ml/mtype.ml:93-97). `wanted` is a row of
    /// `SignaturePools::module_types`. Cost: `Scopes::module_place` of both.
    fn same_module(
        &mut self,
        tables: &mut Tables<'_>,
        pair: Pair<'_>,
        wanted: u32,
    ) -> Result<(), Stop> {
        let item = pair.item;
        let own = pair.have.item();
        let row = pair.segment.signature.module_types[wanted as usize];
        let ModuleTypeRow::Alias { path, .. } = row else {
            unreachable!("`WANTED_ALIAS`")
        };
        let is_alias = self.open.len() > 1 || is_alias(tables.scopes, own);
        let same = is_alias && !self.leads_through_hidden(own) && {
            let Tables { scopes, units, .. } = tables;
            let have = scopes.module_place(own, &mut **units);
            let want = scopes.published_place(pair.unit, path, &mut **units);
            let want = match want {
                // A module of the wanted signature is the one the unit has for it.
                Ok(ModulePlace::Declared { unit, row }) if unit == pair.unit => {
                    let own = self.paired_modules[row as usize];
                    debug_assert_ne!(own, NONE, "the alias comes after its module");
                    scopes.module_place(Resolved(own), &mut **units)
                }
                want => want,
            };
            let place = |place: Result<ModulePlace, _>| {
                place.map_err(|error: super::names::PathError| Stop::Declined(declined(error.kind)))
            };
            place(have)? == place(want)?
        };
        match same {
            true => Ok(()),
            false => Err(self.refuse(Mismatch::Module { have: own, item })),
        }
    }

    /// Warning 3 of the module or module type `pair`, whose wanted one is `modules` row
    /// `wanted`, and its use. O(attributes).
    fn told(&mut self, tables: &mut Tables<'_>, pair: Pair<'_>, wanted: u32, reverse: bool) {
        let wanted = pair.segment.signature.modules[wanted as usize].attributes;
        match pair.have {
            Side::Own(binder) => {
                deprecated(tables.scopes, binder, pair.segment, wanted, reverse);
                tables.scopes.mark_used(binder);
            }
            Side::Import(import) => {
                let own = import.segment.signature.modules[import.row as usize].attributes;
                import.deprecated(tables.scopes, own, pair.segment, wanted, reverse);
            }
        }
    }

    /// `modtype_infos` (compiler/ml/includemod.ml:410-424) when one of the two is a name or
    /// abstract. Any is included in one that is abstract, and that in itself alone; two
    /// names are equal when they lead to one module type. `declaration` is the wanted row
    /// of `SignaturePools::modules`. Cost: [`Includes::place_at`] of both.
    fn named_type(
        &mut self,
        tables: &mut Tables<'_>,
        pair: Pair<'_>,
        declaration: u32,
        reverse: bool,
    ) -> Result<(), Stop> {
        let (item, own) = (pair.item, pair.have.item());
        let pools = &pair.segment.signature;
        let module_type = pools.modules[declaration as usize].module_type;
        let have = self.place_at(tables, declared_at(tables.scopes, own))?;
        let refused = Mismatch::ModuleType { have: own, item };
        if reverse {
            // Nothing is asked by one that is abstract. One that is written out was found
            // equal the other way, but to a name that is abstract by the wanted names.
            let same = match is_type_name(tables.scopes, own) {
                true => self.leads_back(tables, own, declaration)?,
                false => have.items == NONE || self.wanted_name(tables, declaration)?.items != NONE,
            };
            return match same {
                true => Ok(()),
                false => Err(self.refuse(refused)),
            };
        }
        if module_type == NONE {
            return Ok(());
        }
        let ModuleTypeRow::Ident(path) = pools.module_types[module_type as usize] else {
            // It is written out, and the other is abstract.
            return Err(self.refuse(refused));
        };
        let Tables { scopes, units, .. } = tables;
        let want = scopes.published_type_place(pair.unit, path, &mut **units);
        let want = want.map_err(|error| Stop::Declined(declined(error.kind)))?;
        let want = match want.place {
            // A module type of the wanted signature is the one the unit has for it.
            ModulePlace::Declared { unit, row } if unit == pair.unit => {
                let own = self.paired_modules[row as usize];
                debug_assert_ne!(own, NONE, "the name comes after its module type");
                self.place_at(tables, declared_at(tables.scopes, Resolved(own)))?
            }
            _ => want,
        };
        if have == want {
            return Ok(());
        }
        if have.items == NONE || want.items == NONE {
            return Err(self.refuse(refused));
        }
        Err(Stop::Declined(Declined::ModuleType))
    }

    /// The types of level `root`, of a module type, and of the modules in it say what the
    /// wanted declarations do: reversed, these are the ones OCaml has in its environment
    /// (`signatures`, compiler/ml/includemod.ml:280). `type u; type t = u` is `type t; type
    /// u = t` when `t` leads to `u` there. A private row ends in a
    /// `t#row` of its own then, also when the unit has a name of another one for it.
    ///
    /// Cost: 1 step an item, `ForeignTypes::restate` a type, and a sort.
    fn turn(&mut self, tables: &mut Tables<'_>, root: u32) -> Result<(), Stop> {
        let segment = tables.scopes.units[self.unit as usize].segment.clone();
        let (mut types, mut rows) = (Vec::new(), Vec::new());
        let (start, first) = (self.turned.len(), self.turned_names.len());
        let mut levels = vec![root];
        while let Some(at) = levels.pop() {
            let pairs = self.levels[at as usize].pairs;
            for at in pairs.start..pairs.start + pairs.len {
                #[cfg(test)]
                super::steps::tick();
                let (item, have, inner) = self.pairs[at as usize];
                let declaration = segment.signature.ordered_items[item as usize].declaration;
                match segment.signature.ordered_items[item as usize].kind {
                    SignatureKind::Type => {
                        let own = type_of(tables, have)?;
                        match row_owner(&segment, item) {
                            Some(_) => {
                                let foreign = &tables.st.foreign;
                                let end = foreign.new_row(
                                    tables.c,
                                    tables.scopes,
                                    self.unit,
                                    declaration,
                                );
                                rows.push((declaration, end));
                            }
                            None => types.push((own, declaration)),
                        }
                    }
                    // One that is no alias.
                    SignatureKind::Module if inner < ONE_ALIAS => levels.push(inner),
                    SignatureKind::ModuleType => {
                        let name = (declared_at(tables.scopes, have), declaration);
                        self.turned_names.push(name);
                    }
                    _ => {}
                }
            }
        }
        self.turned_names[first..].sort_unstable();
        let foreign = &mut tables.st.foreign;
        // Nothing but the declaration of its type names a `t#row`, and that is compared with
        // whatever it ends in: they are not put back.
        for &(declaration, end) in &rows {
            foreign.stand_in(self.unit, declaration, end);
        }
        if !rows.is_empty() {
            foreign.forget_paths();
        }
        for (own, declaration) in types {
            self.turned.push((own, tables.c.types.rows[own as usize]));
            foreign
                .restate(
                    tables.c,
                    &mut tables.st.declared,
                    tables.scopes,
                    tables.units,
                    [self.unit, declaration],
                    own,
                )
                .map_err(Stop::Declined)?;
        }
        let c = &mut *tables.c;
        for &(own, _) in &self.turned[start..] {
            c.types.mark_rows(
                own as usize..own as usize + 1,
                &c.g.template_nodes,
                &c.g.template_lists,
                &c.g.template_pools,
                &c.extras.descriptors,
            );
        }
        c.cleanup_abbrev();
        Ok(())
    }

    /// The rows of [`Includes::turn`] since `from` say again what the unit does. 1 step a
    /// type.
    fn turn_back(&mut self, c: &mut Checker, from: [u32; 2]) {
        for (own, info) in self.turned.drain(from[0] as usize..) {
            #[cfg(test)]
            super::steps::tick();
            c.types.rows[own as usize] = info;
        }
        self.turned_names.truncate(from[1] as usize);
        c.cleanup_abbrev();
    }

    /// Where the module type `at` ([`declared_at`]) leads to, which is nowhere through a
    /// hidden module. One that is written out in a hidden module is itself: only a module that
    /// leads there has it, which is missing and told so after this. The cost of
    /// [`followed_at`], and 1 step a name of the unit on the way with [`Includes::stops_at`].
    fn place_at(&mut self, tables: &mut Tables<'_>, at: [u32; 2]) -> Result<ModuleTypePlace, Stop> {
        let [unit, mut binder] = at;
        if unit != NONE || !self.is_behind(binder) {
            return followed_at(tables, at);
        }
        loop {
            #[cfg(test)]
            super::steps::tick();
            if let Some(path) = self.stops_at(tables, binder) {
                return Ok(ModuleTypePlace {
                    place: ModulePlace::Hidden(path),
                    items: NONE,
                });
            }
            match leads_to(&tables.scopes.binders, binder).map(Resolved::kind) {
                Some(ResolvedKind::Binder(next)) => binder = next.0,
                _ => return followed_at(tables, [NONE, binder]),
            }
        }
    }

    /// Whether the module type `at` ([`declared_at`]) is a name that goes through a hidden
    /// module as it is written. [`Includes::stops_at`].
    fn stops(&mut self, tables: &Tables<'_>, at: [u32; 2]) -> bool {
        at[0] == NONE && self.stops_at(tables, at[1]).is_some()
    }

    /// Reversed, whether the module type `own` of the unit, a name, leads to its wanted one,
    /// `modules` row `declaration`, by what the wanted names say. Two that are written out
    /// were found equal the other way. Cost: 1 step a name on the way, each with a binary
    /// search, and `Scopes::published_type_place`.
    fn leads_back(
        &mut self,
        tables: &mut Tables<'_>,
        own: Resolved,
        declaration: u32,
    ) -> Result<bool, Stop> {
        let mut at = declared_at(tables.scopes, own);
        let stops = self.stops(tables, at);
        if !stops {
            match named_by(tables, at)? {
                Some(next) => at = next,
                None => return Ok(true),
            }
        }
        let have = loop {
            // Its own path, whatever the wanted one of its name is.
            if stops {
                break self.place_at(tables, at)?;
            }
            #[cfg(test)]
            super::steps::tick();
            if let Some(row) = self.turned_name(at) {
                break self.wanted_name(tables, row)?;
            }
            let next = match self.stops(tables, at) {
                true => None,
                false => named_by(tables, at)?,
            };
            match next {
                Some(next) => at = next,
                None => break self.place_at(tables, at)?,
            }
        };
        let want = self.wanted_name(tables, declaration)?;
        Ok(have.place == want.place || have.items != NONE && want.items != NONE)
    }

    /// The wanted row of the module type `at` of the one that is compared the other way.
    /// One binary search.
    fn turned_name(&self, at: [u32; 2]) -> Option<u32> {
        let open = self.open.last().expect("it is open");
        let names = &self.turned_names[open.turned[1] as usize..];
        let found = names.binary_search_by_key(&at, |name| name.0).ok()?;
        Some(names[found].1)
    }

    /// Where the wanted module type `row` leads to by the wanted names: outside of the
    /// module type that is compared, to what the unit has for it.
    fn wanted_name(&mut self, tables: &mut Tables<'_>, row: u32) -> Result<ModuleTypePlace, Stop> {
        let found = followed_at(tables, [self.unit, row])?;
        let ModulePlace::Declared { unit, row } = found.place else {
            return Ok(found);
        };
        if unit != self.unit {
            return Ok(found);
        }
        let own = Resolved(self.paired_modules[row as usize]);
        let at = declared_at(tables.scopes, own);
        match self.turned_name(at) {
            Some(_) => Ok(found),
            None => self.place_at(tables, at),
        }
    }

    /// Start to compare level `at`: all its missing items are one error.
    fn enter(
        &mut self,
        tables: &mut Tables<'_>,
        have: Structure,
        units: &[Given],
        at: u32,
        reverse: bool,
        pass: Pass,
    ) -> Result<(), Stop> {
        let level = self.levels[at as usize];
        if level.unbound {
            let open = self.open.last().expect("an alias is in the unit");
            let (item, have, _) = self.pairs[open.next as usize - 1];
            return Err(self.refuse(Mismatch::Module { have, item }));
        }
        if level.missing != 0 {
            let stop = self.refuse(Mismatch::Missing {
                count: level.missing,
                first: level.first_missing,
            });
            self.in_module = at != 0;
            return Err(stop);
        }
        if level.left_over {
            let open = self.open.last().expect("a module type is in the unit");
            let (item, have, _) = self.pairs[open.next as usize - 1];
            return Err(self.refuse(Mismatch::ModuleType { have, item }));
        }
        let start = self.given_places.len() as u32;
        let runtime = match units.get(level.unit as usize) {
            None => self.place(tables, have, level.table),
            Some(given) => self.place_given(&given.segment, level.given),
        };
        let len = self.given_places.len() as u32 - start;
        let outer = self.open.last().map_or([0; 2], |open| open.turned);
        let turned = match pass {
            Pass::Module => outer,
            _ => [self.turned.len() as u32, self.turned_names.len() as u32],
        };
        if reverse && !matches!(pass, Pass::Module) {
            self.turn(tables, at)?;
        }
        self.open.push(Open {
            level: at,
            next: level.pairs.start,
            runtime,
            places: Range { start, len },
            first_row: self.rows.len() as u32,
            reverse,
            pass,
            turned,
        });
        Ok(())
    }

    /// The items of the innermost level are included. What each row of a module says is
    /// moved once. The answer: a level to compare the other way. `warned` is how many
    /// warnings there are.
    fn finish(
        &mut self,
        tables: &mut Tables<'_>,
        warned: u32,
    ) -> Result<Option<(u32, bool, Pass)>, Stop> {
        let open = self.open.pop().expect("it is open");
        if open.reverse && !matches!(open.pass, Pass::Module) {
            self.turn_back(tables.c, open.turned);
        }
        let scopes = &*tables.scopes;
        let first = open.first_row as usize;
        let rows = &self.rows[first..];
        let in_place =
            |(at, row): (usize, &Included)| row.how == How::AsIs && row.position == at as u32;
        let identity = open.runtime as usize == rows.len() && rows.iter().enumerate().all(in_place);
        let Some(outer) = self.open.last() else {
            self.identity = identity;
            return Ok(None);
        };
        let (item, have, _) = self.pairs[outer.next as usize - 1];
        if self.levels[open.level as usize].exact {
            return self.finish_exact(scopes, open, identity, warned);
        }
        let changed = match identity {
            true => {
                self.rows.truncate(first);
                NONE
            }
            false => {
                let start = self.inner.len() as u32;
                self.inner.extend(self.rows.drain(first..));
                let len = self.inner.len() as u32 - start;
                self.modules.push(Range { start, len });
                self.modules.len() as u32 - 1
            }
        };
        let how = match (is_alias(scopes, have), changed) {
            (true, changed) => How::Alias(changed),
            (_, NONE) => How::AsIs,
            (_, changed) => How::Module(changed),
        };
        let position = self.position(scopes, have);
        self.rows.push(Included {
            item,
            have,
            position,
            how,
        });
        Ok(None)
    }

    /// [`Includes::finish`] of `open`, a level of a module type: the runtime items of both
    /// have one order, or it is `Modtype_permutation`.
    fn finish_exact(
        &mut self,
        scopes: &Scopes,
        open: Open,
        identity: bool,
        now: u32,
    ) -> Result<Option<(u32, bool, Pass)>, Stop> {
        let outer = self.open.last().expect("a module type is in the unit");
        let (item, have, _) = self.pairs[outer.next as usize - 1];
        self.rows.truncate(open.first_row as usize);
        if !open.reverse && !identity {
            let stop = self.refuse(Mismatch::ModuleType { have, item });
            self.in_module = true;
            return Err(stop);
        }
        match open.pass {
            Pass::First { warned } => {
                let next = (open.level, !open.reverse, Pass::Second { warned });
                return Ok(Some(next));
            }
            // Compared again it would tell nothing either.
            Pass::Second { warned } => self.levels[open.level as usize].equal = now == warned,
            Pass::Module if !open.reverse => self.rows.push(Included {
                item,
                have,
                position: self.position(scopes, have),
                how: How::AsIs,
            }),
            Pass::Module => {}
        }
        Ok(None)
    }

    /// The place of an item of the innermost level, or [`NONE`]. O(1), or a binary search
    /// in a module of another unit.
    fn position(&self, scopes: &Scopes, have: Resolved) -> u32 {
        let row = match have.kind() {
            ResolvedKind::Binder(binder) => {
                return self.positions[(binder.0 - self.first) as usize];
            }
            ResolvedKind::Import(row) => row,
            ResolvedKind::Unit(_) => unreachable!("an item of a module"),
        };
        let kind = match Key(scopes.imported_members[row as usize].key).namespace() {
            kind if kind == Namespace::Value as u32 => SignatureKind::Value,
            kind if kind == Namespace::Extension as u32 => SignatureKind::Extension,
            _ => SignatureKind::Module,
        };
        let (_, declaration) = import_of(scopes, row);
        let places = self.open.last().expect("it is open").places;
        let places = &self.given_places[places.start as usize..][..places.len as usize];
        let wanted = [kind as u32, declaration];
        match places.binary_search_by(|row| row[..2].cmp(&wanted)) {
            Ok(at) => places[at][2],
            Err(_) => NONE,
        }
    }

    /// [`Includes::place`] of signature `signature` of another unit. 1 step an item, and a
    /// sort.
    fn place_given(&mut self, segment: &Segment, signature: u32) -> u32 {
        let pools = &segment.signature;
        let items = pools.signatures[signature as usize];
        let first = self.given_places.len();
        let mut runtime = 0;
        for row in &pools.ordered_items[items.start as usize..][..items.len as usize] {
            #[cfg(test)]
            super::steps::tick();
            let has_a_place = match row.kind {
                SignatureKind::Value => pools.values[row.declaration as usize].primitive == NONE,
                SignatureKind::Extension | SignatureKind::Module => true,
                SignatureKind::Type | SignatureKind::ModuleType => false,
                SignatureKind::Class | SignatureKind::ClassType => {
                    unreachable!("ReScript has no classes")
                }
            };
            if has_a_place {
                self.given_places
                    .push([row.kind as u32, row.declaration, runtime]);
                runtime += 1;
            }
        }
        self.given_places[first..].sort_unstable();
        runtime
    }

    /// The error of the innermost level. O(1).
    #[cold]
    fn refuse(&mut self, mismatch: Mismatch) -> Stop {
        self.mismatch = Some(mismatch);
        self.in_module = self.open.len() > 1;
        Stop::Error
    }

    /// The place of each runtime item of `table`, or of the unit for [`NONE`]
    /// (`is_runtime_component`), and how many there are. A value of the unit that a later
    /// one hides has a place, one of a module has none, since its signature was simplified
    /// (compiler/ml/typemod.ml:1309); an external, a type and what is `%%private` have
    /// none. The order of the bindings is that of OCaml's signature. 1 step a binding, or
    /// 1 a member and a sort.
    fn place(&mut self, tables: &Tables<'_>, have: Structure, table: u32) -> u32 {
        let scopes = &*tables.scopes;
        let has_a_place = |binder: u32| {
            #[cfg(test)]
            super::steps::tick();
            let at = binder as usize;
            match scopes.binders.kind[at] {
                BinderKind::Let
                | BinderKind::RelativeExternal
                | BinderKind::Extension
                | BinderKind::Module
                | BinderKind::ModuleAlias => scopes.binders.used[at] & HIDDEN == 0,
                BinderKind::External
                | BinderKind::ExtensionName
                | BinderKind::Type
                | BinderKind::Constructor
                | BinderKind::Label
                | BinderKind::ModuleType
                | BinderKind::ModuleTypeName => false,
                BinderKind::Variable
                | BinderKind::Index
                | BinderKind::Alias
                | BinderKind::FunctorParameter => {
                    unreachable!("no item of a structure")
                }
            }
        };
        let places = &mut self.places;
        places.clear();
        if table == NONE {
            let bound = scopes.log[have.log as usize..].iter().copied();
            places.extend(bound.filter(|&binder| has_a_place(binder)));
        } else {
            let row = scopes.tables[table as usize];
            let members = &scopes.members[row.first as usize..][..row.len as usize];
            let members = members.iter().map(|member| member.target);
            places.extend(members.filter(|&binder| has_a_place(binder)));
            places.sort_unstable();
        }
        for (&binder, position) in self.places.iter().zip(0..) {
            self.positions[(binder - have.first) as usize] = position;
        }
        self.places.len() as u32
    }

    /// `pair_components` (compiler/ml/includemod.ml:327-375) of every level: the binder of
    /// each wanted item, and for a type its entry in `ForeignTypes::slots`. 1 step an
    /// item and one name interned.
    fn pair(&mut self, tables: &mut Tables<'_>, have: Structure, want: Wanted) -> Result<(), Stop> {
        let segment = tables.scopes.units[want.unit as usize].segment.clone();
        self.first = have.first;
        self.unit = want.unit;
        self.levels.push(Level::new(NONE, want.signature));
        let mut at = 0;
        while at < self.levels.len() {
            self.pair_level(tables, have, want.unit, &segment, at)?;
            at += 1;
        }
        Ok(())
    }

    /// [`Includes::pair`] of level `at`. A module that is wanted as a structure makes a level
    /// after it, with the members of the module its aliases lead to, whose types are those of
    /// that module (`Mtype.strengthen`, compiler/ml/includemod.ml:229-243).
    fn pair_level(
        &mut self,
        tables: &mut Tables<'_>,
        have: Structure,
        unit: u32,
        segment: &Segment,
        at: usize,
    ) -> Result<(), Stop> {
        let mut level = self.levels[at];
        level.pairs.start = self.pairs.len() as u32;
        // Those of a module type that the wanted one has.
        let mut found = 0;
        let pools = &segment.signature;
        let items = pools.signatures[level.signature as usize];
        for item in items.start..items.start + items.len {
            #[cfg(test)]
            super::steps::tick();
            let row = pools.ordered_items[item as usize];
            let namespace = match row.kind {
                SignatureKind::Value => Namespace::Value,
                SignatureKind::Type => Namespace::Type,
                SignatureKind::Extension => Namespace::Extension,
                SignatureKind::Module => Namespace::Module,
                SignatureKind::ModuleType => Namespace::ModuleType,
                SignatureKind::Class | SignatureKind::ClassType => {
                    unreachable!("ReScript has no classes")
                }
            };
            let name = segment.text(pools.identifiers[row.ident as usize].name);
            // The `t#row` of a private row is found in the structure's `t`, and is not
            // reported: `t` is (compiler/ml/includemod.ml:343-350).
            let row_of = row_owner(segment, item);
            let name = row_of.unwrap_or(name);
            let name = tables.scopes.names.intern(name);
            let Some(resolved) = member_of(tables.scopes, have, level.table, name, namespace)
            else {
                if row_of.is_none() {
                    level.missing += 1;
                    level.first_missing = level.first_missing.min(item);
                }
                continue;
            };
            found += u32::from(row_of.is_none());
            let mut inner = NONE;
            // The item that is marked and has a place.
            let mut marked = resolved;
            match namespace {
                Namespace::Type => {
                    let declarations = segment.type_declarations.len();
                    let own = type_of(tables, resolved)?;
                    let foreign = &mut tables.st.foreign;
                    foreign.stand_for(unit, declarations, row.declaration, own);
                }
                Namespace::Extension => {
                    if let ResolvedKind::Binder(name) = resolved.kind() {
                        // Of an `ExtensionName`: the exception.
                        marked = Resolved(tables.scopes.binders.payload[name.0 as usize]);
                    }
                }
                Namespace::Module => {
                    let module = pools.modules[row.declaration as usize];
                    if self.paired_modules.is_empty() {
                        self.paired_modules.resize(pools.modules.len(), NONE);
                    }
                    self.paired_modules[row.declaration as usize] = resolved.0;
                    match pools.module_types[module.module_type as usize] {
                        ModuleTypeRow::Signature(signature) => {
                            if level.exact && is_alias(tables.scopes, resolved) {
                                inner = ONE_ALIAS;
                            } else {
                                inner = self.levels.len() as u32;
                                let unbound = self.leads_through_hidden(resolved);
                                let inside = self.level(tables, resolved, signature)?;
                                self.levels.push(Level {
                                    exact: level.exact,
                                    unbound,
                                    ..inside
                                });
                            }
                        }
                        ModuleTypeRow::Alias { .. } => inner = WANTED_ALIAS,
                        ModuleTypeRow::Ident(_) | ModuleTypeRow::Functor { .. } => {
                            return Err(Stop::Declined(Declined::Module));
                        }
                    }
                }
                Namespace::ModuleType => {
                    let module = pools.modules[row.declaration as usize];
                    self.paired_modules.resize(pools.modules.len(), NONE);
                    self.paired_modules[row.declaration as usize] = resolved.0;
                    inner = match self.module_type_level(tables, segment, resolved, module)? {
                        Some(level) => {
                            self.levels.push(level);
                            self.levels.len() as u32 - 1
                        }
                        None => NAMED_TYPE,
                    };
                }
                _ => {}
            }
            self.pairs.push((item, marked, inner));
        }
        level.pairs.len = self.pairs.len() as u32 - level.pairs.start;
        level.left_over = level.exact && tables.scopes.count_items(TableId(level.table)) != found;
        self.levels[at] = level;
        Ok(())
    }

    /// The level of module `have`, its aliases followed, and the wanted `signature`. The
    /// cost of `Scopes::module_place`, and 1 step a unit whose modules are compared.
    fn level(
        &mut self,
        tables: &mut Tables<'_>,
        have: Resolved,
        signature: u32,
    ) -> Result<Level, Stop> {
        let Tables { scopes, units, .. } = tables;
        let place = scopes.module_place(have, &mut **units);
        let place = place.map_err(|error| Stop::Declined(declined(error.kind)))?;
        let (unit, module) = match place {
            ModulePlace::Own(module) => {
                // Every alias was followed.
                let table = scopes.binders.payload[module.0 as usize];
                return Ok(Level::new(table, signature));
            }
            ModulePlace::Unit(unit) => (unit, None),
            ModulePlace::Hidden(_) => unreachable!("a module type"),
            ModulePlace::Declared { unit, row } => (unit, Some(row)),
        };
        let pools = &scopes.units[unit as usize].segment.signature;
        let given = match module {
            None => pools.unit.expect("a unit").signature,
            Some(row) => {
                let module_type = pools.modules[row as usize].module_type;
                match pools.module_types[module_type as usize] {
                    ModuleTypeRow::Signature(given) => given,
                    ModuleTypeRow::Ident(_) => {
                        return Err(Stop::Declined(Declined::AbstractModule));
                    }
                    ModuleTypeRow::Functor { .. } => {
                        return Err(Stop::Declined(Declined::Module));
                    }
                    ModuleTypeRow::Alias { .. } => unreachable!("it was followed"),
                }
            }
        };
        Ok(self.given_level(scopes, unit, given, signature))
    }

    /// The level of a module type that both sides write out, and the wanted one is
    /// `module`; `None` when one is a name or abstract. An own name is followed.
    fn module_type_level(
        &mut self,
        tables: &mut Tables<'_>,
        segment: &Segment,
        have: Resolved,
        module: ModuleRow,
    ) -> Result<Option<Level>, Stop> {
        let wanted = segment
            .signature
            .module_types
            .get(module.module_type as usize);
        let signature = match wanted {
            None | Some(ModuleTypeRow::Ident(_)) => return Ok(None),
            Some(&ModuleTypeRow::Signature(signature)) => signature,
            Some(ModuleTypeRow::Functor { .. } | ModuleTypeRow::Alias { .. }) => {
                return Err(Stop::Declined(Declined::ModuleType));
            }
        };
        let own = self.place_at(tables, declared_at(tables.scopes, have))?;
        let scopes = &mut *tables.scopes;
        if own.items == NONE {
            return Ok(None);
        }
        let level = match own.place {
            ModulePlace::Declared { unit, .. } => {
                self.given_level(scopes, unit, own.items, signature)
            }
            _ => Level::new(own.items, signature),
        };
        Ok(Some(Level {
            exact: true,
            ..level
        }))
    }

    /// The level of signature `given` of `unit` and the wanted `signature`. 1 step a unit
    /// whose modules are compared.
    fn given_level(&mut self, scopes: &mut Scopes, unit: u32, given: u32, signature: u32) -> Level {
        let known = self.units.iter().position(|given| {
            #[cfg(test)]
            super::steps::tick();
            given.unit == unit
        });
        let at = known.unwrap_or_else(|| {
            let segment = scopes.units[unit as usize].segment.clone();
            self.units.push(Given { unit, segment });
            self.units.len() - 1
        });
        let whole = scopes.units[unit as usize].segment.signature.unit;
        let table = match whole.is_some_and(|whole| whole.signature == given) {
            true => scopes.import_table(unit, 0),
            false => scopes.import_table(unit, given),
        };
        Level {
            unit: at as u32,
            given,
            ..Level::new(table.0, signature)
        }
    }

    /// `signature_components` (compiler/ml/includemod.ml:387-411) of one pair.
    fn compare(
        &mut self,
        tables: &mut Tables<'_>,
        pair: Pair<'_>,
        reverse: bool,
    ) -> Result<(), Stop> {
        #[cfg(test)]
        super::steps::tick();
        // A module is strengthened, also one in a module type and also reversed; the module
        // type itself is not (`module_declarations`, compiler/ml/includemod.ml:412-420).
        let open = self.open.last().expect("it is open");
        let in_module = self.open.len() > 1 && matches!(open.pass, Pass::Module);
        let Pair { segment, item, .. } = pair;
        let resolved = pair.have.item();
        let row = segment.signature.ordered_items[item as usize];
        let origin = Origin {
            unit: pair.unit,
            instance: NONE,
        };
        if row.kind == SignatureKind::Type {
            // Its `t` says how the structure's row is.
            if reverse && row_owner(segment, item).is_some() {
                return Ok(());
            }
            let details = segment.signature.type_details[row.declaration as usize];
            let type_index = type_of(tables, resolved)?;
            let own = match pair.have {
                Side::Own(binder) => {
                    tables.scopes.mark_type(binder);
                    let wanted = details.attributes;
                    deprecated(tables.scopes, binder, segment, wanted, reverse);
                    Have::Own { type_index }
                }
                Side::Import(import) => {
                    let own = import.segment.signature.type_details[import.row as usize];
                    let own = own.attributes;
                    import.deprecated(tables.scopes, own, segment, details.attributes, reverse);
                    Have::Import {
                        type_index,
                        origin: import.origin(),
                        declaration: import.row,
                        item: resolved,
                    }
                }
            };
            let declaration = row.declaration;
            let same = match reverse {
                true => self
                    .declarations
                    .reverse(tables, own, in_module, origin, declaration)?,
                false => self
                    .declarations
                    .include(tables, own, in_module, origin, declaration)?,
            };
            if !same {
                return Err(self.refuse(Mismatch::Type {
                    have: resolved,
                    item,
                }));
            }
            return Ok(());
        }
        if row.kind == SignatureKind::Extension {
            // Of the same arguments either way.
            return match reverse {
                true => Ok(()),
                false => self.exception(tables, pair, origin, row.declaration),
            };
        }
        let value = segment.signature.values[row.declaration as usize];
        let external = match pair.have {
            Side::Own(binder) => {
                tables.scopes.mark_used(binder);
                deprecated(tables.scopes, binder, segment, value.attributes, reverse);
                tables.scopes.binders.kind[binder.0 as usize] == BinderKind::External
            }
            Side::Import(import) => {
                let own = import.segment.signature.values[import.row as usize];
                let wanted = value.attributes;
                import.deprecated(tables.scopes, own.attributes, segment, wanted, reverse);
                own.primitive != NONE
            }
        };
        let wanted = published_value(tables, origin, row.declaration)?;
        let own = match pair.have {
            Side::Own(binder) => {
                // Of a value.
                let scheme = tables.scopes.binders.payload[binder.0 as usize];
                tables.w.schemes[scheme as usize].ty
            }
            Side::Import(import) => published_value(tables, import.origin(), import.row)?,
        };
        // The links this gives the weak variables of the structure stay
        // (includecore.ml:47).
        let general = match reverse {
            true => tables.c.moregeneral(true, wanted, own),
            false => tables.c.moregeneral(true, own, wanted),
        };
        let both = external && value.primitive != NONE;
        let same = general
            && match value.primitive {
                NONE => true,
                primitive => both && self.same_external(tables, pair, primitive, own, wanted)?,
            };
        if !same {
            return Err(self.refuse(Mismatch::Value {
                have: resolved,
                item,
            }));
        }
        // One on both sides is no runtime item of either.
        if both || reverse {
            return Ok(());
        }
        self.rows.push(Included {
            item,
            have: resolved,
            position: self.position(tables.scopes, resolved),
            how: match external {
                true => How::External(wanted),
                false => How::AsIs,
            },
        });
        Ok(())
    }

    /// Two exceptions (`extension_constructors`, compiler/ml/includecore.ml:711-755).
    /// Both are public and of `exn`, so their arguments decide. One is marked as built
    /// before it is compared, and a deprecated one is not told. Cost:
    /// `Declarations::exception`.
    fn exception(
        &mut self,
        tables: &mut Tables<'_>,
        pair: Pair<'_>,
        origin: Origin,
        wanted: u32,
    ) -> Result<(), Stop> {
        let item = pair.item;
        let have = pair.have.item();
        let own = match pair.have {
            Side::Own(binder) => {
                tables.scopes.mark(binder, POSITIVE);
                // Of an exception: its member row.
                HaveException::Own(tables.scopes.binders.payload[binder.0 as usize])
            }
            Side::Import(import) => HaveException::Import {
                origin: import.origin(),
                segment: import.segment,
                extension: import.row,
            },
        };
        let same = self
            .declarations
            .exception(tables, own, origin, pair.segment, wanted)?;
        if !same {
            return Err(self.refuse(Mismatch::Exception { have, item }));
        }
        self.rows.push(Included {
            item,
            have,
            position: self.position(tables.scopes, have),
            how: How::AsIs,
        });
        Ok(())
    }

    /// `Primitive.coercible` of two externals with their arities as their types have
    /// them (`normalize_primitive`, compiler/ml/includecore.ml:28-39): the same name,
    /// arity and kind, or two bindings with one description, whatever their names.
    ///
    /// Cost: the two descriptions, one `Checker::expand_head`, and once a unit 1 step an
    /// item and a binding.
    fn same_external(
        &mut self,
        tables: &mut Tables<'_>,
        pair: Pair<'_>,
        primitive: u32,
        own: Ty,
        wanted: Ty,
    ) -> Result<bool, Stop> {
        let want = Externals::new(pair.segment).primitive(primitive);
        let want_arity = arity_of(tables, wanted, &want)?;
        let binder = match pair.have {
            Side::Own(binder) => binder,
            Side::Import(import) => {
                let row = import.segment.signature.values[import.row as usize];
                let have = Externals::new(import.segment).primitive(row.primitive);
                let same_arity = arity_of(tables, own, &have)? == want_arity;
                return Ok(match (&have.prim_kind, &want.prim_kind) {
                    (PrimKind::KindExternal(have), PrimKind::KindExternal(want)) => {
                        inclusion_compatible(have, want)
                    }
                    (kind, wanted) => {
                        same_arity && have.prim_name == want.prim_name && kind == wanted
                    }
                });
            }
        };
        if self.externals.is_empty() {
            self.list_externals(tables);
        }
        let externals = &self.externals;
        let at = externals.binary_search_by_key(&binder.0, |row| row.binder);
        let own = externals[at.expect("an external of the unit")];
        let items = tables.items.inside(tables.arena, own.node);
        let Item::Declared(tree, _) = items.item(tables.arena, own.item as usize) else {
            unreachable!("an external is declared")
        };
        let tree = tree.pval_prim.as_ref().expect("an external");
        let same_arity = (own.arity >> 1) as i32 == want_arity;
        Ok(match (tree, &want.prim_kind) {
            (PrimitiveRepr::PrimName(name), PrimKind::KindIntrinsic) => {
                same_arity && tables.arena.get_string(*name) == want.prim_name
            }
            (PrimitiveRepr::PrimFfi { spec, .. }, PrimKind::KindExternal(wanted)) => {
                inclusion_compatible(spec, wanted)
            }
            (PrimitiveRepr::PrimInlineConst(constant), PrimKind::KindInlineConst(wanted)) => {
                same_arity && constant == wanted
            }
            _ => false,
        })
    }

    /// The items that declare the externals of the unit and of its modules. In each
    /// structure the items and the bindings are in the order of the source. 1 step an item
    /// and a binding, and a sort.
    fn list_externals(&mut self, tables: &Tables<'_>) {
        let kinds = &tables.scopes.binders.kind;
        let ended = &tables.w.ended.structures;
        let nodes = ended.iter().map(|row| row.node);
        for (at, node) in (0..).zip(nodes).chain([(NONE, NONE)]) {
            let bound = tables.w.bound(at);
            let end = bound.item_ends.last().copied();
            let end = end.unwrap_or(bound.first_export) as usize;
            let exports = &bound.exports[bound.first_export as usize..end];
            let declared = exports.iter().filter(|binder| {
                #[cfg(test)]
                super::steps::tick();
                let kind = kinds[binder.0 as usize];
                matches!(kind, BinderKind::External | BinderKind::RelativeExternal)
            });
            let tree = tables.items.inside(tables.arena, node);
            let items = (0..tree.len()).filter(|&at| {
                #[cfg(test)]
                super::steps::tick();
                // A value of a signature is declared too.
                let item = tree.item(tables.arena, at);
                matches!(item, Item::Declared(value, _) if value.pval_prim.is_some())
            });
            let mut arities = bound.arities.iter();
            for (&Binder(binder), item) in declared.zip(items) {
                if kinds[binder as usize] == BinderKind::External {
                    self.externals.push(OwnExternal {
                        binder,
                        node,
                        item: item as u32,
                        arity: *arities.next().expect("a row an external"),
                    });
                }
            }
        }
        self.externals.sort_unstable_by_key(|row| row.binder);
    }
}
