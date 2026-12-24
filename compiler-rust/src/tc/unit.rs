//! A whole unit: which features of its parse tree decide that today's checker
//! takes it, and the walk over its items (CHECKER_REWRITE.md 10.19).
//!
//! [`scan_unit`] reads every item once, before the first node is made, and
//! answers with the first feature, in the order of the tree, that no slice
//! builds. It enters no annotation. What only the translation of an
//! annotation meets comes back from the walk with a reason of the same enum.
//! No reason has both as its judge: 10.19 has the table.

use super::decl::Decls;
use super::expand::TypeTable;
use super::foreign;
use super::graph::{Graph, NONE};
use super::names::{ModuleShape, PathError, PathErrorKind};
use super::publication::{Publisher, publish_unit};
use super::segment::Segment;
use super::scope::{Found, Namespace, Resolved, Scopes, UnitSource};
use super::unify::Checker;
use super::walk::typetexp::{Annot, AnnotState};
use super::{Declined, Stop};
use crate::parse_arena::{CoreTypeIdx, ParseArena};
use crate::parser::ast::{
    Attribute, ClosedFlag, ConstructorArguments, ConstructorDeclaration, CoreTypeDesc,
    PrimitiveRepr, PrivateFlag, RecFlag, SignatureItem, SignatureItemDesc, StructureItem,
    StructureItemDesc, TypeDeclaration, TypeDeclarationOrigin, TypeKind, ValueDescription,
};

/// The parse tree of a unit: 24 bytes, passed once a unit and once an item.
#[derive(Clone, Copy)]
pub enum Items<'a> {
    Implementation(&'a [StructureItem]),
    Interface(&'a [SignatureItem]),
}

impl<'a> From<&'a Vec<StructureItem>> for Items<'a> {
    fn from(items: &'a Vec<StructureItem>) -> Self {
        Items::Implementation(items)
    }
}

impl<'a> From<&'a Vec<SignatureItem>> for Items<'a> {
    fn from(items: &'a Vec<SignatureItem>) -> Self {
        Items::Interface(items)
    }
}

/// What an item is to the checker.
enum Item<'a> {
    Types(&'a [TypeDeclaration]),
    /// An external the resolver leaves as written, or a value of an interface.
    Value,
    /// An attribute that says nothing to a checker of types.
    Nothing,
    Declined(Declined),
}

impl<'a> Items<'a> {
    /// O(1).
    pub fn len(self) -> usize {
        match self {
            Items::Implementation(items) => items.len(),
            Items::Interface(items) => items.len(),
        }
    }

    /// O(1): the group of type declarations at `item`, and whether it is
    /// recursive; `None` for an item of another kind.
    pub fn group(self, item: u32) -> Option<(bool, &'a [TypeDeclaration])> {
        let types = match self {
            Items::Implementation(items) => match &items[item as usize].pstr_desc {
                StructureItemDesc::Pstr_type(types) => types,
                _ => return None,
            },
            Items::Interface(items) => match &items[item as usize].psig_desc {
                SignatureItemDesc::Psig_type(types) => types,
                _ => return None,
            },
        };
        Some((types.0 == RecFlag::Recursive, &types.1))
    }

    /// O(1): the external or the value of an interface at `item` and the
    /// location of the item (`val_loc`); `None` for an item of another kind.
    pub fn value(self, item: u32) -> Option<(&'a ValueDescription, u32)> {
        match self {
            Items::Implementation(items) => match &items[item as usize] {
                StructureItem {
                    pstr_desc: StructureItemDesc::Pstr_primitive(value),
                    pstr_loc,
                } => Some((value, pstr_loc.0)),
                _ => None,
            },
            Items::Interface(items) => match &items[item as usize] {
                SignatureItem {
                    psig_desc: SignatureItemDesc::Psig_value(value),
                    psig_loc,
                } => Some((value, psig_loc.0)),
                _ => None,
            },
        }
    }

    /// O(1) plus one comparison of an attribute's name: the one place that
    /// says what each kind of item is. No arm is a rest: a kind added to the
    /// tree does not compile until it is decided here.
    fn item(self, arena: &ParseArena, at: usize) -> Item<'a> {
        let reason = match self {
            Items::Implementation(items) => match &items[at].pstr_desc {
                StructureItemDesc::Pstr_type(types) => return Item::Types(&types.1),
                StructureItemDesc::Pstr_attribute(attribute) => return floating(arena, attribute),
                StructureItemDesc::Pstr_eval(_) | StructureItemDesc::Pstr_value(_) => {
                    Declined::Expression
                }
                StructureItemDesc::Pstr_primitive(value) => return value_item(arena, value),
                StructureItemDesc::Pstr_typext(_) => Declined::ExtensibleType,
                StructureItemDesc::Pstr_exception(_) => Declined::Exception,
                StructureItemDesc::Pstr_module(_) => Declined::Module,
                StructureItemDesc::Pstr_recmodule(_) => Declined::RecursiveModule,
                StructureItemDesc::Pstr_modtype(_) => Declined::ModuleType,
                StructureItemDesc::Pstr_open(_) => Declined::Open,
                StructureItemDesc::Pstr_include(_) => Declined::Include,
                StructureItemDesc::Pstr_extension(_) | StructureItemDesc::Pstr_raw(_) => {
                    Declined::ExtensionItem
                }
                StructureItemDesc::Pstr_derived(_) => Declined::DerivedItem,
            },
            Items::Interface(items) => match &items[at].psig_desc {
                SignatureItemDesc::Psig_type(types) => return Item::Types(&types.1),
                SignatureItemDesc::Psig_attribute(attribute) => return floating(arena, attribute),
                SignatureItemDesc::Psig_value(value) => return value_item(arena, value),
                SignatureItemDesc::Psig_typext(_) => Declined::ExtensibleType,
                SignatureItemDesc::Psig_exception(_) => Declined::Exception,
                SignatureItemDesc::Psig_module(_) => Declined::Module,
                SignatureItemDesc::Psig_recmodule(_) => Declined::RecursiveModule,
                SignatureItemDesc::Psig_modtype(_) => Declined::ModuleType,
                SignatureItemDesc::Psig_open(_) => Declined::Open,
                SignatureItemDesc::Psig_include(_) => Declined::Include,
                SignatureItemDesc::Psig_extension(_) => Declined::ExtensionItem,
            },
        };
        Item::Declined(reason)
    }
}

/// `Builtin_attributes.warning_attribute` (compiler/ml/typemod.ml:907, 1691;
/// compiler/ml/builtin_attributes.ml:141-160) is all today's checker does with
/// an attribute that stands alone: three names mean something to it. O(1),
/// one comparison of a name.
fn floating<'a>(arena: &ParseArena, attribute: &Attribute) -> Item<'a> {
    if changes_warnings(arena.get_string(attribute.0.txt)) {
        Item::Declined(Declined::WarningAttribute)
    } else {
        Item::Nothing
    }
}

/// An external, or a value of an interface. The resolver leaves a primitive as
/// written when its name starts with `%`, `#` or `?` (CHECKER_REWRITE 10.2,
/// decision 11); the frontend has made any other a `PrimFfi`, and one with an
/// attribute of the FFI too, whatever its name. `@deprecated` is read where a
/// value is used, and nothing uses one here: it is carried along. O(1) plus one
/// comparison an attribute.
fn value_item<'a>(arena: &ParseArena, value: &ValueDescription) -> Item<'a> {
    let reason = match &value.pval_prim {
        Some(PrimitiveRepr::PrimName(name))
            if !matches!(
                arena.get_string(*name).as_bytes().first(),
                Some(b'%' | b'#' | b'?')
            ) =>
        {
            Declined::FfiExternal
        }
        None | Some(PrimitiveRepr::PrimName(_)) => {
            if changes_warnings_any(arena, &value.pval_attributes) {
                Declined::WarningAttribute
            } else {
                return Item::Value;
            }
        }
        Some(
            PrimitiveRepr::PrimFfi { .. }
            | PrimitiveRepr::PrimRefused { .. }
            | PrimitiveRepr::PrimInlineConst(_),
        ) => Declined::FfiExternal,
    };
    Item::Declined(reason)
}

/// An item of the unit that declares something: a group of type declarations,
/// or one value ([`Items::group`] and [`Items::value`] tell). 8 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Group {
    /// Its item.
    pub item: u32,
    /// The type index of its first declaration, written when the group is
    /// checked. The others follow it. Of a value, its row of
    /// `Decls::values`.
    pub first: u32,
}

/// The first feature of the unit, in the order of its items, that no slice
/// builds; or the items that declare something, in order, pushed on `groups`.
/// A unit with an interface declines when nothing else does: its inclusion in
/// the interface is a part of its check and is not built.
///
/// Cost: 1 step an item and [`scan_group`]; nothing is allocated beyond the
/// growth of `groups`.
pub fn scan_unit(unit: &Unit<'_>, groups: &mut Vec<Group>) -> Result<(), Declined> {
    for at in 0..unit.items.len() {
        #[cfg(test)]
        super::steps::tick();
        match unit.items.item(unit.arena, at) {
            Item::Types(declarations) => {
                scan_group(unit.arena, declarations)?;
                groups.push(Group {
                    item: at as u32,
                    first: NONE,
                });
            }
            Item::Value => groups.push(Group {
                item: at as u32,
                first: NONE,
            }),
            Item::Nothing => {}
            Item::Declined(reason) => return Err(reason),
        }
    }
    if unit.has_interface {
        return Err(Declined::Interface);
    }
    Ok(())
}

/// [`unbuilt`] of the declarations of a group, in the order of the tree. The
/// parser puts the definitions it takes out of a record before the
/// declaration they stand in.
pub fn scan_group(arena: &ParseArena, group: &[TypeDeclaration]) -> Result<(), Declined> {
    group
        .iter()
        .try_for_each(|declaration| unbuilt(arena, declaration))
}

/// The first feature of `declaration` that no slice builds, in the order it is
/// written: attributes, parameters, manifest, `private`, members, constraints.
/// `Arity` is a declaration of more than
/// 65,535 parameters or a constructor of more arguments than that: an arity
/// is 16 bits. What an annotation of the declaration has is the walk's to
/// decline. O(1) plus the attributes, the members and the aliases around a
/// private manifest; 1 step a member.
fn unbuilt(arena: &ParseArena, declaration: &TypeDeclaration) -> Result<(), Declined> {
    for (name, _) in &declaration.ptype_attributes {
        let reason = match arena.get_string(name.txt) {
            name if changes_warnings(name) => Declined::WarningAttribute,
            "deprecated" => Declined::DeprecatedType,
            "unboxed" => Declined::Unboxed,
            // `process_tag_name` is asked for a variant only (typedecl.ml:515,
            // 1638).
            "tag" if matches!(declaration.ptype_kind, TypeKind::Ptype_variant(_)) => {
                Declined::VariantRuntime
            }
            "notUndefined" | "instanceOf" | "typeOf" | "module" | "scope" => {
                Declined::RuntimeAnnotation
            }
            _ => continue,
        };
        return Err(reason);
    }
    if declaration.ptype_origin == TypeDeclarationOrigin::Inline_record_definition {
        return Err(Declined::InlineRecord);
    }
    if u16::try_from(declaration.ptype_params.len()).is_err() {
        return Err(Declined::Arity);
    }
    let abstract_kind = declaration.ptype_kind == TypeKind::Ptype_abstract;
    if !abstract_kind && declaration.ptype_manifest.is_some() {
        return Err(Declined::Reexport);
    }
    if declaration.ptype_private == PrivateFlag::Private {
        let row = abstract_kind
            && declaration
                .ptype_manifest
                .is_some_and(|root| has_row_variable(arena, root));
        return Err(if row {
            Declined::PrivateRow
        } else {
            Declined::PrivateType
        });
    }
    match &declaration.ptype_kind {
        TypeKind::Ptype_abstract => {}
        TypeKind::Ptype_open => return Err(Declined::ExtensibleType),
        TypeKind::Ptype_variant(constructors) => {
            for constructor in constructors {
                #[cfg(test)]
                super::steps::tick();
                unbuilt_constructor(arena, constructor)?;
            }
        }
        TypeKind::Ptype_record(labels) => {
            for label in labels {
                #[cfg(test)]
                super::steps::tick();
                if arena.get_string(label.pld_name.txt) == "..." {
                    return Err(Declined::RecordSpread);
                }
                if changes_warnings_any(arena, &label.pld_attributes) {
                    return Err(Declined::WarningAttribute);
                }
                // The parser takes the first `@as` that is a name out of the
                // attributes. A second one is an error; one that is no name is
                // not read (compiler/ml/record_runtime.ml:57-63).
                if label.pld_runtime_name.is_some() {
                    return Err(Declined::RecordAttribute);
                }
                if label.pld_optional {
                    return Err(Declined::OptionalField);
                }
            }
        }
    }
    Ok(())
}

/// [`unbuilt`] of a constructor. O(1).
fn unbuilt_constructor(
    arena: &ParseArena,
    constructor: &ConstructorDeclaration,
) -> Result<(), Declined> {
    if arena
        .get_string(constructor.pcd_name.txt)
        .starts_with("...")
    {
        return Err(Declined::VariantSpread);
    }
    for (name, _) in &constructor.pcd_attributes {
        let reason = match arena.get_string(name.txt) {
            name if changes_warnings(name) => Declined::WarningAttribute,
            "unboxed" => Declined::Unboxed,
            "as" | "tag" => Declined::VariantRuntime,
            _ => continue,
        };
        return Err(reason);
    }
    // The first `@as`, which the parser takes out of the attributes.
    if constructor.pcd_runtime_tag.is_some() {
        return Err(Declined::VariantRuntime);
    }
    match &constructor.pcd_args {
        ConstructorArguments::Pcstr_record(_) => return Err(Declined::InlineRecord),
        ConstructorArguments::Pcstr_tuple(arguments) if u16::try_from(arguments.len()).is_err() => {
            return Err(Declined::Arity);
        }
        ConstructorArguments::Pcstr_tuple(_) => {}
    }
    if constructor.pcd_res.is_some() {
        return Err(Declined::GadtConstructor);
    }
    Ok(())
}

/// The attributes that change which warnings are on, or raise one, wherever a
/// `warning_scope` is opened (compiler/ml/builtin_attributes.ml:141-170): on a
/// declaration, a label, a constructor and an annotation, and by themselves.
/// Every other attribute that the checks of a declaration do not name is
/// carried along, unread (CHECKER_REWRITE 10.19, decision 70). O(1).
pub(super) fn changes_warnings(name: &str) -> bool {
    matches!(name, "warning" | "warnerror" | "ppwarning")
}

/// One comparison an attribute.
pub(super) fn changes_warnings_any(arena: &ParseArena, attributes: &[Attribute]) -> bool {
    attributes
        .iter()
        .any(|(name, _)| changes_warnings(arena.get_string(name.txt)))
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

/// What a unit is opened with (`Res_compmisc.initial_env`,
/// compiler/core/res_compmisc.ml:48-66). 24 bytes.
#[derive(Clone, Copy)]
pub struct Opens<'a> {
    /// `-nopervasives`: `Pervasives` and `Stdlib` are not opened.
    pub nopervasives: bool,
    /// The `-open`s in order.
    pub modules: &'a [String],
}

/// What [`Worker::check_unit`] is given. Passed by reference, once a unit.
pub struct Unit<'a> {
    /// Its module's name: an `-open` of it is skipped, and no path starts with
    /// it.
    pub name: &'a str,
    pub arena: &'a ParseArena,
    pub items: Items<'a>,
    /// It is an implementation and there is an interface of it.
    pub has_interface: bool,
    pub opens: Opens<'a>,
}

/// The new checker of one worker thread: its predefined types, the names and
/// the units it has read, and the tables it checks one unit after another in.
pub struct Worker {
    pub c: Checker,
    pub scopes: Scopes,
    pub decls: Decls,
    pub st: AnnotState,
    /// The groups of the unit being checked.
    pub groups: Vec<Group>,
    /// By [`Name`](super::name_table::Name): the generation of the unit that
    /// last declared a type of that name; `generation` is one a unit.
    named: Vec<u32>,
    generation: u32,
    /// Scratch of [`Checked::publish`], and where the items of the units it
    /// named are declared.
    pub(super) publisher: Publisher,
}

/// The declarations of a unit checked to its end, in the worker that checked
/// it: [`Worker::groups`] and the rows of [`Worker::decls`]. The worker forgets
/// the unit when this is dropped.
pub struct Checked<'w>(&'w mut Worker);

#[cfg(test)]
impl Checked<'_> {
    /// Leave the unit in the worker.
    pub(super) fn keep(self) {
        std::mem::forget(self);
    }
}

impl Checked<'_> {
    /// The unit as other units read it: `publication::publish_unit` with its
    /// cost. `unit` is what was checked, `deprecated` the text of its
    /// `@@deprecated`.
    pub fn publish(&mut self, unit: &Unit<'_>, deprecated: Option<&str>) -> Segment {
        publish_unit(self.0, unit, deprecated)
    }
}

impl std::ops::Deref for Checked<'_> {
    type Target = Worker;
    fn deref(&self) -> &Worker {
        self.0
    }
}

impl Drop for Checked<'_> {
    /// [`Worker::reset`].
    fn drop(&mut self) {
        self.0.reset();
    }
}

impl Default for Worker {
    fn default() -> Self {
        Self::new()
    }
}

impl Worker {
    /// A worker between two units: the predefined types in scope 0. Once a
    /// thread and build.
    pub fn new() -> Worker {
        let mut worker = Worker {
            c: Checker::new(Graph::default(), TypeTable::default()),
            scopes: Scopes::new(),
            decls: Decls::default(),
            st: AnnotState::default(),
            groups: Vec::new(),
            named: Vec::new(),
            generation: 0,
            publisher: Publisher::default(),
        };
        worker.scopes.enter();
        let Worker {
            c,
            scopes,
            decls,
            st,
            ..
        } = &mut worker;
        decls.predefine(c, scopes, st);
        scopes.freeze();
        worker
    }

    /// Check a unit: its declarations, or why today's checker takes it. The
    /// worker is as a new one afterwards, but for the names and the units it
    /// has read: on `Err` at once, and when the answer is dropped.
    ///
    /// Nothing is printed, published or kept: a warning is a row that goes
    /// with the unit. An implementation with an interface, and any unit with
    /// an item that is none of [`Item`]'s first three, is
    /// `Stop::Declined`, so `Ok` says that every item was checked. The
    /// interface itself is a unit like any other.
    ///
    /// Cost: [`scan_unit`]; the opens, a few steps each; then
    /// `Decls::check_group` of each group and 1 step a declaration, and
    /// `Decls::value` of each value. A unit
    /// that the scan declines makes no node. No allocation but the growth of
    /// the worker's pools.
    pub fn check_unit(
        &mut self,
        unit: &Unit<'_>,
        source: &mut dyn UnitSource,
    ) -> Result<Checked<'_>, Stop> {
        match self.walk(unit, source) {
            Ok(()) => Ok(Checked(self)),
            Err(stop) => {
                self.reset();
                Err(stop)
            }
        }
    }

    /// [`Worker::check_unit`] without the reset.
    pub(super) fn walk(
        &mut self,
        unit: &Unit<'_>,
        source: &mut dyn UnitSource,
    ) -> Result<(), Stop> {
        debug_assert!(self.groups.is_empty(), "the unit before is forgotten");
        scan_unit(unit, &mut self.groups).map_err(Stop::Declined)?;
        self.scopes.enter();
        let own = self.scopes.names.intern(unit.name);
        self.scopes.hide_unit(own);
        self.open_initial(unit, source)?;
        self.scopes.enter();
        self.generation = match self.generation.checked_add(1) {
            Some(generation) => generation,
            None => {
                self.named.clear();
                1
            }
        };
        for at in 0..self.groups.len() {
            let Worker {
                c,
                scopes,
                decls,
                st,
                ..
            } = self;
            let mut annot = Annot {
                c,
                scopes,
                arena: unit.arena,
                st,
                units: source,
            };
            let item = self.groups[at].item;
            if let Some((recursive, group)) = unit.items.group(item) {
                decls.check_group(&mut annot, recursive, group)?;
                self.groups[at].first = self.decls.group;
                self.unique_names()?;
            } else {
                let (value, loc) = unit.items.value(item).expect("the scan found an item");
                self.groups[at].first = decls.values.len() as u32;
                decls.value(&mut annot, value, loc)?;
            }
        }
        Ok(())
    }

    /// `check_name check_type` of the declarations of the last group
    /// (compiler/ml/typemod.ml:1523 and, for an interface, 801): a unit
    /// declares a type name once, else `Repeated_name`. OCaml asks before it
    /// checks the group; both are `Stop::Error`. 1 step a declaration.
    fn unique_names(&mut self) -> Result<(), Stop> {
        self.named.resize(self.scopes.names.len() as usize, 0);
        let group = self.decls.group as usize;
        for row in &self.decls.rows[group..group + self.decls.group_len as usize] {
            #[cfg(test)]
            super::steps::tick();
            let last = &mut self.named[row.name.0 as usize];
            if *last == self.generation {
                return Err(Stop::Error);
            }
            *last = self.generation;
        }
        Ok(())
    }

    /// The modules a unit starts with, opened in the current scope.
    /// `Pervasives` and `Stdlib` are passed over when there is no such unit,
    /// a module of an `-open` is an error then. It is looked up as any path is
    /// (`type_open_`, compiler/core/res_compmisc.ml:42-46): a module of an
    /// earlier open comes before a unit of its name. One name interned a
    /// component and [`Worker::open`] each.
    fn open_initial(&mut self, unit: &Unit<'_>, source: &mut dyn UnitSource) -> Result<(), Stop> {
        if !unit.opens.nopervasives {
            for name in ["Pervasives", "Stdlib"] {
                self.open_unit(name, source)?;
            }
        }
        for module in unit.opens.modules {
            if module != unit.name {
                self.open_path(module, source)?;
            }
        }
        Ok(())
    }

    /// Open the unit `name`; false when there is none.
    fn open_unit(&mut self, name: &str, source: &mut dyn UnitSource) -> Result<bool, Stop> {
        let name = self.scopes.names.intern(name);
        let Some(unit) = self.scopes.unit_by_name(name, source) else {
            return Ok(false);
        };
        self.st.modules.clear();
        let found = Found {
            item: Resolved::unit(unit),
            layer: NONE,
        };
        self.open(found, source)?;
        Ok(true)
    }

    /// Open the module a path names, as `open` of the path does.
    pub(super) fn open_path(
        &mut self,
        path: &str,
        source: &mut dyn UnitSource,
    ) -> Result<(), Stop> {
        let AnnotState {
            path: names,
            modules,
            ..
        } = &mut self.st;
        names.clear();
        names.extend(path.split('.').map(|name| self.scopes.names.intern(name)));
        let found = self
            .scopes
            .lookup_path(Namespace::Module, names, modules, source)
            .map_err(stop_of)?;
        self.open(found, source)
    }

    /// Open a module found through `AnnotState::modules`: its spelling, its
    /// shape, and one `Scopes::open`.
    fn open(&mut self, found: Found, source: &mut dyn UnitSource) -> Result<(), Stop> {
        let AnnotState {
            foreign, modules, ..
        } = &mut self.st;
        modules.push(found);
        let root = foreign.module_spelling(&mut self.scopes, source, modules, NONE);
        match self
            .scopes
            .module_shape(found.item, source)
            .map_err(stop_of)?
        {
            ModuleShape::Structure(table) => {
                self.scopes.open(table, NONE, root, 0);
                Ok(())
            }
            ModuleShape::Abstract(_) => Err(Stop::Declined(Declined::AbstractModule)),
            // `Structure_expected`.
            ModuleShape::Functor => Err(Stop::Error),
        }
    }

    /// Forget the unit (`Decls::reset`). O(1) a pool plus what the unit bound
    /// and read. The pattern names every field.
    pub fn reset(&mut self) {
        let Worker {
            c,
            scopes,
            decls,
            st,
            groups,
            named: _,
            generation: _,
            publisher: _,
        } = self;
        decls.reset(c, scopes, st);
        groups.clear();
    }
}

/// What a path of a module that is not found, or not built, means for the
/// unit. O(1).
fn stop_of(error: PathError) -> Stop {
    match error.kind {
        PathErrorKind::Abstract | PathErrorKind::Application | PathErrorKind::Unsupported => {
            Stop::Declined(foreign::declined(error.kind))
        }
        PathErrorKind::Unbound
        | PathErrorKind::UnboundModule
        | PathErrorKind::Functor
        | PathErrorKind::MissingAlias
        | PathErrorKind::RecursiveModule => Stop::Error,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<Items<'_>>(), 24);
        assert_eq!(std::mem::size_of::<Group>(), 8);
        assert_eq!(std::mem::size_of::<Checked<'_>>(), 8);
        assert_eq!(std::mem::size_of::<Opens<'_>>(), 24);
    }
}
