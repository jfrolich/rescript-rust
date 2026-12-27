//! A whole unit: which features of its parse tree decide that today's checker
//! takes it, and the walk over its items (CHECKER_REWRITE.md 10.19).
//!
//! [`scan_unit`] reads every item once, before the first node is made, and
//! answers with the first feature, in the order of the tree, that no slice
//! builds. It enters no annotation. What only the translation of an
//! annotation meets comes back from the walk with a reason of the same enum.
//! No reason has both as its judge: 10.19 has the table.

use super::decl::{Decls, ROW_OF, is_fixed};
use super::exhaust::check_delayed;
use super::expand::TypeTable;
use super::foreign;
use super::graph::{CONSTR, Graph, NONE, Ty};
use super::include::{Includes, Mismatch, Tables, Wanted};
use super::module::Structure;
use super::name_table::Name;
use super::names::{ModuleShape, PathError, PathErrorKind};
use super::publication::{Publisher, publish_unit};
use super::scope::{
    Binder, BinderKind, Found, HIDDEN, Namespace, Resolved, Scopes, TableId, UnitSource,
};
use super::segment::Segment;
use super::unify::Checker;
use super::walk::typetexp::{Annot, AnnotState};
use super::walk::{Error, ErrorKind, Leaving, WalkState, Walker};
use super::{Declined, Stop};
use crate::binary_ast::derive::plan::DerivedIdx;
use crate::diagnostics::WarningConfig;
use crate::parse_arena::{ExprIdx, LidentIdx, ModExprIdx, ModTypeIdx, ParseArena};
use crate::parser::ast::{
    Attribute, Attributes, ConstructorArguments, ConstructorDeclaration, CoreTypeDesc,
    ExtensionConstructor, Loc, ModuleBinding, ModuleDeclaration, ModuleExprDesc,
    ModuleTypeDeclaration, ModuleTypeDesc, OpenDescription, PrivateFlag, RecFlag, SignatureItem,
    SignatureItemDesc, StringLoc, StructureItem, StructureItemDesc, TypeDeclaration,
    TypeDeclarationOrigin, TypeKind, ValueBinding, ValueDescription,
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

/// What an item is to the checker. 24 bytes.
#[derive(Clone, Copy)]
pub enum Item<'a> {
    /// A group, and whether it is recursive.
    Types(bool, &'a [TypeDeclaration]),
    /// A `let`.
    Values(RecFlag, &'a [ValueBinding]),
    /// `exception E(..)`, `exception F = E`.
    Exception(&'a ExtensionConstructor),
    /// An expression that is an item, and the attributes of the item.
    Evaluated(ExprIdx, &'a Attributes),
    /// An external, or a value of an interface, and the location of the item (`val_loc`).
    Declared(&'a ValueDescription, u32),
    /// `module M = ..` whose right side is a path or a structure (`built_module`).
    Module(&'a ModuleBinding),
    /// `module M: {..}` or `module M = N` of an interface (`built_module_type`).
    ModuleOf(&'a ModuleDeclaration),
    /// `module type S = {..}`, `module type T = S`, `module type A` of an interface.
    ModuleType(&'a ModuleTypeDeclaration),
    Open(&'a OpenDescription),
    /// A derived item, which has a plan and no syntax.
    Derived(DerivedIdx),
    /// An attribute that says nothing to a checker of types.
    Nothing,
    Declined(Declined),
}

impl<'a> Items<'a> {
    /// O(1).
    pub(super) fn len(self) -> usize {
        match self {
            Items::Implementation(items) => items.len(),
            Items::Interface(items) => items.len(),
        }
    }

    /// The items of the structure `node`, a module expression of the unit whose items
    /// these are, or with [`SIGNATURE`] a module type of it; themselves for [`NONE`]. O(1).
    pub(super) fn inside(self, arena: &'a ParseArena, node: u32) -> Items<'a> {
        if node == NONE {
            return self;
        }
        if node & SIGNATURE != 0 {
            return match &arena.get_mod_type(ModTypeIdx(node & !SIGNATURE)).pmty_desc {
                ModuleTypeDesc::Pmty_signature(items) => Items::Interface(items),
                _ => unreachable!("a signature"),
            };
        }
        match &arena.get_mod_expr(ModExprIdx(node)).pmod_desc {
            ModuleExprDesc::Pmod_structure(items) => Items::Implementation(items),
            _ => unreachable!("a structure"),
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

    /// O(1) plus one comparison of an attribute's name: the one place that
    /// says what each kind of item is. No arm is a rest: a kind added to the
    /// tree does not compile until it is decided here.
    pub(super) fn item(self, arena: &'a ParseArena, at: usize) -> Item<'a> {
        let reason = match self {
            Items::Implementation(items) => match &items[at].pstr_desc {
                StructureItemDesc::Pstr_type(types) => {
                    return Item::Types(types.0 == RecFlag::Recursive, &types.1);
                }
                StructureItemDesc::Pstr_attribute(attribute) => return floating(arena, attribute),
                StructureItemDesc::Pstr_value((recursive, bindings)) => {
                    return Item::Values(*recursive, arena.vb_list(*bindings));
                }
                StructureItemDesc::Pstr_eval(evaluated) => {
                    return Item::Evaluated(evaluated.0, &evaluated.1);
                }
                StructureItemDesc::Pstr_primitive(value) => {
                    return value_item(arena, value, items[at].pstr_loc.0);
                }
                StructureItemDesc::Pstr_typext(_) => Declined::ExtensibleType,
                StructureItemDesc::Pstr_exception(declared) => return Item::Exception(declared),
                StructureItemDesc::Pstr_module(binding) => return module_item(arena, binding),
                StructureItemDesc::Pstr_recmodule(_) => Declined::RecursiveModule,
                StructureItemDesc::Pstr_modtype(declared) => {
                    return module_type_item(arena, declared);
                }
                StructureItemDesc::Pstr_open(open) => return open_item(arena, open),
                StructureItemDesc::Pstr_include(_) => Declined::Include,
                StructureItemDesc::Pstr_extension(_) | StructureItemDesc::Pstr_raw(_) => {
                    Declined::ExtensionItem
                }
                StructureItemDesc::Pstr_derived(idx) => return Item::Derived(*idx),
            },
            Items::Interface(items) => match &items[at].psig_desc {
                SignatureItemDesc::Psig_type(types) => {
                    return Item::Types(types.0 == RecFlag::Recursive, &types.1);
                }
                SignatureItemDesc::Psig_attribute(attribute) => return floating(arena, attribute),
                SignatureItemDesc::Psig_value(value) => {
                    return value_item(arena, value, items[at].psig_loc.0);
                }
                SignatureItemDesc::Psig_typext(_) => Declined::ExtensibleType,
                SignatureItemDesc::Psig_exception(declared) => return Item::Exception(declared),
                SignatureItemDesc::Psig_module(declared) => {
                    return declared_module(arena, declared);
                }
                SignatureItemDesc::Psig_recmodule(_) => Declined::RecursiveModule,
                SignatureItemDesc::Psig_modtype(declared) => {
                    return module_type_item(arena, declared);
                }
                SignatureItemDesc::Psig_open(open) => return open_item(arena, open),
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

/// An external, or a value of an interface. `@deprecated` is read where a value is
/// used (`Walker::enter_ident`), and is no reason here. One comparison an
/// attribute.
fn value_item<'a>(arena: &ParseArena, value: &'a ValueDescription, loc: u32) -> Item<'a> {
    if changes_warnings_any(arena, &value.pval_attributes) {
        Item::Declined(Declined::WarningAttribute)
    } else {
        Item::Declared(value, loc)
    }
}

/// The bit of a structure's node (`Items::inside`) that says a module type and not a
/// module expression.
const SIGNATURE: u32 = 1 << 31;

/// Whether the structure `node` is a module type (`Items::inside`). O(1).
pub(super) fn is_signature(node: u32) -> bool {
    node != NONE && node & SIGNATURE != 0
}

/// The right side of a module or module type that is built.
#[derive(Clone, Copy)]
pub(super) enum Built<'a> {
    /// A module type that has none.
    Abstract,
    Path(&'a Loc<LidentIdx>),
    /// Its node, for `Items::inside`.
    Structure(u32),
}

/// A module or module type that is an item, of an implementation or an interface.
#[derive(Clone, Copy)]
pub(super) struct ModuleForm<'a> {
    pub name: &'a StringLoc,
    pub loc: u32,
    pub attributes: &'a Attributes,
    pub built: Built<'a>,
    pub is_type: bool,
}

impl<'a> Item<'a> {
    /// The module or module type this item is, `None` for an item of another kind. O(1), and
    /// [`built_module`].
    pub(super) fn module(self, arena: &'a ParseArena) -> Option<ModuleForm<'a>> {
        let (name, loc, attributes, built) = match self {
            Item::Module(binding) => (
                &binding.pmb_name,
                binding.pmb_loc,
                &binding.pmb_attributes,
                built_module(arena, binding.pmb_expr),
            ),
            Item::ModuleOf(declared) => (
                &declared.pmd_name,
                declared.pmd_loc,
                &declared.pmd_attributes,
                built_module_type(arena, declared.pmd_type),
            ),
            Item::ModuleType(declared) => (
                &declared.pmtd_name,
                declared.pmtd_loc,
                &declared.pmtd_attributes,
                named_module_type(arena, declared),
            ),
            _ => return None,
        };
        Some(ModuleForm {
            name,
            loc: loc.0,
            attributes,
            built: built.expect("`Items::item` declined it"),
            is_type: matches!(self, Item::ModuleType(_)),
        })
    }
}

/// What `node` is, or why it is not built. O(1) plus one comparison an attribute.
pub(super) fn built_module(arena: &ParseArena, node: ModExprIdx) -> Result<Built<'_>, Declined> {
    let module = arena.get_mod_expr(node);
    if changes_warnings_any(arena, &module.pmod_attributes) {
        return Err(Declined::WarningAttribute);
    }
    match &module.pmod_desc {
        ModuleExprDesc::Pmod_ident(lid) => Ok(Built::Path(lid)),
        ModuleExprDesc::Pmod_structure(_) => Ok(Built::Structure(node.0)),
        ModuleExprDesc::Pmod_functor(_)
        | ModuleExprDesc::Pmod_apply(..)
        | ModuleExprDesc::Pmod_constraint(..)
        | ModuleExprDesc::Pmod_unpack(_)
        | ModuleExprDesc::Pmod_extension(_)
        | ModuleExprDesc::Pmod_await(_) => Err(Declined::Module),
    }
}

/// [`built_module`] of the type of a module in an interface.
fn built_module_type(arena: &ParseArena, node: ModTypeIdx) -> Result<Built<'_>, Declined> {
    let module = arena.get_mod_type(node);
    if changes_warnings_any(arena, &module.pmty_attributes) {
        return Err(Declined::WarningAttribute);
    }
    match &module.pmty_desc {
        ModuleTypeDesc::Pmty_alias(lid) => Ok(Built::Path(lid)),
        ModuleTypeDesc::Pmty_signature(_) => Ok(Built::Structure(node.0 | SIGNATURE)),
        ModuleTypeDesc::Pmty_ident(_)
        | ModuleTypeDesc::Pmty_functor(_)
        | ModuleTypeDesc::Pmty_with(_)
        | ModuleTypeDesc::Pmty_typeof(_)
        | ModuleTypeDesc::Pmty_extension(_) => Err(Declined::ModuleType),
    }
}

fn declared_module<'a>(arena: &ParseArena, declared: &'a ModuleDeclaration) -> Item<'a> {
    if changes_warnings_any(arena, &declared.pmd_attributes) {
        return Item::Declined(Declined::WarningAttribute);
    }
    match built_module_type(arena, declared.pmd_type) {
        Ok(_) => Item::ModuleOf(declared),
        Err(reason) => Item::Declined(reason),
    }
}

/// The right side of a named module type.
fn named_module_type<'a>(
    arena: &'a ParseArena,
    declared: &ModuleTypeDeclaration,
) -> Result<Built<'a>, Declined> {
    let Some(node) = declared.pmtd_type else {
        return Ok(Built::Abstract);
    };
    let module = arena.get_mod_type(node);
    match &module.pmty_desc {
        ModuleTypeDesc::Pmty_ident(_) if changes_warnings_any(arena, &module.pmty_attributes) => {
            Err(Declined::WarningAttribute)
        }
        ModuleTypeDesc::Pmty_ident(lid) => Ok(Built::Path(lid)),
        ModuleTypeDesc::Pmty_alias(_) => Err(Declined::ModuleType),
        _ => built_module_type(arena, node),
    }
}

fn module_type_item<'a>(arena: &ParseArena, declared: &'a ModuleTypeDeclaration) -> Item<'a> {
    if changes_warnings_any(arena, &declared.pmtd_attributes) {
        return Item::Declined(Declined::WarningAttribute);
    }
    match named_module_type(arena, declared) {
        Ok(_) => Item::ModuleType(declared),
        Err(reason) => Item::Declined(reason),
    }
}

fn module_item<'a>(arena: &ParseArena, binding: &'a ModuleBinding) -> Item<'a> {
    if changes_warnings_any(arena, &binding.pmb_attributes) {
        return Item::Declined(Declined::WarningAttribute);
    }
    match built_module(arena, binding.pmb_expr) {
        Ok(_) => Item::Module(binding),
        Err(reason) => Item::Declined(reason),
    }
}

fn open_item<'a>(arena: &ParseArena, open: &'a OpenDescription) -> Item<'a> {
    match changes_warnings_any(arena, &open.popen_attributes) {
        true => Item::Declined(Declined::WarningAttribute),
        false => Item::Open(open),
    }
}

/// A group of type declarations of the unit. 12 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Group {
    /// Its item.
    pub item: u32,
    /// The type index of its first declaration. The others follow it.
    pub first: u32,
    /// The structure it is an item of (`Items::inside`); [`NONE`]: the unit.
    pub structure: u32,
}

/// The first feature of the unit, in the order of its items, that no slice
/// builds. No `let`
/// is entered: what is in one declines where the walk meets it (CHECKER_REWRITE
/// 10.22, decision 91), and no module either.
///
/// Cost: 1 step an item and [`scan_group`]; nothing is allocated.
pub fn scan_unit(unit: &Unit<'_>) -> Result<(), Declined> {
    for at in 0..unit.items.len() {
        #[cfg(test)]
        super::steps::tick();
        match unit.items.item(unit.arena, at) {
            Item::Types(_, declarations) => scan_group(unit.arena, declarations)?,
            Item::Values(..)
            | Item::Evaluated(..)
            | Item::Declared(..)
            | Item::Exception(_)
            | Item::Module(_)
            | Item::ModuleOf(_)
            | Item::ModuleType(_)
            | Item::Open(_)
            | Item::Derived(_)
            | Item::Nothing => {}
            Item::Declined(reason) => return Err(reason),
        }
    }
    Ok(())
}

/// `unbuilt` of the declarations of a group, in the order of the tree. The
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
    if declaration.ptype_private == PrivateFlag::Private && is_fixed(arena, declaration) {
        // `t#row` would need the constraint too (typedecl.ml:1490), and a type
        // that holds itself through its alias a name (`name_recursion`,
        // 1474-1486).
        let aliased = declaration.ptype_manifest.is_some_and(|root| {
            matches!(
                arena.get_core_type(root).ptyp_desc,
                CoreTypeDesc::Ptyp_alias(_)
            )
        });
        if aliased || !declaration.ptype_cstrs.is_empty() {
            return Err(Declined::PrivateRow);
        }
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
            _ => continue,
        };
        return Err(reason);
    }
    match &constructor.pcd_args {
        ConstructorArguments::Pcstr_record(_) => return Err(Declined::InlineRecord),
        ConstructorArguments::Pcstr_tuple(arguments) if u16::try_from(arguments.len()).is_err() => {
            return Err(Declined::Arity);
        }
        ConstructorArguments::Pcstr_tuple(_) => {}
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
    /// `Clflags.keep_locs`: what it publishes says where it is written.
    pub keep_locations: bool,
    /// Which warnings are on when it begins; its attributes change them.
    pub warnings: &'a WarningConfig,
    pub opens: Opens<'a>,
}

/// The new checker of one worker thread: its predefined types, the names and
/// the units it has read, and the tables it checks one unit after another in.
pub struct Worker {
    pub c: Checker,
    pub scopes: Scopes,
    pub decls: Decls,
    pub st: AnnotState,
    pub w: WalkState,
    /// Scratch of [`Checked::publish`], and where the items of the units it
    /// named are declared.
    pub(super) publisher: Publisher,
    /// The inclusion of the unit in its interface.
    pub includes: Includes,
}

/// The declarations of a unit checked to its end, in the worker that checked
/// it: `WalkState::groups` and the rows of [`Worker::decls`]. The worker forgets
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
    /// The worker, still holding the unit.
    pub(super) fn worker(&mut self) -> &mut Worker {
        self.0
    }

    /// The unit as other units read it: `publication::publish_unit` with its
    /// cost. `unit` is what was checked, `deprecated` the text of its
    /// `@@deprecated`. `Err` for a unit with a module, whose rows are not built.
    pub fn publish(
        &mut self,
        unit: &Unit<'_>,
        deprecated: Option<&str>,
    ) -> Result<Segment, Declined> {
        match self.0.w.unpublished {
            true => Err(Declined::Module),
            false => Ok(publish_unit(self.0, unit, deprecated)),
        }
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
            w: WalkState::default(),
            publisher: Publisher::default(),
            includes: Includes::default(),
        };
        worker.w.reset();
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
    /// with the unit. A unit with an item that [`Item`] declines is
    /// `Stop::Declined`; one with a derived item whose plan does not hold is
    /// `Stop::General`, and is to be offered from its general form. So `Ok` says that every item was checked. The
    /// interface itself is a unit like any other.
    ///
    /// Cost: [`scan_unit`]; the opens, a few steps each; then `Walker::unit`; at the
    /// end [`Worker::check_exports`] and `Scopes::mark_exported`, or for a unit with an
    /// interface [`Worker::include_interface`], and [`check_delayed`]. A unit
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

    /// The error of an annotation that refuses the unit
    /// (`decl::Decls::annotation_error`), which the reset forgets. Until the
    /// reporter reads the worker. (R8c)
    #[cfg(test)]
    pub(super) fn check_unit_error(
        &mut self,
        unit: &Unit<'_>,
        source: &mut dyn UnitSource,
    ) -> Option<Box<crate::types::typemod::TypeModError>> {
        let walked = self.walk(unit, source);
        let error = self.decls.annotation_error.take();
        assert!(error.is_none() || walked == Err(Stop::Error));
        self.reset();
        error
    }

    /// [`Worker::check_unit`] without the reset.
    pub(super) fn walk(
        &mut self,
        unit: &Unit<'_>,
        source: &mut dyn UnitSource,
    ) -> Result<(), Stop> {
        debug_assert!(self.w.groups.is_empty(), "the unit before is forgotten");
        scan_unit(unit).map_err(Stop::Declined)?;
        self.scopes.warning_sets.start(unit.warnings.clone());
        self.scopes.enter();
        let own = self.scopes.names.intern(unit.name);
        self.scopes.hide_unit(own);
        self.open_initial(unit, source)?;
        let mut walker = self.walker(unit, source);
        let names = walker.unit()?;
        self.c.set_env(self.scopes.environment);
        // `type_implementation_more` (compiler/ml/typemod.ml:1829-1878): with an
        // interface neither the names in JavaScript nor the variables that are not
        // generic are asked of the implementation, and what the interface does not
        // have is not exported.
        if unit.has_interface {
            self.include_interface(unit, names, own, source)?;
        } else {
            self.check_exports(names)?;
            self.scopes.mark_exported(names.log);
        }
        check_delayed(&mut self.walker(unit, source))?;
        match self.w.rows.shared_node {
            true => Err(Stop::Declined(Declined::SharedNode)),
            false => Ok(()),
        }
    }

    /// The variables of the `let`s that are `@deprecated` with the binders an inclusion
    /// tells: only another unit sees that attribute, and the interface is one
    /// (compiler/ml/typemod.ml:1444-1469). Those of its modules are told of already. 1 step a
    /// variable, and a sort.
    pub(super) fn tell_deprecated_lets(&mut self) {
        if self.w.deprecated.is_empty() {
            return;
        }
        for row in &self.w.deprecated {
            let variables = &self.w.exports[row.start as usize..row.end as usize];
            for &variable in variables {
                #[cfg(test)]
                super::steps::tick();
                self.scopes.quiet_deprecations.push(variable);
            }
        }
        self.scopes.quiet_deprecations.sort_unstable();
    }

    /// The inclusion of the unit in its interface, which was compiled before it and is
    /// what `source` has of the unit's own name. It comes before the delayed checks: a
    /// match on a weak variable is checked with the type the interface gives it. The
    /// code of the unit does not see the interface, and it is not logged as read.
    ///
    /// Its error has the place of the item, or none: `Includes::mismatch` says whether
    /// the interface or the file has it. Below a module it is the file
    /// (`better_candidate_loc`, compiler/ml/includemod.ml:728). Cost: `Includes::include`. (R6f)
    fn include_interface(
        &mut self,
        unit: &Unit<'_>,
        have: Structure,
        own: Name,
        source: &mut dyn UnitSource,
    ) -> Result<(), Stop> {
        let Some(segment) = source.interface(unit.name) else {
            return Err(Stop::Declined(Declined::Interface));
        };
        let Some(published) = segment.signature.unit else {
            return Err(Stop::Declined(Declined::Interface));
        };
        self.tell_deprecated_lets();
        let want = Wanted {
            unit: self.scopes.known_unit(own, segment),
            signature: published.signature,
        };
        // The set the unit began with, which has the `@@warning`s before its first
        // item and none after it (`warning_scope`, compiler/ml/typemod.ml:1717).
        let last = std::mem::take(&mut self.scopes.warning_sets.current);
        let mut tables = Tables {
            c: &mut self.c,
            scopes: &mut self.scopes,
            decls: &mut self.decls,
            st: &mut self.st,
            w: &self.w,
            units: source,
            arena: unit.arena,
            items: unit.items,
        };
        let answer = self.includes.include(&mut tables, have, want);
        self.scopes.warning_sets.current = last;
        if answer == Err(Stop::Error) {
            let binder = match self.includes.mismatch {
                _ if self.includes.in_module => NONE,
                Some(Mismatch::Value { have, .. } | Mismatch::Type { have, .. }) => have.0,
                Some(
                    Mismatch::Missing { .. }
                    | Mismatch::Exception { .. }
                    | Mismatch::Module { .. }
                    | Mismatch::ModuleType { .. },
                )
                | None => NONE,
            };
            let loc = self.scopes.binders.loc.get(binder as usize);
            self.w.error = Some(Error {
                kind: ErrorKind::NotIncluded,
                loc: loc.copied().unwrap_or(NONE),
                a: binder,
            });
        }
        answer
    }

    /// The walk over `unit`. O(1).
    fn walker<'a>(&'a mut self, unit: &Unit<'a>, units: &'a mut dyn UnitSource) -> Walker<'a> {
        let Worker {
            c,
            scopes,
            decls,
            st,
            w,
            ..
        } = self;
        let annot = Annot {
            c,
            scopes,
            arena: unit.arena,
            st,
            units,
        };
        Walker {
            annot,
            decls,
            w,
            unit: unit.items,
            item: Item::Nothing,
        }
    }

    /// `check_js_names ~toplevel:true` and `check_nongen_schemes` of what the
    /// unit exports (compiler/ml/typemod.ml:1859-1864; the names of an interface too,
    /// compiler/core/js_implementation.ml:55): two values or modules with one name in
    /// JavaScript are an error (`Js_name_clash`), but for an external, which has
    /// none (655), and so is one whose type has a variable that is not generic
    /// (`Non_generalizable`, `Non_generalizable_module`). Before that one,
    /// [`Worker::shows_row_type`]: the inclusion in the inferred signature, that of a
    /// module's own values too.
    ///
    /// All names are asked before the first type.
    ///
    /// Cost: `JsNames::clash` in a unit that bound a module, an exception or a value
    /// whose name is odd in JavaScript, else nothing; when an item left such a variable, or the unit has a
    /// fixed type, 1 step a member of the unit and its modules. Then for a variable one
    /// `Checker::closed_schema` of all, each node once, and only for the error of the
    /// types one after another; for a fixed type a walk of each type.
    fn check_exports(&mut self, names: Structure) -> Result<(), Stop> {
        // Values of one name replace each other. Of two plain names, which have no `$`,
        // `Ext_ident.convert` (compiler/ext/ext_ident.ml) leaves one as it is, without
        // a `$`, or puts `$$` before it, a word of JavaScript; so it gives the same
        // for the same name only (`module::tests::plain_names_stay_apart`), and so it does
        // when `default` stays. So values with plain names are apart; what is no value
        // has the names compared (`BinderKind::js_field`).
        let clash = match self.w.odd_names || self.scopes.binders.js_others {
            true => self.w.js_names.clash(&mut self.scopes, names.log, true),
            false => {
                // Who binds a value in a new way has to call `Walker::export`.
                #[cfg(debug_assertions)]
                self.skipped_names_are_apart(names);
                None
            }
        };
        if let Some(binder) = clash {
            return Err(self.refuse(ErrorKind::JsNameClash, binder.0 as usize));
        }
        let fixed = !self.w.fixed_rows.is_empty();
        if !self.w.weak && !fixed {
            return Ok(());
        }
        let mut leaving = std::mem::take(&mut self.w.leaving);
        self.collect_exports(names, &mut leaving);
        // The inclusion in the inferred signature comes before the variables.
        let shown = if fixed {
            self.shown_row_type(&leaving)
        } else {
            None
        };
        let not_general = match self.w.weak && shown.is_none() {
            true => self.not_general(&leaving),
            false => None,
        };
        self.w.leaving = leaving;
        if let Some(value) = shown {
            return Err(self.refuse(ErrorKind::RowTypeInSignature, value as usize));
        }
        match not_general {
            Some(binder) => {
                let kind = match self.scopes.binders.kind[binder] {
                    BinderKind::Module => ErrorKind::NonGeneralizableModule,
                    _ => ErrorKind::NonGeneralizable,
                };
                Err(self.refuse(kind, binder))
            }
            None => Ok(()),
        }
    }

    /// What [`Worker::check_exports`] left out: no two names of the unit are one in
    /// JavaScript. Its steps are not counted.
    #[cfg(debug_assertions)]
    fn skipped_names_are_apart(&mut self, names: Structure) {
        let skipped = |worker: &mut Worker| {
            let js_names = &mut worker.w.js_names;
            js_names.clash(&mut worker.scopes, names.log, true)
        };
        #[cfg(test)]
        let clash = super::steps::uncounted(|| skipped(self));
        #[cfg(not(test))]
        let clash = skipped(self);
        assert!(clash.is_none(), "a value bound without `Walker::export`");
    }

    /// The values the unit exports, those of a module as one run.
    fn collect_exports(&self, names: Structure, leaving: &mut Leaving) {
        let Leaving {
            values,
            runs,
            tables,
        } = leaving;
        values.clear();
        runs.clear();
        for at in names.log as usize..self.scopes.log.len() {
            #[cfg(test)]
            super::steps::tick();
            let binder = self.scopes.log[at] as usize;
            let binders = &self.scopes.binders;
            if self.scopes.heads[binders.key[binder] as usize] != binder as u32
                || binders.used[binder] & HIDDEN != 0
            {
                continue;
            }
            match binders.kind[binder] {
                BinderKind::Let => values.push(binder as u32),
                BinderKind::Module => {
                    let table = TableId(binders.payload[binder]);
                    self.scopes.values_in(table, tables, values);
                }
                _ => continue,
            }
            runs.push((binder as u32, values.len() as u32));
        }
    }

    /// The type of a value of the unit. O(1).
    fn type_of(&self, value: u32) -> Ty {
        self.w.schemes[self.scopes.binders.payload[value as usize] as usize].ty
    }

    /// The first value or module the unit exports with a variable that is not generic.
    fn not_general(&mut self, leaving: &Leaving) -> Option<usize> {
        let Leaving { values, runs, .. } = leaving;
        let (rows, payloads) = (&self.w.schemes, &self.scopes.binders.payload);
        let ty = |&value: &u32| rows[payloads[value as usize] as usize].ty;
        if self.c.closed_schema(values.iter().map(ty)) {
            return None;
        }
        let mut start = 0;
        for &(binder, end) in runs {
            let end = end as usize;
            if !self.c.closed_schema(values[start..end].iter().map(ty)) {
                return Some(binder as usize);
            }
            start = end;
        }
        None
    }

    /// The first value whose type shows the `t#row` of a fixed type; of a module the
    /// first in it.
    #[cold]
    fn shown_row_type(&mut self, leaving: &Leaving) -> Option<u32> {
        let mut start = 0;
        for &(_, end) in &leaving.runs {
            let mut first = None;
            for &value in &leaving.values[start..end as usize] {
                if first.is_none_or(|first| value < first)
                    && self.shows_row_type(self.type_of(value), value)
                {
                    first = Some(value);
                }
            }
            if first.is_some() {
                return first;
            }
            start = end as usize;
        }
        None
    }

    /// Whether the type of a value has a `t#row` in it, outside of `t` itself, that is
    /// declared in a structure around the value: OCaml's inclusion of the unit in the
    /// signature inferred for it refuses the value, whatever an interface shows
    /// (CHECKER_REWRITE.md, "R6b as designed"). One of another unit, and one the value
    /// names through a module, is accepted (`is_constr_row ~allow_ident:false`,
    /// compiler/ml/btype.ml:218-223). 1 step a node, a binary search a `t#row`.
    fn shows_row_type(&mut self, root: Ty, value: u32) -> bool {
        let c = &mut self.c;
        let generation = c.fresh_marks();
        let base = c.g.work.len();
        c.g.work.push(root);
        while c.g.work.len() > base {
            let ty = c.g.work.pop().expect("above the base");
            let ty = c.g.repr(ty);
            if std::mem::replace(&mut c.marks[ty.0 as usize], generation) == generation {
                continue;
            }
            #[cfg(test)]
            super::steps::tick();
            let node = c.g.nodes[ty.0 as usize];
            if node.tag() == CONSTR && self.decls.row_of(node.a).flags & ROW_OF != 0 {
                let binder = self.decls.uses.binders[node.a as usize][0];
                let rows = &self.w.fixed_rows;
                let at = rows.binary_search_by_key(&binder, |row| row.binder);
                if value < rows[at.expect("a row of the unit")].end {
                    c.g.work.truncate(base);
                    return true;
                }
            }
            let mut at = 0;
            while let Some(child) = c.child(node, at) {
                c.g.work.push(child);
                at += 1;
            }
        }
        false
    }

    /// The error `kind` of a value or module the unit exports. O(1).
    #[cold]
    fn refuse(&mut self, kind: ErrorKind, binder: usize) -> Stop {
        self.w.error = Some(Error {
            kind,
            loc: self.scopes.binders.loc[binder],
            a: binder as u32,
        });
        Stop::Error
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
        let path = self.scopes.path_row(modules, found);
        modules.push(found);
        let root = foreign.module_instance(&mut self.scopes, source, modules, NONE);
        match self
            .scopes
            .module_shape(found.item, source)
            .map_err(stop_of)?
        {
            ModuleShape::Structure(table) => {
                let open = self.scopes.open(table, NONE, root, 0);
                self.scopes.opens[open as usize].path = path;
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
            w,
            publisher: _,
            includes,
        } = self;
        decls.reset(c, scopes, st);
        w.reset();
        includes.reset();
    }
}

/// `binder`, a value an item bound, when the unit exports it: no later value
/// has the name. The scope of the unit is still open. 1 step.
pub(super) fn exported(scopes: &Scopes, binder: Binder) -> Option<Binder> {
    #[cfg(test)]
    super::steps::tick();
    let key = scopes.binders.key[binder.0 as usize];
    (scopes.heads[key as usize] == binder.0).then_some(binder)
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
        assert_eq!(std::mem::size_of::<Item<'_>>(), 24);
        assert_eq!(std::mem::size_of::<Group>(), 12);
        assert_eq!(std::mem::size_of::<Checked<'_>>(), 8);
        assert_eq!(std::mem::size_of::<Opens<'_>>(), 24);
    }
}
