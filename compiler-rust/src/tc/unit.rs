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
use super::name_table::Name;
use super::names::{ModuleShape, PathError, PathErrorKind};
use super::publication::{Publisher, publish_unit};
use super::scope::{Binder, BinderKind, Found, Key, Namespace, Resolved, Scopes, UnitSource};
use super::segment::Segment;
use super::unify::Checker;
use super::walk::typetexp::{Annot, AnnotState};
use super::walk::{Error, ErrorKind, WalkState, Walker};
use super::{Declined, Stop};
use crate::binary_ast::derive::plan::DerivedIdx;
use crate::diagnostics::WarningConfig;
use crate::js_ir::printer::convert_ident_cow;
use crate::parse_arena::{ExprIdx, ParseArena};
use crate::parser::ast::{
    Attribute, Attributes, ConstructorArguments, ConstructorDeclaration, CoreTypeDesc,
    ExtensionConstructor, PrivateFlag, RecFlag, SignatureItem, SignatureItemDesc, StructureItem,
    StructureItemDesc, TypeDeclaration, TypeDeclarationOrigin, TypeKind, ValueBinding,
    ValueDescription,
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
pub(super) enum Item<'a> {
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
                StructureItemDesc::Pstr_module(_) => Declined::Module,
                StructureItemDesc::Pstr_recmodule(_) => Declined::RecursiveModule,
                StructureItemDesc::Pstr_modtype(_) => Declined::ModuleType,
                StructureItemDesc::Pstr_open(_) => Declined::Open,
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

/// A group of type declarations of the unit. 8 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Group {
    /// Its item.
    pub item: u32,
    /// The type index of its first declaration. The others follow it.
    pub first: u32,
}

/// The first feature of the unit, in the order of its items, that no slice
/// builds. A unit with an interface declines when nothing else does: its
/// inclusion in the interface is a part of its check and is not built. No `let`
/// is entered: what is in one declines where the walk meets it (CHECKER_REWRITE
/// 10.22, decision 91).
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
            | Item::Derived(_)
            | Item::Nothing => {}
            Item::Declined(reason) => return Err(reason),
        }
    }
    if unit.has_interface {
        return Err(Declined::Interface);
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
        if !is_fixed(arena, declaration) {
            return Err(Declined::PrivateType);
        }
        // `t#row` would need the constraint too (typedecl.ml:1490), and a type
        // that holds itself through its alias a name (`name_recursion`,
        // 1474-1486).
        let aliased = declaration.ptype_manifest.is_some_and(|root| {
            matches!(arena.get_core_type(root).ptyp_desc, CoreTypeDesc::Ptyp_alias(_))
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
                // The parser takes the first `@as` that is a name out of the
                // attributes. A second one is an error; one that is no name is
                // not read (compiler/ml/record_runtime.ml:57-63).
                if label.pld_runtime_name.is_some() {
                    return Err(Declined::RecordAttribute);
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
    /// The groups of the unit being checked, in the order of its items.
    pub groups: Vec<Group>,
    /// For each item that binds values, in order: the length of
    /// `WalkState::exports` after it.
    pub(super) values: Vec<u32>,
    /// The binder of each exception of the unit, in the order of its items.
    pub(super) extensions: Vec<Binder>,
    /// By [`Name`](super::name_table::Name): the generation of the unit that
    /// last declared a type of that name; `generation` is one a unit.
    named: Vec<u32>,
    /// The same for the values a unit exports, by the name JavaScript gives
    /// them.
    js_names: Vec<u32>,
    /// The same for its exceptions. (R5b-6)
    exceptions: Vec<u32>,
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
    /// The worker, still holding the unit.
    pub(super) fn worker(&mut self) -> &mut Worker {
        self.0
    }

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
            w: WalkState::default(),
            groups: Vec::new(),
            values: Vec::new(),
            extensions: Vec::new(),
            named: Vec::new(),
            js_names: Vec::new(),
            exceptions: Vec::new(),
            generation: 0,
            publisher: Publisher::default(),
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
    /// with the unit. An implementation with an interface, and any unit with
    /// an item that [`Item`] declines, is
    /// `Stop::Declined`; one with a derived item whose plan does not hold is
    /// `Stop::General`, and is to be offered from its general form. So `Ok` says that every item was checked. The
    /// interface itself is a unit like any other.
    ///
    /// Cost: [`scan_unit`]; the opens, a few steps each; then
    /// `Decls::check_group` of each group and 1 step a declaration, and
    /// `Walker::value_item` of each `let` and
    /// `Walker::declared_value` of each external and value of an interface; at the end 1
    /// step a value and [`check_delayed`]. A unit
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
        scan_unit(unit).map_err(Stop::Declined)?;
        self.scopes.warning_sets.start(unit.warnings.clone());
        self.scopes.enter();
        let own = self.scopes.names.intern(unit.name);
        self.scopes.hide_unit(own);
        self.open_initial(unit, source)?;
        self.scopes.enter();
        let bound = self.scopes.log.len() as u32;
        self.generation = match self.generation.checked_add(1) {
            Some(generation) => generation,
            None => {
                self.named.clear();
                self.js_names.clear();
                self.exceptions.clear();
                1
            }
        };
        for at in 0..unit.items.len() {
            // Of the module after `Pervasives`, an open, a group.
            self.c.set_env(self.scopes.environment);
            match unit.items.item(unit.arena, at) {
                Item::Types(recursive, group) => {
                    // The declarations are later than every type of a value so
                    // far, so a variable left in one cannot become them
                    // (`init_def (Ident.current_time ())`,
                    // compiler/ml/typemod.ml:1696; `get_level`,
                    // compiler/ml/ctype.ml:562). Without such a variable
                    // nothing could, and they have no scope.
                    if self.w.weak {
                        self.c.g.begin_def();
                    }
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
                    decls.check_group(&mut annot, recursive, group)?;
                    self.unique_names()?;
                    let first = self.decls.group;
                    if self.w.weak {
                        let scope = self.c.g.level;
                        // The `t#row` of the group too.
                        let rows = self.decls.group_rows..first + self.decls.group_len;
                        self.c.types.scoped += rows.len() as u32;
                        for type_index in rows {
                            self.c.types.rows[type_index as usize].scope = scope;
                        }
                    }
                    self.groups.push(Group {
                        item: at as u32,
                        first,
                    });
                }
                Item::Values(recursive, bindings) => {
                    self.w.rows.begin(unit.arena);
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
                        units: source,
                    };
                    Walker { annot, decls, w }.value_item(recursive, bindings)?;
                    self.values.push(self.w.exports.len() as u32);
                }
                Item::Evaluated(expression, attributes) => {
                    self.w.rows.begin(unit.arena);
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
                        units: source,
                    };
                    Walker { annot, decls, w }.expression_item(expression, attributes)?;
                }
                Item::Declared(value, loc) => {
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
                        units: source,
                    };
                    Walker { annot, decls, w }.declared_value(value, loc)?;
                    self.values.push(self.w.exports.len() as u32);
                }
                Item::Exception(declared) => {
                    self.unique_exception(unit.arena, declared)?;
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
                        units: source,
                    };
                    let arms = matches!(unit.items, Items::Implementation(_));
                    let binder = Walker { annot, decls, w }.exception_item(declared, arms)?;
                    self.extensions.push(binder);
                }
                Item::Derived(idx) => {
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
                        units: source,
                    };
                    Walker { annot, decls, w }.derived_item(idx)?;
                    self.values.push(self.w.exports.len() as u32);
                }
                Item::Nothing => {}
                Item::Declined(reason) => return Err(Stop::Declined(reason)),
            }
        }
        self.c.set_env(self.scopes.environment);
        self.check_values()?;
        self.scopes.mark_exported(bound);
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
            units: source,
        };
        check_delayed(&mut Walker { annot, decls, w })
    }

    /// Value `at` of `WalkState::exports` when the unit exports it: no later
    /// value of the name replaced it (`simplify_signature`,
    /// compiler/ml/typemod.ml:684-697). 1 step.
    pub(super) fn exported(&self, at: usize) -> Option<Binder> {
        exported(&self.scopes, self.w.exports[at])
    }

    /// `check_js_names ~toplevel:true` and `check_nongen_schemes` of what the
    /// unit exports (compiler/ml/typemod.ml:1859-1864; the names of an interface too,
    /// compiler/core/js_implementation.ml:55): two values with one name in
    /// JavaScript are an error (`Js_name_clash`), but for an external, which has
    /// none (655), and so is one whose type has a variable that is not generic
    /// (`Non_generalizable`). Before that one, [`Worker::shows_row_type`].
    ///
    /// All names are asked before the first type.
    ///
    /// Cost: 1 step a value, O(the names' bytes); in a unit with a fixed type a
    /// walk of each type; when an item left such a
    /// variable 1 step more and `Checker::closed_schema` of each. A name JavaScript cannot
    /// have, and only that, is spelled anew, which allocates.
    fn check_values(&mut self) -> Result<(), Stop> {
        for at in 0..self.w.exports.len() {
            let Some(binder) = self.exported(at) else {
                continue;
            };
            let binder = binder.0 as usize;
            if self.scopes.binders.kind[binder] == BinderKind::External {
                continue;
            }
            let name = self.js_name(Key(self.scopes.binders.key[binder]).name());
            if name.0 as usize >= self.js_names.len() {
                self.js_names.resize(self.scopes.names.len() as usize, 0);
            }
            let last = &mut self.js_names[name.0 as usize];
            if *last == self.generation {
                return Err(self.refuse(ErrorKind::JsNameClash, binder));
            }
            *last = self.generation;
        }
        // The inclusion in the inferred signature comes before the variables.
        if self.decls.row_types != 0 {
            for at in 0..self.w.exports.len() {
                let Some(binder) = self.exported(at) else {
                    continue;
                };
                let scheme = self.scopes.binders.payload[binder.0 as usize];
                let ty = self.w.schemes[scheme as usize].ty;
                if self.shows_row_type(ty) {
                    return Err(self.refuse(ErrorKind::RowTypeInSignature, binder.0 as usize));
                }
            }
        }
        if !self.w.weak {
            return Ok(());
        }
        for at in 0..self.w.exports.len() {
            let Some(binder) = self.exported(at) else {
                continue;
            };
            let binder = binder.0 as usize;
            let scheme = self.scopes.binders.payload[binder];
            let ty = self.w.schemes[scheme as usize].ty;
            if !self.c.closed_schema([ty]) {
                return Err(self.refuse(ErrorKind::NonGeneralizable, binder));
            }
        }
        Ok(())
    }

    /// Whether the type of a value has a `t#row` of this unit in it, outside of `t`
    /// itself: OCaml's inclusion of the unit in the signature inferred for it
    /// refuses the value, whatever an interface shows (CHECKER_REWRITE.md, "R6b as
    /// designed"). One of another unit is accepted. 1 step a node.
    fn shows_row_type(&mut self, root: Ty) -> bool {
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
                c.g.work.truncate(base);
                return true;
            }
            let mut at = 0;
            while let Some(child) = c.child(node, at) {
                c.g.work.push(child);
                at += 1;
            }
        }
        false
    }

    /// The error `kind` of a value the unit exports. O(1).
    #[cold]
    fn refuse(&mut self, kind: ErrorKind, binder: usize) -> Stop {
        self.w.error = Some(Error {
            kind,
            loc: self.scopes.binders.loc[binder],
            a: binder as u32,
        });
        Stop::Error
    }

    /// The name of a value of the unit in JavaScript (`Ext_ident.convert`;
    /// `default` stays, compiler/ml/typemod.ml:666-668). O(its bytes).
    fn js_name(&mut self, name: Name) -> Name {
        let text = self.scopes.names.text(name);
        if text == "default" {
            return name;
        }
        match convert_ident_cow(text) {
            std::borrow::Cow::Borrowed(same) if same.len() == text.len() => name,
            other => {
                let other = other.into_owned();
                self.scopes.names.intern(&other)
            }
        }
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

    /// `check_name check_typext` (compiler/ml/typemod.ml:1541): a unit has one
    /// exception of a name, else `Repeated_name` at the second one's, before its
    /// arguments are read. O(1), no step. (R5b-6)
    fn unique_exception(
        &mut self,
        arena: &ParseArena,
        declared: &ExtensionConstructor,
    ) -> Result<(), Stop> {
        let written = &declared.pext_name;
        let name = self
            .st
            .strs
            .name(arena, &mut self.scopes.names, written.txt);
        let at = name.0 as usize;
        if at >= self.exceptions.len() {
            self.exceptions.resize(self.scopes.names.len() as usize, 0);
        }
        if std::mem::replace(&mut self.exceptions[at], self.generation) == self.generation {
            self.w.error = Some(Error {
                kind: ErrorKind::RepeatedExtension,
                loc: written.loc.0,
                a: name.0,
            });
            return Err(Stop::Error);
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
        let path = self.scopes.path_row(modules, found);
        modules.push(found);
        let root = foreign.module_spelling(&mut self.scopes, source, modules, NONE);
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
            groups,
            values,
            extensions,
            named: _,
            js_names: _,
            exceptions: _,
            generation: _,
            publisher: _,
        } = self;
        decls.reset(c, scopes, st);
        w.reset();
        groups.clear();
        values.clear();
        extensions.clear();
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
        assert_eq!(std::mem::size_of::<Group>(), 8);
        assert_eq!(std::mem::size_of::<Checked<'_>>(), 8);
        assert_eq!(std::mem::size_of::<Opens<'_>>(), 24);
    }
}
