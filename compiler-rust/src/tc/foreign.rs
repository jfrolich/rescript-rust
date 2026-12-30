//! The types of other units a unit names (R5a-2b; CHECKER_REWRITE.md 10.18).
//!
//! A type of another unit is a row of the unit's own `expand::TypeTable`,
//! made when an annotation first names it, or when the manifest of such a
//! type does. The row is a translation of what the other unit published:
//! arity, flags and variance are copied, and the manifest becomes a template
//! of this unit's graph whose constructors have this unit's type indices.
//! From then on the kernel reads it as it reads a declaration of the unit: an
//! expansion never reads a segment, never looks a name up and never hashes.
//!
//! The identity of a type is the unit and the `type_declarations` row that
//! declares it: ONE row, its DECLARATION ROW, however it is reached.
//! [`ForeignTypes::slots`] has one entry for each such row, which holds the
//! type's index in this unit or `NONE`.
//!
//! A path through a module alias is a SPELLING, an instance of the module
//! (`instance::Instances`), whose types have rows of their own, because
//! OCaml keeps the path written and prints it (`expand_abbrev_gen`,
//! compiler/ml/ctype.ml:1208-1213; `scrape_alias` and `prefix_idents`,
//! compiler/ml/env.ml:1487-1555). Of a type without a manifest, or with a
//! private one, it is an `expand::ALIAS` row that expands to the declaration
//! row. An abbreviation expands at once to its body, in which what its own signature
//! declares has the spelling's module before it: `Top.M.pair` is
//! `(Top.M.t, Top.M.t)`, not `(Mid.t, Mid.t)`. Its row is an abbreviation with
//! a manifest translated for that route.
//!
//! A value of another unit is found by the same rules and its type translated by
//! the same walk ([`ForeignTypes::value`], CHECKER_REWRITE.md 10.22): generic nodes
//! of this unit's graph, once a value and spelling, which the walk over
//! expressions then uses as it uses a value of the unit. (R5b-1)
//!
//! Nothing here is shared between workers. A segment is read and never
//! written.

use super::Declined;
use super::aliased::OwnTypes;
use super::decl::{
    MEMBER_ARGS_SHIFT, MEMBER_FIELDS, MEMBER_LITERAL, MEMBER_MUTABLE, MEMBER_OPTIONAL,
    MEMBER_RESULT, MEMBER_WARNS, MemberRow, capture_manifest, own_type, shape_of_params,
};
use super::expand::{
    ABBREV, ALIAS, DATATYPE, IMMEDIATE_TYPE, LOCAL, MAY_NEG, MAY_POS, PLAIN_PARAMS, PREDEF,
    PRIVATE, ROW_TYPE, Scope, TypeInfo,
};
use super::graph::{ARROW, CONSTR, GENERIC, NONE, Node, Param, TUPLE, Ty, VAR};
use super::instance::{Given, Instances};
use super::module_place::Waiting;
use super::name_table::Name;
use super::names::{ModuleShape, PathErrorKind, PathWalk, READ, TypeTarget};
use super::rows::cell_node;
use super::scope::{Found, Scopes, UnitSource};
use super::segment::{
    AttributePayloadRow, ConstructorArgumentsRow, DECL_IMMEDIATE, DECL_PRIVATE, DeclarationKind,
    EXTENDED, ExtraDescriptor, Range, RowFieldKind, Segment, SemanticStringValue, TypeDecl,
    VariantRow,
};
use super::template::{Child, Forward, RELATIVE, Template, child, parameters, slots};
use super::unify::Checker;
use crate::fast_hash::AHashMap;
use bases::Bases;

/// `module N = M` of this unit: 12 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
struct Alias {
    binder: u32,
    /// The structure it is declared in, of `OwnTypes`.
    structure: u32,
    /// `TypeInfo::scope` of the types spelled through it: of `N.t` OCaml asks when `N`
    /// was made (`Path.binding_time`, compiler/ml/ctype.ml:562-569), and one that would
    /// leave is expanded to what `M` calls it.
    scope: Scope,
}

/// The parameters of the types without `expand::PLAIN_PARAMS`: as they are
/// declared, generic nodes. Read by an annotation that names such a type
/// (`Annot::unify_params`) and by step 18, one load. (R5a-8)
#[derive(Default)]
pub struct DeclaredParams {
    /// By type index: where the type's start in `nodes`, or `NONE`; a type
    /// beyond the end has none.
    pub of: Vec<u32>,
    pub nodes: Vec<Ty>,
    /// By type index: the type's rows of `patterns`; [`UNREAD`] before an
    /// annotation names it, `[0, 0]` for one that has none.
    patterns_of: Vec<[u32; 2]>,
    /// The types of the parameters, each after the one it is a child of.
    pub(super) patterns: Vec<Pattern>,
    /// By graph node: its row of `patterns`, when that row has the node. Any
    /// other entry says nothing, so none is ever cleared.
    seen: Vec<u32>,
}

/// A type below the declared parameters of a type, and where in the arguments
/// what it stands for is. 16 bytes.
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Pattern {
    pub node: Ty,
    /// The row it is a child of, from the type's first, or `NONE` for a
    /// parameter; and the position there.
    pub parent: u32,
    pub at: u32,
    /// The row that has this node already, or `NONE`.
    pub same: u32,
}

/// [`DeclaredParams::patterns_of`] of a type that was not asked for.
const UNREAD: [u32; 2] = [NONE, 0];

impl DeclaredParams {
    /// The parameters of a type. O(1) amortized and a copy of them.
    pub(super) fn add(&mut self, type_index: u32, params: &[Ty]) {
        let first = self.nodes.len() as u32;
        self.nodes.extend_from_slice(params);
        self.start(type_index, first);
    }

    /// O(1) amortized: the parameters of a type start at `first`.
    fn start(&mut self, type_index: u32, first: u32) {
        let at = type_index as usize;
        if at >= self.of.len() {
            self.of.resize(at + 1, NONE);
        }
        self.of[at] = first;
    }

    /// O(1): a variable of the parameters was bound, so what
    /// [`DeclaredParams::patterns`] read of them is read again.
    pub(super) fn read_again(&mut self, type_index: u32) {
        if let Some(rows) = self.patterns_of.get_mut(type_index as usize) {
            *rows = UNREAD;
        }
    }

    /// The rows of [`DeclaredParams::patterns`] of a type of `arity`
    /// parameters; empty when a type below them is an abbreviation, which can
    /// stand for an argument of another structure, or no plain node. O(1),
    /// and the first time 2 steps a node.
    pub(super) fn patterns(
        &mut self,
        c: &mut Checker,
        type_index: u32,
        arity: u32,
    ) -> std::ops::Range<usize> {
        let index = type_index as usize;
        if index >= self.patterns_of.len() {
            self.patterns_of.resize(index + 1, UNREAD);
        }
        let [first, end] = self.patterns_of[index];
        if first != NONE {
            return first as usize..end as usize;
        }
        let first = self.patterns.len();
        let start = self.of[index] as usize;
        self.seen.resize(self.seen.len().max(c.g.nodes.len()), 0);
        for at in 0..arity {
            let node = c.g.repr(self.nodes[start + at as usize]);
            self.pattern(first, node, NONE, at);
        }
        let mut row = first;
        while let Some(&Pattern { node: ty, same, .. }) = self.patterns.get(row) {
            #[cfg(test)]
            super::steps::tick();
            let node = c.g.nodes[ty.0 as usize];
            let expands =
                node.tag() == CONSTR && c.types.info(node.a).flags & (ABBREV | ALIAS) != 0;
            if node.head & EXTENDED != 0 || expands {
                self.patterns.truncate(first);
                break;
            }
            let mut at = 0;
            while let Some(child) = c.child(node, at).filter(|_| same == NONE) {
                let child = c.g.repr(child);
                self.pattern(first, child, (row - first) as u32, at);
                at += 1;
            }
            row += 1;
        }
        self.patterns_of[index] = match self.patterns.len() {
            end if end == first => [0, 0],
            end => [first as u32, end as u32],
        };
        first..self.patterns.len()
    }

    /// O(1): one row, for a type whose rows start at `first`.
    fn pattern(&mut self, first: usize, node: Ty, parent: u32, at: u32) {
        #[cfg(test)]
        super::steps::tick();
        let row = self.patterns.len();
        let seen = std::mem::replace(&mut self.seen[node.0 as usize], row as u32) as usize;
        let met = seen >= first
            && self
                .patterns
                .get(seen)
                .is_some_and(|other| other.node == node);
        if met {
            self.seen[node.0 as usize] = seen as u32;
        }
        let same = if met { (seen - first) as u32 } else { NONE };
        self.patterns.push(Pattern {
            node,
            parent,
            at,
            same,
        });
    }

    /// O(1): forget the unit. No predefined type has an entry.
    pub(super) fn clear(&mut self) {
        let DeclaredParams {
            of,
            nodes,
            patterns_of,
            patterns,
            seen: _,
        } = self;
        of.clear();
        nodes.clear();
        patterns_of.clear();
        patterns.clear();
    }
}

/// A type and the spelling of the module it is read from (`NONE`: no alias
/// on the way): what has one row. 16 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Named {
    pub target: TypeTarget,
    pub instance: u32,
}

/// A type of another unit that this unit has a row for: 16 bytes, in the
/// order entered, which is the order of the type indices. What is not
/// translated, its members above all, is read from the declaration this row
/// names, by the slice that needs it (CHECKER_REWRITE 10.18, decision 47).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct ForeignType {
    /// An index of `Scopes::units`.
    pub unit: u32,
    /// A row of its segment's `type_declarations`.
    pub declaration: u32,
    pub type_index: u32,
    /// The spelling of its module, `NONE` for the declaration row.
    pub instance: u32,
}

/// An exception of another unit that this unit names: 12 bytes. Two are the
/// same when their paths are (`compiler/ml/types.ml:297`), so one has a row a
/// spelling, as a type has. (R5b-6)
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(C)]
pub struct ForeignException {
    /// An index of `Scopes::units`.
    pub unit: u32,
    /// A row of its segment's `extensions`.
    pub extension: u32,
    /// The spelling of its module, [`NONE`] without an alias on the way.
    pub instance: u32,
}

/// Where a published type is read from: its unit, and the instance of the
/// module it is a member of. 8 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Origin {
    /// An index of `Scopes::units`.
    pub unit: u32,
    /// `NONE` when no alias and no module of a named module type is on the way.
    pub instance: u32,
}

/// A value of another unit that this unit uses, one row a spelling: 12 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct ForeignValue {
    /// A row of `Scopes::imported_members`.
    pub member: u32,
    /// The spelling of its module, `NONE` without an alias on the way.
    pub instance: u32,
    /// What the walk keeps for it, `WalkState::schemes`.
    pub scheme: u32,
}

/// The table of a worker: which declarations of the units it knows this unit
/// has entered.
#[derive(Default)]
pub struct ForeignTypes {
    /// Where the entries of each unit in `slots` start. Kept for the worker, as
    /// `Scopes::units` is.
    bases: Bases,
    /// By [`Bases::entry`] of a declaration: the type index in this unit, or
    /// `NONE`. The entries are kept for the worker, what they hold is the
    /// unit's: [`ForeignTypes::reset`] takes back what `rows` lists.
    slots: Vec<u32>,
    /// Where the entries of each unit in `path_types` start, as `bases`.
    path_bases: Bases,
    /// By [`Bases::entry`] of a `paths` row: the type index of what it names in a type
    /// read without an alias before it, or `NONE`. As in `slots` the entries are the
    /// worker's and what they hold is the unit's, listed in `paths`.
    path_types: Vec<u32>,
    /// The entries of `path_types` this unit wrote.
    paths: Vec<u32>,
    /// The types entered in this unit.
    pub rows: Vec<ForeignType>,
    /// The entries of `slots` that name a type this unit declares
    /// ([`ForeignTypes::stand_for`]). They have no row in `rows`.
    stand_ins: Vec<u32>,
    /// The unit those are declared in.
    stand_ins_of: Option<u32>,
    /// By row of `Scopes::imported_members`, for a value without a spelling: its
    /// row of `values`, or `NONE`; one beyond the end has none. The
    /// entries are the worker's, what they hold is the unit's, as in `slots`.
    value_slots: Vec<u32>,
    /// The values used in this unit, which an identifier's `ExprRow::resolved` names.
    pub values: Vec<ForeignValue>,
    /// By [`Name`]: the type index of a predefined type, or `NONE`; a name
    /// beyond the end is none. Written once, by
    /// [`ForeignTypes::set_predefined`].
    predefined: Vec<u32>,
    /// By node of the template being translated, and after them by node its unit
    /// shares (`Segment::nodes`): the node made for it, live
    /// when its generation is `generation`. A template of a declaration with
    /// members holds their types too, so only the nodes reached are written.
    forward: Vec<Forward>,
    generation: u32,
    /// Scratch of [`ForeignTypes::translate`]: the template's nodes still to
    /// be filled, as they are met.
    work: Vec<u32>,
    /// Scratch of the same: the parameters of the declaration.
    params: Vec<Ty>,
    /// The modules this unit named through an alias, and what it read from them.
    pub instances: Instances,
    /// The aliases of modules this unit declares, by binder.
    aliases: Vec<Alias>,
    /// The types of this unit named through one, and where each is declared.
    pub own: OwnTypes,
    /// The aliases and the names of module types whose path goes through an alias or a
    /// module of a named module type: the binder, and the instance of the path, for a
    /// module type that of the modules before it. The binders ascend.
    pub alias_names: Vec<(u32, u32)>,
    /// Scratch of `module_place`.
    pub(super) waiting: Vec<Waiting>,
    /// The exceptions of other units this unit names, in the order met, and by
    /// exception its row in `Decls::members`. A hash map for the reason of
    /// `instances`; asked once an exception written. (R5b-6)
    pub exceptions: Vec<ForeignException>,
    exception_rows: AHashMap<ForeignException, u32>,
    /// The type of each name of one the source writes, in the order resolved
    /// (`Annot::use_type`): what the unit reads by naming it, whatever becomes of the
    /// type. A name written twice is there twice.
    pub named: Vec<u32>,
    /// Scratch of `Scopes::published_type`.
    walk: PathWalk,
}

impl ForeignTypes {
    /// The lengths of the tables by path.
    #[cfg(test)]
    pub fn path_lengths(&self) -> [usize; 2] {
        [self.path_types.len(), self.paths.len()]
    }

    /// Forget the unit: the entries it wrote, by its own list, and the list.
    /// O(types entered + exceptions named + values used + what `instances` has and
    /// paths read), 1 step each; no pool is freed. `bases`, `slots` and
    /// `predefined` are the worker's, `forward` is dated by `generation`,
    /// which only grows. The pattern names every field.
    pub fn reset(&mut self) {
        let ForeignTypes {
            bases,
            slots,
            path_bases: _,
            path_types,
            paths,
            rows,
            stand_ins,
            stand_ins_of,
            value_slots,
            values,
            predefined: _,
            forward: _,
            generation: _,
            work,
            params,
            instances,
            aliases,
            alias_names,
            waiting,
            own,
            exceptions,
            exception_rows,
            named,
            walk: _,
        } = self;
        named.clear();
        aliases.clear();
        alias_names.clear();
        waiting.clear();
        own.reset();
        for exception in exceptions.drain(..) {
            #[cfg(test)]
            super::steps::tick();
            exception_rows.remove(&exception);
        }
        for row in rows.drain(..) {
            #[cfg(test)]
            super::steps::tick();
            if row.instance == NONE {
                let at = bases.entry(row.unit, row.declaration);
                slots[at.expect("a row has an entry") as usize] = NONE;
            }
        }
        *stand_ins_of = None;
        for at in paths.drain(..) {
            #[cfg(test)]
            super::steps::tick();
            path_types[at as usize] = NONE;
        }
        for at in stand_ins.drain(..) {
            #[cfg(test)]
            super::steps::tick();
            slots[at as usize] = NONE;
        }
        for row in values.drain(..) {
            #[cfg(test)]
            super::steps::tick();
            if row.instance == NONE {
                value_slots[row.member as usize] = NONE;
            }
        }
        instances.reset();
        work.clear();
        params.clear();
    }
    /// The entries that name something, counted over the whole tables: what a
    /// reset leaves 0.
    #[cfg(test)]
    pub fn live(&self) -> usize {
        let named = |slots: &[u32]| slots.iter().filter(|&&slot| slot != NONE).count();
        named(&self.slots)
            + named(&self.path_types)
            + named(&self.value_slots)
            + self.instances.live()
            + self.exception_rows.len()
    }

    /// The row of `values` that [`ForeignTypes::set_value`] made, or `NONE`. O(1): one
    /// load, or one probe of `instances` for a path through an alias.
    #[inline]
    pub fn known_value(&self, member: u32, instance: u32) -> u32 {
        if instance != NONE {
            return self.instances.value(instance, member);
        }
        let known = self.value_slots.get(member as usize);
        known.copied().unwrap_or(NONE)
    }

    /// Amortized O(1): `scheme` is kept for a value that had no row, and its row given.
    pub fn set_value(&mut self, member: u32, instance: u32, scheme: u32) -> u32 {
        let row = self.values.len() as u32;
        if instance == NONE {
            let at = member as usize;
            if at >= self.value_slots.len() {
                self.value_slots.resize(at + 1, NONE);
            }
            self.value_slots[at] = row;
        } else {
            self.instances.set_value(instance, member, row);
        }
        self.values.push(ForeignValue {
            member,
            instance,
            scheme,
        });
        row
    }

    /// The type of a value, row `value` of the `values` of `origin`'s unit, as
    /// generic nodes of this unit's graph, and the types it names entered. What
    /// the value's unit shares between items (a type that is not generic,
    /// because a later item gave it) is generic here too: it has no variable
    /// (`check_nongen_schemes`, compiler/ml/typemod.ml:1864), so a copy of it is it.
    ///
    /// `Err` as [`ForeignTypes::enter`]. Cost: 1 step a node, its constructors
    /// as in [`ForeignTypes::translate`], and `enter`'s closure of the types that
    /// had no row. (R5b-1)
    pub fn value(
        &mut self,
        c: &mut Checker,
        declared: &mut DeclaredParams,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        origin: Origin,
        value: u32,
    ) -> Result<Ty, Declined> {
        let first_type = self.rows.len();
        let first_row = c.types.rows.len();
        let segment = &*scopes.units[origin.unit as usize].segment;
        let root = segment.signature.roots[segment.signature.values[value as usize].ty as usize];
        let template = segment.templates[root.template as usize];
        self.begin();
        let ty = self.reference(c, template, root.ty);
        self.drain(c, scopes, source, origin, template)?;
        self.close(c, declared, scopes, source, first_type, first_row)?;
        Ok(ty)
    }

    /// The types of `roots`, rows of `SignaturePools::roots` of ONE template of
    /// `origin`'s unit, pushed on `types` as generic nodes of this unit's graph: what
    /// they share, a parameter above all, is one node. The types they name are
    /// entered. `Err` as [`ForeignTypes::enter`], and the cost of
    /// [`ForeignTypes::value`] and 1 step a root. (R6f)
    #[allow(clippy::too_many_arguments)]
    pub fn roots(
        &mut self,
        c: &mut Checker,
        declared: &mut DeclaredParams,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        origin: Origin,
        roots: &[u32],
        types: &mut Vec<Ty>,
    ) -> Result<(), Declined> {
        let Some(&first) = roots.first() else {
            return Ok(());
        };
        let first_type = self.rows.len();
        let first_row = c.types.rows.len();
        let segment = &*scopes.units[origin.unit as usize].segment;
        let of = segment.signature.roots[first as usize].template;
        let template = segment.templates[of as usize];
        self.begin();
        for &root in roots {
            #[cfg(test)]
            super::steps::tick();
            let root = segment.signature.roots[root as usize];
            debug_assert_eq!(root.template, of, "a declaration has one template");
            let ty = self.reference(c, template, root.ty);
            types.push(ty);
        }
        self.drain(c, scopes, source, origin, template)?;
        self.close(c, declared, scopes, source, first_type, first_row)
    }

    /// Amortized O(1), once a predefined type and worker: `name` is the
    /// predefined type `type_index`.
    pub fn set_predefined(&mut self, name: Name, type_index: u32) {
        let at = name.0 as usize;
        if at >= self.predefined.len() {
            self.predefined.resize(at + 1, NONE);
        }
        self.predefined[at] = type_index;
    }

    /// The type index of a predefined type, or `NONE`. O(1).
    fn predefined(&self, name: Name) -> u32 {
        let known = self.predefined.get(name.0 as usize);
        known.copied().unwrap_or(NONE)
    }

    /// The type index of what has a row in this unit, or `NONE`. O(1): two
    /// loads and their bounds tests, no step; one probe of `instances` for a
    /// path through an alias.
    pub fn known(&self, named: Named) -> u32 {
        match named.target {
            TypeTarget::Predefined(name) => self.predefined(name),
            TypeTarget::Declared { declaration, .. } if named.instance != NONE => {
                match self.instances.given(named.instance, declaration) {
                    None => NONE,
                    Some(Given::Type(type_index)) => type_index,
                    Some(Given::Inline(_)) => unreachable!("an alias has every type"),
                }
            }
            TypeTarget::Declared { unit, declaration } => {
                let at = self.bases.entry(unit, declaration);
                at.map_or(NONE, |at| self.slots[at as usize])
            }
        }
    }

    /// [`ForeignTypes::module_instance`] without the signature: no unit is read for it,
    /// as for an alias (`Typetexp.lookup_module ~load:false`,
    /// compiler/ml/typemod.ml:1264). A load a module, and [`Instances::enter`] from the
    /// first alias on.
    pub fn path_instance(&mut self, scopes: &Scopes, modules: &[Found], open: u32) -> u32 {
        let layer = modules.first().map_or(open, |module| module.layer);
        let mut instance = match layer {
            NONE => NONE,
            layer => scopes.opens[layer as usize].root,
        };
        for module in modules {
            if let Some(step) = scopes.module_step(module.item) {
                instance = self.instances.enter(instance, step);
            }
        }
        instance
    }

    /// `binder` is an alias of a module, declared in `structure`, younger than every other
    /// one. O(1).
    pub fn set_alias(&mut self, binder: u32, scope: Scope, structure: u32) {
        debug_assert!(self.aliases.last().is_none_or(|last| last.binder < binder));
        self.aliases.push(Alias {
            binder,
            structure,
            scope,
        });
    }

    /// The scope of a type read from `instance`: that of the alias its path starts with, none
    /// for one of another unit. 1 step a module of the path from the alias on, and one
    /// binary search of the aliases.
    fn scope_of(&self, instance: u32) -> Scope {
        let modules = &self.instances.modules;
        let module = self.instances.instances[instance as usize].module;
        let mut first = modules[module as usize];
        while first.parent != NONE {
            #[cfg(test)]
            super::steps::tick();
            first = modules[first.parent as usize];
        }
        if first.unit != NONE {
            return Scope::NONE;
        }
        self.alias(first.item).scope
    }

    /// The alias `binder` of this unit. One binary search.
    fn alias(&self, binder: u32) -> Alias {
        let at = self.aliases.partition_point(|alias| alias.binder < binder);
        debug_assert_eq!(self.aliases[at].binder, binder);
        self.aliases[at]
    }

    /// The structure the alias `binder` is declared in. One binary search.
    pub(super) fn structure_of_alias(&self, binder: u32) -> u32 {
        self.alias(binder).structure
    }

    /// Give the new type `type_index`, read from `instance`, its scope.
    /// [`ForeignTypes::scope_of`], and nothing in a unit without an alias.
    pub(super) fn set_scope(&self, c: &mut Checker, type_index: u32, instance: u32) {
        if instance != NONE && !self.aliases.is_empty() {
            c.types.rows[type_index as usize].scope = self.scope_of(instance);
        }
    }

    /// The spelling of the last of `modules`, the modules of a path in order
    /// (`Scopes::lookup_path`), or `NONE` when none is an alias: what a type
    /// read from it is spelled with, and `scope::Open::root` of an open of
    /// it. The path starts with the spelling of the open its first module was
    /// found through. `open` is that of the last component when `modules` is
    /// empty, as a type's own layer.
    ///
    /// Cost: a load a module, [`Instances::enter`] from the first alias
    /// on, and once a spelling one `Scopes::module_shape`.
    pub fn module_instance(
        &mut self,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        modules: &[Found],
        open: u32,
    ) -> u32 {
        let instance = self.path_instance(scopes, modules, open);
        if instance != NONE
            && self.instances.read_as(instance).is_none()
            && let Some(module) = modules.last()
            && let Ok(ModuleShape::Structure(_)) = scopes.module_shape(module.item, source)
        {
            let read = self.settle(scopes, source, instance);
            debug_assert_eq!(read, Ok(()), "a module with a shape leads somewhere");
        }
        instance
    }

    /// The type index of a type, entered in this unit when it has none: its
    /// row, and the rows of the types its manifest names, and so on through
    /// the abbreviations. The closure is entered now and not at an expansion
    /// for two reasons: an expansion cannot say that the unit declines, and
    /// it must not look a name up (CHECKER_REWRITE 10.18, decision 43). A
    /// type that is no abbreviation is one row, and one more for a spelling.
    ///
    /// `Err` when some type of the closure is not built. The unit declines
    /// then, and [`ForeignTypes::reset`] takes the rows made back.
    ///
    /// Cost: 1 step, for a type this unit has. Else, for each type of the
    /// closure, 1 step and 1 a parameter, and for its manifest
    /// [`ForeignTypes::translate`] and one pass of `TypeTable::mark_rows`.
    /// Nothing depends on how many types the other unit declares, but the
    /// first time a worker names a type of a unit, `slots` gets one entry for
    /// each of its declarations (one fill, no step, as `Scopes::import_table`
    /// is once a worker). No recursion: the closure is `rows` itself.
    pub fn enter(
        &mut self,
        c: &mut Checker,
        declared: &mut DeclaredParams,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        named: Named,
    ) -> Result<u32, Declined> {
        #[cfg(test)]
        super::steps::tick();
        let known = self.known(named);
        if known != NONE {
            return Ok(known);
        }
        let at = self.rows.len();
        let first_row = c.types.rows.len();
        let type_index = self.row(c, scopes, named)?;
        self.close(c, declared, scopes, source, at, first_row)?;
        Ok(type_index)
    }

    /// The manifests of the rows from `at` on, and of the rows those name: the
    /// closure of [`ForeignTypes::enter`], which states the cost. `first_row`
    /// is the length of `TypeTable::rows` before the first of them.
    pub(super) fn close(
        &mut self,
        c: &mut Checker,
        declared: &mut DeclaredParams,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        mut at: usize,
        first_row: usize,
    ) -> Result<(), Declined> {
        while let Some(&row) = self.rows.get(at) {
            self.translate(c, declared, scopes, source, row)?;
            at += 1;
        }
        if first_row == c.types.rows.len() {
            return Ok(());
        }
        c.types.mark_rows(
            first_row..c.types.rows.len(),
            &c.g.template_nodes,
            &c.g.template_lists,
            &c.g.template_pools,
            &c.extras.descriptors,
        );
        Ok(())
    }

    /// The entry of the declaration of `row` in the worker's tables by
    /// declaration: the same for every spelling, and for the worker's whole
    /// life. Every row has one, also that of a type which only an alias reaches
    /// and which has its own manifest there (`Nullable.t`), so that
    /// [`ForeignTypes::row`] made no declaration row for it. O(1). (R5b-2)
    pub fn slot_of(&self, row: ForeignType) -> usize {
        let at = self.bases.entry(row.unit, row.declaration);
        at.expect("a row has an entry") as usize
    }

    /// A member of the type `row`, translated for this unit: its row, whose
    /// types are pushed on `types` as generic nodes. The published member has
    /// its own roots in the template of its declaration (CHECKER_REWRITE 10.14,
    /// decision 32), so only it and the parameters are read. What its types name
    /// has the spelling of `row` before it, as the body of a manifest has.
    ///
    /// Each member has its own nodes for the parameters and the result: a use
    /// copies one member (`Checker::instance_label`,
    /// `Checker::instance_constructor`).
    ///
    /// Cost: 1 step, 1 a parameter, 1 a node of the member's types and the
    /// entry of the types they name; whatever the number of members. Of an inline
    /// record they are the types of its fields, with `MEMBER_FIELDS`. (R5b-2)
    #[allow(clippy::too_many_arguments)]
    pub fn member(
        &mut self,
        c: &mut Checker,
        declared: &mut DeclaredParams,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        row: ForeignType,
        position: u32,
        types: &mut Vec<Ty>,
    ) -> Result<MemberRow, Declined> {
        #[cfg(test)]
        super::steps::tick();
        let at = self.rows.len();
        let first_row = c.types.rows.len();
        let Scopes {
            names,
            units,
            segment_names,
            ..
        } = &mut *scopes;
        let slot = &units[row.unit as usize];
        let segment = &*slot.segment;
        let pools = &segment.signature;
        let decl = segment.type_declarations[row.declaration as usize];
        let published = segment.members[(decl.members + position) as usize];
        let (roots, result, mut flags) = match decl.kind {
            DeclarationKind::Record => {
                let label = pools.labels[published.args as usize];
                let mutable = if label.mutable { MEMBER_MUTABLE } else { 0 };
                let optional = if label.optional { MEMBER_OPTIONAL } else { 0 };
                (label.ty..label.ty + 1, NONE, mutable | optional)
            }
            DeclarationKind::Variant => {
                let constructor = pools.constructors[published.args as usize];
                let (roots, mut flags) = argument_roots(segment, constructor.arguments);
                if constructor.result != NONE {
                    flags |= MEMBER_RESULT;
                }
                let attributes = constructor.attributes.start as usize
                    ..(constructor.attributes.start + constructor.attributes.len) as usize;
                for attribute in &pools.attributes[attributes] {
                    flags |= attribute_flag(segment.text(attribute.name));
                }
                if flags & MEMBER_WARNS != 0 && !has_reason(segment, constructor.attributes) {
                    flags &= !MEMBER_WARNS;
                }
                (roots, constructor.result, flags)
            }
            DeclarationKind::Abstract | DeclarationKind::Open => {
                unreachable!("a type without members")
            }
        };
        flags |= (roots.end - roots.start) << MEMBER_ARGS_SHIFT;
        // The parameters, the types and the result are roots of one template.
        let any = match (roots.start < roots.end, result) {
            (true, _) => roots.start,
            (false, NONE) if decl.arity != 0 => decl.params,
            (false, result) => result,
        };
        let template = match any {
            // Nothing is read: a constructor without arguments of a type
            // without parameters.
            NONE => Template {
                nodes: 0,
                node_len: 0,
                pools: 0,
                list_len: 0,
            },
            root => segment.templates[pools.roots[root as usize].template as usize],
        };
        let name = segment_names.name(names, slot, published.name);
        self.begin();
        for at in 0..u32::from(decl.arity) {
            let param = pools.roots[(decl.params + at) as usize].ty;
            let param = self.reference(c, template, param);
            self.params.push(param);
        }
        let first = types.len() as u32;
        for root in roots {
            let ty = self.reference(c, template, pools.roots[root as usize].ty);
            types.push(ty);
        }
        let stated = match result {
            NONE => Ty(NONE),
            result => self.reference(c, template, pools.roots[result as usize].ty),
        };
        let origin = Origin {
            unit: row.unit,
            instance: row.instance,
        };
        self.drain(c, scopes, source, origin, template)?;
        let result = match stated.0 {
            NONE => own_type(&mut c.g, row.type_index, &self.params),
            _ => stated,
        };
        if stated.0 != NONE {
            types.push(stated);
        }
        self.close(c, declared, scopes, source, at, first_row)?;
        Ok(MemberRow {
            name,
            result,
            types: first,
            flags,
        })
    }

    /// The row in `Decls::members` of an exception of another unit, and whether
    /// this unit names it for the first time: then `new` is the one it gets, and
    /// its index in `ForeignTypes::exceptions` is the last. One hash. (R5b-6)
    pub fn exception(&mut self, exception: ForeignException, new: u32) -> (u32, bool) {
        let row = *self.exception_rows.entry(exception).or_insert(new);
        if row == new {
            self.exceptions.push(exception);
        }
        (row, row == new)
    }

    /// The exception of another unit whose row in `Decls::members` is `member`;
    /// `None` for one of this unit. The rows ascend: a binary search with a hash a
    /// step. (R5b-6)
    pub fn exception_of(&self, member: u32) -> Option<ForeignException> {
        let rows = &self.exceptions;
        let found = rows.binary_search_by_key(&member, |exception| self.exception_rows[exception]);
        Some(rows[found.ok()?])
    }

    /// An exception of another unit translated for this one, as
    /// [`ForeignTypes::member`] does a constructor: its name, the first of its types
    /// in `types` and its flags. A stated result declines (R6c).
    ///
    /// Cost: 1 step, 1 a node of its types and the entry of the types they name.
    /// (R5b-6)
    #[allow(clippy::too_many_arguments)]
    pub fn exception_member(
        &mut self,
        c: &mut Checker,
        declared: &mut DeclaredParams,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        exception: ForeignException,
        name: u32,
        types: &mut Vec<Ty>,
    ) -> Result<(Name, u32, u32), Declined> {
        #[cfg(test)]
        super::steps::tick();
        let at = self.rows.len();
        let first_row = c.types.rows.len();
        let Scopes {
            names,
            units,
            segment_names,
            ..
        } = &mut *scopes;
        let slot = &units[exception.unit as usize];
        let segment = &*slot.segment;
        let pools = &segment.signature;
        let row = pools.extensions[exception.extension as usize];
        let (roots, mut flags) = argument_roots(segment, row.arguments);
        // `exception E('a): exn`: what a pattern binds to the `'a` is an existential.
        if row.result != NONE {
            return Err(Declined::GadtMatch);
        }
        flags |= (roots.end - roots.start) << MEMBER_ARGS_SHIFT;
        let attributes = row.attributes.start as usize..;
        for attribute in &pools.attributes[attributes][..row.attributes.len as usize] {
            flags |= attribute_flag(segment.text(attribute.name));
        }
        if flags & MEMBER_WARNS != 0 && !has_reason(segment, row.attributes) {
            flags &= !MEMBER_WARNS;
        }
        let name = segment_names.name(names, slot, name);
        self.begin();
        let first = types.len() as u32;
        if !roots.is_empty() {
            // The roots of an exception are of one template.
            let template = pools.roots[roots.start as usize].template;
            let template = segment.templates[template as usize];
            for root in roots {
                let ty = self.reference(c, template, pools.roots[root as usize].ty);
                types.push(ty);
            }
            let origin = Origin {
                unit: exception.unit,
                instance: exception.instance,
            };
            self.drain(c, scopes, source, origin, template)?;
        }
        self.close(c, declared, scopes, source, at, first_row)?;
        Ok((name, first, flags))
    }

    /// The type index of a type, with a new row, still without its manifest,
    /// when it has none in this unit; the unit is logged as read. `Err` for a
    /// predefined name this compiler does not have.
    ///
    /// Cost: 1 step a new row, at most two of them (a spelling and its
    /// declaration), and 1 a parameter; for an instance [`ForeignTypes::set_scope`].
    pub(super) fn row(
        &mut self,
        c: &mut Checker,
        scopes: &mut Scopes,
        named: Named,
    ) -> Result<u32, Declined> {
        let known = self.known(named);
        if known != NONE {
            return Ok(known);
        }
        let TypeTarget::Declared { unit, declaration } = named.target else {
            return Err(Declined::MissingType);
        };
        let segment = scopes.units[unit as usize].segment.clone();
        let decl = segment.type_declarations[declaration as usize];
        let slot = self.slot(unit, segment.type_declarations.len(), declaration);
        let own_type = named.instance == NONE || self.instances.is_new(named.instance);
        let type_index = if own_type || keeps_its_manifest(decl) {
            scopes.read_unit(unit, READ);
            declaration_row(c, &segment, decl)
        } else {
            let read = self.instances.read_as(named.instance);
            let own = Named {
                instance: read.expect("read before its types").of,
                ..named
            };
            let target = self.row(c, scopes, own)?;
            alias_row(c, target)
        };
        if named.instance == NONE {
            self.slots[slot] = type_index;
        } else {
            let given = Given::Type(type_index);
            self.instances.give(named.instance, declaration, given);
        }
        self.set_scope(c, type_index, named.instance);
        self.rows.push(ForeignType {
            unit,
            declaration,
            type_index,
            instance: named.instance,
        });
        Ok(type_index)
    }

    /// Until [`ForeignTypes::reset`], a published type that names declaration
    /// `declaration` of `unit`, which has `declarations` of them, names this unit's
    /// type `own` when it is translated: the unit declares what that signature asks
    /// for (CHECKER_REWRITE 10.27, decision 261). O(1) as [`ForeignTypes::slot`]. (R6f)
    pub fn stand_for(&mut self, unit: u32, declarations: usize, declaration: u32, own: u32) {
        let at = self.slot(unit, declarations, declaration);
        debug_assert_eq!(self.slots[at], NONE, "nothing was read of the unit before");
        self.slots[at] = own;
        self.stand_ins.push(at as u32);
        self.stand_ins_of = Some(unit);
    }

    /// Declaration `declaration` of `unit`, which has a stand-in, is type `own` from now
    /// on. O(1).
    pub fn stand_in(&mut self, unit: u32, declaration: u32, own: u32) {
        let at = self.bases.entry(unit, declaration);
        self.slots[at.expect("it has a stand-in") as usize] = own;
    }

    /// Forget which types the paths read so far name, before and after a stand-in is another
    /// for a time. 1 step a path, each of which was walked once.
    pub fn forget_paths(&mut self) {
        for at in self.paths.drain(..) {
            #[cfg(test)]
            super::steps::tick();
            self.path_types[at as usize] = NONE;
        }
    }

    /// A new type that is what declaration `declaration` of `unit` says, an abstract one:
    /// nothing leads to it. The cost of `declaration_row`. (R6d)
    pub fn new_row(&self, c: &mut Checker, scopes: &Scopes, unit: u32, declaration: u32) -> u32 {
        let segment = &*scopes.units[unit as usize].segment;
        declaration_row(c, segment, segment.type_declarations[declaration as usize])
    }

    /// The row of type `own` says what declaration `declaration` of `unit` does, which it
    /// stands for: how it expands, and nothing of its variance. The caller puts the row
    /// back, and forgets what was expanded. The cost of [`ForeignTypes::translate`] and [`ForeignTypes::close`]. (R6d)
    pub fn restate(
        &mut self,
        c: &mut Checker,
        declared: &mut DeclaredParams,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        [unit, declaration]: [u32; 2],
        own: u32,
    ) -> Result<(), Declined> {
        let (first_type, first_row) = (self.rows.len(), c.types.rows.len());
        let segment = scopes.units[unit as usize].segment.clone();
        let decl = segment.type_declarations[declaration as usize];
        let at = own as usize;
        let before = c.types.rows[at];
        let info = declaration_info(&segment, decl);
        c.types.rows[at] = TypeInfo {
            scope: before.scope,
            newtype: before.newtype,
            flags: info.flags | before.flags & LOCAL,
            reserved: info.reserved | before.reserved & (PREDEF | ROW_TYPE),
            ..info
        };
        // What the declaration of `own` left by its index, which `translate` writes. The bits
        // of its constrained parameters are those of the wanted one, or the unit is refused.
        let params = declared.of.get(at).copied();
        self.translate(
            c,
            declared,
            scopes,
            source,
            ForeignType {
                unit,
                declaration,
                type_index: own,
                instance: NONE,
            },
        )?;
        if let Some(of) = declared.of.get_mut(at) {
            *of = params.unwrap_or(NONE);
        }
        self.close(c, declared, scopes, source, first_type, first_row)
    }

    /// The entry of a declaration in `slots`. O(1), but the first time a
    /// worker needs one of the unit: `declarations` entries, filled with
    /// `NONE`.
    fn slot(&mut self, unit: u32, declarations: usize, declaration: u32) -> usize {
        if let Some(at) = self.bases.entry(unit, declaration) {
            return at as usize;
        }
        let first = self.slots.len();
        self.bases.set(unit, first as u32);
        self.slots.resize(first + declarations, NONE);
        first + declaration as usize
    }

    /// The manifest of a row, when its declaration has one, and its
    /// parameters, when they are no distinct variables: the nodes of the
    /// published template that the body reaches, as generic nodes of this
    /// unit's graph, each constructor with the type index of what its path
    /// names (a new row when it has none), then `decl::capture_manifest` of
    /// the parameters and that body. A node met twice is one node, so what
    /// the published body shares, the template shares.
    ///
    /// A variable gets no name and a label no location: an instance has no
    /// name (compiler/ml/btype.ml:510), and the location is one of the other
    /// unit's source.
    ///
    /// Cost: 1 step a node of the body and 1 a parameter, 1 a constructor of
    /// a type that has a row, for each constructor
    /// `Scopes::published_type`, one `NameTable::intern` a label, and the
    /// capture. A queue, no recursion; no allocation but the growth of the
    /// pools.
    fn translate(
        &mut self,
        c: &mut Checker,
        declared: &mut DeclaredParams,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        row: ForeignType,
    ) -> Result<(), Declined> {
        let segment = &*scopes.units[row.unit as usize].segment;
        let decl = segment.type_declarations[row.declaration as usize];
        let info = c.types.info(row.type_index);
        let plain = info.reserved & PLAIN_PARAMS != 0;
        // The row of a spelling is an alias unless it is an abbreviation: its manifest is
        // made. Its parameters are its own, since what a constraint names has the spelling
        // too (`Subst.type_declaration` of the components, compiler/ml/env.ml:1656-1669).
        let own_type = row.instance == NONE || self.instances.is_new(row.instance);
        let written = match own_type || keeps_its_manifest(decl) {
            true => decl.manifest,
            false => NONE,
        };
        if written == NONE && plain {
            return Ok(());
        }
        // One template has the parameters and the manifest.
        let root = segment.signature.roots[match written {
            NONE => decl.params,
            manifest => manifest,
        } as usize];
        let template = segment.templates[root.template as usize];
        self.begin();
        for at in 0..u32::from(decl.arity) {
            let segment = &*scopes.units[row.unit as usize].segment;
            let param = segment.signature.roots[(decl.params + at) as usize].ty;
            let param = self.reference(c, template, param);
            self.params.push(param);
        }
        let body = match written {
            NONE => Ty(NONE),
            _ => self.reference(c, template, root.ty),
        };
        let origin = Origin {
            unit: row.unit,
            instance: row.instance,
        };
        self.drain(c, scopes, source, origin, template)?;
        if let Some(variant) = static_variant(c, body) {
            name_variant(c, variant, row.type_index, &self.params);
        }
        if !plain {
            declared.add(row.type_index, &self.params);
            c.types.unifies_params = true;
            if let (_, Some(bits)) = shape_of_params(c, &self.params) {
                c.types.set_constrained(row.type_index, bits);
            }
        }
        if body.0 == NONE {
            return Ok(());
        }
        // A private type whose row ends in its `t#row` expands like a public one
        // (`has_constr_row`, compiler/ml/env.ml:1038-1042). (R6b)
        if info.flags & PRIVATE != 0
            && let Some(end) = c.row_rest(body)
            && let end = c.g.nodes[end.0 as usize]
            && end.tag() == CONSTR
        {
            c.types.set_row_owner(end.a, row.type_index);
            let flags = &mut c.types.rows[row.type_index as usize].flags;
            *flags = *flags & !PRIVATE | ABBREV;
        }
        let manifest = capture_manifest(c, &self.params, body, NONE);
        c.types.rows[row.type_index as usize].manifest = manifest;
        Ok(())
    }

    /// A new template is translated: no node of it is made. O(1).
    fn begin(&mut self) {
        self.generation = match self.generation.checked_add(1) {
            Some(generation) => generation,
            None => {
                self.forward.clear();
                1
            }
        };
        self.work.clear();
        self.params.clear();
    }

    /// Fill the nodes made for references of `template`, and those that makes:
    /// 1 step a node, a queue. [`ForeignTypes::fill`] a node.
    fn drain(
        &mut self,
        c: &mut Checker,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        origin: Origin,
        template: Template,
    ) -> Result<(), Declined> {
        let mut at = 0;
        while let Some(&entry) = self.work.get(at) {
            at += 1;
            let target = self.forward[entry as usize].target;
            let node = self.fill(c, scopes, source, origin, template, entry)?;
            c.g.nodes[target as usize] = node;
        }
        Ok(())
    }

    /// The node of this unit's graph for a reference of the template being
    /// translated: the one it has, or a new one that `fill` writes. 1 step a
    /// new node. A reference is [`RELATIVE`], or a node its unit shares; a type
    /// declaration is generalized before it is published
    /// (compiler/ml/typedecl.ml:1595-1596) and has none of those.
    fn reference(&mut self, c: &mut Checker, template: Template, ty: Ty) -> Ty {
        let entry = match ty.0 & RELATIVE {
            0 => template.node_len + ty.0,
            _ => ty.0 & !RELATIVE,
        };
        let at = entry as usize;
        if at >= self.forward.len() {
            self.forward.resize(at + 1, Forward::default());
        }
        let known = self.forward[at];
        if known.generation == self.generation {
            return Ty(known.target);
        }
        #[cfg(test)]
        super::steps::tick();
        let serial = c.g.nodes.len() as u32;
        let made = c.g.push(Node {
            head: VAR,
            level: GENERIC,
            a: NONE,
            b: serial,
        });
        self.forward[at] = Forward {
            generation: self.generation,
            target: made.0,
        };
        self.work.push(entry);
        made
    }

    /// The type index of what `paths` row `path` names in a type of `origin`.
    /// A path that starts in the signature that declares the type or value has
    /// the spelling of `origin` before it (`prefix_idents`, compiler/ml/env.ml:1506-1555).
    /// One that starts in a signature around it is read in the instance that has that one,
    /// and is as published when there is none.
    ///
    /// Cost: 1 step for a path this unit has read when `origin` has no instance:
    /// what it names is then decided by the row alone (R5b-1, CHECKER_REWRITE.md
    /// 10.22). Else [`ForeignTypes::walk_named`]. The first time a worker asks for a
    /// unit, an entry for each of its `paths` rows is filled with `NONE`.
    fn named_in(
        &mut self,
        c: &mut Checker,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        origin: Origin,
        path: u32,
    ) -> Result<u32, Declined> {
        if origin.instance != NONE {
            return self.walk_named(c, scopes, source, origin, path);
        }
        let at = match self.path_bases.entry(origin.unit, path) {
            Some(at) => at as usize,
            None => {
                let first = self.path_types.len();
                let segment = &scopes.units[origin.unit as usize].segment;
                self.path_bases.set(origin.unit, first as u32);
                self.path_types
                    .resize(first + segment.signature.paths.len(), NONE);
                first + path as usize
            }
        };
        let known = self.path_types[at];
        if known != NONE {
            #[cfg(test)]
            super::steps::tick();
            return Ok(known);
        }
        let named = self.walk_named(c, scopes, source, origin, path)?;
        self.path_types[at] = named;
        self.paths.push(at as u32);
        Ok(named)
    }

    /// [`ForeignTypes::named_in`] by the path itself. Its cost is
    /// `Scopes::published_type`, [`Instances::enter`] a module from the
    /// first alias on, and [`ForeignTypes::row`].
    fn walk_named(
        &mut self,
        c: &mut Checker,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        origin: Origin,
        path: u32,
    ) -> Result<u32, Declined> {
        let mut from = origin.instance;
        if from != NONE {
            let item = scopes.first_item(origin.unit, path);
            let around = match item {
                NONE => NONE,
                item => self.instance_of_item(scopes, from, origin.unit, item),
            };
            if around != NONE {
                from = around;
            }
        }
        let route = self.instances.signature_in(from, origin.unit);
        let found = scopes
            .published_type(origin.unit, path, route, &mut self.walk, source)
            .map_err(|error| declined(error.kind))?;
        // An alias in the wanted signature of a module of it: the type is what the unit has
        // for the declaration, which the alias's own is equal to.
        if let TypeTarget::Declared { unit, declaration } = found.target
            && Some(unit) == self.stand_ins_of
        {
            let at = self.bases.entry(unit, declaration);
            let own = at.map_or(NONE, |at| self.slots[at as usize]);
            debug_assert_ne!(own, NONE, "paired before anything is compared");
            return Ok(own);
        }
        let mut instance = if found.from_route { from } else { NONE };
        for at in 0..self.walk.steps.len() {
            instance = self.instances.enter(instance, self.walk.steps[at]);
        }
        self.settle(scopes, source, instance)
            .map_err(|error| declined(error.kind))?;
        self.row(
            c,
            scopes,
            Named {
                target: found.target,
                instance,
            },
        )
    }

    /// The description of the node made for `entry` of [`ForeignTypes::forward`]:
    /// a node of `template`, a template of the segment of `origin`'s unit, or one
    /// that unit shares. [`ForeignTypes::translate`] states the
    /// cost. The segment is indexed again after each call that reads names or
    /// other units: two loads.
    fn fill(
        &mut self,
        c: &mut Checker,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        origin: Origin,
        template: Template,
        entry: u32,
    ) -> Result<Node, Declined> {
        let unit = origin.unit;
        let segment = &*scopes.units[unit as usize].segment;
        let shared = entry.checked_sub(template.node_len);
        let mut node = match shared {
            None => segment.template_nodes[(template.nodes + entry) as usize],
            Some(shared) => segment.nodes[shared as usize],
        };
        node.level = GENERIC;
        match node.tag() {
            VAR => {
                assert!(shared.is_none(), "a published value has no weak variable");
                node.a = NONE;
                node.b = self.forward[entry as usize].target;
            }
            _ if node.head & EXTENDED != 0
                && matches!(
                    segment.signature.descriptor_extras[node.a as usize],
                    ExtraDescriptor::Package(_)
                ) =>
            {
                return Err(Declined::PackageType);
            }
            CONSTR | TUPLE => {
                let children = node.b + u32::from(node.tag() == CONSTR);
                let slots = match shared {
                    None => slots(&segment.template_lists, &segment.template_pools, template),
                    Some(_) => &segment.lists,
                };
                node.b = c.g.lists.len() as u32;
                if node.tag() == CONSTR {
                    c.g.lists.push(Ty(NONE));
                }
                for at in 0..node.arity() {
                    let child = slots[(children + at) as usize];
                    let child = shared_node(segment, shared, child);
                    let child = self.reference(c, template, child);
                    c.g.lists.push(child);
                }
                if node.tag() == CONSTR {
                    node.a = self.named_in(c, scopes, source, origin, node.a)?;
                } else if node.head & EXTENDED != 0 {
                    // The description is this unit's own, with its names.
                    let extra = match segment.signature.descriptor_extras[node.a as usize] {
                        ExtraDescriptor::Univar(name) => {
                            let name = match name {
                                NONE => NONE,
                                name => scopes.segment_name(unit, name).0,
                            };
                            node.a = c.extras.univar(name);
                            return Ok(node);
                        }
                        ExtraDescriptor::Field { name, mutability } => {
                            let Scopes {
                                names,
                                units,
                                segment_names,
                                ..
                            } = &mut *scopes;
                            let slot = &units[unit as usize];
                            let segment = &*slot.segment;
                            let string = name;
                            let name = segment_names.name(names, slot, string).0;
                            c.extras.names.add(name, || segment.text(string));
                            // A cell a field: only an open row settles one, and
                            // a declaration's is a private type's, never written.
                            let mutable = segment.signature.mutabilities[mutability as usize];
                            let mutability = c.g.push(cell_node(mutable)).0;
                            ExtraDescriptor::Field { name, mutability }
                        }
                        ExtraDescriptor::Variant(published) => {
                            let published = segment.signature.variants[published as usize];
                            ExtraDescriptor::Variant(
                                self.variant(c, scopes, source, origin, published, node)?,
                            )
                        }
                        extra @ (ExtraDescriptor::Object
                        | ExtraDescriptor::Nil
                        | ExtraDescriptor::Poly) => extra,
                        ExtraDescriptor::Package(_) | ExtraDescriptor::Substitution => {
                            unreachable!("a package declines above, and no `Tsubst` is published")
                        }
                    };
                    node.a = c.extras.descriptors.len() as u32;
                    c.extras.descriptors.push(extra);
                }
            }
            ARROW => {
                let result = shared_node(segment, shared, Ty(node.a));
                node.a = self.reference(c, template, result).0;
                let first = node.b;
                node.b = c.g.params.len() as u32;
                for at in 0..node.arity() {
                    let Scopes {
                        names,
                        units,
                        segment_names,
                        ..
                    } = &mut *scopes;
                    let slot = &units[unit as usize];
                    let segment = &*slot.segment;
                    let params = match shared {
                        None => {
                            parameters(&segment.template_params, &segment.template_pools, template)
                        }
                        Some(_) => &segment.params,
                    };
                    let param = params[(first + at) as usize];
                    let label = match param.label {
                        NONE => NONE,
                        label => {
                            let name = segment_names.name(names, slot, label >> 1);
                            name.0 << 1 | label & 1
                        }
                    };
                    let ty = shared_node(segment, shared, param.ty);
                    let ty = self.reference(c, template, ty);
                    c.g.params.push(Param {
                        ty,
                        label,
                        loc: NONE,
                    });
                }
            }
            _ => unreachable!("a template holds representative nodes"),
        }
        Ok(node)
    }

    /// The row `published` of a manifest of `row`, for its variant `node`: its
    /// tags with this unit's names, an `Either` one with the slot its reference
    /// will have (`Extras::from_segment`), and the type it is named after. 1
    /// step a tag, and [`ForeignTypes::named_in`].
    fn variant(
        &mut self,
        c: &mut Checker,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        origin: Origin,
        published: VariantRow,
        node: Node,
    ) -> Result<u32, Declined> {
        let start = c.extras.row_fields.len() as u32;
        let fields = published.fields;
        let Scopes {
            names,
            units,
            segment_names,
            ..
        } = &mut *scopes;
        let slot = &units[origin.unit as usize];
        let segment = &*slot.segment;
        let mut link = node.arity();
        for at in fields.start..fields.start + fields.len {
            #[cfg(test)]
            super::steps::tick();
            let mut field = segment.signature.row_fields[at as usize];
            let string = field.name;
            field.name = segment_names.name(names, slot, string).0;
            c.extras.names.add(field.name, || segment.text(string));
            if matches!(field.kind, RowFieldKind::Either { .. }) {
                field.link = link;
                link += 1;
            }
            c.extras.row_fields.push(field);
        }
        let name = match published.name {
            NONE => NONE,
            path => self.named_in(c, scopes, source, origin, path)?,
        };
        c.extras.variants.push(VariantRow {
            fields: Range {
                start,
                len: fields.len,
            },
            name,
            ..published
        });
        Ok(c.extras.variants.len() as u32 - 1)
    }
}

/// A child of a node, as [`ForeignTypes::reference`] takes it: a node of a
/// template names one that its unit shares by its row of the segment's
/// `template_externals`, a shared node names it itself. O(1).
fn shared_node(segment: &Segment, parent: Option<u32>, ty: Ty) -> Ty {
    match child(ty) {
        Child::Shared(row) if parent.is_none() => row.node(&segment.template_externals),
        _ => ty,
    }
}

mod bases {
    use super::NONE;

    /// By unit of the worker: the first of its entries in `ForeignTypes::slots`, one a
    /// declaration, or in `ForeignTypes::path_types`, one a `paths` row. `NONE` while
    /// no unit this worker checked needed one, by whatever spelling. The field
    /// is this module's, so that nobody counts from an absent base: `NONE + 11` is
    /// entry 10, the one of another declaration.
    #[derive(Default)]
    pub(super) struct Bases(Vec<u32>);

    impl Bases {
        /// The entry of a declaration or a path, or `None` while its unit has none.
        /// O(1): one load and its bounds test. A row past the unit's last would be
        /// an entry of another unit: the callers read theirs from its segment.
        #[inline]
        pub(super) fn entry(&self, unit: u32, declaration: u32) -> Option<u32> {
            let base = self.0.get(unit as usize).copied().unwrap_or(NONE);
            (base != NONE).then(|| base + declaration)
        }

        /// The entries of a unit that has none start at `first`. Amortized O(1).
        pub(super) fn set(&mut self, unit: u32, first: u32) {
            let at = unit as usize;
            if at >= self.0.len() {
                self.0.resize(at + 1, NONE);
            }
            self.0[at] = first;
        }
    }
}

impl ForeignType {
    /// How many arguments the constructor at `position` of the declaration has,
    /// an inline record being one. O(1). (R5b-2)
    pub fn arity(self, segment: &Segment, position: u32) -> u32 {
        let decl = segment.type_declarations[self.declaration as usize];
        let member = segment.members[(decl.members + position) as usize];
        let pools = &segment.signature;
        let arguments = pools.constructors[member.args as usize].arguments;
        match pools.constructor_arguments[arguments as usize] {
            ConstructorArgumentsRow::Tuple(roots) => roots.len,
            ConstructorArgumentsRow::Record(_) => 1,
        }
    }
}

/// Whether there is a `@deprecated` among `attributes` (`deprecated_of_attrs`,
/// compiler/ml/builtin_attributes.ml:60). O(attributes). (R6f)
pub(super) fn is_deprecated(segment: &Segment, attributes: super::segment::Range) -> bool {
    let range = attributes.start as usize..(attributes.start + attributes.len) as usize;
    segment.signature.attributes[range]
        .iter()
        .any(|attribute| segment.text(attribute.name) == "deprecated")
}

/// Whether the `@deprecated` among `attributes` warns: a record without a
/// `reason` does not (`deprecated_of_attrs_with_migrate`, compiler/ml/
/// builtin_attributes.ml:68-112). O(attributes).
fn has_reason(segment: &Segment, attributes: super::segment::Range) -> bool {
    let pools = &segment.signature;
    let range = attributes.start as usize..(attributes.start + attributes.len) as usize;
    let found = pools.attributes[range]
        .iter()
        .find(|attribute| segment.text(attribute.name) == "deprecated");
    found.is_some_and(
        |attribute| match pools.attribute_payloads[attribute.payload as usize] {
            AttributePayloadRow::Deprecated(row) => {
                pools.deprecations[row as usize].reason != SemanticStringValue::Missing
            }
            _ => true,
        },
    )
}

/// The first row of `labels` of the inline record of an exception. O(1).
pub(super) fn first_label(segment: &Segment, extension: u32) -> u32 {
    let pools = &segment.signature;
    let arguments = pools.extensions[extension as usize].arguments;
    match pools.constructor_arguments[arguments as usize] {
        ConstructorArgumentsRow::Record(labels) => labels.start,
        ConstructorArgumentsRow::Tuple(_) => unreachable!("an inline record"),
    }
}

/// The roots of the arguments of a constructor, or of the fields of its inline
/// record, which one flag tells. The roots of labels follow each other, as they are
/// written together (`FromOld::labels`, `publication`). O(1). (R6e)
fn argument_roots(segment: &Segment, arguments: u32) -> (std::ops::Range<u32>, u32) {
    let pools = &segment.signature;
    match pools.constructor_arguments[arguments as usize] {
        ConstructorArgumentsRow::Tuple(roots) => (roots.start..roots.start + roots.len, 0),
        ConstructorArgumentsRow::Record(labels) if labels.len == 0 => (0..0, MEMBER_FIELDS),
        ConstructorArgumentsRow::Record(labels) => {
            let first = pools.labels[labels.start as usize].ty;
            let last = pools.labels[(labels.start + labels.len) as usize - 1].ty;
            assert_eq!(
                last - first,
                labels.len - 1,
                "the types of the fields are together"
            );
            (first..last + 1, MEMBER_FIELDS)
        }
    }
}

/// `body`, the manifest of a type or `NONE`, when it is a static variant: what
/// `Datarepr.set_row_name` names (compiler/ml/datarepr.ml:299-309). 1 step a tag.
pub(super) fn static_variant(c: &mut Checker, body: Ty) -> Option<Ty> {
    if body.0 == NONE {
        return None;
    }
    let body = c.g.repr(body);
    let node = c.g.nodes[body.0 as usize];
    let mut open = false;
    let (closed, _) = c.read_row(node, |_, field| {
        open |= matches!(field.kind, RowFieldKind::Either { .. });
    })?;
    (closed && !open).then_some(body)
}

/// Whether a type of a module of this unit, which has its variances, declines because the
/// variant it stands for has no name here. It does when more than a printed type depends
/// on the name:
///
/// - the variant is a parameter (`type c<'a> = 'a constraint 'a = [#b]`): every argument
///   takes the name. Such a declaration declines earlier today, as a variant below a
///   constraint (`Decls::class_of`);
/// - the variant drops a parameter (`type tag<'a> = [#T(int)]`), or one is no variable, of
///   which it can drop a part: the arguments of a name are children of the variant
///   (`iter_row`, compiler/ml/btype.ml:229-241), so an expansion keeps a weak variable.
///
/// Owed for any other (R6d): the name an inferred row takes when it is unified with the
/// expansion, `M.h => array<M.h>` for `x => {let r = [#b]; let _ = [r, [x]]; r}`. 1 step a
/// parameter and 1 a tag.
pub(super) fn needs_a_name(c: &mut Checker, type_index: u32, params: &[Ty], body: Ty) -> bool {
    if params.is_empty() || static_variant(c, body).is_none() {
        return false;
    }
    let variances = c.types.variances[type_index as usize] as usize;
    params.iter().enumerate().any(|(at, &param)| {
        #[cfg(test)]
        super::steps::tick();
        let param = c.g.repr(param);
        c.g.nodes[param.0 as usize].tag() != VAR
            || c.types.occurs[variances + at] & (MAY_POS | MAY_NEG) == 0
    })
}

/// `Datarepr.set_row_name` of a declaration a module has as a component
/// (compiler/ml/env.ml:1670): `variant`, a static one just translated, is named
/// `type_index<params>`. When it is one of `params` it is below itself. 1 step a
/// parameter; the slots of the node are copied, as the arguments stand after them.
pub(super) fn name_variant(c: &mut Checker, variant: Ty, type_index: u32, params: &[Ty]) {
    let node = c.g.nodes[variant.0 as usize];
    let ExtraDescriptor::Variant(at) = c.extras.descriptors[node.a as usize] else {
        unreachable!("a variant");
    };
    let row = &mut c.extras.variants[at as usize];
    // The arguments of a name it has stand after `more`.
    let start = row.more + 1;
    row.name = type_index;
    row.name_arguments = Range {
        start,
        len: params.len() as u32,
    };
    let b = c.g.lists.len() as u32;
    let from = node.b as usize;
    c.g.lists.extend_from_within(from..from + start as usize);
    for &param in params {
        #[cfg(test)]
        super::steps::tick();
        c.g.lists.push(param);
    }
    c.g.nodes[variant.0 as usize] = Node {
        head: node.head & 0xff | (start + params.len() as u32) << 8,
        b,
        ..node
    };
}

/// The bit of `MemberRow::flags` an attribute of a constructor sets. O(1).
pub(super) fn attribute_flag(name: &str) -> u32 {
    match name {
        "deprecated" => MEMBER_WARNS,
        "warn_on_literal_pattern" => MEMBER_LITERAL,
        _ => 0,
    }
}

/// Whether a declaration read through a module alias keeps its manifest:
/// `strengthen` gives every other one, a type without a manifest and a
/// private one that is no record and no variant, the declaration itself as a
/// public manifest (compiler/ml/mtype.ml:54-71). O(1).
fn keeps_its_manifest(decl: TypeDecl) -> bool {
    let data = matches!(
        decl.kind,
        DeclarationKind::Record | DeclarationKind::Variant
    );
    decl.manifest != NONE && (decl.flags & DECL_PRIVATE == 0 || data)
}

/// A new row for a declaration, without its manifest: its type index. What is
/// read of the declaration: its arity, its kind (`expand::DATATYPE`),
/// `type_private`, whether it has a manifest, `type_immediate` and
/// `type_variance`. 1 step.
fn declaration_row(c: &mut Checker, segment: &Segment, decl: TypeDecl) -> u32 {
    #[cfg(test)]
    super::steps::tick();
    let info = declaration_info(segment, decl);
    let occurs = c.types.occurs.len() as u32;
    let first = decl.variance as usize;
    let variance = &segment.signature.variance[first..first + usize::from(decl.arity)];
    let mut injective = 0;
    for (parameter, &variance) in variance.iter().enumerate() {
        c.types.occurs.push(variance);
        if variance & super::decl_properties::INJECTIVE != 0 {
            injective |= 1u32.checked_shl(parameter as u32).unwrap_or(0);
        }
    }
    push_row(c, info, occurs, injective)
}

/// The row of a declaration, without its manifest. O(1), and
/// `plain_parameters`.
fn declaration_info(segment: &Segment, decl: TypeDecl) -> TypeInfo {
    let mut flags = 0;
    if decl.kind != DeclarationKind::Abstract {
        flags |= DATATYPE;
    }
    if decl.manifest != NONE {
        // `Env.find_type_expansion` (compiler/ml/env.ml:1032-1048).
        let private = decl.flags & DECL_PRIVATE != 0;
        flags |= if private && decl.kind == DeclarationKind::Abstract {
            PRIVATE
        } else {
            ABBREV
        };
    }
    let immediate = decl.flags & DECL_IMMEDIATE != 0;
    TypeInfo {
        manifest: NONE,
        scope: Scope::NONE,
        newtype: NONE,
        arity: decl.arity,
        flags,
        reserved: if immediate { IMMEDIATE_TYPE } else { 0 }
            | if plain_parameters(segment, decl) {
                PLAIN_PARAMS
            } else {
                0
            },
    }
}

/// The row of an inline record with `arity` parameters, all of variance `full`
/// (compiler/ml/datarepr.ml:81-96). 1 step and 1 a parameter. (R6e)
pub(super) fn inline_row(c: &mut Checker, arity: usize) -> u32 {
    #[cfg(test)]
    super::steps::tick();
    let occurs = c.types.occurs.len() as u32;
    let mut injective = 0;
    for parameter in 0..arity {
        #[cfg(test)]
        super::steps::tick();
        c.types.occurs.push(super::decl_properties::FULL);
        injective |= 1u32.checked_shl(parameter as u32).unwrap_or(0);
    }
    let info = TypeInfo {
        manifest: NONE,
        scope: Scope::NONE,
        newtype: NONE,
        arity: arity as u16,
        flags: LOCAL | DATATYPE,
        reserved: PLAIN_PARAMS,
    };
    push_row(c, info, occurs, injective)
}

/// A new row for a spelling of the type `target`: `expand::ALIAS`, whose
/// manifest is that type index. OCaml finds the declaration through the alias
/// (`Env.find_type`), so what is asked of a type without expanding it, its
/// kind, arity, variance and immediacy, is the declaration's. 1 step.
pub(super) fn alias_row(c: &mut Checker, target: u32) -> u32 {
    #[cfg(test)]
    super::steps::tick();
    let of = c.types.rows[target as usize];
    let info = TypeInfo {
        manifest: target,
        flags: ALIAS | of.flags & DATATYPE,
        ..of
    };
    let occurs = c.types.variances[target as usize];
    let injective = c.types.injective_bits[target as usize];
    push_row(c, info, occurs, injective)
}

/// O(1) amortized: a row of `expand::TypeTable` with its variance; its type
/// index. The declarations of the unit in between have no variance yet.
pub(super) fn push_row(c: &mut Checker, info: TypeInfo, occurs: u32, injective: u32) -> u32 {
    let type_index = c.types.rows.len();
    c.types.rows.push(info);
    c.types.variances.resize(type_index, NONE);
    c.types.variances.push(occurs);
    c.types.injective_bits.resize(type_index, 0);
    c.types.injective_bits.push(injective);
    type_index as u32
}

/// Whether the parameters of a published declaration are pairwise distinct
/// variables (`expand::PLAIN_PARAMS`). They are the first roots of the
/// declaration's template (bridge/from_old.rs, "Schemes") and `Graph::capture`
/// numbers the nodes in the order it meets them, so a parameter that is a
/// node met before has a number that is not above the one before it. 1 step a
/// parameter.
fn plain_parameters(segment: &Segment, decl: TypeDecl) -> bool {
    let mut above = 0;
    for at in decl.params..decl.params + u32::from(decl.arity) {
        #[cfg(test)]
        super::steps::tick();
        let root = segment.signature.roots[at as usize];
        if root.ty.0 & RELATIVE == 0 {
            return false;
        }
        let relative = root.ty.0 & !RELATIVE;
        let first = segment.templates[root.template as usize].nodes;
        let node = segment.template_nodes[(first + relative) as usize];
        if node.tag() != VAR || relative < above {
            return false;
        }
        above = relative + 1;
    }
    true
}

/// The reason a path that does not end at a declaration declines for. In a
/// published manifest every kind does: OCaml expands to the path and leaves
/// that unexpanded (`Not_found` of `find_type`, compiler/ml/ctype.ml), and
/// nothing here can hold a type without a declaration until R6d
/// (CHECKER_REWRITE 10.18, F9). O(1).
pub fn declined(kind: PathErrorKind) -> Declined {
    match kind {
        PathErrorKind::Abstract | PathErrorKind::RecursiveModule => Declined::AbstractModule,
        PathErrorKind::Application | PathErrorKind::Functor => Declined::FunctorApplication,
        PathErrorKind::Unsupported => Declined::ModulePath,
        PathErrorKind::Unbound | PathErrorKind::UnboundModule | PathErrorKind::MissingAlias => {
            Declined::MissingType
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<ForeignType>(), 16);
        assert_eq!(std::mem::size_of::<Alias>(), 12);
        assert_eq!(std::mem::size_of::<Origin>(), 8);
        assert_eq!(std::mem::size_of::<Named>(), 16);
        assert_eq!(std::mem::size_of::<Pattern>(), 16);
        assert_eq!(std::mem::size_of::<TypeTarget>(), 12);
    }
}
