//! A unit checked to its end, published as a [`Segment`] (R5a-9;
//! CHECKER_REWRITE.md 10.23).
//!
//! The types go into a graph of the publication's own, which holds what the
//! unit declares and nothing else of the worker: `publish` takes a graph by
//! value and costs its length. Rows go through
//! `segment_writer::Writer`, as those of the bridge do.
//!
//! What no table of the worker has is read from the parse tree by the index of
//! the member: locations and attributes. What a type index is called, its
//! path, is asked here only; an expansion never does.

use super::decl::{
    ABSTRACT, DeclRow, Decls, EXN, IMMEDIATE, LabelOrigin, MEMBER_MUTABLE, MEMBER_OPTIONAL,
    MEMBER_RENAMED, NOT_LOCAL, PREDEFINED, PRIVATE, RECORD, RECORD_ARRAY, ROW_OF, VARIANT,
};
use super::decl_runtime::Represented;
use super::expand::MEMO_PRIVATE;
use super::foreign::{ForeignException, ForeignTypes, ForeignValue};
use super::graph::{ARROW, CONSTR, GENERIC, Graph, NONE, Node, Param, TUPLE, Ty, VAR};
use super::name_table::Name;
use super::rows::{cell_mutable, cell_repr, field_repr, field_types};
use super::scope::{
    Binder, BinderKind, HIDDEN, Key, Namespace, Resolved, ResolvedKind, Scopes, TableId, UnitSlot,
};
use super::segment::{self, *};
use super::segment_writer::{Writer, push, tail};
use super::unify::Checker;
use super::unit::{Built, Group, Item, Items, Unit, Worker, exported};
use super::walk::WalkState;
use crate::ident::IdentFlags;
use crate::parse_arena::{LocIdx, ParseArena};
use crate::parser::ast::{
    Attribute, ConstructorArguments, ConstructorDeclaration, ExtensionConstructor,
    LabelDeclaration, PrimitiveRepr, TypeDeclaration, TypeDeclarationOrigin, TypeKind,
    ValueDescription,
};
use crate::types::variant_runtime::ValueShape;

/// `Pdot`'s position when nobody says one (`nopos`, compiler/ml/path.ml). No
/// path in a type needs one: two paths are the same without it (`Path.same`),
/// and only the lowering of a value's path reads it.
const NOPOS: i32 = -1;

/// The stamp of the first identifier a unit binds.
pub(crate) const FIRST_STAMP: i32 = 1000;

/// The stamp of an identifier the unit binds: above those of the predefined types
/// (`Ident.set_current_time 999`, compiler/ml/predef.ml), and rising in the order of
/// binding, exported or not, since identifiers are ordered by it
/// (CHECKER_REWRITE.md 10.24, decision 167). O(1).
pub(super) fn stamp_of(scopes: &Scopes, binder: u32) -> i32 {
    let at = binder
        .checked_sub(scopes.frozen.binders)
        .expect("a binder of the unit");
    FIRST_STAMP + at as i32
}

/// The digest of a segment that is not to be read: R5c computes one.
pub(crate) const NO_DIGEST: [u8; 32] = *b"tc: no digest before slice R5c\0\0";

/// Where the items of another unit are declared: what turns a row of its
/// segment back into a path. Made once a worker and unit, when a published type
/// or the typed tree first names something of it: 1 step an item of the unit's signatures.
struct Places {
    /// By `type_declarations` row: the signature that lists it, or `NONE`.
    types: Vec<u32>,
    /// By `values` row.
    values: Vec<ValuePlace>,
    /// By `extensions` row.
    extensions: Vec<ValuePlace>,
    /// By `modules` row.
    modules: Vec<ModulePlace>,
    /// By signature: the `modules` row of the structure it is, or `NONE` for
    /// the unit's own and for a module type's.
    owners: Vec<u32>,
    /// By signature: whether a path from the unit leads to it, once
    /// [`Places::has_path`] was asked. A module type has none.
    paths: Vec<Option<bool>>,
    /// The path row of the unit, live for `ModulePlace::generation`'s reason.
    unit_path: (u32, u32),
}

/// A value or an exception of another unit: 8 bytes.
#[derive(Clone, Copy)]
struct ValuePlace {
    signature: u32,
    /// Its place among the items of the signature that exist at run time (`Pdot`'s), or
    /// [`NOPOS`] for an external.
    position: i32,
}

/// A module of another unit: 16 bytes.
#[derive(Clone, Copy)]
struct ModulePlace {
    signature: u32,
    /// As `ValuePlace::position`.
    position: i32,
    /// Its path row in the publication `generation`.
    path: u32,
    generation: u32,
}

impl Places {
    fn new(segment: &Segment) -> Places {
        let pools = &segment.signature;
        let mut places = Places {
            types: vec![NONE; segment.type_declarations.len()],
            values: vec![
                ValuePlace {
                    signature: NONE,
                    position: NOPOS,
                };
                pools.values.len()
            ],
            extensions: vec![
                ValuePlace {
                    signature: NONE,
                    position: NOPOS,
                };
                pools.extensions.len()
            ],
            modules: vec![
                ModulePlace {
                    signature: NONE,
                    position: NOPOS,
                    path: NONE,
                    generation: 0,
                };
                pools.modules.len()
            ],
            owners: vec![NONE; pools.signatures.len()],
            paths: vec![None; pools.signatures.len()],
            unit_path: (0, NONE),
        };
        for (signature, items) in pools.signatures.iter().enumerate() {
            let signature = signature as u32;
            let items = items.start as usize..(items.start + items.len) as usize;
            // Of the next item that exists at run time (compiler/ml/env.ml:1335-1395).
            let mut position = 0;
            for item in &pools.ordered_items[items] {
                #[cfg(test)]
                super::steps::tick();
                match item.kind {
                    SignatureKind::Type => places.types[item.declaration as usize] = signature,
                    SignatureKind::Value => {
                        let place = &mut places.values[item.declaration as usize];
                        place.signature = signature;
                        if pools.values[item.declaration as usize].primitive == NONE {
                            place.position = position;
                            position += 1;
                        }
                    }
                    SignatureKind::Extension => {
                        let place = &mut places.extensions[item.declaration as usize];
                        (place.signature, place.position) = (signature, position);
                        position += 1;
                    }
                    SignatureKind::Module => {
                        let place = &mut places.modules[item.declaration as usize];
                        (place.signature, place.position) = (signature, position);
                        position += 1;
                        let module_type = pools.modules[item.declaration as usize].module_type;
                        if module_type != NONE
                            && let ModuleTypeRow::Signature(own) =
                                pools.module_types[module_type as usize]
                        {
                            places.owners[own as usize] = item.declaration;
                        }
                    }
                    SignatureKind::ModuleType => {
                        places.modules[item.declaration as usize].signature = signature;
                    }
                    SignatureKind::Class | SignatureKind::ClassType => {}
                }
            }
        }
        places
    }

    /// The structure `signature` stands in, [`NONE`] for the unit's own and for a module
    /// type's. O(1).
    fn around(&self, signature: u32) -> u32 {
        match self.owners[signature as usize] {
            NONE => NONE,
            module => self.modules[module as usize].signature,
        }
    }

    /// Whether modules alone are around what `signature` lists; [`NONE`] is no signature.
    /// O(1), and once a worker 2 steps for each signature on the way.
    fn has_path(&mut self, signature: u32) -> bool {
        let mut at = signature;
        let answer = loop {
            match at {
                NONE => break false,
                // The unit's own.
                0 => break true,
                _ => {}
            }
            if let Some(known) = self.paths[at as usize] {
                break known;
            }
            #[cfg(test)]
            super::steps::tick();
            at = self.around(at);
        };
        let mut from = signature;
        while from != at {
            #[cfg(test)]
            super::steps::tick();
            self.paths[from as usize] = Some(answer);
            from = self.around(from);
        }
        answer
    }
}

/// A structure of the unit. A row of `Publisher::signed`, the unit's first and each after
/// the one around it.
#[derive(Clone, Copy)]
struct Signed {
    /// Its syntax ([`NONE`]: the unit), and its row of `Ended::structures`.
    node: u32,
    ended: u32,
    /// Its members; the unit's are in scope.
    table: Option<TableId>,
    /// The structure around it, and the binder of the module: [`NONE`] for the unit.
    inside: u32,
    module: u32,
    first_binder: u32,
    /// Its row of `signatures`; [`NONE`] when it is in a hidden module, which no
    /// signature has (`rescript_hide`, compiler/ml/typemod.ml:52).
    slot: u32,
    /// Its path from the unit on; [`NONE`] for a module type and what is in one, which no
    /// path leads into.
    rooted: u32,
}

/// A module of a structure of the unit.
#[derive(Clone, Copy)]
struct OwnModule {
    binder: u32,
    /// Its structure, in `Publisher::signed`.
    inside: u32,
    /// The path row that is its identifier, or [`NONE`].
    ident: u32,
    /// Its path row in the signature being written, when that is not `ident`.
    here: u32,
    /// The path row of its place in the unit, `M.N`, once its item is written.
    place: u32,
}

/// A path that is right in one signature only: `t` in the module that declares it, `M.t`
/// outside of it.
#[derive(Clone, Copy)]
enum Here {
    /// Of a type index, in `Publisher::paths`.
    Type(u32),
    /// Of a row of `Publisher::modules`.
    Module(u32),
    /// Of a row of `Publisher::spelled`.
    Spelled(u32),
}

/// What the publications of a worker keep between two units: scratch, and
/// `Places` of the units its published types named.
#[derive(Default)]
pub struct Publisher {
    /// By node of the worker: the node of the publication's graph, or `NONE`.
    forward: Vec<Ty>,
    /// The nodes of the worker met, in the order of the nodes made for them.
    queue: Vec<Ty>,
    /// By type index: its path row, or `NONE`.
    paths: Vec<u32>,
    /// By spelling (`Instances::modules`): its path row, or `NONE`.
    spelled: Vec<u32>,
    /// By type index: the path row that is the identifier of a type of the unit.
    idents: Vec<u32>,
    /// The path row of each `t#row` of the unit, which leads through the unit or its
    /// module, and the identifier it is bound to. The path rows rise.
    row_types: Vec<(u32, u32)>,
    signed: Vec<Signed>,
    /// Scratch of [`Publisher::arrange`]: those whose place is not known yet.
    unplaced: Vec<Signed>,
    /// By their binders.
    modules: Vec<OwnModule>,
    /// By syntax: the row of `signed`.
    nodes: Vec<(u32, u32)>,
    /// The groups of types by the structure they stand in, then in their order.
    grouped: Vec<(u32, u32)>,
    /// The signature being written, and the paths made for it.
    current: u32,
    here: Vec<Here>,
    /// By unit of the worker (`Scopes::units`). A row is never stale: `add_unit`
    /// only appends, no slot gets another segment, and a new build has a new worker
    /// (`bridge::units::Kept`).
    places: Vec<Option<Places>>,
    /// The modules of a path that have no row yet, innermost first.
    chain: Vec<u32>,
    /// The same for spellings.
    spelling_chain: Vec<u32>,
    /// Scratch of [`Publisher::object`]: name, type, whether it can be set.
    fields: Vec<(u32, Ty, bool)>,
    /// Scratch of [`Publisher::variant`]: the name of a tag, what it is, and its
    /// types, a run of `tag_types`.
    tags: Vec<(u32, RowFieldKind, u32, u32)>,
    tag_types: Vec<Ty>,
    /// One a publication: which rows of `places` are of this one.
    generation: u32,
    /// A type of the publication has a variable that is not generic: see
    /// [`Publisher::make_generic`].
    weak: bool,
}

impl Publisher {
    /// The path row and the identifier of each `t#row` of the unit published last.
    pub(crate) fn row_types(&self) -> &[(u32, u32)] {
        &self.row_types
    }

    /// Ready for a unit of `nodes` nodes, `types` type indices and
    /// `modules` modules named through an alias. One fill of each table.
    fn start(&mut self, nodes: usize, types: usize, modules: usize) {
        self.queue.clear();
        self.row_types.clear();
        self.weak = false;
        self.forward.clear();
        self.forward.resize(nodes, Ty(NONE));
        self.start_names(types, modules);
    }

    /// No path has a row yet. One fill of each table.
    fn start_names(&mut self, types: usize, modules: usize) {
        self.here.clear();
        for (table, len) in [
            (&mut self.paths, types),
            (&mut self.idents, types),
            (&mut self.spelled, modules),
        ] {
            table.clear();
            table.resize(len, NONE);
        }
        self.generation = match self.generation.checked_add(1) {
            Some(generation) => generation,
            None => {
                self.places.clear();
                1
            }
        };
    }

    /// Find the structures of the unit, and what stands in which. 1 step a module, and
    /// sorts of them and of the groups.
    fn arrange(&mut self, scopes: &Scopes, w: &WalkState) {
        self.signed.clear();
        self.modules.clear();
        self.unplaced.clear();
        self.unplaced.push(Signed {
            node: NONE,
            ended: NONE,
            table: None,
            inside: NONE,
            module: NONE,
            first_binder: 0,
            slot: 0,
            rooted: NONE,
        });
        // A structure, then those in it from the last to the first: the order of
        // `bridge::from_old`, so that two publications of a unit have the same rows.
        let mut slots = 0;
        while let Some(mut open) = self.unplaced.pop() {
            let at = self.signed.len() as u32;
            if open.slot != NONE {
                open.slot = slots;
                slots += 1;
            }
            self.signed.push(open);
            for &Binder(binder) in w.bound(open.ended).modules {
                #[cfg(test)]
                super::steps::tick();
                self.modules.push(OwnModule {
                    binder,
                    inside: at,
                    ident: NONE,
                    here: NONE,
                    place: NONE,
                });
                let binders = &scopes.binders;
                let kind = binders.kind[binder as usize];
                let named = matches!(kind, BinderKind::Module | BinderKind::ModuleType);
                if !named || binders.payload[binder as usize] == NONE {
                    continue;
                }
                let table = TableId(binders.payload[binder as usize]);
                let structures = &w.ended.structures;
                let ended = structures.partition_point(|row| row.table.0 < table.0);
                let row = structures[ended];
                debug_assert_eq!(row.table.0, table.0);
                let hidden = open.slot == NONE || binders.used[binder as usize] & HIDDEN != 0;
                self.unplaced.push(Signed {
                    node: row.node,
                    ended: ended as u32,
                    table: Some(table),
                    inside: at,
                    module: binder,
                    first_binder: row.first_binder,
                    slot: if hidden { NONE } else { 0 },
                    rooted: NONE,
                });
            }
        }
        self.modules.sort_unstable_by_key(|module| module.binder);
        self.nodes.clear();
        let nodes = self.signed.iter().zip(0..);
        self.nodes
            .extend(nodes.map(|(signed, at)| (signed.node, at)));
        self.nodes.sort_unstable();
        self.grouped.clear();
        let groups = w.groups.iter().zip(0..);
        self.grouped
            .extend(groups.map(|(group, at)| (group.structure, at)));
        self.grouped.sort_unstable();
    }

    /// The next signature is that of row `at` of `signed`. A node is another one in each,
    /// since the paths in it are. 1 write a node and a path of the last one.
    fn enter_signature(&mut self, at: u32) {
        for ty in self.queue.drain(..) {
            self.forward[ty.0 as usize] = Ty(NONE);
        }
        self.enter_place(at);
    }

    /// Types and modules are named from the structure in row `at` of `signed` from here on.
    /// 1 write a path of the last one.
    fn enter_place(&mut self, at: u32) {
        for here in self.here.drain(..) {
            match here {
                Here::Type(at) => self.paths[at as usize] = NONE,
                Here::Module(at) => self.modules[at as usize].here = NONE,
                Here::Spelled(at) => self.spelled[at as usize] = NONE,
            }
        }
        self.current = at;
    }

    /// The names of the typed tree come next, for the unit that was published last: its
    /// structures are still the ones [`Publisher::arrange`] found. One fill of each table and
    /// 1 step a module.
    pub(super) fn start_tree(&mut self, foreign: &ForeignTypes, types: usize) {
        self.start_names(types, foreign.instances.modules.len());
        for module in &mut self.modules {
            #[cfg(test)]
            super::steps::tick();
            (module.ident, module.here) = (NONE, NONE);
        }
        self.current = 0;
    }

    /// The tree is in the structure of the syntax `node` from here on, [`NONE`] for the unit.
    /// One binary search and [`Publisher::enter_place`].
    pub(super) fn enter_structure(&mut self, node: u32) {
        let at = self.nodes.partition_point(|&(known, _)| known < node);
        let (known, signed) = self.nodes[at];
        assert_eq!(known, node, "a structure of the unit published last");
        self.enter_place(signed);
    }

    /// Whether the signature being written is that of row `at` of `signed` or in it: its
    /// items are named by their identifiers there. O(1): the binders of a module are
    /// those from its first one up to the module's own.
    fn is_open(&self, at: u32) -> bool {
        let (outer, inner) = (self.signed[at as usize], self.signed[self.current as usize]);
        outer.first_binder <= inner.first_binder && inner.module <= outer.module
    }

    /// The row of a module of the unit. One binary search.
    fn own_module(&self, binder: u32) -> usize {
        let at = self
            .modules
            .partition_point(|module| module.binder < binder);
        debug_assert_eq!(self.modules[at].binder, binder);
        at
    }

    /// The path row of a module of the unit, no alias on the way. 1 step and a binary
    /// search for each module it goes through that has none yet; a loop.
    fn own_module_path(&mut self, worker: Named<'_>, out: &mut impl PathRows, binder: u32) -> u32 {
        let text = |binder: u32| {
            let key = worker.scopes.binders.key[binder as usize];
            worker.scopes.names.text(Key(key).name())
        };
        let mut chain = std::mem::take(&mut self.chain);
        chain.clear();
        let mut at = self.own_module(binder);
        let mut path = loop {
            #[cfg(test)]
            super::steps::tick();
            let module = self.modules[at];
            if module.here != NONE {
                break module.here;
            }
            if self.is_open(module.inside) {
                if module.ident == NONE {
                    self.modules[at].ident = out.own_item(text(module.binder), module.binder);
                }
                break self.modules[at].ident;
            }
            chain.push(at as u32);
            at = self.own_module(self.signed[module.inside as usize].module);
        };
        while let Some(at) = chain.pop() {
            path = out.dot(path, text(self.modules[at as usize].binder));
            self.modules[at as usize].here = path;
            self.here.push(Here::Module(at));
        }
        self.chain = chain;
        path
    }

    /// The type `source` is when its row ends in a `M.t#row`: through a path, so not that
    /// of a type whose structure is being written, whose declaration keeps its row
    /// (`is_constr_row ~allow_ident:false`, compiler/ml/btype.ml:218). The cost of
    /// `Checker::constructor_of_row`, and for a type of the unit two binary searches.
    fn fixed_row_name(&mut self, worker: &mut Source<'_>, source: Ty) -> Option<Node> {
        let last = worker.c.constructor_of_row(source)?;
        let own = worker.names.decls.rows.get(last.a as usize);
        let owner = match own.filter(|decl| decl.flags & ROW_OF != 0) {
            None => worker.c.types.row_owner(last.a),
            Some(_) if self.is_open(self.structure_of(worker.names, last.a)) => NONE,
            Some(decl) => decl.members,
        };
        (owner != NONE).then(|| worker.c.owner_of_row(last, owner))
    }

    /// The row of `signed` of the structure that declares a type of the unit. Two binary
    /// searches.
    fn structure_of(&self, worker: Named<'_>, type_index: u32) -> u32 {
        let decl = worker.decls.rows[type_index as usize];
        // `t#row` comes before the group of `t`.
        let member = match decl.flags & ROW_OF {
            0 => type_index,
            _ => decl.members,
        };
        let group = worker
            .walk
            .groups
            .partition_point(|group| group.first <= member)
            - 1;
        let node = worker.walk.groups[group].structure;
        let at = self.nodes.partition_point(|&(known, _)| known < node);
        let (known, signed) = self.nodes[at];
        assert_eq!(known, node, "a type of a `let module` leaves it");
        signed
    }

    /// The path row of a type of the unit. The cost of [`Publisher::structure_of`] and
    /// [`Publisher::own_module_path`].
    fn own_type_path(
        &mut self,
        worker: Named<'_>,
        out: &mut impl PathRows,
        type_index: u32,
    ) -> u32 {
        let signed = self.structure_of(worker, type_index);
        let name = worker.decls.rows[type_index as usize].name;
        let name = worker.scopes.names.text(name);
        if self.is_open(signed) {
            let ident = &mut self.idents[type_index as usize];
            if *ident == NONE {
                *ident = out.own_type(name, worker.decls.uses.binders[type_index as usize][0]);
            }
            return *ident;
        }
        let parent = self.own_module_path(worker, out, self.signed[signed as usize].module);
        out.dot(parent, name)
    }

    /// The path row of what the alias `binder` stands for, as it was written. That of
    /// the paths it calls.
    fn alias_path(
        &mut self,
        worker: Named<'_>,
        out: &mut impl PathRows,
        names: &[(u32, u32)],
        binder: u32,
    ) -> u32 {
        if let Ok(at) = names.binary_search_by_key(&binder, |&(alias, _)| alias) {
            let instance = worker.foreign.instances.instances[names[at].1 as usize];
            return self.spelling_path(worker, out, instance.module);
        }
        let target = Resolved(worker.scopes.binders.payload[binder as usize]);
        if let ResolvedKind::Unit(unit) = target.kind() {
            return self.unit_path(worker, out, unit);
        }
        let step = worker
            .scopes
            .module_step(target)
            .expect("a module of a unit");
        match step.unit {
            NONE => self.own_module_path(worker, out, step.item),
            unit => self.module_path(worker, out, unit, step.item),
        }
    }

    /// The path row of what `binder`, a name for a module type, stands for, as it was
    /// written. That of the paths it calls.
    fn type_name_path(
        &mut self,
        worker: Named<'_>,
        out: &mut impl PathRows,
        names: &[(u32, u32)],
        binder: u32,
    ) -> u32 {
        let target = Resolved(worker.scopes.binders.payload[binder as usize]);
        if let Ok(at) = names.binary_search_by_key(&binder, |&(name, _)| name) {
            let instance = worker.foreign.instances.instances[names[at].1 as usize];
            let parent = self.spelling_path(worker, out, instance.module);
            let key = match target.kind() {
                ResolvedKind::Import(row) => worker.scopes.imported_members[row as usize].key,
                _ => worker.scopes.binders.key[target.0 as usize],
            };
            return out.dot(parent, worker.scopes.names.text(Key(key).name()));
        }
        let step = worker
            .scopes
            .module_step(target)
            .expect("no unit is a module type");
        match step.unit {
            NONE => self.own_module_path(worker, out, step.item),
            unit => self.module_path(worker, out, unit, step.item),
        }
    }

    /// The node of `out` for a node of the worker; a new one is written by
    /// [`Publisher::fill`]. 1 step a new node.
    fn node(&mut self, g: &mut Graph, out: &mut Graph, ty: Ty) -> Ty {
        let ty = g.repr(ty);
        let known = &mut self.forward[ty.0 as usize];
        if known.0 == NONE {
            #[cfg(test)]
            super::steps::tick();
            *known = out.push(g.nodes[ty.0 as usize]);
            self.queue.push(ty);
        }
        *known
    }

    /// Write the nodes [`Publisher::node`] made since `from`, and those they
    /// name: a queue, no recursion. 1 step a slot, plus a path a type first
    /// named.
    fn fill(&mut self, from: &mut usize, of: Of, worker: &mut Source<'_>, out: &mut Out<'_>) {
        while let Some(&source) = self.queue.get(*from) {
            *from += 1;
            let mut node = worker.c.g.nodes[source.0 as usize];
            match node.tag() {
                VAR => {
                    self.weak |= node.level != GENERIC;
                    node.a = out.name(worker.names.scopes, node.a);
                    node.b = 0;
                }
                ARROW => {
                    let first = node.b;
                    node.a = self.node(&mut worker.c.g, &mut out.graph, Ty(node.a)).0;
                    node.b = out.graph.params.len() as u32;
                    for at in 0..node.arity() {
                        #[cfg(test)]
                        super::steps::tick();
                        let param = worker.c.g.params[(first + at) as usize];
                        let ty = self.node(&mut worker.c.g, &mut out.graph, param.ty);
                        let label = match param.label {
                            NONE => NONE,
                            label => out.name(worker.names.scopes, label >> 1) << 1 | label & 1,
                        };
                        // A label is published without its location, which may be
                        // of another unit's source: nobody reads the location of a
                        // label in a type (CHECKER_REWRITE 10.23, 109a).
                        let loc = NONE;
                        out.graph.params.push(Param { ty, label, loc });
                    }
                }
                CONSTR | TUPLE => {
                    if node.head & EXTENDED != 0
                        && matches!(
                            worker.c.extras.descriptors[node.a as usize],
                            ExtraDescriptor::Object | ExtraDescriptor::Variant(_)
                        )
                        && let Some(named) = self.fixed_row_name(worker, source)
                    {
                        // A type that ends in the `t#row` of another unit, or of a
                        // module it is not in, is `t` (compiler/ml/ctype.ml:4323-4329).
                        node = named;
                    }
                    let first = node.b + u32::from(node.tag() == CONSTR);
                    if node.tag() == CONSTR {
                        // It says of the worker's memo what the slot below, empty
                        // here, held.
                        node.head &= !MEMO_PRIVATE;
                        node.a = self.path(worker.names, out, node.a);
                    } else if self.row(source, of, &mut node, worker, out) {
                        out.graph.nodes[self.forward[source.0 as usize].0 as usize] = node;
                        continue;
                    } else if node.head & EXTENDED != 0 {
                        let extra = match worker.c.extras.descriptors[node.a as usize] {
                            extra @ (ExtraDescriptor::Poly | ExtraDescriptor::Nil) => extra,
                            ExtraDescriptor::Univar(name) => {
                                ExtraDescriptor::Univar(out.name(worker.names.scopes, name))
                            }
                            other => unreachable!("an annotation with {other:?} declines"),
                        };
                        node.a = push(&mut out.w.rows.descriptor_extras, extra);
                    }
                    node.b = out.graph.lists.len() as u32;
                    if node.tag() == CONSTR {
                        out.graph.lists.push(Ty(NONE));
                    }
                    for at in 0..node.arity() {
                        #[cfg(test)]
                        super::steps::tick();
                        let child = worker.c.g.lists[(first + at) as usize];
                        let child = self.node(&mut worker.c.g, &mut out.graph, child);
                        out.graph.lists.push(child);
                    }
                }
                tag => unreachable!("a representative node of tag {tag}"),
            }
            out.graph.nodes[self.forward[source.0 as usize].0 as usize] = node;
        }
    }

    /// A unit is accepted with a variable that is not generic where an expansion drops
    /// it (`closed_schema`, compiler/ml/ctype.ml:4281-4314), and saved it is generic, as
    /// every node is (`newpersty`, compiler/ml/subst.ml:116-119). A reader takes a
    /// variable from a template, and a template stops at a node that is not generic, so
    /// the nodes above it have to be generic too. Nothing for a unit without such a
    /// variable; else 1 step a node, and `publish` captures what two items share in each.
    fn make_generic(&self, out: &mut Graph) {
        if !self.weak {
            return;
        }
        for node in &mut out.nodes {
            #[cfg(test)]
            super::steps::tick();
            node.level = GENERIC;
        }
    }

    /// A variant or an object, `false` for any other node. A chain of variants is one
    /// row, a reference is what it is settled to, and the fields of an object are new
    /// nodes. [`Of::Shown`] is normalized (`normalize_type`,
    /// compiler/ml/ctype.ml:4333-4373): tags and fields by name, no absent tag, no
    /// second type equal to an earlier one of its tag, and `source` marked
    /// [`NORMALIZED`]. [`Of::Written`] keeps the order it was typed in, in which another
    /// unit's warning 8 names missing tags.
    ///
    /// 1 step a tag, a type of one and a field, and a sort for a value;
    /// `Checker::equal` a pair of the types of one tag.
    fn row(
        &mut self,
        source: Ty,
        of: Of,
        node: &mut Node,
        worker: &mut Source<'_>,
        out: &mut Out<'_>,
    ) -> bool {
        if node.head & EXTENDED == 0 {
            return false;
        }
        let (extra, slots) = match worker.c.extras.descriptors[node.a as usize] {
            ExtraDescriptor::Object => {
                let first = worker.c.g.lists[node.b as usize];
                let fields = self.object(first, node.level, of, worker, out);
                let b = out.graph.lists.len() as u32;
                out.graph.lists.push(fields);
                (ExtraDescriptor::Object, b)
            }
            ExtraDescriptor::Variant(_) => self.variant(source, of, worker, out),
            _ => return false,
        };
        node.head = TUPLE | EXTENDED | (out.graph.lists.len() as u32 - slots) << 8;
        node.a = push(&mut out.w.rows.descriptor_extras, extra);
        node.b = slots;
        if of == Of::Shown {
            worker.c.g.nodes[source.0 as usize].head |= NORMALIZED;
        }
        true
    }

    /// The nodes of the fields from `first` on; the first of them, or what the
    /// object ends in when it has none.
    fn object(
        &mut self,
        first: Ty,
        level: u32,
        of: Of,
        worker: &mut Source<'_>,
        out: &mut Out<'_>,
    ) -> Ty {
        let mut fields = std::mem::take(&mut self.fields);
        let mut rest = worker.c.g.repr(first);
        loop {
            let node = worker.c.g.nodes[rest.0 as usize];
            if node.head & EXTENDED == 0 {
                break;
            }
            let extra = worker.c.extras.descriptors[node.a as usize];
            let ExtraDescriptor::Field { name, mutability } = extra else {
                break;
            };
            #[cfg(test)]
            super::steps::tick();
            let mutable = cell_mutable(&worker.c.g, cell_repr(&worker.c.g, Ty(mutability)));
            fields.push((name, worker.c.g.lists[node.b as usize], mutable));
            rest = worker.c.g.lists[node.b as usize + 1];
            rest = worker.c.g.repr(rest);
        }
        let names = &worker.names.scopes.names;
        if of == Of::Shown {
            fields.sort_by(|left, right| names.text(Name(left.0)).cmp(names.text(Name(right.0))));
        }
        let mut list = self.node(&mut worker.c.g, &mut out.graph, rest);
        for (name, ty, mutable) in fields.drain(..).rev() {
            let ty = self.node(&mut worker.c.g, &mut out.graph, ty);
            let b = out.graph.lists.len() as u32;
            out.graph.lists.extend_from_slice(&[ty, list]);
            let field = ExtraDescriptor::Field {
                name: out.name(worker.names.scopes, name),
                mutability: push(&mut out.w.rows.mutabilities, mutable),
            };
            list = out.graph.push(Node {
                head: TUPLE | EXTENDED | 2 << 8,
                level,
                a: push(&mut out.w.rows.descriptor_extras, field),
                b,
            });
        }
        self.fields = fields;
        list
    }

    /// The row and the slots of the variant `source`, and where the slots start.
    fn variant(
        &mut self,
        source: Ty,
        of: Of,
        worker: &mut Source<'_>,
        out: &mut Out<'_>,
    ) -> (ExtraDescriptor, u32) {
        let mut tags = std::mem::take(&mut self.tags);
        let mut types = std::mem::take(&mut self.tag_types);
        let mut node = worker.c.g.nodes[source.0 as usize];
        let (row, more) = loop {
            let ExtraDescriptor::Variant(row) = worker.c.extras.descriptors[node.a as usize] else {
                unreachable!("a variant");
            };
            let row = worker.c.extras.variants[row as usize];
            for at in row.fields.start..row.fields.start + row.fields.len {
                #[cfg(test)]
                super::steps::tick();
                let field = worker.c.extras.row_fields[at as usize];
                let now = field_repr(&worker.c.g, node.b, node.arity(), field);
                let first = types.len();
                match now.kind {
                    RowFieldKind::Absent if of == Of::Shown => continue,
                    RowFieldKind::Absent => {}
                    RowFieldKind::Present if now.first.0 == NONE => {}
                    RowFieldKind::Present => types.push(now.first),
                    RowFieldKind::Either { .. } => {
                        field_types(&worker.c.g, node.b, node.arity(), field, &mut types);
                        // The first can equal none before it.
                        let compared = match of {
                            Of::Shown => first + 1,
                            Of::Written => types.len(),
                        };
                        let mut kept = compared;
                        for at in compared..types.len() {
                            #[cfg(test)]
                            super::steps::tick();
                            let ty = types[at];
                            if (first..kept)
                                .any(|before| worker.c.equal(false, &[ty], &[types[before]]))
                            {
                                continue;
                            }
                            types[kept] = ty;
                            kept += 1;
                        }
                        types.truncate(kept.min(types.len()));
                    }
                }
                tags.push((
                    field.name,
                    now.kind,
                    first as u32,
                    (types.len() - first) as u32,
                ));
            }
            let more = worker.c.g.lists[(node.b + row.more) as usize];
            let more = worker.c.g.repr(more);
            let next = worker.c.g.nodes[more.0 as usize];
            if !worker.c.is_variant(next) {
                break (row, more);
            }
            node = next;
        };
        let names = &worker.names.scopes.names;
        if of == Of::Shown {
            tags.sort_unstable_by(|left, right| {
                names.text(Name(left.0)).cmp(names.text(Name(right.0)))
            });
        }
        let b = out.graph.lists.len();
        let fields = out.w.rows.row_fields.len() as u32;
        for (name, kind, first, len) in tags.drain(..) {
            let start = (out.graph.lists.len() - b) as u32;
            for &ty in &types[first as usize..(first + len) as usize] {
                let ty = self.node(&mut worker.c.g, &mut out.graph, ty);
                out.graph.lists.push(ty);
            }
            let row = RowFieldRow {
                name: out.name(worker.names.scopes, name),
                types: Range { start, len },
                link: NONE,
                kind,
            };
            out.w.rows.row_fields.push(row);
        }
        let fields = tail(out.w.rows.row_fields.len(), fields);
        let slot = (out.graph.lists.len() - b) as u32;
        let more = self.node(&mut worker.c.g, &mut out.graph, more);
        out.graph.lists.push(more);
        let arguments = Range {
            start: slot + 1,
            len: row.name_arguments.len,
        };
        for at in 0..arguments.len {
            #[cfg(test)]
            super::steps::tick();
            let ty = worker.c.g.lists[(node.b + row.name_arguments.start + at) as usize];
            let ty = self.node(&mut worker.c.g, &mut out.graph, ty);
            out.graph.lists.push(ty);
        }
        let row = VariantRow {
            fields,
            more: slot,
            name: match row.name {
                NONE => NONE,
                name => self.path(worker.names, out, name),
            },
            name_arguments: if row.name == NONE {
                Range::default()
            } else {
                arguments
            },
            closed: row.closed,
            fixed: row.fixed,
        };
        types.clear();
        (self.tags, self.tag_types) = (tags, types);
        let row = push(&mut out.w.rows.variants, row);
        (ExtraDescriptor::Variant(row), b as u32)
    }

    /// The path row of a type index: a type of the unit has one from the
    /// start, a predefined one gets its identifier, one of another unit the
    /// path its row spells, an inline record that of its constructor. O(1) once known.
    pub(super) fn path(
        &mut self,
        worker: Named<'_>,
        out: &mut impl PathRows,
        type_index: u32,
    ) -> u32 {
        let known = self.paths[type_index as usize];
        if known != NONE {
            return known;
        }
        let path = match PREDEFINED.get(type_index as usize) {
            Some(_) => out.predefined(type_index),
            None => {
                let own = worker.decls.rows.get(type_index as usize);
                let own = own.is_some_and(|decl| decl.kind != NOT_LOCAL);
                self.here.push(Here::Type(type_index));
                if worker.decls.is_inline(type_index) {
                    self.inline_path(worker, out, type_index)
                } else if own {
                    self.own_type_path(worker, out, type_index)
                } else {
                    self.foreign_path(worker, out, type_index)
                }
            }
        };
        self.paths[type_index as usize] = path;
        path
    }

    /// [`Publisher::path`] of a type of another unit, or of this one under an alias. A binary search of the
    /// types entered, then 1 step a module that has no row yet.
    fn foreign_path(&mut self, worker: Named<'_>, out: &mut impl PathRows, type_index: u32) -> u32 {
        if let Some(own) = worker.foreign.own.row(type_index) {
            let instance = worker.foreign.instances.instances[own.instance as usize];
            let parent = self.spelling_path(worker, out, instance.module);
            let name = worker.decls.rows[own.declared as usize].name;
            return out.dot(parent, worker.scopes.names.text(name));
        }
        let rows = &worker.foreign.rows;
        let at = rows.partition_point(|row| row.type_index < type_index);
        let row = rows[at];
        debug_assert_eq!(row.type_index, type_index);
        let slot = &worker.scopes.units[row.unit as usize];
        let parent = if row.instance == NONE {
            let places = self.places(row.unit, slot);
            let signature = places.types[row.declaration as usize];
            match places.owners[signature as usize] {
                NONE => self.unit_path(worker, out, row.unit),
                module => self.module_path(worker, out, row.unit, module),
            }
        } else {
            self.spelling_path(
                worker,
                out,
                worker.foreign.instances.instances[row.instance as usize].module,
            )
        };
        let segment = &*slot.segment;
        // The text of a type is its item's, which its declaration's path ends in.
        let path = segment.type_declarations[row.declaration as usize].path;
        out.dot(parent, declared_name(segment, path))
    }

    /// The path `t.A` of the inline record `type_index` (compiler/ml/datarepr.ml:171):
    /// `let A(r) = ..` binds a value of that type. A binary search and the path of `t`.
    /// (R6e)
    fn inline_path(&mut self, worker: Named<'_>, out: &mut impl PathRows, type_index: u32) -> u32 {
        let inlined = worker.decls.inlined(type_index);
        let [_, member, owner] = inlined.expect("the constructor of an inline record");
        if owner == EXN {
            return self.exception_path(worker, out, member);
        }
        let parent = self.path(worker, out, owner);
        let name = worker.decls.members[member as usize].name;
        out.dot(parent, worker.scopes.names.text(name))
    }

    /// The path of the exception `member`, which is that of its inline record
    /// (`extension_descr`, compiler/ml/datarepr.ml:218-226). Asked for `let E(r) = ..`
    /// alone, a unit that is refused when it is lowered: such a pattern can fail
    /// (compiler/ml/translmod.ml:534). O(the exceptions of its unit). (R6e)
    #[cold]
    fn exception_path(&mut self, worker: Named<'_>, out: &mut impl PathRows, member: u32) -> u32 {
        let name = worker.decls.members[member as usize].name;
        let spelled = |instance: u32| worker.foreign.instances.instances[instance as usize].module;
        let foreign = worker.foreign.exception_of(member);
        let parent = if let Some([_, _, instance]) = worker.decls.aliased_exception(member) {
            self.spelling_path(worker, out, spelled(instance))
        } else if let Some(exception) = foreign {
            if exception.instance != NONE {
                self.spelling_path(worker, out, spelled(exception.instance))
            } else {
                let slot = &worker.scopes.units[exception.unit as usize];
                let pools = &slot.segment.signature;
                let is_it = |item: &SignatureItemRow| {
                    item.kind == SignatureKind::Extension && item.declaration == exception.extension
                };
                let signature = pools.signatures.iter().position(|items| {
                    let items = items.start as usize..(items.start + items.len) as usize;
                    pools.ordered_items[items].iter().any(is_it)
                });
                let signature = signature.expect("an exception of the unit");
                match self.places(exception.unit, slot).owners[signature] {
                    NONE => self.unit_path(worker, out, exception.unit),
                    module => self.module_path(worker, out, exception.unit, module),
                }
            }
        } else {
            let payloads = &worker.scopes.binders.payload;
            let found = self.signed.iter().zip(0..).find_map(|(signed, at)| {
                let binders = worker.walk.bound(signed.ended).extensions.iter();
                let mut binders = binders.map(|binder| binder.0);
                let binder = binders.find(|&binder| payloads[binder as usize] == member)?;
                Some((at, signed.module, binder))
            });
            let (signed, module, binder) = found.expect("an exception of the unit");
            if self.is_open(signed) {
                return out.own_item(worker.scopes.names.text(name), binder);
            }
            self.own_module_path(worker, out, module)
        };
        out.dot(parent, worker.scopes.names.text(name))
    }

    /// O(1), after [`Places::new`] once.
    fn places(&mut self, unit: u32, slot: &UnitSlot) -> &mut Places {
        let at = unit as usize;
        if at >= self.places.len() {
            self.places.resize_with(at + 1, || None);
        }
        self.places[at].get_or_insert_with(|| Places::new(&slot.segment))
    }

    /// The path row of a unit: a persistent identifier. O(1).
    fn unit_path(&mut self, worker: Named<'_>, out: &mut impl PathRows, unit: u32) -> u32 {
        let generation = self.generation;
        let slot = &worker.scopes.units[unit as usize];
        let known = &mut self.places(unit, slot).unit_path;
        if known.0 != generation {
            let name = worker.scopes.names.text(slot.name);
            *known = (generation, out.unit(name));
        }
        known.1
    }

    /// The path row of a module of another unit in its unit, no alias on the
    /// way. 1 step a module that has none yet; a loop.
    fn module_path(
        &mut self,
        worker: Named<'_>,
        out: &mut impl PathRows,
        unit: u32,
        module: u32,
    ) -> u32 {
        let mut parent = self.unit_path(worker, out, unit);
        let generation = self.generation;
        let slot = &worker.scopes.units[unit as usize];
        let mut chain = std::mem::take(&mut self.chain);
        chain.clear();
        let places = self.places(unit, slot);
        let mut at = module;
        while at != NONE {
            let place = places.modules[at as usize];
            if place.generation == generation {
                parent = place.path;
                break;
            }
            #[cfg(test)]
            super::steps::tick();
            chain.push(at);
            at = places.owners[place.signature as usize];
        }
        while let Some(module) = chain.pop() {
            let place = &mut places.modules[module as usize];
            let path = module_row(out, &slot.segment, module, parent);
            place.path = path;
            place.generation = generation;
            parent = path;
        }
        self.chain = chain;
        parent
    }

    /// The path row of a module as it is spelled through an alias
    /// (`Instances::modules`). 1 step a spelling that has none yet.
    fn spelling_path(&mut self, worker: Named<'_>, out: &mut impl PathRows, name: u32) -> u32 {
        let mut chain = std::mem::take(&mut self.spelling_chain);
        chain.clear();
        let mut at = name;
        while at != NONE && self.spelled[at as usize] == NONE {
            #[cfg(test)]
            super::steps::tick();
            chain.push(at);
            at = worker.foreign.instances.modules[at as usize].parent;
        }
        let mut path = match at {
            NONE => NONE,
            known => self.spelled[known as usize],
        };
        while let Some(at) = chain.pop() {
            let row = worker.foreign.instances.modules[at as usize];
            path = match (path, row.unit) {
                (NONE, NONE) => self.own_module_path(worker, out, row.item),
                (NONE, unit) => self.module_path(worker, out, unit, row.item),
                (path, NONE) => {
                    let key = Key(worker.scopes.binders.key[row.item as usize]);
                    out.dot(path, worker.scopes.names.text(key.name()))
                }
                (path, unit) => {
                    let slot = &worker.scopes.units[unit as usize];
                    module_row(out, &slot.segment, row.item, path)
                }
            };
            self.spelled[at as usize] = path;
            self.here.push(Here::Spelled(at));
        }
        self.spelling_chain = chain;
        path
    }

    /// Whether [`Publisher::components`] is the path of every type entered: false when a
    /// type, or the alias it is spelled through, is declared in a module type. 1 step a
    /// type and a module of [`Instances::modules`], [`Places::has_path`], and
    /// `Places::new` once a worker and unit; a binary search an alias.
    ///
    /// [`Instances::modules`]: super::instance::Instances::modules
    pub(super) fn names_all(&mut self, scopes: &Scopes, foreign: &ForeignTypes) -> bool {
        // An alias of this unit is written as what it stands for (`module_components`).
        for name in &foreign.instances.modules {
            #[cfg(test)]
            super::steps::tick();
            if name.unit != NONE
                || scopes.binders.kind[name.item as usize] != BinderKind::ModuleAlias
                // The path it is written with is one of these too.
                || foreign.written_as(name.item) != NONE
            {
                continue;
            }
            let target = Resolved(scopes.binders.payload[name.item as usize]);
            if let Some(step) = scopes.module_step(target)
                && step.unit != NONE
            {
                let places = self.places(step.unit, &scopes.units[step.unit as usize]);
                let signature = places.modules[step.item as usize].signature;
                if !places.has_path(signature) {
                    return false;
                }
            }
        }
        // The type itself, and the first module of each spelling; what comes after that is
        // found in it.
        let types = foreign.rows.iter().filter(|row| {
            #[cfg(test)]
            super::steps::tick();
            row.instance == NONE
        });
        let mut named = types.map(|row| (row.unit, row.declaration, false));
        let aliases = foreign.instances.modules.iter().filter(|name| {
            #[cfg(test)]
            super::steps::tick();
            name.parent == NONE && name.unit != NONE
        });
        let mut aliases = aliases.map(|name| (name.unit, name.item, true));
        let mut has_path = |(unit, item, is_module): (u32, u32, bool)| {
            let places = self.places(unit, &scopes.units[unit as usize]);
            let signature = match is_module {
                true => places.modules[item as usize].signature,
                false => places.types[item as usize],
            };
            places.has_path(signature)
        };
        named.all(&mut has_path) && aliases.all(&mut has_path)
    }

    /// The names in the path [`Publisher::foreign_path`] writes, the last one
    /// first and the unit at the end. `aliases` are `ForeignTypes::alias_names`. One binary
    /// search of the types entered, then `Publisher::module_components`.
    pub(super) fn components<'s>(
        &mut self,
        scopes: &'s Scopes,
        foreign: &'s ForeignTypes,
        aliases: &[(u32, u32)],
        type_index: u32,
        names: &mut Vec<Component<'s>>,
    ) {
        let rows = &foreign.rows;
        let row = rows[rows.partition_point(|row| row.type_index < type_index)];
        debug_assert_eq!(row.type_index, type_index);
        let slot = &scopes.units[row.unit as usize];
        let declaration = &slot.segment.type_declarations[row.declaration as usize];
        names.push((declared_name(&slot.segment, declaration.path), NOPOS));
        let signature = self.places(row.unit, slot).types[row.declaration as usize];
        let place = (row.unit, signature);
        self.module_components(scopes, foreign, aliases, place, row.instance, names);
    }

    /// The same of the path that `row` of `ForeignTypes::values` is found by, with the
    /// place of each component in its module. O(1), then 1 step a module.
    pub(super) fn value_components<'s>(
        &mut self,
        scopes: &'s Scopes,
        foreign: &'s ForeignTypes,
        aliases: &[(u32, u32)],
        row: ForeignValue,
        names: &mut Vec<Component<'s>>,
    ) {
        let (unit, value) = scopes.imported_value(row.member);
        let slot = &scopes.units[unit as usize];
        let (segment, item) = scopes.item(row.member);
        let place = self.places(unit, slot).values[value as usize];
        names.push((segment.text(item.name), place.position));
        self.module_components(
            scopes,
            foreign,
            aliases,
            (unit, place.signature),
            row.instance,
            names,
        );
    }

    /// The same of an exception, whose name is `name`, that is not found through an alias of
    /// this unit (`Builder::exception_path`). O(1), then 1 step a module.
    pub(super) fn exception_components<'s>(
        &mut self,
        scopes: &'s Scopes,
        foreign: &'s ForeignTypes,
        row: ForeignException,
        name: &'s str,
        names: &mut Vec<Component<'s>>,
    ) {
        let slot = &scopes.units[row.unit as usize];
        let place = self.places(row.unit, slot).extensions[row.extension as usize];
        names.push((name, place.position));
        let module = (row.unit, place.signature);
        self.module_components(scopes, foreign, &[], module, row.instance, names);
    }

    /// The place an exception of another unit has in its module. O(1).
    pub(super) fn exception_position(&mut self, scopes: &Scopes, row: ForeignException) -> i32 {
        let slot = &scopes.units[row.unit as usize];
        self.places(row.unit, slot).extensions[row.extension as usize].position
    }

    /// Those of the module that `signature` of `unit` is the structure of, as `instance`
    /// has it. A module found behind an alias has no known place: its path is another's
    /// once the alias is followed. The alias itself has its own. In place of an alias of
    /// this unit stands what it is an alias of, to which the lowering would follow it. 1
    /// step a module and an alias, and one binary search an alias of this unit.
    fn module_components<'s>(
        &mut self,
        scopes: &'s Scopes,
        foreign: &'s ForeignTypes,
        aliases: &[(u32, u32)],
        (unit, signature): (u32, u32),
        instance: u32,
        names: &mut Vec<Component<'s>>,
    ) {
        let module_name = |unit: u32, module: u32| {
            let segment = &*scopes.units[unit as usize].segment;
            declared_name(segment, segment.signature.modules[module as usize].path)
        };
        let (unit, mut module) = if instance == NONE {
            let places = self.places(unit, &scopes.units[unit as usize]);
            (unit, places.owners[signature as usize])
        } else {
            let instances = &foreign.instances;
            let module = instances.instances[instance as usize].module;
            let mut name = instances.modules[module as usize];
            loop {
                #[cfg(test)]
                super::steps::tick();
                if name.unit != NONE {
                    if name.parent == NONE {
                        break (name.unit, name.item);
                    }
                    names.push((module_name(name.unit, name.item), NOPOS));
                    name = instances.modules[name.parent as usize];
                } else if let Ok(at) = aliases.binary_search_by_key(&name.item, |row| row.0) {
                    let target = instances.instances[aliases[at].1 as usize].module;
                    name = instances.modules[target as usize];
                } else {
                    let target = Resolved(scopes.binders.payload[name.item as usize]);
                    if let ResolvedKind::Unit(unit) = target.kind() {
                        break (unit, NONE);
                    }
                    let step = scopes.module_step(target).expect("a module of a unit");
                    assert!(step.unit != NONE, "no module of this unit has it");
                    break (step.unit, step.item);
                }
            }
        };
        let slot = &scopes.units[unit as usize];
        let places = self.places(unit, slot);
        while module != NONE {
            #[cfg(test)]
            super::steps::tick();
            let place = places.modules[module as usize];
            names.push((module_name(unit, module), place.position));
            module = places.owners[place.signature as usize];
        }
        names.push((scopes.names.text(slot.name), NOPOS));
    }
}

/// A component of a path and its place in its module (`Pdot`'s), [`NOPOS`] when it has
/// none or it is not known.
pub(super) type Component<'s> = (&'s str, i32);

/// The last component of a declaration's own path. O(1).
pub(super) fn declared_name(segment: &Segment, path: u32) -> &str {
    let pools = &segment.signature;
    segment.text(match pools.paths[path as usize] {
        PathRow::Ident(ident) => pools.identifiers[ident as usize].name,
        PathRow::Dot { name, .. } => name,
        PathRow::Apply { .. } => unreachable!("a declaration is not an application"),
    })
}

/// `parent.M` of `modules` row `module`. O(1) plus its name.
fn module_row(out: &mut impl PathRows, segment: &Segment, module: u32, parent: u32) -> u32 {
    let path = segment.signature.modules[module as usize].path;
    out.dot(parent, declared_name(segment, path))
}

/// What a type is of: `normalize_signature` changes those of values only, not those of
/// types and exceptions (compiler/ml/typemod.ml:1732-1735), and only an implementation
/// without an interface has it called (compiler/ml/typemod.ml:1865).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Of {
    /// A value the implementation shows, its own or one of a module in it.
    Shown,
    /// Any other.
    Written,
}

/// What is read of the worker. `c` is written by path compression, and by the
/// comparison of the types one tag was given.
struct Source<'a> {
    c: &'a mut Checker,
    names: Named<'a>,
}

/// What of the worker says how a type and a module are named.
#[derive(Clone, Copy)]
pub(super) struct Named<'a> {
    pub(super) scopes: &'a Scopes,
    pub(super) foreign: &'a ForeignTypes,
    pub(super) decls: &'a Decls,
    pub(super) walk: &'a WalkState,
}

/// Where the paths go that [`Publisher::path`] makes, each a row known by its number: those
/// of a segment, or of the typed tree. Both have one rule for how a type is named.
pub(super) trait PathRows {
    /// `parent.name`.
    fn dot(&mut self, parent: u32, name: &str) -> u32;
    /// The unit `name`.
    fn unit(&mut self, name: &str) -> u32;
    fn predefined(&mut self, type_index: u32) -> u32;
    /// The identifier of the module or the exception `binder` of the unit, which has no
    /// row yet.
    fn own_item(&mut self, name: &str, binder: u32) -> u32;
    /// The same of a type.
    fn own_type(&mut self, name: &str, binder: u32) -> u32;
}

impl PathRows for Out<'_> {
    /// O(1) plus its name.
    fn dot(&mut self, parent: u32, name: &str) -> u32 {
        let name = self.w.string(name);
        let position = NOPOS;
        push(
            &mut self.w.rows.paths,
            PathRow::Dot {
                parent,
                name,
                position,
            },
        )
    }

    fn unit(&mut self, name: &str) -> u32 {
        let ident = self.persistent(name, NONE);
        push(&mut self.w.rows.paths, PathRow::Ident(ident))
    }

    fn predefined(&mut self, type_index: u32) -> u32 {
        let name = PREDEFINED[type_index as usize].name;
        let ident = self.ident(name, type_index as i32 + 1, NONE);
        push(&mut self.w.rows.paths, PathRow::Ident(ident))
    }

    /// Of a hidden module, or an exception: the row names no item.
    fn own_item(&mut self, name: &str, binder: u32) -> u32 {
        let ident = self.binder(name, binder, NONE);
        push(&mut self.w.rows.paths, PathRow::Ident(ident))
    }

    fn own_type(&mut self, name: &str, _: u32) -> u32 {
        unreachable!("{name} is declared before it is named")
    }
}

/// What is written.
struct Out<'a> {
    graph: Graph,
    w: Writer,
    arena: &'a ParseArena,
    keep_locations: bool,
    /// [`stamp_of`] binder 0, if the unit had it.
    first_stamp: i32,
    /// The `signatures` row that is being written.
    table: u32,
}

impl Out<'_> {
    /// The string of a name of the worker, `NONE` for `NONE`. One probe.
    fn name(&mut self, scopes: &Scopes, name: u32) -> u32 {
        match name {
            NONE => NONE,
            name => self.w.string(scopes.names.text(Name(name))),
        }
    }

    fn ident(&mut self, name: &str, stamp: i32, scope: u32) -> u32 {
        self.ident_row(name, stamp, IdentFlags::NONE, scope)
    }

    fn persistent(&mut self, name: &str, scope: u32) -> u32 {
        self.ident_row(name, 0, IdentFlags::GLOBAL, scope)
    }

    fn ident_row(&mut self, name: &str, stamp: i32, flags: IdentFlags, scope: u32) -> u32 {
        let row = IdentRow {
            name: self.w.string(name),
            stamp,
            flags: u32::from(flags.bits()),
            scope,
        };
        push(&mut self.w.rows.identifiers, row)
    }

    /// `type_inlined_types` of a group whose rows of `type_details` start at `first`, and
    /// of the `t#row` before them, which are copies of nothing written: every
    /// declaration of the group has the records written inside another
    /// (compiler/ml/typedecl.ml:1558-1571), with the labels of their own rows. One
    /// comparison a declaration; when there are any 1 step a declaration. (R6e)
    fn list_inline_types(&mut self, declarations: &[TypeDeclaration], first: usize) {
        let written = |tree: &TypeDeclaration| {
            tree.ptype_origin == TypeDeclarationOrigin::Inline_record_definition
        };
        if !declarations.iter().any(written) {
            return;
        }
        let start = self.w.rows.inlined_records.len();
        for (at, tree) in declarations.iter().enumerate() {
            #[cfg(test)]
            super::steps::tick();
            let row = self.w.rows.type_declarations[first + at];
            if !written(tree) || row.kind != DeclarationKind::Record {
                continue;
            }
            let labels = match row.member_len {
                0 => Range::default(),
                len => Range {
                    start: self.w.rows.members[row.members as usize].args,
                    len,
                },
            };
            let name = self.w.string(self.arena.get_string(tree.ptype_name.txt));
            let row = InlinedRecordRow { name, labels };
            self.w.rows.inlined_records.push(row);
        }
        let records = tail(self.w.rows.inlined_records.len(), start as u32);
        for details in &mut self.w.rows.type_details[first..first + declarations.len()] {
            details.inlined_records = records;
        }
    }

    /// The row of a label: its name and the number of its binder, the name at run time,
    /// the root of its type and its `MemberRow::flags`. O(1) plus its attributes.
    fn label(
        &mut self,
        (name, binder): (&str, u32),
        runtime_name: Option<&str>,
        ty: u32,
        flags: u32,
        written: WrittenLabel<'_>,
    ) -> LabelRow {
        let (attributes, loc) = match written {
            WrittenLabel::Here(attributes, loc) => (self.attributes(attributes), self.loc(loc)),
            WrittenLabel::Published(segment, row) => (
                self.published_attributes(segment, row.attributes),
                self.published_loc(segment, row.loc),
            ),
        };
        LabelRow {
            ident: self.binder(name, binder, NONE),
            runtime_name: self.w.opt_string(runtime_name),
            ty,
            attributes,
            loc,
            mutable: flags & MEMBER_MUTABLE != 0,
            optional: flags & MEMBER_OPTIONAL != 0,
        }
    }

    /// The identifier of a binder ([`stamp_of`]): no other of the segment is the
    /// same. O(1).
    fn binder(&mut self, name: &str, binder: u32, scope: u32) -> u32 {
        self.ident(name, self.first_stamp + binder as i32, scope)
    }

    /// The row of a location of the unit's own source, or of `Location.none`
    /// when the unit keeps none ([`Unit::keep_locations`]). O(1).
    fn loc(&mut self, loc: u32) -> u32 {
        if !self.keep_locations {
            return self.no_loc();
        }
        let location = self.arena.to_location(LocIdx(loc));
        let arena = self.arena;
        let mut position = |position: crate::location::Position| PositionRow {
            filename: self.w.string(arena.get_string(position.file_name)),
            line: position.line,
            beginning_of_line: position.bol,
            offset: position.cnum,
        };
        let row = LocationRow {
            start: position(location.loc_start),
            end: position(location.loc_end),
            origin: location.origin.raw(),
            ghost: location.loc_ghost,
        };
        push(&mut self.w.rows.locations, row)
    }

    /// The row of `Location.none`. O(1).
    fn no_loc(&mut self) -> u32 {
        let none = PositionRow {
            filename: NONE,
            line: 0,
            beginning_of_line: 0,
            offset: 0,
        };
        let row = LocationRow {
            start: none,
            end: none,
            origin: 0,
            ghost: true,
        };
        push(&mut self.w.rows.locations, row)
    }

    /// The location `loc` of another unit, as [`Out::loc`]. O(1).
    fn published_loc(&mut self, segment: &Segment, loc: u32) -> u32 {
        match self.keep_locations {
            true => self.w.copied_location(segment, loc),
            false => self.loc(NONE),
        }
    }

    /// The attributes `range` of another unit. 1 step an attribute, and its payload.
    fn published_attributes(&mut self, segment: &Segment, range: Range) -> Range {
        let range = range.start as usize..(range.start + range.len) as usize;
        let start = self.w.rows.attributes.len() as u32;
        for row in &segment.signature.attributes[range] {
            #[cfg(test)]
            super::steps::tick();
            let row = AttributeRow {
                name: self.w.string(segment.text(row.name)),
                payload: self.published_payload(segment, row.payload),
                name_loc: self.published_loc(segment, row.name_loc),
                loc: self.published_loc(segment, row.loc),
            };
            self.w.rows.attributes.push(row);
        }
        tail(self.w.rows.attributes.len(), start)
    }

    /// The payload `row` of another unit. O(its size).
    fn published_payload(&mut self, segment: &Segment, row: u32) -> u32 {
        // The one location a payload can have.
        let invalid = match segment.invalid_text(row) {
            NONE => NONE,
            loc => self.published_loc(segment, loc),
        };
        self.w.copied_payload(segment, row, invalid)
    }

    /// 1 step an attribute, and its payload.
    fn attributes(&mut self, attributes: &[Attribute]) -> Range {
        let start = self.w.rows.attributes.len() as u32;
        for attribute in attributes {
            #[cfg(test)]
            super::steps::tick();
            let (name, _) = attribute;
            // The one location a payload can have, found while it is read.
            let invalid = std::cell::Cell::new(NONE);
            let payload = crate::attribute_payload::read(self.arena, attribute, |loc| {
                invalid.set(loc.0);
            });
            let invalid = match invalid.get() {
                NONE => NONE,
                loc => self.loc(loc),
            };
            let row = AttributeRow {
                name: self.w.string(self.arena.get_string(name.txt)),
                payload: self.w.attribute_payload(&payload, invalid),
                name_loc: self.loc(name.loc.0),
                loc: self.loc(name.loc.0),
            };
            self.w.rows.attributes.push(row);
        }
        tail(self.w.rows.attributes.len(), start)
    }
}

/// The unit in `worker`, checked to its end, as a segment. `deprecated` is the
/// text of its `@@deprecated`. Every item of the unit is published in its
/// order; a declaration is one template, with a root for each parameter, its
/// manifest, and each type of each member.
///
/// Cost: 1 step a node and a slot of the types declared, a member, an
/// attribute and an item; [`Publisher::start`]; `publish` of that graph;
/// `Places::new` once a worker and unit named. Nothing depends on the size of
/// another unit after that.
pub(super) fn publish_unit(
    worker: &mut Worker,
    unit: &Unit<'_>,
    deprecated: Option<&str>,
) -> Segment {
    let Worker {
        c,
        scopes,
        decls,
        st,
        w,
        publisher,
        ..
    } = worker;
    publisher.start(
        c.g.nodes.len(),
        c.types.rows.len(),
        st.foreign.instances.modules.len(),
    );
    publisher.arrange(scopes, w);
    let mut source = Source {
        c,
        names: Named {
            scopes,
            foreign: &st.foreign,
            decls,
            walk: w,
        },
    };
    let mut out = Out {
        graph: Graph::default(),
        w: Writer::default(),
        arena: unit.arena,
        keep_locations: unit.keep_locations,
        first_stamp: stamp_of(scopes, scopes.frozen.binders) - scopes.frozen.binders as i32,
        table: 0,
    };
    let name = out.w.string(unit.name);
    let ident = out.persistent(unit.name, UNIT_SCOPE);
    let row = UnitRow {
        name,
        deprecated: match deprecated {
            Some(text) => out.w.string(text),
            None => NONE,
        },
        signature: 0,
        path: push(&mut out.w.rows.paths, PathRow::Ident(ident)),
    };
    publisher.signed[0].rooted = row.path;
    let slots = publisher.signed.iter().filter(|signed| signed.slot != NONE);
    let slots = slots.count();
    out.w.rows.signatures.resize(slots, Range::default());
    for at in 0..publisher.signed.len() as u32 {
        if publisher.signed[at as usize].slot != NONE {
            write_signature(publisher, &mut source, &mut out, w, unit, at);
        }
    }
    publisher.make_generic(&mut out.graph);
    let segment = out.w.finish(out.graph, row, NO_DIGEST);
    #[cfg(debug_assertions)]
    assert_one_binder(&segment);
    segment
}

/// Each identifier a segment binds has a stamp of its own: a reader of the segment finds the
/// binder of a path by its stamp. `module type of` is the form that copies a signature with
/// its identifiers (compiler/ml/typemod.ml:1739-1764); the unit scan declines it. Who builds
/// it numbers the copy anew, or gives each path the binder nearest to it, as
/// `bridge::from_old` does: without it `A.t` and `W.t` of `module A: module type of W` are
/// one type to another unit. O(items · log items), in a debug build only.
#[cfg(debug_assertions)]
fn assert_one_binder(segment: &Segment) {
    let pools = &segment.signature;
    let mut stamps: Vec<i32> = (pools.ordered_items.iter())
        .filter(|item| item.ident != NONE)
        .map(|item| pools.identifiers[item.ident as usize].stamp)
        .collect();
    stamps.sort_unstable();
    let twice = stamps.windows(2).find(|pair| pair[0] == pair[1]);
    assert!(twice.is_none(), "one stamp has two binders: {twice:?}");
}

/// The items of the structure in row `at` of `Publisher::signed`, in their order: one run
/// of `ordered_items`, since a module's own come later. Those around it are written.
fn write_signature(
    publisher: &mut Publisher,
    source: &mut Source<'_>,
    out: &mut Out<'_>,
    w: &WalkState,
    unit: &Unit<'_>,
    at: u32,
) {
    publisher.enter_signature(at);
    let signed = publisher.signed[at as usize];
    out.table = signed.slot;
    if signed.inside != NONE && !w.fixed_rows.is_empty() {
        let key = Key(source.names.scopes.binders.key[signed.module as usize]);
        let parent = publisher.signed[signed.inside as usize].rooted;
        if parent != NONE && key.namespace() == Namespace::Module as u32 {
            let rooted = out.dot(parent, source.names.scopes.names.text(key.name()));
            publisher.signed[at as usize].rooted = rooted;
        }
    }
    let rooted = publisher.signed[at as usize].rooted;
    let decls = source.names.decls;
    let rows = w.bound(signed.ended);
    let items = unit.items.inside(unit.arena, signed.node);
    let mut modules = rows.modules.iter();
    let first_ordered = out.w.rows.ordered_items.len() as u32;
    let mut filled = 0;
    let mut next_group = publisher
        .grouped
        .partition_point(|&(node, _)| node < signed.node);
    let mut next_value = 0;
    let mut extensions = rows.extensions.iter();
    // The exports of the items before this one.
    let mut bound = rows.first_export;
    let mut arities = rows.arities.iter().copied();
    let mut deprecated = rows.deprecated.iter().peekable();
    let values = match unit.items {
        Items::Implementation(_) if !unit.has_interface => Of::Shown,
        _ => Of::Written,
    };
    for at in 0..items.len() {
        #[cfg(test)]
        super::steps::tick();
        let (recursive, declarations) = match items.item(unit.arena, at) {
            Item::Types(recursive, declarations) => (recursive, declarations),
            Item::Nothing | Item::Warnings(_) | Item::Evaluated(..) | Item::Open(_) => continue,
            item @ (Item::Module(_) | Item::ModuleOf(_) | Item::ModuleType(_)) => {
                let form = item.module(unit.arena).expect("a module");
                let &Binder(binder) = modules.next().expect("a binder a module");
                let binders = &source.names.scopes.binders;
                if binders.used[binder as usize] & HIDDEN != 0 {
                    continue;
                }
                let name = source
                    .names
                    .scopes
                    .names
                    .text(Key(binders.key[binder as usize]).name());
                let order = out.w.rows.ordered_items.len() as u32;
                let ident = out.binder(name, binder, order);
                let path = push(&mut out.w.rows.paths, PathRow::Ident(ident));
                let own = publisher.own_module(binder);
                publisher.modules[own].ident = path;
                let module_type = match form.built {
                    Built::Structure(node) => {
                        let at = publisher.nodes.partition_point(|&(known, _)| known < node);
                        let (known, own) = publisher.nodes[at];
                        debug_assert_eq!(known, node);
                        Some(ModuleTypeRow::Signature(
                            publisher.signed[own as usize].slot,
                        ))
                    }
                    Built::Path(_) if form.is_type => {
                        Some(ModuleTypeRow::Ident(publisher.type_name_path(
                            source.names,
                            out,
                            &source.names.foreign.alias_names,
                            binder,
                        )))
                    }
                    Built::Path(_) => Some(ModuleTypeRow::Alias {
                        path: publisher.alias_path(
                            source.names,
                            out,
                            &source.names.foreign.alias_names,
                            binder,
                        ),
                        present: false,
                    }),
                    Built::Abstract => None,
                };
                // Its place, as today's checker writes it in the module around it
                // (`md_path`): the fingerprint has it.
                let place = match signed.module {
                    NONE => path,
                    around => out.dot(publisher.modules[publisher.own_module(around)].place, name),
                };
                publisher.modules[own].place = place;
                let row = ModuleRow {
                    module_type: module_type
                        .map_or(NONE, |row| push(&mut out.w.rows.module_types, row)),
                    attributes: out.attributes(form.attributes),
                    loc: out.loc(form.loc),
                    // A signature is published without it.
                    path: match items {
                        Items::Implementation(_) => place,
                        Items::Interface(_) => path,
                    },
                };
                let declaration = push(&mut out.w.rows.modules, row);
                out.w.rows.ordered_items.push(SignatureItemRow {
                    ident,
                    declaration,
                    kind: match form.is_type {
                        true => SignatureKind::ModuleType,
                        false => SignatureKind::Module,
                    },
                    status: match form.is_type {
                        true => ItemStatus::Ordinary,
                        false => ItemStatus::Recursive(RecStatus::Not),
                    },
                });
                let kind = match form.is_type {
                    true => ExportKind::ModuleType,
                    false => ExportKind::Module,
                };
                out.w.export(out.table, name, kind, declaration, order);
                continue;
            }
            item @ (Item::Values(..) | Item::Declared(..) | Item::Derived(_)) => {
                let end = rows.item_ends[next_value];
                next_value += 1;
                for place in bound..end {
                    let binder = rows.exports[place as usize];
                    while deprecated.next_if(|run| run.end <= place).is_some() {}
                    let binders = &source.names.scopes.binders;
                    let at = binder.0 as usize;
                    let external = binders.kind[at] == BinderKind::External;
                    let arity = external.then(|| arities.next().expect("a row an external"));
                    // Of the values of one name the last (`simplify_signature`,
                    // compiler/ml/typemod.ml:684-697), in an interface too.
                    if !is_member(source.names.scopes, signed.table, binder) {
                        continue;
                    }
                    let first = out.w.root_count();
                    let ty = w.schemes[binders.payload[at] as usize].ty;
                    let ty = publisher.node(&mut source.c.g, &mut out.graph, ty);
                    let ty = out.w.root(ty);
                    publisher.fill(&mut filled, values, source, out);
                    out.w.close_scheme(first);
                    let let_attributes = match (&item, deprecated.peek()) {
                        (Item::Values(_, bindings), Some(run)) if run.start <= place => {
                            let binding = &bindings[run.binding as usize];
                            let attributes = binding.pvb_attributes.iter();
                            let named = |name| unit.arena.get_string(name) == "deprecated";
                            attributes
                                .filter(|(name, _)| named(name.txt))
                                .cloned()
                                .collect()
                        }
                        _ => Vec::new(),
                    };
                    let value = Value {
                        let_attributes: &let_attributes,
                        name: source.names.scopes.names.text(Key(binders.key[at]).name()),
                        binder: binder.0,
                        loc: binders.loc[at],
                        ty,
                        tree: match item {
                            Item::Declared(tree, _) => Some(tree),
                            _ => None,
                        },
                        arity,
                    };
                    value.write(out);
                }
                bound = end;
                continue;
            }
            Item::Exception(tree) => {
                let &binder = extensions.next().expect("a binder an exception");
                let member = source.names.scopes.binders.payload[binder.0 as usize];
                let first = out.w.root_count();
                let (types, fields) = decls.declared_types(&source.c.g, member);
                for &ty in &decls.types[types] {
                    let ty = publisher.node(&mut source.c.g, &mut out.graph, ty);
                    out.w.root(ty);
                }
                publisher.fill(&mut filled, Of::Written, source, out);
                out.w.close_scheme(first);
                let arguments = if fields {
                    let (g, scopes) = (&source.c.g, source.names.scopes);
                    inline_labels(out, g, decls, scopes, &w.groups, unit, &[], member, first)
                } else {
                    ConstructorArgumentsRow::Tuple(tail(out.w.root_count() as usize, first))
                };
                let member = decls.members[member as usize];
                let path = publisher.path(source.names, out, EXN);
                let order = out.w.rows.ordered_items.len() as u32;
                let name = source.names.scopes.names.text(member.name);
                let ident = out.binder(name, binder.0, order);
                write_exception(out, tree, name, ident, path, arguments);
                continue;
            }
            Item::Declined(reason) => unreachable!("{reason:?} declined the unit"),
        };
        let group = w.groups[publisher.grouped[next_group].1 as usize];
        debug_assert_eq!(group.structure, signed.node);
        next_group += 1;
        // Every type of the group has its path before one is read: they name
        // each other.
        let first_item = out.w.rows.ordered_items.len() as u32;
        // The `t#row` of its fixed types come before a group
        // (`Decls::enter_row_types`), which `Decls::rows` tells by their flag.
        let row_types = decls.rows[..group.first as usize].iter().rev();
        let row_types = row_types.take_while(|row| row.flags & ROW_OF != 0).count() as u32;
        let group_first = group.first - row_types;
        let first_ident = out.w.rows.identifiers.len() as u32;
        for at in 0..row_types + declarations.len() as u32 {
            let type_index = group_first + at;
            let decl = decls.rows[type_index as usize];
            let text = source.names.scopes.names.text(decl.name);
            let binder = decls.uses.binders[type_index as usize][0];
            let ident = out.binder(text, binder, first_item + at);
            // `t#row` is named through the unit, as every reader sees it: only then
            // is a row that ends in it `t` (`is_constr_row ~allow_ident:false`,
            // compiler/ml/btype.ml:218-223).
            let path = if at < row_types && rooted != NONE {
                PathRow::Dot {
                    parent: rooted,
                    name: out.w.string(text),
                    position: NOPOS,
                }
            } else {
                PathRow::Ident(ident)
            };
            let path = push(&mut out.w.rows.paths, path);
            if at < row_types {
                publisher.row_types.push((path, ident));
            }
            publisher.idents[type_index as usize] = path;
        }
        let first_declaration = out.w.rows.type_details.len();
        for at in 0..row_types as usize + declarations.len() {
            #[cfg(test)]
            super::steps::tick();
            let type_index = group_first + at as u32;
            let decl = decls.rows[type_index as usize];
            let row_type = decl.flags & ROW_OF != 0;
            // `t#row` has the parameters, the attributes and the place of `t`
            // (compiler/ml/typedecl.ml:1490-1500).
            let owner = if row_type { decl.members } else { type_index };
            let tree = &declarations[(owner - group.first) as usize];
            let ident = first_ident + at as u32;
            // A declaration is under its own identifier: only the types that name `t#row`
            // lead through the unit.
            let path = match row_type {
                true => push(&mut out.w.rows.paths, PathRow::Ident(ident)),
                false => publisher.idents[type_index as usize],
            };
            let order = first_item + at as u32;
            let roots = out.w.root_count();
            let mut root = |g: &mut Graph, out: &mut Out<'_>, ty: Ty| {
                let ty = publisher.node(g, &mut out.graph, ty);
                out.w.root(ty)
            };
            let params = decls.rows[owner as usize].params as usize;
            for &param in &decls.params[params..][..usize::from(decl.arity)] {
                if row_type {
                    // Its own variable: each declaration is a template.
                    let param = source.c.g.repr(param);
                    let param = source.c.g.nodes[param.0 as usize];
                    let a = match param.tag() {
                        VAR => out.name(source.names.scopes, param.a),
                        _ => NONE,
                    };
                    let var = out.graph.push(Node {
                        head: VAR,
                        level: GENERIC,
                        a,
                        b: 0,
                    });
                    out.w.root(var);
                } else {
                    root(&mut source.c.g, out, param);
                }
            }
            let manifest = match decl.manifest {
                Ty(NONE) => NONE,
                manifest => root(&mut source.c.g, out, manifest),
            };
            let types = &source.c.types;
            let variances = types.variances[type_index as usize] as usize;
            // Copied: the roots of the members are nodes of the same checker.
            let variances = types.occurs[variances..variances + usize::from(decl.arity)].to_vec();
            let declaration = Declaration {
                decl,
                tree,
                order,
                path,
                first_member: decls.uses.binders[type_index as usize][1],
                parameters: Range {
                    start: roots,
                    len: u32::from(decl.arity),
                },
                manifest,
                shape: decls.shape(type_index),
                represented: decls.representation(type_index),
            };
            let members = match decl.member_len {
                0 => &[],
                len => &decls.members[decl.members as usize..][..len as usize],
            };
            let len = members.len() as u32;
            let label = |at: usize| {
                let TypeKind::Ptype_record(labels) = &tree.ptype_kind else {
                    unreachable!("the type of a label")
                };
                let origin = decls.origin(type_index, at as u32);
                let label =
                    written_label(decls, source.names.scopes, &w.groups, unit, labels, origin);
                let member = decl.members + at as u32;
                let renamed = members[at].flags & MEMBER_RENAMED != 0;
                let name =
                    renamed.then(|| source.names.scopes.names.text(decls.runtime_name(member)));
                (name, label)
            };
            let written = |at: usize| {
                let place = (type_index, at as u32);
                written_constructor(decls, source.names.scopes, &w.groups, unit, tree, place)
            };
            let row = declaration.write(out, &variances, len, label, written, |out, at| {
                let member = members[at];
                let first = out.w.root_count();
                let (types, fields) = decls.declared_types(&source.c.g, decl.members + at as u32);
                for &ty in &decls.types[types] {
                    root(&mut source.c.g, out, ty);
                }
                let types = tail(out.w.root_count() as usize, first);
                let result = match member.stated() {
                    Some(at) => root(&mut source.c.g, out, decls.types[at]),
                    None => NONE,
                };
                let arguments = match (&tree.ptype_kind, fields) {
                    (TypeKind::Ptype_variant(constructors), true) => {
                        // The labels of one a spread gives have an origin each.
                        let labels = match decls.origin(type_index, at as u32) {
                            LabelOrigin::Written(at) => fields_of(&constructors[at as usize]),
                            _ => &[],
                        };
                        let member = decl.members + at as u32;
                        let (g, scopes) = (&source.c.g, source.names.scopes);
                        let groups = &w.groups;
                        inline_labels(out, g, decls, scopes, groups, unit, labels, member, first)
                    }
                    _ => ConstructorArgumentsRow::Tuple(types),
                };
                let text = source.names.scopes.names.text(member.name);
                (text, arguments, result, member.flags)
            });
            publisher.fill(&mut filled, Of::Written, source, out);
            out.w.close_scheme(roots);
            // `map_rec_type_with_row_types` (compiler/ml/typemod.ml:478-484).
            let status = match (recursive, at.wrapping_sub(row_types as usize)) {
                _ if row_type => RecStatus::Not,
                (true, 0) => RecStatus::First,
                (false, 0) => RecStatus::Not,
                _ => RecStatus::Next,
            };
            out.w.rows.ordered_items.push(SignatureItemRow {
                ident,
                declaration: row,
                kind: SignatureKind::Type,
                status: ItemStatus::Recursive(status),
            });
            let text = source.names.scopes.names.text(decl.name);
            out.w.export(out.table, text, ExportKind::Type, row, order);
        }
        out.list_inline_types(declarations, first_declaration + row_types as usize);
    }
    out.w.rows.signatures[signed.slot as usize] =
        tail(out.w.rows.ordered_items.len(), first_ordered);
}

/// Of the values of one name in a structure the last is a member; `table` is `None` for the
/// unit, whose scope is open. 1 step, or one binary search.
pub(super) fn is_member(scopes: &Scopes, table: Option<TableId>, binder: Binder) -> bool {
    let Some(table) = table else {
        return exported(scopes, binder).is_some();
    };
    let key = Key(scopes.binders.key[binder.0 as usize]);
    let row = scopes.search(table, key);
    row.is_some_and(|row| scopes.member(table, row).target == binder.0)
}

/// The rows and the export of an exception whose types are the roots from `first`
/// on, `ident` being its own and `path` that of `exn`. O(1) plus its name and attributes. (R5b-6)
fn write_exception(
    out: &mut Out<'_>,
    tree: &ExtensionConstructor,
    name: &str,
    ident: u32,
    path: u32,
    arguments: ConstructorArgumentsRow,
) {
    let order = out.w.rows.ordered_items.len() as u32;
    let row = ExtensionRow {
        path,
        parameters: Range::default(),
        arguments: push(&mut out.w.rows.constructor_arguments, arguments),
        result: NONE,
        attributes: out.attributes(&tree.pext_attributes),
        loc: out.loc(tree.pext_loc.0),
        private: false,
        exception: true,
    };
    let declaration = push(&mut out.w.rows.extensions, row);
    out.w.rows.ordered_items.push(SignatureItemRow {
        ident,
        declaration,
        kind: SignatureKind::Extension,
        status: ItemStatus::Extension(ExtensionStatus::Exception),
    });
    let payload = declaration | EXTENSION_PAYLOAD;
    out.w
        .export(out.table, name, ExportKind::Constructor, payload, order);
}

/// A value being written. Passed by reference, once a value.
struct Value<'a> {
    name: &'a str,
    binder: u32,
    loc: u32,
    /// The root of its type.
    ty: u32,
    /// The `@deprecated` of the `let` it is a variable of, which only other units
    /// see (compiler/ml/typemod.ml:1444-1469): no other attribute of a `let` is
    /// its variables'.
    let_attributes: &'a [Attribute],
    /// Its declaration; `None` for the variable of a `let`.
    tree: Option<&'a ValueDescription>,
    /// Of an external: its row of `WalkState::arities`.
    arity: Option<u32>,
}

impl Value<'_> {
    /// Its rows and its export. O(1) plus its name, its attributes and the
    /// description of an external. An external without an arity is exported as a
    /// value (`declared_value`).
    fn write(&self, out: &mut Out<'_>) {
        let order = out.w.rows.ordered_items.len() as u32;
        let ident = out.binder(self.name, self.binder, order);
        let primitive = match (
            self.tree.and_then(|tree| tree.pval_prim.as_ref()),
            self.arity,
        ) {
            (Some(primitive), Some(arity)) => {
                let (name, kind) = match primitive {
                    PrimitiveRepr::PrimName(name) => {
                        (out.arena.get_string(*name), PrimitiveKindRow::Intrinsic)
                    }
                    PrimitiveRepr::PrimFfi { name, spec, .. } => {
                        (&**name, PrimitiveKindRow::External(out.w.ffi(spec)))
                    }
                    PrimitiveRepr::PrimInlineConst(constant) => (
                        "",
                        PrimitiveKindRow::Inline(out.w.inline_constant(constant)),
                    ),
                    PrimitiveRepr::PrimRefused { .. } => {
                        unreachable!("a refused external refuses the unit")
                    }
                };
                let row = PrimitiveRow {
                    name: out.w.string(name),
                    arity: (arity >> 1) as i32,
                    kind,
                    native_float: false,
                    from_constructor: arity & 1 != 0,
                };
                push(&mut out.w.rows.primitives, row)
            }
            (_, None) => NONE,
            (None, Some(_)) => unreachable!("only an external has an arity"),
        };
        // The component annotation the parser took out goes back
        // (`Ast_helper.Val.description_attributes`).
        let attributes = match self.tree {
            None => out.attributes(self.let_attributes),
            Some(tree) if tree.pval_jsx_component.is_none() => {
                out.attributes(&tree.pval_attributes)
            }
            Some(tree) => {
                let all = crate::ast_jsx_component::description_attributes(out.arena, tree);
                out.attributes(&all)
            }
        };
        let row = segment::ValueRow {
            ty: self.ty,
            primitive,
            attributes,
            loc: out.loc(self.loc),
            path: push(&mut out.w.rows.paths, PathRow::Ident(ident)),
        };
        let declaration = push(&mut out.w.rows.values, row);
        out.w.rows.ordered_items.push(SignatureItemRow {
            ident,
            declaration,
            kind: SignatureKind::Value,
            status: ItemStatus::Ordinary,
        });
        out.w
            .export(out.table, self.name, ExportKind::Value, declaration, order);
    }
}

/// Where a constructor is written, one a spread gives in the declaration of another
/// type.
pub(super) enum WrittenConstructor<'a> {
    Here(&'a TypeDeclaration, &'a ConstructorDeclaration),
    Published(&'a Segment, ConstructorRow),
    /// `Unknown`, the only one of a predefined type that can be spread
    /// (compiler/ml/predef.ml:345-364).
    Predefined,
}

/// Where the constructor at `position` of the variant `type_index` is written, `tree`
/// being the declaration of that. A binary search in a unit with a spread, and one more
/// for one that a spread gives. (R6e)
pub(super) fn written_constructor<'a>(
    decls: &Decls,
    scopes: &'a Scopes,
    groups: &[Group],
    unit: &Unit<'a>,
    tree: &'a TypeDeclaration,
    (type_index, position): (u32, u32),
) -> WrittenConstructor<'a> {
    let here = |tree: &'a TypeDeclaration, at: u32| {
        let TypeKind::Ptype_variant(constructors) = &tree.ptype_kind else {
            unreachable!("the type of a constructor")
        };
        WrittenConstructor::Here(tree, &constructors[at as usize])
    };
    match decls.origin(type_index, position) {
        LabelOrigin::Written(at) => here(tree, at),
        LabelOrigin::Own(owner, _) if (owner as usize) < PREDEFINED.len() => {
            WrittenConstructor::Predefined
        }
        LabelOrigin::Own(owner, at) => here(declaration_of(groups, unit, owner), at),
        LabelOrigin::Published(at, row) => {
            let segment = &*scopes.units[at as usize].segment;
            let row = segment.signature.constructors[row as usize];
            WrittenConstructor::Published(segment, row)
        }
        LabelOrigin::Kept(_) | LabelOrigin::Inline(..) => unreachable!("of a label"),
    }
}

/// The fields of the inline record of a constructor written here. O(1).
fn fields_of(constructor: &ConstructorDeclaration) -> &[LabelDeclaration] {
    match &constructor.pcd_args {
        ConstructorArguments::Pcstr_record(labels) => labels,
        ConstructorArguments::Pcstr_tuple(_) => unreachable!("the fields of a record"),
    }
}

/// Where a label is written, a spread one in another record.
enum WrittenLabel<'a> {
    Here(&'a [Attribute], u32),
    Published(&'a Segment, LabelRow),
}

/// The declaration of the type `type_index` of the unit, whose group is in
/// `groups`. A binary search.
pub(super) fn declaration_of<'a>(
    groups: &[Group],
    unit: &Unit<'a>,
    type_index: u32,
) -> &'a TypeDeclaration {
    // The last group that starts at or before the type.
    let group = groups[groups.partition_point(|group| group.first <= type_index) - 1];
    let items = unit.items.inside(unit.arena, group.structure);
    let (_, declarations) = items.group(group.item).expect("a group's item");
    &declarations[(type_index - group.first) as usize]
}

/// Where a label is that is written in `labels`, or its origin. O(1), and for one of a
/// spread of the unit [`declaration_of`].
fn written_label<'a>(
    decls: &'a Decls,
    scopes: &'a Scopes,
    groups: &[Group],
    unit: &Unit<'a>,
    labels: &'a [LabelDeclaration],
    origin: LabelOrigin,
) -> WrittenLabel<'a> {
    let here =
        |label: &'a LabelDeclaration| WrittenLabel::Here(&label.pld_attributes, label.pld_loc.0);
    match origin {
        LabelOrigin::Written(at) => here(&labels[at as usize]),
        LabelOrigin::Own(owner, at) => {
            let TypeKind::Ptype_record(labels) = &declaration_of(groups, unit, owner).ptype_kind
            else {
                unreachable!("the type of a label")
            };
            here(&labels[at as usize])
        }
        LabelOrigin::Inline(..) => unreachable!("only a variant spreads an inline record"),
        LabelOrigin::Kept(at) => {
            let (attributes, loc) = &decls.kept_labels[at as usize];
            WrittenLabel::Here(attributes, *loc)
        }
        LabelOrigin::Published(at, label) => {
            let segment = &*scopes.units[at as usize].segment;
            let row = segment.signature.labels[label as usize];
            WrittenLabel::Published(segment, row)
        }
    }
}

/// The rows of the labels of the inline record of `member`, whose types are the roots
/// from `first` on. An identifier of a label is of no binder: its number follows theirs.
/// 1 step a label, plus the attributes. (R6e)
#[allow(clippy::too_many_arguments)]
fn inline_labels<'a>(
    out: &mut Out<'_>,
    g: &Graph,
    decls: &'a Decls,
    scopes: &'a Scopes,
    groups: &[Group],
    unit: &Unit<'a>,
    labels: &'a [LabelDeclaration],
    member: u32,
    first: u32,
) -> ConstructorArgumentsRow {
    let record = decls.rows[decls.inline_type(g, member) as usize];
    let rows = out.w.rows.labels.len() as u32;
    for at in 0..record.member_len {
        #[cfg(test)]
        super::steps::tick();
        let label = record.members + at;
        let row = decls.members[label as usize];
        let written = match decls.origin(decls.inline_type(g, member), at) {
            // Of a constructor of the unit that a spread gives.
            LabelOrigin::Inline(from, at) => {
                let place = decls.place_of(g, from);
                let tree = declaration_of(groups, unit, place.0);
                match written_constructor(decls, scopes, groups, unit, tree, place) {
                    WrittenConstructor::Here(_, constructor) => {
                        let label = &fields_of(constructor)[at as usize];
                        WrittenLabel::Here(&label.pld_attributes, label.pld_loc.0)
                    }
                    WrittenConstructor::Published(..) => unreachable!("its labels are published"),
                    WrittenConstructor::Predefined => unreachable!("it has no labels"),
                }
            }
            origin => written_label(decls, scopes, groups, unit, labels, origin),
        };
        let renamed = row.flags & MEMBER_RENAMED != 0;
        let number = scopes.binders.len() + label;
        let row = out.label(
            (scopes.names.text(row.name), number),
            renamed.then(|| scopes.names.text(decls.runtime_name(label))),
            first + at,
            row.flags,
            written,
        );
        push(&mut out.w.rows.labels, row);
    }
    ConstructorArgumentsRow::Record(tail(out.w.rows.labels.len(), rows))
}

/// A declaration being written. Passed by reference, once a declaration.
struct Declaration<'a> {
    decl: DeclRow,
    tree: &'a TypeDeclaration,
    order: u32,
    /// The binder of its first member, which the others follow.
    first_member: u32,
    path: u32,
    parameters: Range,
    manifest: u32,
    shape: &'a ValueShape,
    /// What a record or a variant says of its values.
    represented: Option<&'a Represented>,
}

impl Declaration<'_> {
    /// Whether it is a record with `@unboxed` whose spreads made it an object: its
    /// representation stays, though it says nothing of an abbreviation
    /// (compiler/ml/typedecl.ml:432-450). One comparison an attribute of such a record.
    fn unboxed_object(&self, out: &Out<'_>) -> bool {
        self.decl.kind == ABSTRACT
            && matches!(self.tree.ptype_kind, TypeKind::Ptype_record(_))
            && (self.tree.ptype_attributes.iter())
                .any(|(name, _)| out.arena.get_string(name.txt) == "unboxed")
    }

    /// Its rows and the exports of its members; `member` gives a member's
    /// name, its arguments, the root of the result it states, and its flags,
    /// `label` the name `@as` gives a label and where the label is written, `constructor`
    /// where a constructor is. 1 step a member, plus the attributes. The row of `type_declarations`.
    fn write<'n>(
        &self,
        out: &mut Out<'_>,
        variances: &[u8],
        member_len: u32,
        label: impl Fn(usize) -> (Option<&'n str>, WrittenLabel<'n>),
        constructor: impl Fn(usize) -> WrittenConstructor<'n>,
        mut member: impl FnMut(&mut Out<'_>, usize) -> (&'n str, ConstructorArgumentsRow, u32, u32),
    ) -> u32 {
        let Declaration { decl, tree, .. } = *self;
        let variance = out.w.rows.variance.len() as u32;
        out.w.rows.variance.extend_from_slice(variances);
        let attributes = out.attributes(&tree.ptype_attributes);
        let loc = out.loc(tree.ptype_loc.0);
        let members = out.w.rows.members.len() as u32;
        let (kind, representation) = match (&tree.ptype_kind, decl.kind) {
            (TypeKind::Ptype_abstract, ABSTRACT) => (DeclarationKind::Abstract, NONE),
            // A record that is only spreads can be an object.
            (TypeKind::Ptype_record(_), ABSTRACT) => (DeclarationKind::Abstract, NONE),
            (TypeKind::Ptype_record(_), RECORD) => {
                for at in 0..member_len as usize {
                    #[cfg(test)]
                    super::steps::tick();
                    let (name, arguments, _, flags) = member(out, at);
                    let ConstructorArgumentsRow::Tuple(roots) = arguments else {
                        unreachable!("a label has one type")
                    };
                    let binder = self.first_member + at as u32;
                    let (runtime_name, label) = label(at);
                    let row = out.label((name, binder), runtime_name, roots.start, flags, label);
                    let flags = u32::from(row.mutable) | u32::from(row.optional) << 1;
                    let args = push(&mut out.w.rows.labels, row);
                    self.member(out, name, args, at, flags, ExportKind::Label);
                }
                let representation = if self.represented.is_some() {
                    RecordRepresentationRow::Unboxed(false)
                } else if decl.flags & RECORD_ARRAY != 0 {
                    RecordRepresentationRow::Array
                } else {
                    RecordRepresentationRow::Regular
                };
                (
                    DeclarationKind::Record,
                    push(&mut out.w.rows.record_representations, representation),
                )
            }
            (TypeKind::Ptype_variant(_), VARIANT) => {
                let tags = self.represented.map(|row| &row.tags);
                // The `@tag` of the declaration goes to each constructor
                // (compiler/ml/typedecl.ml:515-520).
                let arena = out.arena;
                let tags_of = |tree: &TypeDeclaration| -> Vec<Attribute> {
                    let all = tree.ptype_attributes.iter();
                    let is_tag = |(name, _): &&Attribute| arena.get_string(name.txt) == "tag";
                    all.filter(is_tag).cloned().collect()
                };
                let of_all = match self.represented {
                    Some(_) => tags_of(tree),
                    None => Vec::new(),
                };
                let stated = self.represented.and_then(|row| row.layout.as_ref());
                // `Variant_runtime.plain_layout` (compiler/ml/variant_runtime.ml)
                // follows from the names and from which have no argument.
                let first = out.w.rows.runtime_constructors.len() as u32;
                for at in 0..member_len as usize {
                    #[cfg(test)]
                    super::steps::tick();
                    let (name, arguments, result, _) = member(out, at);
                    let constant = matches!(arguments, ConstructorArgumentsRow::Tuple(roots) if roots.len == 0);
                    if stated.is_none() {
                        let text = out.w.string(name);
                        let literal = push(&mut out.w.rows.literals, LiteralRow::String(text));
                        out.w.rows.runtime_constructors.push(if constant {
                            RuntimeConstructorRow::Constant {
                                name: text,
                                literal,
                            }
                        } else {
                            RuntimeConstructorRow::Tagged {
                                name: text,
                                literal,
                                tag_name: NONE,
                            }
                        });
                    }
                    let (attributes, loc) = match constructor(at) {
                        WrittenConstructor::Here(owner, constructor) => {
                            let others;
                            let of_all = if std::ptr::eq(owner, tree) {
                                &of_all
                            } else {
                                others = tags_of(owner);
                                &others
                            };
                            let attributes = match of_all.is_empty() {
                                true => out.attributes(&constructor.pcd_attributes),
                                false => {
                                    let own = constructor.pcd_attributes.iter().cloned();
                                    let all: Vec<_> = of_all.iter().cloned().chain(own).collect();
                                    out.attributes(&all)
                                }
                            };
                            (attributes, out.loc(constructor.pcd_loc.0))
                        }
                        WrittenConstructor::Published(segment, row) => (
                            out.published_attributes(segment, row.attributes),
                            out.published_loc(segment, row.loc),
                        ),
                        WrittenConstructor::Predefined => (out.attributes(&[]), out.no_loc()),
                    };
                    let row = ConstructorRow {
                        ident: out.binder(name, self.first_member + at as u32, NONE),
                        runtime_tag: match tags.and_then(|tags| tags[at].as_ref()) {
                            Some(tag) => out.w.literal(tag),
                            None => NONE,
                        },
                        arguments: push(&mut out.w.rows.constructor_arguments, arguments),
                        result,
                        attributes,
                        loc,
                    };
                    let args = push(&mut out.w.rows.constructors, row);
                    self.member(out, name, args, at, 0, ExportKind::Constructor);
                }
                let layout = match stated {
                    Some(layout) => out.w.layout(layout),
                    None => {
                        let layout = LayoutRow {
                            constructors: tail(out.w.rows.runtime_constructors.len(), first),
                            tag_name: NONE,
                            unboxed: false,
                        };
                        push(&mut out.w.rows.layouts, layout)
                    }
                };
                (DeclarationKind::Variant, layout)
            }
            (_, kind) => unreachable!("a declaration of kind {kind} is not its syntax's"),
        };
        let hot = TypeDecl {
            kind,
            flags: if decl.flags & IMMEDIATE != 0 {
                DECL_IMMEDIATE
            } else {
                0
            } | if self.represented.is_some_and(|row| row.unboxed)
                || self.unboxed_object(out)
            {
                DECL_UNBOXED
            } else {
                0
            } | if decl.flags & PRIVATE != 0 {
                DECL_PRIVATE
            } else {
                0
            } | u8::from(self.manifest != NONE) << 4,
            arity: decl.arity,
            params: self.parameters.start,
            manifest: self.manifest,
            members,
            member_len,
            path: self.path,
            loc,
            variance,
        };
        let cold = TypeDetailsRow {
            parameter_roots: self.parameters,
            variance: Range {
                start: variance,
                len: u32::from(decl.arity),
            },
            attributes,
            inlined_records: Range::default(),
            representation,
            shape: out.w.shape(self.shape),
            newtype_level: NONE,
            scope_level: NONE,
        };
        out.w.rows.type_details.push(cold);
        push(&mut out.w.rows.type_declarations, hot)
    }

    /// The row and the export of a member. O(1) plus its name.
    fn member(
        &self,
        out: &mut Out<'_>,
        name: &str,
        args: u32,
        position: usize,
        flags: u32,
        kind: ExportKind,
    ) {
        let row = MemberDecl {
            name: out.w.string(name),
            args,
            tag_or_pos: position as u32,
            flags,
        };
        let row = push(&mut out.w.rows.members, row);
        out.w.export(out.table, name, kind, row, self.order);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<ModulePlace>(), 16);
        assert_eq!(std::mem::size_of::<ValuePlace>(), 8);
    }
}
