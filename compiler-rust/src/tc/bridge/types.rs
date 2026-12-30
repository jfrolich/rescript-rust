//! The types of a checked unit as today's lowering reads them (R5c,
//! CHECKER_REWRITE.md 10.24, decisions 167 and 168): a node of the worker's
//! graph is converted when somebody asks for a type that has it, once a unit,
//! into the context the rest of the compile runs in.

use super::super::decl::Decls;
use super::super::expand::TypeTable;
use super::super::foreign::{ForeignException, ForeignTypes, ForeignValue};
use super::super::graph::{ARROW, CONSTR, GENERIC, Graph, NONE, Node, Param, TUPLE, Ty, VAR};
use super::super::include::Includes;
use super::super::name_table;
use super::super::publication::{Component, FIRST_STAMP, Named, PathRows, Publisher, stamp_of};
use super::super::rows::{Extras, cell_mutable, cell_repr, field_repr, field_types};
use super::super::scope::{Binder, Key, Scopes};
use super::super::segment::{EXTENDED, ExtraDescriptor, NORMALIZED, RowFieldKind, RowFieldRow};
use super::super::unit::Worker;
use super::super::walk::WalkState;
use super::super::walk::typetexp::CoreTypeRow;
use super::forms::{Extra, asked, descriptor};
use crate::ident::{Ident, IdentFlags, unit_stamp};
use crate::name::Name;
use crate::types::asttypes::{Label, MutableFlag};
use crate::types::context::TypeContext;
use crate::types::decl_loc::DeclLoc;
use crate::types::path::{NOPOS, Path};
use crate::types::predef;
use crate::types::type_expr::{
    GENERIC_LEVEL, MutabilityRef, RowDesc, RowDescRef, RowField, TypeArg, TypeArgLabel, TypeDesc,
    TypeExprRef,
};

/// No node: the null reference of `TypeExprRef` is that of a real one.
const UNMADE: TypeExprRef = TypeExprRef(NONE);

/// The queue. Made once a unit, while the worker holds it.
pub(crate) struct Types<'a> {
    ctx: &'a TypeContext,
    /// Written by path compression only.
    g: &'a mut Graph,
    extras: &'a Extras,
    scopes: &'a Scopes,
    foreign: &'a ForeignTypes,
    /// `ForeignTypes::alias_names`.
    aliases: &'a [(u32, u32)],
    publisher: &'a mut Publisher,
    /// By node of the worker: its node in `ctx`, or [`UNMADE`].
    forward: Vec<TypeExprRef>,
    /// The nodes that have one and no descriptor yet.
    queue: Vec<Ty>,
    decls: &'a Decls,
    /// By type index: the path, once a type named it.
    paths: Vec<Option<Path>>,
    /// Scratch of a path: its components, the last one first.
    components: Vec<Component<'a>>,
    /// Scratch of a node: its children, its parameters.
    children: Vec<TypeExprRef>,
    args: Vec<TypeArg>,
    /// Scratch of a tag: its types.
    tag_types: Vec<Ty>,
    /// Scratch of an object: the name, the type and the cell of each field.
    fields: Vec<(u32, Ty, Ty)>,
    walk: &'a WalkState,
    /// [`next_stamp`]: after every type a path of the tree names, so that the levels of its
    /// nodes stand on it ([`level`]). [`Types::bound`] checks it.
    time: i32,
    /// For a unit whose types GenType reads.
    placed: Option<Placed<'a>>,
}

/// The types of the unit once more, named as its source names them from the structure the
/// tree is in: `M.t` outside of `M`, `t` in it, and `A.t` through an alias. GenType writes a
/// file of these names (compiler/gentype/TranslateTypeExprFromTypes.ml:27).
struct Placed<'a> {
    /// By node of the worker: its node in the context, and the `visit` it was made in.
    forward: Vec<(TypeExprRef, u32)>,
    /// How often the tree went to another structure. A node of an earlier visit is made again,
    /// for its names are those of another place. An item has nodes of its own, so what is made
    /// twice is no more than an item names: only a variable that is not generic was seen in two.
    visit: u32,
    paths: TreePaths<'a>,
}

/// The paths of the typed tree, by number.
struct TreePaths<'a> {
    scopes: &'a Scopes,
    rows: Vec<Path>,
}

impl TreePaths<'_> {
    fn push(&mut self, path: Path) -> u32 {
        self.rows.push(path);
        self.rows.len() as u32 - 1
    }
}

/// Each O(1) and its name.
impl PathRows for TreePaths<'_> {
    fn dot(&mut self, parent: u32, name: &str) -> u32 {
        self.push(Path::pdot_pos(self.rows[parent as usize], name, NOPOS))
    }

    fn unit(&mut self, name: &str) -> u32 {
        self.push(Path::pident(Ident::create_persistent(name)))
    }

    fn predefined(&mut self, type_index: u32) -> u32 {
        self.push(predefined(type_index))
    }

    fn own_item(&mut self, _: &str, binder: u32) -> u32 {
        self.push(Path::pident(own_ident(self.scopes, Binder(binder))))
    }

    fn own_type(&mut self, _: &str, binder: u32) -> u32 {
        self.push(Path::pident(own_ident(self.scopes, Binder(binder))))
    }
}

/// The path of a predefined type.
fn predefined(type_index: u32) -> Path {
    let declared = &super::super::decl::PREDEFINED[type_index as usize];
    let stamp = type_index as i32 + 1;
    Path::pident(Ident::new(declared.name, stamp, IdentFlags::NONE))
}

/// [`Types::ident`].
fn own_ident(scopes: &Scopes, binder: Binder) -> Ident {
    let name = Key(scopes.binders.key[binder.0 as usize]).name();
    let stamp = unit_stamp(stamp_of(scopes, binder.0));
    Ident::new(Name::new(scopes.names.text(name)), stamp, IdentFlags::NONE)
}

/// What of the worker is only read while its types are converted.
#[derive(Clone, Copy)]
pub(crate) struct Held<'a> {
    pub(crate) scopes: &'a Scopes,
    pub(crate) decls: &'a Decls,
    pub(crate) w: &'a WalkState,
    pub(crate) includes: &'a Includes,
    pub(crate) types: &'a TypeTable,
    /// By `CoreTypeIdx`.
    pub(crate) annotations: &'a [CoreTypeRow],
    /// `ForeignTypes::values`.
    pub(crate) values: &'a [ForeignValue],
    pub(crate) foreign: &'a ForeignTypes,
}

/// O(1): the first stamp no binder of the unit held has.
pub(crate) fn next_stamp(worker: &Worker) -> i32 {
    let scopes = &worker.scopes;
    unit_stamp(FIRST_STAMP + scopes.binders.kind.len() as i32 - scopes.frozen.binders as i32)
}

/// The level in the tree of a node of the worker. The worker counts from 0 and has a scope for
/// each type, where the lowering compares a level with the time a type was bound
/// (compiler/ml/ctype.ml:591): levels start at `time`, after all of them, as with
/// `Ctype.init_def (Ident.current_time ())` (compiler/ml/typemod.ml:1696). O(1).
fn level(node: Node, time: i32) -> i32 {
    match node.level {
        GENERIC => GENERIC_LEVEL,
        level => time + i32::try_from(level).expect("a level fits"),
    }
}

impl<'a> Types<'a> {
    /// [`Types::split`] for one that asks for types only.
    #[cfg(test)]
    pub(crate) fn new(worker: &'a mut Worker, ctx: &'a TypeContext) -> Types<'a> {
        Types::split(worker, ctx).0
    }

    /// The queue, and what of the unit held is read beside it. One fill of a table by
    /// node and of one by type index; no step.
    pub(crate) fn split(worker: &'a mut Worker, ctx: &'a TypeContext) -> (Types<'a>, Held<'a>) {
        let time = next_stamp(worker);
        let Worker {
            c,
            scopes,
            decls,
            st,
            publisher,
            w,
            includes,
        } = worker;
        let decls = &*decls;
        let held = Held {
            scopes,
            decls,
            w,
            includes,
            types: &c.types,
            annotations: &st.rows,
            values: &st.foreign.values,
            foreign: &st.foreign,
        };
        let types = Types {
            ctx,
            forward: vec![UNMADE; c.g.nodes.len()],
            queue: Vec::new(),
            paths: vec![None; c.types.rows.len()],
            decls,
            g: &mut c.g,
            extras: &c.extras,
            scopes,
            foreign: &st.foreign,
            aliases: &st.foreign.alias_names,
            publisher,
            components: Vec::new(),
            children: Vec::new(),
            args: Vec::new(),
            walk: w,
            time,
            placed: None,
            tag_types: Vec::new(),
            fields: Vec::new(),
        };
        (types, held)
    }

    /// The identifier of a binder of the unit, the same at every call: stamps
    /// rise in the order of binding, exported or not (decision 167), in the range of
    /// the unit being compiled. Whoever makes more identifiers in the context
    /// starts at [`next_stamp`]. O(1) and one lookup of the name.
    pub(crate) fn ident(&self, binder: Binder) -> Ident {
        own_ident(self.scopes, binder)
    }

    /// Tell the context of a hidden module of the unit (`TypeContext::note_hidden_module`).
    #[cfg(debug_assertions)]
    pub(crate) fn note_hidden(&self, binder: Binder) {
        self.ctx.note_hidden_module(self.ident(binder));
    }

    /// How many type indices there are. O(1).
    pub(crate) fn type_count(&self) -> usize {
        self.paths.len()
    }

    /// The type index of a type that is a constructor. O(1).
    pub(crate) fn constructor(&mut self, ty: Ty) -> Option<u32> {
        let ty = self.g.repr(ty);
        let node = self.g.nodes[ty.0 as usize];
        (node.tag() == CONSTR).then_some(node.a)
    }

    /// `Decls::place_of`.
    pub(crate) fn place_of(&self, decls: &Decls, member: u32) -> (u32, u32) {
        decls.place_of(self.g, member)
    }

    /// `Decls::declared_types`.
    pub(crate) fn declared_types(&self, member: u32) -> (std::ops::Range<usize>, bool) {
        self.decls.declared_types(self.g, member)
    }

    /// `Decls::inline_type`.
    pub(crate) fn inline_type(&self, member: u32) -> u32 {
        self.decls.inline_type(self.g, member)
    }

    /// The type of a node of the worker. A node asked for before, or met below
    /// another, is the same node: sharing and cycles stay. A loop, no recursion.
    /// 1 step a node met first and 1 a child of it; the first use of a type of
    /// another unit costs the components of its path.
    pub(crate) fn convert(&mut self, ty: Ty) -> TypeExprRef {
        self.converted::<false>(ty)
    }

    /// Prepare [`Types::convert_placed`]: the unit published last is the one held. One fill
    /// of a table by node, and `Publisher::start_tree`.
    pub(crate) fn place(&mut self) {
        (self.publisher).start_tree(self.foreign, self.paths.len());
        self.placed = Some(Placed {
            forward: vec![(UNMADE, 0); self.g.nodes.len()],
            visit: 0,
            paths: TreePaths {
                scopes: self.scopes,
                rows: Vec::new(),
            },
        });
    }

    /// The tree is in the structure `node` of the unit from here on, [`NONE`] for the unit
    /// itself. `Publisher::enter_structure`; nothing for a unit GenType does not read.
    pub(crate) fn enter(&mut self, node: u32) {
        if let Some(placed) = &mut self.placed {
            placed.visit += 1;
            self.publisher.enter_structure(node);
        }
    }

    /// [`Types::convert`] with the names of [`Placed`]: a node of its own for each structure
    /// that reads it.
    pub(crate) fn convert_placed(&mut self, ty: Ty) -> TypeExprRef {
        self.converted::<true>(ty)
    }

    /// [`Types::path`] with the names of [`Placed`]. O(1) once the structure named it, before
    /// that `Publisher::path`.
    pub(crate) fn path_placed(&mut self, type_index: u32) -> Path {
        let names = Named {
            scopes: self.scopes,
            foreign: self.foreign,
            decls: self.decls,
            walk: self.walk,
        };
        let paths = &mut self.placed.as_mut().expect("GenType reads it").paths;
        let row = self.publisher.path(names, paths, type_index);
        paths.rows[row as usize]
    }

    fn converted<const PLACED: bool>(&mut self, ty: Ty) -> TypeExprRef {
        let converted = self.node::<PLACED>(ty);
        while let Some(ty) = self.queue.pop() {
            self.fill::<PLACED>(ty);
        }
        converted
    }

    /// The node [`Types::node`] made for `ty`. O(1).
    fn made<const PLACED: bool>(&self, ty: Ty) -> TypeExprRef {
        match &self.placed {
            Some(placed) if PLACED => placed.forward[ty.0 as usize].0,
            _ => self.forward[ty.0 as usize],
        }
    }

    /// O(1): the node made for `ty`, whose descriptor [`Types::fill`] writes.
    fn node<const PLACED: bool>(&mut self, ty: Ty) -> TypeExprRef {
        let ty = self.g.repr(ty);
        let at = ty.0 as usize;
        if PLACED {
            let placed = self.placed.as_mut().expect("GenType reads it");
            let known = &mut placed.forward[at];
            if known.0 == UNMADE || known.1 != placed.visit {
                #[cfg(test)]
                crate::tc::steps::tick();
                let level = level(self.g.nodes[at], self.time);
                *known = (
                    self.ctx.alloc_type_at_level(TypeDesc::Tnil, level),
                    placed.visit,
                );
                self.queue.push(ty);
            }
            return known.0;
        }
        if self.forward[at] == UNMADE {
            #[cfg(test)]
            crate::tc::steps::tick();
            let level = level(self.g.nodes[at], self.time);
            self.forward[at] = self.ctx.alloc_type_at_level(TypeDesc::Tnil, level);
            self.queue.push(ty);
        }
        self.forward[at]
    }

    /// The descriptor of a node. 1 step a child.
    fn fill<const PLACED: bool>(&mut self, ty: Ty) {
        let node = self.g.nodes[ty.0 as usize];
        let arity = node.arity();
        let desc = match node.tag() {
            VAR => TypeDesc::Tvar(self.opt_name(node.a)),
            CONSTR => {
                let path = match PLACED {
                    true => self.path_placed(node.a),
                    false => self.path(node.a),
                };
                self.bound(path);
                // Slot 0 is the worker's memo.
                self.children::<PLACED>(node.b + 1, arity);
                TypeDesc::Tconstr {
                    path,
                    args: self.ctx.new_type_list(&self.children),
                    abbrev: self.ctx.alloc_abbrev_nil(),
                }
            }
            TUPLE if node.head & EXTENDED == 0 => {
                self.children::<PLACED>(node.b, arity);
                TypeDesc::Ttuple(self.ctx.new_type_list(&self.children))
            }
            TUPLE => match asked(descriptor(self.extras.descriptors[node.a as usize])) {
                Extra::Poly => {
                    self.children::<PLACED>(node.b, arity);
                    TypeDesc::Tpoly {
                        body: self.children[0],
                        vars: self.ctx.new_type_list(&self.children[1..]),
                    }
                }
                Extra::Univar(name) => TypeDesc::Tunivar(self.opt_name(name)),
                Extra::Nil => TypeDesc::Tnil,
                Extra::Variant(row) => TypeDesc::Tvariant(self.variant::<PLACED>(node, row)),
                Extra::Object => TypeDesc::Tobject {
                    fields: self.object::<PLACED>(node),
                },
                Extra::Field(name, cell) => TypeDesc::Tfield {
                    name: Name::new(self.scopes.names.text(name_table::Name(name))),
                    mutability: self.mutability(cell),
                    typ: self.node::<PLACED>(self.g.lists[node.b as usize]),
                    rest: self.node::<PLACED>(self.g.lists[node.b as usize + 1]),
                },
            },
            ARROW => {
                self.args.clear();
                for at in node.b..node.b + arity {
                    #[cfg(test)]
                    crate::tc::steps::tick();
                    let param = self.g.params[at as usize];
                    let arg = self.arg::<PLACED>(param);
                    self.args.push(arg);
                }
                TypeDesc::Tarrow {
                    args: self.ctx.new_type_args(&self.args),
                    ret: self.node::<PLACED>(Ty(node.a)),
                }
            }
            tag => unreachable!("a representative node of tag {tag}"),
        };
        self.ctx.set_desc(self.made::<PLACED>(ty), desc);
    }

    /// The first field of the object `node`, or what it ends in. One in the type of a value
    /// that is shown is normalized ([`NORMALIZED`]): its fields are new nodes, by name
    /// (`build_fields`, compiler/ml/ctype.ml:4366-4374). The fields of any other are nodes of
    /// the worker, in the order it has them. 1 step a field and a sort for a normalized one,
    /// else O(1).
    fn object<const PLACED: bool>(&mut self, node: Node) -> TypeExprRef {
        let first = self.g.repr(self.g.lists[node.b as usize]);
        if node.head & NORMALIZED == 0 {
            return self.node::<PLACED>(first);
        }
        let mut fields = std::mem::take(&mut self.fields);
        let mut rest = first;
        loop {
            let node = self.g.nodes[rest.0 as usize];
            if node.head & EXTENDED == 0 {
                break;
            }
            let extra = self.extras.descriptors[node.a as usize];
            let ExtraDescriptor::Field { name, mutability } = extra else {
                break;
            };
            #[cfg(test)]
            crate::tc::steps::tick();
            let ty = self.g.lists[node.b as usize];
            fields.push((name, ty, Ty(mutability)));
            rest = self.g.repr(self.g.lists[node.b as usize + 1]);
        }
        let names = &self.scopes.names;
        let text = |name| names.text(name_table::Name(name));
        fields.sort_by(|left, right| text(left.0).cmp(text(right.0)));
        let level = level(self.g.nodes[first.0 as usize], self.time);
        let mut list = self.node::<PLACED>(rest);
        for (name, ty, cell) in fields.drain(..).rev() {
            let field = TypeDesc::Tfield {
                name: Name::new(names.text(name_table::Name(name))),
                mutability: self.mutability(cell),
                typ: self.node::<PLACED>(ty),
                rest: list,
            };
            list = self.ctx.alloc_type_at_level(field, level);
        }
        self.fields = fields;
        list
    }

    /// A cell with what `cell` of the graph holds now. No two fields share one: nothing is
    /// made settable any more. The chain of the cell, and O(1).
    fn mutability(&self, cell: Ty) -> MutabilityRef {
        MutabilityRef::new_persistent(match cell_mutable(self.g, cell_repr(self.g, cell)) {
            true => MutableFlag::Mutable,
            false => MutableFlag::Immutable,
        })
    }

    /// The row of the variant `node`, `row` of the worker, as `normalize_type`
    /// (compiler/ml/ctype.ml:4333-4365) leaves it in today's tree: a chain of variants is one
    /// row, its tags are in the order of their names and none is absent. GenType reads the
    /// fields as they are here. A tag has the kind and the types it has now, and no reference
    /// two rows share: nothing is unified any more. 1 step a tag, a type and an argument of
    /// the name, the chains of the references, and a sort of the tags.
    ///
    /// A row in the type of a value that is shown is normalized ([`NORMALIZED`]): one row,
    /// with its tags settled and by name. Any other is as it was typed, for GenType follows
    /// no link (compiler/gentype/translate_type_expr_from_types.ml:445): `let v: [> #a] = #b`
    /// has a row of `#a` that goes on in one of `#b`.
    fn variant<const PLACED: bool>(&mut self, mut node: Node, mut row: u32) -> RowDescRef {
        let normalized = node.head & NORMALIZED != 0;
        let mut row_fields = Vec::new();
        let (row, more) = loop {
            let last = self.extras.variants[row as usize];
            let fields =
                &self.extras.row_fields[last.fields.start as usize..][..last.fields.len as usize];
            row_fields.reserve(fields.len());
            for &field in fields {
                #[cfg(test)]
                crate::tc::steps::tick();
                let settled = self.tag::<PLACED>(node, field);
                let converted = match normalized {
                    true => settled,
                    false => Some(self.as_typed(field, settled)),
                };
                if let Some(converted) = converted {
                    let name = self.scopes.names.text(name_table::Name(field.name));
                    row_fields.push((Label::new(name), converted));
                }
            }
            let more = self.g.repr(self.g.lists[(node.b + last.more) as usize]);
            if !normalized {
                break (last, more);
            }
            let next = self.g.nodes[more.0 as usize];
            match (next.head & EXTENDED != 0).then(|| self.extras.descriptors[next.a as usize]) {
                Some(ExtraDescriptor::Variant(inner)) => (node, row) = (next, inner),
                _ => break (last, more),
            }
        };
        if normalized {
            row_fields.sort_by(|(left, _), (right, _)| left.cmp(right));
        }
        let row_more = self.node::<PLACED>(more);
        let row_name = (row.name != NONE).then(|| {
            let path = match PLACED {
                true => self.path_placed(row.name),
                false => self.path(row.name),
            };
            self.bound(path);
            self.children::<PLACED>(node.b + row.name_arguments.start, row.name_arguments.len);
            (path, self.children.clone())
        });
        self.ctx.new_row_desc(RowDesc {
            row_fields: row_fields.into(),
            row_more,
            row_closed: row.closed,
            row_fixed: row.fixed,
            row_name,
        })
    }

    /// `field` before what it was settled to since, `settled` as [`Types::tag`] has it: a
    /// possible tag with a link when it is another now. O(1).
    fn as_typed(&self, field: RowFieldRow, settled: Option<RowField>) -> RowField {
        let settled = settled.unwrap_or(RowField::Rabsent);
        let RowFieldKind::Either { constant, matched } = field.kind else {
            return settled;
        };
        match settled {
            RowField::Reither { constant: now, .. } if now == constant => settled,
            settled => RowField::Reither {
                constant,
                types: Vec::new(),
                matched,
                link: self.ctx.alloc_row_field(Some(settled)),
            },
        }
    }

    /// The tag `field` of the variant `node` as it is now, `None` when it is absent. 1 step a
    /// type, and the chain of its reference.
    fn tag<const PLACED: bool>(&mut self, node: Node, field: RowFieldRow) -> Option<RowField> {
        let now = field_repr(self.g, node.b, node.arity(), field);
        Some(match now.kind {
            RowFieldKind::Absent => return None,
            RowFieldKind::Present => {
                RowField::Rpresent((now.first.0 != NONE).then(|| self.node::<PLACED>(now.first)))
            }
            RowFieldKind::Either { constant, matched } => {
                let mut types = std::mem::take(&mut self.tag_types);
                field_types(self.g, node.b, node.arity(), field, &mut types);
                let converted = types.drain(..).map(|ty| self.node::<PLACED>(ty)).collect();
                self.tag_types = types;
                RowField::Reither {
                    constant,
                    types: converted,
                    matched,
                    link: self.ctx.alloc_row_field(None),
                }
            }
        })
    }

    /// `len` list slots from `first` on, into `children`. 1 step each.
    fn children<const PLACED: bool>(&mut self, first: u32, len: u32) {
        self.children.clear();
        for at in first..first + len {
            #[cfg(test)]
            crate::tc::steps::tick();
            let child = self.node::<PLACED>(self.g.lists[at as usize]);
            self.children.push(child);
        }
    }

    /// A parameter. Its label has no location, as in a publication (109a).
    fn arg<const PLACED: bool>(&mut self, param: Param) -> TypeArg {
        let ty = self.node::<PLACED>(param.ty);
        if param.label == NONE {
            return TypeArg::unlabeled(ty);
        }
        let name = self.name(name_table::Name(param.label >> 1));
        let label = TypeArgLabel::from_name(name, param.label & 1 != 0, DeclLoc::none());
        TypeArg::with_label(label, ty)
    }

    fn opt_name(&self, name: u32) -> Option<Name> {
        (name != NONE).then(|| self.name(name_table::Name(name)))
    }

    /// One hash of the text.
    fn name(&self, name: name_table::Name) -> Name {
        Name::new(self.scopes.names.text(name))
    }

    /// The path of a type: an identifier for one of the unit, in a module or named
    /// through an alias too, and a predefined one, for one of another unit the path it has
    /// there or the alias it is spelled through, for an inline record that of its type and
    /// the constructor. O(1) once known, before that its components.
    pub(crate) fn path(&mut self, type_index: u32) -> Path {
        if let Some(path) = self.paths[type_index as usize] {
            return path;
        }
        // `Pdot (t, "A")` (compiler/ml/datarepr.ml:171). That of an exception is there
        // from the start (`Builder::name_exception_records`).
        if let Some([_, member, owner]) = self.decls.inlined(type_index) {
            let name = self.decls.members[member as usize].name;
            let path = Path::pdot(self.path(owner), self.scopes.names.text(name));
            return self.name_type(type_index, path);
        }
        let at = self.foreign.own.declared(type_index) as usize;
        let path = match (
            super::super::decl::PREDEFINED.get(at),
            self.decls.uses.binders.get(at).map_or(NONE, |own| own[0]),
        ) {
            (Some(_), _) => predefined(at as u32),
            (None, NONE) => {
                self.components.clear();
                let (scopes, foreign) = (self.scopes, self.foreign);
                let (aliases, names) = (self.aliases, &mut self.components);
                (self.publisher).components(scopes, foreign, aliases, type_index, names);
                self.joined()
            }
            (None, binder) => Path::pident(self.ident(Binder(binder))),
        };
        self.name_type(type_index, path)
    }

    /// `path` is the path of the type from here on. O(1).
    pub(crate) fn name_type(&mut self, type_index: u32, path: Path) -> Path {
        self.paths[type_index as usize] = Some(path);
        path
    }

    /// The type of `path` is bound before the levels of the tree start. What another part of
    /// the bridge binds later is a value. O(1) and its components, in a debug build.
    fn bound(&self, path: Path) {
        debug_assert!(
            path.binding_time() < self.time,
            "{} is bound at {}, the levels start at {}",
            path.name(),
            path.binding_time(),
            self.time
        );
    }

    /// The type of a node of the tree has a level [`level`] gives, or is generic. O(1), in a
    /// debug build.
    pub(crate) fn levelled(&self, ty: TypeExprRef) {
        debug_assert!(
            self.ctx.get_level(self.ctx.repr(ty)) >= self.time,
            "a type at level {}, where they start at {}",
            self.ctx.get_level(self.ctx.repr(ty)),
            self.time
        );
    }

    /// The path of each type of another unit the source names, in the order written.
    /// 1 step a name and [`Types::path`].
    pub(crate) fn named(&mut self) -> Vec<Path> {
        let foreign = self.foreign;
        let paths = foreign.named.iter().map(|&type_index| {
            #[cfg(test)]
            crate::tc::steps::tick();
            self.path(type_index)
        });
        paths.collect()
    }

    /// The path a value of another unit is found by, as `path` for a type: through the
    /// alias it is spelled with. Its components.
    pub(crate) fn value_path(&mut self, row: ForeignValue) -> Path {
        self.components.clear();
        let (scopes, foreign) = (self.scopes, self.foreign);
        let (aliases, names) = (self.aliases, &mut self.components);
        (self.publisher).value_components(scopes, foreign, aliases, row, names);
        self.joined()
    }

    /// The path of an exception that is not the unit's: a predefined one by its `binder`,
    /// else that of `member`, as [`Types::value_path`] gives a value's. `name` is its own.
    pub(crate) fn exception_path(
        &mut self,
        binder: Option<Binder>,
        member: u32,
        name: name_table::Name,
    ) -> Path {
        match binder {
            Some(_) => Path::pident(predef::exception(self.scopes.names.text(name))),
            None => {
                self.components.clear();
                let (scopes, foreign) = (self.scopes, self.foreign);
                let row = foreign.exception_of(member).expect("of another unit");
                let name = scopes.names.text(name);
                let names = &mut self.components;
                (self.publisher).exception_components(scopes, foreign, row, name, names);
                self.joined()
            }
        }
    }

    /// `Publisher::exception_position`.
    pub(crate) fn exception_position(&mut self, row: ForeignException) -> i32 {
        (self.publisher).exception_position(self.scopes, row)
    }

    /// The path of `components`, which it empties.
    fn joined(&mut self) -> Path {
        let (unit, _) = self.components.pop().expect("the unit");
        let mut path = Path::pident(Ident::create_persistent(unit));
        while let Some((name, position)) = self.components.pop() {
            path = Path::pdot_pos(path, name, position);
        }
        path
    }
}
