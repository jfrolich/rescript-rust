//! Annotations of polymorphic variants and objects (R6b; CHECKER_REWRITE.md,
//! "R6b as designed", decisions 140 to 142): the arms `Ptyp_variant` and
//! `Ptyp_object` of `transl_type` (compiler/ml/typetexp.ml:429-545, 590-675),
//! `Btype.proxy` and `make_fixed_univars`.
//!
//! The tags or fields of a node are its *parts*, in the order written. They are
//! on one stack for all nodes that are open, an inner node's above its outer's.
//! [`AnnotState::part_heads`] finds a part by its name; a part keeps the entry
//! it replaced, which is put back when its node is left. A part belongs to the
//! innermost open node when its index is not below that node's first.

use super::super::Declined;
use super::super::expand::ExpandMode;
use super::super::graph::{CONSTR, NONE, Node, TUPLE, Ty, VAR};
use super::super::name_table::{Name, NameTable};
use super::super::rows::{RES_EITHER, RES_KIND, RES_MATCHED, cell_mutable, cell_node, cell_repr};
use super::super::segment::{
    EXTENDED, ExtraDescriptor, Range, RowFieldKind, RowFieldRow, VariantRow,
};
use super::super::unit::changes_warnings_any;
use super::typetexp::{Annot, Refusal, refused};
use super::{Error, ErrorKind};
use crate::ocaml_hash::ocaml_hashtbl_hash_string;
use crate::parse_arena::CoreTypeIdx;
use crate::parser::ast::{Attribute, ClosedFlag, CoreTypeDesc, Label, ObjectField, Payload, RowField};
use std::cmp::Reverse;

/// Where the walk is in a variant or an object: beside the node's
/// `typetexp::Frame`, one a node that is open.
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct RowFrame {
    /// The tag, field or inherited type being translated, its payload group,
    /// and how many types of the group have been entered.
    item: u32,
    group: u32,
    entered: u32,
    /// Where the node's parts start: first the names of the lower bound, then
    /// from `first` on its tags or fields.
    bound: u32,
    first: u32,
    /// Where in `AnnotState::values` the types of the item and those of the
    /// group start.
    payloads: u32,
    types: u32,
    /// `row_name`: the type index and the arguments, in `Graph::lists`, of the
    /// inherited type that is the whole row, or [`NONE`].
    name: u32,
    arguments: Range,
}

/// What a [`Part`] is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PartKind {
    /// A name of the lower bound, not written as a tag so far.
    Bound,
    /// The same, written.
    Met,
    Tag(RowFieldKind),
    Field { mutable: bool },
}

/// A tag or a field of a node that is open, or a name of its lower bound.
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Part {
    name: Name,
    /// Its types: a run of `AnnotState::values`. A field has one.
    types: Range,
    /// The reference of an `Either` tag that was unified with a second one of
    /// its name; else [`NONE`].
    chain: Ty,
    /// The entry of `AnnotState::part_heads` it replaced.
    shadowed: u32,
    kind: PartKind,
}

/// A tag or a field of an inherited type, before it is a part.
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Inherited {
    name: Name,
    ty: Ty,
    kind: PartKind,
}

/// The stacks and the scratch of this file, emptied by every way out of
/// [`Annot::transl_type`]; they keep their capacity.
#[derive(Default)]
pub struct RowState {
    frames: Vec<RowFrame>,
    parts: Vec<Part>,
    /// By [`Name`]: the innermost part of that name, or [`NONE`]. Every entry
    /// is [`NONE`] while `parts` is empty.
    part_heads: Vec<u32>,
    inherited: Vec<Inherited>,
    /// The parts of the row being made, in its order: the bucket and the part.
    order: Vec<(u32, u32)>,
}

impl RowState {
    /// Forget the nodes that are open. 1 step a part.
    pub fn clear(&mut self) {
        self.frames.clear();
        self.inherited.clear();
        self.drop_parts(0);
    }

    /// The parts from `from` on are taken off and what they hid is found
    /// again. 1 step a part.
    fn drop_parts(&mut self, from: usize) {
        while self.parts.len() > from {
            #[cfg(test)]
            super::super::steps::tick();
            let part = self.parts.pop().expect("a longer stack");
            self.part_heads[part.name.0 as usize] = part.shadowed;
        }
    }

    /// Amortized O(1): `part` is the innermost of its name.
    fn push(&mut self, name: Name, types: Range, kind: PartKind) {
        let at = name.0 as usize;
        if at >= self.part_heads.len() {
            self.part_heads.resize(at + 1, NONE);
        }
        let index = self.parts.len() as u32;
        let shadowed = std::mem::replace(&mut self.part_heads[at], index);
        self.parts.push(Part {
            name,
            types,
            chain: Ty(NONE),
            shadowed,
            kind,
        });
    }

    /// O(1): the part `name` has at or above `from`.
    fn find(&self, name: Name, from: u32) -> Option<u32> {
        let head = *self.part_heads.get(name.0 as usize)?;
        (head != NONE && head >= from).then_some(head)
    }

    /// O(1): the tag or field `name` of the innermost node.
    fn written(&self, name: Name) -> Option<u32> {
        self.find(name, self.top().first)
    }

    /// O(1): the lower bound of the innermost node names `name`.
    fn is_bound(&self, name: Name) -> bool {
        let RowFrame { bound, first, .. } = *self.top();
        let head = match self.find(name, bound) {
            Some(part) if part >= first => self.parts[part as usize].shadowed,
            Some(part) => part,
            None => return false,
        };
        head != NONE && head >= bound
    }

    /// [`RowState::order`] of the parts from `first` on, as `Hashtbl.fold` of
    /// the table OCaml collects them in goes through it (compiler/ml/
    /// typetexp.ml:442, 536, 592, 656; CHECKER_REWRITE, decision 141): bucket by
    /// bucket, the later of two in one bucket first. 1 step a part, its hash,
    /// and a sort of 8-byte keys.
    fn sort(&mut self, first: usize, names: &NameTable) {
        let mask = buckets(self.parts.len() - first) - 1;
        self.order.clear();
        for (at, part) in self.parts.iter().enumerate().skip(first) {
            #[cfg(test)]
            super::super::steps::tick();
            let hash = ocaml_hashtbl_hash_string(names.text(part.name));
            self.order.push((hash & mask, at as u32));
        }
        self.order.sort_unstable_by_key(|&(bucket, part)| (bucket, Reverse(part)));
    }

    fn top(&self) -> &RowFrame {
        self.frames.last().expect("a row or an object is open")
    }

    fn top_mut(&mut self) -> &mut RowFrame {
        self.frames.last_mut().expect("a row or an object is open")
    }
}

/// How many buckets the hash table of `Hashtbl.create 17` has with `count`
/// entries: 32, and twice as many whenever there are more than two entries a
/// bucket (OCaml's stdlib/hashtbl.ml, `power_2_above` and `add`). O(1).
fn buckets(count: usize) -> u32 {
    (count.div_ceil(2) as u32).next_power_of_two().max(32)
}

/// O(1).
fn kind_of(constant: bool) -> PartKind {
    PartKind::Tag(RowFieldKind::Either {
        constant,
        matched: false,
    })
}

/// `txt = "set" && payload = PStr []` (compiler/ml/typetexp.ml:611-619): one
/// comparison an attribute.
fn is_settable(arena: &crate::parse_arena::ParseArena, attributes: &[Attribute]) -> bool {
    attributes.iter().any(|(name, payload)| {
        arena.get_string(name.txt) == "set"
            && matches!(payload, Payload::PStr(items) if items.is_empty())
    })
}

impl Annot<'_> {
    /// A variant with the lower bound `present`, or an object, is entered,
    /// after its `typetexp::Frame`. 1 step a name of the bound; a name written
    /// twice is one.
    pub(super) fn enter_row(&mut self, present: &[Label]) {
        let values = self.st.values.len() as u32;
        let bound = self.st.rows_open.parts.len() as u32;
        for label in present {
            #[cfg(test)]
            super::super::steps::tick();
            let name = self.scopes.names.intern(label);
            let rows = &mut self.st.rows_open;
            if rows.find(name, bound).is_none() {
                rows.push(name, Range::default(), PartKind::Bound);
            }
        }
        let rows = &mut self.st.rows_open;
        let first = rows.parts.len() as u32;
        rows.frames.push(RowFrame {
            item: 0,
            group: 0,
            entered: 0,
            bound,
            first,
            payloads: values,
            types: values,
            name: NONE,
            arguments: Range::default(),
        });
    }

    /// The next item of the innermost node: its types start at the top of the
    /// value stack. O(1).
    fn next_item(&mut self) {
        let values = self.st.values.len() as u32;
        let top = self.st.rows_open.top_mut();
        top.item += 1;
        top.group = 0;
        top.entered = 0;
        top.payloads = values;
        top.types = values;
    }

    /// The type to enter next in a variant, or `None` when all its items are
    /// parts: the types of a tag's groups, a group of several being a tuple
    /// that has no node of the tree (compiler/ml/typetexp.ml:467-474), then the
    /// tag itself; an inherited type, then its tags. So the errors are found in
    /// OCaml's order. A tag whose attribute changes the warnings declines
    /// before its types. 1 step an item, and a tag's or an inherited type's
    /// own cost.
    pub(super) fn row_child(
        &mut self,
        fields: &[RowField],
        bounded: bool,
        loc: u32,
    ) -> Result<Option<CoreTypeIdx>, Refusal> {
        loop {
            let RowFrame { item, group, entered, types, .. } = *self.st.rows_open.top();
            let Some(field) = fields.get(item as usize) else {
                return Ok(None);
            };
            match field {
                RowField::Rtag(label, attributes, constant, groups) => {
                    if group == 0 && entered == 0 && changes_warnings_any(self.arena, attributes) {
                        return Err(Refusal::Declined(Declined::WarningAttribute));
                    }
                    let Some(written) = groups.get(group as usize) else {
                        self.tag(&label.txt, *constant, groups.len(), bounded, loc)?;
                        self.next_item();
                        continue;
                    };
                    if let Some(&argument) = written.txt.get(entered as usize) {
                        self.st.rows_open.top_mut().entered += 1;
                        return Ok(Some(argument));
                    }
                    if written.txt.len() != 1 {
                        self.tuple_of(types);
                    }
                    let values = self.st.values.len() as u32;
                    let top = self.st.rows_open.top_mut();
                    top.group += 1;
                    top.entered = 0;
                    top.types = values;
                }
                RowField::Rinherit(inherited) => {
                    if entered == 0 {
                        self.st.rows_open.top_mut().entered = 1;
                        return Ok(Some(*inherited));
                    }
                    let loc = self.arena.get_core_type(*inherited).ptyp_loc.0;
                    self.inherit_tags(bounded, loc)?;
                    self.next_item();
                }
            }
        }
    }

    /// The type to enter next in an object, or `None` when all its items are
    /// parts, as [`Annot::row_child`]. The type of a field is `Tpoly`: one
    /// written without a binder gets an empty one (`Typ.force_poly`,
    /// compiler/ml/typetexp.ml:590-591). That binder raises no level here: what
    /// `generalize` lifts, `unify_var` lowers again (554-570). 1 step an item,
    /// and an inherited type's own cost.
    pub(super) fn object_child(
        &mut self,
        fields: &[ObjectField],
    ) -> Result<Option<CoreTypeIdx>, Refusal> {
        loop {
            let RowFrame { item, entered, payloads, .. } = *self.st.rows_open.top();
            let Some(field) = fields.get(item as usize) else {
                return Ok(None);
            };
            let (attributes, ty) = match field {
                ObjectField::Otag(_, attributes, ty) => (&attributes[..], *ty),
                ObjectField::Oinherit(ty) => (&[][..], *ty),
            };
            if entered == 0 {
                if changes_warnings_any(self.arena, attributes) {
                    return Err(Refusal::Declined(Declined::WarningAttribute));
                }
                self.st.rows_open.top_mut().entered = 1;
                return Ok(Some(ty));
            }
            match field {
                ObjectField::Otag(label, ..) => {
                    if !matches!(self.arena.get_core_type(ty).ptyp_desc, CoreTypeDesc::Ptyp_poly(_)) {
                        let body = self.st.values[payloads as usize];
                        let poly = self.extended(ExtraDescriptor::Poly, &[body]);
                        self.st.values[payloads as usize] = poly;
                    }
                    let name = self
                        .st
                        .strs
                        .name(self.arena, &mut self.scopes.names, label.txt);
                    let mutable = is_settable(self.arena, attributes);
                    let loc = self.arena.get_core_type(ty).ptyp_loc.0;
                    self.add(
                        name,
                        Range {
                            start: payloads,
                            len: 1,
                        },
                        PartKind::Field { mutable },
                        loc,
                    )?;
                }
                ObjectField::Oinherit(ty) => {
                    let loc = self.arena.get_core_type(*ty).ptyp_loc.0;
                    self.inherit_fields(loc)?;
                }
            }
            self.next_item();
        }
    }

    /// `ty_list` of a payload written with several types: the values from
    /// `from` on become one, their tuple. O(types).
    fn tuple_of(&mut self, from: u32) {
        let b = self.c.g.lists.len() as u32;
        let types = &self.st.values[from as usize..];
        let head = TUPLE | (types.len() as u32) << 8;
        self.c.g.lists.extend_from_slice(types);
        let level = self.c.g.level;
        let tuple = self.c.g.push(Node { head, level, a: 0, b });
        self.st.values.truncate(from as usize);
        self.st.values.push(tuple);
    }

    /// `Rtag` after its types (compiler/ml/typetexp.ml:476-496): `Reither`
    /// under a lower bound that does not name it, else `Rpresent`, which has
    /// one type at most and none when it is a constant too
    /// (`Present_has_conjunction`). The row has no name. O(1) and
    /// [`Annot::add`].
    fn tag(
        &mut self,
        label: &str,
        constant: bool,
        groups: usize,
        bounded: bool,
        loc: u32,
    ) -> Result<(), Refusal> {
        let name = self.scopes.names.intern(label);
        let top = self.st.rows_open.top_mut();
        (top.name, top.arguments) = (NONE, Range::default());
        let start = top.payloads;
        let kind = if bounded && !self.st.rows_open.is_bound(name) {
            kind_of(constant)
        } else if groups > 1 || (constant && groups != 0) {
            return Err(self.refused_name(ErrorKind::PresentHasConjunction, loc, name));
        } else {
            PartKind::Tag(RowFieldKind::Present)
        };
        let len = groups as u32;
        self.add(name, Range { start, len }, kind, loc)
    }

    /// `Rinherit` after its type (compiler/ml/typetexp.ml:497-535). The type is
    /// the row's name when it is a constructor and nothing is before it; what
    /// comes after takes the name away. Expanded it is a static variant
    /// (`Not_a_variant`, `Unbound_type_constructor_2`), whose tags are added in
    /// its order: `Reither` under a lower bound that does not name them.
    /// O(tags), 1 step each, the expansion and [`Annot::add`].
    fn inherit_tags(&mut self, bounded: bool, loc: u32) -> Result<(), Refusal> {
        let (ty, head) = self.inherited_type(ErrorKind::NotAVariant, loc)?;
        let from = self.st.rows_open.inherited.len();
        let mut open = false;
        let inherited = &mut self.st.rows_open.inherited;
        let node = self.c.g.nodes[head.0 as usize];
        let (closed, _) = self
            .c
            .read_row(node, |name, field| {
                open |= matches!(field.kind, RowFieldKind::Either { .. });
                inherited.push(Inherited {
                    name: Name(name),
                    ty: field.first,
                    kind: PartKind::Tag(field.kind),
                });
            })
            .ok_or_else(|| self.no_row(ErrorKind::NotAVariant, ty, head, loc))?;
        if open || !closed {
            return Err(self.no_row(ErrorKind::NotAVariant, ty, head, loc));
        }
        let constructor = self.c.g.repr(ty);
        let constructor = self.c.g.nodes[constructor.0 as usize];
        let rows = &mut self.st.rows_open;
        let alone = rows.parts.len() as u32 == rows.top().first;
        let top = rows.top_mut();
        (top.name, top.arguments) = (NONE, Range::default());
        if alone && constructor.tag() == CONSTR {
            top.name = constructor.a;
            top.arguments = Range {
                start: constructor.b + 1,
                len: constructor.arity(),
            };
        }
        for at in from..self.st.rows_open.inherited.len() {
            #[cfg(test)]
            super::super::steps::tick();
            let Inherited { name, ty, mut kind } = self.st.rows_open.inherited[at];
            if bounded && !self.st.rows_open.is_bound(name) {
                // `assert false` for an absent tag (compiler/ml/typetexp.ml:513), which
                // no row that is written has.
                if kind != PartKind::Tag(RowFieldKind::Present) {
                    return Err(self.no_row(ErrorKind::NotAVariant, ty, head, loc));
                }
                kind = kind_of(ty.0 == NONE);
            }
            let start = self.st.values.len() as u32;
            let len = u32::from(ty.0 != NONE);
            if len != 0 {
                self.st.values.push(ty);
            }
            self.add(name, Range { start, len }, kind, loc)?;
        }
        self.st.rows_open.inherited.truncate(from);
        Ok(())
    }

    /// `Oinherit` after its type (compiler/ml/typetexp.ml:631-655): expanded it
    /// is an object whose fields end in `Tnil` (`Opened_object`,
    /// `Not_an_object`, `Unbound_type_constructor_2`). O(fields), 1 step each,
    /// the expansion and [`Annot::add`].
    fn inherit_fields(&mut self, loc: u32) -> Result<(), Refusal> {
        let (whole, head) = self.inherited_type(ErrorKind::NotAnObject, loc)?;
        let node = self.c.g.nodes[head.0 as usize];
        if self.extra(node) != Some(ExtraDescriptor::Object) {
            return Err(self.no_row(ErrorKind::NotAnObject, whole, head, loc));
        }
        let from = self.st.rows_open.inherited.len();
        let mut rest = self.c.g.lists[node.b as usize];
        loop {
            let field = self.c.g.repr(rest);
            let field = self.c.g.nodes[field.0 as usize];
            match self.extra(field) {
                Some(ExtraDescriptor::Field { name, mutability }) => {
                    let cell = cell_repr(&self.c.g, Ty(mutability));
                    let mutable = cell_mutable(&self.c.g, cell);
                    self.st.rows_open.inherited.push(Inherited {
                        name: Name(name),
                        ty: self.c.g.lists[field.b as usize],
                        kind: PartKind::Field { mutable },
                    });
                    rest = self.c.g.lists[field.b as usize + 1];
                }
                Some(ExtraDescriptor::Nil) => break,
                // `{..}`, of which OCaml asks for a field first.
                _ if self.st.rows_open.inherited.len() == from => {
                    return Err(self.no_row(ErrorKind::NotAnObject, whole, head, loc));
                }
                _ => return Err(refused(ErrorKind::OpenedObject, loc)),
            }
        }
        for at in from..self.st.rows_open.inherited.len() {
            #[cfg(test)]
            super::super::steps::tick();
            let Inherited { name, ty, kind } = self.st.rows_open.inherited[at];
            let start = self.st.values.len() as u32;
            self.st.values.push(ty);
            self.add(name, Range { start, len: 1 }, kind, loc)?;
        }
        self.st.rows_open.inherited.truncate(from);
        Ok(())
    }

    /// The inherited type just translated, taken off the value stack, and
    /// `expand_head env` of it, the error `kind` when it has none. The cost of the
    /// expansion.
    fn inherited_type(&mut self, kind: ErrorKind, loc: u32) -> Result<(Ty, Ty), Refusal> {
        let ty = self.st.values.pop().expect("the inherited type");
        let head = self
            .c
            .expand_head(ty, ExpandMode::Safe)
            .map_err(|_clash| refused(kind, loc))?;
        Ok((ty, self.c.g.repr(head)))
    }

    /// The inherited type `ty`, which is `head` once expanded, has no tags or fields to
    /// give: `kind`, but `Unbound_type_constructor_2` for a name that stands for a
    /// variable (compiler/ml/typetexp.ml:499-501, 649-651). O(1).
    #[cold]
    fn no_row(&mut self, kind: ErrorKind, ty: Ty, head: Ty, loc: u32) -> Refusal {
        let written = self.c.g.repr(ty);
        let written = self.c.g.nodes[written.0 as usize];
        let variable = self.c.g.nodes[head.0 as usize].tag() == VAR;
        match variable && written.tag() == CONSTR {
            true => refused(ErrorKind::NameOfVariable, loc),
            false => refused(kind, loc),
        }
    }

    /// The error `kind` of the tag or field `name`. O(1).
    #[cold]
    fn refused_name(&self, kind: ErrorKind, loc: u32, name: Name) -> Refusal {
        Refusal::Error(Error {
            kind,
            loc,
            a: name.0,
        })
    }

    /// O(1): the descriptor of an extended node.
    fn extra(&self, node: Node) -> Option<ExtraDescriptor> {
        (node.head & EXTENDED != 0).then(|| self.c.extras.descriptors[node.a as usize])
    }

    /// `add_typed_field` (compiler/ml/typetexp.ml:443-456, 593-609): a new part,
    /// or for a name the node has already its type compared and, when it
    /// differs, unified with the one there, the later on the left
    /// (`Constructor_mismatch`, `Method_mismatch`). A field is settable when
    /// one of the two is. 1 step, and for a second type of a name that of
    /// `Checker::equal` and of the unification.
    fn add(&mut self, name: Name, types: Range, kind: PartKind, loc: u32) -> Result<(), Refusal> {
        #[cfg(test)]
        super::super::steps::tick();
        let Some(known) = self.st.rows_open.written(name) else {
            let names = &self.scopes.names;
            self.c.extras.names.add(name.0, || names.text(name));
            let rows = &mut self.st.rows_open;
            if let Some(bound) = rows.find(name, rows.top().bound) {
                rows.parts[bound as usize].kind = PartKind::Met;
            }
            rows.push(name, types, kind);
            return Ok(());
        };
        let known = known as usize;
        match kind {
            PartKind::Field { mutable } => {
                if mutable {
                    self.st.rows_open.parts[known].kind = kind;
                }
                let before = self.st.rows_open.parts[known].types.start;
                let left = self.st.values[types.start as usize];
                let right = self.st.values[before as usize];
                if !self.c.equal(false, &[left], &[right]) {
                    let kind = ErrorKind::MethodMismatch;
                    if self.c.unify(left, right).is_err() {
                        return Err(self.refused_name(kind, loc, name));
                    }
                }
            }
            _ => self.join_tags(known, name, types, kind, loc)?,
        }
        self.st.values.truncate(types.start as usize);
        Ok(())
    }

    /// A tag written again: `mkfield` of both, closed rows of the one tag. When
    /// they were unified the two `Either` tags have one reference, which the
    /// part keeps for the row made of it. Two rows, `Checker::equal`, and the
    /// unification.
    fn join_tags(
        &mut self,
        known: usize,
        name: Name,
        types: Range,
        kind: PartKind,
        loc: u32,
    ) -> Result<(), Refusal> {
        let rows = &mut self.st.rows_open;
        let later = rows.parts.len() as u32;
        rows.parts.push(Part {
            name,
            types,
            chain: Ty(NONE),
            shadowed: NONE,
            kind,
        });
        let left = self.one_tag(later);
        let right = self.one_tag(known as u32);
        self.st.rows_open.parts.pop();
        if self.c.equal(false, &[left], &[right]) {
            return Ok(());
        }
        // Before the unification: it makes the right node or the left a link.
        let home = self.c.open_row(right);
        if self.c.unify(left, right).is_err() {
            return Err(self.refused_name(ErrorKind::ConstructorMismatch, loc, name));
        }
        if matches!(kind, PartKind::Tag(RowFieldKind::Either { .. })) {
            // The slots of the row: the types, `more`, the reference.
            let reference = home.b + home.arity() - 1;
            self.st.rows_open.parts[known].chain = self.c.g.lists[reference as usize];
        }
        Ok(())
    }

    /// `mkfield l f` (compiler/ml/typetexp.ml:431-441): the closed row of one
    /// tag, whose row variable is a variable. O(types of the tag).
    fn one_tag(&mut self, part: u32) -> Ty {
        self.st.rows_open.order.clear();
        self.st.rows_open.order.push((0, part));
        let more = self.new_var(NONE);
        self.row(true, more, (NONE, Range::default()))
    }

    /// The node of a variant that is left (compiler/ml/typetexp.ml:537-562): a
    /// name of the lower bound that no tag has is `Present_has_no_type`; the
    /// tags in the order of [`RowState::sort`]; the row ends in `Tnil` when it
    /// is static, else in a new variable. 3 steps a tag and the sort.
    pub(super) fn leave_row(&mut self, closed: ClosedFlag, loc: u32) -> Result<Ty, Refusal> {
        let rows = &mut self.st.rows_open;
        let frame = rows.frames.pop().expect("a row is open");
        let (bound, first) = (frame.bound as usize, frame.first as usize);
        let unmet = |part: &&Part| part.kind == PartKind::Bound;
        if let Some(&Part { name, .. }) = rows.parts[bound..first].iter().find(unmet) {
            return Err(self.refused_name(ErrorKind::PresentHasNoType, loc, name));
        }
        rows.sort(first, &self.scopes.names);
        let settled = rows.parts[first..]
            .iter()
            .all(|part| part.kind == PartKind::Tag(RowFieldKind::Present));
        let closed = closed == ClosedFlag::Closed;
        let more = if closed && settled {
            self.extended(ExtraDescriptor::Nil, &[])
        } else {
            self.new_var(NONE)
        };
        let ty = self.row(closed, more, (frame.name, frame.arguments));
        self.st.rows_open.drop_parts(bound);
        Ok(ty)
    }

    /// The variant of the parts in `RowState::order`, at the current level. Its
    /// slots: the types tag by tag, `more`, the arguments of the name; the
    /// reference of an `Either` tag comes after those, and the node has none
    /// (`Checker::open_row`) unless a tag that was written twice has one. 1
    /// step a tag.
    fn row(&mut self, closed: bool, more: Ty, (name, arguments): (u32, Range)) -> Ty {
        let RowState { order, parts, .. } = &self.st.rows_open;
        let values = &self.st.values;
        let c = &mut *self.c;
        let b = c.g.lists.len() as u32;
        let start = c.extras.row_fields.len() as u32;
        let (mut either, mut chained) = (0, false);
        for &(_, part) in order {
            #[cfg(test)]
            super::super::steps::tick();
            let Part { name, types, chain, kind, .. } = parts[part as usize];
            let PartKind::Tag(kind) = kind else {
                unreachable!("a part of a variant is a tag");
            };
            let slots = Range { start: c.g.lists.len() as u32 - b, len: types.len };
            let from = types.start as usize;
            c.g.lists.extend_from_slice(&values[from..from + types.len as usize]);
            let mut link = NONE;
            if matches!(kind, RowFieldKind::Either { .. }) {
                link = either;
                either += 1;
            }
            chained |= chain.0 != NONE;
            c.extras.row_fields.push(RowFieldRow { name: name.0, types: slots, link, kind });
        }
        let slot = c.g.lists.len() as u32 - b;
        c.g.lists.push(more);
        let from = arguments.start as usize;
        c.g.lists.extend_from_within(from..from + arguments.len as usize);
        let published = c.g.lists.len() as u32 - b;
        for field in &mut c.extras.row_fields[start as usize..] {
            if field.link != NONE {
                field.link += published;
            }
        }
        let row = c.extras.variants.len() as u32;
        c.extras.variants.push(VariantRow {
            fields: Range { start, len: order.len() as u32 },
            more: slot,
            name,
            name_arguments: Range { start: slot + 1, len: arguments.len },
            closed,
            fixed: false,
        });
        let a = c.extras.descriptors.len() as u32;
        c.extras.descriptors.push(ExtraDescriptor::Variant(row));
        let level = c.g.level;
        let ty = c.g.push(Node {
            head: TUPLE | EXTENDED | published << 8,
            level,
            a,
            b,
        });
        if chained {
            let b = c.open_row(ty).b;
            for (at, &(_, part)) in order.iter().enumerate() {
                #[cfg(test)]
                super::super::steps::tick();
                let chain = parts[part as usize].chain;
                if chain.0 == NONE {
                    continue;
                }
                let RowFieldRow { types, link, .. } = c.extras.row_fields[start as usize + at];
                let from = (b + types.start) as usize;
                c.g.lists[from..from + types.len as usize].fill(chain);
                c.g.lists[(b + link) as usize] = chain;
            }
        }
        ty
    }

    /// The node of an object that is left (compiler/ml/typetexp.ml:657-674):
    /// its fields in the order of [`RowState::sort`], which GenType reads
    /// (compiler/gentype/translate_type_expr_from_types.ml:518), each with a
    /// mutability cell of its own, then `Tnil`, or a new variable for an open
    /// one. 3 steps a field, two nodes each, and the sort.
    pub(super) fn leave_object(&mut self, closed: ClosedFlag) -> Ty {
        let frame = self.st.rows_open.frames.pop().expect("an object is open");
        let mut rest = match closed {
            ClosedFlag::Closed => self.extended(ExtraDescriptor::Nil, &[]),
            ClosedFlag::Open => self.new_var(NONE),
        };
        self.st.rows_open.sort(frame.first as usize, &self.scopes.names);
        for at in (0..self.st.rows_open.order.len()).rev() {
            #[cfg(test)]
            super::super::steps::tick();
            let (_, part) = self.st.rows_open.order[at];
            let Part { name, types, kind, .. } = self.st.rows_open.parts[part as usize];
            let mutable = kind == PartKind::Field { mutable: true };
            let cell = self.c.g.push(cell_node(mutable));
            let field = ExtraDescriptor::Field {
                name: name.0,
                mutability: cell.0,
            };
            let ty = self.st.values[types.start as usize];
            rest = self.extended(field, &[ty, rest]);
        }
        self.st.rows_open.drop_parts(frame.bound as usize);
        self.extended(ExtraDescriptor::Object, &[rest])
    }

    /// O(slots): an extended node at the current level.
    fn extended(&mut self, extra: ExtraDescriptor, slots: &[Ty]) -> Ty {
        let level = self.c.g.level;
        self.c.extended(level, extra, slots)
    }

    /// The name of a tag or a field whose text an expression or a pattern has,
    /// with a text for the kernel. One hash of the text.
    pub(in super::super) fn part_name(&mut self, text: &str) -> Name {
        let name = self.scopes.names.intern(text);
        self.c.extras.names.add(name.0, || text);
        name
    }

    /// `Btype.proxy` (compiler/ml/btype.ml:182-195): the node a name given to a
    /// type goes to, and the one a binder quantifies: for a variant that is not
    /// static its row variable, for an object that does not end in `Tnil` the
    /// node it ends in, else the type itself. One load for a type that is
    /// neither; O(fields) for one that is, 1 step each.
    pub(super) fn proxy(&mut self, ty: Ty) -> Ty {
        let top = self.c.g.repr(ty);
        let node = self.c.g.nodes[top.0 as usize];
        match self.extra(node) {
            Some(ExtraDescriptor::Variant(_)) => {
                let mut settled = true;
                let row = self.c.read_row(node, |_, field| {
                    settled &= !matches!(field.kind, RowFieldKind::Either { .. });
                });
                let (closed, more) = row.expect("a variant");
                if closed && settled { top } else { more }
            }
            Some(ExtraDescriptor::Object) => {
                let mut rest = self.c.g.lists[node.b as usize];
                loop {
                    #[cfg(test)]
                    super::super::steps::tick();
                    let end = self.c.g.repr(rest);
                    let node = self.c.g.nodes[end.0 as usize];
                    match self.extra(node) {
                        Some(ExtraDescriptor::Field { .. }) => {
                            rest = self.c.g.lists[node.b as usize + 1];
                        }
                        Some(ExtraDescriptor::Nil) => return top,
                        _ => return end,
                    }
                }
            }
            _ => top,
        }
    }

    /// The nodes, universal variables and variants made so far. O(1).
    pub(super) fn sizes(&self) -> [usize; 3] {
        let extras = &self.c.extras;
        [self.c.g.nodes.len(), extras.univars as usize, extras.variants.len()]
    }

    /// Whether a row since `before` may end in a universal variable: it made one,
    /// which only a binder does, and a variant. O(1).
    pub(super) fn may_fix(&self, before: [usize; 3]) -> bool {
        let now = self.sizes();
        now[1] != before[1] && now[2] != before[2]
    }

    /// `make_fixed_univars` (compiler/ml/typetexp.ml:677-703) for an annotation
    /// whose nodes are those from `first` on and that made universal variables:
    /// every row that ends in one is fixed, and its `Either` tags are matched.
    /// OCaml looks for the rows below the type; a row that is not below it is
    /// read by nothing. One load a node, and for a variant O(tags), 1 step a
    /// node.
    pub(super) fn fix_univars(&mut self, first: usize) {
        for at in first..self.c.g.nodes.len() {
            #[cfg(test)]
            super::super::steps::tick();
            let node = self.c.g.nodes[at];
            let Some(ExtraDescriptor::Variant(row)) = self.extra(node) else {
                continue;
            };
            let (_, more) = self.c.read_row(node, |_, _| ()).expect("a variant");
            let more = self.c.g.nodes[more.0 as usize];
            if !matches!(self.extra(more), Some(ExtraDescriptor::Univar(_))) {
                continue;
            }
            let c = &mut *self.c;
            let row = &mut c.extras.variants[row as usize];
            row.fixed = true;
            let fields = row.fields.start as usize..(row.fields.start + row.fields.len) as usize;
            for field in &mut c.extras.row_fields[fields] {
                let RowFieldKind::Either { matched, .. } = &mut field.kind else {
                    continue;
                };
                *matched = true;
                if field.link >= node.arity() {
                    continue;
                }
                let mut chain = c.g.lists[(node.b + field.link) as usize];
                loop {
                    let link = c.g.nodes[chain.0 as usize];
                    if link.tag() == VAR || link.a & RES_KIND != RES_EITHER {
                        break;
                    }
                    c.g.write(chain, Node { a: link.a | RES_MATCHED, ..link });
                    chain = c.g.lists[(link.b + link.arity() - 1) as usize];
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<RowFrame>(), 40);
        assert_eq!(std::mem::size_of::<Part>(), 24);
        assert_eq!(std::mem::size_of::<Inherited>(), 12);
    }

    /// Against the growth OCaml's `add` does.
    #[test]
    fn buckets_grow_as_ocamls() {
        let (mut size, mut table) = (0, 32);
        for count in 0..=10_000 {
            if size < count {
                size += 1;
                if size > 2 * table {
                    table *= 2;
                }
            }
            assert_eq!(buckets(count), table as u32, "{count}");
        }
    }

    /// `type t = [#t0 | .. | #t12]`: the tags in the order OCaml's warning 8 names
    /// them in.
    #[test]
    fn tags_are_in_ocamls_order() {
        let (mut names, mut rows) = (NameTable::default(), RowState::default());
        for at in 0..13 {
            let name = names.intern(&format!("t{at}"));
            rows.push(name, Range::default(), PartKind::Bound);
        }
        rows.sort(0, &names);
        let order: Vec<&str> = rows.order.iter().map(|&(_, at)| names.text(rows.parts[at as usize].name)).collect();
        assert_eq!(order.join(" "), "t6 t12 t0 t4 t5 t3 t11 t1 t10 t2 t9 t8 t7");
    }
}
