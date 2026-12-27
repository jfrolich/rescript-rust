//! Tags in patterns and what the end of a match does with them
//! (CHECKER_REWRITE.md, "R6b as designed", decisions 145 to 148).
//!
//! A tag of a pattern has a reference of its own (`Reither (_, _, true, ref
//! None)`), which unifying the pattern's row with another links into that row's.
//! So what became of the tag is read from its own reference, in the links of
//! that chain, and never searched for among the tags of the row.

use super::decl::{MEMBER_ARGS_SHIFT, MEMBER_RESULT, VARIANT, variable};
use super::exhaust::matrix::{RowIs, Tag};
use super::exhaust::{Case, close_variants};
use super::expand::{ABBREV, ALIAS, ExpandMode, OPEN_ROW};
use super::graph::{CONSTR, GENERIC, NONE, Node, TUPLE, Ty, VAR};
use super::name_table::Name;
use super::outside::{Declines, Outside};
use super::pattern::{
    FROM_SPREAD, Pat, PatFlow, PatKind, TAGGED, TYPE_SPREAD, constructor, is_var,
};
use super::rows::{
    FieldRef, FieldRepr, Opened, RES_ABSENT, RES_PRESENT, RowSlot, cell_repr, either_flags, field_repr, ref_node,
};
use super::scope::{BinderKind, Key, Namespace, WarningKind, PATTERN};
use super::segment::{
    EXTENDED, ExtraDescriptor, Range as Slots, RowFieldKind, RowFieldRow, VariantRow,
};
use super::template::RELATIVE;
use super::unify::{Checker, Clash};
use super::walk::{ErrorKind, Walker};
use super::{Declined, Stop};
use crate::intern::StrIdx;
use crate::parse_arena::{LidentIdx, ParseArena, PatIdx, PatList};
use crate::parser::ast::{Label, Loc, PatternDesc};
use crate::parser::longident::Longident;
use crate::types::typecore::{int32_literal_fits_ocaml, is_valid_hash_number};
use smallvec::SmallVec;
use std::ops::Range;

/// A tag of a pattern, a row of `Pats::tags`: 16 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct TagPattern {
    name: u32,
    /// The list slot of its reference.
    slot: u32,
    /// The type of the pattern, a variant.
    ty: Ty,
    /// Where the pattern is.
    loc: u32,
}

/// A match, or a parameter, whose patterns name tags: 16 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Tagged {
    /// The pattern of its first case.
    pat: u32,
    /// Its rows of `Pats::tags`.
    first: u32,
    end: u32,
    /// The copy of the type matched that the patterns were typed against
    /// (`correct_levels`, 4802), or `Ty(NONE)`.
    copy: Ty,
}

/// The tags of a few rows by name, so that a pattern finds its tag without reading
/// the row: n cases of n tags are one pass over the row and not n. A row that is
/// asked for again is read on from where it ended, since a row only gains tags. Kept
/// for the worker. (R6b)
#[derive(Default)]
pub struct RowIndexes {
    /// Patterns that name tags of more types than this in turn read each again.
    rows: [RowIndex; 4],
    next: usize,
    generation: u32,
    /// The last abbreviations whose uses were not expanded.
    expanded: [Expanded; 4],
    next_expanded: usize,
}

/// The use `t<..>` of an abbreviation with the parameters of its declaration,
/// generic, and the row it expands to. Nothing is unified with either.
#[derive(Clone, Copy)]
struct Expanded {
    type_index: u32,
    of: Node,
    /// `Ty(NONE)`: the type is no row whose tags are all given and there.
    row: Ty,
}

const NOT_EXPANDED: Expanded = Expanded {
    type_index: NONE,
    of: Node { head: 0, level: 0, a: 0, b: 0 },
    row: Ty(NONE),
};

impl Default for Expanded {
    fn default() -> Expanded {
        NOT_EXPANDED
    }
}

struct RowIndex {
    /// The variant, or `Ty(NONE)`.
    head: Ty,
    /// What the row ends in, and what its last variant says.
    more: Ty,
    last: VariantRow,
    generation: u32,
    /// By [`Name`].
    tags: Vec<IndexedTag>,
}

/// Valid when it has the generation of its [`RowIndex`].
#[derive(Clone, Copy, Default)]
struct IndexedTag {
    generation: u32,
    /// The row of `Extras::row_fields`, and the variant node it is of.
    field: u32,
    home: u32,
}

const NO_ROW: VariantRow = VariantRow {
    fields: Slots { start: 0, len: 0 },
    more: 0,
    name: NONE,
    name_arguments: Slots { start: 0, len: 0 },
    closed: false,
    fixed: false,
};

impl Default for RowIndex {
    fn default() -> RowIndex {
        RowIndex {
            head: Ty(NONE),
            more: Ty(NONE),
            last: NO_ROW,
            generation: 0,
            tags: Vec::new(),
        }
    }
}

impl RowIndexes {
    /// The nodes of the unit are gone. O(1).
    pub fn reset(&mut self) {
        for row in &mut self.rows {
            row.head = Ty(NONE);
        }
        self.expanded = [NOT_EXPANDED; 4];
    }

    /// The index of the variant `head` as it is now. 1 step a tag not read before,
    /// and one for the call.
    fn of(&mut self, c: &mut Checker, head: Ty) -> &RowIndex {
        #[cfg(test)]
        super::steps::tick();
        let known = self.rows.iter().position(|row| row.head == head);
        let at = known.unwrap_or(self.next);
        if known.is_none() {
            self.next = (self.next + 1) % self.rows.len();
            self.generation = self.generation.checked_add(1).unwrap_or_else(|| {
                self.rows.iter_mut().for_each(|row| *row = RowIndex::default());
                1
            });
            let row = &mut self.rows[at];
            (row.head, row.more, row.generation) = (head, head, self.generation);
        }
        let row = &mut self.rows[at];
        loop {
            row.more = c.g.repr(row.more);
            if !c.is_variant(c.g.nodes[row.more.0 as usize]) {
                return row;
            }
            let node = c.open_row(row.more);
            let ExtraDescriptor::Variant(at) = c.extras.descriptors[node.a as usize] else {
                unreachable!("a variant");
            };
            row.last = c.extras.variants[at as usize];
            let fields = row.last.fields;
            for field in fields.start..fields.start + fields.len {
                #[cfg(test)]
                super::steps::tick();
                let name = c.extras.row_fields[field as usize].name as usize;
                if name >= row.tags.len() {
                    row.tags.resize(name + 1, IndexedTag::default());
                }
                if row.tags[name].generation != row.generation {
                    row.tags[name] = IndexedTag {
                        generation: row.generation,
                        field,
                        home: row.more.0,
                    };
                }
            }
            row.more = c.g.lists[(node.b + row.last.more) as usize];
        }
    }
}

/// What the instances of a type can differ in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Varies {
    Nothing,
    /// The tags its open rows gain.
    Rows,
    Types,
}

/// How the types of a pattern are taken from the type matched (4799-4802).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Taken {
    /// `instance env`.
    Whole,
    /// `instance ~partial:false`: without the tags no pattern has named yet.
    Opened,
}

/// A constructor of a `...t`.
#[derive(Clone, Copy)]
struct Spread {
    name: Name,
    constant: bool,
    /// Where its pattern is.
    place: u32,
    binds: BinderKind,
}

/// What can be done to the row a tag is in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct RowState {
    closed: bool,
    fixed: bool,
}

impl Checker {
    /// What the tag whose reference is at `slot` is now. O(its chain).
    fn tag_at(&self, slot: u32) -> FieldRepr {
        field_repr(&self.g, slot, 1, one_reference())
    }

    /// The variant `ty` is: its node, not a link, or `None`. One head expansion.
    fn variant_of(&mut self, ty: Ty) -> Option<Ty> {
        let head = self.expand_head(ty, ExpandMode::Safe).unwrap_or(ty);
        let head = self.g.repr(head);
        self.is_variant(self.g.nodes[head.0 as usize]).then_some(head)
    }

    /// `row_of_pat` (compiler/ml/parmatch.ml:905): the tags of the variant `ty` as
    /// they are now, pushed on `out`. O(tags and chains), 1 step a tag.
    pub fn tags_of(&mut self, ty: Ty, out: &mut Vec<Tag>) -> RowIs {
        let head = self.variant_of(ty).expect("the type of a tag");
        let node = self.g.nodes[head.0 as usize];
        self.read_row(node, |number, field| {
            out.push(Tag {
                number,
                constant: match field.kind {
                    RowFieldKind::Either { constant, .. } => constant,
                    RowFieldKind::Present | RowFieldKind::Absent => field.first.0 == NONE,
                },
                unmatched: matches!(field.kind, RowFieldKind::Either { matched: false, .. }),
                absent: field.kind == RowFieldKind::Absent,
            });
        });
        let (row, _, more) = self.end_of_row(node);
        RowIs {
            closed: row.closed,
            fixed: self.row_is_fixed(row, more),
        }
    }

    /// `close_variant` (compiler/ml/parmatch.ml:879-900) of the row of `ty`: the
    /// tags no pattern names are absent, and no other can come. O(tags and
    /// chains), 1 step a tag, one node and one unification.
    pub fn close_variant(&mut self, outside: &mut dyn Outside, ty: Ty) {
        let head = self.variant_of(ty).expect("the type of a tag");
        let node = self.open_row(head);
        let from = self.extras.row_scratch.len();
        let (last, more) = self.flatten_row(node);
        let mut dropped = false;
        for at in from..self.extras.row_scratch.len() {
            let field = self.field_now_at(at);
            if matches!(field.kind, RowFieldKind::Either { matched: false, .. }) {
                let holders = self.resolve(field.end, RES_ABSENT, Ty(NONE));
                self.settle(holders, RES_ABSENT);
                dropped = true;
            }
        }
        self.extras.row_scratch.truncate(from);
        let home = match last.0 {
            NONE => *node,
            last => self.g.nodes[last as usize],
        };
        let (mut row, ..) = self.end_of_row(home);
        if row.closed && !(dropped && row.name != NONE) {
            return;
        }
        if dropped {
            row.name = NONE;
            row.name_arguments = Slots::default();
        }
        let rest = variable(&mut self.g);
        self.g.nodes[rest.0 as usize].level = GENERIC;
        let closed = self.build_variant(from..from, rest, true, row.fixed, (row, home.b));
        let unified = self.unify(outside, more, closed);
        debug_assert!(unified.is_ok(), "this unification cannot fail (889)");
    }

    /// `Tvariant {row with row_closed = false; row_more = newvar ()}` at the
    /// current level (673-675), for the static variant `ty`, whose row is one
    /// node or a chain. O(tags), 2 steps a tag.
    pub fn open_copy(&mut self, ty: Ty) -> Ty {
        let head = self.variant_of(ty).expect("a static variant");
        let node = self.open_row(head);
        let from = self.extras.row_scratch.len();
        let (last, _) = self.flatten_row(node);
        let fields = from..self.extras.row_scratch.len();
        let home = match last.0 {
            NONE => *node,
            last => self.g.nodes[last as usize],
        };
        let (row, ..) = self.end_of_row(home);
        let more = variable(&mut self.g);
        let open = self.build_variant(fields, more, false, row.fixed, (row, home.b));
        self.extras.row_scratch.truncate(from);
        self.g.nodes[open.0 as usize].level = self.g.level;
        open
    }

    /// The type of the pattern `#...t` (`build_or_pat`, 667-706), `ty` being the
    /// constructor `t`: an open row, named `t`, of the tags `t` has, each named
    /// by the pattern. The row's node, opened, and its first row field; `None`
    /// when `t` is no static variant or has no tag. O(tags and chains), 2 steps a
    /// tag.
    fn row_of_type(&mut self, ty: Ty) -> Option<(Ty, u32)> {
        let head = self.variant_of(ty)?;
        let mut tags = Vec::new();
        let mut settled = true;
        let node = self.g.nodes[head.0 as usize];
        let (closed, _) = self.read_row(node, |name, field| match field.kind {
            RowFieldKind::Present => tags.push((name, field.first)),
            RowFieldKind::Either { .. } => settled = false,
            RowFieldKind::Absent => {}
        })?;
        if !closed || !settled || tags.is_empty() {
            return None;
        }
        let start = self.extras.row_fields.len() as u32;
        let types = tags.iter().filter(|(_, ty)| ty.0 != NONE).count() as u32;
        let named = self.g.repr(ty);
        let named = self.g.nodes[named.0 as usize];
        let count = named.arity();
        let (mut slots, mut typed) = (Vec::with_capacity((types + 1 + count) as usize), 0);
        for (at, &(name, ty)) in tags.iter().enumerate() {
            let constant = ty.0 == NONE;
            let own = Slots { start: typed, len: u32::from(!constant) };
            if !constant {
                slots.push(ty);
                typed += 1;
            }
            self.extras.row_fields.push(RowFieldRow {
                name,
                types: own,
                link: types + 1 + count + at as u32,
                kind: RowFieldKind::Either { constant, matched: true },
            });
        }
        slots.push(variable(&mut self.g));
        let arguments = (named.b + 1) as usize;
        slots.extend_from_slice(&self.g.lists[arguments..arguments + count as usize]);
        let row = self.extras.variants.len() as u32;
        self.extras.variants.push(VariantRow {
            fields: Slots { start, len: tags.len() as u32 },
            more: types,
            name: named.a,
            name_arguments: Slots { start: types + 1, len: count },
            closed: false,
            fixed: false,
        });
        let level = self.g.level;
        let ty = self.extended(level, ExtraDescriptor::Variant(row), &slots);
        self.open_row(ty);
        Some((ty, start))
    }

    /// `unify` of the row of one tag that [`Checker::matched_tag_row`] made, whose
    /// node is `home`, with `expected`, for the ordinary case: a variant that is not
    /// fixed, whose tag agrees or which can gain it. What `unify_row`
    /// (compiler/ml/ctype.ml:2534-2637) leaves then is written at once: the tag's
    /// reference leads to what the row has (`unify_row_field`, 2639-2726), or the row
    /// ends in the tag (`set_more`, 2588-2615). `None`, with nothing written: the
    /// general way has the answer, a clash among others.
    ///
    /// O(1), the index and the lowering of a type of the tag, where `unify_row` reads
    /// and sorts both rows; [`Checker::tag_of_use`] for a type that was not
    /// expanded yet.
    fn unify_tag(
        &mut self,
        outside: &mut dyn Outside,
        indexes: &mut RowIndexes,
        (name, slot, payload): (u32, u32, Ty),
        home: Opened,
        expected: Ty,
    ) -> Option<Result<(), Clash>> {
        // An index is not told what a speculation takes back.
        if self.gadt != 0 || self.g.speculation_depth != 0 {
            return None;
        }
        let constant = payload.0 == NONE;
        let expected = self.g.repr(expected);
        if self.g.nodes[expected.0 as usize].level <= self.g.level
            && let Some(argument) = self.tag_of_use(outside, indexes, name, constant, expected)
        {
            let own = self.tag_at(slot).end;
            let holders = self.resolve(own, RES_PRESENT, argument);
            if !constant {
                if let Err(clash) = self.unify(outside, payload, argument) {
                    return Some(Err(clash));
                }
                self.settle(holders, RES_PRESENT);
            }
            return Some(Ok(()));
        }
        let head = self.variant_of(expected)?;
        if self.g.nodes[head.0 as usize].level > self.g.level {
            return None;
        }
        let index = indexes.of(self, head);
        let (more, last) = (index.more, index.last);
        let found = index.tags.get(name as usize).copied();
        let found = found.filter(|tag| tag.generation == index.generation);
        let end = self.g.nodes[more.0 as usize];
        let open = end.tag() == VAR && end.level <= self.g.level;
        if last.fixed || !open && !(last.closed && self.is_nil(end)) {
            return None;
        }
        let level = end.level.min(self.g.level);
        let Some(tag) = found else {
            if last.closed || !open || last.name != NONE {
                return None;
            }
            let ExtraDescriptor::Variant(row) = self.extras.descriptors[home.a as usize] else {
                unreachable!("a variant");
            };
            let at = self.extras.variants[row as usize].fields.start;
            let scratch = self.extras.row_scratch.len();
            self.extras.row_scratch.push(FieldRef { name, at, ty: Ty(home.b) });
            let rest = self.g.push(Node { head: VAR, level, a: NONE, b: 0 });
            let top = self.g.nodes[head.0 as usize];
            let gained =
                self.set_more(last, top, more, false, scratch..scratch + 1, rest, false, (NO_ROW, 0), false);
            self.extras.row_scratch.truncate(scratch);
            return Some(gained.map(|_| ()));
        };
        let node = self.g.nodes[tag.home as usize];
        let field = field_repr(&self.g, node.b, node.arity(), self.extras.row_fields[tag.field as usize]);
        let own = self.tag_at(slot).end;
        match field.kind {
            RowFieldKind::Absent => None,
            // The end of a closed row that is all there would become `Tnil`
            // (2626-2632), which only the general way asks.
            RowFieldKind::Present if constant != (field.first.0 == NONE) || last.closed && open => None,
            RowFieldKind::Present => {
                let holders = self.resolve(own, RES_PRESENT, field.first);
                if !constant {
                    let fits = self.lower(field.first, level);
                    if let Err(clash) =
                        fits.and_then(|()| self.unify(outside, payload, field.first))
                    {
                        return Some(Err(clash));
                    }
                    self.settle(holders, RES_PRESENT);
                }
                Some(Ok(()))
            }
            RowFieldKind::Either { constant: other, matched } => {
                if constant != other || field.types != u32::from(!constant) {
                    return None;
                }
                if !constant && let Err(clash) = self.unify(outside, payload, field.first) {
                    return Some(Err(clash));
                }
                let flags = either_flags(constant, true);
                let none = self.extras.row_scratch.len();
                let mut shared = field.end;
                if !matched {
                    shared = self.g.push(ref_node(level, NONE));
                    self.resolve_either(field.end, flags, none..none, shared);
                }
                self.resolve_either(own, flags, none..none, shared);
                Some(Ok(()))
            }
        }
    }

    /// What a tag of a counterexample (`Walker::possible`) is in the variant `ty`,
    /// when the row has it and nothing was written that an open speculation can take
    /// back, so that the index stays right after it: the type its argument is typed
    /// against, `Ty(NONE)` for one that has none. Unifying the two rows
    /// would write no more than that the tag is matched, which is undone. `None`:
    /// the general way has the answer.
    ///
    /// `variable` was made for the argument: as rows are passive there, the types of
    /// a tag that may be absent are not unified with it (compiler/ml/ctype.ml:
    /// 2658-2704). O(1) and the index, where the unification reads the row.
    pub fn known_tag(
        &mut self,
        outside: &mut dyn Outside,
        indexes: &mut RowIndexes,
        (name, variable): (u32, Ty),
        ty: Ty,
    ) -> Option<Ty> {
        if self.gadt != 0 {
            return None;
        }
        // What it reads is never written, so that no speculation matters.
        if let Some(argument) = self.tag_of_use(outside, indexes, name, variable.0 == NONE, ty) {
            return Some(argument);
        }
        if !self.g.trail.is_empty() {
            return None;
        }
        let head = self.variant_of(ty)?;
        let index = indexes.of(self, head);
        let fixed = index.last.fixed;
        let tag = *index.tags.get(name as usize)?;
        if tag.generation != index.generation {
            return None;
        }
        let node = self.g.nodes[tag.home as usize];
        let field = field_repr(&self.g, node.b, node.arity(), self.extras.row_fields[tag.field as usize]);
        let constant = variable.0 == NONE;
        match field.kind {
            RowFieldKind::Present if constant == (field.first.0 == NONE) => Some(field.first),
            RowFieldKind::Either { constant: true, .. } if constant && field.types == 0 => Some(variable),
            RowFieldKind::Either { constant: false, .. } if !constant && !fixed => Some(variable),
            _ => None,
        }
    }

    /// The argument that the tag `name` has in `ty`, a use `t<..>` of an abbreviation
    /// of a closed row that nothing expanded yet; `Ty(NONE)` for a `constant` one.
    /// `None`: the general way has the answer.
    ///
    /// Each case of a match on a generic `t<'a>` has an instance of its own (4850),
    /// a node; its expansion has all the tags. So the tag is looked up in one
    /// expansion, and its argument alone is copied, with the parameters of that
    /// expansion: they are bound to the arguments of `ty`, as `subst` does
    /// (compiler/ml/ctype.ml:1121-1132), whatever a constraint makes of them.
    ///
    /// 1 step, one a parameter, and the copy of one argument; the first time for
    /// a type, its expansion and index.
    fn tag_of_use(
        &mut self,
        outside: &mut dyn Outside,
        indexes: &mut RowIndexes,
        name: u32,
        constant: bool,
        ty: Ty,
    ) -> Option<Ty> {
        #[cfg(test)]
        super::steps::tick();
        let ty = self.g.repr(ty);
        let node = self.g.nodes[ty.0 as usize];
        if node.tag() != CONSTR
            || node.arity() == 0
            || self.types.info(node.a).flags & (ABBREV | ALIAS) != ABBREV
            || self.find_expansion(ty, false).0 != NONE
        {
            return None;
        }
        let known = indexes.expanded.iter().find(|known| known.type_index == node.a);
        let known = match known {
            Some(&known) => known,
            // An undone speculation would take its nodes back. The patterns were
            // typed before one asks here, so the type is known then.
            None if self.g.speculation_depth != 0 => return None,
            None => self.expand_one_use(indexes, node),
        };
        if known.row.0 == NONE {
            return None;
        }
        let index = indexes.of(self, known.row);
        let tag = *index.tags.get(name as usize)?;
        if tag.generation != index.generation {
            return None;
        }
        let home = self.g.nodes[tag.home as usize];
        let row = self.extras.row_fields[tag.field as usize];
        let argument = field_repr(&self.g, home.b, home.arity(), row).first;
        if constant != (argument.0 == NONE) {
            return None;
        }
        if constant {
            return Some(argument);
        }
        // One node of all of them, so that they are one copy.
        let b = self.g.lists.len() as u32;
        self.g.lists.push(argument);
        for at in 1..=node.arity() {
            #[cfg(test)]
            super::steps::tick();
            let parameter = self.g.lists[(known.of.b + at) as usize];
            self.g.lists.push(parameter);
        }
        let head = TUPLE | (node.arity() + 1) << 8;
        let all = self.g.push(Node { head, level: GENERIC, a: NONE, b });
        let level = std::mem::replace(&mut self.g.level, node.level);
        let copy = self.copy(all);
        self.g.level = level;
        let first = self.g.nodes[copy.0 as usize].b;
        for at in 1..=node.arity() {
            let parameter = self.g.repr(self.g.lists[(first + at) as usize]);
            let given = self.g.repr(self.g.lists[(node.b + at) as usize]);
            if self.g.nodes[parameter.0 as usize].tag() == VAR {
                self.g.link(parameter, given);
            } else if self.unify(outside, parameter, given).is_err() {
                // Not of a use that was checked where it is written: its arguments
                // satisfy the constraint. The expansion of the general way unifies
                // the same pairs, so it would clash there too.
                return None;
            }
        }
        Some(self.g.lists[first as usize])
    }

    /// The [`Expanded`] of the type of `node`, kept in `indexes`: the parameters and
    /// the body of its declaration, copied together. Not the expansion of a use with
    /// new variables: with a constraint that is no instance of the type, which
    /// `Checker::project` counts on. One instance of the declaration, the expansions
    /// below it, a generalization and the index.
    #[cold]
    fn expand_one_use(&mut self, indexes: &mut RowIndexes, node: Node) -> Expanded {
        let info = self.types.info(node.a);
        let manifest = self.types.manifests[info.manifest as usize];
        self.g.begin_def();
        let level = self.g.level;
        let base = self.g.nodes.len() as u32;
        self.g.instance(manifest.template);
        let cells = info.flags & OPEN_ROW != 0;
        if self.memo.live != 0 || cells {
            self.link_memorized(base as usize, NONE, cells);
        }
        let relocate = |reference: Ty| match reference.0 & RELATIVE {
            0 => reference,
            _ => Ty(base + (reference.0 & !RELATIVE)),
        };
        let b = self.g.lists.len() as u32;
        self.g.lists.push(Ty(NONE));
        for at in 0..node.arity() {
            #[cfg(test)]
            super::steps::tick();
            let parameter = self.types.roots[(manifest.params + at) as usize];
            self.g.lists.push(relocate(parameter));
        }
        let of = Node { head: CONSTR | node.arity() << 8, level, a: node.a, b };
        let ty = self.g.push(of);
        let row = self.variant_of(relocate(manifest.body));
        self.g.end_def();
        let mut known = Expanded { type_index: node.a, of, row: Ty(NONE) };
        if let Some(row) = row {
            let index = indexes.of(self, row);
            let (more, last) = (index.more, index.last);
            let end = self.g.nodes[more.0 as usize];
            let mut given = last.closed && !last.fixed && self.is_nil(end);
            let head = self.g.nodes[row.0 as usize];
            self.read_row(head, |_, field| given &= field.kind == RowFieldKind::Present);
            if given {
                self.generalize(ty);
                self.generalize(row);
                known.row = row;
            }
        }
        indexes.expanded[indexes.next_expanded] = known;
        indexes.next_expanded = (indexes.next_expanded + 1) % indexes.expanded.len();
        known
    }

    /// Whether `left` and `right`, two uses of one abbreviation, are the same now:
    /// the arguments that its expansion has are unified, and it is not expanded.
    /// `false`, with nothing written: `Checker::unify` has the answer. An argument
    /// that the expansion does not have can differ (`type t<'a> = [#p(int)]`); of one
    /// with a constraint a part can, so that such a type is expanded.
    ///
    /// One unification an argument, where OCaml unifies the expansions, after its look
    /// at the environment (compiler/ml/ctype.ml:1163).
    pub fn unify_uses(&mut self, outside: &mut dyn Outside, left: Ty, right: Ty) -> bool {
        if self.gadt != 0 {
            return false;
        }
        let nodes = [left, right].map(|ty| {
            let ty = self.g.repr(ty);
            self.g.nodes[ty.0 as usize]
        });
        let [left, right] = nodes;
        let same = left.tag() == CONSTR && (left.a, left.arity()) == (right.a, right.arity());
        if !same
            || !(1..=32).contains(&left.arity())
            || self.types.info(left.a).flags & ABBREV == 0
        {
            return false;
        }
        self.check_env();
        let trace = self.trace.len();
        let token = self.g.speculate();
        for at in 0..left.arity() {
            #[cfg(test)]
            super::steps::tick();
            if self.types.constrained(left.a, at) {
                self.restore(token);
                return false;
            }
            if !self.types.may_occur(left.a, at) && !self.types.injective(left.a, at) {
                continue;
            }
            let [left, right] = nodes.map(|node| self.g.lists[(node.b + 1 + at) as usize]);
            if self.unify(outside, left, right).is_err() {
                self.restore(token);
                self.trace.truncate(trace);
                return false;
            }
        }
        self.g.keep(token);
        true
    }

    /// What two instances of `ty` can differ in: with nothing, one is as good as
    /// many. A universal variable, a package and the rest of an object count as
    /// types. And whether unifying two of them looks at the environment
    /// (`Checker::check_env`): a generic constructor with arguments, which each instance
    /// has a node of its own for. 1 step a node, up to the first variable.
    fn varies(&mut self, ty: Ty) -> (Varies, bool) {
        let generation = self.fresh_marks();
        let base = self.g.work.len();
        let mut varies = Varies::Nothing;
        let mut looks = false;
        self.g.work.push(ty);
        while self.g.work.len() > base {
            let ty = self.g.work.pop().expect("above the base");
            let ty = self.g.repr(ty);
            if std::mem::replace(&mut self.marks[ty.0 as usize], generation) == generation {
                continue;
            }
            #[cfg(test)]
            super::steps::tick();
            let node = self.g.nodes[ty.0 as usize];
            looks |= node.level == GENERIC && node.tag() == CONSTR && node.arity() != 0;
            let extra = (node.head & EXTENDED != 0).then(|| self.extras.descriptors[node.a as usize]);
            match extra {
                Some(ExtraDescriptor::Variant(_)) => {
                    let mut work = std::mem::take(&mut self.g.work);
                    let mut open = false;
                    self.each_row_type(node, |ty, slot| {
                        let end = slot == RowSlot::More && self.g.nodes[cell_repr(&self.g, ty).0 as usize].tag() == VAR;
                        match end {
                            true => open = true,
                            false => work.push(ty),
                        }
                    });
                    self.g.work = work;
                    if open {
                        varies = Varies::Rows;
                    }
                    continue;
                }
                Some(ExtraDescriptor::Object | ExtraDescriptor::Field { .. } | ExtraDescriptor::Nil) | None
                    if node.tag() != VAR => {}
                _ => {
                    self.g.work.truncate(base);
                    return (Varies::Types, looks);
                }
            }
            let mut at = 0;
            while let Some(child) = self.child(node, at) {
                self.g.work.push(child);
                at += 1;
            }
        }
        (varies, looks)
    }

    /// Four generations of marks: what is known of a row, by its node.
    /// Amortized O(1), as [`Checker::fresh_marks`].
    fn row_marks(&mut self) -> [u32; 4] {
        std::array::from_fn(|_| self.fresh_marks())
    }

    /// Whether the row of `ty` is closed and fixed, read once for all the
    /// patterns of a type. One head expansion, and the first time the chain of
    /// the row.
    fn row_state(&mut self, ty: Ty, marks: &[u32; 4]) -> RowState {
        let head = self.variant_of(ty).expect("the type of a tag");
        // An expansion can have made it after the marks were.
        if self.marks.len() <= head.0 as usize {
            self.marks.resize(self.g.nodes.len(), 0);
        }
        let mark = self.marks[head.0 as usize];
        let known = marks.iter().position(|&each| each == mark);
        let at = known.unwrap_or_else(|| {
            let (row, _, more) = self.end_of_row(self.g.nodes[head.0 as usize]);
            let at = usize::from(row.closed) | usize::from(self.row_is_fixed(row, more)) << 1;
            self.marks[head.0 as usize] = marks[at];
            at
        });
        RowState {
            closed: at & 1 != 0,
            fixed: at & 2 != 0,
        }
    }
}

/// A field read through the reference at the slot it is asked for with. While
/// nothing is linked to a reference its tag has no argument: `Checker::open_row`
/// puts the types of one that has in front of it.
fn one_reference() -> RowFieldRow {
    RowFieldRow {
        name: NONE,
        types: Slots::default(),
        link: 0,
        kind: RowFieldKind::Either { constant: true, matched: true },
    }
}

impl<'a> Walker<'a> {
    // ----- The patterns -----

    /// `Ppat_variant` (1625-1665) up to its first argument: its row is unified with
    /// the type expected first. Slots: the row of `Pats::tags`; the type of the
    /// tuple nobody wrote ([`NONE`] when there is none); a part each. Its frame
    /// is pushed.
    ///
    /// Cost: a hash of the tag, one unification, and for several arguments
    /// [`Walker::tuple_types`].
    pub(super) fn enter_tag_pattern(
        &mut self,
        (tag, arguments): &(Label, Loc<PatList>),
        expected: Ty,
        loc: u32,
    ) -> Result<PatFlow, Stop> {
        // `check_polyvar_name` (374-378).
        if is_valid_hash_number(tag) && !int32_literal_fits_ocaml(tag) {
            return Err(self.refuse(ErrorKind::PolyvarLiteralOverflow, loc, NONE));
        }
        let name = self.annot.part_name(tag).0;
        let parts = self.annot.arena.pat_list(arguments.txt);
        let payload = match parts {
            [] => Ty(NONE),
            _ => variable(&mut self.annot.c.g),
        };
        let c = &mut *self.annot.c;
        let row = c.matched_tag_row(name, payload);
        // The reference is the last slot, once there is one. It is read before
        // the unification, which can make the node a link.
        let home = c.open_row(row);
        let slot = home.b + home.arity() - 1;
        c.unify_tag(&mut Declines, &mut self.w.pats.indexes, (name, slot, payload), home, expected)
            .unwrap_or_else(|| c.unify(&mut Declines, row, expected))
            .map_err(|_clash| self.pattern_clash(loc))?;
        let entry = self.w.pats.tags.len() as u32;
        self.w.pats.tags.push(TagPattern {
            name,
            slot,
            ty: expected,
            loc,
        });
        match parts {
            [] => self.w.values.extend_from_slice(&[entry, NONE]),
            [_] => self.w.values.extend_from_slice(&[entry, NONE, payload.0]),
            _ => {
                self.w.values.extend_from_slice(&[entry, payload.0]);
                let level = self.annot.c.g.level;
                self.tuple_types(parts.len(), payload, level)
                    .map_err(|_clash| self.pattern_clash(arguments.loc.0))?;
            }
        }
        self.next_part()
    }

    /// The row of the pool of the tag `entry` of `Pats::tags`, its argument the
    /// pattern `part` or [`NONE`]. O(1).
    pub(super) fn tagged_row(&mut self, entry: u32, part: u32, ty: Ty, loc: u32) -> u32 {
        let pats = &mut self.w.pats;
        pats.lists.push(entry);
        let first = pats.lists.len() as u32;
        if part != NONE {
            pats.lists.push(part);
        }
        let name = pats.tags[entry as usize].name;
        let row = Pat {
            kind: PatKind::Variant,
            flags: TAGGED,
            len: u16::from(part != NONE),
            a: name,
            first,
            ty,
        };
        pats.push(row, loc)
    }

    /// `#...t` (1870-1880, `build_or_pat` 659-736): the pool index of an
    /// or-pattern of the tags of `t`, which has the first of them outermost, and
    /// what the path `t` is. The patterns in it have no place in the source.
    ///
    /// Cost: the search of the type, its expansion, 4 steps a tag, and one
    /// unification.
    pub(super) fn type_pattern(
        &mut self,
        lid: &Loc<LidentIdx>,
        expected: Ty,
        loc: u32,
    ) -> Result<(u32, u32), Stop> {
        let path = self.annot.arena.get_longident(lid.txt);
        let (resolved, type_index) = self.annot.find_type(path, lid.loc.0)?;
        let arity = self.annot.c.types.info(type_index).arity;
        let g = &mut self.annot.c.g;
        let arguments: Vec<Ty> = (0..arity).map(|_| variable(g)).collect();
        let named = constructor(g, type_index, &arguments);
        let Some((ty, field)) = self.annot.c.row_of_type(named) else {
            return Err(self.refuse(ErrorKind::NotAVariantType, lid.loc.0, NONE));
        };
        let home = self.annot.c.g.nodes[ty.0 as usize];
        let ExtraDescriptor::Variant(row) = self.annot.c.extras.descriptors[home.a as usize] else {
            unreachable!("a variant");
        };
        let count = self.annot.c.extras.variants[row as usize].fields.len;
        self.unify(ty, expected)
            .map_err(|_clash| self.pattern_clash(loc))?;
        let first = self.w.pats.tags.len() as u32;
        for at in field..field + count {
            #[cfg(test)]
            super::steps::tick();
            let RowFieldRow { name, link, .. } = self.annot.c.extras.row_fields[at as usize];
            self.w.pats.tags.push(TagPattern {
                name,
                slot: home.b + link,
                ty: expected,
                loc,
            });
        }
        // The last tag is innermost, so it is made first.
        let mut whole = NONE;
        for at in (0..count).rev() {
            #[cfg(test)]
            super::steps::tick();
            let types = self.annot.c.extras.row_fields[(field + at) as usize].types;
            let entry = first + at;
            let part = match types.len {
                0 => NONE,
                _ => {
                    // The first type of the chain is the tag's own.
                    let slot = self.w.pats.tags[entry as usize].slot;
                    let argument = self.annot.c.tag_at(slot).first;
                    self.row(PatKind::Any, 0, NONE, NONE, 0, argument, NONE)
                }
            };
            let tag = self.tagged_row(entry, part, expected, NONE);
            whole = match whole {
                NONE => tag,
                below => self.either(tag, below, 0, expected, NONE),
            };
        }
        // The or-pattern, or the one tag, stands where `#...t` does.
        self.w.pats.locs[whole as usize] = loc;
        let root = &mut self.w.pats.rows[whole as usize];
        if root.kind == PatKind::Or {
            root.flags = TYPE_SPREAD;
            root.a = named.0;
        }
        Ok((whole, resolved))
    }

    /// O(1): the or-pattern of two patterns of the pool.
    fn either(&mut self, left: u32, right: u32, flags: u8, ty: Ty, loc: u32) -> u32 {
        let first = self.w.pats.lists.len() as u32;
        self.w.pats.lists.extend_from_slice(&[left, right]);
        self.row(PatKind::Or, flags, NONE, first, 2, ty, loc)
    }

    /// `...t` for a variant `t` (`build_ppat_or_for_variant_spread`, 738-800): the
    /// pool index of an or-pattern of its constructors, looked for by name in
    /// the type expected, the last of them typed first and innermost; and `t`.
    ///
    /// Cost: the search of the type, `Checker::subtype`, and a constructor's
    /// pattern each.
    pub(super) fn spread_pattern(
        &mut self,
        lid: &Loc<LidentIdx>,
        place: u32,
        expected: Ty,
        binds: BinderKind,
    ) -> Result<(u32, Ty), Stop> {
        let loc = lid.loc.0;
        let path = self.annot.arena.get_longident(lid.txt);
        let (_, owner) = self.annot.find_type(path, loc)?;
        let run = self.members_of(owner);
        if run.kind != VARIANT {
            return Err(self.refuse(ErrorKind::NotAVariantType, loc, NONE));
        }
        if self.annot.c.types.info(owner).arity != 0 {
            return Err(self.refuse(ErrorKind::TypeParamsNotSupported, loc, NONE));
        }
        let ty = constructor(&mut self.annot.c.g, owner, &[]);
        self.annot.c.g.nodes[ty.0 as usize].level = GENERIC;
        self.is_subtype(loc, ty, expected, None)?;
        // Without a constructor it is typed like `#...t` (1866-1870).
        if run.len == 0 {
            return Err(self.refuse(ErrorKind::NotAVariantType, loc, NONE));
        }
        let mut whole = NONE;
        for position in (0..run.len).rev() {
            #[cfg(test)]
            super::steps::tick();
            let spread = Spread {
                name: self.member_name(owner, position),
                constant: self.arity(owner, position) == 0,
                // The root is where the spread is, the rest at its name (763-769).
                place: if run.len == 1 { place } else { loc },
                binds,
            };
            let part = self.spread_constructor(spread, expected, loc)?;
            whole = match whole {
                NONE => part,
                before => self.either(before, part, FROM_SPREAD, expected, loc),
            };
        }
        // The root stands for what is written (766-769).
        let root = &mut self.w.pats.rows[whole as usize];
        if root.kind == PatKind::Or {
            root.flags = 0;
        }
        Ok((whole, ty))
    }

    /// One constructor of `...t`: `C`, or `C(_)` when it has arguments. One
    /// [`Walker::construct_types`].
    fn spread_constructor(&mut self, spread: Spread, expected: Ty, loc: u32) -> Result<u32, Stop> {
        let member = self.constructor_named(spread.name, expected, PATTERN, [loc, spread.place])?;
        let flags = self.decls.members[member as usize].flags;
        // `...t` alone does not make a match one on a GADT (`contains_gadt`, 2372). `t`
        // has no parameters, so the result a constructor states is `t` and brings no
        // equation; and what one holds is not named, so its existentials are variables here.
        if flags & MEMBER_RESULT != 0 {
            if !self.w.stated_matches {
                return Err(Stop::Declined(Declined::GadtMatch));
            }
            if spread.binds == BinderKind::Let
                && !self.annot.c.in_arm()
                && self.has_existentials(member)
            {
                return Err(self.refuse(ErrorKind::UnexpectedExistential, spread.place, NONE));
            }
        }
        let arity = (flags >> MEMBER_ARGS_SHIFT) as usize;
        if spread.constant && arity != 0 {
            return Err(self.refuse(ErrorKind::ConstructorArityMismatch, spread.place, 0));
        }
        if !spread.constant && arity == 0 {
            self.warn(WarningKind::WildcardOfConstant, loc, NONE);
        }
        let slots = self.w.values.len();
        self.construct_types(member, expected)
            .map_err(|_clash| self.pattern_clash(spread.place))?;
        for at in slots..self.w.values.len() {
            let ty = Ty(self.w.values[at]);
            self.w.values[at] = self.row(PatKind::Any, 0, NONE, NONE, 0, ty, loc);
        }
        let first = self.children(slots);
        self.w.values.truncate(slots);
        Ok(self.row(
            PatKind::Construct,
            FROM_SPREAD,
            member,
            first,
            arity,
            expected,
            spread.place,
        ))
    }

    // ----- The end of the patterns of a match -----

    /// The type matched as the patterns are typed against it, and how each takes
    /// it (4799-4802, 4052-4060): a copy when a pattern names a tag and the type
    /// has one that may still be absent.
    ///
    /// One load for a unit without a variant; else 1 step a pattern, and for
    /// patterns that name a tag `Checker::contains_variant_either`.
    pub fn type_to_take(&mut self, patterns: impl Iterator<Item = PatIdx>, matched: Ty) -> (Ty, Taken) {
        if self.annot.c.extras.variants.is_empty()
            || !any_pattern(self.annot.arena, patterns, &mut self.w.pats.work, |pattern, _| {
                matches!(pattern, PatternDesc::Ppat_variant(_) | PatternDesc::Ppat_type(_))
            })
            || !self.annot.c.contains_variant_either(matched)
        {
            return (matched, Taken::Whole);
        }
        (self.annot.c.duplicate_type(matched), Taken::Opened)
    }

    /// `contains_gadt` (compiler/ml/typecore.ml:2372-2388) of names without a path:
    /// some constructor in scope with a name written in `pattern` states its result,
    /// also when another is chosen. A `let` with one is a `switch` (2675-2699).
    ///
    /// 1 step a pattern, and one a candidate of a name that some constructor of the
    /// worker's units states a result under ([`Scopes::may_state_result`]). (R6c)
    pub fn names_stated(&mut self, pattern: PatIdx) -> bool {
        let arena = self.annot.arena;
        let names = std::cell::RefCell::new(SmallVec::<[StrIdx; 2]>::new());
        let mut work = std::mem::take(&mut self.w.pats.work);
        any_pattern(arena, std::iter::once(pattern), &mut work, |pattern, _| {
            if let PatternDesc::Ppat_construct(lid, _) = pattern
                && let Longident::Lident(name) = arena.get_longident(lid.txt)
            {
                names.borrow_mut().push(*name);
            }
            false
        });
        self.w.pats.work = work;
        // The names have no path, and what they are is asked of its modules.
        self.annot.st.modules.clear();
        names.into_inner().into_iter().any(|name| {
            let name = self
                .annot
                .st
                .strs
                .name(arena, &mut self.annot.scopes.names, name);
            if !self.annot.scopes.may_state_result(name) {
                return false;
            }
            let key = Key::new(name, Namespace::Constructor);
            let mut candidates = self.annot.scopes.candidates_of(None, key);
            while let Some(found) = self.annot.scopes.next_candidate(&mut candidates) {
                // An exception states none, and one that cannot be read is met
                // again where it is chosen.
                let member = self
                    .resolve(found)
                    .and_then(|(owner, position)| self.member(owner, position));
                if member.is_ok_and(|at| self.decls.members[at as usize].flags & MEMBER_RESULT != 0)
                {
                    return true;
                }
            }
            false
        })
    }

    /// One type for all of `patterns` where OCaml takes one each (4850): when two
    /// instances can differ in nothing, or in the tags their rows gain and no tag
    /// has an argument. They are made one after the patterns are typed (4860-4869).
    /// `None`: one each.
    ///
    /// Also one each when a pattern can name a type: that links the instance to the
    /// name, and what later cases take from it. In
    /// `switch (1, "b") { | (_: couple) => 7 | ('a', _) => 1 | (x, _) => x }` the `x`
    /// is an `int`; of the instance that is `couple`'s, `'a'` would make it a `char`.
    /// A constructor or a field names the type of its path, which can be a second one
    /// of the same type, and a constant its own.
    ///
    /// And when an or-pattern binds a variable, which makes two parts of the instance
    /// one: with `q: ([> #a(int)], [> #b])` and a case `(x, _) | (_, x)`, a later
    /// `(_, #a)` would be refused at the `#a`, and not where the cases are unified. A
    /// type without rows can have two names for a part, which would become one.
    ///
    /// Else a pattern would see what the cases before it say of its type. With
    /// `type u = A | B`, `type w = A | C` and `t<'a> = [#p('a) | #q('a)]` the cases
    /// `#p(B)` and `#q(A)` on a generic `t<'a>` are refused: nothing says what the
    /// type of `A` is, which is then of `w`. In the instance of the first case it
    /// would be of `u`, and the match accepted.
    ///
    /// With it, whether OCaml's unification of two of them looks at the environment:
    /// `Walker::match_patterns` does that where it leaves the unification out.
    ///
    /// `Checker::varies`, and 1 step a pattern when the type has no variable.
    pub fn take_once(
        &mut self,
        patterns: impl Iterator<Item = PatIdx>,
        matched: Ty,
        taken: Taken,
    ) -> Option<(Ty, bool)> {
        let (varies, looks) = self.annot.c.varies(matched);
        let differs = |pattern: &PatternDesc, in_or: bool| match pattern {
            PatternDesc::Ppat_var(_) | PatternDesc::Ppat_alias(..) => in_or,
            PatternDesc::Ppat_any
            | PatternDesc::Ppat_tuple(_)
            | PatternDesc::Ppat_array(_)
            | PatternDesc::Ppat_or(..) => false,
            PatternDesc::Ppat_variant(tag) => varies == Varies::Rows && !tag.1.txt.is_empty(),
            PatternDesc::Ppat_constant(_)
            | PatternDesc::Ppat_interval(_)
            | PatternDesc::Ppat_construct(..)
            | PatternDesc::Ppat_record(_)
            | PatternDesc::Ppat_dict(_)
            | PatternDesc::Ppat_constraint(_)
            | PatternDesc::Ppat_type(_)
            | PatternDesc::Ppat_variant_spread(_)
            | PatternDesc::Ppat_unpack(_)
            | PatternDesc::Ppat_exception(_)
            | PatternDesc::Ppat_extension(_) => true,
        };
        let one = varies != Varies::Types
            && !any_pattern(self.annot.arena, patterns, &mut self.w.pats.work, differs);
        one.then(|| (self.take(matched, taken), looks))
    }

    /// The type one pattern is typed against (4058, 4850).
    pub fn take(&mut self, matched: Ty, taken: Taken) -> Ty {
        match taken {
            Taken::Whole => self.instance_of(matched),
            Taken::Opened => self.annot.c.instance_partial(matched),
        }
    }

    /// The open arm is left: the variants that the types of its tag patterns are in it, for
    /// the rows from `rows` and the tags from `tags` on. Nothing without a tag; else 1 step
    /// a row and a tag and two head expansions a tag. (R6c)
    pub fn keep_variants(&mut self, rows: usize, tags: usize) {
        if tags == self.w.pats.tags.len() {
            return;
        }
        for at in tags..self.w.pats.tags.len() {
            #[cfg(test)]
            super::steps::tick();
            let ty = self.w.pats.tags[at].ty;
            let variant = self.annot.c.variant_of(ty).expect("the type of a tag");
            self.w.pats.tags[at].ty = variant;
        }
        for at in rows..self.w.pats.rows.len() {
            #[cfg(test)]
            super::steps::tick();
            let Pat { kind, ty, .. } = self.w.pats.rows[at];
            if kind == PatKind::Variant {
                let variant = self.annot.c.variant_of(ty).expect("the type of a tag");
                self.w.pats.variants.push((at as u32, variant));
            }
        }
    }

    /// `pressure_variants` and `finalize_variant` (4070-4073, 4866-4869) for the
    /// patterns of `cases`, whose tags are the rows `tags` of `Pats::tags`: the types are closed where the patterns leave nothing out, then every
    /// tag named is there. O(1) without a tag.
    ///
    /// Cost: `Exhaust::close_variants`, and 1 step a tag with its chain.
    pub fn close_tags(&mut self, cases: Range<u32>, tags: Range<u32>) -> Result<(), Stop> {
        if tags.is_empty() {
            return Ok(());
        }
        close_variants(self, cases)?;
        let marks = self.annot.c.row_marks();
        for at in tags {
            #[cfg(test)]
            super::steps::tick();
            let tag = self.w.pats.tags[at as usize];
            let c = &mut *self.annot.c;
            let field = c.tag_at(tag.slot);
            let RowFieldKind::Either { constant, matched } = field.kind else {
                continue;
            };
            let row = c.row_state(tag.ty, &marks);
            if !row.closed && constant == (field.types == 0) {
                // 517-521. OCaml unifies the argument with every type of the tag:
                // they are one, since a tag of a pattern is matched, and a matched
                // tag has one type (compiler/ml/ctype.ml:2655-2660).
                let holders = c.resolve(field.end, RES_PRESENT, field.first);
                c.settle(holders, RES_PRESENT);
            } else if matched && !row.fixed {
                let level = c.g.nodes[field.end.0 as usize].level;
                let next = c.g.push(ref_node(level, NONE));
                let flags = either_flags(constant, false);
                let none = c.extras.row_scratch.len();
                c.resolve_either(field.end, flags, none..none, next);
            }
        }
        Ok(())
    }


    /// The patterns of a match, whose first is `pat`, have the tags from `first`
    /// on: kept for its checks, with the copy of the type matched. O(1).
    pub fn keep_tags(&mut self, pat: u32, first: u32, (matched, taken): (Ty, Taken)) {
        let end = self.w.pats.tags.len() as u32;
        if first != end {
            debug_assert!(self.w.pats.tagged.last().is_none_or(|last| last.pat < pat));
            self.w.pats.tagged.push(Tagged {
                pat,
                first,
                end,
                copy: match taken {
                    Taken::Whole => Ty(NONE),
                    Taken::Opened => matched,
                },
            });
        }
    }

    /// The match whose first pattern is `pat`, when it names tags. One load in a
    /// unit without one, else O(log matches).
    fn tagged(&self, pat: u32) -> Option<Tagged> {
        let tagged = &self.w.pats.tagged;
        let at = tagged.binary_search_by_key(&pat, |row| row.pat).ok()?;
        Some(tagged[at])
    }

    /// The type a match whose first pattern is `pat` is checked against:
    /// `ty_arg` or its copy (4802, 4911).
    pub fn checked_type(&self, pat: u32, ty: Ty) -> Ty {
        match self.tagged(pat) {
            Some(Tagged { copy, .. }) if copy.0 != NONE => copy,
            _ => ty,
        }
    }

    // ----- The checks -----

    /// `is_absent` (compiler/ml/parmatch.ml:310) of the tag that is the pattern
    /// `pat` of the pool. O(its chain).
    pub fn is_absent(&self, pat: u32) -> bool {
        let row = self.w.pats.rows[pat as usize];
        row.flags & TAGGED != 0 && {
            let entry = self.w.pats.lists[row.first as usize - 1];
            let slot = self.w.pats.tags[entry as usize].slot;
            self.annot.c.tag_at(slot).kind == RowFieldKind::Absent
        }
    }

    /// `check_absent_variant` (2390-2419) of the match whose first case is
    /// `case`, at the end of the unit: a tag its row has no more, and can get no
    /// more, is a clash at the pattern. The two copies OCaml unifies for its
    /// message are not made: a tag that is matched and one that is absent never
    /// unify. 1 step a tag.
    pub fn check_absent(&mut self, case: Case) -> Result<(), Stop> {
        let Some(Tagged { first, end, .. }) = self.tagged(case.pat) else {
            return Ok(());
        };
        for at in first..end {
            #[cfg(test)]
            super::steps::tick();
            let tag = self.w.pats.tags[at as usize];
            let c = &mut *self.annot.c;
            if c.tag_at(tag.slot).kind != RowFieldKind::Absent {
                continue;
            }
            let head = c.variant_of(tag.ty).expect("the type of a tag");
            let node = c.g.nodes[head.0 as usize];
            let mut settled = true;
            c.read_row(node, |_, field| {
                settled &= !matches!(field.kind, RowFieldKind::Either { .. });
            });
            let (row, ..) = c.end_of_row(node);
            if row.fixed || row.closed && settled {
                return Err(self.refuse(ErrorKind::PatternTypeClash, tag.loc, tag.name));
            }
        }
        Ok(())
    }
}

/// Whether `is` holds of any of `patterns` or of a pattern in one, as
/// `contains_polymorphic_variant` (2375-2385) asks of a tag. It is told whether the
/// pattern is below an or-pattern. `work` is scratch, empty before and after. 1 step
/// a pattern up to the first.
pub(super) fn any_pattern(
    arena: &ParseArena,
    patterns: impl Iterator<Item = PatIdx>,
    work: &mut Vec<u32>,
    is: impl Fn(&PatternDesc, bool) -> bool,
) -> bool {
    /// Of a row of `work`: below an or-pattern.
    const IN_OR: u32 = 1 << 31;
    debug_assert!(work.is_empty());
    for root in patterns {
        if is_var(arena, root) {
            continue;
        }
        debug_assert!(root.0 < IN_OR);
        work.push(root.0);
        while let Some(at) = work.pop() {
            #[cfg(test)]
            super::steps::tick();
            let pattern = &arena.get_pat(PatIdx(at & !IN_OR)).ppat_desc;
            let mark = match pattern {
                PatternDesc::Ppat_or(..) => IN_OR,
                _ => at & IN_OR,
            };
            let mut below = |pats: &[PatIdx]| work.extend(pats.iter().map(|pat| pat.0 | mark));
            if is(pattern, at & IN_OR != 0) {
                work.clear();
                return true;
            }
            match pattern {
                PatternDesc::Ppat_variant(tag) => below(arena.pat_list(tag.1.txt)),
                PatternDesc::Ppat_type(_)
                | PatternDesc::Ppat_any
                | PatternDesc::Ppat_var(_)
                | PatternDesc::Ppat_constant(_)
                | PatternDesc::Ppat_interval(_)
                | PatternDesc::Ppat_extension(_)
                | PatternDesc::Ppat_variant_spread(_)
                | PatternDesc::Ppat_unpack(_) => {}
                PatternDesc::Ppat_array(pats) | PatternDesc::Ppat_tuple(pats) => {
                    below(arena.pat_list(*pats));
                }
                PatternDesc::Ppat_construct(_, pats) => below(arena.pat_list(pats.txt)),
                PatternDesc::Ppat_or(left, right) => below(&[*left, *right]),
                PatternDesc::Ppat_exception(pat) | PatternDesc::Ppat_alias(pat, _) => below(&[*pat]),
                PatternDesc::Ppat_constraint(typed) => below(&[typed.0]),
                PatternDesc::Ppat_record(record) => {
                    for field in arena.pat_field_list(record.0) {
                        below(&[field.pat]);
                    }
                }
                PatternDesc::Ppat_dict(entries) => {
                    for entry in entries.iter() {
                        below(&[entry.pdp_pattern]);
                    }
                }
            }
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<TagPattern>(), 16);
        assert_eq!(std::mem::size_of::<Tagged>(), 16);
    }
}
