//! Block projections (THREE_TREES 11.4, "T4e: block projections and dead
//! declarations"): after `let x = [a, f()]`, `x[0]` is `a`, and `x[1]` is the
//! variable `x_1`, which is declared before `x`. What the backend in use does
//! in `Substitute`, `lambda/js_pass_flatten_and_mark_dead.rs` (`subst_map`,
//! js_pass_flatten_and_mark_dead.ml:166-320); and the dead marks of the same
//! pass (`mark_dead_code`, ml:34-165).
//!
//! No walk is made for either. The seal's walk notes each declaration of a
//! block literal where its list closes (`splice::Record`). [`project`] decides
//! what a read of each element becomes and replaces the reads, which it finds
//! through the sites of the variable, before the free lists are settled. The
//! elements with a variable of their own are declared where the replay opens
//! the list (`splice::open_list`), and the replay writes the status of a
//! declaration where it reaches it ([`status`]).
use super::js::{Js, JsxHead, Pools, Read, Replacement};
use super::js_stmt::JsStmt;
use super::names::{Log, ScopeId, ScopeRow};
use super::rest::Fresh;
use super::scope::{Site, VarFacts};
use super::splice::Plan;
use crate::bir::{JsPayload, NodeId, VarFlags, VarId};
use crate::emit::row::{Kind, flag};
use crate::js_ir::op::UsedStats;
use crate::lambda::TagInfo;
use crate::name::Name;

/// The declaration of an immutable block literal. 20 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Block {
    pub(super) var: VarId,
    /// Its declaration has the kind `Alias`.
    pub(super) alias: bool,
    /// Its elements in `Projections::elements`; none for a block whose reads
    /// stay.
    pub(super) first: u32,
    pub(super) len: u32,
    /// The elements with a variable of their own.
    pub(super) own: u32,
}

/// What a read of an element becomes. 8 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Element {
    /// The read stays: a boolean
    /// (js_pass_flatten_and_mark_dead.ml:309, no `Bool`).
    Read,
    /// A copy of the element, a variable or a constant.
    Copy,
    /// The variable the element is declared by, made before the reads are
    /// replaced.
    Own(VarId),
}

/// What the rule did in one unit. Check mode reports it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::Serialize)]
pub(crate) struct Projected {
    /// Declarations of a block literal, one step each.
    pub projected_blocks: usize,
    /// Their elements, one step each, and one per node read below an element
    /// of an alias.
    pub projected_elements: usize,
    /// References to their variables, one step each.
    pub projected_sites: usize,
    /// Functions passed to find where a read stands, nodes passed to find
    /// the JSX tag around it, and fields put in the table of a sparse
    /// record: one step each.
    pub projected_climbed: usize,
    /// Reads that became an element.
    pub projected_reads: usize,
    /// Elements that got a variable of their own.
    pub projected_bound: usize,
}
impl Projected {
    /// All steps. O(1).
    #[cfg(test)]
    pub(crate) fn steps(&self) -> usize {
        self.projected_blocks + self.projected_elements + self.projected_sites + self.projected_climbed
    }
}

/// The tables of the rule, reused by the next unit.
#[derive(Default)]
pub(crate) struct Projections {
    /// One per declaration of a block literal, in the order the lists close.
    pub(super) blocks: Vec<Block>,
    pub(super) elements: Vec<Element>,
    /// Per scope row the block it was last passed for, times two, plus one
    /// when the function stands after its declaration. Empty in a unit
    /// without a recursive block.
    passed: Vec<u32>,
    /// The rows of one climb.
    climb: Vec<u32>,
    /// Per node id whether it stands in a JSX tag that is printed as it is:
    /// `UNKNOWN`, `IN_TAG`, `OUTSIDE`. Empty unless the unit preserves JSX.
    tags: Vec<u8>,
    /// Per position of the block in hand whether an assignment writes it. Empty
    /// for a block nothing writes to, almost every one.
    written: Vec<bool>,
    /// The elements of one sparse record by the name of the field: a name has
    /// no index in it, and its position is that of the type.
    fields: hashbrown::HashTable<u32>,
    hasher: ahash::RandomState,
    spelling: String,
    pub(crate) done: Projected,
}
const UNKNOWN: u8 = 0;
const IN_TAG: u8 = 1;
const OUTSIDE: u8 = 2;

/// Replace the reads of the block literals the unit declares: call it when no
/// statement is moved, rewritten or released any more but by the replay's
/// `splice::open_list` (after `splice::substitute` and `rest::materialize`),
/// and before the free lists are settled.
///
/// Every element of every block is classified before any read is replaced:
/// `y[0]` as an element of `x` is no variable, although it becomes one, so
/// `x` declares `x_0 = y_0`. And only the references that were there before
/// the first replacement are read: `x[0][1]` becomes `y[1]` when `x[0]` is
/// `y`, and that read stays, as in the pass, which does not look at what it
/// put in place.
///
/// Cost: one step per declaration of a block literal, per element and per
/// reference to such a variable; per element with a variable of its own the
/// bytes of its name. For a block of a recursive group the functions around
/// each read, each once per block ([`stands_before`]); in a unit that
/// preserves JSX the owners of each read, each once ([`in_tag`]), and one
/// write per node. O(1) in a unit without such a declaration. Nothing is
/// allocated once the storage has held a unit of this size, but the
/// variables.
pub(crate) fn project<B: JsStmt>(js: &mut B, a: &mut Pools, plan: &mut Plan<B>, mut fresh: Fresh<'_>) {
    let mut storage = std::mem::take(&mut plan.projections);
    storage.done = Projected::default();
    if !storage.blocks.is_empty() {
        storage.elements.clear();
        storage.passed.clear();
        storage.tags.clear();
        for at in 0..storage.blocks.len() {
            storage.classify(js, a, plan, at, &mut fresh);
        }
        let last = a.js_scope.as_ref().expect("lowering scope").sites.len() as u32;
        for at in 0..storage.blocks.len() {
            if storage.blocks[at].len != 0 {
                storage.replace(js, a, at, last);
            }
        }
    }
    plan.projections = storage;
}

impl Projections {
    /// What a read of each element of the block `at` becomes, and a variable
    /// for each element that needs one: `<variable>_<field>`
    /// (`block_substitution_name`). Nothing for a block with one element, for
    /// an alias of constants all the way down, and for one that went with the
    /// function or the branch it stood in. Cost: one step per element, that
    /// of [`deep_constant`] for an alias, and the bytes of the names.
    fn classify<B: JsStmt>(&mut self, js: &mut B, a: &mut Pools, plan: &mut Plan<B>, at: usize, fresh: &mut Fresh<'_>) {
        self.done.projected_blocks += 1;
        let Block { var, alias, .. } = self.blocks[at];
        let first = self.elements.len();
        let made = plan.variables;
        let (elements, done) = (&mut self.elements, &mut self.done);
        let info = js.declared_block(a, var, |js, a, block| {
            let info = js.info_of(a, block).expect("a block literal has a tag");
            let (tag, count) = (a.block_tag(info), js.arity(a, block));
            let logical = match tag {
                TagInfo::Record(_) | TagInfo::RecordInlined(_) => tag.logical_field_count(),
                _ => count as usize,
            };
            let constant = |at| deep_constant(js, a, js.operand(a, block, at), &mut done.projected_elements);
            if logical < 2 || (alias && (0..count).all(constant)) {
                return None;
            }
            elements.extend((0..count).map(|at| element(js, a, js.operand(a, block, at), made)));
            done.projected_elements += count as usize;
            Some(info)
        });
        let Some(Some(info)) = info else { return };
        let home = a.js_scope.as_ref().expect("lowering scope").names.home(var);
        let captured = a.vars.flags(var).0 & VarFlags::CAPTURED;
        let mut own = 0;
        for index in first..self.elements.len() {
            if !matches!(self.elements[index], Element::Own(_)) {
                continue;
            }
            own += 1;
            self.spell(a, fresh.name(a, var), info, index - first);
            let variable = fresh.variable(a, Name::new(&self.spelling));
            a.vars.flags[variable.index()].0 |= captured;
            a.js_scope.as_mut().expect("lowering scope").names.set_home(variable, home);
            self.elements[index] = Element::Own(variable);
        }
        self.done.projected_bound += own;
        let block = &mut self.blocks[at];
        (block.first, block.len, block.own) = (index(first), index(self.elements.len() - first), index(own));
        if own != 0 {
            plan.names_elements(a, var, index(at));
        }
    }

    /// `<name>_<field>` in `spelling`: the field of a module or of a record,
    /// the position of any other element. Cost: the bytes written.
    fn spell(&mut self, a: &Pools, name: Name, info: crate::bir::JsId, index: usize) {
        use std::fmt::Write;
        self.spelling.clear();
        self.spelling.push_str(name.as_str());
        self.spelling.push('_');
        let field = match a.block_tag(info) {
            TagInfo::Module(fields) => fields.get(index).map(String::as_str),
            TagInfo::Record(record) => record.fields.get(index).map(|(field, _)| field.as_str()),
            _ => None,
        };
        match field {
            Some(field) => self.spelling.push_str(field),
            None => write!(self.spelling, "{index}").expect("a string takes every write"),
        }
    }

    /// The reads of the block `at`, among the references recorded before
    /// `last`. One that an assignment writes, `x[0] = v`, is a place and
    /// stays, and so does every read of that position, wherever it stands: the
    /// variable of the element, or its copy, is not what the block holds then
    /// (`Substitute::written`; OCaml writes `a = v`, THREE_TREES 11.4, "forms
    /// where OCaml's program does not run"). So the targets are found first.
    ///
    /// Cost: one step per reference, which is read twice, and what [`project`]
    /// states for a recursive block, for a sparse record and for JSX.
    fn replace<B: JsStmt>(&mut self, js: &mut B, a: &mut Pools, at: usize, last: u32) {
        let Block { var, first, .. } = self.blocks[at];
        let head = a.js_scope.as_ref().expect("lowering scope").site_heads[var.index()];
        let mut sparse = Sparse::Unread;
        self.written.clear();
        let mut next = head;
        while next != 0 {
            let (site, row) = site(a, &mut next, last);
            let Some(row) = row else { continue };
            let reference = row.node.0;
            if js.read_is_target(a, reference)
                && let Some((position, _)) = self.read(js, a, at, &mut sparse, reference)
                && !self.stays(js, a, at, site, row)
            {
                let position = position as usize;
                if self.written.len() <= position {
                    self.written.resize(position + 1, false);
                }
                self.written[position] = true;
            }
        }
        next = head;
        while next != 0 {
            let (site, row) = site(a, &mut next, last);
            self.done.projected_sites += 1;
            let Some(row) = row else { continue };
            let reference = row.node.0;
            let Some((position, element)) = self.read(js, a, at, &mut sparse, reference) else { continue };
            if self.written.get(position as usize) == Some(&true) || js.read_is_target(a, reference) {
                continue;
            }
            let with = match element.map(|element| (element, self.elements[(first + element) as usize])) {
                None => Replacement::Undefined,
                Some((_, Element::Read)) => continue,
                Some((element, Element::Copy)) => Replacement::Element(element),
                Some((_, Element::Own(variable))) => Replacement::Var(variable),
            };
            if !self.stays(js, a, at, site, row) {
                self.done.projected_reads += 1;
                js.replace_read(a, reference, with);
            }
        }
    }

    /// The position that the read around `reference` names in the block `at`,
    /// and the element there: none for a field a sparse record does not write.
    /// `None` when it reads nothing the block has. Cost: O(1), [`sparse`] at
    /// the first read of a field, and [`field`] per read of one of a sparse
    /// record.
    ///
    /// [`sparse`]: Projections::sparse
    /// [`field`]: Projections::field
    fn read<B: JsStmt>(&mut self, js: &B, a: &Pools, at: usize, sparse: &mut Sparse, reference: u32) -> Option<(u32, Option<u32>)> {
        let Block { var, len, .. } = self.blocks[at];
        let read = js.read_of(a, reference)?;
        // The position, whatever the name: a `switch` can read a constructor
        // of another shape (ml:297-317).
        let position = match read {
            Read::Index(index) => index,
            Read::Field(_, position) => position.get()?,
        };
        let position = u32::try_from(position).ok()?;
        let mut element = position;
        if let Read::Field(label, _) = read {
            if *sparse == Sparse::Unread {
                *sparse = self.sparse(js, a, var);
            }
            if let Sparse::Of(count) = *sparse {
                match self.field(js, a, var, label) {
                    None if position < count => return Some((position, None)),
                    found => element = found?,
                }
            }
        }
        (element < len).then_some((position, Some(element)))
    }

    /// Whether the read around the reference `row` is one the pass does not replace:
    /// it stands before the declaration of its block, or in a JSX tag that is
    /// printed. Cost: O(1), [`stands_before`] for a recursive block,
    /// [`in_tag`] in a unit that preserves JSX.
    fn stays<B: JsStmt>(&mut self, js: &B, a: &mut Pools, at: usize, site: u32, row: Site) -> bool {
        let scope = a.js_scope.as_ref().expect("lowering scope");
        let var = self.blocks[at].var;
        if let Some(recursive) = scope.facts[a.vars.j_origin[var.index()].index()].recursive()
            && self.stands_before(a, at, recursive, site, row.row)
        {
            return true;
        }
        a.js_scope.as_ref().expect("lowering scope").names.jsx_preserve && self.in_tag(js, a, row.node.0)
    }

    /// Whether a reference recorded at `site` in the function of `row` stands
    /// before the end of the declaration of the block `at`, which only the
    /// members of its recursive group can: the pass has the elements of a
    /// block from the end of its declaration on.
    ///
    /// Such a read stands in a function of the group, and the outermost one
    /// inside the function that declares the block says which member made it
    /// (`scope::Recursive`): the block itself or one before it, or a later
    /// one. The splice moves the statements of a function to its call, where
    /// they are after the block or in the function around the call, and the
    /// naming log has the rows as the splice leaves them. So does a function
    /// made in a spliced one: the outermost function then has another parent
    /// than the function that declares the block. A copied function asks for
    /// the one it was copied from.
    ///
    /// Cost: one step per function between the reference and the declaration,
    /// each once per block: the free lists have an entry for each
    /// (`names::settle`).
    fn stands_before(&mut self, a: &mut Pools, at: usize, recursive: usize, site: u32, row: u32) -> bool {
        let scope = a.js_scope.as_mut().expect("lowering scope");
        let made = scope.recursive[recursive];
        let log: &mut Log = &mut scope.names;
        let declared = log.home(self.blocks[at].var).0;
        if row == declared {
            return (made.sites.0..made.sites.1).contains(&site);
        }
        if row == ScopeRow::GONE {
            return false;
        }
        let (home, mut row) = (log.resolve(declared), log.resolve(row));
        self.passed.resize(log.rows.len(), u32::MAX);
        self.climb.clear();
        let after = loop {
            if row == home {
                // The statement of a spliced function: its call is a `return`
                // of the function that declares the block.
                break match self.climb.last() {
                    None => true,
                    // `resolve` changes the parents of spliced functions
                    // only: this one is what the lowering wrote.
                    Some(&outermost) => log.rows[outermost as usize].parent != declared || !(made.rows.0..made.rows.1).contains(&log.source(outermost)),
                };
            }
            let passed = self.passed[row as usize];
            if passed >> 1 == index(at) {
                break passed & 1 == 1;
            }
            debug_assert_ne!(row, ScopeId::PROGRAM.0, "a reference outside the function that declares its variable");
            self.done.projected_climbed += 1;
            self.climb.push(row);
            let parent = log.rows[row as usize].parent;
            row = log.resolve(parent);
        };
        for &row in &self.climb {
            self.passed[row as usize] = index(at) << 1 | u32::from(after);
        }
        !after
    }

    /// Whether the reference stands in the tag of a JSX element that is a
    /// member or an item, `<M.make />`: in a unit that preserves JSX the pass
    /// leaves such a tag as it is, because the element can be a variable with
    /// a lowercase name, which JSX reads as an intrinsic element (#7432).
    /// Cost: one step per owner of the reference that no call has passed.
    fn in_tag<B: Js>(&mut self, js: &B, a: &Pools, reference: u32) -> bool {
        self.tags.resize(js.id_bound(a) as usize, UNKNOWN);
        self.climb.clear();
        let mut at = reference;
        let found = loop {
            if self.tags[at as usize] != UNKNOWN {
                break self.tags[at as usize];
            }
            self.done.projected_climbed += 1;
            self.climb.push(at);
            if matches!(js.kind_of(a, at), Kind::Dot | Kind::Index) && matches!(js.jsx_head(a, at), Some((JsxHead::Tag, _))) {
                break IN_TAG;
            }
            match js.owner(a, at) {
                Some(owner) => at = owner,
                None => break OUTSIDE,
            }
        };
        for &passed in &self.climb {
            self.tags[passed as usize] = found;
        }
        found == IN_TAG
    }

    /// Whether the block of `var` holds only the written fields of a record,
    /// and its fields by name then (`TagInfo::is_sparse`). Cost: O(1), one
    /// step per field of a sparse one.
    fn sparse<B: JsStmt>(&mut self, js: &B, a: &Pools, var: VarId) -> Sparse {
        let Projections { fields, hasher, done, .. } = self;
        js.declared_block(a, var, |js, a, block| {
            let TagInfo::Record(record) = a.block_tag(js.info_of(a, block).expect("a block literal has a tag")) else { return Sparse::Full };
            let Some(count) = record.logical_field_count else { return Sparse::Full };
            fields.clear();
            for (at, (name, _)) in record.fields.iter().enumerate() {
                done.projected_climbed += 1;
                let hash = hasher.hash_one(name.as_str());
                fields.insert_unique(hash, index(at), |&at| hasher.hash_one(record.fields[at as usize].0.as_str()));
            }
            Sparse::Of(index(count))
        })
        .expect("the declaration of a block with elements")
    }

    /// The position of the field `label` in the sparse record of `var`, which
    /// [`Projections::sparse`] read last. Cost: one lookup of the name.
    fn field<B: JsStmt>(&self, js: &B, a: &Pools, var: VarId, label: crate::bir::StrId) -> Option<u32> {
        js.declared_block(a, var, |js, a, block| {
            let TagInfo::Record(record) = a.block_tag(js.info_of(a, block)?) else { return None };
            let text = a.text(label);
            self.fields.find(self.hasher.hash_one(text), |&at| record.fields[at as usize].0 == text).copied()
        })?
    }
}

/// The site at `next` in the chain of its variable, and its row when it is a
/// live reference recorded before `last`; `next` moves on. O(1).
fn site(a: &Pools, next: &mut u32, last: u32) -> (u32, Option<Site>) {
    let site = *next - 1;
    let row = a.js_scope.as_ref().expect("lowering scope").sites[site as usize];
    *next = row.next;
    (site, (site < last && row.node != NodeId(u32::MAX)).then_some(row))
}

/// What the block in hand is as a record.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Sparse {
    Unread,
    /// Every element stands at the position of its field.
    Full,
    /// The written fields of a type of so many.
    Of(u32),
}

/// What a read of the element `item` becomes (`is_simple_block_binding_item`,
/// js_pass_flatten_and_mark_dead.ml:224-245): a variable that nothing changes,
/// a module or a member of one, a number, a string, a template without holes
/// and `undefined` are copied. A variable the unit assigns can have another
/// value where the read stands, and a JavaScript global too
/// (`var_may_change`). `made` is the number of variables before the rests:
/// one a rest made is assigned when a field was, which the pass does not
/// ask. O(1).
fn element<B: Js>(js: &B, a: &Pools, item: B::Ref<'_>, made: u32) -> Element {
    let own = Element::Own(VarId(u32::MAX));
    match js.kind(a, item) {
        Kind::Var => {
            let var = js.var_of(a, item).expect("a reference");
            let flags = a.vars.flags(var);
            if flags.contains(VarFlags::JS_GLOBAL) || (flags.contains(VarFlags::ASSIGNED) && var.0 < made) { own } else { Element::Copy }
        }
        // `aux` 1: a template without holes (`emit::row::Kind::Template`).
        Kind::Template if js.aux(a, item) == 1 => Element::Copy,
        Kind::Qualified | Kind::Number | Kind::Str | Kind::Undefined => Element::Copy,
        Kind::Bool => Element::Read,
        _ => own,
    }
}

/// `is_deep_constant_block_binding_item` of the pass: a constant, or an
/// optional or an immutable block of them. One step per node of the element
/// it reads, up to the first that is none. A loop over the options and blocks
/// that are open, innermost last, each with the operand to read next: no
/// recursion. The stack is the call's own, and an element that nests more
/// than eight deep allocates once.
fn deep_constant<'r, B: Js>(js: &B, a: &'r Pools, item: B::Ref<'r>, steps: &mut usize) -> bool {
    let mut open: smallvec::SmallVec<[(B::Ref<'r>, u32); 8]> = smallvec::SmallVec::new();
    let mut next = Some(item);
    loop {
        if let Some(item) = next.take() {
            *steps += 1;
            match js.kind(a, item) {
                Kind::Template if js.aux(a, item) == 1 => {}
                Kind::Number | Kind::Str | Kind::Bool | Kind::Undefined => {}
                Kind::Optional => open.push((item, 0)),
                Kind::BlockLit if js.aux(a, item) == 0 => open.push((item, 0)),
                _ => return false,
            }
        }
        let Some((parent, at)) = open.last_mut() else { return true };
        if *at < js.arity(a, *parent) {
            next = Some(js.operand(a, *parent, *at));
            *at += 1;
        } else {
            open.pop();
        }
    }
}

/// The status of the `Declare` or the `Rest` `statement` in the final lists
/// (`mark_dead_code`, js_pass_flatten_and_mark_dead.ml:34-165): exported, used,
/// or dead, with an effect or without. The pass counts a use wherever it
/// stands, also in a declaration that is dead itself, so the count of a
/// variable is all there is to ask: no order, and no second round. A copy of a
/// function has the uses of its origin, so each answers for itself. It is
/// asked where the replay reaches the declaration, when the elements of its
/// block are declared (`splice::open_list`) and the value is what it stays.
/// The rest and its fields share one status (ml:92-100). A rest has an effect.
/// Cost: O(1), one read per field of a rest.
pub(crate) fn status<B: JsStmt>(js: &B, a: &Pools, statement: &B::S) -> UsedStats {
    let var = js.declared(a, statement).expect("a declaration declares");
    let scope = a.js_scope.as_ref().expect("lowering scope");
    let rest = js.stmt_kind(a, statement) == Kind::Rest;
    if scope.facts[a.vars.j_origin[var.index()].index()].state & VarFacts::EXPORTED != 0 {
        return UsedStats::Exported;
    }
    let is_used = |var: VarId| scope.uses[var.index()].remaining != 0;
    let used = is_used(var)
        || (rest && {
            let JsPayload::Rest(fields) = a.javascript(js.rest_info(a, statement)) else { unreachable!("the information of a rest is its fields") };
            a.rest_fields(*fields).iter().any(|field| field.binding.is_some_and(is_used))
        });
    if used {
        UsedStats::Used
    } else if !rest && js.value_of(a, statement).is_none_or(|value| js.has(a, value, flag::STRICT)) {
        UsedStats::DeadPure
    } else {
        UsedStats::DeadNonPure
    }
}

/// A `u32` index. O(1).
fn index(len: usize) -> u32 {
    u32::try_from(len).expect("projection table capacity")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<Block>(), 20);
        assert_eq!(std::mem::size_of::<Element>(), 8);
    }
}
