//! The type a pattern is checked against when it has a polymorphic variant
//! to erase: `instance ~partial:false env ty` (compiler/ml/ctype.ml:744-887,
//! called at typecore.ml:4065 and 4848), and the two questions its callers
//! ask first, `contains_variant_either` (typecore.ml:2319) and
//! `correct_levels` (ctype.ml:675). CHECKER_REWRITE.md 8.14.

use super::graph::{ARROW, CONSTR, GENERIC, Node, Param, TUPLE, Ty, VAR};
use super::rows::FlatRow;
use super::segment::{EXTENDED, ExtraDescriptor, RowFieldKind};
use super::template::Forward;
use super::unify::Checker;

/// Bit 31 of a forwarding row's target, on the row variable of a variant
/// that was copied: the target is the copy of the VARIANT (`more.desc <-
/// Tsubst (newgenty (Ttuple [more'; t]))`, compiler/ml/ctype.ml:866), whose
/// slot 0 is the copy of the row variable. Handles stay below it.
pub(super) const ROW_COPIED: u32 = 1 << 31;

/// What one call of [`Checker::instance_partial`] keeps beside the tables:
/// 16 bytes, passed by reference.
struct Partial {
    root: Ty,
    /// The first node of the call: a cell at or above it is a duplicate.
    first: u32,
    /// The newer mark generation of the call's cell session, 0 before the
    /// first field.
    cells: u32,
    /// Whether [`Checker::mark_holders`] ran for `root`.
    marked: bool,
}

impl Checker {
    /// `instance ~partial:false env ty` (compiler/ml/ctype.ml:879-887,
    /// 744-873; `env` is the current one): the copy of `ty` a pattern is
    /// unified with.
    ///
    /// - A generic node is copied at the current level, one copy a node, as
    ///   [`Checker::copy`] does, its lookup of the memo included.
    /// - A node that is not generic is FORGOTTEN: each use of it is a new
    ///   variable at the current level (755-767 returns before `save_desc`,
    ///   so two uses are two variables). Unless a universal variable is
    ///   free below it: then it is copied as a generic node is.
    /// - A variant is copied as one row whose row variable is new, also when
    ///   the source's is not generic (841-849); it then shares the source's
    ///   references (`keep`). A closed row that is not fixed, has a
    ///   `Reither` field and no universal variable free below it is OPENED:
    ///   without those fields, not closed, without its name (854-864).
    /// - A field's cell is duplicated when its row ends in a generic
    ///   variable of the source (btype.ml:478-506).
    ///
    /// With members of instance sets under a local constraint the copies
    /// join their sets ([`Checker::join_copies`]).
    ///
    /// One walk: a queue on `g.work`, the forwarding rows of one copy
    /// generation. One step a node copied, a variable made and a field of
    /// a row; a node reached by many edges is copied once and costs one
    /// load an edge. A graph without a universal variable pays one load for
    /// each question whether one is free ([`Checker::partial_holds`]);
    /// otherwise the first question asked runs [`Checker::mark_holders`] once
    /// over the whole type. That is a second walk, and the copy cannot
    /// record its answer: what to do with a node is decided before its
    /// children are visited, and depends on what is below all of them. A
    /// type that is generic throughout and has no closed row with a
    /// `Reither` field never asks.
    pub fn instance_partial(&mut self, ty: Ty) -> Ty {
        let root = self.g.repr(ty);
        let mut call = Partial {
            root,
            first: self.g.nodes.len() as u32,
            cells: 0,
            marked: false,
        };
        self.g.copy_begin();
        let copied = self.partial_child(&mut call, root);
        let mut cursor = 0;
        while cursor < self.g.work.len() {
            let source = self.g.work[cursor];
            cursor += 1;
            self.partial_fill(&mut call, source);
        }
        if call.cells != 0 {
            self.end_cell_session();
        }
        #[cfg(test)]
        let members = self.instance_members.len();
        self.join_copies();
        #[cfg(test)]
        (members..self.instance_members.len()).for_each(|_| arms::count(arms::Arm::Joined));
        copied
    }

    /// Before a copy of `roots`, made in one session: of the variants that
    /// end in one row variable the first stays and every other becomes a link
    /// to it. OCaml's copies make ONE variant for a row variable (`more.desc
    /// <- Tsubst (newgenty (Ttuple [more'; t]))`, compiler/ml/ctype.ml:803-812
    /// and 866; compiler/ml/subst.ml:183-189), where a copy of two gives each
    /// `Reither` field a reference of its own, and a tag found present in one
    /// variant is not in the other. The link changes no type that is used: a
    /// generic node is reached by copies alone, and each makes one of the two.
    /// So the copies that follow need no rule for it.
    ///
    /// Only variants that are generic, over a generic row variable; with
    /// `every` all, for `Subst`, inside a speculation the caller restores.
    /// A pair over a constructor (`M.t#row`) or `Tnil` is left: such a row
    /// gains no tag, and its fields are its type's.
    ///
    /// The claim of a row variable is its forwarding row in a generation of
    /// this walk's own; the nodes of the chain that led to it get the same,
    /// so that a chain is walked once however many variants lead into it. A
    /// node inside a claimed chain is never linked, nor a variant to one of
    /// its own chain: no link closes a cycle.
    ///
    /// Cost: one load when the unit has no pair ([`Extras::row_pairs`]),
    /// which holds until a variant is copied beside its source or unified in
    /// pattern mode. Otherwise one step a node the copy reaches and at most
    /// two a node of a chain.
    ///
    /// [`Extras::row_pairs`]: super::rows::Extras::row_pairs
    #[inline]
    pub(super) fn merge_row_pairs(&mut self, roots: &[Ty], every: bool) {
        if self.extras.row_pairs {
            self.merge_rows_of(roots, every);
        }
    }

    /// The walk of [`Checker::merge_row_pairs`].
    #[cold]
    #[inline(never)]
    fn merge_rows_of(&mut self, roots: &[Ty], every: bool) {
        let seen = self.fresh_marks();
        self.g.copy_begin();
        self.g.work.extend_from_slice(roots);
        while let Some(next) = self.g.work.pop() {
            let next = self.g.repr(next);
            let node = self.g.nodes[next.0 as usize];
            if self.marks[next.0 as usize] == seen || (node.level != GENERIC && !every) {
                continue;
            }
            self.marks[next.0 as usize] = seen;
            #[cfg(test)]
            super::steps::tick();
            if self.is_variant(node)
                && self.claimed_row(next).is_none()
                && let Some(first) = self.claim_row(next, node, every)
            {
                self.g.write(next, super::expand::link_node(node, first));
                continue;
            }
            // First child first, as OCaml's recursion goes.
            let base = self.g.work.len();
            self.push_every_child(node);
            self.g.work[base..].reverse();
        }
    }

    /// The variant that claimed `at`, a row variable or a node of a chain, in
    /// this walk; `Ty(NONE)` for a row that has none to share. O(1).
    fn claimed_row(&self, at: Ty) -> Option<Ty> {
        let row = self.g.forward[at.0 as usize];
        (row.generation == self.g.copy_generation).then_some(Ty(row.target))
    }

    /// The first variant over the row variable that ends variant `ty`, whose
    /// descriptor is `node`, or `None` after `ty` claimed it. One step a node
    /// of the chain up to a claimed one, and one more a node claimed.
    fn claim_row(&mut self, ty: Ty, node: Node, every: bool) -> Option<Ty> {
        let mut current = node;
        let owner = loop {
            let (more, below) = self.next_row(current);
            if let Some(owner) = self.claimed_row(more) {
                if owner == more {
                    // The first variant is inside this one's chain.
                    return None;
                }
                if owner.0 != super::graph::NONE {
                    return Some(owner);
                }
                break owner;
            }
            if !self.is_variant(below) {
                let shared = (below.tag() == VAR || self.is_univar(more)) && (below.level == GENERIC || every);
                break if shared { ty } else { Ty(super::graph::NONE) };
            }
            #[cfg(test)]
            super::steps::tick();
            current = below;
        };
        let claim = Forward {
            generation: self.g.copy_generation,
            target: owner.0,
        };
        let (mut at, mut current) = (ty, node);
        while self.claimed_row(at).is_none() {
            #[cfg(test)]
            super::steps::tick();
            self.g.forward[at.0 as usize] = claim;
            if !self.is_variant(current) {
                break;
            }
            (at, current) = self.next_row(current);
        }
        None
    }

    /// The first lines of `copy` for one child (compiler/ml/ctype.ml:
    /// 746-775): what stands for it in the copy. O(1) besides the first
    /// [`Checker::partial_holds`] of a call.
    fn partial_child(&mut self, call: &mut Partial, child: Ty) -> Ty {
        let source = self.g.repr(child);
        let forward = self.g.forward[source.0 as usize];
        if forward.generation == self.g.copy_generation {
            // `Tsubst ty -> ty`; a node inside the chain of a copied row is
            // that row's variant (`ty.desc <- Tsubst ty2`, 809).
            if forward.target & ROW_COPIED != 0 && self.is_variant(self.g.nodes[source.0 as usize]) {
                return Ty(forward.target & !ROW_COPIED);
            }
            return self.forwarded(forward.target);
        }
        #[cfg(test)]
        super::steps::tick();
        let node = self.g.nodes[source.0 as usize];
        let level = self.g.level;
        if node.level != GENERIC && !self.partial_holds(call, source) {
            #[cfg(test)]
            arms::count(arms::Arm::Forgotten);
            return self.g.push(Node {
                head: VAR,
                level,
                a: super::graph::NONE,
                b: 0,
            });
        }
        #[cfg(test)]
        arms::count(if node.level == GENERIC {
            arms::Arm::Generic
        } else {
            arms::Arm::Holder
        });
        let copy = self.g.push(Node { level, ..node });
        self.g.forward[source.0 as usize] = Forward {
            generation: self.g.copy_generation,
            target: copy.0,
        };
        self.g.work.push(source);
        copy
    }

    /// O(1): the copy a forwarding row's `target` names. For the end of a
    /// row that is the row variable of the copied variant: its own copy when
    /// a binder or [`Checker::partial_row`] queued it. (A row variable
    /// outside its row is no type of a program; OCaml answers its `Ttuple`
    /// there.)
    fn forwarded(&self, target: u32) -> Ty {
        match target & ROW_COPIED {
            0 => Ty(target),
            _ => self.g.lists[self.g.nodes[(target & !ROW_COPIED) as usize].b as usize],
        }
    }

    /// `not (Type_set.is_empty (free_univars ty))` (compiler/ml/ctype.ml:
    /// 762, 855) for representative `ty`, a node of the call's type. One
    /// load and one branch for a graph without a universal variable.
    #[inline]
    fn partial_holds(&mut self, call: &mut Partial, ty: Ty) -> bool {
        if self.extras.univars == 0 {
            return false;
        }
        if !call.marked {
            call.marked = true;
            self.poly_begin();
            self.mark_holders(call.root);
        }
        self.holds_univar(ty)
    }

    /// The rest of `copy` for `source`, whose copy the queue holds
    /// (compiler/ml/ctype.ml:776-873; `copy_type_desc`, btype.ml:508-540):
    /// the copy's descriptor and children. The copy is fresh: no trail
    /// entry. O(arity), a field also what [`Checker::row_ends`] says, a
    /// variant what [`Checker::partial_row`] says.
    fn partial_fill(&mut self, call: &mut Partial, source: Ty) {
        let copy = self.forwarded(self.g.forward[source.0 as usize].target);
        let node = self.g.nodes[source.0 as usize];
        let mut filled = Node {
            level: self.g.level,
            ..node
        };
        let descriptor =
            (node.head & EXTENDED != 0).then(|| self.extras.descriptors[node.a as usize]);
        match (node.tag(), descriptor) {
            (VAR, _) => filled.a = super::graph::NONE,
            (ARROW, _) => {
                filled.a = self.partial_child(call, Ty(node.a)).0;
                filled.b = self.g.params.len() as u32;
                for index in 0..node.arity() {
                    let param = self.g.params[(node.b + index) as usize];
                    let ty = self.partial_child(call, param.ty);
                    self.g.params.push(Param { ty, ..param });
                }
            }
            (_, Some(ExtraDescriptor::Variant(_))) => {
                match self.partial_row(call, source, node, copy) {
                    Some(row) => filled = row,
                    // The variant was made already: a link to it.
                    None => return,
                }
            }
            (CONSTR | TUPLE, _) => {
                let memo = u32::from(node.tag() == CONSTR);
                if memo != 0 && node.arity() == 0 && self.memo.live != 0 {
                    // `Some ty when repr ty != t -> Tlink ty` (ctype.ml:782).
                    let target = self.find_repr(node.a);
                    if target.0 != super::graph::NONE {
                        self.g.nodes[copy.0 as usize] = super::expand::link_node(filled, target);
                        return;
                    }
                }
                // Read before the children: `row_terminator_generic f_.rest`
                // comes first (btype.ml:516-530).
                let duplicated = matches!(descriptor, Some(ExtraDescriptor::Field { .. })) && {
                    if call.cells == 0 {
                        self.begin_cell_session();
                        call.cells = self.mark_generation;
                    }
                    let rest = self.g.lists[node.b as usize + 1];
                    self.row_ends(rest, call.cells, |_, node| {
                        node.tag() == VAR && node.level == GENERIC
                    })
                };
                filled.b = self.g.lists.len() as u32;
                if memo != 0 {
                    self.g.lists.push(Ty(super::graph::NONE));
                }
                for index in 0..node.arity() {
                    let child = self.g.lists[(node.b + memo + index) as usize];
                    let child = self.partial_child(call, child);
                    self.g.lists.push(child);
                }
                #[cfg(test)]
                if matches!(descriptor, Some(ExtraDescriptor::Field { .. })) {
                    arms::count(if duplicated {
                        arms::Arm::CellDuplicated
                    } else {
                        arms::Arm::CellShared
                    });
                }
                if duplicated {
                    self.own_cell(copy, filled, call.first);
                    return;
                }
            }
            _ => unreachable!("a representative descriptor"),
        }
        self.g.nodes[copy.0 as usize] = filled;
    }

    /// The `Tvariant` arm of `copy` (compiler/ml/ctype.ml:800-868) for
    /// variant node `source`, whose descriptor is `node` and whose copy is
    /// `copy`: the copy's descriptor, or `None` when the row variable's
    /// variant was copied already and `copy` was made a link to it (806-812).
    ///
    /// The row variable of the copy is always a new one: the copy a binder's
    /// variable has, the copy of a constructor or `Tnil`, a new node with
    /// the descriptor of a generic variable (`newty more.desc`), and for a
    /// variable that is not generic a new plain variable at ITS level
    /// (`if more.id != more'.id then more' else .. newty2 lv (Tvar None)`,
    /// 841-849), whether the row is opened or not.
    ///
    /// O(fields + chain), one step a field, plus one more a field for a
    /// closed row that is not fixed; the row [`Checker::copy_flat_row`] makes.
    /// The nodes of the chain are forwarded as its row variable is, so that
    /// the next variant that leads into it stops there.
    fn partial_row(
        &mut self,
        call: &mut Partial,
        source: Ty,
        node: Node,
        copy: Ty,
    ) -> Option<Node> {
        let mut last_node = node;
        let (more, rest, forward) = loop {
            let (more, rest) = self.next_row(last_node);
            let forward = self.g.forward[more.0 as usize];
            if forward.generation == self.g.copy_generation && forward.target & ROW_COPIED != 0 {
                let variant = Ty(forward.target & !ROW_COPIED);
                self.g.nodes[copy.0 as usize] = super::expand::link_node(node, variant);
                #[cfg(test)]
                arms::count(arms::Arm::RowAgain);
                return None;
            }
            if !self.is_variant(rest) {
                break (more, rest, forward);
            }
            #[cfg(test)]
            super::steps::tick();
            last_node = rest;
        };
        let ExtraDescriptor::Variant(row) = self.extras.descriptors[last_node.a as usize] else {
            unreachable!("a variant node");
        };
        let mut last = self.extras.variants[row as usize];
        let met = forward.generation == self.g.copy_generation;
        let (keep, level) = (rest.level != GENERIC, self.g.level);
        let univar = self.is_univar(more);
        let mut new_more = if met {
            Ty(forward.target)
        } else if rest.tag() != VAR && !univar {
            self.partial_child(call, more)
        } else if keep {
            more
        } else {
            self.g.push(Node { level, ..rest })
        };
        // `{desc = Tconstr _} when not row.row_fixed` (PR#6163, 829-833).
        last.fixed |= self.g.nodes[new_more.0 as usize].tag() == CONSTR;
        if new_more == more {
            #[cfg(test)]
            arms::count(arms::Arm::NewRowVariable);
            new_more = self.g.push(Node {
                head: VAR,
                level: rest.level,
                a: super::graph::NONE,
                b: 0,
            });
        }
        // The cheap tests first; the order cannot be seen.
        let open = last.closed
            && !last.fixed
            && self.row_has_either(source)
            && !self.partial_holds(call, source);
        #[cfg(test)]
        arms::count_row(&last, open, self.row_has_either(source));
        if open {
            (last.closed, last.name) = (false, super::graph::NONE);
        }
        // `more.desc <- Tsubst (newgenty (Ttuple [more'; t]))` (866), before
        // the fields. `copy_flat_row` puts `new_more` in the next list slot,
        // where [`Checker::partial_child`] reads it.
        self.g.nodes[copy.0 as usize].b = self.g.lists.len() as u32;
        let claim = Forward {
            generation: self.g.copy_generation,
            target: copy.0 | ROW_COPIED,
        };
        self.g.forward[more.0 as usize] = claim;
        let (mut at, mut inner) = self.next_row(node);
        while self.is_variant(inner) {
            // One that is a type of its own has a copy in the queue.
            if self.g.forward[at.0 as usize].generation != claim.generation {
                self.g.forward[at.0 as usize] = claim;
            }
            (at, inner) = self.next_row(inner);
        }
        let kept = if keep { rest.level } else { super::graph::NONE };
        let how = FlatRow {
            last,
            last_node,
            more: new_more,
            kept,
            fixed: true,
            drop_either: open,
        };
        Some(self.copy_flat_row(source, node, &how, |c, ty| c.partial_child(call, ty)))
    }

    /// `not (List.for_all not_reither row.row_fields)` (compiler/ml/
    /// ctype.ml:848-857) for the row of variant node `ty`: a field of its
    /// chain that reads `Reither`. One step a field looked at.
    fn row_has_either(&mut self, ty: Ty) -> bool {
        let mut node = self.g.nodes[ty.0 as usize];
        while self.is_variant(node) {
            if self.own_either(node) {
                return true;
            }
            node = self.next_row(node).1;
        }
        false
    }

    /// Whether a field of variant node `node` itself, not of the rows below
    /// it, reads `Reither`. One step a field looked at.
    fn own_either(&self, node: Node) -> bool {
        let ExtraDescriptor::Variant(row) = self.extras.descriptors[node.a as usize] else {
            unreachable!("a variant node");
        };
        let fields = self.extras.variants[row as usize].fields;
        (fields.start..fields.start + fields.len).any(|at| {
            #[cfg(test)]
            super::steps::tick();
            let field = self.extras.row_fields[at as usize];
            let now = super::rows::field_repr(&self.g, node.b, node.arity(), field);
            matches!(now.kind, RowFieldKind::Either { .. })
        })
    }

    /// O(1): the representative of the `more` of variant node `node`, and
    /// its descriptor.
    fn next_row(&mut self, node: Node) -> (Ty, Node) {
        let ExtraDescriptor::Variant(row) = self.extras.descriptors[node.a as usize] else {
            unreachable!("a variant node");
        };
        let slot = node.b + self.extras.variants[row as usize].more;
        let more = self.g.repr(self.g.lists[slot as usize]);
        (more, self.g.nodes[more.0 as usize])
    }

    /// The copy a member of an instance set that is the constructor ending a
    /// copied row has, for [`Checker::join_copies`]: `target` is its
    /// forwarding row's, with [`ROW_COPIED`]. `None` for a row variable
    /// (made by `newty`, compiler/ml/ctype.ml:826) and for a constructor
    /// that was forgotten. O(1).
    #[cold]
    pub(super) fn copied_row_constructor(&mut self, target: u32) -> Option<Ty> {
        let more = self.forwarded(target);
        let more = self.g.repr(more);
        (self.g.nodes[more.0 as usize].tag() == CONSTR).then_some(more)
    }

    /// `contains_variant_either ty` (compiler/ml/typecore.ml:2319-2345):
    /// whether a row below `ty` that is not fixed has a field that reads
    /// `Reither`. Asked once for a list of cases whose patterns have a
    /// polymorphic variant (4053, 4799).
    ///
    /// Each node once, on `g.work`, with the two mark generations of a cell
    /// session: a variant node of a row that is fixed gets the older one, any
    /// other node the newer. So a chain of rows is walked to its end once
    /// (`row_repr`: the last row says whether it is fixed), and a row that
    /// leads into a chain seen before reads the answer on its first node.
    /// At most two steps a node and one a field.
    pub fn contains_variant_either(&mut self, ty: Ty) -> bool {
        self.begin_cell_session();
        let (seen, seen_fixed) = (self.mark_generation, self.mark_generation - 1);
        let base = self.g.work.len();
        self.g.work.push(ty);
        while self.g.work.len() > base {
            let next = self.g.work.pop().expect("an entry above the base");
            let next = self.g.repr(next);
            let mark = self.marks[next.0 as usize];
            if mark == seen || mark == seen_fixed {
                continue;
            }
            #[cfg(test)]
            super::steps::tick();
            let node = self.g.nodes[next.0 as usize];
            let mut generation = seen;
            if self.is_variant(node) {
                let (mut either, mut at, mut current) = (false, next, node);
                let fixed = loop {
                    let mark = self.marks[at.0 as usize];
                    if mark == seen || mark == seen_fixed {
                        break mark == seen_fixed;
                    }
                    #[cfg(test)]
                    super::steps::tick();
                    either |= self.own_either(current);
                    let (below, descriptor) = self.next_row(current);
                    if !self.is_variant(descriptor) {
                        let ExtraDescriptor::Variant(row) =
                            self.extras.descriptors[current.a as usize]
                        else {
                            unreachable!("a variant node");
                        };
                        break self.extras.variants[row as usize].fixed;
                    }
                    (at, current) = (below, descriptor);
                };
                if either && !fixed {
                    self.g.work.truncate(base);
                    return true;
                }
                generation = if fixed { seen_fixed } else { seen };
                // The nodes of the chain that were passed.
                let (mut at, mut current) = self.next_row(node);
                while self.is_variant(current)
                    && !(seen_fixed..=seen).contains(&self.marks[at.0 as usize])
                {
                    self.marks[at.0 as usize] = generation;
                    self.push_every_child(current);
                    (at, current) = self.next_row(current);
                }
            }
            self.marks[next.0 as usize] = generation;
            self.push_every_child(node);
        }
        false
    }

    /// O(arity): the children of `node` on `g.work` (`iter_type_expr`).
    fn push_every_child(&mut self, node: Node) {
        let mut index = 0;
        while let Some(child) = self.child(node, index) {
            self.g.work.push(child);
            index += 1;
        }
    }
}

/// How often each arm of [`Checker::instance_partial`] was taken, for the
/// oracle's coverage.
#[cfg(test)]
pub(super) mod arms {
    use std::cell::Cell;

    #[derive(Clone, Copy, Debug)]
    pub(crate) enum Arm {
        Generic,
        Forgotten,
        Holder,
        NewRowVariable,
        RowAgain,
        Opened,
        /// A row that has a `Reither` field and stays: it is open, ..
        KeptOpen,
        /// .. fixed, ..
        KeptFixed,
        /// .. or closed with a universal variable free below it.
        KeptHolder,
        /// A closed row that is not fixed and has no `Reither` field.
        KeptStatic,
        CellShared,
        CellDuplicated,
        Joined,
    }

    pub(crate) const ARMS: usize = Arm::Joined as usize + 1;

    thread_local! {
        static COUNTS: Cell<[u64; ARMS]> = const { Cell::new([0; ARMS]) };
    }

    pub(crate) fn count(arm: Arm) {
        COUNTS.with(|counts| {
            let mut now = counts.get();
            now[arm as usize] += 1;
            counts.set(now);
        });
    }

    pub(super) fn count_row(last: &super::super::segment::VariantRow, open: bool, either: bool) {
        match (either, open) {
            (_, true) => count(Arm::Opened),
            (true, _) if !last.closed => count(Arm::KeptOpen),
            (true, _) if last.fixed => count(Arm::KeptFixed),
            (true, _) => count(Arm::KeptHolder),
            (false, _) if last.closed && !last.fixed => count(Arm::KeptStatic),
            _ => {}
        }
    }

    pub(crate) fn take() -> [u64; ARMS] {
        COUNTS.with(|counts| counts.replace([0; ARMS]))
    }
}
