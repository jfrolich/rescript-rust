//! The checks of a generalized group of type declarations that read its
//! types and write none (steps 12 to 15 of CHECKER_REWRITE 10.3; 10.16):
//! no abbreviation is its own expansion, an abbreviation that names itself
//! where that is allowed does so with its own parameters, and every variable
//! is a parameter. (R5a-6)
//!
//! OCaml walks instances and expands them. These walk the declarations' own
//! generic nodes, each once a declaration, and follow the use of an
//! abbreviation of the group to that abbreviation's manifest instead of a
//! copy of it. What an expansion does to a use of an earlier abbreviation is
//! known from two facts of its declaration, [`Checks::kept`] and
//! [`Checks::heads`].

use super::decl::{DeclRow, Decls, NO_DECL};
use super::expand::{ABBREV, ALIAS, PRIVATE};
use super::foreign::ForeignTypes;
use super::graph::{CONSTR, NONE, Node, Ty, VAR};
use super::unify::{Checker, childless};
use super::walk::typetexp::AnnotState;
use super::{Declined, Stop};

/// A use of an abbreviation of the group in the manifest of another, or in
/// its own.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Use {
    /// The constructor node.
    pub ty: Ty,
    /// It is met only below an argument that the expansion of an earlier
    /// abbreviation drops.
    pub dropped: bool,
}

/// What the checks of a group read of earlier declarations, and their
/// scratch, which is emptied where it is used.
#[derive(Default)]
pub struct Checks {
    /// Parallel to `Decls::params`: the parameter occurs in the full
    /// expansion of its abbreviation. False for every parameter of a
    /// declaration that is no abbreviation.
    pub kept: Vec<bool>,
    /// By type index: of an abbreviation whose full expansion is one of its
    /// parameters, that parameter's position; else `NONE`, as beyond the end.
    pub heads: Vec<u32>,
    /// How many of `ForeignTypes::rows` have their two facts
    /// ([`Decls::facts_of_other_units`]).
    others: u32,
    /// Types still to visit; [`LEAVE`] marks a node whose children are done.
    work: Vec<Ty>,
    /// Arguments an expansion drops, visited after everything that is kept.
    dropped: Vec<Ty>,
    /// The uses of every declaration of the group, one after the other, and
    /// where those of each start, with the end of the last.
    uses: Vec<Use>,
    starts: Vec<u32>,
    /// The abbreviations of the group, each after every one it names.
    pub order: Vec<u32>,
    /// Declarations met by [`Decls::same_parameters`] whose set is not done.
    stack: Vec<u32>,
    /// By declaration of the group: where a walk over the uses is with it.
    /// 0 is not met; the walks say what the others are.
    states: Vec<u32>,
    /// Declarations under way, each with the next of its uses and, for
    /// [`Decls::same_parameters`], the first declaration met that it reaches.
    path: Vec<[u32; 3]>,
    /// By slot of `Decls::params` of the group, from its first: the position
    /// of the parameter it has to be, in the first declaration of its set
    /// ([`Decls::same_labels`]).
    labels: Vec<u32>,
    /// By such a position: the declaration that has a parameter with it, and
    /// that parameter.
    owners: Vec<[u32; 2]>,
}

/// Bit of an entry of [`Checks::work`]; a node's index has 30.
const LEAVE: u32 = 1 << 31;

impl Checks {
    /// Every table as text.
    #[cfg(test)]
    pub(super) fn contents(&self) -> String {
        format!(
            "{:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?}",
            self.kept,
            self.heads,
            self.others,
            self.work,
            self.dropped,
            self.uses,
            self.starts,
            self.order,
            self.stack,
            self.states,
            self.path,
            self.labels,
            self.owners
        )
    }

    /// Forget the unit: O(1) a pool. The pattern names every field, as that
    /// of [`Decls::reset`]. The predefined types have no abbreviation
    /// with parameters, so nothing of them is kept.
    pub(super) fn reset(&mut self) {
        let Checks {
            kept,
            heads,
            others,
            work,
            dropped,
            uses,
            starts,
            order,
            stack,
            states,
            path,
            labels,
            owners,
        } = self;
        kept.clear();
        heads.clear();
        *others = 0;
        work.clear();
        dropped.clear();
        uses.clear();
        starts.clear();
        order.clear();
        stack.clear();
        states.clear();
        path.clear();
        labels.clear();
        owners.clear();
    }
}

/// The marks of one declaration's walk ([`Decls::marks`]), from the first.
const PARAMETER: u32 = 0;
const ENTERED: u32 = 1;
const LEFT: u32 = 2;

impl Decls {
    /// Declines the group just translated when it gives one of its members to
    /// an earlier abbreviation whose parameters are no plain variables, all
    /// different (`Declined::TiedRecursion`). To expand such a use is to
    /// unify its arguments with the parameters and so with each other. While
    /// the group is open one of them can be a stub, so this ties nothing for
    /// good; OCaml does it again in `check_well_founded`, on the finished
    /// types, and what it answers depends on which argument comes first
    /// (CHECKER_REWRITE 10.16, decision 49; R5a-8).
    ///
    /// 1 step a node below the arguments of those uses ([`AnnotState::tied`]),
    /// each once; none for a group without one.
    pub(super) fn tied_recursion(&mut self, c: &mut Checker, st: &AnnotState) -> Result<(), Stop> {
        if st.tied.is_empty() {
            return Ok(());
        }
        let met = self.marks(1);
        self.checks.work.clear();
        for &ty in &st.tied {
            self.push_children(c, c.g.nodes[ty.0 as usize]);
        }
        while let Some(ty) = self.checks.work.pop() {
            #[cfg(test)]
            super::steps::tick();
            let ty = c.g.repr(ty);
            if std::mem::replace(self.mark(c, ty), met) == met {
                continue;
            }
            let node = c.g.nodes[ty.0 as usize];
            if node.tag() == CONSTR && self.in_group(node.a) {
                return Err(Stop::Declined(Declined::TiedRecursion));
            }
            self.push_children(c, node);
        }
        Ok(())
    }

    /// O(1): the type index is one of the group's. One above them is of a type
    /// of another unit that an annotation of the group named first.
    fn in_group(&self, type_index: u32) -> bool {
        (self.group..self.group + self.group_len).contains(&type_index)
    }

    /// Steps 12 to 15 for the group just installed (compiler/ml/typedecl.ml:
    /// 1601-1625): `Stop::Error` for `Recursive_abbrev`, `Cycle_in_def`,
    /// `Parameters_differ` and `Unbound_type_var`. CHECKER_REWRITE 10.16 has
    /// the rules and why they refuse what OCaml's walks refuse.
    ///
    /// Cost: 2 steps a node of each declaration, 1 a node a manifest keeps,
    /// 1 a use of an abbreviation of the group, and 3 a declaration; and
    /// [`Decls::same_parameters`] for a group that has a use an expansion
    /// drops. Before that, once for each type of another unit,
    /// [`Decls::facts_of_other_units`].
    pub(super) fn check_recursion(
        &mut self,
        c: &mut Checker,
        foreign: &ForeignTypes,
    ) -> Result<(), Stop> {
        self.facts_of_other_units(c, foreign);
        let checks = &mut self.checks;
        checks.work.clear();
        checks.dropped.clear();
        checks.uses.clear();
        checks.starts.clear();
        for type_index in self.group..self.group + self.group_len {
            self.checks.starts.push(self.checks.uses.len() as u32);
            self.visit_declaration(c, type_index)?;
        }
        self.checks.starts.push(self.checks.uses.len() as u32);
        self.order_group(c)?;
        for at in 0..self.checks.order.len() {
            self.expansion_of(c, self.checks.order[at]);
        }
        // Every use the walk of `order_group` followed is kept, so without a
        // dropped one no abbreviation reaches itself.
        if self.checks.uses.iter().any(|row| row.dropped) {
            self.same_parameters(c)?;
        }
        Ok(())
    }

    /// [`Checks::kept`] and [`Checks::heads`] of the abbreviations of other
    /// units entered since the last group, each with a [`DeclRow`] that has
    /// its parameters and its manifest and nothing else. An abbreviation is
    /// done when those its expansion goes through are: the walk of one stops
    /// at a use of another that has no facts and does that one first, with
    /// its own stack. What an expansion drops is not followed, and nothing
    /// published reaches itself any other way.
    ///
    /// Cost: 1 step a row, once a unit, and for an abbreviation 1 step a
    /// node its expansion keeps, 1 more a use of one done meanwhile, 2 a
    /// parameter and 1 an abbreviation at the head of its manifest.
    fn facts_of_other_units(&mut self, c: &mut Checker, foreign: &ForeignTypes) {
        /// In [`Checks::heads`]: the facts are still to be found.
        const PENDING: u32 = NONE - 1;
        let new = self.checks.others as usize..foreign.rows.len();
        self.checks.others = new.end as u32;
        // A type of another unit that a group names first comes after the
        // group's own rows.
        self.rows.resize(c.types.rows.len(), NO_DECL);
        self.checks.heads.resize(c.types.rows.len(), NONE);
        for at in new.clone() {
            #[cfg(test)]
            super::steps::tick();
            let Some((params, manifest)) = foreign.manifest_of(at) else {
                continue;
            };
            let index = foreign.rows[at].type_index as usize;
            self.rows[index] = DeclRow {
                arity: params.len() as u16,
                params: self.params.len() as u32,
                manifest,
                ..NO_DECL
            };
            self.params.extend_from_slice(params);
            self.checks.heads[index] = PENDING;
        }
        self.checks.kept.resize(self.params.len(), false);
        let met = self.marks(1);
        self.checks.path.clear();
        for row in &foreign.rows[new] {
            if self.checks.heads[row.type_index as usize] != PENDING {
                continue;
            }
            let mut next = Some(row.type_index);
            loop {
                if let Some(index) = next.take() {
                    self.checks.heads[index as usize] = NONE;
                    let below = self.checks.work.len() as u32;
                    self.checks.path.push([index, below, 0]);
                    self.checks.work.push(self.rows[index as usize].manifest);
                }
                let Some(&[index, below, _]) = self.checks.path.last() else {
                    break;
                };
                if self.checks.work.len() as u32 == below {
                    self.checks.path.pop();
                    self.keep_marked(c, index, met);
                    self.checks.heads[index as usize] = self.head_of(c, index);
                    continue;
                }
                #[cfg(test)]
                super::steps::tick();
                let ty = c.g.repr(self.checks.work.pop().unwrap());
                let node = c.g.nodes[ty.0 as usize];
                let other = abbreviation(c, node);
                if let Some(other) = other
                    && self.checks.heads[other as usize] == PENDING
                {
                    self.checks.work.push(ty);
                    next = Some(other);
                    continue;
                }
                if std::mem::replace(self.mark(c, ty), met) == met {
                    continue;
                }
                match other {
                    Some(other) => self.push_kept(c, node, other, false),
                    None => self.push_children(c, node),
                }
            }
        }
    }

    /// The position of the parameter that the manifest of a declaration of
    /// another unit is, expanded, or `NONE`: [`Checks::heads`]. 1 step an
    /// abbreviation passed and 1 a parameter.
    fn head_of(&self, c: &mut Checker, index: u32) -> u32 {
        let row = self.rows[index as usize];
        let mut ty = c.g.repr(row.manifest);
        while let Some(argument) = self.head(c, ty) {
            #[cfg(test)]
            super::steps::tick();
            ty = argument;
        }
        let params = &self.params[row.params as usize..][..usize::from(row.arity)];
        let found = params.iter().position(|&param| {
            #[cfg(test)]
            super::steps::tick();
            param == ty
        });
        found.map_or(NONE, |at| at as u32)
    }

    /// [`Checks::kept`] of a declaration whose expansion's nodes have the
    /// mark `met`. 1 step a parameter.
    fn keep_marked(&mut self, c: &mut Checker, index: u32, met: u32) {
        let row = self.rows[index as usize];
        for slot in row.params..row.params + u32::from(row.arity) {
            #[cfg(test)]
            super::steps::tick();
            let param = c.g.repr(self.params[slot as usize]);
            self.checks.kept[slot as usize] = *self.mark(c, param) == met;
        }
    }

    /// `count` marks by node that no walk has used, the first of them
    /// ([`Decls::node_marks`]). O(1).
    pub(super) fn marks(&mut self, count: u32) -> u32 {
        let first = self.next_mark.max(1);
        let (first, next) = match first.checked_add(count) {
            Some(next) => (first, next),
            None => {
                self.node_marks.clear();
                (1, 1 + count)
            }
        };
        self.next_mark = next;
        first
    }

    /// O(1) amortized: the mark of a node, 0 for one never marked, to read
    /// and write.
    pub(super) fn mark(&mut self, c: &Checker, ty: Ty) -> &mut u32 {
        let at = ty.0 as usize;
        if at >= self.node_marks.len() {
            self.node_marks.resize(c.g.nodes.len(), 0);
        }
        &mut self.node_marks[at]
    }

    /// Every type of one declaration: its parameters, then its manifest,
    /// whose uses of the group's abbreviations are kept in
    /// [`Checks::uses`], then its members. A variable that no parameter
    /// holds is `Unbound_type_var` (`closed_type_decl`, compiler/ml/
    /// ctype.ml:453-477). 1 step a parameter and a member's type, and
    /// [`Decls::visit`].
    fn visit_declaration(&mut self, c: &mut Checker, type_index: u32) -> Result<(), Stop> {
        let row = self.rows[type_index as usize];
        // Three of the parameters' walk, two more for the rest: a node of a
        // parameter can be the manifest's too and has to be met there.
        let first = self.marks(5);
        for at in row.params..row.params + u32::from(row.arity) {
            let param = self.params[at as usize];
            self.visit(c, param, first, first, false)?;
        }
        if row.manifest.0 != NONE {
            self.visit(c, row.manifest, first, first + 2, true)?;
        }
        for at in self.types_of(row) {
            let ty = self.types[at];
            self.visit(c, ty, first, first + 2, false)?;
        }
        Ok(())
    }

    /// The nodes below `root` that this walk has not met. A node met below
    /// itself is a cycle (`Recursive_abbrev`, `Cycle_in_def`: `check` of
    /// `check_well_founded`, compiler/ml/typedecl.ml:933-986). The argument
    /// that an earlier abbreviation drops is not below the use, but is
    /// visited on its own (972-974: read again without parents).
    ///
    /// `parameters` is the mark of a variable of the parameters: the walk of
    /// the parameters (`walk == parameters`) gives it, any other asks for
    /// it. `ENTERED` and `LEFT` of `walk` are the marks of a node on the
    /// path and of a finished one. With `uses`, those of the group's
    /// abbreviations are written down.
    ///
    /// Ends: a node is entered once. 2 steps a node.
    fn visit(
        &mut self,
        c: &mut Checker,
        root: Ty,
        parameters: u32,
        walk: u32,
        uses: bool,
    ) -> Result<(), Stop> {
        let mut dropped = false;
        let mut next = Some(root);
        while let Some(root) = next {
            self.checks.work.push(root);
            while let Some(ty) = self.checks.work.pop() {
                #[cfg(test)]
                super::steps::tick();
                if ty.0 & LEAVE != 0 {
                    *self.mark(c, Ty(ty.0 & !LEAVE)) = walk + LEFT;
                    continue;
                }
                let ty = c.g.repr(ty);
                let node = c.g.nodes[ty.0 as usize];
                let mark = self.mark(c, ty);
                if node.tag() == VAR {
                    if walk == parameters {
                        *mark = parameters + PARAMETER;
                    } else if *mark != parameters + PARAMETER {
                        return Err(Stop::Error);
                    }
                    continue;
                }
                if *mark == walk + LEFT {
                    continue;
                }
                if *mark == walk + ENTERED {
                    return Err(Stop::Error);
                }
                *mark = walk + ENTERED;
                self.checks.work.push(Ty(ty.0 | LEAVE));
                match abbreviation(c, node) {
                    None => self.push_children(c, node),
                    Some(index) if self.in_group(index) => {
                        if uses {
                            self.checks.uses.push(Use { ty, dropped });
                        }
                        self.push_children(c, node);
                    }
                    Some(index) => self.push_kept(c, node, index, true),
                }
            }
            next = self.checks.dropped.pop();
            dropped = true;
        }
        Ok(())
    }

    /// The children of a node on [`Checks::work`]. O(children).
    fn push_children(&mut self, c: &Checker, node: Node) {
        let mut at = 0;
        while let Some(child) = c.child(node, at) {
            self.checks.work.push(child);
            at += 1;
        }
    }

    /// The arguments of a use of a finished abbreviation, `index`: on
    /// [`Checks::work`] those its full expansion keeps ([`Checks::kept`]),
    /// and with `rest` the others on [`Checks::dropped`]. O(arguments).
    ///
    /// A parameter that is no variable needs nothing more. The variables
    /// inside one are parameters too (nothing else is closed, and no
    /// constraint is built before R5a-8), and what stands for one of them
    /// inside the argument is ONE node with that parameter's own argument:
    /// the use unified them when it was made (`Annot::unify_params`;
    /// compiler/ml/typetexp.ml:372-389).
    fn push_kept(&mut self, c: &Checker, node: Node, index: u32, rest: bool) {
        let first = self.rows[index as usize].params;
        for at in 0..node.arity() {
            let argument = c.g.lists[(node.b + 1 + at) as usize];
            if self.checks.kept[(first + at) as usize] {
                self.checks.work.push(argument);
            } else if rest {
                self.checks.dropped.push(argument);
            }
        }
    }

    /// The marks of the parameters of a declaration, for
    /// [`Decls::position`]: the first of `arity + 1` ([`Decls::marks`]), of
    /// which a parameter that is a variable gets the one of its position (of
    /// a variable that is two parameters, the first's). 1 step a parameter.
    fn positions(&mut self, c: &mut Checker, type_index: u32) -> u32 {
        let row = self.rows[type_index as usize];
        let first = self.marks(u32::from(row.arity) + 1);
        for at in (0..u32::from(row.arity)).rev() {
            #[cfg(test)]
            super::steps::tick();
            let param = c.g.repr(self.params[(row.params + at) as usize]);
            if c.g.nodes[param.0 as usize].tag() == VAR {
                *self.mark(c, param) = first + at;
            }
        }
        first
    }

    /// The position of the parameter that a type of a declaration is once
    /// every expansion of its head is done, or `NONE`; `first` is that
    /// declaration's [`Decls::positions`]. The abbreviations met are
    /// finished, those of the group by [`Decls::expansion_of`].
    ///
    /// 2 steps an abbreviation passed, which gets the mark of the answer
    /// (`first + arity` for none), so each is passed once a declaration
    /// however often it is asked for. Each goes on in one of its own
    /// arguments and no cycle is left, so it ends.
    fn position(&mut self, c: &mut Checker, type_index: u32, first: u32, ty: Ty) -> u32 {
        let none = first + u32::from(self.rows[type_index as usize].arity);
        let ty = c.g.repr(ty);
        let mut at = ty;
        let found = loop {
            #[cfg(test)]
            super::steps::tick();
            let mark = *self.mark(c, at);
            if (first..=none).contains(&mark) {
                break mark;
            }
            match self.head(c, at) {
                Some(argument) => at = argument,
                None => break none,
            }
        };
        let mut at = ty;
        while std::mem::replace(self.mark(c, at), found) != found {
            #[cfg(test)]
            super::steps::tick();
            match self.head(c, at) {
                Some(argument) => at = argument,
                None => break,
            }
        }
        if found == none { NONE } else { found - first }
    }

    /// O(1): the argument that a use of a finished abbreviation is, expanded
    /// ([`Checks::heads`]).
    fn head(&self, c: &mut Checker, ty: Ty) -> Option<Ty> {
        let node = c.g.nodes[ty.0 as usize];
        match self.checks.heads[abbreviation(c, node)? as usize] {
            NONE => None,
            at => Some(c.g.repr(c.g.lists[(node.b + 1 + at) as usize])),
        }
    }

    /// O(1): the uses of declaration `at` of the group.
    fn uses_of(&self, at: u32) -> std::ops::Range<u32> {
        self.checks.starts[at as usize]..self.checks.starts[at as usize + 1]
    }

    /// An abbreviation that reaches itself through uses that are kept is a
    /// cycle (`Recursive_abbrev`, `Cycle_in_def`); the abbreviations go in
    /// [`Checks::order`], each after those it reaches. A depth-first walk
    /// with its own stack: 1 step a use and 2 a declaration.
    fn order_group(&mut self, c: &Checker) -> Result<(), Stop> {
        const OPEN: u32 = 1;
        const DONE: u32 = 2;
        self.checks.order.clear();
        self.checks.path.clear();
        self.checks.states.clear();
        self.checks.states.resize(self.group_len as usize, 0);
        for root in 0..self.group_len {
            #[cfg(test)]
            super::steps::tick();
            let manifest = self.rows[(self.group + root) as usize].manifest;
            if manifest.0 == NONE || self.checks.states[root as usize] == DONE {
                continue;
            }
            self.checks.states[root as usize] = OPEN;
            self.checks.path.push([root, self.uses_of(root).start, 0]);
            while let Some(&[from, at, _]) = self.checks.path.last() {
                #[cfg(test)]
                super::steps::tick();
                if at == self.uses_of(from).end {
                    self.checks.path.pop();
                    self.checks.states[from as usize] = DONE;
                    self.checks.order.push(self.group + from);
                    continue;
                }
                self.checks.path.last_mut().unwrap()[1] += 1;
                let row = self.checks.uses[at as usize];
                if row.dropped {
                    continue;
                }
                let to = c.g.nodes[row.ty.0 as usize].a - self.group;
                match self.checks.states[to as usize] {
                    OPEN => return Err(Stop::Error),
                    DONE => {}
                    _ => {
                        self.checks.states[to as usize] = OPEN;
                        self.checks.path.push([to, self.uses_of(to).start, 0]);
                    }
                }
            }
        }
        Ok(())
    }

    /// The two facts of an abbreviation, when those of every one it names
    /// are known: which parameters its full expansion keeps
    /// ([`Checks::kept`]) and whether it is one of them ([`Checks::heads`]).
    /// 1 step a node the expansion keeps, 2 a parameter, and
    /// [`Decls::position`] of the manifest.
    fn expansion_of(&mut self, c: &mut Checker, type_index: u32) {
        let row = self.rows[type_index as usize];
        let first = self.positions(c, type_index);
        let head = self.position(c, type_index, first, row.manifest);
        self.checks.heads[type_index as usize] = head;
        let met = self.marks(1);
        self.checks.work.push(row.manifest);
        while let Some(ty) = self.checks.work.pop() {
            #[cfg(test)]
            super::steps::tick();
            let ty = c.g.repr(ty);
            if std::mem::replace(self.mark(c, ty), met) == met {
                continue;
            }
            let node = c.g.nodes[ty.0 as usize];
            match abbreviation(c, node) {
                Some(index) => self.push_kept(c, node, index, false),
                None if childless(node) => {}
                None => self.push_children(c, node),
            }
        }
        self.keep_marked(c, type_index, met);
    }

    /// `check_abbrev_recursion` of the group (compiler/ml/typedecl.ml:
    /// 1006-1078, called at 1617): wherever the expansions of an
    /// abbreviation with parameters lead to a use of itself, its arguments
    /// are its parameters, in order; else `Parameters_differ`.
    ///
    /// No abbreviation reaches itself through kept uses any more, so a way
    /// back leads through a dropped one, and a group without those never
    /// comes here. The abbreviations that reach each other are taken
    /// together (the strongly connected sets of the uses, by Tarjan's walk)
    /// and each set is given to [`Decls::same_labels`]. 1 step a use and 2 a
    /// declaration, and that function's.
    fn same_parameters(&mut self, c: &mut Checker) -> Result<(), Stop> {
        // A state is 0, the number of a declaration on `stack` (the first
        // met is 1), or `SET` for one whose set was done.
        self.checks.states.clear();
        self.checks.states.resize(self.group_len as usize, 0);
        self.checks.stack.clear();
        self.checks.path.clear();
        let slots = self.params.len() - self.rows[self.group as usize].params as usize;
        self.checks.labels.clear();
        self.checks.labels.resize(slots, NONE);
        let mut met = 0;
        for root in 0..self.group_len {
            #[cfg(test)]
            super::steps::tick();
            if self.checks.states[root as usize] != 0 {
                continue;
            }
            self.meet(root, &mut met);
            while let Some(&[from, at, first]) = self.checks.path.last() {
                #[cfg(test)]
                super::steps::tick();
                let top = self.checks.path.len() - 1;
                if at == self.uses_of(from).end {
                    self.checks.path.pop();
                    if let Some(above) = self.checks.path.last_mut() {
                        above[2] = above[2].min(first);
                    }
                    if first == self.checks.states[from as usize] {
                        self.same_labels(c, from)?;
                    }
                    continue;
                }
                self.checks.path[top][1] += 1;
                let to = self.target(c, at);
                match self.checks.states[to as usize] {
                    0 => self.meet(to, &mut met),
                    SET => {}
                    number => self.checks.path[top][2] = first.min(number),
                }
            }
        }
        Ok(())
    }

    /// Declaration `at` of the group is met by the walk of
    /// [`Decls::same_parameters`]. O(1).
    fn meet(&mut self, at: u32, met: &mut u32) {
        *met += 1;
        self.checks.states[at as usize] = *met;
        self.checks.stack.push(at);
        self.checks.path.push([at, self.uses_of(at).start, *met]);
    }

    /// O(1): the declaration of the group that use `at` names.
    fn target(&self, c: &Checker, at: u32) -> u32 {
        let ty = self.checks.uses[at as usize].ty;
        c.g.nodes[ty.0 as usize].a - self.group
    }

    /// A set of abbreviations that reach each other, the last of
    /// [`Checks::stack`] from `root` on: each way from one of them back to
    /// it has to give its own parameters. That is the same as this: every
    /// variable that is a parameter in the set can be given a position of
    /// `root`'s parameters, no two of one declaration the same, so that
    /// `root`'s have their own and the argument of every use inside the set
    /// is, expanded, the variable with the position of the parameter it
    /// stands for (CHECKER_REWRITE 10.16 has the proof). The first use met
    /// of a declaration gives the positions, every other has to agree.
    ///
    /// A parameter that is no variable is not looked at: the parameters its
    /// variables are, are; and that an argument is an instance of its
    /// parameter is step 18's to refuse (R5a-8).
    ///
    /// 1 step a declaration, a parameter and an argument of a use, and
    /// [`Decls::position`] of the argument.
    fn same_labels(&mut self, c: &mut Checker, root: u32) -> Result<(), Stop> {
        const LABELLED: u32 = SET - 1;
        let mut set = self.checks.stack.len();
        while self.checks.stack[set - 1] != root {
            set -= 1;
        }
        set -= 1;
        let base = self.rows[self.group as usize].params;
        let own = self.rows[(self.group + root) as usize];
        let first = self.positions(c, self.group + root);
        for at in 0..u32::from(own.arity) {
            // Of a variable that is two parameters, the first's; of a
            // parameter that is no variable, one nobody reads.
            let slot = own.params + at;
            let label = self.position(c, self.group + root, first, self.params[slot as usize]);
            self.checks.labels[(slot - base) as usize] = label;
        }
        self.checks.owners.clear();
        self.checks
            .owners
            .resize(usize::from(own.arity), [NONE, NONE]);
        // Every declaration of the set is reached from its root, so the walk
        // below gives each its positions before it is taken from `path`; the
        // entries under this one are the caller's.
        let below = self.checks.path.len();
        self.checks.states[root as usize] = LABELLED;
        self.checks.path.push([root, 0, 0]);
        while self.checks.path.len() > below {
            #[cfg(test)]
            super::steps::tick();
            let [from, ..] = self.checks.path.pop().unwrap();
            let positions = self.own_labels(c, from)?;
            let own = self.rows[(self.group + from) as usize].params;
            for at in self.uses_of(from) {
                #[cfg(test)]
                super::steps::tick();
                let to = self.target(c, at);
                // A set done before this one.
                if self.checks.states[to as usize] == SET {
                    continue;
                }
                let new = self.checks.states[to as usize] != LABELLED;
                if new {
                    self.checks.states[to as usize] = LABELLED;
                    self.checks.path.push([to, 0, 0]);
                }
                let node = c.g.nodes[self.checks.uses[at as usize].ty.0 as usize];
                let first = self.rows[(self.group + to) as usize].params;
                for index in 0..node.arity() {
                    #[cfg(test)]
                    super::steps::tick();
                    let param = c.g.repr(self.params[(first + index) as usize]);
                    if c.g.nodes[param.0 as usize].tag() != VAR {
                        continue;
                    }
                    let argument = c.g.lists[(node.b + 1 + index) as usize];
                    let at = self.position(c, self.group + from, positions, argument);
                    if at == NONE {
                        return Err(Stop::Error);
                    }
                    let label = self.checks.labels[(own + at - base) as usize];
                    let expected = &mut self.checks.labels[(first + index - base) as usize];
                    if new {
                        *expected = label;
                    } else if *expected != label {
                        return Err(Stop::Error);
                    }
                }
            }
        }
        for at in set..self.checks.stack.len() {
            let done = self.checks.stack[at] as usize;
            self.checks.states[done] = SET;
        }
        self.checks.stack.truncate(set);
        Ok(())
    }

    /// Of a declaration whose parameters have their labels: two variables
    /// have two; its [`Decls::positions`]. Two parameters that are one
    /// variable get two labels only from arguments that are no instance of
    /// them, which is step 18's to refuse (R5a-8). 2 steps a parameter.
    fn own_labels(&mut self, c: &mut Checker, at: u32) -> Result<u32, Stop> {
        let row = self.rows[(self.group + at) as usize];
        let base = self.rows[self.group as usize].params;
        let positions = self.positions(c, self.group + at);
        for slot in row.params..row.params + u32::from(row.arity) {
            #[cfg(test)]
            super::steps::tick();
            let param = c.g.repr(self.params[slot as usize]);
            if c.g.nodes[param.0 as usize].tag() != VAR {
                continue;
            }
            let label = self.checks.labels[(slot - base) as usize];
            let owner = &mut self.checks.owners[label as usize];
            if owner[0] == at && owner[1] != param.0 {
                return Err(Stop::Error);
            }
            *owner = [at, param.0];
        }
        Ok(positions)
    }
}

/// The state of a declaration whose set [`Decls::same_parameters`] is done
/// with.
const SET: u32 = u32::MAX;

/// O(1): of a constructor whose type has a manifest, that type
/// (`find_type_expansion_opt`, compiler/ml/env.ml: a private one too). A
/// spelling of a private abbreviation of another unit (`expand::ALIAS`)
/// expands to the declaration, and that one on.
fn abbreviation(c: &Checker, node: Node) -> Option<u32> {
    if node.tag() != CONSTR {
        return None;
    }
    let mut index = node.a;
    let mut info = c.types.info(index);
    if info.flags & ALIAS != 0 {
        index = info.manifest;
        info = c.types.info(index);
    }
    (info.flags & (ABBREV | PRIVATE) != 0).then_some(index)
}
