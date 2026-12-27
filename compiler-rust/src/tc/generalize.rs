//! What the end of a `let` and of a unit ask of a type besides
//! `Checker::generalize`: the value restriction, and whether a variable is left
//! that is not generic. (R5b-1)

use super::expand::{ABBREV, ALIAS, ExpandMode};
use super::graph::{ARROW, CONSTR, GENERIC, LINK, NONE, Node, Ty, VAR};
use super::segment::EXTENDED;
use super::unify::Checker;
use crate::fast_hash::AHashSet;

impl Checker {
    /// `generalize_expansive` (compiler/ml/ctype.ml:642-670), run after the
    /// level of the definition was left: a variable that may stand in a
    /// position that is written to (`May_weak`, the parameters of an arrow) is
    /// lowered to the current level, which is OCaml's `nongen_level`, and the
    /// structure above it generalized. The others are left for the
    /// `generalize` that follows. The nullary memo is forgotten, and the memo
    /// of each constructor on the way.
    ///
    /// Cost: each node once (marks), and `Graph::generalize_structure` of the
    /// parts in such a position, 1 step a node it changes. Explicit stack.
    pub fn generalize_expansive(&mut self, root: Ty) {
        let generation = self.begin_expansive();
        self.generalize_expansive_in(generation, root);
    }

    /// The marks of [`Checker::generalize_expansive`] of several types at one
    /// level, with no node made between them: a node of two of them is walked
    /// once. O(1).
    pub fn begin_expansive(&mut self) -> u32 {
        self.forget_simple_memo();
        self.fresh_marks()
    }

    /// [`Checker::generalize_expansive`] of one of the types the marks
    /// `generation` are for. The cost of that, for what no other of them reached.
    pub fn generalize_expansive_in(&mut self, generation: u32, root: Ty) {
        let level = self.g.level;
        let base = self.frames.len();
        self.push_lowering(root);
        while self.frames.len() > base {
            let ty = self.frames.pop().expect("above the base").left;
            let ty = self.g.repr(ty);
            let node = self.g.nodes[ty.0 as usize];
            if node.level == GENERIC
                || node.level <= level
                || self.marks[ty.0 as usize] == generation
            {
                continue;
            }
            #[cfg(test)]
            super::steps::tick();
            self.marks[ty.0 as usize] = generation;
            match node.tag() {
                CONSTR if node.head & EXTENDED == 0 => {
                    self.forget_expansion(node.b);
                    for at in 0..node.arity() {
                        let child = self.g.lists[(node.b + 1 + at) as usize];
                        if self.types.weak(node.a, at) {
                            self.g.generalize_structure(child, level);
                        } else {
                            self.push_lowering(child);
                        }
                    }
                }
                ARROW => {
                    for at in 0..node.arity() {
                        let child = self.g.params[(node.b + at) as usize].ty;
                        self.g.generalize_structure(child, level);
                    }
                    self.push_lowering(Ty(node.a));
                }
                // A package's types are structure (661); R6d has them.
                _ => self.push_lowering_children(node),
            }
        }
    }

    /// `generalizable level ty` (compiler/ml/typecore.ml:2285-2300): every node
    /// of the type is above `level`, a constructor or an arrow too. Each node
    /// once (marks), 1 step each, up to the first that is not.
    pub fn generalizable(&mut self, root: Ty, level: u32) -> bool {
        let generation = self.fresh_marks();
        let base = self.frames.len();
        self.push_lowering(root);
        while self.frames.len() > base {
            let ty = self.frames.pop().expect("above the base").left;
            let ty = self.g.repr(ty);
            if self.marks[ty.0 as usize] == generation {
                continue;
            }
            #[cfg(test)]
            super::steps::tick();
            self.marks[ty.0 as usize] = generation;
            let node = self.g.nodes[ty.0 as usize];
            if node.level <= level {
                self.frames.truncate(base);
                return false;
            }
            self.push_lowering_children(node);
        }
        true
    }

    /// `closed_schema` (compiler/ml/ctype.ml:4281-4314) of each of `roots`: every
    /// variable of the type is generic, or belongs to an argument that the type's
    /// expansion drops.
    ///
    /// Cost: each node once (marks), 1 step each. Only when a variable is not
    /// generic and there is an abbreviation with arguments,
    /// [`Checker::closed_expanding`].
    pub fn closed_schema(&mut self, roots: impl IntoIterator<Item = Ty, IntoIter: Clone>) -> bool {
        let roots = roots.into_iter();
        let generation = self.fresh_marks();
        let base = self.frames.len();
        let (mut open, mut expands) = (false, false);
        for root in roots.clone() {
            self.push_lowering(root);
        }
        while self.frames.len() > base {
            let ty = self.frames.pop().expect("above the base").left;
            let ty = self.g.repr(ty);
            if self.marks[ty.0 as usize] == generation {
                continue;
            }
            #[cfg(test)]
            super::steps::tick();
            self.marks[ty.0 as usize] = generation;
            let node = self.g.nodes[ty.0 as usize];
            open = open || node.tag() == VAR && node.level != GENERIC;
            if node.tag() == CONSTR && node.arity() != 0 && node.head & EXTENDED == 0 {
                expands = expands || self.types.info(node.a).flags & (ABBREV | ALIAS) != 0;
            }
            self.push_closing_children(ty, node);
        }
        !open || expands && self.closed_expanding(roots.collect())
    }

    /// The variables of `arguments` that `result` has not
    /// (`constructor_existentials`, compiler/ml/datarepr.ml:53-67), pushed on `found` in
    /// the order they were made, which their names follow. Each node once (marks), 1
    /// step each, and a sort of the variables. (R6c)
    pub fn existentials(
        &mut self,
        arguments: &[Ty],
        result: Ty,
        found: &mut smallvec::SmallVec<[Ty; 4]>,
    ) {
        let generation = self.fresh_marks();
        let base = self.frames.len();
        for (existential, roots) in [(false, &[result][..]), (true, arguments)] {
            for &root in roots {
                self.push_lowering(root);
            }
            while self.frames.len() > base {
                let ty = self.frames.pop().expect("above the base").left;
                let ty = self.g.repr(ty);
                if self.marks[ty.0 as usize] == generation {
                    continue;
                }
                #[cfg(test)]
                super::steps::tick();
                self.marks[ty.0 as usize] = generation;
                let node = self.g.nodes[ty.0 as usize];
                if existential && node.tag() == VAR {
                    found.push(ty);
                }
                self.push_lowering_children(node);
            }
        }
        found.sort_unstable_by_key(|ty| ty.0);
    }

    /// The children of `ty` that [`Checker::closed_schema`] asks: of a row its types,
    /// and its rest only when the row is not static (compiler/ml/ctype.ml:4299-4302).
    /// The rest of a match's closed row stays a variable, and no program can add to it.
    /// O(arity); for a row O(its fields and chain).
    fn push_closing_children(&mut self, ty: Ty, node: Node) {
        if !self.is_variant(node) {
            return self.push_lowering_children(node);
        }
        let base = self.g.work.len();
        let (static_row, _, _, more) = self.row_children(ty, node);
        while self.g.work.len() > base {
            let child = self.g.work.pop().expect("above the base");
            self.push_lowering(child);
        }
        if !static_row {
            self.push_lowering(more);
        }
    }

    /// `Mtype.lower_nongen` (compiler/ml/mtype.ml:362): the variables of `roots` that
    /// are not generic and above `level` get it; no other node changes. Each node once
    /// (marks), 1 step each. (R5b-5)
    pub fn lower_variables(&mut self, roots: impl IntoIterator<Item = Ty>, level: u32) {
        debug_assert_eq!(self.g.speculation_depth, 0, "nothing puts the levels back");
        let generation = self.fresh_marks();
        let base = self.frames.len();
        for root in roots {
            self.push_lowering(root);
        }
        while self.frames.len() > base {
            let ty = self.frames.pop().expect("above the base").left;
            let ty = self.g.repr(ty);
            if self.marks[ty.0 as usize] == generation {
                continue;
            }
            #[cfg(test)]
            super::steps::tick();
            self.marks[ty.0 as usize] = generation;
            let node = &mut self.g.nodes[ty.0 as usize];
            if node.tag() == VAR && node.level != GENERIC && node.level > level {
                node.level = level;
            }
            let node = *node;
            self.push_lowering_children(node);
        }
    }

    /// Whether no later unification gives the type another form, and none did
    /// since `changed`, which tells the nodes written since then: each variable is
    /// generic, and no link or extended node on the way is a changed one. False
    /// is always safe: an abbreviation is not expanded, and a row or an object that is
    /// not generic is said to change, since its tags and its mutability are settled in
    /// nodes that are no children of it. (R5b-2)
    ///
    /// Cost: each node once (marks), 1 step each, and 1 a link.
    pub fn settled(&mut self, root: Ty, changed: impl Fn(Ty) -> bool) -> bool {
        let generation = self.fresh_marks();
        let base = self.frames.len();
        let mut settled = true;
        self.push_lowering(root);
        while settled && self.frames.len() > base {
            let ty = self.frames.pop().expect("above the base").left;
            if self.marks[ty.0 as usize] == generation {
                continue;
            }
            #[cfg(test)]
            super::steps::tick();
            self.marks[ty.0 as usize] = generation;
            let node = self.g.nodes[ty.0 as usize];
            match node.tag() {
                LINK => {
                    settled = !changed(ty);
                    self.push_lowering(Ty(node.a));
                }
                VAR => settled = node.level == GENERIC,
                _ => {
                    settled = node.head & EXTENDED == 0
                        || !changed(ty) && (node.level == GENERIC || self.unplaced(node).is_none());
                    self.push_lowering_children(node);
                }
            }
        }
        self.frames.truncate(base);
        settled
    }

    /// [`Checker::closed_schema`] of the types in `work`, with OCaml's second try:
    /// a constructor whose arguments are not closed is, when its expansion is
    /// (4288-4295). What was visited in the try that failed is forgotten.
    ///
    /// A constructor with an expansion leaves a [`Choice`] below its arguments:
    /// a variable met above it goes back to it. O(nodes) but for nested abbreviations
    /// that fail, which are tried twice a level, as in OCaml.
    #[cold]
    fn closed_expanding(&mut self, mut work: Vec<Ty>) -> bool {
        /// Where a second try starts again.
        struct Choice {
            ty: Ty,
            work: usize,
            visited: usize,
        }
        /// The bit of an entry of `work` that ends the innermost choice.
        const END: Ty = Ty(NONE);
        let mut choices: Vec<Choice> = Vec::new();
        let mut seen: AHashSet<u32> = AHashSet::default();
        let mut visited = Vec::new();
        while let Some(ty) = work.pop() {
            if ty == END {
                choices.pop();
                continue;
            }
            let ty = self.g.repr(ty);
            if !seen.insert(ty.0) {
                continue;
            }
            #[cfg(test)]
            super::steps::tick();
            visited.push(ty.0);
            let node = self.g.nodes[ty.0 as usize];
            if node.tag() == VAR && node.level != GENERIC {
                loop {
                    let Some(choice) = choices.pop() else {
                        return false;
                    };
                    work.truncate(choice.work);
                    for ty in visited.drain(choice.visited..) {
                        seen.remove(&ty);
                    }
                    let head = self.expand_head(choice.ty, ExpandMode::Safe);
                    if let Ok(head) = head
                        && head != choice.ty
                    {
                        work.push(head);
                        break;
                    }
                }
                continue;
            }
            if node.tag() == CONSTR && node.arity() != 0 {
                choices.push(Choice {
                    ty,
                    work: work.len(),
                    visited: visited.len(),
                });
                work.push(END);
            }
            let base = self.frames.len();
            self.push_closing_children(ty, node);
            work.extend(self.frames.drain(base..).map(|frame| frame.left));
        }
        true
    }
}
