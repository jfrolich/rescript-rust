//! Worker-local type graph. Handles identify occurrences, never equal types.

pub const GENERIC: u32 = 100_000_000;
pub const VAR: u32 = 0;
/// A link's head is exactly `LINK`: no arity and no flag bits, so
/// [`Graph::repr`] tests the whole head.
pub const LINK: u32 = 1;
pub const CONSTR: u32 = 2;
pub const TUPLE: u32 = 3;
pub const ARROW: u32 = 4;
pub const NONE: u32 = u32::MAX;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(transparent)]
pub struct Ty(pub u32);

/// The head stores the tag in its low nibble and arity above bit seven.
/// Constructors reserve list slot zero for their abbreviation memo.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Node {
    pub head: u32,
    pub level: u32,
    pub a: u32,
    pub b: u32,
}

impl Node {
    /// O(1), no allocation.
    pub fn tag(self) -> u32 {
        self.head & 15
    }
    /// O(1), no allocation.
    pub fn arity(self) -> u32 {
        self.head >> 8
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Param {
    pub ty: Ty,
    pub label: u32,
    pub loc: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Success,
    Explain,
}

/// Linear token: close speculations in reverse opening order. The fields
/// are readable inside `tc` so that `unify::Checker::undo_compress` can walk
/// the trail back to `mark` (compiler/ml/btype.ml:792).
#[derive(Debug)]
pub struct Speculation {
    pub(crate) mark: u32,
    /// The same of the log of `Graph::members`.
    pub(crate) members: u32,
    pub(crate) depth: usize,
}

#[derive(Clone, Copy)]
#[repr(C)]
pub struct Change {
    pub(crate) ty: Ty,
    pub(crate) before: Node,
}

pub struct Graph {
    pub nodes: Vec<Node>,
    pub lists: Vec<Ty>,
    pub params: Vec<Param>,
    pub level: u32,
    pub mode: Mode,
    pub trail: Vec<Change>,
    pub(crate) speculation_depth: usize,
    /// Not 0 when [`Graph::link`] has more to do than to write: how many speculations
    /// are open, and the bit [`MEMBERS`](super::instances::MEMBERS).
    pub(crate) link_watch: u32,
    /// The sets of instances of the open matches with GADTs. (R6c)
    pub members: super::instances::Members,
    pub(crate) work: Vec<Ty>,
    pub(crate) forward: Vec<super::template::Forward>,
    pub(crate) copy_generation: u32,
    /// Instance sources: a variable's name is in the level field, not `a`
    /// (tc/template.rs `descriptor`).
    pub(crate) template_nodes: Vec<Node>,
    pub(crate) template_lists: Vec<Ty>,
    pub(crate) template_params: Vec<Param>,
    pub(crate) template_pools: Vec<super::template::TemplatePools>,
    pub(crate) template_externals: Vec<Ty>,
    pub(crate) instance_externals: Vec<Ty>,
}

impl Default for Graph {
    /// O(1), empty pools allocate nothing.
    fn default() -> Self {
        Self {
            nodes: Vec::new(),
            lists: Vec::new(),
            params: Vec::new(),
            level: 1,
            mode: Mode::Success,
            trail: Vec::new(),
            speculation_depth: 0,
            link_watch: 0,
            members: super::instances::Members::default(),
            work: Vec::new(),
            forward: Vec::new(),
            copy_generation: 0,
            template_nodes: Vec::new(),
            template_lists: Vec::new(),
            template_params: Vec::new(),
            template_pools: Vec::new(),
            template_externals: Vec::new(),
            instance_externals: Vec::new(),
        }
    }
}

impl Graph {
    /// O(1): clear plain-data instance pools while retaining their capacity.
    /// Invalidates all local handles and templates with external references;
    /// closed templates remain usable. No speculation may be open.
    pub fn clear_instances(&mut self) {
        assert_eq!(self.speculation_depth, 0, "open speculation at reset");
        self.nodes.clear();
        self.lists.clear();
        self.params.clear();
        self.forward.clear();
        self.work.clear();
        self.instance_externals.clear();
        self.members.reset();
        self.link_watch = 0;
    }

    /// Forget the unit: the level and the trail as a new graph has them,
    /// and the nodes, the list slots and the template pools cut back to
    /// `prefix`, the lengths they had when the worker's predefined types
    /// were made. A node below it is generic and is written by nobody, and
    /// none has an arrow parameter. No speculation may be open. `mode` is the
    /// caller's and `copy_generation` only grows. O(1) a pool; the pools
    /// keep their capacity. The pattern names every field, so that a field
    /// added later is decided here.
    pub(crate) fn reset(&mut self, prefix: &super::unify::Prefix) {
        assert_eq!(self.speculation_depth, 0, "open speculation at reset");
        let Graph {
            nodes,
            lists,
            params,
            level,
            mode: _,
            trail,
            speculation_depth: _,
            link_watch,
            members,
            work,
            forward,
            copy_generation: _,
            template_nodes,
            template_lists,
            template_params,
            template_pools,
            template_externals,
            instance_externals,
        } = self;
        nodes.truncate(prefix.nodes as usize);
        lists.truncate(prefix.lists as usize);
        params.clear();
        forward.clear();
        work.clear();
        instance_externals.clear();
        *level = 1;
        *link_watch = 0;
        members.reset();
        trail.clear();
        template_nodes.truncate(prefix.template_nodes as usize);
        template_lists.truncate(prefix.template_lists as usize);
        template_params.truncate(prefix.template_params as usize);
        template_pools.truncate(prefix.template_pools as usize);
        template_externals.truncate(prefix.template_externals as usize);
    }

    /// Amortized O(1); each call allocates a distinct occurrence.
    pub fn push(&mut self, node: Node) -> Ty {
        assert!(self.nodes.len() < (1 << 30));
        let ty = Ty(self.nodes.len() as u32);
        self.nodes.push(node);
        ty
    }

    /// Amortized O(1). One bounds check and one node store; outside a
    /// speculation one untaken branch. Only speculative writes load the old
    /// node and append a 20-byte undo entry.
    pub fn write(&mut self, ty: Ty, node: Node) {
        let slot = &mut self.nodes[ty.0 as usize];
        if self.speculation_depth != 0 {
            self.trail.push(Change { ty, before: *slot });
        }
        *slot = node;
    }

    /// O(1). Link representatives in the caller's direction. The lower-level
    /// variable's supplied name wins (compiler/ml/btype.ml:713-731). One
    /// bounds check, one node load, one node store and one untaken branch:
    /// only inside a speculation, for a named variable source or in a unit with a
    /// member of an instance set does [`Graph::link_logged`] run, which logs the
    /// write, applies the name rule and moves the member.
    pub fn link(&mut self, from: Ty, to: Ty) {
        if from == to {
            return;
        }
        let slot = &mut self.nodes[from.0 as usize];
        let source = *slot;
        *slot = Node {
            head: LINK,
            a: to.0,
            b: 0,
            ..source
        };
        if self.link_watch != 0 || (source.tag() == VAR && source.a != NONE) {
            self.link_logged(from, source, to);
        }
    }

    /// O(1), out of line so that [`Graph::link`] saves no register: the
    /// undo entry of the link inside a speculation (20 bytes, amortized), and
    /// the name rule (compiler/ml/btype.ml:727): a variable target of a named
    /// variable takes the name when it has none or a higher level. One node
    /// load and at most one write.
    #[inline(never)]
    fn link_logged(&mut self, from: Ty, source: Node, to: Ty) {
        if self.speculation_depth != 0 {
            self.trail.push(Change {
                ty: from,
                before: source,
            });
        }
        if self.link_watch & super::instances::MEMBERS != 0 {
            self.members_linked(from, to);
        }
        if source.tag() != VAR || source.a == NONE {
            return;
        }
        let target = self.nodes[to.0 as usize];
        if target.tag() == VAR && (target.a == NONE || source.level < target.level) {
            self.write(
                to,
                Node {
                    a: source.a,
                    ..target
                },
            );
        }
    }

    /// O(1), no allocation. Nested keeps remain undoable by their parent.
    pub fn speculate(&mut self) -> Speculation {
        self.speculation_depth += 1;
        self.link_watch += 1;
        Speculation {
            mark: self.trail.len() as u32,
            members: self.members.mark(),
            depth: self.speculation_depth,
        }
    }

    /// O(1), zero node steps; the outermost keep drops the plain-data log.
    pub fn keep(&mut self, token: Speculation) {
        assert_eq!(token.depth, self.speculation_depth, "non-LIFO speculation");
        self.speculation_depth -= 1;
        self.link_watch -= 1;
        if self.speculation_depth == 0 {
            self.trail.clear();
            self.members.forget_log();
        }
    }

    /// O(writes since open), exactly one step per restored node write.
    pub fn restore(&mut self, token: Speculation) {
        assert_eq!(token.depth, self.speculation_depth, "non-LIFO speculation");
        while self.trail.len() > token.mark as usize {
            #[cfg(test)]
            super::steps::tick();
            let change = self.trail.pop().unwrap();
            self.nodes[change.ty.0 as usize] = change.before;
        }
        self.members.undo(token.members);
        self.speculation_depth -= 1;
        self.link_watch -= 1;
    }

    /// O(links), O(1) stack. Find the representative, then fully compress
    /// the walked path. Count one step per followed link and rewritten node:
    /// at most two per link, one for an already direct link. Writes use the
    /// speculative trail. This preserves compiler/ml/btype.ml's representative.
    /// A representative costs one load, one compare and one untaken branch.
    #[inline]
    pub fn repr(&mut self, ty: Ty) -> Ty {
        Self::repr_parts(&mut self.nodes, &mut self.trail, self.speculation_depth, ty)
    }

    /// O(links), at most two steps per link. Split borrows let pool iterators
    /// resolve external references without borrowing the entire graph. A
    /// representative returns at once; a link goes to [`Graph::compress`].
    #[inline]
    pub(crate) fn repr_parts(
        nodes: &mut [Node],
        trail: &mut Vec<Change>,
        depth: usize,
        ty: Ty,
    ) -> Ty {
        if nodes[ty.0 as usize].head != LINK {
            return ty;
        }
        Self::compress(nodes, trail, depth, ty)
    }

    /// O(links), at most two steps per link, out of line: a link to the
    /// representative, which nearly every one is, ends here with one load more
    /// and nothing to write; a longer chain goes to [`Graph::compress_chain`].
    #[cold]
    #[inline(never)]
    fn compress(nodes: &mut [Node], trail: &mut Vec<Change>, depth: usize, ty: Ty) -> Ty {
        let next = Ty(nodes[ty.0 as usize].a);
        if nodes[next.0 as usize].head != LINK {
            #[cfg(test)]
            super::steps::tick();
            return next;
        }
        Self::compress_chain(nodes, trail, depth, ty)
    }

    /// O(links), at most two steps per link: follow the links
    /// from `ty` to the representative, then point every walked node that
    /// does not already point there at it, with an undo entry inside a
    /// speculation. Cold, so that the representative's path falls through.
    #[cold]
    #[inline(never)]
    fn compress_chain(nodes: &mut [Node], trail: &mut Vec<Change>, depth: usize, mut ty: Ty) -> Ty {
        let mut root = ty;
        while nodes[root.0 as usize].tag() == LINK {
            #[cfg(test)]
            super::steps::tick();
            root = Ty(nodes[root.0 as usize].a);
        }
        while ty != root {
            let node = nodes[ty.0 as usize];
            let next = Ty(node.a);
            if next == root {
                break;
            }
            #[cfg(test)]
            super::steps::tick();
            if depth != 0 {
                trail.push(Change { ty, before: node });
            }
            nodes[ty.0 as usize] = Node { a: root.0, ..node };
            ty = next;
        }
        root
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<Node>(), 16);
        assert_eq!(std::mem::size_of::<Ty>(), 4);
        assert_eq!(std::mem::size_of::<Param>(), 12);
        assert_eq!(std::mem::size_of::<Mode>(), 1);
        assert_eq!(std::mem::size_of::<Change>(), 20);
        assert_eq!(std::mem::size_of::<Speculation>(), 16);
    }
    #[test]
    fn representative_chain_cost() {
        let mut g = Graph::default();
        for i in 0..10000 {
            g.push(Node {
                head: LINK,
                level: 1,
                a: i + 1,
                b: 0,
            });
        }
        let root = g.push(Node {
            head: VAR,
            level: 1,
            a: NONE,
            b: 0,
        });
        assert_eq!(
            super::super::steps::scope(|| assert_eq!(g.repr(Ty(0)), root)),
            19999
        );
        assert_eq!(
            super::super::steps::scope(|| assert_eq!(g.repr(Ty(0)), root)),
            1
        );
    }
}

#[cfg(test)]
mod trail_tests {
    use super::*;
    #[test]
    fn compression_of_ten_thousand_links_is_undoable() {
        let mut g = Graph::default();
        for i in 0..10000 {
            g.push(Node {
                head: LINK,
                level: 1,
                a: i + 1,
                b: 0,
            });
        }
        let root = g.push(Node {
            head: VAR,
            level: 1,
            a: NONE,
            b: 0,
        });
        let token = g.speculate();
        assert_eq!(
            super::super::steps::scope(|| assert_eq!(g.repr(Ty(0)), root)),
            19999
        );
        assert_eq!(super::super::steps::scope(|| g.restore(token)), 9999);
        for (i, node) in g.nodes[..10000].iter().enumerate() {
            assert_eq!(node.a, i as u32 + 1);
        }
    }
    #[test]
    fn modes_do_not_log_without_explicit_speculation() {
        for mode in [Mode::Success, Mode::Explain] {
            let mut g = Graph {
                mode,
                ..Graph::default()
            };
            assert_eq!(g.mode, mode);
            let ty = g.push(Node {
                head: VAR,
                level: 1,
                a: NONE,
                b: 0,
            });
            g.write(
                ty,
                Node {
                    head: VAR,
                    level: 2,
                    a: NONE,
                    b: 0,
                },
            );
            assert!(g.trail.is_empty());
            let token = g.speculate();
            g.write(
                ty,
                Node {
                    head: VAR,
                    level: 3,
                    a: NONE,
                    b: 0,
                },
            );
            g.restore(token);
            assert_eq!(g.nodes[ty.0 as usize].level, 2);
        }
    }
    #[test]
    fn restore_and_keep_ten_thousand_writes() {
        let mut g = Graph::default();
        let original = Node {
            head: VAR,
            level: 1,
            a: NONE,
            b: 0,
        };
        let ty = g.push(original);
        let outer = g.speculate();
        let inner = g.speculate();
        for i in 0..10000 {
            g.write(
                ty,
                Node {
                    level: i,
                    ..original
                },
            );
        }
        assert_eq!(super::super::steps::scope(|| g.keep(inner)), 0);
        assert_eq!(super::super::steps::scope(|| g.restore(outer)), 10000);
        assert_eq!(g.nodes[0], original);
        let token = g.speculate();
        for i in 0..10000 {
            g.write(
                ty,
                Node {
                    level: i,
                    ..original
                },
            );
        }
        assert_eq!(super::super::steps::scope(|| g.keep(token)), 0);
        assert!(g.trail.is_empty());
        g.write(ty, original);
        assert!(g.trail.is_empty());
    }
    #[test]
    fn names_and_compression_are_restored() {
        let mut g = Graph::default();
        let a = g.push(Node {
            head: VAR,
            level: 1,
            a: 42,
            b: 0,
        });
        let b = g.push(Node {
            head: VAR,
            level: 2,
            a: 43,
            b: 1,
        });
        let c = g.push(Node {
            head: VAR,
            level: 3,
            a: NONE,
            b: 2,
        });
        let before = g.nodes.clone();
        let token = g.speculate();
        g.link(a, b);
        assert_eq!(g.nodes[1].a, 42);
        g.link(b, c);
        assert_eq!(g.nodes[2].a, 42);
        assert_eq!(g.repr(a), c);
        g.restore(token);
        assert_eq!(g.nodes, before);
    }
}
