//! The checks of a generalized group of type declarations that read its
//! types and write none (steps 12 to 15 of CHECKER_REWRITE 10.3; 10.16,
//! 10.21): no abbreviation is its own expansion, an abbreviation that names
//! itself where that is allowed does so with its own parameters, and every
//! variable is a parameter. (R5a-6, R5a-8)
//!
//! OCaml walks instances and expands them. These walk the declarations' own
//! types, and follow the use of an abbreviation to its manifest instead of a
//! copy of it. The manifests are read where `Decls::install` captured them,
//! as templates: no node of one is a node of another. What an expansion does
//! to the arguments of a use is known from the [`Part`]s of the parameters.

use super::decl::Decls;
use super::foreign::ForeignTypes;
use super::expand::{ABBREV, ALIAS, PLAIN_PARAMS, PRIVATE, PROJECTS, Projected};
use super::graph::{ARROW, CONSTR, NONE, Node, TUPLE, Ty, VAR};
use super::decl_rows::{Row, RowPart, is_row};
use super::segment::{EXTENDED, ExtraDescriptor};
use super::template::RELATIVE;
use super::unify::{Checker, childless};
use super::{Declined, Stop};
use crate::fast_hash::{AHashMap, AHashSet};

/// A type inside a declaration's parameters: the parameter itself, or a type
/// below one that a constraint gave a structure. What stands for it in a use
/// is the argument, or the type at the same place below the argument. 16
/// bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Part {
    /// The part it is a child of, or `NONE` for a parameter.
    pub parent: u32,
    /// The position of the parameter, or of the child; of a child of an object
    /// or a variant, its place in the sorted row (`Checks::row_of`).
    pub at: u32,
    /// The template node of the structure it has; [`VARIABLE`], or [`SAME`]
    /// for a parameter that is a type an earlier parameter has.
    pub shape: u32,
    /// The template node, or `NONE` for one inside an expansion.
    pub node: u32,
}

/// [`Checks::kept`]: the full expansion of the abbreviation has the part.
const KEPT: u8 = 1;
/// Its manifest has it as it is written, for a type whose parameters are no
/// distinct variables.
const WRITTEN: u8 = 2;
/// A part below it is written.
const PASSED: u8 = 4;
/// An argument can lack it: it is below a tag that can be absent.
const OPTIONAL: u8 = 8;

/// [`Checks::loops`]: a parameter of the type names the type, as it is written.
const NAMES_ITSELF: u8 = 1;
/// What the parameters of the type name leads back to a type on the way.
const LOOPS: u8 = 2;
/// The same for its manifest.
const MANIFEST_LOOPS: u8 = 4;
/// The walk of [`Decls::find_loops`] is below the parameters, or was.
const PARAMS_OPEN: u8 = 8;
const PARAMS_DONE: u8 = 16;
/// The same for the manifest.
const MANIFEST_OPEN: u8 = 32;
const MANIFEST_DONE: u8 = 64;

/// [`Part::shape`] of a variable.
const VARIABLE: u32 = NONE;
/// [`Part::shape`] of a parameter that an earlier one binds.
const SAME: u32 = NONE - 1;

/// A type of a manifest as seen from the type an evaluation started at. 12
/// bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
struct At {
    /// The template node.
    node: u32,
    /// The row of `TypeTable::manifests` it is in.
    manifest: u32,
    /// The [`Entered`] row of the use whose expansion it is in, or `NONE`
    /// where the evaluation started.
    env: u32,
}

/// The expansion of a use was entered: where the use is.
#[derive(Clone, Copy, Debug)]
#[repr(C)]
struct Entered {
    site: At,
}

/// What an evaluation ended at.
#[derive(Clone, Copy, Debug)]
enum Head {
    /// A structure, or a type without children that is no abbreviation.
    Structure(At),
    /// A variable that is this part of the declaration it started in.
    Part(u32),
    /// The type the last demand asked for ([`Decls::argument`]).
    Reached(At),
    /// A variable without a part inside an expansion, or one a demand was
    /// made of, or a structure other than the demanded one: the use is no
    /// instance of its declaration, which step 18 refuses.
    Stuck,
    /// A variable of the declaration it started in, this node, that has no
    /// part.
    Free(u32),
    /// The parts of this type are not built yet.
    Needs(u32),
    /// The head of a type without parameters needs itself: no expansion of it
    /// ends.
    Cyclic,
    /// More than [`LIMIT`] steps, which says nothing of the type.
    Endless,
}

/// The steps an evaluation may take, and all those for the parts of one type
/// together ([`Checks::fuel`]). Abbreviations that name each other twice make
/// 2 to the n of them, in OCaml too. A unit that needs more is declined
/// ([`TOO_LONG`]), never refused.
const LIMIT: u32 = 1 << 18;

/// The parts a type may have, for the same reason: a structure has its parts
/// once ([`Checks::structures`]), but two uses of one abbreviation are two.
const PARTS: u32 = 1 << 14;

/// What a check answers that needs more than [`LIMIT`] or [`PARTS`].
const TOO_LONG: Stop = Stop::Declined(Declined::ExpansionLimit);

/// A walk of [`Decls::walk`]: everything one type keeps.
#[derive(Clone, Copy, Debug)]
#[repr(C)]
struct Walk {
    /// The type, or `NONE` for the walk of the dropped arguments, and the
    /// row it is in.
    node: u32,
    manifest: u32,
    /// Where its entries of [`Checks::items`] and [`Checks::found`] start.
    items: u32,
    found: u32,
    /// Its marks: [`ENTERED`], [`QUIET`] and [`LEFT`] from here.
    marks: u32,
    /// The abbreviation whose manifest the type is, or `NONE`.
    type_index: u32,
}

/// A type still to visit, with [`SILENT`], [`LEAVE`] and [`FIRST`].
#[derive(Clone, Copy, Debug)]
#[repr(C)]
struct Item {
    at: At,
    flags: u32,
}

/// The expansion does not keep the type, but it is checked as if it did.
const SILENT: u32 = 1;
/// The children of the node are done.
const LEAVE: u32 = 2;
/// The type the walk is of.
const FIRST: u32 = 4;

/// On the way to the type visited now.
const ENTERED: u32 = 0;
/// Done, below a type that is not kept.
const QUIET: u32 = 1;
/// Done.
const LEFT: u32 = 2;

/// The parameters or the manifest of a type under way in
/// [`Decls::find_loops`], and what they name: `next..end` of
/// [`Checks::found`] is still to visit.
#[derive(Clone, Copy, Debug)]
struct Leads {
    type_index: u32,
    manifest: bool,
    first: u32,
    next: u32,
}

/// What [`Decls::build_parts`] did.
enum Built {
    /// Every part.
    Done,
    /// Nothing: the parts of this type come first.
    Needs(u32),
    /// As many parts as it could find; the rest needs types that wait too.
    /// The type to report when none of them finds more.
    Waits { found: u32, cyclic: u32 },
}

/// [`Checks::walks`] of a type no walk was of, and of one whose walk is under
/// way; else its row of [`Checks::sets`] plus two.
const UNKNOWN: u32 = 0;
const OPEN: u32 = 1;

/// [`Checks::heads`] of a type not evaluated yet, and of one that is no part
/// once expanded; else that part plus two, with [`THROUGH_PRIVATE`].
const NO_PART: u32 = 1;

/// Bit of an entry of [`Checks::heads`]: a private abbreviation was expanded on
/// the way to the part.
const THROUGH_PRIVATE: u32 = 1 << 31;

/// What the checks of a group read of earlier declarations, and their
/// scratch, which is emptied where it is used.
#[derive(Default)]
pub struct Checks {
    /// The parts of every abbreviation, those of one together: first its
    /// parameters, then the parts below them.
    pub parts: Vec<Part>,
    /// Parallel to `parts`: [`KEPT`], [`WRITTEN`], [`PASSED`].
    pub kept: Vec<u8>,
    /// By type index: the first part of an abbreviation, and how many.
    parts_of: Vec<[u32; 2]>,
    /// By type index: [`NAMES_ITSELF`], [`LOOPS`] and the bits below them.
    loops: Vec<u8>,
    /// Scratch of [`Decls::find_loops`].
    leads: Vec<Leads>,
    /// By template node: its part of its declaration, or `NONE`.
    slots: Vec<u32>,
    /// By template node: [`UNKNOWN`], [`NO_PART`] or a part plus two.
    heads: Vec<u32>,
    /// By template node: [`UNKNOWN`], [`OPEN`] or a row of `sets` plus two.
    walks: Vec<u32>,
    /// Slices of `set`: the parts a walked type keeps.
    sets: Vec<[u32; 2]>,
    set: Vec<u32>,
    /// By template node: the mark of the last walk that met it, and by part
    /// that of the last walk that found it.
    marks: Vec<u32>,
    part_marks: Vec<u32>,
    next_mark: u32,
    /// The type table's rows below this have their parts, and the rows of
    /// `ForeignTypes` below that their walks.
    types: u32,
    others: u32,
    /// The same of `OwnTypes::rows`.
    aliased: u32,
    /// The template nodes from here on are the group's.
    own: u32,
    /// The steps the evaluation under way may still take.
    fuel: u32,
    /// The parts under way need themselves ([`Decls::direct_argument`]).
    direct: bool,
    /// Written with the `Stop::Error` of [`Decls::build_parts`]: the type
    /// that is cyclic. Read by [`Decls::check_group`].
    pub cyclic: u32,
    /// A type of the group has a variable that no parameter holds
    /// (`Unbound_type_var`): refused after the walks, which have errors of
    /// their own (compiler/ml/typedecl.ml:1595-1625).
    pub unbound: bool,
    /// The uses whose expansions were entered.
    entered: Vec<Entered>,
    /// The parts an evaluation has to go to, the next one last.
    demands: Vec<u32>,
    /// The types an evaluation went through where it started, whose head is
    /// its own.
    passed: Vec<u32>,
    /// How many of [`Checks::passed`] there were when the evaluation expanded a
    /// private abbreviation last, or `NONE`: those are parts through it.
    private: u32,
    stack: Vec<Walk>,
    items: Vec<Item>,
    /// Types of a parameter that wait for others of it.
    later: Vec<Item>,
    /// The structures below the parameters whose parts were made: the
    /// [`Decls::place`] and the [`At::node`] of each. Such a pair has no dense
    /// index.
    structures: AHashSet<u64>,
    /// The rows of the objects and variants asked for a part, by template node,
    /// which is few of the nodes, and their parts.
    pub(super) rows: AHashMap<u32, Row>,
    pub(super) row_parts: Vec<RowPart>,
    found: Vec<u32>,
    /// Arguments an expansion drops, visited after everything that is kept.
    dropped: Vec<At>,
    /// Whether the group had one.
    any_dropped: bool,
    /// The manifests with a use that is no instance of its declaration.
    stuck: Vec<u32>,
    /// Whether a member of the group has a use whose parameters are no
    /// distinct variables.
    member_parts: bool,
    /// Types still to visit; [`DONE`] marks a node whose children are done.
    work: Vec<Ty>,
    below: Vec<Ty>,
    /// The uses of every declaration of the group, one after the other, and
    /// where those of each start, with the end of the last.
    uses: Vec<At>,
    starts: Vec<u32>,
    /// The declarations of the group under way, in the order met.
    order: Vec<u32>,
    /// The types [`Decls::build_waiting`] had to put off, in the order met.
    waiting: Vec<u32>,
    /// The abbreviations of the group, each after those its manifest names:
    /// of a use an expansion drops, only when it is no cycle. One can be here
    /// twice. Read by `Decls::immediacies`.
    pub finished: Vec<u32>,
    /// By declaration of the group: where a walk over the uses is with it.
    states: Vec<u32>,
    /// Declarations under way, each with the next of its uses and the first
    /// declaration met that it reaches.
    path: Vec<[u32; 3]>,
    /// By part: the part of the first declaration of its set it has to be
    /// ([`Decls::same_labels`]).
    labels: Vec<u32>,
    /// By such a part, from that declaration's first: the declaration that
    /// has a part with it, and that part.
    owners: Vec<[u32; 2]>,
    /// Scratch of [`Decls::private_parameters`]: by declaration of the group
    /// the last of its uses in `backs`; a use as the declaration it stands in,
    /// itself, and the one before it; and the variables to go on from, with
    /// their declarations.
    backs_of: Vec<u32>,
    backs: Vec<[u32; 3]>,
    asked: Vec<[u32; 2]>,
}

/// Bit of an entry of [`Checks::work`]; a node's index has 30.
const DONE: u32 = 1 << 31;

impl Checks {
    /// Every table as text.
    #[cfg(test)]
    pub(super) fn contents(&self) -> String {
        format!(
            "{:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {} {} {} {} {} {} {} {} {} {} {} {} {}",
            self.parts,
            self.kept,
            self.parts_of,
            self.loops,
            self.slots,
            self.heads,
            self.walks,
            self.sets,
            self.set,
            self.types,
            self.others + self.aliased,
            self.own,
            self.entered.len(),
            self.demands.len(),
            self.passed.len(),
            self.stack.len(),
            self.items.len(),
            self.found.len(),
            self.dropped.len() + self.stuck.len(),
            self.uses.len(),
            self.labels.len(),
            self.path.len(),
        )
    }

    /// Forget the unit: O(1) a pool. The pattern names every field, as that
    /// of [`Decls::reset`]. The marks stay: no later walk uses one again.
    pub(super) fn reset(&mut self) {
        let Checks {
            parts,
            kept,
            parts_of,
            loops,
            leads,
            slots,
            heads,
            walks,
            sets,
            set,
            marks: _,
            part_marks: _,
            next_mark: _,
            types,
            others,
            aliased,
            own,
            fuel: _,
            direct,
            cyclic,
            unbound,
            entered,
            demands,
            passed,
            private: _,
            stack,
            items,
            later,
            structures,
            rows,
            row_parts,
            found,
            dropped,
            any_dropped,
            stuck,
            member_parts,
            work,
            below,
            uses,
            starts,
            order,
            waiting,
            finished,
            states,
            path,
            labels,
            owners,
            backs_of,
            backs,
            asked,
        } = self;
        parts.clear();
        kept.clear();
        parts_of.clear();
        loops.clear();
        leads.clear();
        slots.clear();
        heads.clear();
        walks.clear();
        sets.clear();
        set.clear();
        *types = 0;
        *others = 0;
        *aliased = 0;
        *own = 0;
        *direct = false;
        *cyclic = NONE;
        *unbound = false;
        entered.clear();
        demands.clear();
        passed.clear();
        stack.clear();
        items.clear();
        later.clear();
        structures.clear();
        rows.clear();
        row_parts.clear();
        found.clear();
        dropped.clear();
        *any_dropped = false;
        stuck.clear();
        *member_parts = false;
        work.clear();
        below.clear();
        uses.clear();
        starts.clear();
        order.clear();
        waiting.clear();
        finished.clear();
        states.clear();
        path.clear();
        labels.clear();
        owners.clear();
        backs_of.clear();
        backs.clear();
        asked.clear();
    }

    /// Three marks no walk has used, the first of them. O(1).
    fn fresh_marks(&mut self) -> u32 {
        let first = self.next_mark.max(1);
        let (first, next) = match first.checked_add(3) {
            Some(next) => (first, next),
            None => {
                self.marks.fill(0);
                self.part_marks.fill(0);
                (1, 4)
            }
        };
        self.next_mark = next;
        first
    }
}

/// The marks of a declaration's walk ([`Decls::marks`]), from the first.
/// [`ENTERED`] and [`LEFT`] are two others of it.
const PARAMETER: u32 = QUIET;

/// O(1): a template node; a type that is not the declaration's own (`NONE`)
/// reads as one without children.
pub(super) fn node_of(c: &Checker, node: u32) -> Node {
    match c.g.template_nodes.get(node as usize) {
        Some(&node) => node,
        None => Node {
            head: TUPLE,
            level: 0,
            a: 0,
            b: 0,
        },
    }
}

/// O(1): the template node a reference inside row `manifest` names.
pub(super) fn target(c: &Checker, manifest: u32, reference: Ty) -> u32 {
    if reference.0 & RELATIVE == 0 {
        return NONE;
    }
    c.types.manifests[manifest as usize].template.nodes + (reference.0 & !RELATIVE)
}

/// O(1): child `index` of a node of row `manifest`, as `Checker::child`
/// orders them, or `None` past the last.
fn child_of(c: &Checker, manifest: u32, node: Node, index: u32) -> Option<u32> {
    let arity = node.arity();
    let pools = c.types.manifests[manifest as usize].template.pools as usize;
    let list = |at: u32| c.g.template_lists[(c.g.template_pools[pools].lists + at) as usize];
    let reference = match node.tag() {
        ARROW if index < arity => {
            let first = c.g.template_pools[pools].params + node.b;
            c.g.template_params[(first + index) as usize].ty
        }
        ARROW if index == arity => Ty(node.a),
        CONSTR if index < arity => list(node.b + 1 + index),
        TUPLE if index < arity => list(node.b + index),
        _ => return None,
    };
    Some(target(c, manifest, reference))
}

/// O(1): the root of the manifest in row `manifest`.
fn root_of(c: &Checker, manifest: u32) -> u32 {
    target(c, manifest, c.types.manifests[manifest as usize].body)
}

/// Brent's cycle test over what an evaluation goes through. The evaluation is
/// a machine with a stack, the demands: when it comes to what it was at
/// before, and no demand that was there then was answered since, it goes the
/// same way again, for ever.
struct Repeats<T> {
    seen: T,
    met: bool,
    count: u32,
    next: u32,
    /// The demands when `seen` was met, and the fewest since.
    depth: usize,
    low: usize,
}

impl<T: PartialEq> Repeats<T> {
    fn new(seen: T) -> Self {
        Repeats {
            seen,
            met: false,
            count: 0,
            next: 1,
            depth: 0,
            low: 0,
        }
    }

    /// Whether `this`, with `depth` demands waiting, was met before in that
    /// way. A repeat of n is found within 3 n after it starts. O(1).
    fn met(&mut self, this: T, depth: usize) -> bool {
        if self.met && self.low == self.depth && self.seen == this {
            return true;
        }
        self.count = self.count.saturating_add(1);
        if self.count == self.next {
            self.next = self.next.saturating_mul(2);
            self.seen = this;
            self.met = true;
            self.depth = depth;
            self.low = depth;
        }
        false
    }

    /// A demand was answered, and `left` wait. O(1).
    fn answered(&mut self, left: usize) {
        self.low = self.low.min(left);
    }
}

/// Whether no variable is below a use: it is one type wherever it stands.
/// `false` too for one with more than 16 types waiting or 64 in all. O(1).
fn is_closed(c: &Checker, at: At) -> bool {
    let mut work = [NONE; 16];
    work[0] = at.node;
    let mut len = 1;
    for _ in 0..64 {
        if len == 0 {
            return true;
        }
        len -= 1;
        let node = node_of(c, work[len]);
        if node.tag() == VAR {
            return false;
        }
        let mut index = 0;
        while let Some(child) = child_of(c, at.manifest, node, index) {
            if len == work.len() {
                return false;
            }
            work[len] = child;
            len += 1;
            index += 1;
        }
    }
    false
}

/// O(1): nothing is below the node, expanded or not.
fn ends(c: &Checker, node: Node) -> bool {
    childless(node) && abbreviation(c, node).is_none()
}

/// O(1): both are one constructor, two tuples or arrows of one length, two
/// objects or two variants. Which names those have, their parts say.
fn same_structure(c: &Checker, left: Node, right: Node) -> bool {
    if is_row(c, left) && is_row(c, right) {
        let object = |node: Node| c.extras.descriptors[node.a as usize] == ExtraDescriptor::Object;
        return object(left) == object(right);
    }
    let kind = |node: Node| (node.tag(), node.arity(), node.head & EXTENDED);
    kind(left) == kind(right) && (left.tag() != CONSTR || left.a == right.a)
}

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

// ---------------------------------------------------------------------------
// What stands for a part of a parameter, and what a type is once expanded.
// ---------------------------------------------------------------------------

impl Decls {
    /// O(1) amortized: the arguments at `site` stand for the parameters of
    /// the type whose expansion is entered.
    fn enter_use(&mut self, site: At) -> u32 {
        self.checks.entered.push(Entered { site });
        self.checks.entered.len() as u32 - 1
    }

    /// What stands for `part` at a use: the argument of its parameter, with
    /// the way down from there on [`Checks::demands`]. 1 step a level.
    fn argument(&mut self, c: &Checker, site: At, mut part: u32) -> At {
        loop {
            #[cfg(test)]
            super::steps::tick();
            self.checks.fuel = self.checks.fuel.saturating_sub(1);
            let row = self.checks.parts[part as usize];
            if row.parent == NONE {
                let node = node_of(c, site.node);
                let node = child_of(c, site.manifest, node, row.at);
                let node = node.expect("a use has an argument a parameter");
                return At { node, ..site };
            }
            self.checks.demands.push(part);
            part = row.parent;
        }
    }

    /// The type `at` with its head expanded, as an abstract machine that
    /// makes no type: a use goes on in the manifest of its declaration, a
    /// parameter in the argument, and a demand in the child of the structure
    /// it was waiting for. With `reach` it ends where the last demand does;
    /// without, a type whose head is known not to be a parameter can be the
    /// answer when `part` asks only which one it is.
    ///
    /// The demands above `base` are taken off on every way out. 1 step an
    /// expansion, a parameter and a level of a demand. Where the head of a
    /// type was asked for in its own declaration it is kept
    /// ([`Checks::heads`]), so a chain is passed once.
    ///
    /// A private abbreviation is expanded like another; [`Checks::private`]
    /// says whether one was on the way to the answer.
    fn evaluate(&mut self, c: &Checker, at: At, base: usize, reach: bool, part: bool) -> Head {
        self.checks.passed.clear();
        self.checks.private = NONE;
        let head = self.evaluate_from(c, at, base, reach, part);
        self.checks.demands.truncate(base);
        let known = match head {
            Head::Part(part) => part + 2,
            Head::Structure(_) => NO_PART,
            _ => return head,
        };
        let private = match self.checks.private {
            count if count == NONE || known == NO_PART => 0,
            count => count as usize,
        };
        while let Some(node) = self.checks.passed.pop() {
            let through = match self.checks.passed.len() < private {
                true => THROUGH_PRIVATE,
                false => 0,
            };
            self.checks.heads[node as usize] = known | through;
        }
        head
    }

    /// The loop of [`Decls::evaluate`], which states its cost.
    fn evaluate_from(
        &mut self,
        c: &Checker,
        mut at: At,
        base: usize,
        reach: bool,
        part: bool,
    ) -> Head {
        let mut demanded = self.checks.demands.len() > base;
        if reach && !demanded {
            return Head::Reached(at);
        }
        let mut uses = Repeats::new(at);
        let mut closed = Repeats::new((NONE, NONE));
        while self.checks.fuel != 0 {
            #[cfg(test)]
            super::steps::tick();
            self.checks.fuel -= 1;
            if at.env == NONE && !demanded && at.node != NONE {
                match self.checks.heads[at.node as usize] {
                    UNKNOWN => self.checks.passed.push(at.node),
                    NO_PART if part => return Head::Structure(at),
                    NO_PART => {}
                    known => {
                        self.expanded_private(known & THROUGH_PRIVATE != 0);
                        return Head::Part((known & !THROUGH_PRIVATE) - 2);
                    }
                }
            }
            let node = node_of(c, at.node);
            if node.tag() == VAR {
                let slot = self.checks.slots[at.node as usize];
                if slot == NONE {
                    if let Some(argument) = self.direct_argument(c, at) {
                        at = argument;
                        continue;
                    }
                    return match self.unbuilt_site(c, at.env) {
                        Some(index) => Head::Needs(index),
                        None if at.env == NONE && !demanded => Head::Free(at.node),
                        None => Head::Stuck,
                    };
                }
                if at.env == NONE {
                    return if demanded { Head::Stuck } else { Head::Part(slot) };
                }
                at = self.argument(c, self.checks.entered[at.env as usize].site, slot);
            } else if at.env != NONE
                && is_row(c, node)
                && !self.checks.row_of(c, at.manifest, at.node).closed
            {
                // An open row is one of a parameter, and the argument can have
                // more names.
                let slot = self.checks.slots[at.node as usize];
                if slot != NONE {
                    at = self.argument(c, self.checks.entered[at.env as usize].site, slot);
                } else if let Some(argument) = self.direct_argument(c, at) {
                    at = argument;
                    continue;
                } else {
                    return match self.unbuilt_site(c, at.env) {
                        Some(index) => Head::Needs(index),
                        None => Head::Stuck,
                    };
                }
            } else if let Some(index) = abbreviation(c, node) {
                let info = c.types.info(index);
                let root = root_of(c, info.manifest);
                let private = info.flags & ABBREV == 0;
                match self.checks.heads.get(root as usize).copied() {
                    None | Some(UNKNOWN) => {}
                    Some(NO_PART) if part && !demanded => return Head::Structure(at),
                    Some(NO_PART) => {}
                    Some(known) => {
                        self.expanded_private(private || known & THROUGH_PRIVATE != 0);
                        at = self.argument(c, at, (known & !THROUGH_PRIVATE) - 2);
                        demanded = self.checks.demands.len() > base;
                        continue;
                    }
                }
                let depth = self.checks.demands.len();
                // Any two uses of a type without parameters are one.
                let this = (index, if info.arity == 0 { NONE } else { at.node });
                if uses.met(at, depth) || is_closed(c, at) && closed.met(this, depth) {
                    return Head::Cyclic;
                }
                self.expanded_private(private);
                at = At {
                    node: root,
                    manifest: info.manifest,
                    env: self.enter_use(at),
                };
            } else if !demanded {
                return Head::Structure(at);
            } else {
                let wanted = self.checks.demands.pop().expect("a demand");
                uses.answered(self.checks.demands.len());
                closed.answered(self.checks.demands.len());
                let row = self.checks.parts[wanted as usize];
                let shape = self.checks.parts[row.parent as usize].shape;
                if !same_structure(c, node, node_of(c, shape)) {
                    return Head::Stuck;
                }
                let node = if is_row(c, node) {
                    // Its row was read when the part was made.
                    let shape = self.checks.rows[&shape];
                    let used = self.checks.row_of(c, at.manifest, at.node);
                    match self.checks.row_part(c, used, shape, row.at) {
                        None => return Head::Stuck,
                        part => part,
                    }
                } else {
                    child_of(c, at.manifest, node, row.at)
                };
                at.node = node.expect("a structure of the shape has the child");
                if reach && self.checks.demands.len() == base {
                    return Head::Reached(at);
                }
            }
            demanded = self.checks.demands.len() > base;
        }
        Head::Endless
    }

    /// The evaluation under way expands a private abbreviation, if `private`.
    /// O(1).
    #[inline]
    fn expanded_private(&mut self, private: bool) {
        if private {
            self.checks.private = self.checks.passed.len() as u32;
        }
    }

    /// The type that stands for `part` at `site`, as it is written there: no
    /// variable with a part inside an expansion. [`Decls::argument`] and
    /// [`Decls::evaluate`], again for each such variable on the way, all from
    /// one [`Checks::fuel`]: an argument can be below itself.
    fn bound(&mut self, c: &Checker, mut site: At, mut part: u32) -> Head {
        let base = self.checks.demands.len();
        let mut uses = Repeats::new((site, part));
        let mut closed = Repeats::new((NONE, part));
        while self.checks.fuel != 0 {
            #[cfg(test)]
            super::steps::tick();
            if uses.met((site, part), 0)
                || is_closed(c, site) && closed.met((site.node, part), 0)
            {
                self.checks.demands.truncate(base);
                return Head::Cyclic;
            }
            let at = self.argument(c, site, part);
            let head = self.evaluate(c, at, base, true, false);
            match head {
                Head::Reached(at) if at.env != NONE && node_of(c, at.node).tag() == VAR => {
                    part = self.checks.slots[at.node as usize];
                    if part == NONE {
                        return head;
                    }
                    site = self.checks.entered[at.env as usize].site;
                }
                _ => return head,
            }
        }
        self.checks.demands.truncate(base);
        Head::Endless
    }

    /// What the types inside the expansion entered at `env` depend on: that
    /// use, and for one without a variable only which it is, so that a
    /// parameter that holds itself has its parts once. O(1).
    fn place(&self, c: &Checker, env: u32) -> u32 {
        match self.checks.entered.get(env as usize) {
            Some(entered) if is_closed(c, entered.site) => entered.site.node | 1 << 31,
            _ => env,
        }
    }

    /// O(1): the type whose expansion was entered at `env`, when its parts
    /// are not built.
    fn unbuilt_site(&self, c: &Checker, env: u32) -> Option<u32> {
        let site = self.checks.entered.get(env as usize)?.site;
        let index = abbreviation(c, node_of(c, site.node))?;
        (!self.has_parts(index)).then_some(index)
    }

    /// The argument for the variable `at` of an expansion whose type's parts
    /// are not built and wait for the ones under way, when the variable is a
    /// parameter as it stands (`type rec t<'a, 'b> = array<'b> constraint
    /// 'a = t<'x, int>`). 1 step a parameter; O(1) unless [`Checks::direct`].
    fn direct_argument(&self, c: &Checker, at: At) -> Option<At> {
        if !self.checks.direct {
            return None;
        }
        let index = self.unbuilt_site(c, at.env)?;
        let info = c.types.info(index);
        let position = (0..u32::from(info.arity)).find(|&position| {
            #[cfg(test)]
            super::steps::tick();
            parameter(c, info.manifest, position) == at.node
        })?;
        let site = self.checks.entered[at.env as usize].site;
        let node = child_of(c, site.manifest, node_of(c, site.node), position)?;
        Some(At { node, ..site })
    }

    /// O(1): a parameter of the type, an abbreviation, names the type itself,
    /// as it is written.
    pub(super) fn names_itself(&self, index: u32) -> bool {
        self.loops(index) & NAMES_ITSELF != 0
    }

    /// O(1): what the parameters of the type name leads back to the type, or
    /// to another that does. The use of it there is never checked, and to
    /// expand it needs the expansion it stands in.
    pub(super) fn leads_back(&self, index: u32) -> bool {
        self.loops(index) & LOOPS != 0
    }

    fn loops(&self, index: u32) -> u8 {
        self.checks.loops.get(index as usize).copied().unwrap_or(0)
    }

    /// [`Checks::loops`] of the types on [`Checks::order`], which have
    /// parameters that are no distinct variables, among the types from `first`
    /// on: a walk from the parameters of each through the abbreviations they
    /// name, their parameters and their manifests. Those that reach a type
    /// under way, or one that does, loop. Types before `first` name none of
    /// these. 2 steps a type that is reached and 1 a node.
    fn find_loops(&mut self, c: &Checker, first: u32) {
        self.checks.loops.resize(c.types.rows.len(), 0);
        self.checks.found.clear();
        self.checks.leads.clear();
        for at in 0..self.checks.order.len() {
            self.lead(c, first, self.checks.order[at], false);
            while let Some(top) = self.checks.leads.last_mut() {
                #[cfg(test)]
                super::steps::tick();
                if let Some(&entry) = self.checks.found.get(top.next as usize) {
                    top.next += 1;
                    self.lead(c, first, entry & !DONE, entry & DONE != 0);
                    continue;
                }
                let Leads {
                    type_index,
                    manifest,
                    first,
                    ..
                } = *top;
                self.checks.found.truncate(first as usize);
                self.checks.leads.pop();
                let loops = &mut self.checks.loops[type_index as usize];
                let (done, looping) = match manifest {
                    true => (MANIFEST_DONE, *loops & MANIFEST_LOOPS != 0),
                    false => (PARAMS_DONE, *loops & LOOPS != 0),
                };
                *loops |= done;
                if looping {
                    self.above_loops();
                }
            }
        }
    }

    /// What is under way in [`Decls::find_loops`] loops. O(1).
    fn above_loops(&mut self) {
        if let Some(above) = self.checks.leads.last() {
            let bit = if above.manifest {
                MANIFEST_LOOPS
            } else {
                LOOPS
            };
            self.checks.loops[above.type_index as usize] |= bit;
        }
    }

    /// The parameters of a type, or its manifest, are reached by
    /// [`Decls::find_loops`]: the abbreviations they name join
    /// [`Checks::found`], each twice, for a manifest with [`DONE`]. 1 step a
    /// node, the first time.
    fn lead(&mut self, c: &Checker, first: u32, type_index: u32, manifest: bool) {
        let loops = &mut self.checks.loops[type_index as usize];
        let [open, done, looping] = match manifest {
            true => [MANIFEST_OPEN, MANIFEST_DONE, MANIFEST_LOOPS],
            false => [PARAMS_OPEN, PARAMS_DONE, LOOPS],
        };
        if *loops & open != 0 {
            if *loops & done == 0 || *loops & looping != 0 {
                self.above_loops();
            }
            return;
        }
        *loops |= open;
        let info = c.types.info(type_index);
        let below = self.checks.found.len() as u32;
        self.checks.leads.push(Leads {
            type_index,
            manifest,
            first: below,
            next: below,
        });
        let mut nodes = std::mem::take(&mut self.checks.passed);
        nodes.clear();
        if manifest {
            nodes.push(root_of(c, info.manifest));
        } else if info.reserved & PLAIN_PARAMS == 0 {
            nodes.extend((0..u32::from(info.arity)).map(|at| parameter(c, info.manifest, at)));
        }
        let met = self.checks.fresh_marks();
        while let Some(node) = nodes.pop() {
            #[cfg(test)]
            super::steps::tick();
            if node == NONE || std::mem::replace(&mut self.checks.marks[node as usize], met) == met
            {
                continue;
            }
            let row = node_of(c, node);
            if row.tag() == CONSTR && row.a >= first {
                let named = c.types.info(row.a);
                if named.flags & (ABBREV | PRIVATE) != 0 && named.flags & ALIAS == 0 {
                    self.checks.found.extend([row.a, row.a | DONE]);
                }
                if row.a == type_index && !manifest {
                    self.checks.loops[type_index as usize] |= NAMES_ITSELF;
                }
            }
            let mut at = 0;
            while let Some(child) = child_of(c, info.manifest, row, at) {
                nodes.push(child);
                at += 1;
            }
        }
        self.checks.passed = nodes;
    }

    /// O(1): the parts of a type were built.
    fn has_parts(&self, index: u32) -> bool {
        let built = self.checks.parts_of.get(index as usize);
        built.is_some_and(|range| range[0] != NONE)
    }

    /// O(1): the parts of an abbreviation.
    fn parts_of(&self, index: u32) -> std::ops::Range<u32> {
        match self.checks.parts_of.get(index as usize) {
            Some(&[first, len]) => first..first + len,
            None => 0..0,
        }
    }

    // -----------------------------------------------------------------------
    // The parts of the parameters.
    // -----------------------------------------------------------------------

    /// The parts of every abbreviation entered since the last group, of this
    /// unit or of another: of one with distinct variables one a parameter;
    /// of any other [`Decls::build_parts`], for which the parts of the types
    /// its parameters name come first. When those need its own, what its
    /// variables stand for is read off the arguments.
    ///
    /// Cost: 1 step a type, once a unit, 1 a parameter, and `build_parts`,
    /// again for a type that had to wait for another.
    fn new_parts(&mut self, c: &Checker) -> Result<(), Stop> {
        self.grow_tables(c);
        let checks = &mut self.checks;
        // No predefined type has an abbreviation with a parameter.
        let new = checks.types.max(self.first)..c.types.rows.len() as u32;
        let start = new.start;
        checks.types = new.end;
        checks.parts_of.resize(new.end as usize, [NONE, 0]);
        checks.order.clear();
        for index in new {
            #[cfg(test)]
            super::steps::tick();
            let info = c.types.info(index);
            if info.flags & (ABBREV | PRIVATE) == 0 || info.flags & ALIAS != 0 {
                continue;
            }
            if info.reserved & PLAIN_PARAMS == 0 {
                self.checks.order.push(index);
                continue;
            }
            let first = self.checks.parts.len() as u32;
            for at in 0..u32::from(info.arity) {
                #[cfg(test)]
                super::steps::tick();
                let node = parameter(c, info.manifest, at);
                self.checks.slots[node as usize] = first + at;
                self.checks.parts.push(Part {
                    parent: NONE,
                    at,
                    shape: VARIABLE,
                    node,
                });
            }
            self.checks.parts_of[index as usize] = [first, u32::from(info.arity)];
        }
        self.find_loops(c, start);
        self.build_waiting(c)
    }

    /// The tables by template node have a row for each. O(1) amortized a node.
    fn grow_tables(&mut self, c: &Checker) {
        let nodes = c.g.template_nodes.len();
        let checks = &mut self.checks;
        checks.slots.resize(nodes, NONE);
        checks.heads.resize(nodes, UNKNOWN);
        checks.walks.resize(nodes, UNKNOWN);
        checks.marks.resize(checks.marks.len().max(nodes), 0);
    }

    /// The parts of a declaration of the group whose manifest was read again
    /// (`Decls::settle_parameters`), and the walk of that manifest: what a
    /// variable of it was bound to can lead back to it. The parts and the
    /// walks they had are read by nobody any more. The cost of
    /// [`Decls::new_parts`] and [`Decls::walk`] for this type.
    pub(super) fn rebuild_parts(&mut self, c: &Checker, index: u32) -> Result<(), Stop> {
        self.grow_tables(c);
        self.checks.order.clear();
        if c.types.info(index).flags & (ABBREV | PRIVATE) != 0 {
            self.checks.parts_of[index as usize] = [NONE, 0];
            self.checks.order.push(index);
        }
        self.build_waiting(c)?;
        self.walk_manifest(c, index)
    }

    /// [`Decls::build_parts`] of the types on [`Checks::order`], the last
    /// first, each after those it needs.
    ///
    /// Types that need each other are built in turn, each with the parts the
    /// others found so far: in
    ///
    /// ```text
    /// type rec t0<'p, 'q> = 'x constraint 'p = ('x, 'x) constraint 'q = t1<'x, int>
    /// and t1<'p, 'q> = 'p constraint 'p = array<'x> constraint 'q = t0<int, 'x>
    /// ```
    ///
    /// `t1` has to know where `t0` has its `'x`, which the first parameter
    /// says. `Stop::Error` when all that wait were built and none found more:
    /// what they need of each other has no end.
    ///
    /// The cost of `build_parts`, again for a type that had to wait for
    /// another; of n types that need each other, up to n times for each part
    /// found by one that waits.
    fn build_waiting(&mut self, c: &Checker) -> Result<(), Stop> {
        self.checks.waiting.clear();
        // The next of `waiting`, and those built since one found more.
        let (mut turn, mut idle) = (0, 0);
        while let Some(&index) = self.checks.order.last() {
            if self.has_parts(index) {
                self.checks.order.pop();
                continue;
            }
            let before = self.checks.parts_of[index as usize][1];
            let state = match self.build_parts(c, index)? {
                Built::Done => {
                    self.checks.direct = false;
                    idle = 0;
                    continue;
                }
                state => state,
            };
            if before == 0 {
                self.checks.waiting.push(index);
            }
            match state {
                Built::Needs(needed) => {
                    self.checks.parts_of[index as usize][1] = before.max(1);
                    if self.checks.parts_of[needed as usize][1] == 0 {
                        self.checks.order.push(needed);
                    } else {
                        self.checks.direct = true;
                    }
                }
                Built::Waits { found, cyclic } => {
                    // One without a first part and with a length waits.
                    // The length never falls, so the turns end.
                    self.checks.parts_of[index as usize][1] = before.max(found + 1);
                    if found + 1 > before {
                        idle = 0;
                    }
                    if idle == 0 {
                        self.checks.cyclic = cyclic;
                    }
                    idle += 1;
                    if idle > self.checks.waiting.len() {
                        return Err(Stop::Error);
                    }
                    loop {
                        #[cfg(test)]
                        super::steps::tick();
                        let next = self.checks.waiting[turn % self.checks.waiting.len()];
                        turn += 1;
                        if !self.has_parts(next) {
                            self.checks.order.push(next);
                            break;
                        }
                    }
                }
                Built::Done => unreachable!("handled above"),
            }
        }
        self.checks.cyclic = NONE;
        let parts = self.checks.parts.len();
        self.checks.kept.resize(parts, 0);
        let marks = self.checks.part_marks.len().max(parts);
        self.checks.part_marks.resize(marks, 0);
        Ok(())
    }

    /// The parts of an abbreviation with a parameter that is no variable, or
    /// two that are one: its parameters, then every type below them that is
    /// met first there, in the order OCaml unifies them with the arguments
    /// (`subst`, compiler/ml/ctype.ml:1129-1130). A variable met first keeps
    /// what it is unified with, whatever a later parameter brings: the later
    /// one is [`SAME`]. Below an abbreviation the types of its expansion are
    /// read, and what that does not have, has no part. The type whose parts
    /// have to be built before is the answer, and nothing is kept then.
    ///
    /// With [`Checks::direct`] a type of the parameters that asks for the parts
    /// of a type that waits comes again after the others. When none of those
    /// left can be read, the parts found stay until the next time.
    ///
    /// 2 steps a node of the parameters and what [`Decls::evaluate`] takes,
    /// which one [`LIMIT`] bounds for all of them, those that come again too.
    fn build_parts(&mut self, c: &Checker, index: u32) -> Result<Built, Stop> {
        let info = c.types.info(index);
        let template = c.types.manifests[info.manifest as usize].template;
        let nodes = template.nodes as usize..(template.nodes + template.node_len) as usize;
        if self.checks.parts_of[index as usize][1] > 1 {
            // What it found the last time.
            self.checks.slots[nodes.clone()].fill(NONE);
            self.checks.heads[nodes.clone()].fill(UNKNOWN);
        }
        let first = self.checks.parts.len() as u32;
        let entered = self.checks.entered.len();
        self.checks.items.clear();
        for at in 0..u32::from(info.arity) {
            #[cfg(test)]
            super::steps::tick();
            let node = parameter(c, info.manifest, at);
            self.checks.items.push(Item {
                at: At {
                    node,
                    manifest: info.manifest,
                    env: NONE,
                },
                flags: first + at,
            });
            self.checks.parts.push(Part {
                parent: NONE,
                at,
                shape: VARIABLE,
                node: NONE,
            });
        }
        self.checks.items.reverse();
        if self.checks.direct {
            // The parameters that are variables first (they are popped from
            // the end): of `t<'a, 'b>` with `constraint 'a = t<'x, 'b>` the
            // second has `'b`. A use that `t` left in its own argument has a
            // variable for the first (`Decls::push_arguments`).
            self.checks
                .items
                .sort_by_key(|item| node_of(c, item.at.node).tag() == VAR);
        }
        self.checks.fuel = LIMIT;
        self.checks.later.clear();
        self.checks.structures.clear();
        // The parts found since the last time round.
        let mut progress = false;
        let mut stopped = Ok(Built::Done);
        loop {
            let Some(Item { at, flags: part }) = self.checks.items.pop() else {
                if !progress || self.checks.later.is_empty() {
                    break;
                }
                progress = false;
                let checks = &mut self.checks;
                checks.items.append(&mut checks.later);
                checks.items.reverse();
                continue;
            };
            #[cfg(test)]
            super::steps::tick();
            let head = self.shape_of_part(c, at, part);
            let at = match head {
                Head::Structure(at) => at,
                Head::Needs(needed) => {
                    let waits = self.checks.parts_of[needed as usize][1] != 0;
                    if self.checks.direct && waits {
                        self.checks.later.push(Item { at, flags: part });
                        continue;
                    }
                    stopped = Ok(Built::Needs(needed));
                    break;
                }
                Head::Cyclic => {
                    self.checks.cyclic = self.named_by(c, at, index);
                    stopped = Err(Stop::Error);
                    break;
                }
                Head::Endless => {
                    stopped = Err(TOO_LONG);
                    break;
                }
                // A variable, or a type that has a part.
                Head::Part(_) | Head::Free(_) | Head::Stuck | Head::Reached(_) => {
                    progress = true;
                    continue;
                }
            };
            progress = true;
            let node = node_of(c, at.node);
            let row = is_row(c, node);
            if !row && let Some(reason) = c.unplaced(node) {
                stopped = Err(Stop::Declined(reason));
                break;
            }
            self.checks.parts[part as usize].shape = at.node;
            // What is below a structure met before has its part there.
            let key = u64::from(self.place(c, at.env)) << 32 | u64::from(at.node);
            if !childless(node) && !self.checks.structures.insert(key) {
                continue;
            }
            if self.checks.parts.len() as u32 - first > PARTS {
                stopped = Err(TOO_LONG);
                break;
            }
            let children = self.checks.items.len();
            let row = row.then(|| self.checks.row_of(c, at.manifest, at.node));
            let mut index = 0;
            while let Some(child) = match row {
                Some(row) if row.start + index == row.end => None,
                Some(row) => Some(self.checks.row_parts[(row.start + index) as usize].node),
                None => child_of(c, at.manifest, node, index),
            } {
                #[cfg(test)]
                super::steps::tick();
                if row.is_some() && child == NONE {
                    // A tag without a type.
                    index += 1;
                    continue;
                }
                let child = At { node: child, ..at };
                let row = self.checks.parts.len() as u32;
                self.checks.parts.push(Part {
                    parent: part,
                    at: index,
                    shape: VARIABLE,
                    node: NONE,
                });
                index += 1;
                self.checks.items.push(Item {
                    at: child,
                    flags: row,
                });
            }
            self.checks.items[children..].reverse();
        }
        if let (Ok(Built::Done), Some(&Item { at, .. })) = (&stopped, self.checks.later.first()) {
            stopped = Ok(Built::Waits {
                found: self.checks.parts.len() as u32 - first,
                cyclic: self.named_by(c, at, index),
            });
        }
        self.checks.later.clear();
        self.checks.items.clear();
        self.checks.entered.truncate(entered);
        if let Ok(Built::Waits { .. }) = stopped {
            return stopped;
        }
        if !matches!(stopped, Ok(Built::Done)) {
            self.checks.parts.truncate(first as usize);
            self.checks.slots[nodes.clone()].fill(NONE);
            self.checks.heads[nodes].fill(UNKNOWN);
            return stopped;
        }
        let len = self.checks.parts.len() as u32 - first;
        self.checks.parts_of[index as usize] = [first, len];
        self.written_parts(c, index);
        Ok(Built::Done)
    }

    /// The abbreviation without an end that a parameter of `index` names at
    /// `at`: the one OCaml reports (`check_well_founded_manifest`,
    /// compiler/ml/typedecl.ml:988-993), since its expansion is what never
    /// ends. `NONE` for one with parameters: OCaml's walk of it ends with a
    /// cycle elsewhere, or not at all and a later check refuses the group
    /// (`type rec t<'p> = array<'x> constraint 'p = t<'x>`: `'x` cannot be
    /// deduced). O(1).
    #[cold]
    fn named_by(&self, c: &Checker, at: At, index: u32) -> u32 {
        abbreviation(c, node_of(c, at.node))
            .filter(|&named| self.in_group(named))
            .or(Some(index))
            .filter(|&named| c.types.info(named).arity == 0)
            .unwrap_or(NONE)
    }

    /// [`WRITTEN`] of the parts the manifest of a type has, and [`PASSED`]
    /// of those above them. 1 step a node of the manifest and one a part.
    fn written_parts(&mut self, c: &Checker, index: u32) {
        let parts = self.parts_of(index);
        let manifest = c.types.info(index).manifest;
        let met = self.checks.fresh_marks();
        self.checks.kept.resize(self.checks.parts.len(), 0);
        self.checks.found.clear();
        self.checks.found.push(root_of(c, manifest));
        while let Some(node) = self.checks.found.pop() {
            #[cfg(test)]
            super::steps::tick();
            if node == NONE
                || std::mem::replace(&mut self.checks.marks[node as usize], met) == met
            {
                continue;
            }
            // A type below a part is below what stands for that.
            let slot = self.checks.slots[node as usize];
            if slot != NONE {
                self.checks.kept[slot as usize] |= WRITTEN;
                continue;
            }
            let row = node_of(c, node);
            let mut at = 0;
            while let Some(child) = child_of(c, manifest, row, at) {
                self.checks.found.push(child);
                at += 1;
            }
        }
        let rows = !self.checks.rows.is_empty();
        for part in parts.clone().filter(|_| rows) {
            #[cfg(test)]
            super::steps::tick();
            let Part { parent, at, .. } = self.checks.parts[part as usize];
            if parent == NONE {
                continue;
            }
            let shape = self.checks.parts[parent as usize].shape;
            let above = self.checks.kept[parent as usize] & OPTIONAL;
            let own = self.checks.rows.get(&shape).is_some_and(|row| {
                self.checks.row_parts[(row.start + at) as usize].optional
            });
            self.checks.kept[part as usize] |= above | if own { OPTIONAL } else { 0 };
        }
        for part in parts.clone().rev() {
            #[cfg(test)]
            super::steps::tick();
            let parent = self.checks.parts[part as usize].parent;
            if parent != NONE && self.checks.kept[part as usize] & (WRITTEN | PASSED) != 0 {
                self.checks.kept[parent as usize] |= PASSED;
            }
        }
    }

    /// The rows by which the kernel expands a type whose parameters are no
    /// distinct variables ([`Projected`]), once each of its uses is known to
    /// be an instance of it: the parts its manifest has, and those above
    /// them. `expand::PROJECTS` on its row. Not for one whose parameters lead
    /// back to the type: that use is never checked, and its expansion can have
    /// a clash. O(1) for such a type and any other, and for
    /// one that has them; 1 step a part.
    pub(super) fn install_projection(&mut self, c: &mut Checker, index: u32) {
        let info = c.types.info(index);
        let abbreviation = info.flags & (ABBREV | PRIVATE) != 0 && info.flags & ALIAS == 0;
        if !abbreviation || info.reserved & (PLAIN_PARAMS | PROJECTS) != 0 || self.leads_back(index)
        {
            return;
        }
        let nodes = c.types.manifests[info.manifest as usize].template.nodes;
        let first = c.types.projected.len();
        let parts = self.parts_of(index);
        // Below an object or a variant the kernel unifies the arguments with an
        // instance of the parameters, as OCaml does: it looks for no names.
        let rows = !self.checks.rows.is_empty();
        if rows && parts.clone().any(|part| {
            #[cfg(test)]
            super::steps::tick();
            let shape = self.checks.parts[part as usize].shape;
            self.checks.kept[part as usize] & PASSED != 0 && is_row(c, node_of(c, shape))
        }) {
            return;
        }
        self.checks.found.clear();
        for part in parts.clone() {
            #[cfg(test)]
            super::steps::tick();
            self.checks.found.push((c.types.projected.len() - first) as u32);
            let kept = self.checks.kept[part as usize];
            if kept & (WRITTEN | PASSED) == 0 {
                continue;
            }
            let Part {
                parent,
                at,
                shape,
                node,
            } = self.checks.parts[part as usize];
            c.types.projected.push(Projected {
                parent: match parent {
                    NONE => NONE,
                    _ => self.checks.found[(parent - parts.start) as usize],
                },
                at,
                shape: if kept & PASSED != 0 { shape } else { NONE },
                node: if kept & WRITTEN != 0 { node - nodes } else { NONE },
            });
        }
        self.checks.found.clear();
        let rows = [first as u32, (c.types.projected.len() - first) as u32];
        if c.types.projected_of.len() <= index as usize {
            c.types.projected_of.resize(index as usize + 1, [0, 0]);
        }
        c.types.projected_of[index as usize] = rows;
        c.types.rows[index as usize].reserved |= PROJECTS;
    }
}

impl Decls {
    /// The type of the parameters at `at` gets `part`, unless it has one
    /// ([`SAME`]): the type itself, written in the parameters or reached
    /// there from inside an expansion, and a variable that is all its
    /// expansion leaves. Its structure, if it has one, is the answer.
    fn shape_of_part(&mut self, c: &Checker, mut at: At, part: u32) -> Head {
        let mut variables = Repeats::new(at);
        while at.env != NONE && node_of(c, at.node).tag() == VAR {
            if variables.met(at, 0) {
                return Head::Cyclic;
            }
            let slot = self.checks.slots[at.node as usize];
            if slot == NONE {
                if let Some(argument) = self.direct_argument(c, at) {
                    at = argument;
                    continue;
                }
                return match self.unbuilt_site(c, at.env) {
                    Some(index) => Head::Needs(index),
                    None => Head::Stuck,
                };
            }
            let site = self.checks.entered[at.env as usize].site;
            match self.bound(c, site, slot) {
                Head::Reached(next) => at = next,
                stopped => return stopped,
            }
        }
        if at.env == NONE {
            let slot = &mut self.checks.slots[at.node as usize];
            if *slot != NONE && *slot != part {
                self.checks.parts[part as usize].shape = SAME;
                return Head::Part(*slot);
            }
            *slot = part;
            self.checks.parts[part as usize].node = at.node;
        }
        let base = self.checks.demands.len();
        let head = self.evaluate(c, at, base, false, false);
        if let Head::Free(node) = head
            && self.checks.slots[node as usize] == NONE
        {
            // An abbreviation that is its argument, or the variable itself:
            // the body has the variable, not the use around it.
            self.checks.slots[node as usize] = part;
            self.checks.parts[part as usize].node = node;
        }
        head
    }
}

/// O(1): the template node of a parameter.
fn parameter(c: &Checker, manifest: u32, at: u32) -> u32 {
    let first = c.types.manifests[manifest as usize].params;
    target(c, manifest, c.types.roots[(first + at) as usize])
}

// ---------------------------------------------------------------------------
// What a type keeps, and that it does not keep itself.
// ---------------------------------------------------------------------------

impl Decls {
    /// O(1): the type index is one of the group's. One above them is of a type
    /// of another unit that an annotation of the group named first.
    fn in_group(&self, type_index: u32) -> bool {
        (self.group..self.group + self.group_len).contains(&type_index)
    }

    /// Steps 12 to 15 for the group just installed (compiler/ml/typedecl.ml:
    /// 1601-1625): `Stop::Error` for `Recursive_abbrev`, `Cycle_in_def`,
    /// `Parameters_differ` and `Unbound_type_var`. CHECKER_REWRITE 10.16 and
    /// 10.21 have the rules and why they refuse what OCaml's walks refuse.
    ///
    /// Cost: 2 steps a node of each declaration ([`Decls::visit`]), those of
    /// [`Decls::new_parts`], and of [`Decls::walk`] for every manifest; and
    /// [`Decls::same_parameters`] for a group that has a use an expansion
    /// drops.
    pub(super) fn check_recursion(
        &mut self,
        c: &mut Checker,
        foreign: &ForeignTypes,
    ) -> Result<(), Stop> {
        let group = self.group..self.group + self.group_len;
        let mut own = c.g.template_nodes.len() as u32;
        for type_index in group.clone() {
            if self.rows[type_index as usize].manifest.0 != NONE {
                let manifest = c.types.info(type_index).manifest as usize;
                own = own.min(c.types.manifests[manifest].template.nodes);
            }
        }
        let checks = &mut self.checks;
        checks.own = own;
        checks.work.clear();
        checks.below.clear();
        checks.member_parts = false;
        checks.any_dropped = false;
        checks.dropped.clear();
        checks.stuck.clear();
        checks.finished.clear();
        checks.entered.clear();
        checks.demands.clear();
        checks.cyclic = NONE;
        checks.unbound = false;
        let others = checks.others as usize..foreign.rows.len();
        checks.others = others.end as u32;
        let aliased = checks.aliased as usize..foreign.own.rows.len();
        checks.aliased = aliased.end as u32;
        self.new_parts(c)?;
        let others = foreign.rows[others].iter().map(|row| row.type_index);
        let aliased = foreign.own.rows[aliased].iter().map(|row| row.type_index);
        for type_index in others.chain(aliased) {
            #[cfg(test)]
            super::steps::tick();
            self.walk_manifest(c, type_index)?;
            // Its own unit, or its own group, checked its uses.
            self.install_projection(c, type_index);
        }
        for type_index in group.clone() {
            self.visit_declaration(c, type_index)?;
        }
        for type_index in group {
            self.walk_manifest(c, type_index)?;
        }
        if !self.checks.dropped.is_empty() {
            self.checks.any_dropped = true;
            self.walk(c, NONE, NONE, NONE)?;
        }
        if self.checks.member_parts {
            self.walk_members(c)?;
        }
        self.walk_parameters(c)
    }

    /// O(1): [`Decls::stop_expansions`] ran for this group.
    pub(super) fn stopped_expansions(&self) -> bool {
        !self.checks.stuck.is_empty()
    }

    /// A manifest with a use that is no instance of its declaration, which
    /// step 18 refuses, is not expanded by it: OCaml's expansion of the use
    /// has a clash, and here it could unfold for ever (`type a<'x> = g<'b>
    /// constraint 'x = ('b, 'c)` and `type rec t<'x> = a<t<'x>>`, where `g`
    /// drops its argument, so no type is below itself). 1 step a declaration
    /// and a search among the uses. Runs for a unit that is refused.
    #[cold]
    pub(super) fn stop_expansions(&mut self, c: &mut Checker) {
        if self.checks.stuck.is_empty() {
            return;
        }
        self.checks.stuck.sort_unstable();
        for type_index in self.group..self.group + self.group_len {
            #[cfg(test)]
            super::steps::tick();
            let info = &mut c.types.rows[type_index as usize];
            if self.checks.stuck.binary_search(&info.manifest).is_ok() {
                info.flags &= !(ABBREV | PRIVATE);
            }
        }
    }

    /// What a constraint wrote stands in the declaration too: the parameters
    /// of the group's abbreviations that are no distinct variables, walked as
    /// dropped arguments are. Step 18 does not read them, so a use there that
    /// is no instance of its declaration is not [`Checks::stuck`]. 1 step a
    /// declaration and a parameter, and 2 a node.
    fn walk_parameters(&mut self, c: &Checker) -> Result<(), Stop> {
        for type_index in self.group..self.group + self.group_len {
            #[cfg(test)]
            super::steps::tick();
            let info = c.types.info(type_index);
            if info.flags & (ABBREV | PRIVATE) == 0 || info.reserved & PLAIN_PARAMS != 0 {
                continue;
            }
            for at in 0..u32::from(info.arity) {
                #[cfg(test)]
                super::steps::tick();
                let node = parameter(c, info.manifest, at);
                self.checks.dropped.push(At {
                    node,
                    manifest: info.manifest,
                    env: NONE,
                });
            }
        }
        if self.checks.dropped.is_empty() {
            return Ok(());
        }
        let stuck = self.checks.stuck.len();
        self.walk(c, NONE, NONE, NONE)?;
        self.checks.stuck.truncate(stuck);
        Ok(())
    }

    /// The members of the group's declarations, for a group in which one has
    /// a use whose parameters are no distinct variables: what such a use
    /// keeps is not on the way of [`Decls::visit`]. Their types are captured
    /// as one tuple a declaration, and walked as a dropped argument is. 2
    /// steps a node.
    fn walk_members(&mut self, c: &mut Checker) -> Result<(), Stop> {
        for type_index in self.group..self.group + self.group_len {
            let types = self.types_of(self.rows[type_index as usize]);
            if types.is_empty() {
                continue;
            }
            let manifest = super::decl::capture_types(c, &self.types[types]);
            let node = root_of(c, manifest);
            self.checks.dropped.push(At {
                node,
                manifest,
                env: NONE,
            });
        }
        let nodes = c.g.template_nodes.len();
        self.checks.slots.resize(nodes, NONE);
        self.checks.heads.resize(nodes, UNKNOWN);
        self.checks.walks.resize(nodes, UNKNOWN);
        self.checks.marks.resize(self.checks.marks.len().max(nodes), 0);
        self.walk(c, NONE, NONE, NONE)
    }

    /// The walk of one type of a manifest: which parts of its declaration
    /// its full expansion keeps ([`Checks::sets`], [`Checks::kept`]), and
    /// `Stop::Error` when a type is below itself (`Recursive_abbrev`,
    /// `Cycle_in_def`: `check` of `check_well_founded`, compiler/ml/
    /// typedecl.ml:933-986). Without a type, the walk of
    /// [`Checks::dropped`], each with nothing above it (972-974).
    ///
    /// Below a use of an abbreviation is what its expansion keeps of the
    /// arguments, each where it is written; and below one of the group its
    /// manifest and every argument (`to_check`, 961-968). A type reached in
    /// another declaration has a walk of its own, once, and what stands for
    /// the parts that one keeps goes on in this one. So a type is below
    /// itself when a node is entered on the way from it, or a walk under way
    /// is asked for.
    ///
    /// The walks are on a stack of their own. 2 steps a node for each walk
    /// that meets it and has not met it, which is one walk a declaration
    /// and one for each type that a use reaches inside it; 1 a part kept at
    /// each use; and [`Decls::bound`] for each part of a use whose
    /// parameters are no distinct variables.
    fn walk(
        &mut self,
        c: &Checker,
        node: u32,
        manifest: u32,
        type_index: u32,
    ) -> Result<(), Stop> {
        self.open_walk(node, manifest, type_index);
        let result = self.walks(c);
        self.checks.stack.clear();
        self.checks.items.clear();
        self.checks.found.clear();
        self.checks.entered.clear();
        self.checks.demands.clear();
        result
    }

    /// [`Decls::walk`] of the manifest of a type that is an abbreviation and
    /// has had none. O(1) else.
    fn walk_manifest(&mut self, c: &Checker, index: u32) -> Result<(), Stop> {
        let info = c.types.info(index);
        if info.flags & (ABBREV | PRIVATE) == 0 || info.flags & ALIAS != 0 {
            return Ok(());
        }
        let root = root_of(c, info.manifest);
        match self.checks.walks.get(root as usize) {
            Some(&UNKNOWN) => self.walk(c, root, info.manifest, index),
            Some(_) => Ok(()),
            None => {
                self.finish(index);
                Ok(())
            }
        }
    }

    /// O(1): an abbreviation of the group comes after those done before
    /// ([`Checks::finished`]).
    fn finish(&mut self, type_index: u32) {
        if self.in_group(type_index) {
            self.checks.finished.push(type_index);
        }
    }

    /// The walk of `node` is on the way. O(1).
    fn open_walk(&mut self, node: u32, manifest: u32, type_index: u32) {
        let marks = self.checks.fresh_marks();
        self.checks.stack.push(Walk {
            node,
            manifest,
            items: self.checks.items.len() as u32,
            found: self.checks.found.len() as u32,
            marks,
            type_index,
        });
        if node != NONE {
            self.checks.walks[node as usize] = OPEN;
            let at = At {
                node,
                manifest,
                env: NONE,
            };
            self.checks.items.push(Item { at, flags: FIRST });
        }
    }

    /// The loop of [`Decls::walk`], which states its cost.
    fn walks(&mut self, c: &Checker) -> Result<(), Stop> {
        while let Some(&walk) = self.checks.stack.last() {
            #[cfg(test)]
            super::steps::tick();
            if self.checks.items.len() as u32 == walk.items {
                match self.checks.dropped.pop() {
                    Some(at) if walk.node == NONE => self.checks.items.push(Item { at, flags: SILENT }),
                    Some(at) => {
                        self.checks.dropped.push(at);
                        self.close_walk(c, walk);
                    }
                    None => self.close_walk(c, walk),
                }
                continue;
            }
            let item = self.checks.items.pop().expect("a type to visit");
            if item.at.env != NONE {
                self.visit_elsewhere(c, item)?;
            } else {
                self.visit_here(c, item, walk)?;
            }
        }
        Ok(())
    }

    /// The walk is done: what it found is its set. 1 step a part.
    fn close_walk(&mut self, c: &Checker, walk: Walk) {
        self.checks.stack.pop();
        self.finish(walk.type_index);
        if walk.node != NONE {
            let first = self.checks.set.len() as u32;
            let found = walk.found as usize;
            self.checks.set.extend_from_slice(&self.checks.found[found..]);
            self.checks.sets.push([first, self.checks.set.len() as u32]);
            self.checks.walks[walk.node as usize] = self.checks.sets.len() as u32 + 1;
            if root_of(c, walk.manifest) == walk.node {
                for at in found..self.checks.found.len() {
                    #[cfg(test)]
                    super::steps::tick();
                    let part = self.checks.found[at] as usize;
                    self.checks.kept[part] |= KEPT;
                }
                // Those it names are known, so no chain is passed twice.
                let at = At {
                    node: walk.node,
                    manifest: walk.manifest,
                    env: NONE,
                };
                let (base, entered) = (self.checks.demands.len(), self.checks.entered.len());
                self.checks.fuel = LIMIT;
                self.evaluate(c, at, base, false, true);
                self.checks.entered.truncate(entered);
            }
        }
        self.checks.found.truncate(walk.found as usize);
    }

    /// A type inside an expansion this walk entered: what stands for it at
    /// the use when it has a part; else its own walk and what stands for the
    /// parts that keeps. 1 step a part.
    fn visit_elsewhere(&mut self, c: &Checker, item: Item) -> Result<(), Stop> {
        let site = self.checks.entered[item.at.env as usize].site;
        let node = item.at.node;
        if node == NONE {
            return Ok(());
        }
        let slot = self.checks.slots[node as usize];
        if slot != NONE {
            return self.visit_bound(c, site, slot, item.flags);
        }
        match self.checks.walks[node as usize] {
            _ if ends(c, node_of(c, node)) => {}
            OPEN => return Err(Stop::Error),
            UNKNOWN => {
                self.checks.items.push(item);
                self.open_walk(node, item.at.manifest, NONE);
            }
            done => self.visit_set(c, site, done, item.flags)?,
        }
        Ok(())
    }

    /// What stands at `site` for each part of a finished walk's set, to
    /// visit. 1 step a part and [`Decls::bound`].
    fn visit_set(&mut self, c: &Checker, site: At, done: u32, flags: u32) -> Result<(), Stop> {
        let [first, end] = self.checks.sets[done as usize - 2];
        for at in first..end {
            #[cfg(test)]
            super::steps::tick();
            self.visit_bound(c, site, self.checks.set[at as usize], flags)?;
        }
        Ok(())
    }

    /// What stands for `part` at `site`, to visit. A use that is no instance
    /// of its declaration has nothing there: step 18 refuses it.
    fn visit_bound(&mut self, c: &Checker, site: At, part: u32, flags: u32) -> Result<(), Stop> {
        self.checks.fuel = LIMIT;
        match self.bound(c, site, part) {
            Head::Reached(at) => self.checks.items.push(Item {
                at,
                flags: flags & SILENT,
            }),
            Head::Cyclic => return Err(Stop::Error),
            Head::Endless => return Err(TOO_LONG),
            _ => {}
        }
        Ok(())
    }

    /// A type of the declaration the walk is in. O(children), and for a use
    /// [`Decls::visit_set`].
    fn visit_here(&mut self, c: &Checker, item: Item, walk: Walk) -> Result<(), Stop> {
        let Item { at, mut flags } = item;
        if at.node == NONE {
            return Ok(());
        }
        let index = at.node as usize;
        if flags & LEAVE != 0 {
            let quiet = flags & SILENT != 0;
            self.checks.marks[index] = walk.marks + if quiet { QUIET } else { LEFT };
            return Ok(());
        }
        let own = at.node >= self.checks.own;
        let node = node_of(c, at.node);
        let slot = self.checks.slots[index];
        if slot != NONE {
            if flags & SILENT == 0 {
                self.find(slot, walk);
            }
            // The structure of a parameter is part of the argument, which is
            // what a use keeps. A declaration of the group is checked itself.
            if node.tag() == VAR || !own {
                return Ok(());
            }
            flags |= SILENT;
        }
        if ends(c, node) {
            return Ok(());
        }
        if flags & FIRST == 0 {
            match self.checks.walks[index] {
                UNKNOWN => {}
                OPEN => return Err(Stop::Error),
                done => {
                    if flags & SILENT == 0 {
                        let [first, end] = self.checks.sets[done as usize - 2];
                        for at in first..end {
                            #[cfg(test)]
                            super::steps::tick();
                            self.find(self.checks.set[at as usize], walk);
                        }
                    }
                    return Ok(());
                }
            }
        }
        match self.checks.marks[index].checked_sub(walk.marks) {
            Some(ENTERED) => return Err(Stop::Error),
            Some(LEFT) => return Ok(()),
            Some(QUIET) if flags & SILENT != 0 => return Ok(()),
            _ => {}
        }
        let used = abbreviation(c, node);
        if let Some(used) = used {
            let manifest = c.types.info(used).manifest;
            let root = root_of(c, manifest);
            // A manifest that is no type of its own (`char`) keeps nothing.
            let state = match self.checks.walks.get(root as usize) {
                Some(&state) => state,
                None => {
                    self.finish(used);
                    return Ok(());
                }
            };
            let clash = state == OPEN && self.clashes(c, at, used)?;
            match state {
                OPEN if clash => {
                    // OCaml's expansion of the use has a clash too, and its
                    // walk ends there (984-986). Step 18 refuses the use.
                    self.checks.stuck.push(at.manifest);
                    self.checks.marks[index] = walk.marks + ENTERED;
                    self.checks.items.push(Item {
                        at,
                        flags: flags | LEAVE,
                    });
                    for index in 0..node.arity() {
                        #[cfg(test)]
                        super::steps::tick();
                        let child = child_of(c, at.manifest, node, index).expect("an argument");
                        self.checks.items.push(Item {
                            at: At { node: child, ..at },
                            flags: SILENT,
                        });
                    }
                    return Ok(());
                }
                OPEN => return Err(Stop::Error),
                UNKNOWN => {
                    self.checks.items.push(item);
                    self.open_walk(root, manifest, used);
                    return Ok(());
                }
                _ => {}
            }
        }
        if c.breaks_cycles(node) {
            // `rec_ok` (953-957): nothing is above what is below it, and what a
            // use has only there makes no cycle, so no part is kept for it. A
            // way back to the declaration can lead through it.
            self.checks.marks[index] = walk.marks + LEFT;
            if own {
                self.checks.any_dropped = true;
                let mut index = 0;
                while let Some(child) = child_of(c, at.manifest, node, index) {
                    #[cfg(test)]
                    super::steps::tick();
                    self.checks.dropped.push(At { node: child, ..at });
                    index += 1;
                }
            }
            return Ok(());
        }
        self.checks.marks[index] = walk.marks + ENTERED;
        self.checks.items.push(Item {
            at,
            flags: flags | LEAVE,
        });
        let Some(used) = used else {
            let mut index = 0;
            while let Some(child) = child_of(c, at.manifest, node, index) {
                self.checks.items.push(Item {
                    at: At { node: child, ..at },
                    flags: flags & SILENT,
                });
                index += 1;
            }
            return Ok(());
        };
        let root = root_of(c, c.types.info(used).manifest);
        let of_group = root >= self.checks.own;
        let parts = self.parts_of(used);
        for index in 0..node.arity() {
            let child = child_of(c, at.manifest, node, index).expect("an argument");
            let argument = At { node: child, ..at };
            let kept = self.checks.kept[(parts.start + index) as usize] & KEPT != 0;
            if of_group {
                // Visited after what is kept, which is put above it.
                self.checks.items.push(Item {
                    at: argument,
                    flags: SILENT,
                });
            }
            if own && !kept {
                self.checks.any_dropped = true;
                if !of_group {
                    self.checks.dropped.push(argument);
                }
            }
        }
        if c.types.info(used).reserved & PLAIN_PARAMS != 0 {
            return self.visit_set(c, at, self.checks.walks[root as usize], flags);
        }
        // Every part the manifest has is asked for, kept or not: the kernel
        // will.
        for part in parts {
            #[cfg(test)]
            super::steps::tick();
            let kept = self.checks.kept[part as usize];
            if kept & WRITTEN == 0 {
                continue;
            }
            self.checks.fuel = LIMIT;
            match self.bound(c, at, part) {
                Head::Reached(next) if kept & KEPT != 0 => self.checks.items.push(Item {
                    at: next,
                    flags: flags & SILENT,
                }),
                Head::Reached(_) => {}
                Head::Cyclic => return Err(Stop::Error),
                Head::Endless => return Err(TOO_LONG),
                _ => self.checks.stuck.push(at.manifest),
            }
        }
        Ok(())
    }

    /// Whether an argument of the use `site` of `used` has another structure
    /// than its parameter: what would be a cycle through the use is none.
    /// Asked once for a use of a type whose walk is under way, which a
    /// refused group has. 1 step a part, [`Decls::bound`] and
    /// [`Decls::evaluate`].
    #[cold]
    fn clashes(&mut self, c: &Checker, site: At, used: u32) -> Result<bool, Stop> {
        let info = c.types.info(used);
        if info.reserved & PLAIN_PARAMS != 0 {
            return Ok(false);
        }
        let (base, entered) = (self.checks.demands.len(), self.checks.entered.len());
        let mut clash = false;
        for part in self.parts_of(used) {
            #[cfg(test)]
            super::steps::tick();
            let Part { parent, at, shape, .. } = self.checks.parts[part as usize];
            if self.checks.kept[part as usize] & OPTIONAL != 0 {
                continue;
            }
            let shape = match shape {
                VARIABLE => continue,
                SAME if parent != NONE => continue,
                // An earlier parameter has its parts.
                SAME => {
                    let node = parameter(c, info.manifest, at);
                    let own = At {
                        node,
                        manifest: info.manifest,
                        env: NONE,
                    };
                    self.checks.fuel = LIMIT;
                    match self.evaluate(c, own, base, false, false) {
                        Head::Structure(shape) => shape.node,
                        Head::Endless => return Err(TOO_LONG),
                        _ => continue,
                    }
                }
                shape => shape,
            };
            self.checks.fuel = LIMIT;
            let found = match self.bound(c, site, part) {
                Head::Reached(at) => self.evaluate(c, at, base, false, false),
                other => other,
            };
            clash = match found {
                Head::Stuck => true,
                Head::Structure(at) => !self.fits(c, at, shape),
                Head::Endless => return Err(TOO_LONG),
                _ => false,
            };
            if clash {
                break;
            }
        }
        self.checks.entered.truncate(entered);
        Ok(clash)
    }

    /// Whether the structure `at` can be an instance of `shape`, whose parts are
    /// asked for themselves. O(1) but for the first time a row is read.
    fn fits(&mut self, c: &Checker, at: At, shape: u32) -> bool {
        let node = node_of(c, at.node);
        if !same_structure(c, node, node_of(c, shape)) {
            return false;
        }
        match self.checks.rows.get(&shape) {
            Some(&shape) if shape.closed => {
                let used = self.checks.row_of(c, at.manifest, at.node);
                used.end - used.start <= shape.end - shape.start
            }
            _ => true,
        }
    }

    /// `part` is kept by the type `walk` is of. O(1).
    fn find(&mut self, part: u32, walk: Walk) {
        let mark = &mut self.checks.part_marks[part as usize];
        if std::mem::replace(mark, walk.marks) != walk.marks {
            self.checks.found.push(part);
        }
    }
}

// ---------------------------------------------------------------------------
// The declarations' own types.
// ---------------------------------------------------------------------------

impl Decls {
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

    /// Every type of one declaration: its parameters, then its manifest, then
    /// its members. A variable that no parameter holds is `Unbound_type_var`
    /// (`closed_type_decl`, compiler/ml/ctype.ml:453-477), but not in a
    /// constructor that states its result (461-462). 1 step a parameter and a
    /// member's type, and [`Decls::visit`].
    fn visit_declaration(&mut self, c: &mut Checker, type_index: u32) -> Result<(), Stop> {
        let row = self.rows[type_index as usize];
        // Three of the parameters' walk, two more for the rest: a node of a
        // parameter can be the manifest's too and has to be met there.
        let first = self.marks(6);
        for at in row.params..row.params + u32::from(row.arity) {
            let param = self.params[at as usize];
            self.visit(c, param, first, first, false)?;
        }
        if row.manifest.0 != NONE {
            self.visit(c, row.manifest, first, first + 3, false)?;
        }
        for at in row.members..row.members + row.member_len {
            let member = self.members[at as usize];
            let unbound = self.checks.unbound;
            for at in member.types().chain(member.stated()) {
                let ty = self.types[at];
                self.visit(c, ty, first, first + 3, true)?;
            }
            if member.stated().is_some() {
                self.checks.unbound = unbound;
            }
        }
        Ok(())
    }

    /// Whether the types from `first` on of `Decls::types`, the arguments of an
    /// exception, have no variable (`closed_extension_constructor`,
    /// compiler/ml/ctype.ml:479-489). [`Decls::visit`].
    pub(super) fn no_variable(&mut self, c: &mut Checker, first: usize) -> Result<bool, Stop> {
        let marks = self.marks(6);
        self.checks.unbound = false;
        for at in first..self.types.len() {
            let ty = self.types[at];
            self.visit(c, ty, marks, marks + 3, false)?;
        }
        Ok(!std::mem::take(&mut self.checks.unbound))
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
    /// path and of a finished one.
    ///
    /// Ends: a node is entered once. 2 steps a node.
    fn visit(
        &mut self,
        c: &mut Checker,
        root: Ty,
        parameters: u32,
        walk: u32,
        member: bool,
    ) -> Result<(), Stop> {
        let mut next = Some(root);
        while let Some(root) = next {
            self.checks.work.push(root);
            while let Some(ty) = self.checks.work.pop() {
                #[cfg(test)]
                super::steps::tick();
                if ty.0 & DONE != 0 {
                    *self.mark(c, Ty(ty.0 & !DONE)) = walk + LEFT;
                    continue;
                }
                let ty = c.g.repr(ty);
                let node = c.g.nodes[ty.0 as usize];
                let mark = self.mark(c, ty);
                if node.tag() == VAR {
                    if walk == parameters {
                        *mark = parameters + PARAMETER;
                    } else if *mark != parameters + PARAMETER {
                        self.checks.unbound = true;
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
                self.checks.work.push(Ty(ty.0 | DONE));
                // `rec_ok` (953-957): what is below is visited on its own.
                if c.breaks_cycles(node) {
                    self.push_below_row(c, node);
                    continue;
                }
                match abbreviation(c, node) {
                    Some(index) if !self.in_group(index) => {
                        self.push_arguments(c, node, index, member);
                    }
                    _ => {
                        let mut at = 0;
                        while let Some(child) = c.child(node, at) {
                            self.checks.work.push(child);
                            at += 1;
                        }
                    }
                }
            }
            next = self.checks.below.pop();
        }
        Ok(())
    }

    /// The types below an object or a variant join [`Checks::below`]. O(slots).
    pub(super) fn push_below_row(&mut self, c: &Checker, node: Node) {
        let below = &mut self.checks.below;
        if c.extras.descriptors[node.a as usize] == ExtraDescriptor::Object {
            below.push(c.g.lists[node.b as usize]);
        } else {
            c.each_row_type(node, |ty, _| below.push(ty));
        }
    }

    /// The next type of [`Checks::below`]. O(1).
    pub(super) fn next_below(&mut self) -> Option<Ty> {
        self.checks.below.pop()
    }

    /// The arguments of a use of an abbreviation of an earlier group: those
    /// its full expansion keeps on [`Checks::work`], the others on
    /// [`Checks::below`]. All of them there for one whose parameters are no
    /// distinct variables: what it keeps is found by [`Decls::walk`].
    ///
    /// Of `type rec t<'a> = int constraint 'a = t<'x>` a use `t<int>` has the
    /// argument `t<'x>` with a new `'x`, since both are `int`. No expansion
    /// reads it, and OCaml leaves a type that holds itself there, without a
    /// variable (CHECKER_REWRITE 10.21, decision 74): such an argument is not
    /// asked for a parameter. One where the parameter is a variable is.
    /// O(arguments).
    fn push_arguments(&mut self, c: &mut Checker, node: Node, index: u32, member: bool) {
        let plain = c.types.info(index).reserved & PLAIN_PARAMS != 0;
        self.checks.member_parts |= member && !plain;
        let first = self.parts_of(index).start;
        let own = !plain && self.names_itself(index);
        for at in 0..node.arity() {
            let argument = c.g.lists[(node.b + 1 + at) as usize];
            if own && c.types.constrained(index, at) {
                let argument = c.g.repr(argument);
                if c.g.nodes[argument.0 as usize].tag() == VAR {
                    continue;
                }
            }
            if plain && self.checks.kept[(first + at) as usize] & KEPT != 0 {
                self.checks.work.push(argument);
            } else {
                self.checks.below.push(argument);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// An abbreviation that reaches itself does so with its own parameters.
// ---------------------------------------------------------------------------

impl Decls {
    /// `check_abbrev_recursion` of the group (compiler/ml/typedecl.ml:
    /// 1006-1078, called at 1617): wherever the expansions of an
    /// abbreviation with parameters lead to a use of itself, its arguments
    /// are its parameters, in order; else `Parameters_differ`.
    ///
    /// No abbreviation reaches itself through kept uses any more, so a way
    /// back leads through a dropped one, and a group without those is done
    /// with one load. The abbreviations that reach each other are taken
    /// together (the strongly connected sets of the uses, by Tarjan's walk)
    /// and each set is given to [`Decls::same_labels`]. 1 step a use and 2 a
    /// declaration, and that function's.
    ///
    /// OCaml does not look behind a private one (`find_type_expansion`,
    /// compiler/ml/env.ml:1032-1044): a way can start at it, but none leads
    /// through it. So those are in no set, and each is asked on its own
    /// ([`Decls::private_parameters`]).
    pub(super) fn same_parameters(&mut self, c: &Checker) -> Result<(), Stop> {
        if !self.checks.any_dropped {
            return Ok(());
        }
        // A state is 0, the number of a declaration on `order` (the first
        // met is 1), or `SET` for one whose set was done.
        self.uses_of_group(c);
        self.checks.states.clear();
        self.checks.states.resize(self.group_len as usize, 0);
        self.checks.order.clear();
        self.checks.path.clear();
        self.checks.labels.resize(self.checks.parts.len(), NONE);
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
                if self.is_private(c, to) {
                    continue;
                }
                match self.checks.states[to as usize] {
                    0 => self.meet(to, &mut met),
                    SET => {}
                    number => self.checks.path[top][2] = first.min(number),
                }
            }
        }
        for at in 0..self.group_len {
            #[cfg(test)]
            super::steps::tick();
            let has_parameters = c.types.info(self.group + at).arity != 0;
            if has_parameters && self.is_private(c, at) {
                self.private_parameters(c, at)?;
            }
        }
        Ok(())
    }

    /// O(1): declaration `at` of the group is an abbreviation that only a
    /// coercion expands.
    fn is_private(&self, c: &Checker, at: u32) -> bool {
        c.types.info(self.group + at).flags & (ABBREV | PRIVATE) == PRIVATE
    }

    /// [`Decls::same_parameters`] of the private abbreviation `own`: each way
    /// from it through public ones back to it gives its own parameters. The sets of
    /// the public ones are done, so a way that comes back to one of them changes
    /// nothing.
    ///
    /// A public one on the way can be used with several arguments, and have
    /// variables no way back needs: `type rec d<'a> = private g<(p<'a, int>, p<'a,
    /// string>)> and p<'a, 'b> = g<d<'a>>` is accepted. So it is asked from
    /// the end: a variable of a type on the way that has to be a parameter of
    /// `own` where it leads back to it has to be that one at each use of the type.
    ///
    /// 1 step a declaration and a use that `own` reaches, and
    /// [`Decls::position`] of each variable that is asked at each use of its type.
    /// For n private ones that reach the same m types that is n * m, as in
    /// OCaml.
    fn private_parameters(&mut self, c: &Checker, own: u32) -> Result<(), Stop> {
        // In `states`, where all are `SET`.
        const REACHED: u32 = SET - 1;
        self.checks.backs.clear();
        self.checks.backs_of.clear();
        self.checks.backs_of.resize(self.group_len as usize, NONE);
        self.checks.order.clear();
        self.checks.order.push(own);
        let mut next = 0;
        while let Some(&from) = self.checks.order.get(next) {
            next += 1;
            #[cfg(test)]
            super::steps::tick();
            for at in self.uses_of(from) {
                #[cfg(test)]
                super::steps::tick();
                let to = self.target(c, at);
                if to != own && self.is_private(c, to) {
                    continue;
                }
                let last = self.checks.backs.len() as u32;
                let before = std::mem::replace(&mut self.checks.backs_of[to as usize], last);
                self.checks.backs.push([from, at, before]);
                if to != own && self.checks.states[to as usize] != REACHED {
                    self.checks.states[to as usize] = REACHED;
                    self.checks.order.push(to);
                }
            }
        }
        while let Some(at) = self.checks.order.pop() {
            self.checks.states[at as usize] = SET;
            if self.checks.backs_of[own as usize] != NONE {
                for part in self.parts_of(self.group + at) {
                    #[cfg(test)]
                    super::steps::tick();
                    self.checks.labels[part as usize] = NONE;
                }
            }
        }
        if self.checks.backs_of[own as usize] == NONE {
            return Ok(());
        }
        self.checks.asked.clear();
        for part in self.parts_of(self.group + own) {
            #[cfg(test)]
            super::steps::tick();
            if self.checks.parts[part as usize].shape == VARIABLE {
                self.checks.labels[part as usize] = part;
                self.checks.asked.push([own, part]);
            }
        }
        while let Some([to, part]) = self.checks.asked.pop() {
            let label = self.checks.labels[part as usize];
            let mut back = self.checks.backs_of[to as usize];
            while back != NONE {
                #[cfg(test)]
                super::steps::tick();
                let [from, at, before] = self.checks.backs[back as usize];
                back = before;
                let site = self.checks.uses[at as usize];
                let Some(found) = self.position(c, site, part)? else {
                    return Err(Stop::Error);
                };
                let known = &mut self.checks.labels[found as usize];
                if *known == NONE && from != own {
                    *known = label;
                    self.checks.asked.push([from, found]);
                } else if *known != label {
                    return Err(Stop::Error);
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
        self.checks.order.push(at);
        self.checks.path.push([at, self.uses_of(at).start, *met]);
    }

    /// O(1): the declaration of the group that use `at` names.
    fn target(&self, c: &Checker, at: u32) -> u32 {
        node_of(c, self.checks.uses[at as usize].node).a - self.group
    }

    /// A set of abbreviations that reach each other, the last of
    /// [`Checks::order`] from `root` on: each way from one of them back to
    /// it has to give its own parameters. That is the same as this: every
    /// variable of the parameters in the set can be given a position of
    /// `root`'s variables, no two of one declaration the same, so that
    /// `root`'s have their own and the argument of every use inside the set
    /// is, expanded, the variable with the position of the parameter it
    /// stands for (CHECKER_REWRITE 10.16 has the proof). The first use met
    /// of a declaration gives the positions, every other has to agree.
    ///
    /// Asked of the variables: the parts of the parameters that are one, and
    /// what stands for them. That the rest of an argument is an instance of
    /// its parameter is step 18's to refuse, and then it is the same.
    ///
    /// 1 step a declaration, a part and a part at each use, and
    /// [`Decls::position`] of what stands for it.
    fn same_labels(&mut self, c: &Checker, root: u32) -> Result<(), Stop> {
        const LABELLED: u32 = SET - 1;
        let mut set = self.checks.order.len();
        while self.checks.order[set - 1] != root {
            set -= 1;
        }
        set -= 1;
        let own = self.parts_of(self.group + root);
        for part in own.clone() {
            #[cfg(test)]
            super::steps::tick();
            self.checks.labels[part as usize] = part - own.start;
        }
        self.checks.owners.clear();
        self.checks.owners.resize(own.len(), [NONE, NONE]);
        // Every declaration of the set is reached from its root, so the walk
        // below gives each its labels before it is taken from `path`; the
        // entries under this one are the caller's.
        let below = self.checks.path.len();
        self.checks.states[root as usize] = LABELLED;
        self.checks.path.push([root, 0, 0]);
        while self.checks.path.len() > below {
            #[cfg(test)]
            super::steps::tick();
            let [from, ..] = self.checks.path.pop().unwrap();
            self.own_labels(from)?;
            for at in self.uses_of(from) {
                #[cfg(test)]
                super::steps::tick();
                let to = self.target(c, at);
                // A set done before this one, or none.
                if self.checks.states[to as usize] == SET || self.is_private(c, to) {
                    continue;
                }
                let new = self.checks.states[to as usize] != LABELLED;
                if new {
                    self.checks.states[to as usize] = LABELLED;
                    self.checks.path.push([to, 0, 0]);
                }
                let site = self.checks.uses[at as usize];
                for part in self.parts_of(self.group + to) {
                    #[cfg(test)]
                    super::steps::tick();
                    let shape = self.checks.parts[part as usize].shape;
                    if shape != VARIABLE {
                        if let Some(&shape) = self.checks.rows.get(&shape)
                            && !self.has_names(c, site, part, shape)?
                        {
                            return Err(Stop::Error);
                        }
                        continue;
                    }
                    let Some(own) = self.position(c, site, part)? else {
                        return Err(Stop::Error);
                    };
                    let label = self.checks.labels[own as usize];
                    let expected = &mut self.checks.labels[part as usize];
                    if new {
                        *expected = label;
                    } else if *expected != label {
                        return Err(Stop::Error);
                    }
                }
            }
        }
        for at in set..self.checks.order.len() {
            let done = self.checks.order[at] as usize;
            self.checks.states[done] = SET;
        }
        self.checks.order.truncate(set);
        Ok(())
    }

    /// The part of its declaration that what stands for `part` at `site` is
    /// once expanded, if it is one; not through a private abbreviation, which
    /// `Ctype.equal` does not expand. [`Decls::argument`] and
    /// [`Decls::evaluate`]; O(1) for an argument that was asked before.
    fn position(&mut self, c: &Checker, site: At, part: u32) -> Result<Option<u32>, Stop> {
        let (base, entered) = (self.checks.demands.len(), self.checks.entered.len());
        self.checks.fuel = LIMIT;
        let at = self.argument(c, site, part);
        let head = self.evaluate(c, at, base, false, true);
        self.checks.entered.truncate(entered);
        match head {
            Head::Part(part) if self.checks.private == NONE => Ok(Some(part)),
            Head::Endless => Err(TOO_LONG),
            _ => Ok(None),
        }
    }

    /// Whether what stands for `part` at `site` has the names of `shape` and no
    /// others: an instance of an open row can have more, and one of a field can
    /// be settable where that is not. [`Decls::position`], and 1 step a name.
    fn has_names(&mut self, c: &Checker, site: At, part: u32, shape: Row) -> Result<bool, Stop> {
        let (base, entered) = (self.checks.demands.len(), self.checks.entered.len());
        self.checks.fuel = LIMIT;
        let at = self.argument(c, site, part);
        let head = self.evaluate(c, at, base, false, false);
        self.checks.entered.truncate(entered);
        match head {
            Head::Structure(at) if is_row(c, node_of(c, at.node)) => {
                let used = self.checks.row_of(c, at.manifest, at.node);
                Ok(self.checks.same_names(used, shape))
            }
            Head::Endless => Err(TOO_LONG),
            _ => Ok(false),
        }
    }

    /// Of a declaration whose variables have their labels: two have two. 1
    /// step a part.
    fn own_labels(&mut self, at: u32) -> Result<(), Stop> {
        for part in self.parts_of(self.group + at) {
            #[cfg(test)]
            super::steps::tick();
            if self.checks.parts[part as usize].shape != VARIABLE {
                continue;
            }
            let label = self.checks.labels[part as usize];
            let owner = &mut self.checks.owners[label as usize];
            if owner[0] == at && owner[1] != part {
                return Err(Stop::Error);
            }
            *owner = [at, part];
        }
        Ok(())
    }

    /// [`Checks::uses`] of the group: the uses of its abbreviations in the
    /// manifest of each, at any depth. 1 step a node of the manifests.
    fn uses_of_group(&mut self, c: &Checker) {
        self.checks.uses.clear();
        self.checks.starts.clear();
        for type_index in self.group..self.group + self.group_len {
            #[cfg(test)]
            super::steps::tick();
            self.checks.starts.push(self.checks.uses.len() as u32);
            if self.rows[type_index as usize].manifest.0 == NONE {
                continue;
            }
            let manifest = c.types.info(type_index).manifest;
            let met = self.checks.fresh_marks();
            self.checks.found.clear();
            self.checks.found.push(root_of(c, manifest));
            while let Some(index) = self.checks.found.pop() {
                #[cfg(test)]
                super::steps::tick();
                if index == NONE
                    || std::mem::replace(&mut self.checks.marks[index as usize], met) == met
                {
                    continue;
                }
                let node = node_of(c, index);
                if abbreviation(c, node).is_some_and(|used| self.in_group(used)) {
                    self.checks.uses.push(At {
                        node: index,
                        manifest,
                        env: NONE,
                    });
                }
                let mut at = 0;
                while let Some(child) = child_of(c, manifest, node, at) {
                    self.checks.found.push(child);
                    at += 1;
                }
            }
        }
        self.checks.starts.push(self.checks.uses.len() as u32);
    }

    /// O(1): the uses of declaration `at` of the group.
    fn uses_of(&self, at: u32) -> std::ops::Range<u32> {
        self.checks.starts[at as usize]..self.checks.starts[at as usize + 1]
    }
}

/// The state of a declaration whose set [`Decls::same_parameters`] is done
/// with.
const SET: u32 = u32::MAX;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<Part>(), 16);
        assert_eq!(std::mem::size_of::<At>(), 12);
        assert_eq!(std::mem::size_of::<Entered>(), 12);
        assert_eq!(std::mem::size_of::<Item>(), 16);
        assert_eq!(std::mem::size_of::<Head>(), 16);
    }
}
