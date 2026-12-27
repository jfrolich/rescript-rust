//! Which cycle OCaml reports in a refused group (`check_well_founded`,
//! compiler/ml/typedecl.ml:933-1003). (R5a-8)
//!
//! `Decls::check_recursion` decides whether a group has a cycle. Which error
//! the user reads, and at which declaration, depends on the order of OCaml's
//! walk: on the type it began at, and on the types above one that was met
//! before. So the walk is made here step by step, for a group that is refused
//! already, and never for an accepted one. Only for a group without tied
//! parameters ([`Decls::tied`]): no expansion of it has a clash.

use super::decl::{DeclError, DeclErrorKind, Decls};
use super::decl_constraints::declared_instance;
use super::expand::{ALIAS, ExpandMode};
use super::graph::{CONSTR, GENERIC, NONE, Ty, VAR};
use super::segment::ExtraDescriptor;
use super::unify::Checker;
use super::walk::typetexp::Annot;
use crate::parser::ast::TypeDeclaration;

/// The steps of one group's walk. OCaml has no bound: it walks what is below
/// a type of another group a second time when there is a cycle (970-975),
/// which n of them inside each other make 2 to the n. A group that needs more
/// has no kind.
const LIMIT: u32 = 1 << 18;

/// The walk has no more steps.
struct Exhausted;

/// In [`Walk::visited`]: no set.
const UNMET: Set = NONE - 1;

/// A set of [`Sets`], or `NONE`: the empty one.
type Set = u32;

/// One node of a set: a type (`bit` 0), or two sets whose types agree above
/// `bit`, where those of `one` have it and those of `zero` do not.
#[derive(Clone, Copy)]
struct SetRow {
    /// The type, or any of the types below.
    key: u32,
    bit: u32,
    zero: Set,
    one: Set,
}

/// `Type_set`: persistent, as the walk keeps the set of each type it is
/// inside of and that of each type it has met. A set shares what it has in
/// common with the one it was made of.
#[derive(Default)]
struct Sets {
    rows: Vec<SetRow>,
}

impl Sets {
    /// At most 32 loads.
    fn has(&self, mut set: Set, key: u32) -> bool {
        while set != NONE {
            let row = self.rows[set as usize];
            if row.bit == 0 {
                return row.key == key;
            }
            set = if key & row.bit == 0 {
                row.zero
            } else {
                row.one
            };
        }
        false
    }

    /// `Type_set.add`. At most 32 loads and 33 new rows, which is also the
    /// depth of the recursion.
    fn with(&mut self, set: Set, key: u32) -> Set {
        let leaf = SetRow {
            key,
            bit: 0,
            zero: NONE,
            one: NONE,
        };
        if set == NONE {
            return self.push(leaf);
        }
        let row = self.rows[set as usize];
        let differs = row.key ^ key;
        let free = match row.bit {
            0 => 0,
            bit => bit | (bit - 1),
        };
        if differs & !free != 0 {
            let bit = 1 << differs.ilog2();
            let leaf = self.push(leaf);
            let (zero, one) = if key & bit == 0 {
                (leaf, set)
            } else {
                (set, leaf)
            };
            return self.push(SetRow {
                key,
                bit,
                zero,
                one,
            });
        }
        if row.bit == 0 {
            return set;
        }
        let below = if key & row.bit == 0 {
            row.zero
        } else {
            row.one
        };
        let new = self.with(below, key);
        if new == below {
            return set;
        }
        self.push(match key & row.bit {
            0 => SetRow { zero: new, ..row },
            _ => SetRow { one: new, ..row },
        })
    }

    fn push(&mut self, row: SetRow) -> Set {
        self.rows.push(row);
        self.rows.len() as u32 - 1
    }

    /// The types of `set` onto `keys`: 2 loads each. The recursion is at most
    /// 32 deep.
    fn list(&self, set: Set, keys: &mut Vec<u32>) {
        if set == NONE {
            return;
        }
        let row = self.rows[set as usize];
        if row.bit == 0 {
            keys.push(row.key);
            return;
        }
        self.list(row.zero, keys);
        self.list(row.one, keys);
    }
}

/// What a type under way waits for.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Stage {
    /// Its parts.
    Parts,
    /// Its parts once more, with nothing above them (975).
    Again,
    /// Its expansion, to be made.
    Expand,
    /// Its expansion.
    Expansion,
}

/// One call of `check`.
struct Call {
    ty: Ty,
    /// `ty0`: the type the walk was at when nothing was above it.
    start: Ty,
    parents: Set,
    /// `parents` for its parts.
    below: Set,
    /// `visited'`, what had been met when it was entered, and itself: the
    /// length of [`Walk::written`] then.
    visited: usize,
    /// Its parts, `first..end` of [`Walk::parts`], and the next.
    first: usize,
    next: usize,
    end: usize,
    stage: Stage,
    /// `arg_exn`: the cycle found below its parts, as its `ty0`.
    pending: Option<Ty>,
}

/// The walks of a group, and their buffers, which a [`Decls`] keeps.
#[derive(Default)]
pub struct Walk {
    /// `visited`, by node: the types above it when it was met, or [`UNMET`],
    /// which all are between two walks.
    visited: Vec<Set>,
    /// What was written over in [`Walk::visited`], by node, in order.
    written: Vec<(u32, Set)>,
    sets: Sets,
    /// Scratch of [`Walk::enter`].
    keys: Vec<u32>,
    /// The types of the declaration that is walked.
    roots: Vec<Ty>,
    calls: Vec<Call>,
    parts: Vec<Ty>,
    fuel: u32,
    /// By declaration of the group: its expansion was walked to the end and
    /// has no cycle.
    clean: Vec<bool>,
    /// The declarations expanded by this walk.
    expanded: Vec<u32>,
}

impl Decls {
    /// `Recursive_abbrev` or `Cycle_in_def` of a refused group, in
    /// [`Decls::error`]: `check_well_founded_manifest` of every declaration
    /// (995-999, 1601-1606), then `check_well_founded_decl` (1001-1010,
    /// 1611-1616). False when there is none; true without an error when the
    /// steps ran out.
    ///
    /// Cost: at most [`LIMIT`] steps, a type met and a type above one that is
    /// met again. The expansion of a declaration that was walked without a
    /// cycle is not walked again, so n declarations that name each other in a
    /// chain are linear. Allocates nothing once the buffers have grown. Only
    /// for a unit that is dropped.
    #[cold]
    pub(super) fn name_cycle(&mut self, annot: &mut Annot<'_>, group: &[TypeDeclaration]) -> bool {
        let level = std::mem::replace(&mut annot.c.g.level, GENERIC);
        let mut walk = std::mem::take(&mut self.cycle);
        let found = self.find_cycle(annot, &mut walk);
        walk.end();
        self.cycle = walk;
        annot.c.g.level = level;
        let (at, start) = match found {
            Ok(Some(found)) => found,
            Ok(None) => return false,
            // There may be a cycle: no other error is OCaml's then.
            Err(Exhausted) => return true,
        };
        let type_index = self.group + at;
        let start = annot.c.g.repr(start);
        let node = annot.c.g.nodes[start.0 as usize];
        let (kind, right, definition) = if node.tag() == CONSTR && node.a == type_index {
            (DeclErrorKind::RecursiveAbbrev, start, NONE)
        } else {
            (DeclErrorKind::CycleInDefinition, Ty(NONE), type_index)
        };
        self.error = Some(DeclError {
            kind,
            loc: group[at as usize].ptype_loc.0,
            left: start,
            right,
            definition,
        });
        true
    }

    /// The first declaration with a cycle, from the group's first, and `ty0`.
    /// [`Decls::name_cycle`] has the cost.
    fn find_cycle(
        &self,
        annot: &mut Annot<'_>,
        walk: &mut Walk,
    ) -> Result<Option<(u32, Ty)>, Exhausted> {
        walk.fuel = LIMIT;
        walk.clean.clear();
        walk.clean.resize(self.group_len as usize, false);
        let group = self.group..self.group + self.group_len;
        for at in 0..self.group_len {
            let type_index = self.group + at;
            if self.rows[type_index as usize].manifest.0 != NONE {
                let root = declared_instance(annot, type_index);
                if let Some(start) = walk.of(annot.c, root, type_index..type_index + 1, false)? {
                    return Ok(Some((at, start)));
                }
            }
        }
        for at in 0..self.group_len {
            let row = self.rows[(self.group + at) as usize];
            // `it_type_declaration` (compiler/ml/btype.ml:326-329): the
            // parameters, which are variables, the manifest, and the types of
            // each member, a stated result last.
            walk.roots.clear();
            let manifest = (row.manifest.0 != NONE).then_some(row.manifest);
            walk.roots.extend(manifest);
            for member in &self.members[row.members as usize..][..row.member_len as usize] {
                walk.roots.extend_from_slice(&self.types[member.types()]);
                let stated = member.stated().map(|stated| self.types[stated]);
                walk.roots.extend(stated);
            }
            for index in 0..walk.roots.len() {
                let root = walk.roots[index];
                if let Some(start) = walk.of(annot.c, root, group.clone(), true)? {
                    return Ok(Some((at, start)));
                }
            }
        }
        Ok(None)
    }
}

impl Walk {
    /// `check_well_founded` of one type, where `to_check` holds of the types
    /// `checked`: `ty0` of the cycle that is found first. `whole` when those
    /// are the group's. The steps are those of [`Decls::name_cycle`].
    fn of(
        &mut self,
        c: &mut Checker,
        root: Ty,
        checked: std::ops::Range<u32>,
        whole: bool,
    ) -> Result<Option<Ty>, Exhausted> {
        self.end();
        // What an expansion links to is of this walk (`check_abbrev_env`,
        // compiler/ml/ctype.ml:1165-1170: the group has a new environment). An
        // entry of another one would only make the search for it longer.
        c.cleanup_abbrev();
        // The answer of the call that ended last, for the one above it.
        let mut answer = self.enter(c, root, root, NONE)?;
        while let Some(call) = self.calls.last_mut() {
            let found = answer.take().flatten();
            answer = match call.stage {
                Stage::Parts => {
                    if found.is_some() {
                        call.pending = found;
                        call.next = call.end;
                        let met = call.visited;
                        self.forget(met);
                        None
                    } else if call.next < call.end {
                        let part = self.parts[call.next];
                        call.next += 1;
                        let (start, below) = (call.start, call.below);
                        self.enter(c, part, start, below)?
                    } else {
                        let node = c.g.nodes[call.ty.0 as usize];
                        let is_checked = node.tag() == CONSTR && checked.contains(&node.a);
                        if is_checked && call.pending.is_none() {
                            call.stage = Stage::Expand;
                            None
                        } else if is_checked || node.tag() != CONSTR || call.pending.is_none() {
                            let pending = call.pending;
                            self.leave(pending)
                        } else {
                            call.stage = Stage::Again;
                            call.next = call.first;
                            None
                        }
                    }
                }
                Stage::Again if found.is_some() => self.leave(found),
                Stage::Again if call.next < call.end => {
                    let part = self.parts[call.next];
                    call.next += 1;
                    let start = call.start;
                    self.enter(c, part, start, NONE)?
                }
                Stage::Again => {
                    call.stage = Stage::Expand;
                    None
                }
                Stage::Expand => {
                    let used = c.g.nodes[call.ty.0 as usize].a;
                    let of_group = whole && checked.contains(&used);
                    let next = if of_group && self.clean[(used - checked.start) as usize] {
                        None
                    } else {
                        expansion(c, call.ty)
                    };
                    match next {
                        Some(next) => {
                            call.stage = Stage::Expansion;
                            if of_group {
                                self.expanded.push(used - checked.start);
                            }
                            let start = match call.parents == NONE {
                                true => call.ty,
                                false => call.start,
                            };
                            let parents = self.sets.with(call.parents, call.ty.0);
                            self.enter(c, next, start, parents)?
                        }
                        None => {
                            let pending = call.pending;
                            self.leave(pending)
                        }
                    }
                }
                Stage::Expansion => self.leave(found),
            };
        }
        let found = answer.flatten();
        if whole && found.is_none() {
            for &at in &self.expanded {
                self.clean[at as usize] = true;
            }
        }
        Ok(found)
    }

    /// Forget what the walk before met. 1 step a type it met.
    fn end(&mut self) {
        self.forget(0);
        self.sets.rows.clear();
        self.calls.clear();
        self.parts.clear();
        self.expanded.clear();
    }

    /// `visited := visited'`: as it was when `written` had this length. 1 step
    /// a type met since, each once.
    fn forget(&mut self, len: usize) {
        while self.written.len() > len {
            #[cfg(test)]
            super::steps::tick();
            let (ty, before) = self.written.pop().expect("one more than `len`");
            self.visited[ty as usize] = before;
        }
    }

    /// `check ty0 parents ty` up to its parts: the answer when it has one, else
    /// the call is under way. 1 step, one a type of `parents` when `ty` was met
    /// before, and one a part.
    fn enter(
        &mut self,
        c: &mut Checker,
        ty: Ty,
        start: Ty,
        mut parents: Set,
    ) -> Result<Option<Option<Ty>>, Exhausted> {
        self.spend(1)?;
        let ty = c.g.repr(ty);
        if self.sets.has(parents, ty.0) {
            return Ok(Some(Some(start)));
        }
        let node = c.g.nodes[ty.0 as usize];
        if node.tag() == VAR {
            return Ok(Some(None));
        }
        if self.visited.len() <= ty.0 as usize {
            self.visited.resize(c.g.nodes.len(), UNMET);
        }
        let met = self.visited[ty.0 as usize];
        if met != UNMET {
            self.keys.clear();
            self.sets.list(parents, &mut self.keys);
            self.spend(self.keys.len())?;
            // `Type_set.subset`, and with what is new `Type_set.union`.
            let mut all = met;
            for &key in &self.keys {
                all = self.sets.with(all, key);
            }
            if all == met {
                return Ok(Some(None));
            }
            parents = all;
        }
        self.written.push((ty.0, met));
        self.visited[ty.0 as usize] = parents;
        let first = self.parts.len();
        // `rec_ok` (953-957).
        let below = if c.breaks_cycles(node) {
            if c.extras.descriptors[node.a as usize] == ExtraDescriptor::Object {
                self.parts.push(c.g.lists[node.b as usize]);
            } else {
                c.each_row_type(node, |ty, _| self.parts.push(ty));
            }
            NONE
        } else {
            let mut at = 0;
            while let Some(part) = c.child(node, at) {
                self.parts.push(part);
                at += 1;
            }
            self.sets.with(parents, ty.0)
        };
        let end = self.parts.len();
        self.spend(end - first)?;
        self.calls.push(Call {
            ty,
            start,
            parents,
            below,
            visited: self.written.len(),
            first,
            next: first,
            end,
            stage: Stage::Parts,
            pending: None,
        });
        Ok(None)
    }

    /// The call under way ends with `found`. O(1).
    fn leave(&mut self, found: Option<Ty>) -> Option<Option<Ty>> {
        let call = self.calls.pop().expect("a call under way");
        self.parts.truncate(call.first);
        Some(found)
    }

    fn spend(&mut self, count: usize) -> Result<(), Exhausted> {
        #[cfg(test)]
        super::steps::tick();
        let count = u32::try_from(count).map_err(|_| Exhausted)?;
        self.fuel = self.fuel.checked_sub(count).ok_or(Exhausted)?;
        Ok(())
    }
}

/// `try_expand_once_opt` of a constructor, the way through an alias of another
/// unit not counted: OCaml finds the declaration by the path it leads to.
/// 1 step an alias, and the expansion.
fn expansion(c: &mut Checker, ty: Ty) -> Option<Ty> {
    let mut head = ty;
    loop {
        #[cfg(test)]
        super::steps::tick();
        let is_alias = c.types.info(c.g.nodes[head.0 as usize].a).flags & ALIAS != 0;
        let next = c.expand_once(head, ExpandMode::Opt).ok()?;
        if next.0 == NONE {
            return None;
        }
        head = c.g.repr(next);
        if !is_alias || c.g.nodes[head.0 as usize].tag() != CONSTR {
            return Some(head);
        }
    }
}
