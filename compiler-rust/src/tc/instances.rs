//! The sets of instances of a match with GADTs (`env.gadt_instances`,
//! compiler/ml/env.ml:1307-1345; CHECKER_REWRITE 8.11 and 10.29, decisions 357 and
//! 358). A type in the set of a scope may not go below the level of that scope.
//!
//! OCaml has a set of nodes a scope and asks each set. Here a node has the list of the
//! scopes that hold it, so the question costs one load however many members there are.
//! OCaml asks for the representative of a member, so a member that is linked gives its
//! scopes to the target ([`Graph::link`]). (R3s, R6c)

use super::expand::INHERITS;
use super::graph::{CONSTR, Graph, LINK, NONE, Ty};
use super::segment::{EXTENDED, ExtraDescriptor};
use super::unify::{CaseMark, Checker, GADT_LOCAL, GADT_MEMBER};

/// One scope of instances (`Env.add_gadt_instance_level`, compiler/ml/env.ml:1307).
/// 12 bytes; one a match with GADTs. Scopes are entered and left as a stack, so those
/// inside scope `s` are the ones from `s + 1` to `end`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct InstanceScope {
    pub level: u32,
    /// The scope around this one, or `NONE`.
    pub parent: u32,
    /// How many scopes there were when it was left; `NONE` before.
    pub end: u32,
}

/// That a node is in the set of `scope`. 8 bytes; never changed once made: lists share
/// their ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct InstanceMember {
    pub scope: u32,
    /// The next scope that holds the node, an older one, or `NONE`.
    pub next: u32,
}

/// [`Graph::link_watch`]: a node of the unit is a member.
pub(super) const MEMBERS: u32 = 1 << 31;

/// The scopes and members of a unit. Everything is empty in a unit without one.
#[derive(Default)]
pub struct Members {
    pub scopes: Vec<InstanceScope>,
    /// The innermost scope where the caller stands, plus one; 0 without one.
    inside: u32,
    /// By node, as far as one was written: its newest [`InstanceMember`], or `NONE`.
    heads: Vec<u32>,
    pub(super) pool: Vec<InstanceMember>,
    /// The heads before, while a speculation is open.
    trail: Vec<(Ty, u32)>,
    /// Scratch of [`Graph::set_scopes`].
    front: Vec<u32>,
}

impl Members {
    /// O(1): the innermost scope where the caller stands, or `NONE`.
    pub fn scope(&self) -> u32 {
        self.inside.wrapping_sub(1)
    }

    /// O(1): the caller stands in `scope`, or in one inside it.
    fn is_open(&self, scope: u32) -> bool {
        scope < self.inside && self.inside <= self.scopes[scope as usize].end
    }

    /// The caller stands in `scope` from here on. A scope it leaves is closed for good:
    /// a match that is asked about again at the end of the unit gets a scope of its own
    /// (358). O(scopes left).
    fn stand_in(&mut self, scope: u32) {
        let mut left = self.scope();
        self.inside = scope.wrapping_add(1);
        while left != NONE && !self.is_open(left) {
            let count = self.scopes.len() as u32;
            let row = &mut self.scopes[left as usize];
            row.end = row.end.min(count);
            left = row.parent;
        }
    }

    /// O(1).
    fn head(&self, ty: Ty) -> u32 {
        self.heads.get(ty.0 as usize).copied().unwrap_or(NONE)
    }

    /// O(1): how long the log is, for a speculation that opens.
    pub(super) fn mark(&self) -> usize {
        self.trail.len()
    }

    /// O(1): the outermost speculation was kept.
    pub(super) fn forget_log(&mut self) {
        self.trail.clear();
    }

    /// The heads as they were when the log was `mark` long. 1 step an entry.
    pub(super) fn undo(&mut self, mark: usize) {
        while self.trail.len() > mark {
            #[cfg(test)]
            super::steps::tick();
            let (ty, before) = self.trail.pop().expect("an entry above the mark");
            self.heads[ty.0 as usize] = before;
        }
    }

    /// O(1): forget the unit; no pool is freed.
    pub(super) fn reset(&mut self) {
        let Members {
            scopes,
            inside,
            heads,
            pool,
            trail,
            front,
        } = self;
        scopes.clear();
        *inside = 0;
        heads.clear();
        pool.clear();
        trail.clear();
        front.clear();
    }
}

impl Graph {
    /// The newest member of `ty`, a representative, in an open scope, or `NONE`: the
    /// innermost of the open scopes that hold it, since a scope has a higher index than
    /// those around it. Members of closed scopes in front of it are taken off: each
    /// once, so O(1) amortized. 1 step a member read.
    fn open_member(&mut self, ty: Ty) -> u32 {
        let first = self.members.head(ty);
        let mut member = first;
        while member != NONE {
            #[cfg(test)]
            super::steps::tick();
            let row = self.members.pool[member as usize];
            if self.members.is_open(row.scope) {
                break;
            }
            member = row.next;
        }
        if member != first {
            self.write_head(ty, member);
        }
        member
    }

    /// O(1), logged in a speculation.
    fn write_head(&mut self, ty: Ty, head: u32) {
        let at = ty.0 as usize;
        if at >= self.members.heads.len() {
            self.members.heads.resize(self.nodes.len(), NONE);
        }
        if self.speculation_depth != 0 {
            self.members.trail.push((ty, self.members.heads[at]));
        }
        self.members.heads[at] = head;
    }

    /// The scopes of `ty` are those of `Members::front`, from the innermost, and then
    /// those of the list `rest`. `front` is emptied. O(its length).
    fn set_scopes(&mut self, ty: Ty, mut rest: u32) {
        while let Some(scope) = self.members.front.pop() {
            let next = std::mem::replace(&mut rest, self.members.pool.len() as u32);
            self.members.pool.push(InstanceMember { scope, next });
        }
        self.write_head(ty, rest);
    }

    /// `ty`, a representative, joins the set of `scope`; whether it was not there. 1
    /// step an open scope inside `scope` that holds it.
    fn join_scope(&mut self, ty: Ty, scope: u32) -> bool {
        let mut member = self.open_member(ty);
        debug_assert!(self.members.front.is_empty());
        while member != NONE {
            let row = self.members.pool[member as usize];
            if row.scope <= scope {
                if row.scope == scope {
                    self.members.front.clear();
                    return false;
                }
                break;
            }
            #[cfg(test)]
            super::steps::tick();
            self.members.front.push(row.scope);
            member = row.next;
        }
        self.members.front.push(scope);
        self.set_scopes(ty, member);
        true
    }

    /// `from` was linked to `to`: what is asked of a member is asked of its
    /// representative (`Type_set.exists is_Tlink`, compiler/ml/env.ml:1317), so `to` is
    /// in the sets of both. Two lists are merged: 1 step a scope, and an open scope has
    /// at most one entry in each. The list of `from` stays, for a restore.
    #[cold]
    #[inline(never)]
    pub(super) fn members_linked(&mut self, from: Ty, to: Ty) {
        debug_assert_ne!(self.nodes[to.0 as usize].tag(), LINK);
        let mut left = self.open_member(from);
        if left == NONE {
            return;
        }
        let mut right = self.open_member(to);
        debug_assert!(self.members.front.is_empty());
        let rest = loop {
            if right == NONE || left == right {
                break left;
            }
            if left == NONE {
                break right;
            }
            #[cfg(test)]
            super::steps::tick();
            let of = |member: u32| self.members.pool[member as usize];
            let (l, r) = (of(left), of(right));
            self.members.front.push(l.scope.max(r.scope));
            if l.scope >= r.scope {
                left = l.next;
            }
            if r.scope >= l.scope {
                right = r.next;
            }
        };
        self.set_scopes(to, rest);
    }
}

impl Checker {
    /// `Env.add_gadt_instance_level lv env` (compiler/ml/env.ml:1307-1308) where the walk
    /// calls `init_env`: a scope at `level` inside the current one becomes the current
    /// one. The mark is what the environment was ([`Checker::case_mark`]). O(1). (R3s)
    pub fn enter_instance_scope(&mut self, level: u32) -> CaseMark {
        let mark = self.case_mark();
        let members = &mut self.g.members;
        members.scopes.push(InstanceScope {
            level,
            parent: members.scope(),
            end: NONE,
        });
        members.inside = members.scopes.len() as u32;
        mark
    }

    /// The caller stands in `scope`, one it was in before, or in none (`NONE`). O(scopes
    /// left).
    pub(super) fn stand_in_scope(&mut self, scope: u32) {
        self.g.members.stand_in(scope);
    }

    /// `Env.gadt_instance_level env t` (compiler/ml/env.ml:1314-1323) for a
    /// representative: the level of the innermost open scope that holds it, 0 when none
    /// does (a scope's level is at least 1). A caller reads [`GADT_MEMBER`] first. O(1)
    /// amortized: [`Graph::open_member`]. (R3s, R6c)
    pub fn instance_level(&mut self, ty: Ty) -> u32 {
        match self.g.open_member(ty) {
            NONE => 0,
            member => {
                let scope = self.g.members.pool[member as usize].scope;
                self.g.members.scopes[scope as usize].level
            }
        }
    }

    /// The first scope of level `level` from the current one outwards (`List.assoc lv
    /// env.gadt_instances`, compiler/ml/env.ml:1326-1328), or `NONE`: OCaml asserts that
    /// it exists; an equation whose level has no scope adds nothing (CHECKER_REWRITE
    /// 8.11, (v)). 1 step a scope.
    fn instance_scope_at(&self, level: u32) -> u32 {
        let members = &self.g.members;
        let mut scope = members.scope();
        while scope != NONE {
            #[cfg(test)]
            super::steps::tick();
            let row = members.scopes[scope as usize];
            if row.level == level {
                break;
            }
            scope = row.parent;
        }
        scope
    }

    /// `ty`, a representative, joins the set of `scope`, an open one; whether it was not
    /// there. A restore undoes it (`set_typeset`, compiler/ml/btype.ml:749-751). The
    /// first addition of a unit sets [`GADT_MEMBER`] and has links watched, and counts
    /// one scoped type (`TypeTable::scoped`), so that every lowering of the unit is the
    /// scoped one from here on. [`Graph::join_scope`]. (R3s, R6c)
    fn push_instance(&mut self, scope: u32, ty: Ty) -> bool {
        if self.gadt & GADT_MEMBER == 0 {
            self.gadt |= GADT_MEMBER;
            self.g.link_watch |= MEMBERS;
            self.types.scoped += 1;
        }
        self.g.join_scope(ty, scope)
    }

    /// `Env.add_gadt_instances env lv tl` (compiler/ml/env.ml:1325-1329): the
    /// representative of each of `tys` joins the set of the first scope of level
    /// `level`; nothing when no scope has that level. O(scopes visited + tys). (R3s)
    pub fn add_instances(&mut self, level: u32, tys: &[Ty]) {
        let scope = self.instance_scope_at(level);
        if scope == NONE {
            return;
        }
        for &ty in tys {
            let ty = self.g.repr(ty);
            self.push_instance(scope, ty);
        }
    }

    /// `Env.add_gadt_instance_chain env lv t` (compiler/ml/env.ml:1332-1345): `t` joins
    /// the set of the first scope of level `level` unless it is a member of THAT set,
    /// and then, when it is a constructor whose own memo holds an expansion of either
    /// kind (`find_expans Private p !memo`: slot 0 and the entries it inherits for one
    /// with arguments, the row of `Memo::own` for one without; never the memo all
    /// nullary constructors of a type share), the same for that expansion. Nothing when
    /// no scope has the level. 1 step a node of the chain, one memo lookup and
    /// [`Graph::join_scope`]. (R3s, R6c)
    pub fn add_instance_chain(&mut self, level: u32, ty: Ty) {
        let scope = self.instance_scope_at(level);
        if scope == NONE {
            return;
        }
        let mut ty = self.g.repr(ty);
        // `add_instance`, a loop.
        loop {
            #[cfg(test)]
            super::steps::tick();
            if !self.push_instance(scope, ty) {
                return;
            }
            let node = self.g.nodes[ty.0 as usize];
            if node.tag() != CONSTR {
                return;
            }
            // `find_expans Private p !memo` on the node's own memo.
            let expansion = if node.arity() == 0 {
                self.own_expansion(ty)
            } else {
                let slot = self.g.lists[node.b as usize];
                if slot.0 != NONE || self.types.info(node.a).flags & INHERITS == 0 {
                    slot
                } else {
                    self.inherited_expansion(node, true)
                }
            };
            if expansion.0 == NONE {
                return;
            }
            ty = self.g.repr(expansion);
        }
    }

    /// The copy WITH an environment (`copy ?env`, compiler/ml/ctype.ml:770-774;
    /// `instance env`, 846-851): [`Checker::copy`], and [`Checker::join_copies`]. (R3s;
    /// decisions 101 and 107)
    pub fn copy_in(&mut self, root: Ty) -> Ty {
        let copied = self.copy(root);
        self.join_copies();
        copied
    }

    /// The second half of [`Checker::copy_in`], after a copy session of either kind
    /// ([`Checker::copy`], [`Checker::instance_partial`]), whose queue is still on
    /// `g.work`: when a member exists and the environment has a local constraint (`Some
    /// env when Env.has_local_constraints env`, ctype.ml:771; one load and one branch
    /// otherwise), the copy of a member joins the innermost set that holds the member
    /// (`Some lv -> Env.add_gadt_instances env lv [t]`). 1 step a node copied. (R3s,
    /// R6c)
    pub(super) fn join_copies(&mut self) {
        if self.gadt & (GADT_MEMBER | GADT_LOCAL) != GADT_MEMBER | GADT_LOCAL {
            return;
        }
        for at in 0..self.g.work.len() {
            #[cfg(test)]
            super::steps::tick();
            let source = self.g.work[at];
            self.join_copy(source);
            let node = self.g.nodes[source.0 as usize];
            if node.head & EXTENDED != 0
                && matches!(
                    self.extras.descriptors[node.a as usize],
                    ExtraDescriptor::Variant(_)
                )
            {
                // `instance_partial` copies the end of a row with its row.
                let end = self.end_of_row(node).2;
                self.join_copy(end);
            }
        }
    }

    /// One node of [`Checker::join_copies`], or one that was not copied.
    fn join_copy(&mut self, source: Ty) {
        let member = self.g.open_member(source);
        if member == NONE {
            return;
        }
        let scope = self.g.members.pool[member as usize].scope;
        let forward = match self.g.forward.get(source.0 as usize) {
            Some(&forward) if forward.generation == self.g.copy_generation => forward,
            _ => return,
        };
        let target = if forward.target & super::partial::ROW_COPIED == 0 {
            Some(self.g.repr(Ty(forward.target)))
        } else {
            self.copied_row_constructor(forward.target)
        };
        if let Some(target) = target {
            self.push_instance(scope, target);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        // One a match and one an addition (CHECKER_REWRITE 8.11).
        assert_eq!(std::mem::size_of::<InstanceScope>(), 12);
        assert_eq!(std::mem::size_of::<InstanceMember>(), 8);
    }
}
