//! What `Lam_pass_deep_flatten.extract` asks of a `let rec`: how many of its
//! leading members mention no member of the group
//! (compiler/core/lam_pass_deep_flatten.ml:236-262). They become strict lets
//! in front of it.
//!
//! OCaml walks the values of every group (`Lam_hit.hit_variables`), so a chain
//! of nested groups is walked again at every level. Here a group that is
//! finished keeps the enclosing groups it mentions, and the walk of an
//! enclosing group stops at it.

use ahash::{AHashMap, AHashSet};
use std::hash::Hash;

/// Open groups, by their number.
pub(crate) type Groups = AHashSet<u32>;

/// The finished groups that an enclosing group has not walked yet: the root
/// of the term that replaced each one, with the open groups it mentions.
pub(crate) type Finished<N> = AHashMap<N, Groups>;

/// The `let rec` groups whose values are being rewritten. `K` is a variable,
/// `N` the handle of a term.
///
/// Cost of all calls for one unit: each node inside the values of a group is
/// read once, for the innermost group around it, and the sets of `g` nested
/// groups are merged in O(n log g) for n mentions, the smaller into the larger.
/// A group that no other encloses is read up to its first mention only. A
/// finished group whose root a rewrite above it dissolves is read once more.
pub(crate) struct RecGroups<K, N> {
    /// The members of the open groups.
    group_of: AHashMap<K, u32>,
    open: Vec<u32>,
    opened: u32,
    work: Vec<N>,
    #[cfg(test)]
    pub(crate) visits: u64,
}

impl<K: Copy + Eq + Hash, N: Copy + Eq + Hash> RecGroups<K, N> {
    /// Allocates nothing. O(1).
    pub(crate) fn new() -> Self {
        Self {
            group_of: AHashMap::new(),
            open: Vec::new(),
            opened: 0,
            work: Vec::new(),
            #[cfg(test)]
            visits: 0,
        }
    }

    /// Before the values of a group are rewritten. One step per member.
    pub(crate) fn open(&mut self, members: impl Iterator<Item = K>) {
        let group = self.opened;
        self.opened += 1;
        self.open.push(group);
        self.group_of.extend(members.map(|member| (member, group)));
    }

    /// After the values are rewritten: the number of leading members that
    /// mention no member of the group, and the enclosing groups that the
    /// values mention. `read` gives the variable a node reads or assigns and
    /// pushes its children. Cost: see [`RecGroups`].
    pub(crate) fn close(
        &mut self,
        members: impl Iterator<Item = K>,
        values: &[N],
        finished: &mut Finished<N>,
        read: impl Fn(N, &mut Vec<N>) -> Option<K>,
    ) -> (usize, Groups) {
        let own = *self.open.last().expect("an open group");
        let enclosed = self.open.len() > 1;
        let mut leading = None;
        let mut outer = Groups::new();
        for (index, &value) in values.iter().enumerate() {
            let mut mentioned = self.mentions(value, !enclosed, finished, &read);
            if mentioned.remove(&own) && leading.is_none() {
                leading = Some(index);
                if !enclosed {
                    break;
                }
            }
            merge(&mut outer, mentioned);
        }
        self.open.pop();
        for member in members {
            self.group_of.remove(&member);
        }
        if !enclosed {
            finished.clear();
        }
        (leading.unwrap_or(values.len()), outer)
    }

    /// `outer` with the enclosing groups that the rewritten body of the group
    /// mentions, or `None` when no group encloses it. Insert it into the
    /// finished groups under the root of the term that replaces the group.
    /// Cost: see [`RecGroups`].
    pub(crate) fn finish(
        &mut self,
        mut outer: Groups,
        body: N,
        finished: &mut Finished<N>,
        read: impl Fn(N, &mut Vec<N>) -> Option<K>,
    ) -> Option<Groups> {
        if self.open.is_empty() {
            return None;
        }
        let mentioned = self.mentions(body, false, finished, &read);
        merge(&mut outer, mentioned);
        Some(outer)
    }

    /// The open groups that `root` mentions, or the first one found.
    fn mentions(
        &mut self,
        root: N,
        first_only: bool,
        finished: &mut Finished<N>,
        read: &impl Fn(N, &mut Vec<N>) -> Option<K>,
    ) -> Groups {
        let mut out = Groups::new();
        self.work.clear();
        self.work.push(root);
        while let Some(node) = self.work.pop() {
            if let Some(groups) = finished.remove(&node) {
                merge(&mut out, groups);
            } else {
                #[cfg(test)]
                {
                    self.visits += 1;
                }
                if let Some(variable) = read(node, &mut self.work)
                    && let Some(&group) = self.group_of.get(&variable)
                {
                    out.insert(group);
                }
            }
            if first_only && !out.is_empty() {
                break;
            }
        }
        out
    }
}

/// Cost: one step per entry of the smaller set.
fn merge(into: &mut Groups, mut other: Groups) {
    if into.len() < other.len() {
        std::mem::swap(into, &mut other);
    }
    into.extend(other);
}
