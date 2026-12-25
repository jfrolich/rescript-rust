//! The table of the nodes of a unit (THREE_TREES 11.4, "T6v: the builder
//! behind the interface, design", decision 1): the facts of each node, what
//! its constructor knows beside them, and the member read or JSX element it
//! stands in. Data only: nothing here builds a node.
use super::row::Row;
use std::ops::{Index, IndexMut};

/// What a node stands in, of the four places a node knows. No other node says
/// where it stands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Place {
    /// The object of a `Dot` or an `Index`.
    Object = 1,
    /// The member read an assignment writes.
    Target = 2,
    /// The runtime function of a JSX element.
    Callee = 3,
    /// The tag of a JSX element.
    Tag = 4,
    /// Below the tag of a JSX element, in the key of a member of it; told only
    /// in a unit that preserves JSX.
    InTag = 5,
}

/// The bits of [`Entry::above`] below the place.
const ID_BITS: u32 = 29;

/// One node: its row, a fact only its constructor knows, and what it stands
/// in. 16 bytes, one per node.
#[derive(Clone, Copy, Debug)]
struct Entry {
    row: Row,
    /// The site of a `Var` or a `Qualified`; the id of the name of a `Dot`; the
    /// value of the literal key of an `Index` whose `aux` is 1.
    fact: u32,
    /// A [`Place`] above the id of the node it is in; 0 for none.
    above: u32,
}

/// The entries of a unit, dense by `node_id`; entry 0 is no node. Indexed, it
/// gives the row.
#[derive(Default)]
pub(crate) struct Entries(Vec<Entry>);

impl Entries {
    /// O(1) amortized.
    pub fn push(&mut self, row: Row, fact: u32) {
        self.0.push(Entry { row, fact, above: 0 });
    }
    /// O(1).
    pub fn len(&self) -> usize {
        self.0.len()
    }
    /// O(1): the capacity stays.
    pub fn clear(&mut self) {
        self.0.clear();
    }
    /// At most one allocation.
    pub fn reserve(&mut self, nodes: usize) {
        self.0.reserve(nodes);
    }
    /// The row and the fact of node `id`. O(1).
    pub fn with_fact(&self, id: usize) -> (Row, u32) {
        let entry = &self.0[id];
        (entry.row, entry.fact)
    }
    /// O(1).
    pub fn set_fact(&mut self, id: usize, fact: u32) {
        self.0[id].fact = fact;
    }
    /// What node `id` stands in. O(1).
    pub fn above(&self, id: usize) -> Option<(Place, u32)> {
        let above = self.0[id].above;
        let place = match above >> ID_BITS {
            0 => return None,
            1 => Place::Object,
            2 => Place::Target,
            3 => Place::Callee,
            4 => Place::Tag,
            _ => Place::InTag,
        };
        Some((place, above & ((1 << ID_BITS) - 1)))
    }
    /// Node `id` stands in the node `in_`, or in none. O(1). Panics when the
    /// unit has more nodes than an entry can name.
    pub fn put(&mut self, id: usize, above: Option<(Place, u32)>) {
        self.0[id].above = above.map_or(0, |(place, in_)| {
            assert!(in_ >> ID_BITS == 0, "too many nodes in a unit");
            (place as u32) << ID_BITS | in_
        });
    }
    /// The rows in the order of the nodes, that of entry 0 first.
    #[cfg(test)]
    pub fn iter(&self) -> impl Iterator<Item = &Row> {
        self.0.iter().map(|entry| &entry.row)
    }
}

impl Index<usize> for Entries {
    type Output = Row;
    fn index(&self, id: usize) -> &Row {
        &self.0[id].row
    }
}

impl IndexMut<usize> for Entries {
    fn index_mut(&mut self, id: usize) -> &mut Row {
        &mut self.0[id].row
    }
}

#[cfg(test)]
#[path = "entry_tests.rs"]
mod built;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::emit::row::Kind;

    #[test]
    fn an_entry_is_16_bytes_and_a_place_is_read_as_it_was_put() {
        assert_eq!(std::mem::size_of::<Entry>(), 16);
        let mut entries = Entries::default();
        let row = Row { flags: 0, kind: Kind::Null, aux: 0, payload: 0 };
        entries.push(row, 7);
        assert_eq!((entries.with_fact(0), entries.above(0)), ((row, 7), None));
        for place in [Place::Object, Place::Target, Place::Callee, Place::Tag, Place::InTag] {
            for id in [1, (1 << ID_BITS) - 1] {
                entries.put(0, Some((place, id)));
                assert_eq!(entries.above(0), Some((place, id)));
            }
        }
        entries.put(0, None);
        assert_eq!((entries.with_fact(0), entries.above(0)), ((row, 7), None));
    }

    #[test]
    #[should_panic(expected = "too many nodes in a unit")]
    fn an_id_that_does_not_fit_is_refused() {
        let mut entries = Entries::default();
        entries.push(Row { flags: 0, kind: Kind::Null, aux: 0, payload: 0 }, 0);
        entries.put(0, Some((Place::Object, 1 << ID_BITS)));
    }
}
