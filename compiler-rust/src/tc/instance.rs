//! Modules made from a signature (R6d; CHECKER_REWRITE.md 10.28, decisions 290
//! to 304).
//!
//! The items of a module type, and of a functor's parameter and result, are read
//! once: a [`Prototype`]. A module that has them is an [`Instance`], which says of
//! each type of the prototype what it is there. OCaml copies the signature for each
//! (`Subst.modtype`, `Mtype.strengthen`, compiler/ml/mtype.ml:30-96); here nothing
//! is copied but the type that is named.

use super::graph::NONE;
use super::scope::TableId;
use crate::fast_hash::AHashMap;

/// A signature as it was read: 12 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Prototype {
    /// Its items, of this unit or of another. No table: an abstract module type.
    pub table: TableId,
    /// The prototype it stands in, or [`NONE`].
    pub outer: u32,
    /// Written by the slices that read them.
    pub flags: u32,
}

/// A module with the items of a prototype: 16 bytes. Where an instance is asked
/// for, [`NONE`] says that the items are as they are declared.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Instance {
    pub prototype: u32,
    /// The instance of [`Prototype::outer`] it stands in, or [`NONE`].
    pub outer: u32,
    /// The module its types are named by, or [`NONE`].
    pub module: u32,
    pub how: How,
}

/// What a type of the prototype is in an instance that has no entry for it
/// (decision 292).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum How {
    /// A type of its own: `module M: S`, a parameter, `unpack`, `F()`.
    New,
    /// The type of the module it was made of: an alias, `include M`.
    Same,
    /// Nothing: each type has an entry before it is asked for. An inclusion, and
    /// the check of a `with`.
    Read,
}

/// What a type of a prototype is in an instance: 8 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Given {
    /// The type of this index.
    Type(u32),
    /// Its manifest, the row of this index, takes its place: `with type t := ..`.
    Inline(u32),
}

/// The prototypes and the instances of the unit being checked.
#[derive(Default)]
pub struct Instances {
    pub prototypes: Vec<Prototype>,
    pub instances: Vec<Instance>,
    /// By [`key`]. A hash map because no dense index of such pairs exists. Not
    /// touched by a unit without a module.
    given: AHashMap<u64, Given>,
    /// The keys of `given`, in the order written, for [`Instances::reset`].
    keys: Vec<u64>,
}

/// O(1): an instance and a type index of its prototype.
fn key(instance: u32, type_index: u32) -> u64 {
    u64::from(instance) << 32 | u64::from(type_index)
}

impl Instances {
    /// Amortized O(1).
    pub fn add_prototype(&mut self, prototype: Prototype) -> u32 {
        self.prototypes.push(prototype);
        self.prototypes.len() as u32 - 1
    }

    /// Amortized O(1). Its types have no entry.
    pub fn add(&mut self, instance: Instance) -> u32 {
        debug_assert!((instance.prototype as usize) < self.prototypes.len());
        self.instances.push(instance);
        self.instances.len() as u32 - 1
    }

    /// Amortized O(1), 1 step and one probe: type `type_index` of the prototype is
    /// `given` in `instance`. Once a type and instance.
    pub fn give(&mut self, instance: u32, type_index: u32, given: Given) {
        #[cfg(test)]
        super::steps::tick();
        debug_assert!((instance as usize) < self.instances.len());
        let key = key(instance, type_index);
        let before = self.given.insert(key, given);
        debug_assert_eq!(before, None, "a type is given once");
        self.keys.push(key);
    }

    /// O(1), 1 step and one probe: the entry of a type, when it has one.
    pub fn given(&self, instance: u32, type_index: u32) -> Option<Given> {
        #[cfg(test)]
        super::steps::tick();
        debug_assert_ne!(instance, NONE, "items as they are declared have no entry");
        self.given.get(&key(instance, type_index)).copied()
    }

    /// Forget the unit: 1 step an entry; no pool is freed. The pattern names every
    /// field.
    pub fn reset(&mut self) {
        let Instances {
            prototypes,
            instances,
            given,
            keys,
        } = self;
        for key in keys.drain(..) {
            #[cfg(test)]
            super::steps::tick();
            given.remove(&key);
        }
        debug_assert!(given.is_empty(), "the list has every key");
        prototypes.clear();
        instances.clear();
    }
}

#[cfg(test)]
mod tests {
    use super::super::steps;
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<Prototype>(), 12);
        assert_eq!(std::mem::size_of::<Instance>(), 16);
        assert_eq!(std::mem::size_of::<How>(), 1);
        assert_eq!(std::mem::size_of::<Given>(), 8);
    }

    fn two(all: &mut Instances) -> [u32; 2] {
        let prototype = all.add_prototype(Prototype {
            table: TableId(NONE),
            outer: NONE,
            flags: 0,
        });
        [How::New, How::Read].map(|how| {
            all.add(Instance {
                prototype,
                outer: NONE,
                module: NONE,
                how,
            })
        })
    }

    /// The entries are an instance's own, and none is left for the next unit.
    #[test]
    fn an_entry_is_of_one_instance_and_one_unit() {
        for n in [1_000u32, 10_000] {
            let mut all = Instances::default();
            let [a, b] = two(&mut all);
            let count = steps::scope(|| {
                for at in 0..n {
                    all.give(a, at, Given::Type(at + n));
                }
                all.give(b, 0, Given::Inline(7));
                for at in 0..n {
                    assert_eq!(all.given(a, at), Some(Given::Type(at + n)));
                }
                assert_eq!(all.given(b, 0), Some(Given::Inline(7)));
                assert_eq!(all.given(b, 1), None);
                all.reset();
            });
            assert_eq!(count, 3 * u64::from(n) + 4);
            let [a, b] = two(&mut all);
            assert_eq!([a, b], [0, 1]);
            assert_eq!((all.given(a, 0), all.given(b, 0)), (None, None));
        }
    }
}
