//! Modules made from a signature (R6d; CHECKER_REWRITE.md 10.28, decisions 290
//! to 304).
//!
//! The items of a module type, and of a functor's parameter and result, are read
//! once: a [`Prototype`]. A module that has them is an [`Instance`], which says of
//! each type of the prototype what it is there. OCaml copies the signature for each
//! (`Subst.modtype`, `Mtype.strengthen`, compiler/ml/mtype.ml:30-96); here nothing
//! is copied but the type that is named.

use super::graph::NONE;
use super::module_place::ModulePlace;
use super::names::{ModuleStep, StepKind};
use crate::fast_hash::AHashMap;

/// A signature as it was read, and the module that has it: 32 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Prototype {
    /// That module, or the module type.
    pub place: ModulePlace,
    /// The unit that declares its items, or [`NONE`] for this one.
    pub unit: u32,
    /// The signature that lists them in that unit, or the `TableId` of this one; [`NONE`]
    /// for an abstract module type, `module_place::FUNCTOR` for a functor.
    /// Not a table for both: a manifest that names a type through a module does not
    /// import the members of the module.
    pub signature: u32,
    /// The instance ([`How::New`]) the signature is written in: what it names and does not
    /// list is read there. [`NONE`] when that is there once.
    pub around: u32,
    /// The instance ([`How::New`]) of that module: itself, or for an alias what it leads
    /// to; [`NONE`] when the types are as they are declared.
    pub of: u32,
}

/// A module with the items of a prototype: 16 bytes. Where an instance is asked
/// for, [`NONE`] says that the items are as they are declared.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Instance {
    /// [`NONE`] until something is read from it.
    pub prototype: u32,
    /// The instance of the module before it on its path, or [`NONE`].
    pub outer: u32,
    /// The row of [`Instances::modules`] its types are named by, or [`NONE`].
    pub module: u32,
    pub how: How,
}

/// A module as a path names it, from which the path can be printed: 12 bytes. The
/// modules of this unit around a first alias of its own are not in it
/// (CHECKER_REWRITE 10.18, F4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct ModuleName {
    /// The row of the module before it, or [`NONE`] when no alias comes before
    /// it: the path is then the module's own in its unit.
    pub parent: u32,
    /// The unit that declares the module, [`NONE`] for this one.
    pub unit: u32,
    /// Its `signature.modules` row, or its binder.
    pub item: u32,
}

/// The bit of a key's high half that says a unit and not an instance.
const ROOT_UNIT: u32 = 1 << 31;
/// The bit of a key's low half that says a value and not a module.
const VALUE: u32 = 1 << 31;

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
    pub modules: Vec<ModuleName>,
    /// By [`key`] of an instance and a type of its prototype: its type index, or
    /// its `type_declarations` row in the prototype's unit. A hash map because no
    /// dense index of such pairs exists. Not touched by a unit without a module.
    given: AHashMap<u64, Given>,
    /// The keys of `given`, in the order written, for [`Instances::reset`].
    keys: Vec<u64>,
    /// By [`module_key`] of a module: its instance; by instance and value, with
    /// [`VALUE`]: the value's row of `ForeignTypes::values`.
    found: AHashMap<u64, u32>,
    /// The keys of `found`.
    found_keys: Vec<u64>,
}

/// O(1): an instance and an item of its prototype.
fn key(instance: u32, item: u32) -> u64 {
    u64::from(instance) << 32 | u64::from(item)
}

/// O(1): the key of a module: in an instance its row alone, which is one of
/// the unit whose signature the instance has; else its unit and row, or for
/// a module of this unit [`NONE`] and its binder.
fn module_key(outer: u32, step: ModuleStep) -> u64 {
    match (outer, step.unit) {
        (NONE, NONE) => key(NONE, step.item),
        (NONE, unit) => key(ROOT_UNIT | unit, step.item),
        (outer, _) => key(outer, step.item),
    }
}

impl Instances {
    /// Amortized O(1).
    pub fn add_prototype(&mut self, prototype: Prototype) -> u32 {
        self.prototypes.push(prototype);
        self.prototypes.len() as u32 - 1
    }

    /// Amortized O(1). Its types have no entry.
    pub fn add(&mut self, instance: Instance) -> u32 {
        self.instances.push(instance);
        self.instances.len() as u32 - 1
    }

    /// The instance of a module on a path, `outer` that of the module before it:
    /// `outer` itself ([`NONE`]) while no module on the way was an alias or of a named
    /// module type. A module below an alias is what the alias makes it; one of a new
    /// module is new, but for an alias. From the first of these on 1 step and one probe, and a second probe the first time a module
    /// is used; nothing before it.
    pub fn enter(&mut self, outer: u32, step: ModuleStep) -> u32 {
        if outer == NONE && step.kind == StepKind::Plain {
            return NONE;
        }
        #[cfg(test)]
        super::steps::tick();
        let key = module_key(outer, step);
        if let Some(&known) = self.found.get(&key) {
            return known;
        }
        let (parent, below) = match outer {
            NONE => (NONE, How::New),
            outer => {
                let outer = self.instances[outer as usize];
                (outer.module, outer.how)
            }
        };
        let how = match step.kind {
            StepKind::Alias => How::Same,
            StepKind::Plain | StepKind::New => below,
        };
        self.modules.push(ModuleName {
            parent,
            unit: step.unit,
            item: step.item,
        });
        let instance = self.add(Instance {
            prototype: NONE,
            outer,
            module: self.modules.len() as u32 - 1,
            how,
        });
        self.found.insert(key, instance);
        self.found_keys.push(key);
        instance
    }

    /// Amortized O(1): `instance` is the module of `prototype`. Nothing when it was read.
    pub fn read(&mut self, instance: u32, prototype: Prototype) {
        if self.instances[instance as usize].prototype == NONE {
            let prototype = self.add_prototype(prototype);
            self.instances[instance as usize].prototype = prototype;
        }
    }

    /// O(1): what [`Instances::read`] was told; `None` before it, and for no instance.
    pub fn read_as(&self, instance: u32) -> Option<Prototype> {
        let row = self.instances.get(instance as usize)?;
        self.prototypes.get(row.prototype as usize).copied()
    }

    /// O(1): `instance` has types of its own.
    pub fn is_new(&self, instance: u32) -> bool {
        let row = self.instances.get(instance as usize);
        row.is_some_and(|row| row.how == How::New)
    }

    /// O(1): the signature of [`Instances::read`], [`NONE`] before it, and for no
    /// instance.
    pub fn signature(&self, instance: u32) -> u32 {
        self.read_as(instance)
            .map_or(NONE, |prototype| prototype.signature)
    }

    /// O(1): [`Instances::signature`] when it is a `signatures` row of `unit`, else
    /// [`NONE`]: that of a module of this unit is a `TableId`.
    pub fn signature_in(&self, instance: u32, unit: u32) -> u32 {
        match self.read_as(instance) {
            Some(prototype) if unit != NONE && prototype.unit == unit => prototype.signature,
            _ => NONE,
        }
    }

    /// O(1), one probe: the row [`Instances::set_value`] kept, or [`NONE`].
    pub fn value(&self, instance: u32, value: u32) -> u32 {
        let known = self.found.get(&key(instance, value | VALUE));
        known.copied().unwrap_or(NONE)
    }

    /// Amortized O(1), one probe: the row of a value of the prototype.
    /// Of another unit's, that of `ForeignTypes::values`; of this unit's, the scheme of a
    /// value or the member of an exception. A prototype is of one unit, so no key is both.
    pub fn set_value(&mut self, instance: u32, value: u32, row: u32) {
        let key = key(instance, value | VALUE);
        let before = self.found.insert(key, row);
        debug_assert_eq!(before, None, "a value has one row");
        self.found_keys.push(key);
    }

    /// Amortized O(1), one probe: type `type_index` of the prototype is
    /// `given` in `instance`. Once a type and instance.
    pub fn give(&mut self, instance: u32, type_index: u32, given: Given) {
        debug_assert!((instance as usize) < self.instances.len());
        let key = key(instance, type_index);
        let before = self.given.insert(key, given);
        debug_assert_eq!(before, None, "a type is given once");
        self.keys.push(key);
    }

    /// O(1), one probe: the entry of a type, when it has one.
    pub fn given(&self, instance: u32, type_index: u32) -> Option<Given> {
        debug_assert_ne!(instance, NONE, "items as they are declared have no entry");
        self.given.get(&key(instance, type_index)).copied()
    }

    /// The entries that name something: what a reset leaves 0.
    #[cfg(test)]
    pub fn live(&self) -> usize {
        self.given.len() + self.found.len()
    }

    /// Forget the unit: 1 step an entry; no pool is freed. The pattern names every
    /// field.
    pub fn reset(&mut self) {
        let Instances {
            prototypes,
            instances,
            modules,
            given,
            keys,
            found,
            found_keys,
        } = self;
        for key in keys.drain(..) {
            #[cfg(test)]
            super::steps::tick();
            given.remove(&key);
        }
        for key in found_keys.drain(..) {
            #[cfg(test)]
            super::steps::tick();
            found.remove(&key);
        }
        debug_assert!(
            given.is_empty() && found.is_empty(),
            "the lists have every key"
        );
        prototypes.clear();
        instances.clear();
        modules.clear();
    }
}

#[cfg(test)]
mod tests {
    use super::super::steps;
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<Prototype>(), 32);
        assert_eq!(std::mem::size_of::<Instance>(), 16);
        assert_eq!(std::mem::size_of::<ModuleName>(), 12);
        assert_eq!(std::mem::size_of::<How>(), 1);
        assert_eq!(std::mem::size_of::<Given>(), 8);
    }

    fn two(all: &mut Instances) -> [u32; 2] {
        let prototype = all.add_prototype(Prototype {
            place: ModulePlace::Unit(NONE),
            unit: NONE,
            signature: NONE,
            around: NONE,
            of: NONE,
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
            assert_eq!(count, u64::from(n) + 1, "the reset");
            let [a, b] = two(&mut all);
            assert_eq!([a, b], [0, 1]);
            assert_eq!((all.given(a, 0), all.given(b, 0)), (None, None));
        }
    }
}
