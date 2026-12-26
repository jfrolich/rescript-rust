//! The inclusion of one signature in another (`Includemod`, `Includecore`;
//! CHECKER_REWRITE.md 10.27): whether a structure has what a published
//! signature asks for, and where each runtime item of that signature is found
//! in it. Built so far: values and types (`same_declaration`). An item of any other
//! kind declines.
//!
//! The types of the wanted signature stand for those of the structure: before
//! anything is compared, the entry of each in `ForeignTypes::slots` gets the type
//! index the structure has for the name (decision 261). What is translated from
//! the signature afterwards names the structure's types, so nothing is
//! substituted and no signature is copied.

use super::foreign::Origin;
use super::graph::{NONE, Ty};
use super::module::Structure;
use super::same_declaration::Declarations;
use super::scope::{Binder, BinderKind, DEPRECATED, HIDDEN, Key, Namespace};
use super::segment::SignatureKind;
use super::walk::Walker;
use super::{Declined, Stop};

/// A signature another unit published, in the unit's own numbering.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Wanted {
    /// An index of `Scopes::units`.
    pub unit: u32,
    /// A row of its `SignaturePools::signatures`.
    pub signature: u32,
}

/// What becomes of an item on the way to the wanted signature (`module_coercion`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum How {
    AsIs,
    /// An external that is wanted as a value, with the wanted type
    /// (`Tcoerce_primitive`).
    External(Ty),
}

/// A runtime item of the wanted signature: 20 bytes, in the order of that
/// signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Included {
    /// Its row of `SignaturePools::ordered_items`.
    pub item: u32,
    /// The binder of the structure that gives it.
    pub have: Binder,
    /// The place of that binder among the runtime items of the structure;
    /// [`NONE`] for an external, which has none.
    pub position: u32,
    pub how: How,
}

/// Why a structure is not included.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mismatch {
    /// `Missing_field`: how many items are missing, and the first of them, a row of
    /// `ordered_items`. All are one error, before any comparison.
    Missing { count: u32, first: u32 },
    /// `Value_descriptions`: the binder and the row of `ordered_items`.
    Value { have: Binder, item: u32 },
    /// `Type_declarations`: the same; `Includes::declarations` has the differences.
    Type { have: Binder, item: u32 },
}

/// What the inclusions of a unit found, and their scratch.
#[derive(Default)]
pub struct Includes {
    /// The coercion.
    pub rows: Vec<Included>,
    /// Whether it changes nothing (`simplify_structure_coercion`,
    /// compiler/ml/includemod.ml:172-180).
    pub identity: bool,
    /// Written with the `Stop::Error` of an inclusion.
    pub mismatch: Option<Mismatch>,
    /// Each wanted item with its binder, in order.
    pairs: Vec<(u32, Binder)>,
    /// By binder, from the structure's first on: its place among the runtime
    /// items, or [`NONE`].
    positions: Vec<u32>,
    /// The comparison of the last two declarations.
    pub declarations: Declarations,
}

impl Includes {
    /// Forget the unit. O(1) a pool. The pattern names every field.
    pub fn reset(&mut self) {
        let Includes {
            rows,
            identity,
            mismatch,
            pairs,
            positions,
            declarations,
        } = self;
        rows.clear();
        *identity = false;
        *mismatch = None;
        pairs.clear();
        positions.clear();
        declarations.reset();
    }

    /// Whether `have`, the structure whose scope is the current one, is included in
    /// `want` (`signatures`, compiler/ml/includemod.ml:280-383).
    ///
    /// The order is OCaml's: every wanted item is looked up, and those that are
    /// missing are one error; then the items are compared in the order of the
    /// WANTED signature, and the first that differs is the error. The order
    /// decides verdicts, because a comparison gives a weak variable of the
    /// structure the type that is wanted.
    ///
    /// Cost: 1 step a binding of the structure, 2 an item of the signature and
    /// one name interned; for a type `Declarations::include`, for a value `ForeignTypes::value` and
    /// `Checker::moregeneral`.
    pub fn include(
        &mut self,
        walker: &mut Walker<'_>,
        have: Structure,
        want: Wanted,
    ) -> Result<(), Stop> {
        self.reset();
        let runtime = self.place(walker, have);
        self.pair(walker, have, want)?;
        for at in 0..self.pairs.len() {
            let (item, binder) = self.pairs[at];
            self.compare(walker, have, want, item, binder)?;
        }
        let in_place =
            |(at, row): (usize, &Included)| row.how == How::AsIs && row.position == at as u32;
        self.identity =
            runtime as usize == self.rows.len() && self.rows.iter().enumerate().all(in_place);
        Ok(())
    }

    /// The place of each runtime item of `have` (`is_runtime_component`), and how
    /// many there are. A value a later one hides has a place; an external, a type
    /// and what is `%%private` have none. The order of the bindings is that of
    /// OCaml's signature. 1 step a binding.
    fn place(&mut self, walker: &Walker<'_>, have: Structure) -> u32 {
        let scopes = &*walker.annot.scopes;
        self.positions
            .resize((scopes.binders.len() - have.first) as usize, NONE);
        let mut runtime = 0;
        for &binder in &scopes.log[have.log as usize..] {
            #[cfg(test)]
            super::steps::tick();
            let at = binder as usize;
            let has_a_place = match scopes.binders.kind[at] {
                BinderKind::Let
                | BinderKind::RelativeExternal
                | BinderKind::Extension
                | BinderKind::Module
                | BinderKind::ModuleAlias => scopes.binders.used[at] & HIDDEN == 0,
                BinderKind::External
                | BinderKind::Type
                | BinderKind::Constructor
                | BinderKind::Label
                | BinderKind::ModuleType => false,
                BinderKind::Variable | BinderKind::Alias | BinderKind::FunctorParameter => {
                    unreachable!("no item of a structure")
                }
            };
            if has_a_place {
                self.positions[(binder - have.first) as usize] = runtime;
                runtime += 1;
            }
        }
        runtime
    }

    /// `pair_components` (compiler/ml/includemod.ml:327-375): the binder of each
    /// wanted item, and for a type its entry in `ForeignTypes::slots`. 1 step an
    /// item and one name interned.
    fn pair(&mut self, walker: &mut Walker<'_>, have: Structure, want: Wanted) -> Result<(), Stop> {
        let segment = walker.annot.scopes.units[want.unit as usize]
            .segment
            .clone();
        let pools = &segment.signature;
        let items = pools.signatures[want.signature as usize];
        let (mut missing, mut first) = (0, NONE);
        for item in items.start..items.start + items.len {
            #[cfg(test)]
            super::steps::tick();
            let row = pools.ordered_items[item as usize];
            let namespace = match row.kind {
                SignatureKind::Value => Namespace::Value,
                SignatureKind::Type => Namespace::Type,
                SignatureKind::Extension => return Err(Stop::Declined(Declined::Exception)),
                SignatureKind::Module => return Err(Stop::Declined(Declined::Module)),
                SignatureKind::ModuleType => return Err(Stop::Declined(Declined::ModuleType)),
                SignatureKind::Class | SignatureKind::ClassType => {
                    unreachable!("ReScript has no classes")
                }
            };
            let name = segment.text(pools.identifiers[row.ident as usize].name);
            // The `t#row` of a private row (compiler/ml/includemod.ml:343-350).
            if namespace == Namespace::Type && name.ends_with("#row") {
                return Err(Stop::Declined(Declined::PrivateRow));
            }
            let name = walker.annot.scopes.names.intern(name);
            let key = Key::new(name, namespace);
            let Some(binder) = walker.annot.scopes.declared_in(have, key) else {
                missing += 1;
                first = first.min(item);
                continue;
            };
            if namespace == Namespace::Type {
                let own = walker.annot.scopes.binders.payload[binder.0 as usize];
                let declarations = segment.type_declarations.len();
                let foreign = &mut walker.annot.st.foreign;
                foreign.stand_for(want.unit, declarations, row.declaration, own);
            }
            self.pairs.push((item, binder));
        }
        if missing == 0 {
            return Ok(());
        }
        self.mismatch = Some(Mismatch::Missing {
            count: missing,
            first,
        });
        Err(Stop::Error)
    }

    /// `signature_components` (compiler/ml/includemod.ml:387-411) of one pair.
    fn compare(
        &mut self,
        walker: &mut Walker<'_>,
        have: Structure,
        want: Wanted,
        item: u32,
        binder: Binder,
    ) -> Result<(), Stop> {
        #[cfg(test)]
        super::steps::tick();
        let segment = walker.annot.scopes.units[want.unit as usize]
            .segment
            .clone();
        let row = segment.signature.ordered_items[item as usize];
        let at = binder.0 as usize;
        let origin = Origin {
            unit: want.unit,
            spelling: NONE,
        };
        if row.kind == SignatureKind::Type {
            walker.annot.scopes.mark_type(binder);
            // Warning 3 of an inclusion has no row yet.
            if walker.annot.scopes.binders.used[at] & DEPRECATED != 0 {
                return Err(Stop::Declined(Declined::Interface));
            }
            let own = walker.annot.scopes.binders.payload[at];
            let same = self
                .declarations
                .include(walker, own, origin, row.declaration)?;
            if !same {
                self.mismatch = Some(Mismatch::Type { have: binder, item });
                return Err(Stop::Error);
            }
            return Ok(());
        }
        walker.annot.scopes.mark_used(binder);
        // Warning 3 of an inclusion has no row yet, and the primitives of two
        // externals are not compared.
        let value = segment.signature.values[row.declaration as usize];
        let external = walker.annot.scopes.binders.kind[at] == BinderKind::External;
        if walker.annot.scopes.binders.used[at] & DEPRECATED != 0
            || external && value.primitive != NONE
        {
            return Err(Stop::Declined(Declined::Interface));
        }
        let annot = &mut walker.annot;
        let wanted = annot
            .st
            .foreign
            .value(
                annot.c,
                &mut annot.st.declared,
                annot.scopes,
                annot.units,
                origin,
                row.declaration,
            )
            .map_err(Stop::Declined)?;
        let scheme = walker.annot.scopes.binders.payload[at];
        let own = walker.w.schemes[scheme as usize].ty;
        // The links this gives the weak variables of the structure stay
        // (includecore.ml:47).
        let general = walker.annot.c.moregeneral(true, own, wanted);
        if !general || !external && value.primitive != NONE {
            self.mismatch = Some(Mismatch::Value { have: binder, item });
            return Err(Stop::Error);
        }
        self.rows.push(Included {
            item,
            have: binder,
            position: self.positions[(binder.0 - have.first) as usize],
            how: match external {
                true => How::External(wanted),
                false => How::AsIs,
            },
        });
        Ok(())
    }
}
