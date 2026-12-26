//! The inclusion of one signature in another (`Includemod`, `Includecore`;
//! CHECKER_REWRITE.md 10.27): whether a structure has what a published
//! signature asks for, and where each runtime item of that signature is found
//! in it. Built so far: values, externals, types and exceptions (`same_declaration`). An item of any other
//! kind declines.
//!
//! The types of the wanted signature stand for those of the structure: before
//! anything is compared, the entry of each in `ForeignTypes::slots` gets the type
//! index the structure has for the name (decision 261). What is translated from
//! the signature afterwards names the structure's types, so nothing is
//! substituted and no signature is copied.

use super::outside::Declines;
use super::bridge::to_old::Externals;
use super::decl::Decls;
use super::foreign::{Origin, is_deprecated};
use super::graph::{NONE, Ty};
use super::module::Structure;
use super::same_declaration::{Declarations, says_deprecated};
use super::scope::{
    Binder, BinderKind, HIDDEN, Key, Namespace, POSITIVE, Scopes, UnitSource, WarningKind,
};
use super::segment::{Range, Segment, SignatureKind};
use super::unify::Checker;
use super::unit::{Item, Items};
use super::walk::Scheme;
use super::walk::typetexp::AnnotState;
use super::walk::value::arity;
use super::{Declined, Stop};
use crate::parse_arena::ParseArena;
use crate::parser::ast::PrimitiveRepr;
use crate::types::decl::PrimKind;
use crate::types::external_ffi_types::inclusion_compatible;
use std::cell::OnceCell;

/// What an inclusion reads and writes: the kernel asks for one too, between two
/// packages, where no walk is on the way. Marks go to `scopes`, links to `c`, types
/// of other units to `st`; the coercion and the error stay in [`Includes`].
pub struct Tables<'a> {
    pub c: &'a mut Checker,
    pub scopes: &'a mut Scopes,
    pub decls: &'a mut Decls,
    pub st: &'a mut AnnotState,
    /// `WalkState::schemes`.
    pub schemes: &'a [Scheme],
    pub units: &'a mut dyn UnitSource,
    /// The syntax of the unit and `WalkState::arities`, for its externals.
    pub arena: &'a ParseArena,
    pub items: Items<'a>,
    pub arities: &'a [u32],
}

impl Tables<'_> {
    /// [`Checker::equal`], which asks this unit what the kernel does not know.
    pub fn equal(&mut self, rename: bool, left: &[Ty], right: &[Ty]) -> bool {
        self.c.equal(&mut Declines, rename, left, right)
    }
}

/// The interface of the unit being checked, as it was published, in the unit's own
/// numbering. For nothing else: it is compared once, and no slot of its types is
/// filled before (the unit's own name is hidden while it is checked, `Scopes::hide_unit`,
/// so a type of it that another unit names is not found). `module M: Dep.S` can be
/// compared with one signature twice, and slots may hold its types by then.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Wanted {
    /// An index of `Scopes::units`.
    pub unit: u32,
    /// A row of its `SignaturePools::signatures`.
    pub signature: u32,
}

/// A wanted item and the binder that gives it.
#[derive(Clone, Copy)]
struct Pair<'a, 's> {
    segment: &'s Segment,
    /// The externals of the segment, made for the first pair of two.
    published: &'a OnceCell<Externals<'s>>,
    unit: u32,
    /// A row of `ordered_items`.
    item: u32,
    binder: Binder,
}

/// Warning 3 at the file when `binder` is deprecated and the wanted item, which has
/// `attributes`, is not (`check_deprecated_inclusion`,
/// compiler/ml/builtin_attributes.ml:122-125). O(1), and the attributes of a wanted
/// item whose binder is.
fn deprecated(scopes: &mut Scopes, binder: Binder, segment: &Segment, attributes: Range) {
    if says_deprecated(scopes, binder) && !is_deprecated(segment, attributes) {
        scopes.warn(WarningKind::DeprecatedInclusion, NONE, binder.0, 0);
    }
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
    /// `Extension_constructors`: the same. Its place is the file.
    Exception { have: Binder, item: u32 },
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
    /// The externals of the unit, made for the first that the signature has as one too:
    /// the binder, the item, and the row of `WalkState::arities`.
    externals: Vec<[u32; 3]>,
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
            externals,
            declarations,
        } = self;
        rows.clear();
        *identity = false;
        *mismatch = None;
        pairs.clear();
        positions.clear();
        externals.clear();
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
        tables: &mut Tables<'_>,
        have: Structure,
        want: Wanted,
    ) -> Result<(), Stop> {
        self.reset();
        let runtime = self.place(tables, have);
        self.pair(tables, have, want)?;
        let segment = tables.scopes.units[want.unit as usize].segment.clone();
        let published = OnceCell::new();
        for at in 0..self.pairs.len() {
            let (item, binder) = self.pairs[at];
            let pair = Pair {
                segment: &segment,
                published: &published,
                unit: want.unit,
                item,
                binder,
            };
            self.compare(tables, have, pair)?;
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
    fn place(&mut self, tables: &Tables<'_>, have: Structure) -> u32 {
        let scopes = &*tables.scopes;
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
                | BinderKind::ExtensionName
                | BinderKind::Type
                | BinderKind::Constructor
                | BinderKind::Label
                | BinderKind::ModuleType => false,
                BinderKind::Variable
                | BinderKind::Index
                | BinderKind::Alias
                | BinderKind::FunctorParameter => {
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
    fn pair(&mut self, tables: &mut Tables<'_>, have: Structure, want: Wanted) -> Result<(), Stop> {
        let segment = tables.scopes.units[want.unit as usize].segment.clone();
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
                SignatureKind::Extension => Namespace::Extension,
                SignatureKind::Module => return Err(Stop::Declined(Declined::Module)),
                SignatureKind::ModuleType => return Err(Stop::Declined(Declined::ModuleType)),
                SignatureKind::Class | SignatureKind::ClassType => {
                    unreachable!("ReScript has no classes")
                }
            };
            let name = segment.text(pools.identifiers[row.ident as usize].name);
            // The `t#row` of a private row is found in the structure's `t`, and is not
            // reported: `t` is (compiler/ml/includemod.ml:343-350).
            let row_of = match namespace == Namespace::Type
                && segment.type_declarations[row.declaration as usize].manifest == NONE
            {
                true => name.strip_suffix("#row"),
                false => None,
            };
            let name = row_of.unwrap_or(name);
            let name = tables.scopes.names.intern(name);
            let key = Key::new(name, namespace);
            let Some(binder) = tables.scopes.declared_in(have, key) else {
                if row_of.is_none() {
                    missing += 1;
                    first = first.min(item);
                }
                continue;
            };
            if namespace == Namespace::Type {
                let own = tables.scopes.binders.payload[binder.0 as usize];
                let declarations = segment.type_declarations.len();
                let foreign = &mut tables.st.foreign;
                foreign.stand_for(want.unit, declarations, row.declaration, own);
            }
            // The binder that is marked and has a place.
            let binder = match namespace == Namespace::Extension {
                true => Binder(tables.scopes.binders.payload[binder.0 as usize]),
                false => binder,
            };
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
        tables: &mut Tables<'_>,
        have: Structure,
        pair: Pair<'_, '_>,
    ) -> Result<(), Stop> {
        #[cfg(test)]
        super::steps::tick();
        let Pair {
            segment,
            item,
            binder,
            ..
        } = pair;
        let row = segment.signature.ordered_items[item as usize];
        let at = binder.0 as usize;
        let origin = Origin {
            unit: pair.unit,
            instance: NONE,
        };
        if row.kind == SignatureKind::Type {
            tables.scopes.mark_type(binder);
            let details = segment.signature.type_details[row.declaration as usize];
            deprecated(tables.scopes, binder, segment, details.attributes);
            let own = tables.scopes.binders.payload[at];
            let same = self
                .declarations
                .include(tables, own, origin, row.declaration)?;
            if !same {
                self.mismatch = Some(Mismatch::Type { have: binder, item });
                return Err(Stop::Error);
            }
            return Ok(());
        }
        if row.kind == SignatureKind::Extension {
            return self.exception(tables, have, pair, origin, row.declaration);
        }
        tables.scopes.mark_used(binder);
        let value = segment.signature.values[row.declaration as usize];
        let external = tables.scopes.binders.kind[at] == BinderKind::External;
        deprecated(tables.scopes, binder, segment, value.attributes);
        let wanted = tables
            .st
            .foreign
            .value(
                tables.c,
                &mut tables.st.declared,
                tables.scopes,
                tables.units,
                origin,
                row.declaration,
            )
            .map_err(Stop::Declined)?;
        let scheme = tables.scopes.binders.payload[at];
        let own = tables.schemes[scheme as usize].ty;
        // The links this gives the weak variables of the structure stay
        // (includecore.ml:47).
        let general = tables.c.moregeneral(&mut Declines, true, own, wanted);
        let both = external && value.primitive != NONE;
        let same = general
            && match value.primitive {
                NONE => true,
                primitive => both && self.same_external(tables, have, pair, primitive, wanted)?,
            };
        if !same {
            self.mismatch = Some(Mismatch::Value { have: binder, item });
            return Err(Stop::Error);
        }
        // One on both sides is no runtime item of either.
        if both {
            return Ok(());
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

    /// Two exceptions (`extension_constructors`, compiler/ml/includecore.ml:711-755).
    /// Both are public and of `exn`, so their arguments decide. One is marked as built
    /// before it is compared, and a deprecated one is not told. Cost:
    /// `Declarations::exception`.
    fn exception(
        &mut self,
        tables: &mut Tables<'_>,
        have: Structure,
        pair: Pair<'_, '_>,
        origin: Origin,
        wanted: u32,
    ) -> Result<(), Stop> {
        let Pair { item, binder, .. } = pair;
        tables.scopes.mark(binder, POSITIVE);
        let member = tables.scopes.binders.payload[binder.0 as usize];
        let same = self
            .declarations
            .exception(tables, member, origin, pair.segment, wanted)?;
        if !same {
            self.mismatch = Some(Mismatch::Exception { have: binder, item });
            return Err(Stop::Error);
        }
        self.rows.push(Included {
            item,
            have: binder,
            position: self.positions[(binder.0 - have.first) as usize],
            how: How::AsIs,
        });
        Ok(())
    }

    /// `Primitive.coercible` of two externals with their arities as their types have
    /// them (`normalize_primitive`, compiler/ml/includecore.ml:28-39): the same name,
    /// arity and kind, or two bindings with one description, whatever their names.
    ///
    /// Cost: the two descriptions, one `Checker::expand_head`, and once a unit 1 step an
    /// item and a binding.
    fn same_external(
        &mut self,
        tables: &mut Tables<'_>,
        have: Structure,
        pair: Pair<'_, '_>,
        primitive: u32,
        wanted: Ty,
    ) -> Result<bool, Stop> {
        if self.externals.is_empty() {
            self.list_externals(tables, have);
        }
        let at = self
            .externals
            .binary_search_by_key(&pair.binder.0, |row| row[0]);
        let [_, item, arities] = self.externals[at.expect("an external of the unit")];
        let Item::Declared(tree, _) = tables.items.item(tables.arena, item as usize) else {
            unreachable!("an external is declared")
        };
        let tree = tree.pval_prim.as_ref().expect("an external");
        let published = pair.published.get_or_init(|| Externals::new(pair.segment));
        let want = published.get(primitive);
        let want_arity = match arity(tables.c, wanted)? {
            Some(arity) => (arity >> 1) as i32,
            None => want.prim_arity,
        };
        let same_arity = (tables.arities[arities as usize] >> 1) as i32 == want_arity;
        Ok(match (tree, &want.prim_kind) {
            (PrimitiveRepr::PrimName(name), PrimKind::KindIntrinsic) => {
                same_arity && tables.arena.get_string(*name) == want.prim_name
            }
            (PrimitiveRepr::PrimFfi { spec, .. }, PrimKind::KindExternal(wanted)) => {
                inclusion_compatible(spec, wanted)
            }
            (PrimitiveRepr::PrimInlineConst(constant), PrimKind::KindInlineConst(wanted)) => {
                same_arity && constant == wanted
            }
            _ => false,
        })
    }

    /// The items that declare the externals of the unit. Both the items and the bindings
    /// are in the order of the source. 1 step an item and a binding.
    fn list_externals(&mut self, tables: &Tables<'_>, have: Structure) {
        let binders = &tables.scopes.binders;
        let declared = tables.scopes.log[have.log as usize..]
            .iter()
            .filter(|&&at| {
                #[cfg(test)]
                super::steps::tick();
                let kind = binders.kind[at as usize];
                matches!(kind, BinderKind::External | BinderKind::RelativeExternal)
            });
        let items = (0..tables.items.len()).filter(|&at| {
            #[cfg(test)]
            super::steps::tick();
            matches!(tables.items.item(tables.arena, at), Item::Declared(..))
        });
        let mut arities = 0;
        for (&binder, item) in declared.zip(items) {
            if binders.kind[binder as usize] == BinderKind::External {
                self.externals.push([binder, item as u32, arities]);
                arities += 1;
            }
        }
    }
}
