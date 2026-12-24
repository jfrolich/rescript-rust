//! The types of other units a unit names (R5a-2b; CHECKER_REWRITE.md 10.18).
//!
//! A type of another unit is a row of the unit's own `expand::TypeTable`,
//! made when an annotation first names it, or when the manifest of such a
//! type does. The row is a translation of what the other unit published:
//! arity, flags and variance are copied, and the manifest becomes a template
//! of this unit's graph whose constructors have this unit's type indices.
//! From then on the kernel reads it as it reads a declaration of the unit: an
//! expansion never reads a segment, never looks a name up and never hashes.
//!
//! The identity of a type is the unit and the `type_declarations` row that
//! declares it, not the path it was reached by. [`ForeignTypes::slots`] has
//! one entry for each such row, which holds the type's index in this unit or
//! `NONE`: two paths to one declaration are one type index, after two loads.
//!
//! Nothing here is shared between workers. A segment is read and never
//! written.

use super::Declined;
use super::decl::capture_manifest;
use super::expand::{ABBREV, DATATYPE, IMMEDIATE_TYPE, MAY_OCCUR, PLAIN_PARAMS, PRIVATE, TypeInfo};
use super::graph::{ARROW, CONSTR, GENERIC, NONE, Node, Param, TUPLE, Ty, VAR};
use super::name_table::Name;
use super::names::{PathErrorKind, READ, TypeTarget};
use super::scope::{Scopes, UnitSource};
use super::segment::{
    DECL_IMMEDIATE, DECL_PRIVATE, DeclarationKind, EXTENDED, ExtraDescriptor, Segment, TypeDecl,
};
use super::template::{Forward, RELATIVE, Template, parameters, slots};
use super::unify::Checker;

/// A type of another unit that this unit has a row for: 12 bytes, in the
/// order entered, which is the order of the type indices. What is not
/// translated, its members above all, is read from the declaration this row
/// names, by the slice that needs it (CHECKER_REWRITE 10.18, decision 47).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct ForeignType {
    /// An index of `Scopes::units`.
    pub unit: u32,
    /// A row of its segment's `type_declarations`.
    pub declaration: u32,
    pub type_index: u32,
}

/// The table of a worker: which declarations of the units it knows this unit
/// has entered.
#[derive(Default)]
pub struct ForeignTypes {
    /// By unit of the worker: the first of its entries in `slots`, or `NONE`
    /// while no annotation of any unit this worker checked named a type of
    /// it. Kept for the worker, as `Scopes::units` is.
    bases: Vec<u32>,
    /// By `bases[unit] + declaration`: the type index in this unit, or
    /// `NONE`. The entries are kept for the worker, what they hold is the
    /// unit's: [`ForeignTypes::reset`] takes back what `rows` lists.
    slots: Vec<u32>,
    /// The types entered in this unit.
    pub rows: Vec<ForeignType>,
    /// By [`Name`]: the type index of a predefined type, or `NONE`; a name
    /// beyond the end is none. Written once, by
    /// [`ForeignTypes::set_predefined`].
    predefined: Vec<u32>,
    /// By node of the template being translated: the node made for it, live
    /// when its generation is `generation`. A template of a declaration with
    /// members holds their types too, so only the nodes reached are written.
    forward: Vec<Forward>,
    generation: u32,
    /// Scratch of [`ForeignTypes::translate`]: the template's nodes still to
    /// be filled, as they are met.
    work: Vec<u32>,
    /// Scratch of the same: the parameters of the declaration.
    params: Vec<Ty>,
}

impl ForeignTypes {
    /// Forget the unit: the entries it wrote, by its own list, and the list.
    /// O(types entered), 1 step each; no pool is freed. `bases`, `slots` and
    /// `predefined` are the worker's, `forward` is dated by `generation`,
    /// which only grows. The pattern names every field.
    pub fn reset(&mut self) {
        let ForeignTypes {
            bases,
            slots,
            rows,
            predefined: _,
            forward: _,
            generation: _,
            work,
            params,
        } = self;
        forget(bases, slots, rows, 0);
        work.clear();
        params.clear();
    }

    /// Amortized O(1), once a predefined type and worker: `name` is the
    /// predefined type `type_index`.
    pub fn set_predefined(&mut self, name: Name, type_index: u32) {
        let at = name.0 as usize;
        if at >= self.predefined.len() {
            self.predefined.resize(at + 1, NONE);
        }
        self.predefined[at] = type_index;
    }

    /// The type index of a target that has one in this unit, or `NONE`. O(1):
    /// two loads and their bounds tests, no step.
    pub fn known(&self, target: TypeTarget) -> u32 {
        match target {
            TypeTarget::Predefined(name) => self
                .predefined
                .get(name.0 as usize)
                .copied()
                .unwrap_or(NONE),
            TypeTarget::Declared { unit, declaration } => match self.bases.get(unit as usize) {
                Some(&base) if base != NONE => self.slots[(base + declaration) as usize],
                _ => NONE,
            },
        }
    }

    /// The type index of a target, entered in this unit when it has none:
    /// its row, and the rows of the types its manifest names, and so on
    /// through the abbreviations. The closure is entered now and not at an
    /// expansion for two reasons: an expansion cannot say that the unit
    /// declines, and it must not look a name up (CHECKER_REWRITE 10.18,
    /// decision 43). A type that is no abbreviation is one row.
    ///
    /// `Err` when some type of the closure is not built: the rows of the call
    /// are forgotten (their type indices stay unused).
    ///
    /// Cost: 1 step, for a type this unit has. Else, for each type of the
    /// closure, 2 steps and 1 a parameter, and for its manifest
    /// [`ForeignTypes::translate`] and one pass of `TypeTable::mark_rows`.
    /// Nothing depends on how many types the other unit declares, but the
    /// first time a worker names a type of a unit, `slots` gets one entry for
    /// each of its declarations (one fill, no step, as `Scopes::import_table`
    /// is once a worker). No recursion: the closure is `rows` itself.
    pub fn enter(
        &mut self,
        c: &mut Checker,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        target: TypeTarget,
    ) -> Result<u32, Declined> {
        #[cfg(test)]
        super::steps::tick();
        let known = self.known(target);
        if known != NONE {
            return Ok(known);
        }
        let first = self.rows.len();
        let first_row = c.types.rows.len();
        let entered = self.enter_closure(c, scopes, source, target, first);
        if entered.is_err() {
            let ForeignTypes {
                bases, slots, rows, ..
            } = self;
            forget(bases, slots, rows, first);
            return entered;
        }
        c.types.mark_rows(
            first_row..c.types.rows.len(),
            &c.g.template_nodes,
            &c.g.template_lists,
            &c.g.template_pools,
            &c.extras.descriptors,
        );
        entered
    }

    /// The rows of [`ForeignTypes::enter`], from `first` on, and their
    /// manifests; its cost but for the pass over the templates.
    fn enter_closure(
        &mut self,
        c: &mut Checker,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        target: TypeTarget,
        first: usize,
    ) -> Result<u32, Declined> {
        let type_index = self.row(c, scopes, target)?;
        let mut at = first;
        while let Some(&row) = self.rows.get(at) {
            self.translate(c, scopes, source, row)?;
            at += 1;
        }
        Ok(type_index)
    }

    /// The type index of a target, with a new row without a manifest when it
    /// has none in this unit. What is read of the declaration: its arity, its
    /// kind (`expand::DATATYPE`), `type_private`, whether it has a manifest,
    /// `type_immediate`, `type_variance`, and that its parameters are
    /// distinct variables. The unit is logged as read. `Err` for a predefined
    /// name this compiler does not have and for a declaration with a
    /// constraint.
    ///
    /// Cost: 1 step a new row and 1 a parameter.
    fn row(
        &mut self,
        c: &mut Checker,
        scopes: &mut Scopes,
        target: TypeTarget,
    ) -> Result<u32, Declined> {
        let known = self.known(target);
        if known != NONE {
            return Ok(known);
        }
        let TypeTarget::Declared { unit, declaration } = target else {
            return Err(Declined::MissingType);
        };
        #[cfg(test)]
        super::steps::tick();
        scopes.read_unit(unit, READ);
        let segment = &*scopes.units[unit as usize].segment;
        let decl = segment.type_declarations[declaration as usize];
        if !plain_parameters(segment, decl) {
            return Err(Declined::ForeignConstraint);
        }
        let type_index = c.types.rows.len() as u32;
        let private = decl.flags & DECL_PRIVATE != 0;
        let mut flags = 0;
        if decl.kind != DeclarationKind::Abstract {
            flags |= DATATYPE;
        }
        if decl.manifest != NONE {
            // `Env.find_type_expansion` (compiler/ml/env.ml:900-914).
            flags |= if private && decl.kind == DeclarationKind::Abstract {
                PRIVATE
            } else {
                ABBREV
            };
        }
        c.types.rows.push(TypeInfo {
            manifest: NONE,
            scope: 0,
            newtype: NONE,
            arity: decl.arity,
            flags,
            reserved: PLAIN_PARAMS
                | if decl.flags & DECL_IMMEDIATE != 0 {
                    IMMEDIATE_TYPE
                } else {
                    0
                },
        });
        // The declarations of the unit in between have no variance yet.
        c.types.variances.resize(type_index as usize, NONE);
        c.types.variances.push(c.types.occurs.len() as u32);
        let first = decl.variance as usize;
        let variance = &segment.signature.variance[first..first + usize::from(decl.arity)];
        let mut injective = 0;
        for (parameter, &variance) in variance.iter().enumerate() {
            c.types.occurs.push(variance & MAY_OCCUR);
            if variance & super::decl::INJECTIVE != 0 {
                injective |= 1u32.checked_shl(parameter as u32).unwrap_or(0);
            }
        }
        c.types.injective_bits.resize(type_index as usize, 0);
        c.types.injective_bits.push(injective);
        let slot = self.slot(unit, segment.type_declarations.len(), declaration);
        self.slots[slot] = type_index;
        self.rows.push(ForeignType {
            unit,
            declaration,
            type_index,
        });
        Ok(type_index)
    }

    /// The entry of a declaration in `slots`. O(1), but the first time a
    /// worker needs one of the unit: `declarations` entries, filled with
    /// `NONE`.
    fn slot(&mut self, unit: u32, declarations: usize, declaration: u32) -> usize {
        let at = unit as usize;
        if at >= self.bases.len() {
            self.bases.resize(at + 1, NONE);
        }
        if self.bases[at] == NONE {
            self.bases[at] = self.slots.len() as u32;
            self.slots.resize(self.slots.len() + declarations, NONE);
        }
        (self.bases[at] + declaration) as usize
    }

    /// The manifest of a row, when its declaration has one: the nodes of the
    /// published template that the body reaches, as generic nodes of this
    /// unit's graph, each constructor with the type index of what its path
    /// names (a new row when it has none), then `decl::capture_manifest` of
    /// the parameters and that body. A node met twice is one node, so what
    /// the published body shares, the template shares.
    ///
    /// A variable gets no name and a label no location: an instance has no
    /// name (compiler/ml/btype.ml:510), and the location is one of the other
    /// unit's source.
    ///
    /// Cost: 1 step a node of the body and 1 a parameter, 1 a constructor of
    /// a type that has a row, for each constructor
    /// `Scopes::published_type`, one `NameTable::intern` a label, and the
    /// capture. A queue, no recursion; no allocation but the growth of the
    /// pools.
    fn translate(
        &mut self,
        c: &mut Checker,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        row: ForeignType,
    ) -> Result<(), Declined> {
        let segment = &*scopes.units[row.unit as usize].segment;
        let decl = segment.type_declarations[row.declaration as usize];
        if decl.manifest == NONE {
            return Ok(());
        }
        let root = segment.signature.roots[decl.manifest as usize];
        let template = segment.templates[root.template as usize];
        self.generation = match self.generation.checked_add(1) {
            Some(generation) => generation,
            None => {
                self.forward.clear();
                1
            }
        };
        self.work.clear();
        self.params.clear();
        for at in 0..u32::from(decl.arity) {
            let segment = &*scopes.units[row.unit as usize].segment;
            let param = segment.signature.roots[(decl.params + at) as usize].ty;
            let param = self.reference(c, param)?;
            self.params.push(param);
        }
        let body = self.reference(c, root.ty)?;
        let mut at = 0;
        while let Some(&relative) = self.work.get(at) {
            at += 1;
            let target = self.forward[relative as usize].target;
            let node = self.fill(c, scopes, source, row.unit, template, relative)?;
            c.g.nodes[target as usize] = node;
        }
        let manifest = capture_manifest(c, &self.params, body, NONE);
        c.types.rows[row.type_index as usize].manifest = manifest;
        Ok(())
    }

    /// The node of this unit's graph for a reference of the template being
    /// translated: the one it has, or a new one that `fill` writes. 1 step a
    /// new node. A type declaration is generalized before it is published
    /// (compiler/ml/typedecl.ml:1595-1596), so every reference is relative:
    /// one that is not declines.
    fn reference(&mut self, c: &mut Checker, ty: Ty) -> Result<Ty, Declined> {
        if ty.0 & RELATIVE == 0 {
            return Err(Declined::NotBuilt);
        }
        let relative = ty.0 & !RELATIVE;
        let at = relative as usize;
        if at >= self.forward.len() {
            self.forward.resize(at + 1, Forward::default());
        }
        let known = self.forward[at];
        if known.generation == self.generation {
            return Ok(Ty(known.target));
        }
        #[cfg(test)]
        super::steps::tick();
        let serial = c.g.nodes.len() as u32;
        let made = c.g.push(Node {
            head: VAR,
            level: GENERIC,
            a: NONE,
            b: serial,
        });
        self.forward[at] = Forward {
            generation: self.generation,
            target: made.0,
        };
        self.work.push(relative);
        Ok(made)
    }

    /// The description of the node made for node `relative` of `template`, a
    /// template of `unit`'s segment. [`ForeignTypes::translate`] states the
    /// cost. The segment is indexed again after each call that reads names or
    /// other units: two loads.
    fn fill(
        &mut self,
        c: &mut Checker,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        unit: u32,
        template: Template,
        relative: u32,
    ) -> Result<Node, Declined> {
        let segment = &*scopes.units[unit as usize].segment;
        let mut node = segment.template_nodes[(template.nodes + relative) as usize];
        node.level = GENERIC;
        match node.tag() {
            VAR => {
                node.a = NONE;
                node.b = self.forward[relative as usize].target;
            }
            _ if node.head & EXTENDED != 0 => {
                return Err(unbuilt_row(
                    segment.signature.descriptor_extras[node.a as usize],
                ));
            }
            CONSTR | TUPLE => {
                let children = node.b + u32::from(node.tag() == CONSTR);
                let slots = slots(&segment.template_lists, &segment.template_pools, template);
                node.b = c.g.lists.len() as u32;
                if node.tag() == CONSTR {
                    c.g.lists.push(Ty(NONE));
                }
                for at in 0..node.arity() {
                    let child = self.reference(c, slots[(children + at) as usize])?;
                    c.g.lists.push(child);
                }
                if node.tag() == CONSTR {
                    let target = scopes
                        .published_type(unit, node.a, source)
                        .map_err(|error| declined(error.kind))?;
                    node.a = self.row(c, scopes, target)?;
                }
            }
            ARROW => {
                node.a = self.reference(c, Ty(node.a))?.0;
                let first = node.b;
                node.b = c.g.params.len() as u32;
                for at in 0..node.arity() {
                    let Scopes { names, units, .. } = &mut *scopes;
                    let segment = &*units[unit as usize].segment;
                    let param =
                        parameters(&segment.template_params, &segment.template_pools, template)
                            [(first + at) as usize];
                    let label = match param.label {
                        NONE => NONE,
                        label => {
                            let name = names.intern(segment.text(label >> 1));
                            name.0 << 1 | label & 1
                        }
                    };
                    let ty = self.reference(c, param.ty)?;
                    c.g.params.push(Param {
                        ty,
                        label,
                        loc: NONE,
                    });
                }
            }
            _ => return Err(Declined::NotBuilt),
        }
        Ok(node)
    }
}

/// Take back the entries of the types from row `first` on, and the rows. 1
/// step a type.
fn forget(bases: &[u32], slots: &mut [u32], rows: &mut Vec<ForeignType>, first: usize) {
    for row in rows.drain(first..) {
        #[cfg(test)]
        super::steps::tick();
        slots[(bases[row.unit as usize] + row.declaration) as usize] = NONE;
    }
}

/// Whether the parameters of a published declaration are pairwise distinct
/// variables (`expand::PLAIN_PARAMS`). They are the first roots of the
/// declaration's template (bridge/from_old.rs, "Schemes") and `Graph::capture`
/// numbers the nodes in the order it meets them, so a parameter that is a
/// node met before has a number that is not above the one before it. 1 step a
/// parameter.
fn plain_parameters(segment: &Segment, decl: TypeDecl) -> bool {
    let mut above = 0;
    for at in decl.params..decl.params + u32::from(decl.arity) {
        #[cfg(test)]
        super::steps::tick();
        let root = segment.signature.roots[at as usize];
        if root.ty.0 & RELATIVE == 0 {
            return false;
        }
        let relative = root.ty.0 & !RELATIVE;
        let first = segment.templates[root.template as usize].nodes;
        let node = segment.template_nodes[(first + relative) as usize];
        if node.tag() != VAR || relative < above {
            return false;
        }
        above = relative + 1;
    }
    true
}

/// Why a type cannot be entered whose manifest has a node of a slice that is
/// not built: the reason an annotation with the same node declines for. The
/// kernel orders the fields of an object and the tags of a variant by their
/// text, which it reads from a pool nothing fills in a unit yet (R6b). O(1).
fn unbuilt_row(extra: ExtraDescriptor) -> Declined {
    match extra {
        ExtraDescriptor::Variant(_) => Declined::PolyVariantType,
        ExtraDescriptor::Package(_) => Declined::PackageType,
        ExtraDescriptor::Object
        | ExtraDescriptor::Field { .. }
        | ExtraDescriptor::Nil
        | ExtraDescriptor::Univar(_)
        | ExtraDescriptor::Poly
        | ExtraDescriptor::Substitution => Declined::ObjectType,
    }
}

/// The reason a path that does not end at a declaration declines for. In a
/// published manifest every kind does: OCaml enters the type and leaves it
/// unexpanded (`Not_found` of `find_type`, compiler/ml/ctype.ml), and nothing
/// here can hold a type without a declaration. O(1).
pub fn declined(kind: PathErrorKind) -> Declined {
    match kind {
        PathErrorKind::Abstract | PathErrorKind::RecursiveModule => Declined::AbstractModule,
        PathErrorKind::Application | PathErrorKind::Functor => Declined::FunctorApplication,
        PathErrorKind::Unsupported => Declined::ModulePath,
        PathErrorKind::Unbound | PathErrorKind::UnboundModule | PathErrorKind::MissingAlias => {
            Declined::MissingType
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<ForeignType>(), 12);
        assert_eq!(std::mem::size_of::<TypeTarget>(), 12);
    }
}
