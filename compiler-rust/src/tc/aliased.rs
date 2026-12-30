//! What this unit declares in a module, reached through an alias of the module (R6d;
//! CHECKER_REWRITE.md 10.28, decision 291).
//!
//! OCaml substitutes the signature of `M` for `module N = M`, so `N.x` of type `t` is a
//! `N.t` (`Env.components_of_module`, compiler/ml/env.ml:1601-1760, over
//! `Mtype.strengthen`). Here `N.t` gets a row when it is named, and what names a type of
//! `M` is copied when it is used through `N`.

use super::decl::{capture_manifest, shape_of_params, tuple_from};
use super::expand::{ABBREV, ALIAS, LOCAL, PLAIN_PARAMS, PREDEF, PROJECTS};
use super::foreign::{
    DeclaredParams, ForeignTypes, Named, alias_row, name_variant, push_row, static_variant,
};
use super::graph::{CONSTR, NONE, Ty};
use super::instance::{Given, Prototype};
use super::module_place::ModulePlace;
use super::names::{ModuleStep, StepKind, TypeTarget};
use super::scope::{Binder, Scopes, UnitSource};
use super::segment::{EXTENDED, ExtraDescriptor, VariantRow};
use super::unify::Checker;
use super::Declined;

/// A structure of this unit: 12 bytes, in the order they start, that of the unit first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
struct OwnStructure {
    /// The structure it stands in, or [`NONE`].
    outer: u32,
    /// The binder of its module, [`NONE`] before it has one and for a `let module`.
    module: u32,
    /// Its members, [`NONE`] while it is open.
    table: u32,
}

/// A type of this unit as an alias names it: 12 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct OwnType {
    pub type_index: u32,
    /// The type index of its declaration.
    pub declared: u32,
    /// The module it is read from.
    pub instance: u32,
}

/// Where the declarations of the unit stand, and those named through an alias.
#[derive(Default)]
pub struct OwnTypes {
    structures: Vec<OwnStructure>,
    /// The structure that ended last.
    left: u32,
    /// The first type index of each group, the `t#row` of its fixed types included, and
    /// its structure.
    groups: Vec<[u32; 2]>,
    /// The types of modules with a manifest or parameters that are no distinct variables:
    /// type index, and the tuple of the parameters and the manifest.
    bodies: Vec<(u32, Ty)>,
    /// Each `t#row` and its `t`. Both ascend.
    fixed: Vec<[u32; 2]>,
    /// The inline records of constructors, which are no items of a module. Ascending.
    inlined: Vec<u32>,
    /// In the order of the type indices.
    pub rows: Vec<OwnType>,
    /// Scratch of [`ForeignTypes::route`]: the modules from the one an alias stands for
    /// down to the type, the last one first.
    steps: Vec<ModuleStep>,
    /// Scratch: the parameters of a declaration.
    params: Vec<Ty>,
}

impl OwnTypes {
    /// Forget the unit. O(1) a pool. The pattern names every field.
    pub fn reset(&mut self) {
        let OwnTypes {
            structures,
            left,
            groups,
            bodies,
            fixed,
            inlined,
            rows,
            steps,
            params,
        } = self;
        structures.clear();
        *left = NONE;
        groups.clear();
        bodies.clear();
        fixed.clear();
        inlined.clear();
        rows.clear();
        steps.clear();
        params.clear();
    }

    /// A structure in `outer` starts: its number. O(1).
    pub fn enter(&mut self, outer: u32) -> u32 {
        self.structures.push(OwnStructure {
            outer,
            module: NONE,
            table: NONE,
        });
        self.structures.len() as u32 - 1
    }

    /// A structure ended, with the members `table`. O(1).
    pub fn leave(&mut self, structure: u32, table: u32) {
        self.structures[structure as usize].table = table;
        self.left = structure;
    }

    /// `binder` is the module of the structure that ended last. O(1).
    pub fn name(&mut self, binder: u32) {
        self.structures[self.left as usize].module = binder;
    }

    /// The types from `first` on are of a group of `structure`. O(1).
    pub fn group(&mut self, first: u32, structure: u32) {
        self.groups.push([first, structure]);
    }

    /// `row` is the `t#row` of `owner`. O(1).
    pub fn fixed(&mut self, row: u32, owner: u32) {
        self.fixed.push([row, owner]);
    }

    /// `type_index` is an inline record. O(1).
    pub fn inlined(&mut self, type_index: u32) {
        self.inlined.push(type_index);
    }

    /// Whether it is one. A binary search.
    fn is_inlined(&self, type_index: u32) -> bool {
        self.inlined.binary_search(&type_index).is_ok()
    }

    /// The parameters of a type of a module, and its manifest when it has one: kept when
    /// an alias has to copy them. O(parameters).
    pub fn body(&mut self, c: &mut Checker, type_index: u32, params: &[Ty], manifest: Ty) {
        let plain = c.types.info(type_index).reserved & PLAIN_PARAMS != 0;
        if manifest.0 == NONE && plain {
            return;
        }
        let b = c.g.lists.len() as u32;
        c.g.lists.extend_from_slice(params);
        if manifest.0 != NONE {
            c.g.lists.push(manifest);
        }
        self.bodies.push((type_index, tuple_from(&mut c.g, b)));
    }

    /// The row of a type named through an alias, `None` for any other. One binary search.
    pub fn row(&self, type_index: u32) -> Option<OwnType> {
        let at = self.rows.binary_search_by_key(&type_index, |row| row.type_index);
        Some(self.rows[at.ok()?])
    }

    /// The type that is declared for `type_index`: itself for one that no alias names.
    /// The cost of [`OwnTypes::row`].
    pub fn declared(&self, type_index: u32) -> u32 {
        self.row(type_index).map_or(type_index, |row| row.declared)
    }

    /// The structure a type of the unit is declared in. One binary search.
    fn structure_of(&self, type_index: u32) -> u32 {
        let after = self.groups.partition_point(|group| group[0] <= type_index);
        self.groups[after - 1][1]
    }
}

/// Where [`ForeignTypes::route`] found a type: what is read from the last module.
struct Route {
    target: TypeTarget,
    /// Its declaration for a type of this unit.
    declared: u32,
    /// That module.
    read: Prototype,
}

impl ForeignTypes {
    /// The type `declared` of this unit, read from `instance`: its row, with the rows of
    /// the types its manifest names, as [`ForeignTypes::enter`].
    ///
    /// Cost: one probe for a type that has one. Else, for each type of the closure, 1 step
    /// and [`ForeignTypes::moved`] of its manifest.
    pub fn own_type(
        &mut self,
        c: &mut Checker,
        declared: &mut DeclaredParams,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        instance: u32,
        type_index: u32,
    ) -> Result<u32, Declined> {
        if let Some(Given::Type(known)) = self.instances.given(instance, type_index) {
            return Ok(known);
        }
        let from = self.marks(c);
        let row = self.own_row(c, instance, type_index);
        self.close_own(c, declared, scopes, source, from)?;
        Ok(row)
    }

    /// The type of a value of this unit read from `instance`; `None` when it names no type
    /// that the alias renames: then the value has it as it is, its variables too.
    ///
    /// Cost: 1 step a node and constructor, and [`ForeignTypes::moved`].
    pub fn own_value(
        &mut self,
        c: &mut Checker,
        declared: &mut DeclaredParams,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        instance: u32,
        ty: Ty,
    ) -> Result<Option<Ty>, Declined> {
        if !self.is_renamed(c, instance, ty) {
            return Ok(None);
        }
        let from = self.marks(c);
        let copy = self.moved(c, scopes, instance, ty)?;
        self.close_own(c, declared, scopes, source, from)?;
        Ok(Some(copy))
    }

    /// The types `roots` of a member of this unit, read from `instance`, into `out`. What
    /// they share they share after it. Cost: [`ForeignTypes::moved`].
    #[allow(clippy::too_many_arguments)]
    pub fn own_member(
        &mut self,
        c: &mut Checker,
        declared: &mut DeclaredParams,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        instance: u32,
        roots: &[Ty],
        out: &mut Vec<Ty>,
    ) -> Result<(), Declined> {
        let from = self.marks(c);
        let b = c.g.lists.len() as u32;
        c.g.lists.extend_from_slice(roots);
        let whole = tuple_from(&mut c.g, b);
        let copy = self.moved(c, scopes, instance, whole)?;
        let b = c.g.nodes[copy.0 as usize].b as usize;
        out.extend_from_slice(&c.g.lists[b..b + roots.len()]);
        self.close_own(c, declared, scopes, source, from)
    }

    /// How many rows there are, for [`ForeignTypes::close_own`].
    fn marks(&self, c: &Checker) -> [usize; 3] {
        [self.own.rows.len(), self.rows.len(), c.types.rows.len()]
    }

    /// The manifests of the rows made since `from`, and of those they name.
    fn close_own(
        &mut self,
        c: &mut Checker,
        declared: &mut DeclaredParams,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        from: [usize; 3],
    ) -> Result<(), Declined> {
        let [mut at, foreign, first_row] = from;
        while let Some(&row) = self.own.rows.get(at) {
            self.own_manifest(c, declared, scopes, row)?;
            at += 1;
        }
        self.close(c, declared, scopes, source, foreign, first_row)
    }

    /// The row of a type of this unit in `instance`, without its manifest when it is new.
    /// `Mtype.strengthen` gives a type without a manifest, and a private one that is no
    /// record and no variant, the declaration as its manifest (compiler/ml/mtype.ml:54-71);
    /// any other keeps its own. 1 step a new row.
    fn own_row(&mut self, c: &mut Checker, instance: u32, declared: u32) -> u32 {
        if let Some(Given::Type(known)) = self.instances.given(instance, declared) {
            return known;
        }
        let info = c.types.info(declared);
        let fixed = &self.own.fixed;
        let is_fixed = fixed.binary_search_by_key(&declared, |pair| pair[1]).is_ok();
        let type_index = if info.flags & ABBREV != 0 && !is_fixed {
            #[cfg(test)]
            super::steps::tick();
            let mut info = info;
            info.manifest = NONE;
            // A path through a module is not in the unit's own scope.
            info.flags &= !LOCAL;
            info.reserved &= !PROJECTS;
            let occurs = c.types.variances[declared as usize];
            let injective = c.types.injective_bits[declared as usize];
            push_row(c, info, occurs, injective)
        } else {
            alias_row(c, declared)
        };
        let row_of = fixed.binary_search_by_key(&declared, |pair| pair[0]);
        let owner = row_of.ok().map(|at| fixed[at][1]);
        self.instances
            .give(instance, declared, Given::Type(type_index));
        self.set_scope(c, type_index, instance);
        self.own.rows.push(OwnType {
            type_index,
            declared,
            instance,
        });
        if let Some(owner) = owner {
            let owner = self.own_row(c, instance, owner);
            c.types.set_row_owner(type_index, owner);
        }
        type_index
    }

    /// The manifest of a new row, and its parameters when they are no distinct variables:
    /// those of the declaration, renamed. A static variant is named after the type, as a
    /// component of a module is (compiler/ml/datarepr.ml:299-309).
    fn own_manifest(
        &mut self,
        c: &mut Checker,
        declared: &mut DeclaredParams,
        scopes: &mut Scopes,
        row: OwnType,
    ) -> Result<(), Declined> {
        let info = c.types.info(row.type_index);
        let plain = info.reserved & PLAIN_PARAMS != 0;
        let alias = info.flags & ALIAS != 0;
        if alias && plain {
            return Ok(());
        }
        let bodies = &self.own.bodies;
        let at = bodies.binary_search_by_key(&row.declared, |body| body.0);
        let body = bodies[at.expect("kept with its group")].1;
        let copy = self.moved(c, scopes, row.instance, body)?;
        let first = c.g.nodes[copy.0 as usize].b as usize;
        let after = first + usize::from(info.arity);
        let mut params = std::mem::take(&mut self.own.params);
        params.clear();
        params.extend_from_slice(&c.g.lists[first..after]);
        if !plain {
            declared.add(row.type_index, &params);
            // Read where GADTs are matched only (`Checker::mcomp`, R6c).
            if let (_, Some(bits)) = shape_of_params(c, &params) {
                c.types.set_constrained(row.type_index, bits);
            }
        }
        if !alias {
            let manifest = c.g.lists[after];
            if let Some(variant) = static_variant(c, manifest) {
                // The copy has the description of the declared one.
                own_description(c, variant);
                name_variant(c, variant, row.type_index, &params);
            }
            let manifest = capture_manifest(c, &params, manifest, NONE);
            c.types.rows[row.type_index as usize].manifest = manifest;
        }
        self.own.params = params;
        Ok(())
    }

    /// `Subst.type_expr` with the substitution of an alias: a copy of `ty` in which each
    /// type is what it is in `instance` ([`ForeignTypes::moved_type`]). Variables are
    /// shared, also one that is not generic. 1 step a node, and what
    /// `Checker::duplicate_type` says.
    fn moved(
        &mut self,
        c: &mut Checker,
        scopes: &mut Scopes,
        instance: u32,
        ty: Ty,
    ) -> Result<Ty, Declined> {
        let first = c.g.nodes.len();
        let copy = c.duplicate_type(ty);
        for at in first..c.g.nodes.len() {
            #[cfg(test)]
            super::steps::tick();
            let node = c.g.nodes[at];
            if node.tag() == CONSTR {
                c.g.nodes[at].a = self.moved_type(c, scopes, instance, node.a)?;
            } else if let Some(row) = named_variant(c, node.head, node.a) {
                let name = self.moved_type(c, scopes, instance, row.name)?;
                if name != row.name {
                    c.g.nodes[at].a = describe(c, VariantRow { name, ..row });
                }
            }
        }
        Ok(copy)
    }

    /// Whether `ty` names a type that is another one in `instance`. 1 step a node, and
    /// [`ForeignTypes::route`] a name.
    fn is_renamed(&mut self, c: &mut Checker, instance: u32, ty: Ty) -> bool {
        let table = self.instances.signature(instance);
        let generation = c.fresh_marks();
        let base = c.g.work.len();
        c.g.work.push(ty);
        while c.g.work.len() > base {
            let ty = c.g.work.pop().expect("above the base");
            let ty = c.g.repr(ty);
            if std::mem::replace(&mut c.marks[ty.0 as usize], generation) == generation {
                continue;
            }
            #[cfg(test)]
            super::steps::tick();
            let node = c.g.nodes[ty.0 as usize];
            let name = match node.tag() {
                CONSTR => node.a,
                _ => named_variant(c, node.head, node.a).map_or(NONE, |row| row.name),
            };
            if name != NONE
                && (self.own.is_inlined(name) || self.route(c, table, name).is_some())
            {
                c.g.work.truncate(base);
                return true;
            }
            let mut at = 0;
            while let Some(child) = c.child(node, at) {
                c.g.work.push(child);
                at += 1;
            }
        }
        false
    }

    /// What the type `type_index`, named in an item of the module that `instance` stands
    /// for, is in `instance`: itself when [`ForeignTypes::route`] finds no way. Cost: that
    /// of the route, a probe a module of it, and a row.
    fn moved_type(
        &mut self,
        c: &mut Checker,
        scopes: &mut Scopes,
        mut instance: u32,
        type_index: u32,
    ) -> Result<u32, Declined> {
        if self.own.is_inlined(type_index) {
            return Err(Declined::ModulePath);
        }
        let table = self.instances.signature(instance);
        let Some(route) = self.route(c, table, type_index) else {
            return Ok(type_index);
        };
        for at in (0..self.own.steps.len()).rev() {
            instance = self.instances.enter(instance, self.own.steps[at]);
        }
        self.instances.read(instance, route.read);
        match route.target {
            TypeTarget::Declared { .. } if route.declared == NONE => {
                let target = route.target;
                self.row(c, scopes, Named { target, instance })
            }
            _ => Ok(self.own_row(c, instance, route.declared)),
        }
    }

    /// The way to the type `type_index` from the module whose members are `table`, its
    /// modules in `OwnTypes::steps`, the last one first: its path from the first component
    /// on that is declared in that module itself. `None` when there is no such component:
    /// the path then starts outside, and stays (`Subst.module_path` renames the
    /// identifiers of the signature and no other). 1 step a component.
    fn route(&mut self, c: &Checker, table: u32, type_index: u32) -> Option<Route> {
        let info = c.types.info(type_index);
        if info.reserved & PREDEF != 0 {
            return None;
        }
        self.own.steps.clear();
        let mut route = Route {
            target: TypeTarget::Declared {
                unit: NONE,
                declaration: NONE,
            },
            declared: type_index,
            read: Prototype {
                place: ModulePlace::Own(Binder(NONE)),
                unit: NONE,
                signature: NONE,
                around: NONE,
                of: NONE,
            },
        };
        let mut structure;
        if info.flags & LOCAL != 0 {
            structure = self.own.structure_of(type_index);
            let own = self.own.structures[structure as usize];
            route.read.place = ModulePlace::Own(Binder(own.module));
            route.read.signature = own.table;
        } else {
            let instance = match self.own.row(type_index) {
                Some(row) => {
                    route.declared = row.declared;
                    row.instance
                }
                None => {
                    let at = self
                        .rows
                        .binary_search_by_key(&type_index, |row| row.type_index);
                    let row = self.rows[at.ok()?];
                    route.declared = NONE;
                    route.target = TypeTarget::Declared {
                        unit: row.unit,
                        declaration: row.declaration,
                    };
                    row.instance
                }
            };
            // A type of another unit that no alias renames.
            let instance = self.instances.instances.get(instance as usize)?;
            route.read = self.instances.prototypes[instance.prototype as usize];
            let mut module = self.instances.modules[instance.module as usize];
            loop {
                #[cfg(test)]
                super::steps::tick();
                self.own.steps.push(ModuleStep {
                    unit: module.unit,
                    item: module.item,
                    kind: StepKind::Plain,
                });
                if module.parent == NONE {
                    break;
                }
                module = self.instances.modules[module.parent as usize];
            }
            if module.unit != NONE {
                return None;
            }
            structure = self.structure_of_alias(module.item);
        }
        loop {
            #[cfg(test)]
            super::steps::tick();
            let around = self.own.structures[structure as usize];
            if around.table == table {
                return Some(route);
            }
            if around.outer == NONE || around.module == NONE {
                return None;
            }
            self.own.steps.push(ModuleStep {
                unit: NONE,
                item: around.module,
                kind: StepKind::Plain,
            });
            structure = around.outer;
        }
    }
}

/// The variant node `ty` gets a description of its own. O(1).
fn own_description(c: &mut Checker, ty: Ty) {
    let node = c.g.nodes[ty.0 as usize];
    let ExtraDescriptor::Variant(row) = c.extras.descriptors[node.a as usize] else {
        unreachable!("a variant");
    };
    let row = c.extras.variants[row as usize];
    c.g.nodes[ty.0 as usize].a = describe(c, row);
}

/// The descriptor of a new row of a variant. Amortized O(1).
fn describe(c: &mut Checker, row: VariantRow) -> u32 {
    c.extras.variants.push(row);
    let row = c.extras.variants.len() as u32 - 1;
    c.extras.descriptors.push(ExtraDescriptor::Variant(row));
    c.extras.descriptors.len() as u32 - 1
}

/// The row of a variant that has a name. O(1).
fn named_variant(c: &Checker, head: u32, a: u32) -> Option<VariantRow> {
    if head & EXTENDED == 0 {
        return None;
    }
    let ExtraDescriptor::Variant(row) = c.extras.descriptors[a as usize] else {
        return None;
    };
    Some(c.extras.variants[row as usize]).filter(|row| row.name != NONE)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<OwnStructure>(), 12);
        assert_eq!(std::mem::size_of::<OwnType>(), 12);
    }
}
