//! Which module a path leads to, and in which instance its signature is read (R6d;
//! CHECKER_REWRITE.md 10.28, decisions 291 to 293).
//!
//! The modules of one named module type share the rows of what the type declares. Which
//! of them is meant is said by an instance `How::New`: `Dep.X`
//! for `module X: S`, and below it every module of `S`. An alias is no module of its own:
//! `Prototype::of` is the instance of the module it leads to.

use super::foreign::ForeignTypes;
use super::graph::NONE;
use super::instance::Prototype;
use super::names::{ModuleStep, PathError, PathErrorKind, StepKind, UNSUPPORTED, module_error};
use super::scope::{
    Binder, BinderKind, Key, Namespace, Resolved, ResolvedKind, Scopes, TableId, UNIT_MASK,
    UnitSource,
};
use super::segment::{FUNCTOR_SCOPE, ModuleTypeRow, PathRow, UNIT_SCOPE};

/// The module or module type a path leads to once every alias is followed
/// (`Env.normalize_path`, compiler/ml/env.ml:991-1019): 16 bytes. Two paths are one module
/// when these are equal.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ModulePlace {
    /// One of this unit that is no alias.
    Own(Binder),
    /// A whole unit.
    Unit(u32),
    /// A `signature.modules` row of `unit` that is no alias. `within`: the instance whose
    /// signature lists it, [`NONE`] when no module on the way has a named module type.
    Declared { unit: u32, row: u32, within: u32 },
    /// Nothing, for a module type whose name in this unit goes through a hidden module when
    /// the unit is compared with its interface: a path of `Includes::hidden_paths`.
    Hidden(u32),
}

/// `Prototype::signature` of a functor.
pub const FUNCTOR: u32 = NONE - 1;

/// Where the walk is.
#[derive(Clone, Copy)]
enum At {
    /// The module an instance stands for.
    Instance(u32),
    /// An item that is in no instance.
    Resolved(Resolved),
    /// Row `row` of `signature.modules` of `unit`, listed by the signature of `within`.
    Declared {
        unit: u32,
        row: u32,
        within: u32,
        module_type: bool,
    },
    /// A row of `signature.paths` of `unit`, written in a signature read in `within`.
    Path {
        unit: u32,
        path: u32,
        within: u32,
        module_type: bool,
    },
    Found(Prototype),
}

/// What is to be done with the module found next, the last one first.
#[derive(Clone, Copy)]
pub(super) enum Waiting {
    /// Its member of this name, a string of `unit`.
    Member {
        unit: u32,
        name: u32,
        module_type: bool,
    },
    /// The `signature.modules` row its signature lists.
    Row {
        unit: u32,
        row: u32,
        module_type: bool,
    },
    /// It is the module type of the module `place`, whose instance is this.
    TypeOf { instance: u32, place: ModulePlace },
    /// It is what this instance stands for.
    Read(u32),
}

impl ForeignTypes {
    /// What the module or module type `item`, listed by the signature of `within`, leads to.
    /// `Err` as `Scopes::module_shape`, but an abstract module type is found.
    ///
    /// Cost: that of `Scopes::module_shape`, and 1 step an alias, name and component on the
    /// way; an instance on it is read once a unit.
    pub fn module_of(
        &mut self,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        item: Resolved,
        within: u32,
    ) -> Result<Prototype, PathError> {
        found_or_abstract(scopes.module_shape(item, source))?;
        let at = match item.kind() {
            ResolvedKind::Import(row) => declared(scopes, row, within),
            _ => At::Resolved(item),
        };
        self.locate(scopes, source, at)
    }

    /// [`ForeignTypes::module_of`] of row `path` of `signature.paths` of `unit`.
    pub fn published_module(
        &mut self,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        unit: u32,
        path: u32,
        module_type: bool,
    ) -> Result<Prototype, PathError> {
        found_or_abstract(scopes.published_shape(unit, path, module_type, source))?;
        let at = At::Path {
            unit,
            path,
            within: NONE,
            module_type,
        };
        self.locate(scopes, source, at)
    }

    /// Where the module type declared `at` leads to. The cost of [`ForeignTypes::module_of`].
    pub fn module_type_at(
        &mut self,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        at: ModulePlace,
    ) -> Result<Prototype, PathError> {
        let at = match at {
            ModulePlace::Own(binder) => {
                return self.module_of(scopes, source, Resolved::binder(binder), NONE);
            }
            ModulePlace::Declared { unit, row, within } => {
                if let Some(path) = named_type(scopes, unit, row) {
                    found_or_abstract(scopes.published_shape(unit, path, true, source))?;
                }
                At::Declared {
                    unit,
                    row,
                    within,
                    module_type: true,
                }
            }
            ModulePlace::Unit(_) | ModulePlace::Hidden(_) => return Err(UNSUPPORTED),
        };
        self.locate(scopes, source, at)
    }

    /// The module type that the one declared `at` is a name of, as it is declared; `None`
    /// when it is written out or abstract. The cost of [`ForeignTypes::module_of`] of the
    /// module before it on the path.
    pub fn module_type_named(
        &mut self,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        at: ModulePlace,
    ) -> Result<Option<ModulePlace>, PathError> {
        let (unit, row, within) = match at {
            ModulePlace::Own(binder) => {
                if scopes.binders.kind[binder.0 as usize] != BinderKind::ModuleTypeName {
                    return Ok(None);
                }
                let target = Resolved(scopes.binders.payload[binder.0 as usize]);
                let row = match target.kind() {
                    ResolvedKind::Binder(target) => return Ok(Some(ModulePlace::Own(target))),
                    ResolvedKind::Import(row) => row,
                    ResolvedKind::Unit(_) => return Err(UNSUPPORTED),
                };
                let around = self.written_as(binder.0);
                self.settle(scopes, source, around)?;
                let within = self.instances.read_as(around).map_or(NONE, |read| read.of);
                return Ok(Some(place(scopes, row, within)));
            }
            ModulePlace::Declared { unit, row, within } => (unit, row, within),
            ModulePlace::Unit(_) | ModulePlace::Hidden(_) => return Err(UNSUPPORTED),
        };
        let Some(path) = named_type(scopes, unit, row) else {
            return Ok(None);
        };
        let pools = &scopes.units[unit as usize].segment.signature;
        let (parent, name) = match pools.paths[path as usize] {
            PathRow::Ident(ident) => {
                let item = pools.identifiers[ident as usize].scope;
                let Some(listed) = pools.ordered_items.get(item as usize) else {
                    return Err(UNSUPPORTED);
                };
                let row = listed.declaration;
                let within = self.instance_of_item(scopes, within, unit, item);
                return Ok(Some(ModulePlace::Declared { unit, row, within }));
            }
            PathRow::Dot { parent, name, .. } => (parent, name),
            PathRow::Apply { .. } => return Err(module_error(PathErrorKind::Application)),
        };
        found_or_abstract(scopes.published_shape(unit, parent, false, source))?;
        let around = At::Path {
            unit,
            path: parent,
            within,
            module_type: false,
        };
        let around = self.locate(scopes, source, around)?;
        let table = match (around.signature, around.unit) {
            (NONE, _) => return Err(module_error(PathErrorKind::Abstract)),
            (FUNCTOR, _) => return Err(module_error(PathErrorKind::MissingAlias)),
            (table, NONE) => TableId(table),
            (signature, unit) => scopes.import_table(unit, signature),
        };
        let key = Key::new(scopes.segment_name(unit, name), Namespace::ModuleType);
        let found = scopes.search(table, key);
        let found = found.ok_or(module_error(PathErrorKind::MissingAlias))?;
        match scopes.resolved(table, found).kind() {
            ResolvedKind::Import(row) => Ok(Some(place(scopes, row, around.of))),
            _ => Err(UNSUPPORTED),
        }
    }

    /// Read `instance`, if it is not: `Instances::prototypes` has its module. The shape of
    /// that was asked for, so no alias on the way comes back to itself.
    pub(super) fn settle(
        &mut self,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        instance: u32,
    ) -> Result<(), PathError> {
        if instance != NONE && self.instances.read_as(instance).is_none() {
            self.locate(scopes, source, At::Instance(instance))?;
        }
        Ok(())
    }

    /// The walk of the above: a loop.
    fn locate(
        &mut self,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        mut at: At,
    ) -> Result<Prototype, PathError> {
        self.waiting.clear();
        loop {
            #[cfg(test)]
            super::steps::tick();
            at = match at {
                At::Instance(instance) => match self.instances.read_as(instance) {
                    Some(read) => At::Found(read),
                    None => {
                        self.waiting.push(Waiting::Read(instance));
                        let row = self.instances.instances[instance as usize];
                        let name = self.instances.modules[row.module as usize];
                        match (name.unit, row.outer) {
                            (NONE, _) => At::Resolved(Resolved::binder(Binder(name.item))),
                            (unit, NONE) => At::Declared {
                                unit,
                                row: name.item,
                                within: NONE,
                                module_type: false,
                            },
                            (unit, outer) => {
                                self.waiting.push(Waiting::Row {
                                    unit,
                                    row: name.item,
                                    module_type: false,
                                });
                                At::Instance(outer)
                            }
                        }
                    }
                },
                At::Resolved(item) => match item.kind() {
                    ResolvedKind::Unit(unit) => {
                        let table = scopes.import_table(unit, 0);
                        At::Found(Prototype {
                            place: ModulePlace::Unit(unit),
                            unit,
                            signature: scopes.signature_of(table),
                            around: NONE,
                            of: NONE,
                        })
                    }
                    ResolvedKind::Import(row) => declared(scopes, row, NONE),
                    ResolvedKind::Binder(binder) => self.own_module(scopes, binder)?,
                },
                At::Declared {
                    unit,
                    row,
                    within,
                    module_type,
                } => self.declared_module(scopes, unit, row, within, module_type)?,
                At::Path {
                    unit,
                    path,
                    within,
                    module_type,
                } => self.start_of(scopes, source, unit, path, within, module_type)?,
                At::Found(found) => match self.waiting.pop() {
                    None => return Ok(found),
                    Some(Waiting::Read(instance)) => {
                        self.instances.read(instance, found);
                        At::Found(found)
                    }
                    Some(Waiting::TypeOf { instance, place }) => {
                        let found = Prototype {
                            place,
                            of: instance,
                            ..found
                        };
                        self.instances.read(instance, found);
                        At::Found(found)
                    }
                    Some(Waiting::Row {
                        unit,
                        row,
                        module_type,
                    }) => At::Declared {
                        unit,
                        row,
                        within: found.of,
                        module_type,
                    },
                    Some(Waiting::Member {
                        unit,
                        name,
                        module_type,
                    }) => {
                        let table = match (found.signature, found.unit) {
                            (NONE, _) => return Err(module_error(PathErrorKind::Abstract)),
                            (FUNCTOR, _) => return Err(module_error(PathErrorKind::MissingAlias)),
                            (table, NONE) => TableId(table),
                            (signature, unit) => scopes.import_table(unit, signature),
                        };
                        let namespace = match module_type {
                            true => Namespace::ModuleType,
                            false => Namespace::Module,
                        };
                        let key = Key::new(scopes.segment_name(unit, name), namespace);
                        let member = scopes
                            .search(table, key)
                            .ok_or(module_error(PathErrorKind::MissingAlias))?;
                        match scopes.resolved(table, member).kind() {
                            ResolvedKind::Import(row) => declared(scopes, row, found.of),
                            _ => return Err(UNSUPPORTED),
                        }
                    }
                },
            };
        }
    }

    /// A module or module type of this unit.
    fn own_module(&mut self, scopes: &Scopes, binder: Binder) -> Result<At, PathError> {
        let payload = scopes.binders.payload[binder.0 as usize];
        let found = |signature| {
            At::Found(Prototype {
                place: ModulePlace::Own(binder),
                unit: NONE,
                signature,
                around: NONE,
                of: NONE,
            })
        };
        Ok(match scopes.binders.kind[binder.0 as usize] {
            BinderKind::Module if payload == NONE => found(FUNCTOR),
            BinderKind::Module if payload == super::names::RECURSIVE_MODULE => {
                return Err(module_error(PathErrorKind::RecursiveModule));
            }
            BinderKind::Module | BinderKind::ModuleType => found(payload),
            BinderKind::ModuleAlias => match self.written_as(binder.0) {
                NONE => At::Resolved(Resolved(payload)),
                instance => At::Instance(instance),
            },
            BinderKind::ModuleTypeName => {
                let target = Resolved(payload);
                match (self.written_as(binder.0), target.kind()) {
                    (NONE, _) | (_, ResolvedKind::Binder(_)) => At::Resolved(target),
                    (_, ResolvedKind::Unit(_)) => return Err(UNSUPPORTED),
                    (instance, ResolvedKind::Import(row)) => {
                        let At::Declared {
                            unit,
                            row,
                            module_type,
                            ..
                        } = declared(scopes, row, NONE)
                        else {
                            unreachable!("`declared`")
                        };
                        self.waiting.push(Waiting::Row {
                            unit,
                            row,
                            module_type,
                        });
                        At::Instance(instance)
                    }
                }
            }
            _ => return Err(UNSUPPORTED),
        })
    }

    /// Row `row` of `signature.modules` of `unit`, listed by the signature of `within`.
    fn declared_module(
        &mut self,
        scopes: &Scopes,
        unit: u32,
        row: u32,
        within: u32,
        module_type: bool,
    ) -> Result<At, PathError> {
        let pools = &scopes.units[unit as usize].segment.signature;
        let place = ModulePlace::Declared { unit, row, within };
        let declared = pools.modules[row as usize].module_type;
        let signature = match pools.module_types.get(declared as usize) {
            // An abstract module type.
            None => NONE,
            Some(&ModuleTypeRow::Signature(signature)) => signature,
            Some(ModuleTypeRow::Functor { .. }) => FUNCTOR,
            Some(&ModuleTypeRow::Alias { path, .. }) if !module_type => {
                return Ok(At::Path {
                    unit,
                    path,
                    within,
                    module_type: false,
                });
            }
            Some(ModuleTypeRow::Alias { .. }) => return Err(UNSUPPORTED),
            Some(&ModuleTypeRow::Ident(path)) => {
                if !module_type {
                    let step = ModuleStep {
                        unit,
                        item: row,
                        kind: StepKind::New,
                    };
                    let instance = self.instances.enter(within, step);
                    if let Some(read) = self.instances.read_as(instance) {
                        return Ok(At::Found(read));
                    }
                    self.waiting.push(Waiting::TypeOf { instance, place });
                }
                return Ok(At::Path {
                    unit,
                    path,
                    within,
                    module_type: true,
                });
            }
        };
        let mut found = Prototype {
            place,
            unit,
            signature,
            around: within,
            of: NONE,
        };
        // What is in a signature that an instance has is there once an instance: also what
        // a module type of it declares, which names the types around it.
        if within != NONE {
            let step = ModuleStep {
                unit,
                item: row,
                kind: StepKind::Plain,
            };
            found.of = self.instances.enter(within, step);
            self.instances.read(found.of, found);
        }
        Ok(At::Found(found))
    }

    /// The start of a published path, the components after it left waiting: 1 load each.
    fn start_of(
        &mut self,
        scopes: &mut Scopes,
        source: &mut dyn UnitSource,
        unit: u32,
        path: u32,
        within: u32,
        mut module_type: bool,
    ) -> Result<At, PathError> {
        let pools = &scopes.units[unit as usize].segment.signature;
        let mut row = path;
        let ident = loop {
            match pools.paths[row as usize] {
                PathRow::Ident(ident) => break pools.identifiers[ident as usize],
                PathRow::Dot { parent, name, .. } => {
                    self.waiting.push(Waiting::Member {
                        unit,
                        name,
                        module_type,
                    });
                    row = parent;
                    module_type = false;
                }
                PathRow::Apply { .. } => return Err(module_error(PathErrorKind::Application)),
            }
        };
        if ident.scope < FUNCTOR_SCOPE {
            return Ok(At::Declared {
                unit,
                row: pools.ordered_items[ident.scope as usize].declaration,
                within: self.instance_of_item(scopes, within, unit, ident.scope),
                module_type,
            });
        }
        if ident.scope == UNIT_SCOPE {
            return Ok(At::Resolved(Resolved::unit(unit)));
        }
        if ident.scope != NONE {
            return Err(module_error(PathErrorKind::Abstract));
        }
        let name = scopes.segment_name(unit, ident.name);
        let unit = scopes.unit_by_name(name, source);
        let unit = unit.ok_or(module_error(PathErrorKind::MissingAlias))?;
        Ok(At::Resolved(Resolved::unit(unit)))
    }

    /// The instance whose signature lists item `item` of `unit`: `within`, or one around
    /// it; [`NONE`] when the item is there once. That is the module as it is declared:
    /// below `module V = C`, what `V.X.K` names of `X` is `C.X.t` (`prefix_idents`,
    /// compiler/ml/env.ml:1506-1555). 1 step an instance.
    pub(super) fn instance_of_item(
        &self,
        scopes: &Scopes,
        within: u32,
        unit: u32,
        item: u32,
    ) -> u32 {
        let mut at = within;
        while at != NONE {
            #[cfg(test)]
            super::steps::tick();
            let read = self.instances.read_as(at).expect("read before what it has");
            // What is around a signature is of its unit.
            debug_assert_eq!(read.unit, unit, "a path is read in an instance of its unit");
            if read.signature < FUNCTOR {
                let items = scopes.units[unit as usize].segment.signature.signatures
                    [read.signature as usize];
                if (items.start..items.start + items.len).contains(&item) {
                    break;
                }
            }
            at = read.around;
        }
        at
    }

    /// The instance of the path that the alias `binder`, or of the modules in the path that
    /// the name of a module type `binder`, is written with; [`NONE`] without an alias or a
    /// module of a named module type on it. One binary search.
    pub(super) fn written_as(&self, binder: u32) -> u32 {
        let names = &self.alias_names;
        let at = names.binary_search_by_key(&binder, |name| name.0);
        at.map_or(NONE, |at| names[at].1)
    }
}

/// The path that module type `row` of `signature.modules` of `unit` is a name of. O(1).
fn named_type(scopes: &Scopes, unit: u32, row: u32) -> Option<u32> {
    let pools = &scopes.units[unit as usize].segment.signature;
    let module_type = pools.modules[row as usize].module_type;
    match pools.module_types.get(module_type as usize) {
        Some(&ModuleTypeRow::Ident(path)) => Some(path),
        _ => None,
    }
}

/// O(1): where imported member `row`, listed by the signature of `within`, is declared.
fn place(scopes: &Scopes, row: u32, within: u32) -> ModulePlace {
    ModulePlace::Declared {
        unit: scopes.imported_members[row as usize].origin & UNIT_MASK,
        row: scopes.item(row).1.payload,
        within,
    }
}

/// O(1), three loads: imported member `row`, listed by the signature of `within`.
fn declared(scopes: &Scopes, row: u32, within: u32) -> At {
    let member = scopes.imported_members[row as usize];
    let (_, item) = scopes.item(row);
    At::Declared {
        unit: member.origin & UNIT_MASK,
        row: item.payload,
        within,
        module_type: Key(member.key).namespace() == Namespace::ModuleType as u32,
    }
}

/// The error of a shape, but for an abstract module type, which has none.
fn found_or_abstract<T>(shape: Result<T, PathError>) -> Result<(), PathError> {
    match shape {
        Err(error) if error.kind != PathErrorKind::Abstract => Err(error),
        _ => Ok(()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<ModulePlace>(), 16);
        assert_eq!(std::mem::size_of::<Waiting>(), 20);
    }
}
