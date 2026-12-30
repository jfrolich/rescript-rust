//! Lookups by path, the usage and warnings of a lookup, and the reads of
//! other units (R4e, R4f, R4g). The data is `tc::scope::Scopes`; this file
//! adds the operations that the walk calls when it reaches a use.
//!
//! A use is resolved once, when the walk reaches it (CHECKER_REWRITE 2.4,
//! idea 5), in three calls the walk makes in this order:
//!
//! 1. find: [`Scopes::find`], [`Scopes::lookup_path`]
//!    or [`Scopes::next_candidate`]. Nothing is written: a lookup that is
//!    tried and abandoned (disambiguation, a speculative typing) leaves no
//!    mark and no warning.
//! 2. use: [`Scopes::use_found`] for the item that was chosen, and
//!    [`Scopes::use_modules`] for the modules a path went through. This is
//!    where an open becomes used, a shadowing is reported, a deprecation is
//!    reported and a read of another unit is logged.
//! 3. mark: [`Scopes::mark`] for the binder's used bits, by the rules of the
//!    construct (the walk knows whether a use inside a `let rec` counts).
//!
//! The unused warnings are raised by [`Scopes::finish_entry`] at the end of the
//! unit, in the order the declarations were armed.

use super::name_table::Name;
use super::scope::{
    ARMED_IGNORED, ARMED_MATCH, ARMED_OPEN, Binder, BinderKind, DEPRECATED, Found, GroupUse,
    IMPORTED, Key, MEMBER_DEPRECATED, NONE, Namespace, OPEN_OVERRIDE, OPEN_USED, POSITIVE,
    PathStep, Resolved, ResolvedKind, Scopes, ShadowNote, TableId, UNIT_MASK, USED, UnitSource,
    WarningKind,
};
use super::segment::{
    ExportKind, FUNCTOR_SCOPE, ModuleTypeRow, PathRow, SignatureKind, UNIT_SCOPE,
};

/// What a module is, for a path that goes through it: 8 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ModuleShape {
    /// A structure: its member table.
    Structure(TableId),
    /// A module whose type is a named module type (`module M: S`): the
    /// member table of the module type's signature. The members are the
    /// module type's items; giving their types the module's path
    /// (`Mtype.strengthen`) is R6d's. So is a module inside such a module,
    /// also through an alias: what it names around itself is in the module
    /// type, and two modules of that type do not share it. An alias in it
    /// that leads out of the module type is what it leads to.
    Abstract(TableId),
    /// A functor: it has no members (`Functor_comps`,
    /// compiler/ml/env.ml:966).
    Functor,
}

/// Why a path did not resolve: 4 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PathError {
    pub kind: PathErrorKind,
    /// The index of the component of the path the error is about.
    pub component: u16,
}

impl PathError {
    /// O(1): both in one word, the kind in the low 8 bits: what
    /// `ErrorKind::UnboundModule` carries.
    pub fn word(self) -> u32 {
        u32::from(self.component) << 8 | self.kind as u32
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum PathErrorKind {
    /// The last component is not a member of the module before it, or a
    /// one-component path is not bound.
    Unbound,
    /// A module component is not bound: neither in scope nor a unit
    /// (`Unbound_module`, compiler/ml/typetexp.ml:65-85).
    UnboundModule,
    /// A component before the last is a functor.
    Functor,
    /// A module component is an alias of a module that is not there: its
    /// unit has no interface, or no longer has the member
    /// (`Cannot_scrape_alias`, compiler/ml/typetexp.ml:82-83: `scrape_alias`
    /// leaves the alias, compiler/ml/env.ml:1492-1497).
    MissingAlias,
    /// A module component is a module of a recursive group whose module
    /// types are being approximated ([`RECURSIVE_MODULE`]; `Env.Recmodule`,
    /// compiler/ml/env.ml:1120-1123;
    /// `Illegal_reference_to_recursive_module`).
    RecursiveModule,
    /// A component is a module whose members are those of a module type: a
    /// module of a named module type or a functor's parameter for
    /// [`Scopes::lookup_path`], a module type without a signature for every
    /// lookup. The unit is declined by the slice that owns module types
    /// (R6d).
    Abstract,
    /// A published path applies a functor. (R6d)
    Application,
    /// An alias of a dependency with more than 16 components
    /// waiting, or a published row that names no module. The unit is
    /// declined.
    Unsupported,
}

/// The payload of a [`BinderKind::Module`] binder whose module type is not
/// known yet: a module of a recursive group while the module types of the
/// group are approximated (`#recmod#`, compiler/ml/typemod.ml). A path
/// through it is [`PathErrorKind::RecursiveModule`]. [`NONE`] is a functor.
pub const RECURSIVE_MODULE: u32 = NONE - 1;

/// What a published path of a type names: 12 bytes. (R5a-2b)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypeTarget {
    /// A predefined type, by name.
    Predefined(Name),
    /// `type_declarations` row `declaration` of the worker's unit `unit`.
    Declared { unit: u32, declaration: u32 },
}

/// The module a path leads to once every alias is followed (`Env.normalize_path`,
/// compiler/ml/env.ml:991-1019): 12 bytes. Two paths are one module when these are equal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ModulePlace {
    /// A module of this unit that is no alias.
    Own(Binder),
    /// A whole unit.
    Unit(u32),
    /// A `signature.modules` row of `unit` that is no alias.
    Declared { unit: u32, row: u32 },
    /// Nothing, for a module type whose name in this unit goes through a hidden module when
    /// the unit is compared with its interface: a path of `Includes::hidden_paths`.
    Hidden(u32),
}

/// What the name of a module type leads to once every name is followed: two are one module
/// type when their places are equal. 16 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ModuleTypePlace {
    /// Its declaration, never a whole unit.
    pub place: ModulePlace,
    /// Its items: the [`TableId`] for one of this unit, a row of
    /// `SignaturePools::signatures` for one of another; [`NONE`] when it is abstract.
    pub items: u32,
}

/// The answer for a module R4 cannot list, about component 0: the caller
/// that knows the component rewrites it.
const UNSUPPORTED: PathError = module_error(PathErrorKind::Unsupported);

/// The same for any kind. O(1).
const fn module_error(kind: PathErrorKind) -> PathError {
    PathError { kind, component: 0 }
}

/// The answer for a published path whose target is not there.
const MISSING: PathError = module_error(PathErrorKind::MissingAlias);

/// How many components of dependencies' paths [`Scopes::module_shape`]
/// keeps waiting at once: one a `Dot` of an alias or module type name it
/// is inside. A published alias is written as in the source (`module Q =
/// P.A`, one waiting); a module with more is `Unsupported` and the unit is
/// declined.
const PENDING: usize = 16;

/// [`Pending::unit`] bit: the component names a module type.
const PENDING_MODULE_TYPE: u32 = 1 << 31;

/// A component of a dependency's path still to be read: 8 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Pending {
    /// The unit whose string pool holds `name`, with
    /// [`PENDING_MODULE_TYPE`].
    unit: u32,
    /// A string of that unit's segment.
    name: u32,
}

/// Where [`Scopes::module_shape`] is: 12 bytes, its loop variable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum At {
    /// A module of this unit, a unit, or an imported member.
    Resolved(Resolved),
    /// A `signature.modules` row of `unit`: a module, or with
    /// `module_type` a module type, declared in the unit's signature.
    Declaration {
        unit: u32,
        row: u32,
        module_type: bool,
    },
    /// A `signature.paths` row of `unit` naming a module, or with
    /// `module_type` a module type.
    Path {
        unit: u32,
        path: u32,
        module_type: bool,
    },
}

/// Finds a cycle in the aliases [`Scopes::follow`] follows (Brent's
/// algorithm): where the walk is, with the components it still has to read,
/// is compared with one earlier place, the mark, which moves up after 1, 2,
/// 4, ... aliases. What follows depends on nothing else, so the walk ends if
/// and only if no place comes back, and a chain of any length is followed to
/// its end. A cycle of `c` aliases entered after `t` is found within
/// `2 * max(t + 1, c) + c` of them.
///
/// Only a damaged interface has one: a module is declared after the module it
/// names.
struct AliasCycle {
    mark: Option<At>,
    /// The components waiting at the mark.
    pending: [Pending; PENDING],
    depth: usize,
    /// Aliases since the mark, and how many move it.
    since: u32,
    until: u32,
}

impl AliasCycle {
    fn new() -> Self {
        Self {
            mark: None,
            pending: [Pending { unit: 0, name: 0 }; PENDING],
            depth: 0,
            since: 0,
            until: 1,
        }
    }

    /// Whether the walk was at `at` with `pending` before. One comparison of
    /// 12 bytes; the components are read only when the place is the mark's,
    /// and copied when the mark moves.
    fn closes_at(&mut self, at: At, pending: &[Pending]) -> bool {
        if self.mark == Some(at) && self.pending[..self.depth] == *pending {
            return true;
        }
        self.since += 1;
        if self.since == self.until {
            self.mark = Some(at);
            self.pending[..pending.len()].copy_from_slice(pending);
            self.depth = pending.len();
            self.since = 0;
            self.until = self.until.saturating_mul(2);
        }
        false
    }
}

/// One module of a path, below its unit: 12 bytes. (R5a-2b)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ModuleStep {
    /// The unit that declares it, or [`NONE`] for a module of this unit.
    pub unit: u32,
    /// Its `signature.modules` row, or its [`Binder`].
    pub item: u32,
    /// It is an alias of another module.
    pub alias: bool,
}

/// Scratch of [`Scopes::published_type`].
#[derive(Default)]
pub struct PathWalk {
    /// The components after the first, as strings of the segment, last first.
    names: Vec<u32>,
    /// The modules the path went through, but for a whole unit.
    pub steps: Vec<ModuleStep>,
}

/// What a published path names: 20 bytes. (R5a-2b)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PublishedType {
    pub target: TypeTarget,
    /// The signature that declares the type, when the path has a module.
    pub signature: u32,
    /// The path names or goes through an item of the signature `route`, and
    /// `PathWalk::steps` are the modules from there on: read through an
    /// alias of that module, it has the alias's path before it
    /// (`prefix_idents`, compiler/ml/env.ml:1506-1555).
    pub from_route: bool,
}

/// O(1): the error `kind` about component `component` (a path longer
/// than `u16::MAX` reports its last representable component).
fn path_error(kind: PathErrorKind, component: usize) -> PathError {
    PathError {
        kind,
        component: component.min(u16::MAX as usize) as u16,
    }
}

/// `Scopes::unit_read` bit: the unit's interface was loaded for this unit
/// (`find_pers_struct`, compiler/ml/env.ml:646).
pub const READ: u8 = 1;
/// `Scopes::unit_read` bit: the unit was named by an alias and not loaded
/// (`check_pers_struct`, compiler/ml/env.ml:666).
pub const READ_WEAK: u8 = 2;

impl Scopes {
    // ----- R4e: paths -----

    /// What `module` is, following aliases: 1 step per alias, one
    /// [`Scopes::import_table`] when it ends at a dependency's module.
    ///
    /// - A [`Binder`]: `Module` gives `Structure(payload)` or `Functor`
    ///   (payload `NONE`); `FunctorParameter` gives `Abstract(payload)`;
    ///   `ModuleAlias` continues with its payload.
    /// - A unit: `Structure` of its export table 0.
    /// - An imported module item: its `modules` row's module type.
    ///   `Signature(s)` gives `Structure` of table `s`; `Alias` continues
    ///   with the path's module (a `PathRow::Ident` whose `IdentRow::scope`
    ///   is an item index names that item of the same unit directly; a
    ///   persistent identifier names a unit, read with `source`; `Dot`
    ///   searches the parent's table); `Ident` (a named module type)
    ///   resolves the module type the same way and gives `Abstract` of its
    ///   signature; `Functor` gives `Functor`.
    ///
    /// An alias whose target is not there is [`PathErrorKind::MissingAlias`],
    /// and so is one that comes back to itself ([`AliasCycle`]);
    /// a module of a recursive group that has no module type yet
    /// [`PathErrorKind::RecursiveModule`]; the other errors are
    /// [`PathErrorKind`]'s. All have component 0.
    /// `Env.find_module_descr` and `normalize_path`,
    /// compiler/ml/env.ml:732-760, 854-880.
    pub fn module_shape(
        &mut self,
        module: Resolved,
        source: &mut dyn UnitSource,
    ) -> Result<ModuleShape, PathError> {
        let (shape, _) = self.follow(At::Resolved(module), &mut None, source)?;
        Ok(shape)
    }

    /// The module that `module` is, its aliases followed. The errors and the cost of
    /// [`Scopes::module_shape`]; one inside of a module of a named module type is
    /// [`PathErrorKind::Abstract`], since every module of that type shares its row.
    pub fn module_place(
        &mut self,
        module: Resolved,
        source: &mut dyn UnitSource,
    ) -> Result<ModulePlace, PathError> {
        let (_, place) = self.follow(At::Resolved(module), &mut None, source)?;
        place.ok_or(module_error(PathErrorKind::Abstract))
    }

    /// [`Scopes::module_place`] of row `path` of `signature.paths` of `unit`.
    pub fn published_place(
        &mut self,
        unit: u32,
        path: u32,
        source: &mut dyn UnitSource,
    ) -> Result<ModulePlace, PathError> {
        let at = At::Path {
            unit,
            path,
            module_type: false,
        };
        let (_, place) = self.follow(at, &mut None, source)?;
        place.ok_or(module_error(PathErrorKind::Abstract))
    }

    /// Which module type `item` is, its names followed. The errors and the cost of
    /// [`Scopes::module_shape`]; one inside of a module of a named module type, and one of
    /// a functor, is [`PathErrorKind::Unsupported`].
    pub fn module_type_place(
        &mut self,
        item: Resolved,
        source: &mut dyn UnitSource,
    ) -> Result<ModuleTypePlace, PathError> {
        self.followed_type(At::Resolved(item), source)
    }

    /// [`Scopes::module_type_place`] of row `path` of `signature.paths` of `unit`.
    pub fn published_type_place(
        &mut self,
        unit: u32,
        path: u32,
        source: &mut dyn UnitSource,
    ) -> Result<ModuleTypePlace, PathError> {
        let at = At::Path {
            unit,
            path,
            module_type: true,
        };
        self.followed_type(at, source)
    }

    fn followed_type(
        &mut self,
        at: At,
        source: &mut dyn UnitSource,
    ) -> Result<ModuleTypePlace, PathError> {
        let mut found = None;
        let answer = self.follow(at, &mut found, source);
        // An abstract one is found, and has no shape.
        match (found, answer) {
            (Some(found), _) => Ok(found),
            (None, Err(error)) => Err(error),
            (None, Ok(_)) => Err(UNSUPPORTED),
        }
    }

    /// [`Scopes::module_shape`] from any place a path can be at, with its
    /// cost, and which module it is: `None` when the way went through a named module type.
    /// `module_type_found` is set to the module type the way ends in, unless it went through a
    /// module of a named one.
    fn follow(
        &mut self,
        mut at: At,
        module_type_found: &mut Option<ModuleTypePlace>,
        source: &mut dyn UnitSource,
    ) -> Result<(ModuleShape, Option<ModulePlace>), PathError> {
        // The components of the dependencies' paths still to be read, the
        // innermost path's root-most component on top: an alias `A.B.C`
        // pushes `C` then `B` and continues with `A`.
        let mut pending = [Pending { unit: 0, name: 0 }; PENDING];
        let mut depth = 0;
        let mut cycle = AliasCycle::new();
        // A component was read from a [`ModuleShape::Abstract`], and no alias
        // led out of it since.
        let mut inside_abstract = false;
        let mut place = None;
        // The way went on to a named module type: it says what the module has, and not
        // which it is.
        let mut settled = false;
        // It went through a module of a named module type.
        let mut through = false;
        loop {
            let shape = match at {
                At::Resolved(resolved) => match resolved.kind() {
                    ResolvedKind::Binder(binder) => {
                        let payload = self.binders.payload[binder.0 as usize];
                        if !settled {
                            place = Some(ModulePlace::Own(binder));
                        }
                        match self.binders.kind[binder.0 as usize] {
                            // A functor's binder has no table (`Functor_comps`,
                            // compiler/ml/env.ml:966).
                            BinderKind::Module if payload == NONE => ModuleShape::Functor,
                            BinderKind::Module if payload == RECURSIVE_MODULE => {
                                return Err(module_error(PathErrorKind::RecursiveModule));
                            }
                            BinderKind::Module => ModuleShape::Structure(TableId(payload)),
                            BinderKind::FunctorParameter => ModuleShape::Abstract(TableId(payload)),
                            // `module N = M`: the alias is followed when its
                            // members are needed (`normalize_path`,
                            // compiler/ml/env.ml:854-880), one step each.
                            BinderKind::ModuleAlias => {
                                #[cfg(test)]
                                super::steps::tick();
                                // It may have named the unit without a read
                                // ([`Scopes::bind_alias`]).
                                if let ResolvedKind::Unit(unit) = Resolved(payload).kind() {
                                    self.log_unit(unit, READ);
                                }
                                at = At::Resolved(Resolved(payload));
                                continue;
                            }
                            BinderKind::ModuleTypeName => {
                                #[cfg(test)]
                                super::steps::tick();
                                at = At::Resolved(Resolved(payload));
                                continue;
                            }
                            BinderKind::ModuleType => {
                                *module_type_found = Some(ModuleTypePlace {
                                    place: ModulePlace::Own(binder),
                                    items: payload,
                                });
                                if payload == NONE {
                                    return Err(module_error(PathErrorKind::Abstract));
                                }
                                ModuleShape::Abstract(TableId(payload))
                            }
                            _ => return Err(UNSUPPORTED),
                        }
                    }
                    ResolvedKind::Unit(unit) => {
                        if !settled {
                            place = Some(ModulePlace::Unit(unit));
                        }
                        ModuleShape::Structure(self.import_table(unit, 0))
                    }
                    ResolvedKind::Import(row) => {
                        let member = self.imported_members[row as usize];
                        let namespace = Key(member.key).namespace();
                        let module_type = namespace == Namespace::ModuleType as u32;
                        if namespace != Namespace::Module as u32 && !module_type {
                            return Err(UNSUPPORTED);
                        }
                        let unit = member.origin & UNIT_MASK;
                        let item = self.units[unit as usize].segment.items[member.target as usize];
                        at = At::Declaration {
                            unit,
                            row: item.payload,
                            module_type,
                        };
                        continue;
                    }
                },
                At::Declaration {
                    unit,
                    row,
                    module_type,
                } => {
                    if !settled {
                        place = Some(ModulePlace::Declared { unit, row });
                    }
                    let pools = &self.units[unit as usize].segment.signature;
                    let declared = pools.modules[row as usize].module_type;
                    if module_type && depth == 0 && !through {
                        let items = match pools.module_types.get(declared as usize) {
                            None => Some(NONE),
                            Some(&ModuleTypeRow::Signature(signature)) => Some(signature),
                            Some(_) => None,
                        };
                        if let Some(items) = items {
                            *module_type_found = Some(ModuleTypePlace {
                                place: ModulePlace::Declared { unit, row },
                                items,
                            });
                        }
                    }
                    if declared == NONE {
                        // An abstract module type has no members.
                        return Err(module_error(PathErrorKind::Abstract));
                    }
                    match pools.module_types[declared as usize] {
                        ModuleTypeRow::Signature(signature) => {
                            let table = self.import_table(unit, signature);
                            if module_type {
                                ModuleShape::Abstract(table)
                            } else {
                                ModuleShape::Structure(table)
                            }
                        }
                        ModuleTypeRow::Functor { .. } => ModuleShape::Functor,
                        // `module N = P`, or a module (type) whose type is
                        // the named module type `P`: one step, then `P`.
                        ModuleTypeRow::Alias { path, .. } if !module_type => {
                            #[cfg(test)]
                            super::steps::tick();
                            at = At::Path {
                                unit,
                                path,
                                module_type: false,
                            };
                            continue;
                        }
                        ModuleTypeRow::Ident(path) => {
                            #[cfg(test)]
                            super::steps::tick();
                            // A module in it is one row for every module of that type.
                            if !settled && depth > 0 {
                                place = None;
                            }
                            settled = true;
                            at = At::Path {
                                unit,
                                path,
                                module_type: true,
                            };
                            continue;
                        }
                        ModuleTypeRow::Alias { .. } => return Err(UNSUPPORTED),
                    }
                }
                At::Path {
                    unit,
                    path,
                    module_type,
                } => {
                    if cycle.closes_at(at, &pending[..depth]) {
                        return Err(MISSING);
                    }
                    let (root, at_the_top) =
                        self.path_root(unit, path, module_type, &mut pending, &mut depth, source)?;
                    inside_abstract &= !at_the_top;
                    // Such an alias leads to one module for all of the module type. The path of
                    // a module type does not say which module it is.
                    let is_type = |waiting: &Pending| waiting.unit & PENDING_MODULE_TYPE != 0;
                    if settled
                        && place.is_none()
                        && at_the_top
                        && !module_type
                        && !pending[..depth].iter().any(is_type)
                    {
                        (settled, through) = (false, false);
                    }
                    at = root;
                    continue;
                }
            };
            if depth == 0 {
                let shape = match shape {
                    ModuleShape::Structure(table) if inside_abstract => {
                        ModuleShape::Abstract(table)
                    }
                    shape => shape,
                };
                return Ok((shape, place));
            }
            inside_abstract |= matches!(shape, ModuleShape::Abstract(_));
            // The next component of a dependency's path, read from the
            // module just found: one search.
            depth -= 1;
            through |= matches!(shape, ModuleShape::Abstract(_));
            at = self.read_component(shape, pending[depth])?;
        }
    }

    /// The start of path `path` of `unit`'s signature: every `Dot` from
    /// the last component up is pushed on `pending` (1 load each, no
    /// step), then the root identifier is read. An identifier whose
    /// `IdentRow::scope` is an item index names that item of the same
    /// unit: its declaration, no name lookup. A persistent identifier
    /// (scope `NONE`, stamp 0) names a unit: one [`Scopes::segment_name`] and one
    /// [`Scopes::unit_by_name`]; the unit's own name (`UNIT_SCOPE`) is the
    /// unit. `module_type` says that the path's last
    /// component names a module type. A functor application is
    /// [`PathErrorKind::Application`], a functor's parameter
    /// [`PathErrorKind::Abstract`], an unknown unit
    /// [`PathErrorKind::MissingAlias`]; a kind that does not
    /// match and more than [`PENDING`] components waiting are
    /// [`PathErrorKind::Unsupported`]. Also whether the root is a unit or an
    /// item of the unit's own signature, which no module type has inside.
    fn path_root(
        &mut self,
        unit: u32,
        path: u32,
        mut module_type: bool,
        pending: &mut [Pending; PENDING],
        depth: &mut usize,
        source: &mut dyn UnitSource,
    ) -> Result<(At, bool), PathError> {
        let pools = &self.units[unit as usize].segment.signature;
        let mut row = path;
        let ident = loop {
            match pools.paths[row as usize] {
                PathRow::Ident(ident) => break pools.identifiers[ident as usize],
                PathRow::Dot { parent, name, .. } => {
                    if *depth == PENDING {
                        return Err(UNSUPPORTED);
                    }
                    pending[*depth] = Pending {
                        unit: unit | if module_type { PENDING_MODULE_TYPE } else { 0 },
                        name,
                    };
                    *depth += 1;
                    row = parent;
                    module_type = false;
                }
                PathRow::Apply { .. } => return Err(module_error(PathErrorKind::Application)),
            }
        };
        if ident.scope < FUNCTOR_SCOPE {
            let item = pools.ordered_items[ident.scope as usize];
            let kind = if module_type {
                SignatureKind::ModuleType
            } else {
                SignatureKind::Module
            };
            if item.kind != kind {
                return Err(UNSUPPORTED);
            }
            let at = At::Declaration {
                unit,
                row: item.declaration,
                module_type,
            };
            let at_the_top = pools
                .signatures
                .first()
                .is_some_and(|top| (top.start..top.start + top.len).contains(&ident.scope));
            return Ok((at, at_the_top));
        }
        if ident.scope == UNIT_SCOPE && !module_type {
            return Ok((At::Resolved(Resolved::unit(unit)), true));
        }
        if ident.scope < UNIT_SCOPE {
            return Err(module_error(PathErrorKind::Abstract));
        }
        if ident.scope != NONE || ident.stamp != 0 || module_type {
            return Err(UNSUPPORTED);
        }
        let name = self.segment_name(unit, ident.name);
        match self.unit_by_name(name, source) {
            Some(unit) => Ok((At::Resolved(Resolved::unit(unit)), true)),
            None => Err(MISSING),
        }
    }

    /// One [`Scopes::search`] and one [`Scopes::segment_name`]:
    /// the member `component` names in the module whose shape
    /// is `shape`. A functor, or a name the table does not have, is
    /// [`PathErrorKind::MissingAlias`]: a published path names a member of
    /// the interface its unit was compiled against, and that interface has
    /// changed since (`scrape_alias`'s `Not_found`,
    /// compiler/ml/env.ml:1492-1497).
    fn read_component(&mut self, shape: ModuleShape, component: Pending) -> Result<At, PathError> {
        let table = match shape {
            ModuleShape::Structure(table) | ModuleShape::Abstract(table) => table,
            ModuleShape::Functor => return Err(MISSING),
        };
        let module_type = component.unit & PENDING_MODULE_TYPE != 0;
        let unit = component.unit & !PENDING_MODULE_TYPE;
        let name = self.segment_name(unit, component.name);
        let ns = if module_type {
            Namespace::ModuleType
        } else {
            Namespace::Module
        };
        let row = self.search(table, Key::new(name, ns)).ok_or(MISSING)?;
        let item = self.resolved(table, row);
        if !module_type {
            return Ok(At::Resolved(item));
        }
        // A module type is read in its own unit's segment.
        let ResolvedKind::Import(row) = item.kind() else {
            return Err(UNSUPPORTED);
        };
        let member = self.imported_members[row as usize];
        let unit = member.origin & UNIT_MASK;
        Ok(At::Declaration {
            unit,
            row: self.units[unit as usize].segment.items[member.target as usize].payload,
            module_type: true,
        })
    }

    /// Resolve a path of one or more names whose last component is in
    /// namespace `ns` (`Env.lookup` and `lookup_module`,
    /// compiler/ml/env.ml:952-1026). No usage is marked and no warning is
    /// raised; the one log written is the unit read of
    /// [`Scopes::unit_by_name`] (from R4g on), because loading an interface
    /// is a read whether or not the lookup is used.
    ///
    /// One component: [`Scopes::find`]; for `Namespace::Module`, a name with
    /// no binding is a unit ([`Scopes::unit_by_name`]). More: the first
    /// component is a module found the same way; each further component is
    /// one [`Scopes::module_shape`] of the module so far and one
    /// [`Scopes::search`] in its table. `modules` receives the module of
    /// every component before the last, in order (cleared first; no
    /// allocation when it has capacity), for [`Scopes::use_modules`]. Only the
    /// first component has the layer it was found through: the open is used with that
    /// name, and hides nothing of a name further on.
    ///
    /// A path that goes through a module of a named module type or a functor's parameter
    /// ([`ModuleShape::Abstract`]) is [`PathErrorKind::Abstract`] at the first such
    /// component when the item exists, because the row found is the module type's item,
    /// which every module of that type shares (`module M: S` and `module N: S` have two
    /// types `t`, and two modules `I`). The other errors come first, as in OCaml. What the
    /// path names is the module type's too: [`Scopes::module_shape`] says it of a module.
    ///
    /// Cost: 1 step a component, plus the searches and the alias steps.
    pub fn lookup_path(
        &mut self,
        ns: Namespace,
        path: &[Name],
        modules: &mut Vec<Found>,
        source: &mut dyn UnitSource,
    ) -> Result<Found, PathError> {
        match self.walk_path(ns, path, modules, source)? {
            (found, NONE) => Ok(found),
            (_, component) => Err(path_error(PathErrorKind::Abstract, component as usize)),
        }
    }

    /// The walk of [`Scopes::lookup_path`], with its cost: the item, and the
    /// first component whose module is a [`ModuleShape::Abstract`], or
    /// [`NONE`].
    fn walk_path(
        &mut self,
        ns: Namespace,
        path: &[Name],
        modules: &mut Vec<Found>,
        source: &mut dyn UnitSource,
    ) -> Result<(Found, u32), PathError> {
        modules.clear();
        let (&first, rest) = path.split_first().expect("a path has a component");
        #[cfg(test)]
        super::steps::tick();
        // The first component is a name in scope; a module name with no
        // binding is a unit (`lookup_module`, compiler/ml/env.ml:985-1000).
        let first_ns = if rest.is_empty() {
            ns
        } else {
            Namespace::Module
        };
        let mut current = match self.find(Key::new(first, first_ns)) {
            Some(found) => found,
            None if first_ns == Namespace::Module => match self.unit_by_name(first, source) {
                Some(unit) => Found {
                    item: Resolved::unit(unit),
                    layer: NONE,
                },
                None => return Err(path_error(PathErrorKind::UnboundModule, 0)),
            },
            None => return Err(path_error(PathErrorKind::Unbound, 0)),
        };
        let mut first_abstract = NONE;
        for (index, &name) in rest.iter().enumerate() {
            #[cfg(test)]
            super::steps::tick();
            modules.push(current);
            // `index` is the component of the module the name is read from.
            let table = match self.module_shape(current.item, source) {
                Ok(ModuleShape::Structure(table)) => table,
                Ok(ModuleShape::Abstract(table)) => {
                    if first_abstract == NONE {
                        first_abstract = index as u32;
                    }
                    table
                }
                Ok(ModuleShape::Functor) => {
                    return Err(path_error(PathErrorKind::Functor, index));
                }
                Err(error) => return Err(path_error(error.kind, index)),
            };
            let key_ns = if index + 1 == rest.len() {
                ns
            } else {
                Namespace::Module
            };
            current = match self.search(table, Key::new(name, key_ns)) {
                Some(row) => Found {
                    item: self.resolved(table, row),
                    layer: NONE,
                },
                None if key_ns == Namespace::Module => {
                    return Err(path_error(PathErrorKind::UnboundModule, index + 1));
                }
                None => return Err(path_error(PathErrorKind::Unbound, index + 1)),
            };
        }
        Ok((current, first_abstract))
    }

    /// What `paths` row `path` of `unit`'s segment names as a type: the
    /// type a constructor node of a published template is of, the modules
    /// the path goes through left in `walk.steps`. An identifier bound by a
    /// type item of the unit is that item's declaration, one without a
    /// binder a predefined type; a longer path starts at an item of the
    /// unit, the unit itself or another unit, and each component is read in
    /// the table of the module before it, aliases followed. The units read
    /// on the way are logged. `route` is the signature of the declaration
    /// whose manifest has the path, or [`NONE`] when nobody asks
    /// ([`PublishedType::from_route`]). [`PathErrorKind::Abstract`] and
    /// [`PathErrorKind::Application`] as in [`Scopes::lookup_path`]; a member
    /// that is not there is [`PathErrorKind::MissingAlias`].
    ///
    /// Cost: 1 step, and a component 1 step, one [`Scopes::module_shape`],
    /// one search and one [`Scopes::segment_name`]. Never called by an expansion. (R5a-2b)
    pub fn published_type(
        &mut self,
        unit: u32,
        path: u32,
        route: u32,
        walk: &mut PathWalk,
        source: &mut dyn UnitSource,
    ) -> Result<PublishedType, PathError> {
        #[cfg(test)]
        super::steps::tick();
        walk.names.clear();
        walk.steps.clear();
        let pools = &self.units[unit as usize].segment.signature;
        let mut row = path;
        let ident = loop {
            match pools.paths[row as usize] {
                PathRow::Ident(ident) => break pools.identifiers[ident as usize],
                PathRow::Dot { parent, name, .. } => {
                    walk.names.push(name);
                    row = parent;
                }
                PathRow::Apply { .. } => return Err(module_error(PathErrorKind::Application)),
            }
        };
        let item = pools.ordered_items.get(ident.scope as usize).copied();
        let from_route = route != NONE && item.is_some() && {
            let range = pools.signatures[route as usize];
            (range.start..range.start + range.len).contains(&ident.scope)
        };
        let mut found = PublishedType {
            target: TypeTarget::Predefined(Name(NONE)),
            signature: NONE,
            from_route,
        };
        if walk.names.is_empty() {
            found.target = match item {
                Some(item) if item.kind == SignatureKind::Type => TypeTarget::Declared {
                    unit,
                    declaration: item.declaration,
                },
                None if ident.scope == NONE => {
                    TypeTarget::Predefined(self.segment_name(unit, ident.name))
                }
                _ => return Err(UNSUPPORTED),
            };
            return Ok(found);
        }
        let mut at = match item {
            Some(item) if item.kind == SignatureKind::Module => {
                walk.steps.push(self.declared_step(unit, item.declaration));
                At::Declaration {
                    unit,
                    row: item.declaration,
                    module_type: false,
                }
            }
            Some(_) => return Err(UNSUPPORTED),
            // The unit itself, another unit, or a functor's parameter.
            None => {
                self.path_root(
                    unit,
                    row,
                    false,
                    &mut [Pending { unit: 0, name: 0 }; PENDING],
                    &mut 0,
                    source,
                )?
                .0
            }
        };
        while let Some(name) = walk.names.pop() {
            #[cfg(test)]
            super::steps::tick();
            let table = match self.follow(at, &mut None, source)?.0 {
                ModuleShape::Structure(table) => table,
                ModuleShape::Abstract(_) => return Err(module_error(PathErrorKind::Abstract)),
                ModuleShape::Functor => return Err(MISSING),
            };
            // The unit's own name is before the paths of its items: the walk
            // is then at the signature `route` when it reads from its table.
            // No alias leads back to it: a manifest in a signature can name
            // an alias of that signature only in a recursive group, where an
            // alias to a member is refused (`Recmodule`,
            // compiler/ml/env.ml:1123, typetexp.ml:71, 95).
            if self.signature_of(table) == route
                && route != NONE
                && self.imported_tables[(table.0 & !IMPORTED) as usize].unit == unit
            {
                found.from_route = true;
                walk.steps.clear();
            }
            let last = walk.names.is_empty();
            let ns = if last {
                Namespace::Type
            } else {
                Namespace::Module
            };
            let name = self.segment_name(unit, name);
            let row = self.search(table, Key::new(name, ns)).ok_or(MISSING)?;
            let item = self.resolved(table, row);
            let ResolvedKind::Import(row) = item.kind() else {
                return Err(UNSUPPORTED);
            };
            if last {
                found.target = self.imported_type(row);
                found.signature = self.signature_of(table);
            } else {
                let step = self.module_step(item);
                walk.steps.extend(step);
                at = At::Resolved(item);
            }
        }
        Ok(found)
    }

    /// O(1): the signature an imported table lists, [`NONE`] for a table of
    /// this unit. (R5a-2b)
    pub fn signature_of(&self, table: TableId) -> u32 {
        if table.0 & IMPORTED != 0 {
            self.imported_signatures[(table.0 & !IMPORTED) as usize]
        } else {
            NONE
        }
    }

    /// O(1): the unit that declares the members of a table, [`NONE`] for this one.
    pub fn unit_of(&self, table: TableId) -> u32 {
        if table.0 & IMPORTED != 0 {
            self.imported_tables[(table.0 & !IMPORTED) as usize].unit
        } else {
            NONE
        }
    }

    /// O(1): what the spelling of a path keeps of one module on it, `None`
    /// for a whole unit. (R5a-2b)
    pub fn module_step(&self, module: Resolved) -> Option<ModuleStep> {
        match module.kind() {
            ResolvedKind::Unit(_) => None,
            ResolvedKind::Import(row) => {
                let (_, item) = self.item(row);
                let unit = self.imported_members[row as usize].origin & UNIT_MASK;
                Some(self.declared_step(unit, item.payload))
            }
            ResolvedKind::Binder(binder) => Some(ModuleStep {
                unit: NONE,
                item: binder.0,
                alias: self.binders.kind[binder.0 as usize] == BinderKind::ModuleAlias,
            }),
        }
    }

    /// O(1): [`Scopes::module_step`] of `modules` row `row` of `unit`.
    fn declared_step(&self, unit: u32, row: u32) -> ModuleStep {
        let pools = &self.units[unit as usize].segment.signature;
        let module_type = pools.modules[row as usize].module_type;
        ModuleStep {
            unit,
            item: row,
            alias: module_type != NONE
                && matches!(
                    pools.module_types[module_type as usize],
                    ModuleTypeRow::Alias { .. }
                ),
        }
    }

    /// O(1), three loads: the declaration an imported member of the type
    /// namespace names. (R5a-2b)
    pub fn imported_type(&self, row: u32) -> TypeTarget {
        let (_, item) = self.item(row);
        debug_assert_eq!(item.kind, ExportKind::Type);
        TypeTarget::Declared {
            unit: self.imported_members[row as usize].origin & UNIT_MASK,
            declaration: item.payload,
        }
    }

    /// O(1), three loads: the unit of an imported member of the value namespace
    /// and its row there, `SignaturePools::values`. (R5b-1)
    pub fn imported_value(&self, row: u32) -> (u32, u32) {
        let (_, item) = self.item(row);
        debug_assert_eq!(item.kind, ExportKind::Value);
        let unit = self.imported_members[row as usize].origin & UNIT_MASK;
        (unit, item.payload)
    }

    // ----- R4f: usage and the warnings of a lookup -----

    /// O(1): ask for the unused warning of a binder at the end of the unit
    /// (`Env.check_usage`, compiler/ml/env.ml:1562-1576, registers its
    /// delayed check when the declaration enters the environment). The
    /// order of the calls is the order of the warnings.
    pub fn arm(&mut self, binder: Binder) {
        self.warning_sets.arm(self.armed.len() as u32);
        self.armed.push(binder.0);
    }

    /// O(1): the same for an open (`Unused_open`,
    /// compiler/ml/env.ml:1890-1894).
    pub fn arm_open(&mut self, open: u32) {
        // `open!` has no slot (compiler/ml/env.ml:1884, CHECKER_REWRITE 9.7
        // decision 7).
        debug_assert_eq!(self.opens[open as usize].flags & OPEN_OVERRIDE, 0);
        self.warning_sets.arm(self.armed.len() as u32);
        self.armed.push(open | ARMED_OPEN);
    }

    /// O(1): the same for a match, row `row` of `WalkState::delayed`. (R5b)
    pub fn arm_match(&mut self, row: u32) {
        self.warning_sets.arm(self.armed.len() as u32);
        self.armed.push(row | ARMED_MATCH);
    }

    /// O(1): the same for an argument of `ignore`, row `row` of
    /// `WalkState::ignored`.
    pub fn arm_ignored(&mut self, row: u32) {
        self.warning_sets.arm(self.armed.len() as u32);
        self.armed.push(row | ARMED_IGNORED);
    }

    /// O(1): the length of `armed`, for [`Scopes::disarm`].
    pub fn armed_mark(&self) -> u32 {
        self.armed.len() as u32
    }

    /// O(1): forget what was armed since `mark` (a speculative typing that
    /// was undone drops its delayed checks).
    pub fn disarm(&mut self, mark: u32) {
        self.armed.truncate(mark as usize);
        self.warning_sets.disarm(mark);
    }

    /// 1 step, one load and one store: set used bits of a binder
    /// (`mark_value_used`, `mark_type_used`, `mark_constructor_used`,
    /// compiler/ml/env.ml:1080-1093). `bits` is `USED` or a constructor's
    /// usage.
    pub fn mark(&mut self, binder: Binder, bits: u8) {
        #[cfg(test)]
        super::steps::tick();
        self.binders.used[binder.0 as usize] |= bits;
    }

    /// The use of a type of this unit (`Env.mark_type_used`,
    /// compiler/ml/env.ml:1222-1225, with the callbacks
    /// `transl_type_decl` puts around it for a recursive group,
    /// compiler/ml/typedecl.ml:1528-1548). Every use of a binder of kind
    /// [`BinderKind::Type`] goes through here; [`Scopes::mark`] is for the
    /// others.
    ///
    /// While a declaration of a recursive group is translated
    /// ([`Scopes::declare`]), a use of a type of the SAME group is not a
    /// use: it is recorded for the declaration (`slot := (name, td) ::
    /// !slot`) and counts when that declaration is used. Any other use sets
    /// `USED` and then marks what was recorded for the type, and what was
    /// recorded for those (`List.iter mark_type_used (get_ref slot);
    /// old_callback ()`). So a group that only names itself is unused, and
    /// a declaration used from outside makes used what it names.
    ///
    /// Cost: 1 step, and for the first use of a type of a recursive group 1
    /// step a use recorded for the types it reaches; each record is walked
    /// once in a unit. (R5a-3)
    pub fn mark_type(&mut self, binder: Binder) {
        #[cfg(test)]
        super::steps::tick();
        // `NONE` is above every binder.
        if binder.0 >= self.group {
            self.use_when_used(self.declaring, binder);
            return;
        }
        self.mark_uses(binder);
    }

    /// A use of a value of this unit (`Env.mark_value_used`,
    /// compiler/ml/env.ml:1080-1082, with the callback a `let rec` puts around it,
    /// compiler/ml/typecore.ml:5044-5055): the first one makes used what the
    /// bodies of its group recorded for it. The cost of [`Scopes::mark_type`].
    /// (R5b-1)
    pub fn mark_used(&mut self, binder: Binder) {
        #[cfg(test)]
        super::steps::tick();
        self.mark_uses(binder);
    }

    /// Amortized O(1), no step: `binder` is used when `owner` is.
    pub fn use_when_used(&mut self, owner: u32, binder: Binder) {
        let at = owner as usize;
        if at >= self.uses_of.len() {
            self.uses_of.resize(at + 1, NONE);
        }
        let next = std::mem::replace(&mut self.uses_of[at], self.group_uses.len() as u32);
        self.group_uses.push(GroupUse {
            used: binder.0,
            next,
        });
    }

    /// Set `USED` of `binder`, and of what was recorded for it, and for those. 1
    /// step a record, each walked once in a unit.
    fn mark_uses(&mut self, binder: Binder) {
        let mut binder = binder.0;
        loop {
            let used = &mut self.binders.used[binder as usize];
            if *used & USED == 0 {
                *used |= USED;
                let mut row = self.uses_of.get(binder as usize).copied().unwrap_or(NONE);
                while row != NONE {
                    #[cfg(test)]
                    super::steps::tick();
                    let GroupUse { used, next } = self.group_uses[row as usize];
                    self.marking.push(used);
                    row = next;
                }
            }
            match self.marking.pop() {
                Some(next) => binder = next,
                None => return,
            }
        }
    }

    /// O(1), no step: `current_slot := Some slot` of the recursive group
    /// whose first binder is `group`, for the declaration with binder
    /// `binder` (compiler/ml/typedecl.ml:1551). (R5a-3)
    pub fn declare(&mut self, group: Binder, binder: Binder) {
        self.group = group.0;
        self.declaring = binder.0;
    }

    /// O(1), no step: `current_slot := None` (compiler/ml/typedecl.ml:
    /// 1575). (R5a-3)
    pub fn declared(&mut self) {
        self.group = NONE;
        self.declaring = NONE;
    }

    /// The walk chose `found` for a use of `key` at `loc`
    /// (`IdTbl.find_name ~mark:true`, compiler/ml/env.ml:279-288, and the
    /// `using` callback of `open_signature`, env.ml:1895-1908).
    ///
    /// - Found through a layer: set `OPEN_USED` on its open. Unless the
    ///   open is `OPEN_OVERRIDE`, and when [`Scopes::find_below`] finds
    ///   something the layer hides, and the open has no [`ShadowNote`] for
    ///   `key` yet: for a value, type, module or module type, add the note
    ///   and push `OpenShadows` at the open's location. For a constructor
    ///   or a label nothing is reported here: the open shadows only when
    ///   the two result types are different type constructors after head
    ///   expansion (`check_shadowing` and `same_constr`,
    ///   compiler/ml/env.ml:415-420), which names cannot see. The hidden
    ///   item is returned; the walk compares the two result types and calls
    ///   [`Scopes::shadows`] when they differ. No note is written until
    ///   then, so a later use asks again, as OCaml does. The note list of
    ///   the open is scanned: O(names this open was reported to shadow), as
    ///   OCaml's `List.mem`.
    /// - A deprecated item (`DEPRECATED` of a binder, `MEMBER_DEPRECATED`
    ///   of an imported member): push `Deprecated` at `loc`
    ///   (compiler/ml/typetexp.ml:98-123).
    /// - From R4g on: an imported member is logged in `read_items`.
    ///
    /// It does not set a binder's used bits: that is [`Scopes::mark`], by
    /// the walk's rules. 1 step, one more for an imported member (the
    /// [`Scopes::read_item`] it logs), plus `find_below` when the item came
    /// through a layer that can report shadowing.
    ///
    /// Returns `Some(hidden)` only for a constructor or label found through
    /// an open that can still report shadowing of `key` and hides `hidden`;
    /// `None` in every other case.
    pub fn use_found(&mut self, found: Found, key: Key, loc: u32) -> Option<Found> {
        self.use_path(&[], found, key, loc)
    }

    /// [`Scopes::use_found`] of what a path names; `modules` are those it went
    /// through, which [`Scopes::use_modules`] has used.
    pub fn use_path(
        &mut self,
        modules: &[Found],
        found: Found,
        key: Key,
        loc: u32,
    ) -> Option<Found> {
        #[cfg(test)]
        super::steps::tick();
        // The open's slot runs inside the lookup (compiler/ml/env.ml:
        // 279-288), the deprecation check after it (typetexp.ml:98-123).
        let hidden = match found.layer {
            NONE => None,
            layer => self.use_open(layer, key),
        };
        if self.is_deprecated(found.item) {
            let path = self.path_row(modules, found);
            self.warn(WarningKind::Deprecated, loc, found.item.0, path);
        }
        if let ResolvedKind::Import(row) = found.item.kind() {
            self.read_item(row);
        }
        hidden
    }

    /// O(1), no step: whether a use of `item` is reported as deprecated:
    /// a binder with `DEPRECATED`, an imported member with
    /// `MEMBER_DEPRECATED` (both set by the first attribute named
    /// `deprecated`, CHECKER_REWRITE 9.7 decision 9), a unit whose
    /// interface carries `@@deprecated` (`ps_comps.deprecated`,
    /// compiler/ml/env.ml:1003, kept as `UnitRow::deprecated`). The text
    /// is read from that attribute by the reporter.
    fn is_deprecated(&self, item: Resolved) -> bool {
        match item.kind() {
            ResolvedKind::Binder(binder) => {
                let at = binder.0 as usize;
                // A `let` is deprecated from outside its structure only
                // (compiler/ml/typemod.ml:1441-1456). While its scope is not
                // left it is the head of its name; read from a table it is not.
                self.binders.used[at] & DEPRECATED != 0
                    && !(self.binders.kind[at] == BinderKind::Let
                        && self.heads[self.binders.key[at] as usize] == binder.0)
            }
            ResolvedKind::Import(row) => {
                self.imported_members[row as usize].origin & MEMBER_DEPRECATED != 0
            }
            ResolvedKind::Unit(unit) => self.units[unit as usize]
                .segment
                .signature
                .unit
                .is_some_and(|row| row.deprecated != NONE),
        }
    }

    /// The row of `Scopes::paths` of what was found through `modules`, as OCaml
    /// names it (`Path.name`): the path of the open it starts in, then the name
    /// of each. An alias keeps its own name. 1 step a component.
    pub fn path_row(&mut self, modules: &[Found], found: Found) -> u32 {
        let start = self.path_start(*modules.first().unwrap_or(&found));
        let path = self.path_from(start, modules);
        self.path_from(path, &[found])
    }

    /// The row a path that starts with `first` starts at. O(1).
    fn path_start(&self, first: Found) -> u32 {
        match first.layer {
            NONE => NONE,
            layer => self.opens[layer as usize].path,
        }
    }

    /// The row of `path` and the names of `steps`. 1 step a name.
    fn path_from(&mut self, mut path: u32, steps: &[Found]) -> u32 {
        for step in steps {
            #[cfg(test)]
            super::steps::tick();
            let name = match step.item.kind() {
                ResolvedKind::Binder(binder) => Key(self.binders.key[binder.0 as usize]).name(),
                ResolvedKind::Import(row) => Key(self.imported_members[row as usize].key).name(),
                ResolvedKind::Unit(unit) => self.units[unit as usize].name,
            };
            self.paths.push(PathStep { parent: path, name });
            let row = self.paths.len() as u32 - 1;
            if path == NONE
                && let ResolvedKind::Binder(binder) = step.item.kind()
            {
                self.own_roots.push((row, binder));
            }
            path = row;
        }
        path
    }

    /// A use of `key` went through open `layer`: set `OPEN_USED`, and
    /// unless the open is `OPEN_OVERRIDE` or already has a note for `key`,
    /// one [`Scopes::find_below`]. O(names this open was reported to
    /// shadow) for the scan of its notes, plus that `find_below`; no step
    /// of its own, no allocation. The `slot` of `open_signature`
    /// (compiler/ml/env.ml:1895-1908) with `check_shadowing`
    /// (env.ml:415-427): a value, type, module or module type that hides
    /// something is noted and reported here; a constructor or label returns
    /// what it hides and is reported by [`Scopes::shadows`] on the walk's
    /// verdict.
    fn use_open(&mut self, layer: u32, key: Key) -> Option<Found> {
        let open = &mut self.opens[layer as usize];
        open.flags |= OPEN_USED;
        if open.flags & OPEN_OVERRIDE != 0 || self.noted(layer, key) {
            return None;
        }
        let hidden = self.find_below(key, layer)?;
        let ns = key.namespace();
        if ns == Namespace::Constructor as u32 || ns == Namespace::Label as u32 {
            return Some(hidden);
        }
        self.shadows(layer, key);
        None
    }

    /// O(names open `layer` was reported to shadow), no step, no
    /// allocation: whether the open has a [`ShadowNote`] for `key`
    /// (`List.mem (kind, s) !shadowed`, compiler/ml/env.ml:1897). The kind
    /// of OCaml's pair is the key's namespace.
    fn noted(&self, layer: u32, key: Key) -> bool {
        let mut note = self.opens[layer as usize].shadowed;
        while note != NONE {
            let row = self.notes[note as usize];
            if row.key == key.0 {
                return true;
            }
            note = row.next;
        }
        false
    }

    /// O(1), no step: the walk found that the constructor or label `key`
    /// used through open `layer` has another result type than the one it
    /// hides. Adds the open's [`ShadowNote`] for `key` and pushes
    /// `OpenShadows` at the open's location (`Open_shadow_label_constructor`,
    /// compiler/ml/env.ml:1897-1906). Called only with a `layer` and `key`
    /// for which [`Scopes::use_found`] just returned `Some`: the note list
    /// is not scanned again.
    pub fn shadows(&mut self, layer: u32, key: Key) {
        let open = &mut self.opens[layer as usize];
        let note = self.notes.len() as u32;
        self.notes.push(ShadowNote {
            key: key.0,
            next: open.shadowed,
        });
        open.shadowed = note;
        let loc = open.loc;
        self.warn(WarningKind::OpenShadows, loc, key.0, layer);
    }

    /// The modules a path went through are used at `loc`
    /// (`lookup_module_descr`: `mark_module_used` and `report_deprecated`
    /// for every prefix, compiler/ml/env.ml:968-972): for each, in order,
    /// `USED` on a binder, `OPEN_USED` and the shadowing check for the
    /// first one's layer, `Deprecated` for a deprecated module. 1 step a
    /// module, and 1 to spell it when it or a later one is deprecated; a module found through an open also costs that open's
    /// shadowing check, as in [`Scopes::use_found`] (a scan of the open's
    /// notes and one [`Scopes::find_below`]). `names` are the path's
    /// components, parallel to `modules`.
    pub fn use_modules(&mut self, modules: &[Found], names: &[Name], loc: u32) {
        debug_assert_eq!(modules.len(), names.len());
        // The path up to the last module reported.
        let mut path = modules
            .first()
            .map_or(NONE, |&first| self.path_start(first));
        let mut spelled = 0;
        for (at, (&module, &name)) in modules.iter().zip(names).enumerate() {
            #[cfg(test)]
            super::steps::tick();
            // `find_name ~mark:true` runs the open's slot, then
            // `mark_module_used`, then `report_deprecated`
            // (compiler/ml/env.ml:968-972). A module hides only modules:
            // `use_open` reports it itself and returns `None`.
            if module.layer != NONE {
                self.use_open(module.layer, Key::new(name, Namespace::Module));
            }
            if let ResolvedKind::Binder(binder) = module.item.kind() {
                self.binders.used[binder.0 as usize] |= USED;
            }
            if self.is_deprecated(module.item) {
                path = self.path_from(path, &modules[spelled..=at]);
                spelled = at + 1;
                self.warn(WarningKind::Deprecated, loc, module.item.0, path);
            }
        }
    }

    /// The end of the unit for one armed entry that is a binder or an open; the walk
    /// checks a match ([`ARMED_MATCH`]) and an argument of `ignore`
    /// ([`ARMED_IGNORED`]) itself. 1 step.
    pub fn finish_entry(&mut self, entry: u32) {
        #[cfg(test)]
        super::steps::tick();
        if entry & ARMED_OPEN != 0 {
            let index = entry & !ARMED_OPEN;
            let open = self.opens[index as usize];
            if open.flags & OPEN_USED == 0 {
                self.warn(WarningKind::UnusedOpen, open.loc, index, 0);
            }
            return;
        }
        debug_assert_eq!(entry & (ARMED_MATCH | ARMED_IGNORED), 0, "the walk's own");
        // Only what builds a constructor or an exception uses it (`cu_positive`,
        // compiler/ml/env.ml:1826, 1866); a pattern and a private type change the text. Every other
        // binder has only `USED`.
        let used = self.binders.used[entry as usize];
        if used & (USED | POSITIVE) == 0 && !self.unused_by_name(entry) {
            let loc = self.binders.loc[entry as usize];
            self.warn(WarningKind::Unused, loc, entry, 0);
        }
    }

    /// O(1): a variable whose name starts with `_` or `#` may be unused
    /// (compiler/ml/env.ml:1782, typecore.ml:5045), the index of a loop too.
    fn unused_by_name(&self, binder: u32) -> bool {
        let at = binder as usize;
        matches!(
            self.binders.kind[at],
            BinderKind::Let | BinderKind::Variable | BinderKind::Alias | BinderKind::Index
        ) && matches!(
            self.names
                .text(Key(self.binders.key[at]).name())
                .as_bytes()
                .first(),
            None | Some(b'_' | b'#')
        )
    }

    // ----- R4g: reads of other units -----

    /// 1 step: this unit read `unit`'s interface (`READ`) or named it
    /// without loading (`READ_WEAK`). The first read of a unit appends it
    /// to `read_units`; later ones are one load and one compare. R4g calls
    /// it from [`Scopes::unit_by_name`] on every answer that is a unit,
    /// also when the worker knew the unit from an earlier compilation.
    pub fn read_unit(&mut self, unit: u32, bits: u8) {
        #[cfg(test)]
        super::steps::tick();
        self.log_unit(unit, bits);
    }

    /// 1 step: this unit used the imported member `row`. The first use
    /// appends it to `read_items` and reads its unit; later ones are one
    /// load and one bit test.
    pub fn read_item(&mut self, row: u32) {
        #[cfg(test)]
        super::steps::tick();
        self.log_item(row);
    }

    /// Amortized O(1), no step, no allocation but the growth of
    /// `unit_read` to `units.len()` and of `read_units`: add `bits` to
    /// `unit`'s read bits, appending the unit to `read_units` when it had
    /// none. Every unit with bits is in `read_units`, which is what lets
    /// [`Scopes::reset`] clear the bits through the list.
    fn log_unit(&mut self, unit: u32, bits: u8) {
        debug_assert!(bits != 0, "a read has a bit");
        if unit as usize >= self.unit_read.len() {
            self.unit_read.resize(self.units.len(), 0);
        }
        let old = self.unit_read[unit as usize];
        if old == 0 {
            self.read_units.push(unit);
        }
        self.unit_read[unit as usize] = old | bits;
    }

    /// Amortized O(1), no step, no allocation but the growth of
    /// `item_read` to one bit per row of `imported_members` and of the two
    /// logs: on the first use of `row` by this unit, set its bit, append it
    /// to `read_items` and log a `READ` of its unit with
    /// [`Scopes::log_unit`]; later uses are one load and one bit test.
    fn log_item(&mut self, row: u32) {
        let (word, bit) = (row as usize / 64, 1u64 << (row % 64));
        if word >= self.item_read.len() {
            self.item_read
                .resize(self.imported_members.len().div_ceil(64), 0);
        }
        if self.item_read[word] & bit != 0 {
            return;
        }
        self.item_read[word] |= bit;
        self.read_items.push(row);
        let unit = self.imported_members[row as usize].origin & UNIT_MASK;
        self.log_unit(unit, READ);
    }
}

#[cfg(test)]
mod tests {
    use super::super::segment::Segment;
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<ModuleShape>(), 8);
        assert_eq!(std::mem::size_of::<PathError>(), 4);
        assert!(std::mem::size_of::<Result<Found, PathError>>() <= 16);
        assert!(std::mem::size_of::<Result<ModuleShape, PathError>>() <= 16);
        assert_eq!(std::mem::size_of::<At>(), 12);
        assert_eq!(std::mem::size_of::<Pending>(), 8);
    }

    use crate::tc::scope::UnitSource;
    use crate::tc::segment::{
        ChildTable, ExportItem, ExportKind, IdentRow, ItemStatus, ModuleRow, Range,
        SignatureItemRow, SignaturePools,
    };
    use std::sync::Arc;

    /// No unit but the one a test adds.
    struct NoUnits;

    impl UnitSource for NoUnits {
        fn segment(&mut self, _: &str) -> Option<Arc<Segment>> {
            None
        }
    }

    /// A segment's string pool of `texts`.
    fn strings(texts: &[String]) -> (Box<[u8]>, Box<[Range]>) {
        let mut bytes = Vec::new();
        let mut ranges = Vec::new();
        for text in texts {
            ranges.push(Range {
                start: bytes.len() as u32,
                len: text.len() as u32,
            });
            bytes.extend_from_slice(text.as_bytes());
        }
        (bytes.into(), ranges.into())
    }

    /// A `modules` row of module type `module_type`.
    fn module_row(module_type: u32) -> ModuleRow {
        ModuleRow {
            module_type,
            attributes: Range::default(),
            loc: 0,
            path: 0,
        }
    }

    /// A segment with `texts` as its strings and nothing else.
    fn segment_of_texts(texts: &[String]) -> Arc<Segment> {
        let (bytes, strings) = strings(texts);
        Arc::new(Segment {
            signature: SignaturePools {
                bytes,
                strings,
                ..SignaturePools::default()
            },
            ..Segment::default()
        })
    }

    /// The names of the first `n` strings of `unit`, as texts.
    fn texts_of(s: &mut Scopes, unit: u32, n: u32) -> Vec<String> {
        (0..n)
            .map(|string| {
                let name = s.segment_name(unit, string);
                s.names.text(name).to_string()
            })
            .collect()
    }

    /// Each string of a segment is hashed once, however often it is asked and
    /// however many units the worker checks: 1 step then, and none after.
    #[test]
    fn a_string_of_a_segment_is_hashed_once_a_worker() {
        for n in [1_000, 10_000] {
            let texts: Vec<String> = (0..n).map(|i| format!("s{i}")).collect();
            let mut s = Scopes::new();
            s.enter();
            s.freeze();
            let name = s.names.intern("Dep");
            let unit = s.add_unit(name, segment_of_texts(&texts));
            for round in 0..3 {
                let mut names = Vec::new();
                let count = super::super::steps::scope(|| names = texts_of(&mut s, unit, n));
                assert_eq!(names, texts);
                assert_eq!(count, if round == 0 { u64::from(n) } else { 0 });
                s.reset();
            }
        }
    }

    /// A unit compiled again has other strings at the same indices, more or fewer,
    /// and the old segment keeps its own; another worker has other numbers for
    /// the same texts.
    #[test]
    fn the_names_of_a_segment_are_its_own() {
        let texts =
            |texts: &[&str]| -> Vec<String> { texts.iter().map(|t| t.to_string()).collect() };
        let versions = [
            texts(&["a", "b"]),
            texts(&["b", "a", "c"]),
            texts(&["c"]),
            texts(&["d", "c", "b", "a"]),
        ];
        let segments: Vec<_> = versions
            .iter()
            .map(|texts| segment_of_texts(texts))
            .collect();
        for others in [&["Dep"][..], &["d", "x", "a", "Dep"]] {
            let mut s = Scopes::new();
            for other in others {
                s.names.intern(other);
            }
            let dep = s.names.find("Dep").unwrap();
            let mut units = Vec::new();
            for _ in 0..2 {
                for (at, segment) in segments.iter().enumerate() {
                    let unit = s.add_unit(dep, Arc::clone(segment));
                    units.push((unit, at));
                    for &(unit, at) in &units {
                        let n = versions[at].len() as u32;
                        assert_eq!(texts_of(&mut s, unit, n), versions[at]);
                    }
                }
            }
        }
    }

    /// A unit `Dep` whose signature is `module M0 = {}`, then `module Mi =
    /// M(i-1)` for i up to `n - 1`, every module exported: item `i` of the
    /// signature is `Mi`, its identifier's scope is `i`, `paths[i]` names it.
    fn alias_chain(n: u32) -> Arc<Segment> {
        let (bytes, strings) = strings(&(0..n).map(|i| format!("M{i}")).collect::<Vec<_>>());
        let mut module_types = vec![ModuleTypeRow::Signature(1)];
        module_types.extend((1..n).map(|i| ModuleTypeRow::Alias {
            path: i - 1,
            present: true,
        }));
        Arc::new(Segment {
            items: (0..n)
                .map(|i| ExportItem {
                    name: i,
                    payload: i,
                    kind: ExportKind::Module,
                })
                .collect(),
            children: Box::new([
                ChildTable { start: 0, len: n },
                ChildTable { start: n, len: 0 },
            ]),
            signature: SignaturePools {
                bytes,
                strings,
                identifiers: (0..n)
                    .map(|i| IdentRow {
                        name: i,
                        stamp: i as i32 + 1,
                        flags: 0,
                        scope: i,
                    })
                    .collect(),
                paths: (0..n).map(PathRow::Ident).collect(),
                ordered_items: (0..n)
                    .map(|i| SignatureItemRow {
                        ident: i,
                        declaration: i,
                        kind: SignatureKind::Module,
                        status: ItemStatus::Ordinary,
                    })
                    .collect(),
                modules: (0..n).map(module_row).collect(),
                module_types: module_types.into(),
                ..SignaturePools::default()
            },
            ..Segment::default()
        })
    }

    /// A dependency's chain of 10,000 aliases is 10,000 steps, a loop that
    /// fits a 2 MB stack, and ends at the table of `M0`.
    #[test]
    fn ten_thousand_imported_aliases_are_one_step_each() {
        std::thread::Builder::new()
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let mut s = Scopes::new();
                let name = s.names.intern("Dep");
                let unit = s.add_unit(name, alias_chain(10_001));
                let table = s.import_table(unit, 0);
                let last = Key::new(s.names.find("M10000").unwrap(), Namespace::Module);
                let row = s.search(table, last).unwrap();
                let mut shape = None;
                let count = super::super::steps::scope(|| {
                    shape = Some(s.module_shape(Resolved::import(row), &mut NoUnits))
                });
                // The last step imports `M0`'s empty table: no member, no step.
                assert_eq!(count, 10_000);
                let first = s.table_index[s.units[unit as usize].tables as usize + 1];
                assert_eq!(
                    shape.unwrap(),
                    Ok(ModuleShape::Structure(TableId(first | IMPORTED)))
                );
            })
            .unwrap()
            .join()
            .unwrap();
    }

    /// A unit `Dep` with modules `K0` to `K17`, `Kj+1` the one member of
    /// `Kj`, and `module Ok = K0.K1....K16` (16 components waiting) and
    /// `module Deep = K0.K1....K17` (17).
    fn nested(depth: u32) -> Arc<Segment> {
        let mut texts: Vec<String> = (0..=depth).map(|j| format!("K{j}")).collect();
        texts.extend(["Ok".to_string(), "Deep".to_string()]);
        let (bytes, strings) = strings(&texts);
        let (ok, deep) = (depth + 1, depth + 2);
        // Items 0, 1, 2: K0, Ok, Deep (the unit's table); 2 + j: Kj.
        let mut items = vec![
            ExportItem {
                name: 0,
                payload: 0,
                kind: ExportKind::Module,
            },
            ExportItem {
                name: ok,
                payload: ok,
                kind: ExportKind::Module,
            },
            ExportItem {
                name: deep,
                payload: deep,
                kind: ExportKind::Module,
            },
        ];
        items.extend((1..=depth).map(|j| ExportItem {
            name: j,
            payload: j,
            kind: ExportKind::Module,
        }));
        let mut children = vec![ChildTable { start: 0, len: 3 }];
        children.extend((1..=depth).map(|j| ChildTable {
            start: 2 + j,
            len: 1,
        }));
        children.push(ChildTable {
            start: 3 + depth,
            len: 0,
        });
        let mut module_types: Vec<ModuleTypeRow> = (0..=depth)
            .map(|j| ModuleTypeRow::Signature(j + 1))
            .collect();
        for path in [depth - 1, depth] {
            module_types.push(ModuleTypeRow::Alias {
                path,
                present: true,
            });
        }
        let mut paths = vec![PathRow::Ident(0)];
        paths.extend((1..=depth).map(|j| PathRow::Dot {
            parent: j - 1,
            name: j,
            position: 0,
        }));
        Arc::new(Segment {
            items: items.into(),
            children: children.into(),
            signature: SignaturePools {
                bytes,
                strings,
                identifiers: Box::new([IdentRow {
                    name: 0,
                    stamp: 1,
                    flags: 0,
                    scope: 0,
                }]),
                paths: paths.into(),
                ordered_items: Box::new([SignatureItemRow {
                    ident: 0,
                    declaration: 0,
                    kind: SignatureKind::Module,
                    status: ItemStatus::Ordinary,
                }]),
                modules: (0..=depth + 2).map(module_row).collect(),
                module_types: module_types.into(),
                ..SignaturePools::default()
            },
            ..Segment::default()
        })
    }

    /// An alias of a dependency with 16 components waiting is followed to
    /// the innermost module; with 17 it is `Unsupported`.
    #[test]
    fn a_dependency_path_waits_on_at_most_sixteen_components() {
        let depth = PENDING as u32 + 1;
        let mut s = Scopes::new();
        let name = s.names.intern("Dep");
        let unit = s.add_unit(name, nested(depth));
        let table = s.import_table(unit, 0);
        let shape = |s: &mut Scopes, text: &str| {
            let key = Key::new(s.names.find(text).unwrap(), Namespace::Module);
            let row = s.search(table, key).unwrap();
            s.module_shape(Resolved::import(row), &mut NoUnits)
        };
        // `Ok` is `K16`, whose table holds `K17`.
        let Ok(ModuleShape::Structure(k16)) = shape(&mut s, "Ok") else {
            panic!("Ok is a structure");
        };
        let k17 = Key::new(s.names.find("K17").unwrap(), Namespace::Module);
        assert!(s.search(k16, k17).is_some());
        assert_eq!(shape(&mut s, "Deep"), Err(UNSUPPORTED));
    }

    /// `use_modules` of a path through 10,000 local modules is one step a
    /// module, one more to spell those up to the last that is reported, marks each used and warns for the deprecated ones only.
    #[test]
    fn using_ten_thousand_modules_is_one_step_each() {
        let mut s = Scopes::new();
        s.enter();
        let mut modules = Vec::with_capacity(10_000);
        let mut names = Vec::with_capacity(10_000);
        for i in 0..10_000 {
            let name = s.names.intern(&format!("M{i}"));
            let binder = s.binders.push(
                Key::new(name, Namespace::Module),
                NONE,
                i,
                BinderKind::Module,
            );
            if i % 2 == 0 {
                s.binders.used[binder.0 as usize] |= DEPRECATED;
            }
            s.bind(binder);
            modules.push(Found {
                item: Resolved::binder(binder),
                layer: NONE,
            });
            names.push(name);
        }
        let count = super::super::steps::scope(|| s.use_modules(&modules, &names, 7));
        assert_eq!(count, 10_000 + 9_999);
        assert!(s.binders.used.iter().all(|used| used & USED == USED));
        assert_eq!(s.warnings.len(), 5_000);
        assert!(
            s.warnings
                .iter()
                .all(|w| w.kind == WarningKind::Deprecated && w.loc == 7)
        );
    }

    /// An open that shadowed 10,000 values: each first use is one step and
    /// one `find_below`, reports once, and a second use of every name adds
    /// one step and no warning (the note scan has no step of its own).
    #[test]
    fn an_open_that_shadows_ten_thousand_names_reports_each_once() {
        let mut s = Scopes::new();
        s.enter();
        let mut members = Vec::with_capacity(10_000);
        let mut keys = Vec::with_capacity(10_000);
        for i in 0..10_000 {
            let key = Key::new(s.names.intern(&format!("v{i}")), Namespace::Value);
            let older = s.binders.push(key, 0, 0, BinderKind::Let);
            s.bind(older);
            members.push((key, s.binders.push(key, 0, 0, BinderKind::Let)));
            keys.push(key);
        }
        let table = s.table_from(&members);
        let open = s.open(table, 77, 0, 0);
        s.arm_open(open);
        let found: Vec<Found> = keys.iter().map(|&key| s.find(key).unwrap()).collect();
        assert!(found.iter().all(|found| found.layer == open));
        let count = super::super::steps::scope(|| {
            for (&found, &key) in found.iter().zip(&keys) {
                assert_eq!(s.use_found(found, key, 1), None);
            }
        });
        // `use_found`, and `find_below`'s head load: 2 steps a use.
        assert_eq!(count, 2 * 10_000);
        assert_eq!(s.warnings.len(), 10_000);
        let count = super::super::steps::scope(|| {
            assert_eq!(s.use_found(found[0], keys[0], 2), None);
        });
        assert_eq!(count, 1);
        assert_eq!(s.warnings.len(), 10_000);
        s.finish();
        assert_eq!(s.warnings.len(), 10_000, "the open was used");
    }

    /// 10,000 units each read twice: one step a read, one log entry a
    /// unit, in the order first read; the second reads append nothing.
    #[test]
    fn ten_thousand_units_read_twice_are_logged_once_each() {
        let mut s = Scopes::new();
        let segment = Arc::new(Segment::default());
        let units: Vec<u32> = (0..10_000)
            .map(|i| {
                let name = s.names.intern(&format!("U{i}"));
                s.add_unit(name, Arc::clone(&segment))
            })
            .collect();
        // Read in reverse, so that the order first read is not the index order.
        let count = super::super::steps::scope(|| {
            for _ in 0..2 {
                for &unit in units.iter().rev() {
                    s.read_unit(unit, READ);
                }
            }
        });
        assert_eq!(count, 20_000);
        assert!(s.read_units.iter().eq(units.iter().rev()));
        assert!(units.iter().all(|&unit| s.unit_read[unit as usize] == READ));
    }

    /// `find_below` of a name bound n times after an open walks the n
    /// later bindings through `previous`, one step each, after its head
    /// load. The opened table's member is not a candidate: `find_below` is
    /// what the layer hides (compiler/ml/env.ml:284-287, `next`), and with
    /// no older binding or layer that is nothing.
    #[test]
    fn find_below_walks_the_later_bindings_one_step_each() {
        let below = |n: u32| {
            let mut s = Scopes::new();
            s.enter();
            let x = Key::new(s.names.intern("x"), Namespace::Value);
            let member = s.binders.push(x, 0, 0, BinderKind::Let);
            let table = s.table_from(&[(x, member)]);
            let layer = s.open(table, 0, 0, 0);
            assert_eq!(
                s.search(table, x).map(|row| s.member(table, row).target),
                Some(member.0)
            );
            for _ in 0..n {
                let binder = s.binders.push(x, 0, 0, BinderKind::Let);
                s.bind(binder);
            }
            let mut found = Some(Found {
                item: Resolved(0),
                layer: 0,
            });
            let count = super::super::steps::scope(|| found = s.find_below(x, layer));
            (found, count)
        };
        let (found, many) = below(10_000);
        let (few_found, few) = below(1_000);
        assert_eq!((found, few_found), (None, None));
        // One step a later binding, and the head load.
        assert_eq!(many - few, 9_000);
        assert_eq!(many, 10_001);
    }

    /// `candidates_in` of a key with 10,000 members, in a table that has
    /// 10,000 more of other keys: one search (at most 15 comparisons) and
    /// one step a candidate, in table order.
    #[test]
    fn ten_thousand_qualified_candidates_are_one_step_each() {
        let mut s = Scopes::new();
        let a = Key::new(s.names.intern("A"), Namespace::Constructor);
        let b = Key::new(s.names.intern("B"), Namespace::Constructor);
        let rows: Vec<(Key, Binder)> = (0..20_000)
            .map(|i| {
                let key = if i % 2 == 0 { a } else { b };
                (key, s.binders.push(key, 0, 0, BinderKind::Constructor))
            })
            .collect();
        let table = s.table_from(&rows);
        let mut out = Vec::with_capacity(10_000);
        let count = super::super::steps::scope(|| s.candidates_in(table, a, &mut out));
        assert!(count <= 10_000 + 15, "{count}");
        assert_eq!(out.len(), 10_000);
        assert!(
            out.iter()
                .zip(rows.iter().step_by(2))
                .all(|(found, &(_, binder))| {
                    *found
                        == Found {
                            item: Resolved::binder(binder),
                            layer: NONE,
                        }
                })
        );
    }
}
