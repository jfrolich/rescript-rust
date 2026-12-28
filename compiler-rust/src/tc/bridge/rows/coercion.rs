//! The coercion of a unit to its interface from what the inclusion found, as `compunit` of
//! today's checker gives it (CHECKER_REWRITE.md 10.24, decision 264).
//!
//! OCaml writes the module an alias leads to as it is named inside of the module around the
//! alias, and lists the modules of each structure to bind them again (`id_pos_list`,
//! compiler/ml/translmod.ml:120). This coercion is applied after the last item of the unit:
//! here such a path starts at a module of the unit itself or at another unit, so nothing is
//! bound again and the lists are empty.

use super::super::super::graph::NONE;
use super::super::super::include::{How, Included, Includes};
use super::super::super::scope::{Binder, BinderKind, Key, Resolved, ResolvedKind};
use super::builder::Builder;
use crate::fast_hash::AHashMap;
use crate::parse_arena::LocIdx;
use crate::types::ctype::normalize_path_full;
use crate::types::decl::{ModuleType, SignatureItem, ValueDescription, ValueKind};
use crate::types::path::{Path, PathView};
use crate::types::typecore::lookup_module_in_resolved_path;
use crate::types::typedtree::{ModuleCoercion, PrimitiveCoercion};
use std::sync::Arc;

/// `externals`: where each external of the unit and of its modules is in the source, by
/// binder. 1 step a runtime item of the interface and of a module in it that changes; for a
/// module and an alias its path; the type of an external that is shown as a value.
pub(super) fn coercion<'a>(
    builder: &mut Builder<'a, 'a>,
    includes: &Includes,
    externals: &[(Binder, LocIdx)],
) -> ModuleCoercion {
    if includes.identity {
        return ModuleCoercion::Tcoerce_none;
    }
    let inside = |at: usize| {
        let run = includes.modules[at];
        &includes.inner[run.start as usize..][..run.len as usize]
    };
    // A module comes after those in it: first which are in a row, from the last on, with the
    // path of an alias and of what is in another unit; then what becomes of each, from the
    // first on. A module that only a module type has is in no row.
    let mut modules: Vec<Module> = Vec::new();
    modules.resize_with(includes.modules.len(), Module::default);
    let name = |rows: &[Included], around: Option<Path>, modules: &mut Vec<Module>, b: &_| {
        for row in rows {
            if let How::Module(at) | How::Alias(at) = row.how
                && at != NONE
            {
                let module = &mut modules[at as usize];
                module.is_wanted = true;
                module.path = match (row.how, row.have.kind()) {
                    (How::Module(_), ResolvedKind::Binder(_)) => None,
                    _ => Some(path(b, row.have, around)),
                };
            }
        }
    };
    name(&includes.rows, None, &mut modules, builder);
    for at in (0..modules.len()).rev() {
        if modules[at].is_wanted {
            let around = modules[at].path;
            name(inside(at), around, &mut modules, builder);
        }
    }
    for at in 0..modules.len() {
        if modules[at].is_wanted {
            let around = modules[at].path;
            let made = structure(builder, inside(at), externals, &mut modules, around);
            modules[at].coercion = Some(made);
        }
    }
    structure(builder, &includes.rows, externals, &mut modules, None)
}

/// A module of which not every item stays in its place.
#[derive(Default)]
struct Module {
    is_wanted: bool,
    /// Where it is, but for a structure of the unit: nothing asks that.
    path: Option<Path>,
    coercion: Option<ModuleCoercion>,
}

/// `Tcoerce_structure` of the items `rows` of the unit, or of module `around`.
fn structure<'a>(
    builder: &mut Builder<'a, 'a>,
    rows: &[Included],
    externals: &[(Binder, LocIdx)],
    modules: &mut [Module],
    around: Option<Path>,
) -> ModuleCoercion {
    let mut fields = Vec::with_capacity(rows.len());
    let mut names = Vec::with_capacity(rows.len());
    // Of `around`, when it is a module of another unit and an external of it is a value.
    let mut foreign = None;
    for row in rows {
        #[cfg(test)]
        crate::tc::steps::tick();
        names.push(name_of(builder, row.have));
        let mut changed = |at: u32| {
            let made = modules[at as usize].coercion.take();
            made.expect("the modules in it are before it")
        };
        fields.push(match row.how {
            How::AsIs => (row.position as usize, ModuleCoercion::Tcoerce_none),
            How::Module(at) => (row.position as usize, changed(at)),
            How::Alias(at) => {
                let (path, inner) = match at {
                    NONE => (
                        path(builder, row.have, around),
                        ModuleCoercion::Tcoerce_none,
                    ),
                    at => {
                        let inner = changed(at);
                        (modules[at as usize].path.expect("it was named"), inner)
                    }
                };
                let alias = ModuleCoercion::Tcoerce_alias(builder.env, path, Box::new(inner));
                (row.position as usize, alias)
            }
            // It has no place, and nothing reads one.
            How::External(wanted) => {
                let (declared, loc) = match row.have.kind() {
                    ResolvedKind::Binder(binder) => {
                        let at = externals.binary_search_by_key(&binder, |row| row.0);
                        let loc = externals[at.expect("an external of the unit")].1;
                        let declared = builder.value(row.have).1;
                        (declared, builder.ctx.intern_ast_loc(builder.parsed, loc))
                    }
                    _ => {
                        let around = around.expect("an item of a module");
                        let name = names.last().expect("it was pushed");
                        let of_module =
                            foreign.get_or_insert_with(|| foreign_externals(builder, around));
                        let declared = of_module[name].clone();
                        let loc = declared.val_loc;
                        (declared, loc)
                    }
                };
                let ValueKind::ValPrim(primitive) = &declared.val_kind else {
                    unreachable!("an external has its primitive")
                };
                let pc_id = match row.have.kind() {
                    ResolvedKind::Binder(binder) => builder.types.ident(binder),
                    // Read for an item of the unit alone (compiler/ml/translmod.ml:318).
                    _ => crate::ident::Ident::create_persistent(names.last().expect("pushed")),
                };
                (
                    0,
                    ModuleCoercion::Tcoerce_primitive(PrimitiveCoercion {
                        pc_desc: (**primitive).clone(),
                        pc_type: builder.types.convert(wanted),
                        pc_env: builder.env,
                        pc_loc: loc,
                        pc_id,
                    }),
                )
            }
        });
    }
    ModuleCoercion::Tcoerce_structure(fields, Vec::new(), names)
}

/// O(the name).
fn name_of(builder: &Builder<'_, '_>, have: Resolved) -> String {
    match have.kind() {
        ResolvedKind::Binder(binder) => builder.types.ident(binder).name().to_string(),
        ResolvedKind::Import(row) => {
            let scopes = builder.held.scopes;
            let key = Key(scopes.imported_members[row as usize].key);
            scopes.names.text(key.name()).to_string()
        }
        ResolvedKind::Unit(_) => unreachable!("an item of a module"),
    }
}

/// The module that `have` is, its aliases followed (`Env.normalize_path`): `around` is the one
/// of another unit it is in. 1 step an alias of the unit and `Builder::own_path`;
/// `normalize_path_full` of one that leads to another unit.
fn path(builder: &Builder<'_, '_>, have: Resolved, around: Option<Path>) -> Path {
    let ResolvedKind::Binder(mut binder) = have.kind() else {
        let around = around.expect("an item of a module");
        let path = Path::pdot(around, name_of(builder, have));
        return normalize_path_full(builder.ctx, builder.initial, &path);
    };
    let binders = &builder.held.scopes.binders;
    while binders.kind[binder.0 as usize] == BinderKind::ModuleAlias {
        #[cfg(test)]
        crate::tc::steps::tick();
        match Resolved(binders.payload[binder.0 as usize]).kind() {
            ResolvedKind::Binder(target) => binder = target,
            _ => {
                let alias = Path::pident(builder.types.ident(binder));
                return normalize_path_full(builder.ctx, builder.initial, &alias);
            }
        }
    }
    builder.own_path(binder)
}

/// The externals of `module`, one of another unit, by name, as today's checker has them: the
/// place of one there is in a table that the bridge does not have. A unit publishes one value of
/// a name (compiler/ml/typemod.ml:684). 1 step an item, and today's lookup of the module.
fn foreign_externals(
    builder: &Builder<'_, '_>,
    module: Path,
) -> AHashMap<String, Arc<ValueDescription>> {
    let mut units = builder.ctx.persistent_env_clone();
    let externals = |items: &[SignatureItem]| {
        let mut found = AHashMap::default();
        for item in items {
            #[cfg(test)]
            crate::tc::steps::tick();
            if let SignatureItem::SigValue(ident, value) = item
                && let ValueKind::ValPrim(_) = value.val_kind
            {
                found.insert(ident.name().to_string(), Arc::new(value.clone()));
            }
        }
        found
    };
    match module.view() {
        PathView::Pident(unit) => {
            let units = units.as_mut().expect("another unit was read");
            let unit = units.find_pers_struct(unit.name(), builder.ctx);
            externals(&unit.expect("it was read").ps_sig)
        }
        PathView::Pdot(around, inner, _) => {
            let (env, ctx) = (builder.initial, builder.ctx);
            let found = lookup_module_in_resolved_path(around, inner, env, &mut units, ctx);
            match found.expect("the inclusion found it").2.md_type {
                ModuleType::MtySignature(items) => externals(&items),
                other => unreachable!("{other:?} of a structure"),
            }
        }
        PathView::Papply(..) => unreachable!("an application is declined"),
    }
}
