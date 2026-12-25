//! Names of enclosing signatures in nested signatures.
//!
//! In `module W = { module X = { module Al = Al } }` the alias is the
//! identifier of an item two signatures further out. OCaml applies the
//! `prefix_idents` of a module when a component of it is forced
//! (compiler/ml/env.ml:1506-1555); the substitution goes through the whole
//! module type (`Subst.modtype`, compiler/ml/subst.ml:345-372), and `X` is
//! then forced from the result, so its alias has the path of the unit's `Al`
//! however deep it is. Here a component is made from the signature its module
//! is declared with and the names of the one signature around it, which
//! cannot place a name bound further out.
//!
//! [`qualify_enclosing_names`] is that rule for every nested module. Loading a
//! unit applies it to the unit's signature, which has nothing around it. The
//! components of a nested module of the unit being checked apply it to that
//! module's signature, with the modules around it ([`EnclosingModule`]).
//!
//! What takes a signature of another unit elsewhere (`include`, `module type
//! of`) makes these paths local again. That loses nothing for a unit, which
//! cannot write its own name. A module of a recursive group can: `M.t` inside
//! `M` is another name than `t`, and both are `Unit.M.t` here. Such a module
//! is read from the signature as written (`recursive_module_signature`).

use std::cell::OnceCell;
use std::rc::Rc;
use std::sync::Arc;

use super::persistent_env::for_each_item_type;
use crate::fast_hash::{AHashMap, AHashSet};
use crate::ident::Ident;
use crate::name::Name;
use crate::types::context::TypeContext;
use crate::types::decl::{ModuleType, Signature, SignatureItem, ValueKind, signature_mut};
use crate::types::path::{NOPOS, Path, PathView};
use crate::types::type_expr::{TypeDesc, TypeExprRef};
use crate::types::typemod::{PathNames, TypePathRewriteSites, rewrite_type_paths_in_place};

/// Give every name in `sig`, the signature of the module `path`, that a
/// signature around the name binds its path. A signature is around the names
/// of the modules it holds; `around` are the modules around `sig` itself,
/// none for a unit. Names the items of the same signature bind stay
/// identifiers, which the readers of that signature place. In a module type
/// and a functor the signatures around a name are those around the module
/// that declares it, for they have no path of their own.
///
/// The type expressions outside module types and functors name the items of
/// `sig` and of the module around it by path already
/// (`substitute_submodule_paths`, `substitute_type_paths_in_child_sig`).
///
/// Cost: one step an item, and one a type node in the module types and
/// functors it places names in, or in all of `sig` below a second module
/// around it. A binder is hashed once, and only if there is a name to look
/// up; a name bound around `sig` costs [`EnclosingModule::place`]. A unit
/// without a nested signature costs one pass over its items. No recursion in
/// the module depth.
pub(crate) fn qualify_enclosing_names(
    sig: &mut Signature,
    path: &Path,
    around: Option<&EnclosingModule>,
    ctx: &TypeContext,
) {
    let types_too = around.is_some_and(|around| around.outer.is_some());
    qualify_from(Work::Module(sig, *path), around, types_too, ctx);
}

/// [`qualify_enclosing_names`] of a module declared with a module type by
/// name, whose body `sig` is. No path was in the names of the body before, in
/// its types neither.
pub(crate) fn qualify_enclosing_names_of_body(
    sig: &mut Signature,
    path: &Path,
    around: Option<&EnclosingModule>,
    ctx: &TypeContext,
) {
    qualify_from(Work::Module(sig, *path), around, true, ctx);
}

/// Give the names in `module_type`, written in `around`, that a module around
/// it binds their paths; what `module_type` itself binds stays an identifier,
/// at every depth. For the result of a functor, and for a module read as its
/// own declaration.
pub(crate) fn qualify_enclosing_names_around(
    module_type: &mut ModuleType,
    around: &EnclosingModule,
    ctx: &TypeContext,
) {
    qualify_from(Work::Body(module_type, 0), Some(around), true, ctx);
}

fn qualify_from(
    work: Work<'_>,
    around: Option<&EnclosingModule>,
    types_too: bool,
    ctx: &TypeContext,
) {
    let mut names = Enclosing {
        around,
        ..Enclosing::default()
    };
    let mut types = AHashSet::default();
    let mut work = vec![work];
    while let Some(next) = work.pop() {
        #[cfg(test)]
        STEPS.with(|steps| steps.set(steps.get() + 1));
        match next {
            Work::Module(sig, path) => {
                let visible = names.bound.len();
                let placed = visible > 0 || around.is_some();
                if !placed && !sig.iter().any(has_nested_signature) {
                    continue;
                }
                names.bind(sig, Some(path));
                work.push(Work::Leave(visible));
                let mut next = 0;
                for item in sig {
                    let position = runtime_position(item, &mut next);
                    if placed {
                        let place = &mut |id: &Ident| names.place(id, visible);
                        qualify_declared(item, place);
                        if types_too {
                            qualify_types(item, ctx, &mut types, place);
                        }
                    }
                    match item {
                        SignatureItem::SigModule(id, module, _) => match &mut module.md_type {
                            ModuleType::MtySignature(nested) => work.push(Work::Module(
                                signature_mut(nested),
                                Path::pdot_pos(path, id.name_atom(), position),
                            )),
                            module_type if placed => {
                                work.push(Work::Body(module_type, visible));
                            }
                            _ => {}
                        },
                        SignatureItem::SigModtype(_, declaration) if placed => {
                            let body = declaration.mtd_type.as_mut();
                            work.extend(body.map(|body| Work::Body(body, visible)));
                        }
                        _ => {}
                    }
                }
            }
            Work::Body(module_type, visible) => match module_type {
                ModuleType::MtyIdent(path) => {
                    qualify_in_place(path, &mut |id| names.place(id, visible));
                }
                ModuleType::MtyAlias(_, path) => {
                    if let Some(qualified) = qualify(path, &mut |id| names.place(id, visible)) {
                        *path = Arc::new(qualified);
                    }
                }
                ModuleType::MtySignature(sig) => {
                    let sig = signature_mut(sig);
                    work.push(Work::Leave(names.bound.len()));
                    names.bind(sig, None);
                    for item in sig {
                        let place = &mut |id: &Ident| names.place(id, visible);
                        qualify_declared(item, place);
                        qualify_types(item, ctx, &mut types, place);
                        let body = match item {
                            SignatureItem::SigModule(_, module, _) => Some(&mut module.md_type),
                            SignatureItem::SigModtype(_, declaration) => {
                                declaration.mtd_type.as_mut()
                            }
                            _ => None,
                        };
                        work.extend(body.map(|body| Work::Body(body, visible)));
                    }
                }
                ModuleType::MtyFunctor {
                    param,
                    param_type,
                    result,
                } => {
                    work.push(Work::Leave(names.bound.len()));
                    names.bind_one(param, None, NOPOS);
                    work.push(Work::Body(result, visible));
                    let param_type = param_type.as_mut();
                    work.extend(param_type.map(|param_type| Work::Body(param_type, visible)));
                }
            },
            Work::Leave(bound) => names.leave(bound),
        }
    }
}

#[cfg(test)]
thread_local! {
    static STEPS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

fn has_nested_signature(item: &SignatureItem) -> bool {
    matches!(item, SignatureItem::SigModule(_, module, _)
        if matches!(module.md_type, ModuleType::MtySignature(_)))
}

enum Work<'a> {
    /// The signature of the module at this path.
    Module(&'a mut Signature, Path),
    /// A module type without a path of its own, declared where the first so
    /// many binders are visible.
    Body(&'a mut ModuleType, usize),
    /// The end of a signature: keep the first so many binders.
    Leave(usize),
}

struct Binder {
    stamp: i32,
    name: Name,
    /// The module that binds it; `None` in a module type or a functor.
    module: Option<Path>,
    /// Its position in the block of that module.
    position: i32,
    /// The binder with the same stamp `index` held before this one.
    shadowed: Option<u32>,
}

/// The binders of the signatures around the walk, outermost first.
#[derive(Default)]
struct Enclosing<'a> {
    /// The modules around the signature the walk began at.
    around: Option<&'a EnclosingModule>,
    bound: Vec<Binder>,
    /// The last binder of each stamp among the first `indexed` binders.
    index: AHashMap<i32, u32>,
    indexed: usize,
}

impl Enclosing<'_> {
    fn bind_one(&mut self, id: &Ident, module: Option<Path>, position: i32) {
        self.bound.push(Binder {
            stamp: id.stamp(),
            name: id.name_atom(),
            module,
            position,
            shadowed: None,
        });
    }

    fn bind(&mut self, sig: &Signature, module: Option<Path>) {
        let mut next = 0;
        for item in sig {
            let position = runtime_position(item, &mut next);
            if let Some(id) = binder_of(item) {
                self.bind_one(id, module, position);
            }
        }
    }

    fn leave(&mut self, bound: usize) {
        for binder in self
            .bound
            .drain(bound..)
            .take(self.indexed.saturating_sub(bound))
            .rev()
        {
            match binder.shadowed {
                Some(shadowed) => self.index.insert(binder.stamp, shadowed),
                None => self.index.remove(&binder.stamp),
            };
        }
        self.indexed = self.indexed.min(bound);
    }

    /// The path of `id` in the module that binds it, if it is among the
    /// first `visible` binders and nothing nearer binds the identifier.
    fn place(&mut self, id: &Ident, visible: usize) -> Option<Path> {
        if id.stamp() <= crate::types::predef::PREDEF_STAMP_BARRIER {
            return None;
        }
        for (position, binder) in self.bound.iter_mut().enumerate().skip(self.indexed) {
            binder.shadowed = self.index.insert(binder.stamp, position as u32);
        }
        self.indexed = self.bound.len();
        let Some(&position) = self.index.get(&id.stamp()) else {
            return self.around?.place(id);
        };
        let binder = &self.bound[position as usize];
        if (position as usize) < visible && binder.name == id.name_atom() {
            Some(Path::pdot_pos(binder.module?, binder.name, binder.position))
        } else {
            None
        }
    }
}

/// `path` with the path `place` gives for its root.
pub(crate) fn qualify(path: &Path, place: &mut impl FnMut(&Ident) -> Option<Path>) -> Option<Path> {
    match path.view() {
        PathView::Pident(id) => place(id),
        PathView::Pdot(parent, name, pos) => {
            Some(Path::pdot_pos(qualify(parent, place)?, *name, *pos))
        }
        PathView::Papply(function, argument) => {
            let qualified_function = qualify(function, place);
            let qualified_argument = qualify(argument, place);
            if qualified_function.is_none() && qualified_argument.is_none() {
                return None;
            }
            Some(Path::papply(
                qualified_function.unwrap_or(*function),
                qualified_argument.unwrap_or(*argument),
            ))
        }
    }
}

fn qualify_in_place(path: &mut Path, place: &mut impl FnMut(&Ident) -> Option<Path>) {
    if let Some(qualified) = qualify(path, place) {
        *path = qualified;
    }
}

/// [`qualify`] the path a declaration itself holds.
fn qualify_declared(item: &mut SignatureItem, place: &mut impl FnMut(&Ident) -> Option<Path>) {
    match item {
        SignatureItem::SigValue(_, value) => {
            if let Some(path) = &mut value.val_path {
                qualify_in_place(path, place);
            }
        }
        SignatureItem::SigType(_, declaration, _) => {
            if let Some(path) = &declaration.type_path
                && let Some(qualified) = qualify(path, place)
            {
                Arc::make_mut(declaration).type_path = Some(qualified);
            }
        }
        SignatureItem::SigTypext(_, constructor, _) => {
            qualify_in_place(&mut constructor.ext_type_path, place);
        }
        SignatureItem::SigModule(_, module, _) => {
            if let Some(path) = &mut module.md_path {
                qualify_in_place(path, place);
            }
        }
        SignatureItem::SigModtype(..) | SignatureItem::SigClass | SignatureItem::SigClassType => {}
    }
}

/// [`qualify`] the paths in the type expressions `item` itself holds, each
/// node not in `visited` once.
fn qualify_types(
    item: &SignatureItem,
    ctx: &TypeContext,
    visited: &mut AHashSet<TypeExprRef>,
    place: &mut impl FnMut(&Ident) -> Option<Path>,
) {
    let sites = TypePathRewriteSites {
        row_name: true,
    };
    for_each_item_type(item, &mut |ty| {
        rewrite_type_paths_in_place(ctx, ty, sites, visited, &mut |path, _| {
            qualify(path, place)
        });
    });
}

/// The type, module or module type `item` binds.
fn binder_of(item: &SignatureItem) -> Option<&Ident> {
    match item {
        SignatureItem::SigType(id, ..)
        | SignatureItem::SigModule(id, ..)
        | SignatureItem::SigModtype(id, _) => Some(id),
        _ => None,
    }
}

/// The position of `item` in the block of its module, as `prefix_idents`
/// counts it (compiler/ml/env.ml:1506-1539): a primitive, a type and a module
/// type have none. `next` is the first position free.
fn runtime_position(item: &SignatureItem, next: &mut i32) -> i32 {
    let has_one = match item {
        SignatureItem::SigValue(_, value) => !matches!(value.val_kind, ValueKind::ValPrim(_)),
        SignatureItem::SigTypext(..) | SignatureItem::SigModule(..) => true,
        _ => false,
    };
    if !has_one {
        return NOPOS;
    }
    *next += 1;
    *next - 1
}

/// The path of the module or module type `id` in `module`, if an item of its
/// `signature` binds the identifier. One pass over the items up to it.
pub(crate) fn place_in_signature(id: &Ident, module: &Path, signature: &[SignatureItem]) -> Option<Path> {
    let mut next = 0;
    signature.iter().find_map(|item| {
        let position = runtime_position(item, &mut next);
        let binds = binder_of(item).is_some_and(|bound| bound.same(id));
        binds.then(|| Path::pdot_pos(*module, id.name_atom(), position))
    })
}

/// What a signature binds, by stamp: the name and the position of each type,
/// module and module type.
#[derive(Debug)]
pub(crate) struct Binders(AHashMap<i32, (Name, i32)>);

impl Binders {
    /// One pass over the items; a persistent or predefined identifier is
    /// none of them.
    pub(crate) fn new(sig: &[SignatureItem]) -> Self {
        let mut next = 0;
        let bound = sig.iter().filter_map(|item| {
            let position = runtime_position(item, &mut next);
            binder_of(item).map(|id| (id.stamp(), (id.name_atom(), position)))
        });
        Binders(bound.collect())
    }

    /// The path of `id` in `module`, whose signature this is, if it binds
    /// `id`. One probe.
    pub(crate) fn place(&self, id: &Ident, module: &Path) -> Option<Path> {
        let &(name, position) = self.0.get(&id.stamp())?;
        (name == id.name_atom()).then(|| Path::pdot_pos(*module, name, position))
    }
}

/// Give the items of `sig`, a copy of the signature of the module at each
/// path of `module`, the names they have inside it: the inverse of
/// `prefix_idents` (compiler/ml/env.ml:1506-1555). `Env.find_module` of a
/// unit gives its own signature (env.ml:865-882), whose items name each other
/// by their identifiers at every level: `Root.M.t` is `t` in `M`, `M.t` beside
/// it.
///
/// An item that strengthening made equal to its counterpart in the module
/// (`type t = Root.t`, `module N = Root.N`, `module type S = Root.S`,
/// compiler/ml/mtype.ml:28-102)
/// keeps that path: read as an item it would name itself.
///
/// Cost: one step a signature, and one a type node. A path costs one probe
/// for each component past the innermost module around it. No recursion in
/// the module depth.
pub(crate) fn name_own_items(sig: &mut Signature, module: &[Path], ctx: &TypeContext) {
    let mut own = OwnModules::new(module);
    let mut visited = AHashSet::default();
    let mut work = vec![OwnWork::Module(sig, None)];
    while let Some(next) = work.pop() {
        #[cfg(test)]
        STEPS.with(|steps| steps.set(steps.get() + 1));
        let (sig, is_module) = match next {
            OwnWork::Module(sig, binder) => {
                own.enter(sig, binder);
                work.push(OwnWork::Leave);
                (sig, true)
            }
            OwnWork::Body(ModuleType::MtySignature(sig)) => (signature_mut(sig), false),
            OwnWork::Body(ModuleType::MtyIdent(path)) => {
                if let Some(placed) = own.place(path, PathNames::ModuleType) {
                    *path = placed;
                }
                continue;
            }
            OwnWork::Body(ModuleType::MtyAlias(_, path)) => {
                if let Some(placed) = own.place(path, PathNames::Module) {
                    *path = Arc::new(placed);
                }
                continue;
            }
            OwnWork::Body(ModuleType::MtyFunctor {
                param_type, result, ..
            }) => {
                work.push(OwnWork::Body(result));
                work.extend(param_type.as_deref_mut().map(OwnWork::Body));
                continue;
            }
            OwnWork::Leave => {
                own.leave();
                continue;
            }
        };
        for item in sig {
            name_own_types(item, &own, &mut visited, ctx);
            match item {
                SignatureItem::SigModule(id, module, _) => {
                    let id = *id;
                    module.md_path = Some(Path::pident(id));
                    let strengthened = matches!(&module.md_type, ModuleType::MtyAlias(_, path)
                        if own.is_item(path, PathNames::Module, &id));
                    if is_module && matches!(module.md_type, ModuleType::MtySignature(_)) {
                        if let ModuleType::MtySignature(nested) = &mut module.md_type {
                            work.push(OwnWork::Module(signature_mut(nested), Some(id)));
                        }
                    } else if !strengthened {
                        work.push(OwnWork::Body(&mut module.md_type));
                    }
                }
                SignatureItem::SigModtype(id, declaration) => {
                    let strengthened = matches!(&declaration.mtd_type, Some(ModuleType::MtyIdent(path))
                        if own.is_item(path, PathNames::ModuleType, id));
                    if !strengthened {
                        work.extend(declaration.mtd_type.as_mut().map(OwnWork::Body));
                    }
                }
                _ => {}
            }
        }
    }
}

/// [`name_own_items`] of the paths and types `item` itself holds.
fn name_own_types(
    item: &mut SignatureItem,
    own: &OwnModules<'_>,
    visited: &mut AHashSet<TypeExprRef>,
    ctx: &TypeContext,
) {
    let sites = TypePathRewriteSites { row_name: true };
    let mut place = |path: &Path, names: PathNames| own.place(path, names);
    match item {
        SignatureItem::SigValue(_, value) => value.val_path = None,
        SignatureItem::SigType(id, declaration, _) => {
            let declaration = Arc::make_mut(declaration);
            declaration.type_path = Some(Path::pident(*id));
            if let Some(manifest) = declaration.type_manifest
                && let manifest = ctx.repr(manifest)
                && let TypeDesc::Tconstr { path, args, .. } = ctx.get_desc(manifest).into_desc()
                && own.is_item(&path, PathNames::Type, id)
                && visited.insert(manifest)
            {
                for argument in ctx.type_list(args) {
                    rewrite_type_paths_in_place(ctx, argument, sites, visited, &mut place);
                }
            }
        }
        SignatureItem::SigTypext(_, constructor, _) => {
            if let Some(placed) = place(&constructor.ext_type_path, PathNames::Type) {
                constructor.ext_type_path = placed;
            }
        }
        _ => {}
    }
    for_each_item_type(item, &mut |ty| {
        rewrite_type_paths_in_place(ctx, ty, sites, visited, &mut place);
    });
}

enum OwnWork<'a> {
    /// The signature of a module, with its binder below the outermost one.
    Module(&'a mut Signature, Option<Ident>),
    /// A module type in one of these modules, whose own binders are no items
    /// of them.
    Body(&'a mut ModuleType),
    /// The end of the innermost module.
    Leave,
}

/// The items of one module by name, for each kind: a type, a module and a
/// module type may have one name.
struct OwnItems {
    /// `None` for the outermost module.
    binder: Option<Ident>,
    /// No two modules entered have the same.
    serial: u32,
    /// The level the binder's stamp had before.
    shadowed: Option<u32>,
    types: AHashMap<Name, Ident>,
    modules: AHashMap<Name, Ident>,
    modtypes: AHashMap<Name, Ident>,
}

impl OwnItems {
    /// The item `name`, one of the kind `names`. One probe, two for a module.
    fn item(&self, name: &Name, names: PathNames) -> Option<&Ident> {
        match names {
            PathNames::Type => self.types.get(name),
            // The path of an inline record goes through its type (`t.C`).
            PathNames::Module => self.modules.get(name).or_else(|| self.types.get(name)),
            PathNames::ModuleType => self.modtypes.get(name),
        }
    }
}

/// The modules around an item, outermost first.
struct OwnModules<'a> {
    /// The paths of the outermost one.
    root: &'a [Path],
    levels: Vec<OwnItems>,
    /// The level of a binder, by its stamp.
    bound: AHashMap<i32, u32>,
    /// The level and the serial of the module at a path met before; it holds
    /// as long as that level has that serial.
    known: std::cell::RefCell<AHashMap<Path, (u32, u32)>>,
    entered: u32,
}

/// What a module path is for the items below [`OwnModules`].
enum OwnModule {
    /// The module around them at this level.
    Around(usize),
    /// Another module, at this path inside.
    Inside(Path),
    /// None of the items.
    Outside,
}

impl<'a> OwnModules<'a> {
    fn new(root: &'a [Path]) -> Self {
        OwnModules {
            root,
            levels: Vec::new(),
            bound: AHashMap::default(),
            known: std::cell::RefCell::default(),
            entered: 0,
        }
    }

    /// One pass over the items.
    fn enter(&mut self, sig: &Signature, binder: Option<Ident>) {
        let level = self.levels.len() as u32;
        let mut items = OwnItems {
            binder,
            serial: self.entered,
            shadowed: binder.and_then(|id| self.bound.insert(id.stamp(), level)),
            types: AHashMap::default(),
            modules: AHashMap::default(),
            modtypes: AHashMap::default(),
        };
        self.entered += 1;
        for item in sig {
            match item {
                SignatureItem::SigType(id, ..) => items.types.insert(id.name_atom(), *id),
                SignatureItem::SigModule(id, ..) => items.modules.insert(id.name_atom(), *id),
                SignatureItem::SigModtype(id, _) => items.modtypes.insert(id.name_atom(), *id),
                _ => None,
            };
        }
        self.levels.push(items);
    }

    fn leave(&mut self) {
        let Some(items) = self.levels.pop() else {
            return;
        };
        if let Some(id) = items.binder {
            match items.shadowed {
                Some(level) => self.bound.insert(id.stamp(), level),
                None => self.bound.remove(&id.stamp()),
            };
        }
    }

    /// The name inside of what `path` names; `None` when it stays as it is.
    fn place(&self, path: &Path, names: PathNames) -> Option<Path> {
        match path.view() {
            PathView::Pident(_) => None,
            PathView::Pdot(module, name, position) => match self.module(module) {
                OwnModule::Around(level) => {
                    let around = &self.levels[level];
                    match around.item(name, names) {
                        Some(id) => Some(Path::pident(*id)),
                        None => Some(Path::pdot_pos(
                            Path::pident(around.binder?),
                            *name,
                            *position,
                        )),
                    }
                }
                OwnModule::Inside(module) => Some(Path::pdot_pos(module, *name, *position)),
                OwnModule::Outside => None,
            },
            PathView::Papply(function, argument) => {
                let own_function = self.module_path(function);
                let own_argument = self.module_path(argument);
                if own_function.is_none() && own_argument.is_none() {
                    return None;
                }
                Some(Path::papply(
                    own_function.unwrap_or(*function),
                    own_argument.unwrap_or(*argument),
                ))
            }
        }
    }

    /// [`Self::place`] of a module that is no longer looked into.
    fn module_path(&self, path: &Path) -> Option<Path> {
        match self.module(path) {
            OwnModule::Around(level) => self.levels[level].binder.map(Path::pident),
            OwnModule::Inside(path) => Some(path),
            OwnModule::Outside => None,
        }
    }

    /// Whether `path` is that of the item `id` seen from outside.
    fn is_item(&self, path: &Path, names: PathNames, id: &Ident) -> bool {
        let PathView::Pdot(module, name, _) = path.view() else {
            return false;
        };
        matches!(self.module(module), OwnModule::Around(level)
            if self.levels[level].item(name, names).is_some_and(|item| item.same(id)))
    }

    /// One probe for a module around the items met before, else one more for
    /// each component out to one.
    fn module(&self, path: &Path) -> OwnModule {
        #[cfg(test)]
        STEPS.with(|steps| steps.set(steps.get() + 1));
        if self.root.iter().any(|root| root.same(path)) {
            return OwnModule::Around(0);
        }
        if let Some(&(level, serial)) = self.known.borrow().get(path)
            && let Some(around) = self.levels.get(level as usize)
            && around.serial == serial
        {
            return OwnModule::Around(level as usize);
        }
        let found = match path.view() {
            PathView::Pident(id) => match self.bound.get(&id.stamp()) {
                Some(&level) if self.is_binder(level as usize, id) => {
                    OwnModule::Around(level as usize)
                }
                _ => OwnModule::Outside,
            },
            PathView::Pdot(parent, name, position) => match self.module(parent) {
                OwnModule::Around(level) => {
                    let around = &self.levels[level];
                    match (around.item(name, PathNames::Module), around.binder) {
                        (Some(id), _) if self.is_binder(level + 1, id) => {
                            OwnModule::Around(level + 1)
                        }
                        (Some(id), _) => OwnModule::Inside(Path::pident(*id)),
                        (None, Some(binder)) => OwnModule::Inside(Path::pdot_pos(
                            Path::pident(binder),
                            *name,
                            *position,
                        )),
                        (None, None) => OwnModule::Outside,
                    }
                }
                OwnModule::Inside(parent) => {
                    OwnModule::Inside(Path::pdot_pos(parent, *name, *position))
                }
                OwnModule::Outside => OwnModule::Outside,
            },
            PathView::Papply(..) => match self.place(path, PathNames::Module) {
                Some(path) => OwnModule::Inside(path),
                None => OwnModule::Outside,
            },
        };
        if let OwnModule::Around(level) = found {
            let serial = self.levels[level].serial;
            (self.known.borrow_mut()).insert(*path, (level as u32, serial));
        }
        found
    }

    /// Whether `id` binds the module at `level`.
    fn is_binder(&self, level: usize, id: &Ident) -> bool {
        (self.levels.get(level))
            .and_then(|items| items.binder.as_ref())
            .is_some_and(|binder| binder.same(id))
    }
}

/// A module around a nested one, with the modules around it. Shared by the
/// components of the modules it holds.
#[derive(Debug)]
pub(crate) struct EnclosingModule {
    path: Path,
    /// The module's items, which name each other and outer ones by path.
    signature: Arc<Signature>,
    outer: Option<Rc<EnclosingModule>>,
    /// The binders of `signature`, made on first use.
    binders: OnceCell<Binders>,
}

impl EnclosingModule {
    /// O(1).
    pub(crate) fn new(
        path: Path,
        signature: Arc<Signature>,
        outer: Option<Rc<EnclosingModule>>,
    ) -> Self {
        EnclosingModule {
            path,
            signature,
            outer,
            binders: OnceCell::new(),
        }
    }

    pub(crate) fn path(&self) -> &Path {
        &self.path
    }

    pub(crate) fn signature(&self) -> &Signature {
        &self.signature
    }

    /// The path of `id` in the module that binds it. One probe a module out
    /// to it; the first probe of a module is one pass over its items.
    pub(crate) fn place(&self, id: &Ident) -> Option<Path> {
        if id.stamp() <= crate::types::predef::PREDEF_STAMP_BARRIER {
            return None;
        }
        let mut module = self;
        loop {
            let binders = (module.binders).get_or_init(|| Binders::new(&module.signature));
            if let Some(placed) = binders.place(id, &module.path) {
                return Some(placed);
            }
            module = module.outer.as_deref()?;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::decl::{AliasPresence, ModtypeDeclaration, ModuleDeclaration, RecStatus};

    fn context() -> TypeContext {
        // A unit's identifiers come after the predefined ones.
        let start = crate::types::predef::PREDEF_STAMP_BARRIER + 1;
        TypeContext::new(Arc::new(crate::context::IdGenerator::with_start_stamp(
            start,
        )))
    }

    fn module(id: Ident, md_type: ModuleType) -> SignatureItem {
        SignatureItem::SigModule(
            id,
            ModuleDeclaration {
                md_type,
                md_attributes: vec![],
                md_loc: Default::default(),
                md_path: None,
            },
            RecStatus::TrecNot,
        )
    }

    fn structure(items: Signature) -> ModuleType {
        ModuleType::MtySignature(Arc::new(items))
    }

    fn alias(target: Ident) -> ModuleType {
        ModuleType::MtyAlias(AliasPresence::MtaPresent, Arc::new(Path::pident(target)))
    }

    /// The target of the only item, `depth` modules down.
    fn target(sig: &Signature, item: usize, depth: usize) -> String {
        let SignatureItem::SigModule(_, module, _) = &sig[item] else {
            panic!("a module")
        };
        match &module.md_type {
            ModuleType::MtyAlias(_, path) => path.name(),
            ModuleType::MtySignature(nested) if depth > 0 => target(nested, 0, depth - 1),
            other => panic!("{other:?}"),
        }
    }

    fn qualified(mut sig: Signature, ctx: &TypeContext) -> (Signature, u64) {
        STEPS.with(|steps| steps.set(0));
        let unit = Path::pident(Ident::create_persistent("A"));
        qualify_enclosing_names(&mut sig, &unit, None, ctx);
        (sig, STEPS.with(std::cell::Cell::get))
    }

    /// An alias of an item one, two and three signatures out, whose own name
    /// may be the target's; a sibling's name stays.
    #[test]
    fn a_name_is_placed_by_the_signature_that_binds_it() {
        let ctx = context();
        let [al, w, x, y, sibling] =
            ["Al", "W", "X", "Y", "Sibling"].map(|name| ctx.create_ident(name));
        let inner = ctx.create_ident("Al");
        let y_items = vec![module(ctx.create_ident("Far"), alias(al))];
        let x_items = vec![
            module(inner, alias(al)),
            module(ctx.create_ident("Of_w"), alias(sibling)),
            module(ctx.create_ident("Own"), alias(inner)),
            module(y, structure(y_items)),
        ];
        let sig = vec![
            module(al, structure(vec![])),
            module(ctx.create_ident("Top"), alias(al)),
            module(
                w,
                structure(vec![
                    module(x, structure(x_items)),
                    module(sibling, structure(vec![])),
                ]),
            ),
        ];
        let (sig, _) = qualified(sig, &ctx);
        assert_eq!(target(&sig, 1, 0), "Al");
        assert_eq!(target(&sig, 2, 2), "A.Al");
        let SignatureItem::SigModule(_, w, _) = &sig[2] else {
            panic!()
        };
        let ModuleType::MtySignature(w) = &w.md_type else {
            panic!()
        };
        let SignatureItem::SigModule(_, x, _) = &w[0] else {
            panic!()
        };
        let ModuleType::MtySignature(x) = &x.md_type else {
            panic!()
        };
        assert_eq!(target(x, 1, 0), "A.W.Sibling");
        assert_eq!(target(x, 2, 0), "Al");
        assert_eq!(target(x, 3, 1), "A.Al");
    }

    /// In a module type a name of the unit is placed; a sibling of the module
    /// type, an item of its own and one that reuses an outer item's
    /// identifier are not.
    #[test]
    fn a_module_type_keeps_the_names_its_module_binds() {
        let ctx = context();
        let [al, w, sibling, s, own] =
            ["Al", "W", "Sibling", "S", "Own"].map(|name| ctx.create_ident(name));
        let body = |items: Vec<SignatureItem>| {
            SignatureItem::SigModtype(
                s,
                ModtypeDeclaration {
                    mtd_type: Some(structure(items)),
                    mtd_attributes: vec![],
                    mtd_loc: Default::default(),
                },
            )
        };
        let targets = |items: Vec<SignatureItem>| {
            let sig = vec![
                module(al, structure(vec![])),
                module(
                    w,
                    structure(vec![module(sibling, structure(vec![])), body(items)]),
                ),
            ];
            let (sig, _) = qualified(sig, &ctx);
            let SignatureItem::SigModule(_, w, _) = &sig[1] else {
                panic!()
            };
            let ModuleType::MtySignature(w) = &w.md_type else {
                panic!()
            };
            let SignatureItem::SigModtype(_, s) = &w[1] else {
                panic!()
            };
            let Some(ModuleType::MtySignature(s)) = &s.mtd_type else {
                panic!()
            };
            (1..s.len())
                .map(|item| target(s, item, 0))
                .collect::<Vec<_>>()
        };
        let aliases = |first: Ident| {
            let mut items = vec![module(first, structure(vec![]))];
            for id in [al, sibling, own] {
                items.push(module(ctx.create_ident("M"), alias(id)));
            }
            items
        };
        assert_eq!(targets(aliases(own)), ["A.Al", "Sibling", "Own"]);
        assert_eq!(targets(aliases(al)), ["Al", "Sibling", "Own"]);
    }

    /// One step a module and its scope: many aliases, and a deep nest.
    #[test]
    fn the_walk_is_linear_in_width_and_depth() {
        let wide = |count: usize| {
            let ctx = context();
            let al = ctx.create_ident("Al");
            let items = (0..count).map(|_| {
                let nested = vec![module(ctx.create_ident("M"), alias(al))];
                module(ctx.create_ident("N"), structure(nested))
            });
            let mut sig = vec![module(al, structure(vec![]))];
            sig.extend(items);
            let (sig, steps) = qualified(sig, &ctx);
            assert_eq!(target(&sig, count, 1), "A.Al");
            steps
        };
        let deep = |depth: usize| {
            let ctx = context();
            let al = ctx.create_ident("Al");
            let mut nest = structure(vec![module(ctx.create_ident("M"), alias(al))]);
            for _ in 1..depth {
                nest = structure(vec![module(ctx.create_ident("N"), nest)]);
            }
            let sig = vec![
                module(al, structure(vec![])),
                module(ctx.create_ident("N"), nest),
            ];
            let (mut sig, steps) = qualified(sig, &ctx);
            // Taken apart from the outside: dropping a nest recurses.
            while let Some(SignatureItem::SigModule(_, module, _)) = sig.pop() {
                match module.md_type {
                    ModuleType::MtySignature(nested) => {
                        sig = Arc::into_inner(nested).expect("one owner");
                    }
                    ModuleType::MtyAlias(_, path) => {
                        assert_eq!(path.name(), "A.Al");
                        break;
                    }
                    other => panic!("{other:?}"),
                }
            }
            steps
        };
        for count in [1_000, 10_000] {
            assert!(wide(count) <= 3 * count as u64 + 8, "{}", wide(count));
            assert!(deep(count) <= 3 * count as u64 + 8, "{}", deep(count));
        }
    }

    /// The chain of modules around a module places a name of each of them;
    /// one probe a module, and one pass over a module's items.
    #[test]
    fn a_nested_module_knows_every_module_around_it() {
        for depth in [1_000, 10_000] {
            let ctx = context();
            let al = ctx.create_ident("Al");
            let own = ctx.create_ident("Own");
            let items = |id: Ident| Arc::new(vec![module(id, structure(vec![]))]);
            let mut chain = Rc::new(EnclosingModule::new(Path::pident(own), items(al), None));
            for _ in 1..depth {
                let path = Path::pident(own);
                let inner = items(ctx.create_ident("N"));
                chain = Rc::new(EnclosingModule::new(path, inner, Some(chain)));
            }
            let mut sig = vec![module(ctx.create_ident("M"), alias(al))];
            STEPS.with(|steps| steps.set(0));
            qualify_enclosing_names(&mut sig, &Path::pident(own), Some(&chain), &ctx);
            assert_eq!(target(&sig, 0, 0), "Own.Al");
            assert!(STEPS.with(std::cell::Cell::get) <= 3);
            // Taken apart from the inside: dropping the chain recurses.
            let mut next = Some(chain);
            while let Some(module) = next {
                next = Rc::into_inner(module).expect("one owner").outer;
            }
        }
    }

    fn value(ctx: &TypeContext, types: &[Path]) -> SignatureItem {
        let types = types.iter().map(|path| ctx.new_constr(*path, vec![]));
        SignatureItem::SigValue(
            ctx.create_ident("v"),
            crate::types::decl::ValueDescription {
                val_type: ctx.new_tuple(types.collect()),
                val_kind: ValueKind::ValReg,
                val_loc: Default::default(),
                val_attributes: vec![].into(),
                val_path: None,
            },
        )
    }

    /// The paths `value` was given, as they are now.
    fn named(ctx: &TypeContext, item: &SignatureItem) -> Vec<Path> {
        let SignatureItem::SigValue(_, value) = item else {
            panic!("a value")
        };
        let TypeDesc::Ttuple(types) = ctx.get_desc(value.val_type).into_desc() else {
            panic!("a tuple")
        };
        (ctx.type_list(types).iter())
            .map(|ty| match ctx.get_desc(ty).into_desc() {
                TypeDesc::Tconstr { path, .. } => path,
                other => panic!("{other:?}"),
            })
            .collect()
    }

    fn dotted(root: Path, names: &[&str]) -> Path {
        names
            .iter()
            .fold(root, |path, name| Path::pdot(path, *name))
    }

    /// `Root = {module M: {module N: {..}; v}; module Other; module type S}`:
    /// from inside `N`, each way to write a name.
    #[test]
    fn an_item_has_the_name_it_has_where_it_stands() {
        let ctx = context();
        let [m, n, other, s, inner] =
            ["M", "N", "Other", "S", "Inner"].map(|name| ctx.create_ident(name));
        let root = Path::pident(Ident::create_persistent("Root"));
        let elsewhere = Path::pident(Ident::create_persistent("Elsewhere"));
        let in_n = [
            dotted(root, &["M", "N", "Inner", "t"]),
            dotted(root, &["M", "N", "t"]),
            dotted(root, &["M", "Other", "t"]),
            dotted(root, &["Other", "t"]),
            dotted(Path::pident(m), &["N", "Inner", "t"]),
            dotted(elsewhere, &["M", "t"]),
        ];
        let deepest = structure(vec![module(inner, structure(vec![])), value(&ctx, &in_n)]);
        let in_m = structure(vec![
            module(n, deepest),
            value(&ctx, &[dotted(root, &["M", "N", "Inner", "t"])]),
        ]);
        let abstract_type = SignatureItem::SigModtype(
            s,
            ModtypeDeclaration {
                mtd_type: Some(ModuleType::MtyIdent(dotted(root, &["S"]))),
                mtd_attributes: vec![],
                mtd_loc: Default::default(),
            },
        );
        let mut sig = vec![
            module(m, in_m),
            module(
                other,
                ModuleType::MtyAlias(
                    AliasPresence::MtaPresent,
                    Arc::new(dotted(root, &["Other"])),
                ),
            ),
            abstract_type,
        ];
        name_own_items(&mut sig, &[root], &ctx);
        let nested = |item: &SignatureItem| match item {
            SignatureItem::SigModule(_, module, _) => match &module.md_type {
                ModuleType::MtySignature(sig) => sig.clone(),
                other => panic!("{other:?}"),
            },
            _ => panic!("a module"),
        };
        let in_m = nested(&sig[0]);
        let in_n = nested(&in_m[0]);
        // `M.N.t` and `M.Other` are no items: they keep what binds them.
        assert_eq!(
            named(&ctx, &in_n[1]),
            [
                dotted(Path::pident(inner), &["t"]),
                dotted(Path::pident(n), &["t"]),
                dotted(Path::pident(m), &["Other", "t"]),
                dotted(Path::pident(other), &["t"]),
                dotted(Path::pident(inner), &["t"]),
                dotted(elsewhere, &["M", "t"]),
            ]
        );
        assert_eq!(
            named(&ctx, &in_m[1]),
            [dotted(Path::pident(n), &["Inner", "t"])]
        );
        // Strengthened with the path of the module: no name of itself.
        assert_eq!(target(&sig, 1, 0), "Root.Other");
        let SignatureItem::SigModtype(_, strengthened) = &sig[2] else {
            panic!("a module type")
        };
        let Some(ModuleType::MtyIdent(path)) = &strengthened.mtd_type else {
            panic!("a name")
        };
        assert_eq!(path.name(), "Root.S");
    }

    /// A path goes by the kind of what it names: a type, a module and a module
    /// type may have one name. An inline record's path goes through its type.
    #[test]
    fn a_name_is_looked_up_among_the_items_of_its_kind() {
        let ctx = context();
        let [module_n, type_n, type_t, modtype_n] =
            ["N", "N", "t", "N"].map(|name| ctx.create_ident(name));
        let root = Path::pident(Ident::create_persistent("Root"));
        let mut own = OwnModules::new(std::slice::from_ref(&root));
        own.levels.push(OwnItems {
            binder: None,
            serial: 0,
            shadowed: None,
            types: [type_n, type_t]
                .map(|id| (id.name_atom(), id))
                .into_iter()
                .collect(),
            modules: std::iter::once((module_n.name_atom(), module_n)).collect(),
            modtypes: std::iter::once((modtype_n.name_atom(), modtype_n)).collect(),
        });
        for (names, id) in [
            (PathNames::Type, type_n),
            (PathNames::Module, module_n),
            (PathNames::ModuleType, modtype_n),
        ] {
            let placed = own.place(&dotted(root, &["N"]), names).expect("an item");
            assert!(placed.same(&Path::pident(id)));
        }
        let inline_record = own.place(&dotted(root, &["t", "C"]), PathNames::Type);
        assert!(inline_record.is_some_and(|path| path.same(&dotted(Path::pident(type_t), &["C"]))));
    }

    /// The names of every level at once: an item is not visited again for
    /// each module around it, nor its path read from the root.
    #[test]
    fn own_names_cost_the_same_at_every_depth() {
        let steps_of = |depth: usize, width: usize| {
            let ctx = context();
            let root = Path::pident(Ident::create_persistent("Root"));
            let mut paths = vec![root];
            for _ in 0..depth {
                paths.push(Path::pdot(*paths.last().expect("the root"), "M"));
            }
            let item = ctx.create_ident("Item");
            let level = |path: Path| {
                let mut items = vec![module(item, structure(vec![]))];
                items.extend((1..width).map(|_| value(&ctx, &[dotted(path, &["Item", "t"])])));
                items
            };
            let mut sig = level(paths[depth]);
            for path in paths[..depth].iter().rev() {
                let mut around = level(*path);
                around.push(module(ctx.create_ident("M"), structure(sig)));
                sig = around;
            }
            STEPS.with(|steps| steps.set(0));
            name_own_items(&mut sig, &[root], &ctx);
            let steps = STEPS.with(std::cell::Cell::get);
            // Taken apart from the outside: dropping a nest recurses.
            loop {
                assert_eq!(named(&ctx, &sig[1])[0].name(), "Item.t");
                match sig.pop() {
                    Some(SignatureItem::SigModule(_, module, _)) => {
                        let ModuleType::MtySignature(nested) = module.md_type else {
                            panic!("a signature")
                        };
                        sig = Arc::into_inner(nested).expect("one owner");
                    }
                    _ => break,
                }
            }
            steps
        };
        for (depth, width) in [(0, 1_000), (100, 5), (1_000, 5)] {
            let items = ((depth + 1) * (width + 1)) as u64;
            let steps = steps_of(depth, width);
            assert!(steps <= 3 * items + 8, "{depth} deep: {steps} for {items}");
        }
    }
}
