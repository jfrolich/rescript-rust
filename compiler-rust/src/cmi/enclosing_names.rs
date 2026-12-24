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
//! of`) makes these paths local again. That loses nothing: a unit cannot write
//! its own name, so a path of a unit inside itself comes from here.

use std::cell::OnceCell;
use std::rc::Rc;
use std::sync::Arc;

use super::persistent_env::for_each_item_type;
use crate::fast_hash::{AHashMap, AHashSet};
use crate::ident::Ident;
use crate::name::Name;
use crate::types::context::TypeContext;
use crate::types::decl::{ModuleType, Signature, SignatureItem, signature_mut};
use crate::types::path::{Path, PathView};
use crate::types::type_expr::TypeExprRef;
use crate::types::typemod::{TypePathRewriteSites, rewrite_type_paths_in_place};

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
/// up; a name bound around `sig` costs [`EnclosingModule::module_of`]. A unit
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

/// [`qualify_enclosing_names`] of the result of a functor declared in
/// `around`.
pub(crate) fn qualify_enclosing_names_of_result(
    result: &mut ModuleType,
    around: &EnclosingModule,
    ctx: &TypeContext,
) {
    qualify_from(Work::Body(result, 0), Some(around), true, ctx);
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
                for item in sig {
                    if placed {
                        let module_of = &mut |id: &Ident| names.module_of(id, visible);
                        qualify_declared(item, module_of);
                        if types_too {
                            qualify_types(item, ctx, &mut types, module_of);
                        }
                    }
                    match item {
                        SignatureItem::SigModule(id, module, _) => match &mut module.md_type {
                            ModuleType::MtySignature(nested) => work.push(Work::Module(
                                signature_mut(nested),
                                Path::pdot(path, id.name_atom()),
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
                    qualify_in_place(path, &mut |id| names.module_of(id, visible));
                }
                ModuleType::MtyAlias(_, path) => {
                    if let Some(qualified) = qualify(path, &mut |id| names.module_of(id, visible)) {
                        *path = Arc::new(qualified);
                    }
                }
                ModuleType::MtySignature(sig) => {
                    let sig = signature_mut(sig);
                    work.push(Work::Leave(names.bound.len()));
                    names.bind(sig, None);
                    for item in sig {
                        let module_of = &mut |id: &Ident| names.module_of(id, visible);
                        qualify_declared(item, module_of);
                        qualify_types(item, ctx, &mut types, module_of);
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
                    names.bind_one(param, None);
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
    fn bind_one(&mut self, id: &Ident, module: Option<Path>) {
        self.bound.push(Binder {
            stamp: id.stamp(),
            name: id.name_atom(),
            module,
            shadowed: None,
        });
    }

    fn bind(&mut self, sig: &Signature, module: Option<Path>) {
        for item in sig {
            if let SignatureItem::SigType(id, ..)
            | SignatureItem::SigModule(id, ..)
            | SignatureItem::SigModtype(id, _) = item
            {
                self.bind_one(id, module);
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

    /// The module that binds `id`, if it is among the first `visible`
    /// binders and nothing nearer binds the identifier.
    fn module_of(&mut self, id: &Ident, visible: usize) -> Option<Path> {
        if id.stamp() <= crate::types::predef::PREDEF_STAMP_BARRIER {
            return None;
        }
        for (position, binder) in self.bound.iter_mut().enumerate().skip(self.indexed) {
            binder.shadowed = self.index.insert(binder.stamp, position as u32);
        }
        self.indexed = self.bound.len();
        let Some(&position) = self.index.get(&id.stamp()) else {
            return self.around?.module_of(id);
        };
        let binder = &self.bound[position as usize];
        if (position as usize) < visible && binder.name == id.name_atom() {
            binder.module
        } else {
            None
        }
    }
}

/// `path` with its root placed in the module `module_of` gives for it.
pub(crate) fn qualify(path: &Path, module_of: &mut impl FnMut(&Ident) -> Option<Path>) -> Option<Path> {
    match path.view() {
        PathView::Pident(id) => Some(Path::pdot(module_of(id)?, id.name_atom())),
        PathView::Pdot(parent, name, pos) => {
            Some(Path::pdot_pos(qualify(parent, module_of)?, *name, *pos))
        }
        PathView::Papply(function, argument) => {
            let qualified_function = qualify(function, module_of);
            let qualified_argument = qualify(argument, module_of);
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

fn qualify_in_place(path: &mut Path, module_of: &mut impl FnMut(&Ident) -> Option<Path>) {
    if let Some(qualified) = qualify(path, module_of) {
        *path = qualified;
    }
}

/// [`qualify`] the path a declaration itself holds.
fn qualify_declared(item: &mut SignatureItem, module_of: &mut impl FnMut(&Ident) -> Option<Path>) {
    match item {
        SignatureItem::SigValue(_, value) => {
            if let Some(path) = &mut value.val_path {
                qualify_in_place(path, module_of);
            }
        }
        SignatureItem::SigType(_, declaration, _) => {
            if let Some(path) = &declaration.type_path
                && let Some(qualified) = qualify(path, module_of)
            {
                Arc::make_mut(declaration).type_path = Some(qualified);
            }
        }
        SignatureItem::SigTypext(_, constructor, _) => {
            qualify_in_place(&mut constructor.ext_type_path, module_of);
        }
        SignatureItem::SigModule(_, module, _) => {
            if let Some(path) = &mut module.md_path {
                qualify_in_place(path, module_of);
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
    module_of: &mut impl FnMut(&Ident) -> Option<Path>,
) {
    let sites = TypePathRewriteSites {
        package_path: true,
        row_name: true,
    };
    for_each_item_type(item, &mut |ty| {
        rewrite_type_paths_in_place(ctx, ty, sites, visited, &mut |path| {
            qualify(path, module_of)
        });
    });
}

/// The name of each type, module and module type `sig` binds, by stamp. One
/// pass over its items; a persistent or predefined identifier is none of
/// them.
pub(crate) fn binders(sig: &[SignatureItem]) -> AHashMap<i32, Name> {
    let bound = sig.iter().filter_map(|item| match item {
        SignatureItem::SigType(id, ..)
        | SignatureItem::SigModule(id, ..)
        | SignatureItem::SigModtype(id, _) => Some((id.stamp(), id.name_atom())),
        _ => None,
    });
    bound.collect()
}

/// A module around a nested one, with the modules around it. Shared by the
/// components of the modules it holds.
#[derive(Debug)]
pub(crate) struct EnclosingModule {
    path: Path,
    /// The module's items, which name each other and outer ones by path.
    signature: Arc<Signature>,
    outer: Option<Rc<EnclosingModule>>,
    /// The name of each binder of `signature` by stamp, made on first use.
    binders: OnceCell<AHashMap<i32, Name>>,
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

    /// The module that binds `id`. One probe a module out to it; the first
    /// probe of a module is one pass over its items.
    fn module_of(&self, id: &Ident) -> Option<Path> {
        if id.stamp() <= crate::types::predef::PREDEF_STAMP_BARRIER {
            return None;
        }
        let mut module = self;
        loop {
            let binders = module.binders.get_or_init(|| binders(&module.signature));
            if binders.get(&id.stamp()) == Some(&id.name_atom()) {
                return Some(module.path);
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
}
