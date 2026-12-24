//! Names of enclosing signatures in the nested signatures of a loaded unit.
//!
//! `module W = { module X = { module Al = Al } }` saves the alias as the
//! identifier of the unit's own `Al`. OCaml keeps a loaded signature so and
//! applies `prefix_idents` of the unit when a component of it is forced
//! (compiler/ml/env.ml:1506-1555); the substitution goes through the whole
//! module type (`Subst.modtype`, compiler/ml/subst.ml:345-372), and `X` is
//! then forced from the result, so its alias is `A.Al` however deep it is.
//! Here a component is made from the unit's signature and the names of the
//! one signature around it, which cannot place a name bound further out. So
//! loading a unit gives such a name its full path, as it gives the type
//! expressions of nested signatures theirs (`substitute_submodule_paths`).
//!
//! What a signature takes elsewhere (`include`, `module type of`) makes these
//! paths local again. That loses nothing: a unit cannot write its own name,
//! so a path of a unit inside itself comes from here.

use std::sync::Arc;

use super::persistent_env::for_each_item_type;
use crate::ident::Ident;
use crate::name::Name;
use crate::types::context::TypeContext;
use crate::types::decl::{ModuleType, Signature, SignatureItem, signature_mut};
use crate::types::path::{Path, PathView};
use crate::types::type_expr::TypeExprRef;
use crate::types::typemod::{TypePathRewriteSites, rewrite_type_paths_in_place};

/// Give every name in a nested signature of the unit `unit` that an
/// enclosing signature binds its path from the unit. Names a signature's own
/// items bind stay identifiers, which the readers of that signature place.
/// In a module type and a functor the enclosing signatures are those of the
/// module that declares it, for they have no path of their own.
///
/// Cost: one step an item, and one a type node in the module types and
/// functors of nested modules. A binder is hashed once, and only in a unit
/// with a name to look up. A unit without a nested signature costs one pass
/// over its items. No recursion in the module depth.
pub(super) fn qualify_enclosing_names(sig: &mut Signature, unit: &Path, ctx: &TypeContext) {
    let mut names = Enclosing::default();
    let mut types = crate::fast_hash::AHashSet::default();
    let mut work = vec![Work::Module(sig, *unit)];
    while let Some(next) = work.pop() {
        #[cfg(test)]
        STEPS.with(|steps| steps.set(steps.get() + 1));
        match next {
            Work::Module(sig, path) => {
                let visible = names.bound.len();
                if visible == 0 && !sig.iter().any(has_nested_signature) {
                    continue;
                }
                names.bind(sig, Some(path));
                work.push(Work::Leave(visible));
                for item in sig {
                    if visible > 0 {
                        names.qualify_declared(item, visible);
                    }
                    match item {
                        SignatureItem::SigModule(id, module, _) => match &mut module.md_type {
                            ModuleType::MtySignature(nested) => work.push(Work::Module(
                                signature_mut(nested),
                                Path::pdot(path, id.name_atom()),
                            )),
                            module_type if visible > 0 => {
                                work.push(Work::Body(module_type, visible));
                            }
                            _ => {}
                        },
                        SignatureItem::SigModtype(_, declaration) if visible > 0 => {
                            let body = declaration.mtd_type.as_mut();
                            work.extend(body.map(|body| Work::Body(body, visible)));
                        }
                        _ => {}
                    }
                }
            }
            Work::Body(module_type, visible) => match module_type {
                ModuleType::MtyIdent(path) => {
                    *path = names.qualify(path, visible).unwrap_or(*path);
                }
                ModuleType::MtyAlias(_, path) => {
                    if let Some(qualified) = names.qualify(path, visible) {
                        *path = Arc::new(qualified);
                    }
                }
                ModuleType::MtySignature(sig) => {
                    let sig = signature_mut(sig);
                    work.push(Work::Leave(names.bound.len()));
                    names.bind(sig, None);
                    for item in sig {
                        names.qualify_declared(item, visible);
                        for_each_item_type(item, &mut |ty: TypeExprRef| {
                            rewrite_type_paths_in_place(
                                ctx,
                                ty,
                                TypePathRewriteSites {
                                    package_path: true,
                                    row_name: true,
                                },
                                &mut types,
                                &mut |path| names.qualify(path, visible),
                            );
                        });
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
struct Enclosing {
    bound: Vec<Binder>,
    /// The last binder of each stamp among the first `indexed` binders.
    index: crate::fast_hash::AHashMap<i32, u32>,
    indexed: usize,
}

impl Enclosing {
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
        for binder in self.bound.drain(bound..).take(self.indexed.saturating_sub(bound)).rev() {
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
        let position = *self.index.get(&id.stamp())? as usize;
        let binder = &self.bound[position];
        if position < visible && binder.name == id.name_atom() {
            binder.module
        } else {
            None
        }
    }

    /// `path` from the unit, if an enclosing signature binds its root.
    fn qualify(&mut self, path: &Path, visible: usize) -> Option<Path> {
        match path.view() {
            PathView::Pident(id) => {
                let module = self.module_of(id, visible)?;
                Some(Path::pdot(module, id.name_atom()))
            }
            PathView::Pdot(parent, name, pos) => {
                let parent = self.qualify(parent, visible)?;
                Some(Path::pdot_pos(parent, *name, *pos))
            }
            PathView::Papply(function, argument) => {
                let qualified_function = self.qualify(function, visible);
                let qualified_argument = self.qualify(argument, visible);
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

    /// The path a declaration itself holds.
    fn qualify_declared(&mut self, item: &mut SignatureItem, visible: usize) {
        match item {
            SignatureItem::SigValue(_, value) => {
                if let Some(path) = &mut value.val_path {
                    *path = self.qualify(path, visible).unwrap_or(*path);
                }
            }
            SignatureItem::SigType(_, declaration, _) => {
                if let Some(path) = &declaration.type_path
                    && let Some(qualified) = self.qualify(path, visible)
                {
                    Arc::make_mut(declaration).type_path = Some(qualified);
                }
            }
            SignatureItem::SigTypext(_, constructor, _) => {
                let path = &mut constructor.ext_type_path;
                *path = self.qualify(path, visible).unwrap_or(*path);
            }
            SignatureItem::SigModule(_, module, _) => {
                if let Some(path) = &mut module.md_path {
                    *path = self.qualify(path, visible).unwrap_or(*path);
                }
            }
            SignatureItem::SigModtype(..)
            | SignatureItem::SigClass
            | SignatureItem::SigClassType => {}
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
        TypeContext::new(Arc::new(crate::context::IdGenerator::with_start_stamp(start)))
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
        qualify_enclosing_names(&mut sig, &unit, ctx);
        (sig, STEPS.with(std::cell::Cell::get))
    }

    /// An alias of an item one, two and three signatures out, whose own name
    /// may be the target's; a sibling's name stays.
    #[test]
    fn a_name_is_placed_by_the_signature_that_binds_it() {
        let ctx = context();
        let [al, w, x, y, sibling] = ["Al", "W", "X", "Y", "Sibling"].map(|name| ctx.create_ident(name));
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
                structure(vec![module(x, structure(x_items)), module(sibling, structure(vec![]))]),
            ),
        ];
        let (sig, _) = qualified(sig, &ctx);
        assert_eq!(target(&sig, 1, 0), "Al");
        assert_eq!(target(&sig, 2, 2), "A.Al");
        let SignatureItem::SigModule(_, w, _) = &sig[2] else { panic!() };
        let ModuleType::MtySignature(w) = &w.md_type else { panic!() };
        let SignatureItem::SigModule(_, x, _) = &w[0] else { panic!() };
        let ModuleType::MtySignature(x) = &x.md_type else { panic!() };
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
        let [al, w, sibling, s, own] = ["Al", "W", "Sibling", "S", "Own"].map(|name| ctx.create_ident(name));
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
                module(w, structure(vec![module(sibling, structure(vec![])), body(items)])),
            ];
            let (sig, _) = qualified(sig, &ctx);
            let SignatureItem::SigModule(_, w, _) = &sig[1] else { panic!() };
            let ModuleType::MtySignature(w) = &w.md_type else { panic!() };
            let SignatureItem::SigModtype(_, s) = &w[1] else { panic!() };
            let Some(ModuleType::MtySignature(s)) = &s.mtd_type else { panic!() };
            (1..s.len()).map(|item| target(s, item, 0)).collect::<Vec<_>>()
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
            let sig = vec![module(al, structure(vec![])), module(ctx.create_ident("N"), nest)];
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
}
