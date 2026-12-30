//! What a published signature may name: its own items and persistent units.
//!
//! An identifier with a stamp means something only in the unit that made it.
//! A path of another unit is rooted in that unit's name before anything of it
//! is published again (`prefix_idents` and `Subst`, compiler/ml/env.ml:1506,
//! 1559-1620). A path that keeps the other unit's stamp would be looked up
//! among the items of the unit that publishes it and find any of them, or
//! none. The check runs in debug builds, at every publication.

use super::portable_types::{PortableTypeDesc, PortableTypeGraph};
use crate::ident::Ident;
use crate::types::decl::{ModuleType, Signature, SignatureItem};
use crate::types::path::{Path, PathView};

/// The paths of `sig` that start at a stamped identifier no item around them
/// binds. A module alias, a module type name and the path of a declaration
/// are looked up in the signatures (and functor parameters) that enclose
/// them, and an alias may not start at the item it declares; a type
/// expression, which one entry of `graph` may share between items, among all
/// binders of the signature. `hidden` are the modules the unit leaves out of
/// its signature; OCaml publishes an alias, a type or a module type that
/// names one, and only a reader that follows the name fails.
///
/// Cost: one step an item and a type node, and for a path one probe of the
/// binders by stamp. A stack of its own, no recursion in the module depth.
pub(crate) fn unbound_paths(
    sig: &Signature,
    graph: &PortableTypeGraph,
    hidden: &[Ident],
) -> Vec<(String, Ident)> {
    let mut walk = Walk {
        hidden,
        ..Walk::default()
    };
    walk.signature(sig);
    while let Some(work) = walk.work.pop() {
        match work {
            Work::Item(item) => walk.item(item),
            Work::Type(module_type) => walk.module_type(module_type),
            Work::Leave(id) => {
                if let Some(open) = walk.binders.get_mut(&(id.stamp(), id.name_atom())) {
                    *open -= 1;
                }
            }
        }
    }
    for entry in &graph.entries {
        match &entry.desc {
            PortableTypeDesc::Tconstr { path, .. } | PortableTypeDesc::Tpackage { path, .. } => {
                walk.path("type", path, |_| true);
            }
            PortableTypeDesc::Tvariant(row) => {
                if let Some((path, _)) = &row.row_name {
                    walk.path("type", path, |_| true);
                }
            }
            _ => {}
        }
    }
    walk.unbound
}

enum Work<'a> {
    Item(&'a SignatureItem),
    Type(&'a ModuleType),
    /// The scope of a binder ends.
    Leave(Ident),
}

#[derive(Default)]
struct Walk<'a> {
    work: Vec<Work<'a>>,
    /// By stamp and name: how many scopes around the walk bind it now.
    binders: crate::fast_hash::AHashMap<(i32, crate::name::Name), u32>,
    hidden: &'a [Ident],
    /// What each is, and the identifier.
    unbound: Vec<(String, Ident)>,
}

impl<'a> Walk<'a> {
    fn bind(&mut self, id: Ident) {
        *self.binders.entry((id.stamp(), id.name_atom())).or_default() += 1;
        self.work.push(Work::Leave(id));
    }

    /// Open the scope of a signature: its items see each other.
    fn signature(&mut self, sig: &'a Signature) {
        for item in sig {
            if let SignatureItem::SigType(id, ..)
            | SignatureItem::SigTypext(id, ..)
            | SignatureItem::SigModule(id, ..)
            | SignatureItem::SigModtype(id, _) = item
            {
                self.bind(*id);
            }
        }
        self.work.extend(sig.iter().map(Work::Item));
    }

    fn item(&mut self, item: &'a SignatureItem) {
        let open = |open: u32| open > 0;
        match item {
            SignatureItem::SigValue(_, value) => {
                if let Some(path) = &value.val_path {
                    self.path("value", path, open);
                }
            }
            SignatureItem::SigType(_, decl, _) => {
                if let Some(path) = &decl.type_path {
                    self.path("type declaration", path, open);
                }
            }
            SignatureItem::SigTypext(_, constructor, _) => {
                self.path("constructor", &constructor.ext_type_path, open);
            }
            SignatureItem::SigModule(id, module, _) => {
                if let Some(path) = &module.md_path {
                    self.path("module declaration", path, open);
                }
                if let ModuleType::MtyAlias(_, path) = &module.md_type
                    && path.head_opt().is_some_and(|head| head.same(id))
                {
                    self.unbound.push((format!("alias {} of itself", path.name()), *id));
                }
                self.work.push(Work::Type(&module.md_type));
            }
            SignatureItem::SigModtype(_, declaration) => {
                self.work.extend(declaration.mtd_type.iter().map(Work::Type));
            }
            SignatureItem::SigClass | SignatureItem::SigClassType => {}
        }
    }

    fn module_type(&mut self, module_type: &'a ModuleType) {
        let open = |open: u32| open > 0;
        match module_type {
            ModuleType::MtyIdent(path) => self.path("module type", path, open),
            ModuleType::MtyAlias(_, path) => self.path("alias", path, open),
            ModuleType::MtySignature(sig) => self.signature(sig),
            ModuleType::MtyFunctor {
                param,
                param_type,
                result,
            } => {
                self.bind(*param);
                self.work.push(Work::Type(result));
                self.work.extend(param_type.iter().map(|param| Work::Type(param)));
            }
        }
    }

    /// Every identifier a path starts at: one, or for a functor application
    /// those of its two paths.
    fn path(&mut self, what: &str, path: &Path, bound: impl Fn(u32) -> bool + Copy) {
        match path.view() {
            PathView::Pident(id) => {
                let one = |id: Ident| (id.stamp(), id.name_atom());
                let known = id.is_persistent()
                    || id.stamp() <= crate::types::predef::PREDEF_STAMP_BARRIER
                    || (self.binders.get(&one(*id)))
                        .is_some_and(|&open| bound(open))
                    || self.hidden.iter().any(|&hidden| one(hidden) == one(*id));
                if !known {
                    self.unbound.push((format!("{what} {}/{}", id.name(), id.stamp()), *id));
                }
            }
            PathView::Pdot(parent, ..) => self.path(what, parent, bound),
            PathView::Papply(function, argument) => {
                self.path(what, function, bound);
                self.path(what, argument, bound);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::context::TypeContext;
    use crate::types::decl::{AliasPresence, ModuleDeclaration, RecStatus};
    use std::sync::Arc;

    /// A name an enclosing signature binds is found; the item's own, one of
    /// a signature beside it, and one of the same stamp and another name are
    /// reported, but for a hidden module of the unit.
    #[test]
    fn a_published_alias_names_an_item_around_it() {
        let start = crate::types::predef::PREDEF_STAMP_BARRIER + 1;
        let ctx = TypeContext::new(Arc::new(crate::context::IdGenerator::with_start_stamp(start)));
        let module = |id: Ident, md_type: ModuleType| {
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
        };
        let structure = |items: Signature| ModuleType::MtySignature(Arc::new(items));
        let [al, inside, alias] = ["Al", "Inside", "Alias"].map(|name| ctx.create_ident(name));
        let unbound_but = |hidden: &[Ident], target: Ident| {
            let path = Arc::new(Path::pident(target));
            let nested = vec![module(alias, ModuleType::MtyAlias(AliasPresence::MtaPresent, path))];
            let sig = vec![
                module(al, structure(vec![module(inside, structure(vec![]))])),
                module(ctx.create_ident("W"), structure(nested)),
            ];
            let types = PortableTypeGraph {
                entries: vec![],
                variant_layouts: vec![],
                mutabilities: vec![],
            };
            let unbound = unbound_paths(&sig, &types, hidden);
            Vec::from_iter(unbound.into_iter().map(|(what, _)| what))
        };
        let unbound = |target| unbound_but(&[], target);
        assert!(unbound(al).is_empty());
        assert!(unbound(Ident::create_persistent("Unit")).is_empty());
        assert_eq!(unbound(alias), ["alias Alias of itself"]);
        assert_eq!(unbound(inside), [format!("alias Inside/{}", inside.stamp())]);
        let other = Ident::new("Other", al.stamp(), al.flags());
        assert_eq!(unbound(other), [format!("alias Other/{}", al.stamp())]);
        let hidden = ctx.create_ident("Hidden");
        assert_eq!(unbound(hidden), [format!("alias Hidden/{}", hidden.stamp())]);
        assert!(unbound_but(&[hidden], hidden).is_empty());
        let other = Ident::new("Other", hidden.stamp(), hidden.flags());
        assert_eq!(unbound_but(&[hidden], other), [format!("alias Other/{}", hidden.stamp())]);
    }
}
