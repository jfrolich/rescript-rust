//! The modules of a unit: a structure is made as the unit is, on a stack of its own
//! ([`Place`]), and bound once the ones in it are (R5c, CHECKER_REWRITE.md 10.24).

use super::super::super::publication::is_member;
use super::super::super::scope::{Binder, HIDDEN, Scopes};
use super::super::super::unit::Items;
use super::super::super::walk::{Bound, WalkState};
use super::super::forms::Missing;
use super::{ItemDesc, TypedItem, item_loc, structure, text};
use crate::ident::Ident;
use crate::parse_arena::ParseArena;
use crate::parser::ast::{self, ModuleExprDesc as Parsed, StructureItemDesc};
use crate::types::decl::{ModuleType, Signature, SignatureItem};
use crate::types::env::Env;
use crate::types::path::Path;
use crate::types::typecore::TypeCheckContext;
use crate::types::typedtree::{EnvRef, ModuleBinding, ModuleExpr, ModuleExprDesc};
use std::sync::Arc;

/// Where the tree is in one structure of the unit, or in the unit itself.
pub(super) struct Place<'a> {
    /// Its syntax (`Ended::structures`), `NONE` for the unit.
    pub(super) node: u32,
    pub(super) items: Items<'a>,
    /// The item that is next.
    pub(super) at: usize,
    pub(super) published: std::vec::IntoIter<SignatureItem>,
    pub(super) exports: &'a [Binder],
    /// The values of the items before, in `exports`.
    pub(super) bound: usize,
    pub(super) ends: std::slice::Iter<'a, u32>,
    pub(super) arities: std::slice::Iter<'a, u32>,
    pub(super) modules: std::slice::Iter<'a, Binder>,
    pub(super) extensions: std::slice::Iter<'a, Binder>,
    /// What was made of the items before, and what they declare.
    pub(super) made: Vec<TypedItem>,
    pub(super) signature: Signature,
    /// Where its members begin in those of the unit.
    pub(super) members: usize,
    /// How many of them exist at run time.
    runtime: i32,
}

impl<'a> Place<'a> {
    pub(super) fn new(
        node: u32,
        items: Items<'a>,
        rows: Bound<'a>,
        published: Signature,
    ) -> Place<'a> {
        Place {
            node,
            items,
            at: 0,
            made: Vec::with_capacity(items.len()),
            signature: Vec::with_capacity(published.len()),
            published: published.into_iter(),
            exports: rows.exports,
            bound: rows.first_export as usize,
            ends: rows.item_ends.iter(),
            arities: rows.arities.iter(),
            modules: rows.modules.iter(),
            extensions: rows.extensions.iter(),
            members: 0,
            runtime: 0,
        }
    }

    /// `binder` exists at run time (`is_runtime_component`). O(1).
    pub(super) fn member(&mut self, binder: Binder, members: &mut Vec<(Binder, i32)>) {
        members.push((binder, self.runtime));
        self.runtime += 1;
    }

    /// The module of the item before `at`, whose item of the publication is the last of
    /// `signature`, is made; `nested` are before it. O(1).
    pub(super) fn end_module(
        &mut self,
        binder: Binder,
        body: Body,
        (arena, nested): (&ParseArena, usize),
        members: &mut Vec<(Binder, i32)>,
    ) -> Nested<'a> {
        self.member(binder, members);
        self.made.push(TypedItem {
            desc: ItemDesc::Module(nested as u32),
            loc: item_loc(self.items, self.at - 1),
        });
        let Items::Implementation(items) = self.items else {
            unreachable!("a module of an interface is declined")
        };
        let StructureItemDesc::Pstr_module(syntax) = &items[self.at - 1].pstr_desc else {
            unreachable!("the item is a module")
        };
        let Some(SignatureItem::SigModule(ident, declared, _)) = self.signature.last() else {
            unreachable!("the module is published")
        };
        debug_assert_eq!(arena.get_string(syntax.pmb_name.txt), ident.name());
        Nested {
            syntax,
            ident: *ident,
            module_type: declared.md_type.clone(),
            body,
        }
    }
}

/// A module of the unit that has ended.
pub(super) struct Nested<'a> {
    syntax: &'a ast::ModuleBinding,
    ident: Ident,
    module_type: ModuleType,
    body: Body,
}

pub(super) enum Body {
    Structure(Vec<TypedItem>, Signature),
    Alias(Path),
}

/// The modules of the unit as today's checker binds them, by their place in `nested`,
/// where those in a module come before it. `env` is the environment of the tree, and `stored` its
/// place in the context. [`structure`] of each.
pub(super) fn bindings(
    check: &mut TypeCheckContext<'_>,
    arena: &ParseArena,
    nested: Vec<Nested<'_>>,
    (env, stored): (&Env, EnvRef),
) -> Vec<Option<ModuleBinding>> {
    let mut bindings = Vec::with_capacity(nested.len());
    for module in nested {
        #[cfg(test)]
        crate::tc::steps::tick();
        let expression = arena.get_mod_expr(module.syntax.pmb_expr);
        // GenType follows an alias in it (compiler/gentype/TranslateStructure.ml:174-183).
        // Today's is the one before the binding (compiler/ml/typemod.ml:1271), this one has all
        // of the unit: an identifier is found by its stamp, so a later module of the name of the
        // one the alias stands for is another.
        let mod_env = match module.body {
            Body::Alias(_) => stored,
            Body::Structure(..) => EnvRef::NONE,
        };
        let mod_desc = match (module.body, &expression.pmod_desc) {
            (Body::Structure(items, signature), Parsed::Pmod_structure(_)) => {
                let made = structure(check, items, &mut bindings, signature, env);
                ModuleExprDesc::Tmod_structure(made)
            }
            (Body::Alias(path), Parsed::Pmod_ident(lid)) => ModuleExprDesc::Tmod_ident(path, *lid),
            _ => unreachable!("the publication says what the syntax does"),
        };
        let made = ModuleExpr {
            mod_desc,
            mod_loc: expression.pmod_loc,
            mod_type: module.module_type,
            mod_env,
            mod_attributes: expression.pmod_attributes.clone(),
        };
        bindings.push(Some(ModuleBinding {
            mb_id: module.ident,
            mb_name: text(arena, module.syntax.pmb_name),
            mb_expr: check.typed.push_module_expr(made),
            mb_attributes: module.syntax.pmb_attributes.clone(),
            mb_loc: module.syntax.pmb_loc,
        }));
    }
    bindings
}

/// Why the modules of a unit have no tree, beside their items. 1 step a module and a value
/// of one, and a binary search of its members.
pub(super) fn missing(scopes: &Scopes, w: &WalkState) -> Option<Missing> {
    let mut modules = w.modules.iter().chain(&w.ended.modules);
    let hidden = |binder: &Binder| {
        #[cfg(test)]
        crate::tc::steps::tick();
        scopes.binders.used[binder.0 as usize] & HIDDEN != 0
    };
    if modules.any(hidden) {
        return Some(Missing::HiddenModule);
    }
    let mut next = w.ended.structures.iter().skip(1);
    for row in &w.ended.structures {
        let end = match next.next() {
            Some(next) => next.first.exports as usize,
            None => w.ended.exports.len(),
        };
        for &binder in &w.ended.exports[row.first.exports as usize..end] {
            #[cfg(test)]
            crate::tc::steps::tick();
            if !is_member(scopes, Some(row.table), binder) {
                return Some(Missing::HiddenMember);
            }
        }
    }
    None
}

/// The types and the modules of the unit, those in its modules too, by their identifiers: a
/// type of a module is an identifier everywhere in the tree. 1 step an item; a loop.
pub(super) fn declare(published: &Signature, env: &mut Env) {
    let mut inside: Vec<Arc<Signature>> = Vec::new();
    let mut declared = |items: &Signature, inside: &mut Vec<Arc<Signature>>| {
        for item in items {
            #[cfg(test)]
            crate::tc::steps::tick();
            match item {
                SignatureItem::SigType(ident, declared, _) => {
                    env.add_type(*ident, declared.clone());
                }
                SignatureItem::SigModule(ident, declared, _) => {
                    if let ModuleType::MtySignature(items) = &declared.md_type {
                        inside.push(items.clone());
                    }
                    env.add_module(*ident, declared.clone());
                }
                _ => {}
            }
        }
    };
    declared(published, &mut inside);
    while let Some(items) = inside.pop() {
        declared(&items, &mut inside);
    }
}
