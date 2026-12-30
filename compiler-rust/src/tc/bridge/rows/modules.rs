//! The modules of a unit: a structure is made as the unit is, on a stack of its own
//! ([`Place`]), and bound once the ones in it are (R5c, CHECKER_REWRITE.md 10.24).

use super::super::super::scope::{Binder, TableId};
use super::super::super::unit::Items;
use super::super::super::walk::Bound;
use super::{ItemDesc, TypedItem, item_loc, signature, structure, text};
use crate::ident::Ident;
use crate::parse_arena::ParseArena;
use crate::parser::ast::{self, ModuleExprDesc as Parsed, SignatureItemDesc, StructureItemDesc};
use crate::types::decl::{ModuleType, Signature, SignatureItem};
use crate::types::env::Env;
use crate::types::includemod::shown_items_coercion;
use crate::types::path::Path;
use crate::types::typecore::TypeCheckContext;
use crate::types::typedtree::{
    self, EnvRef, ModuleBinding, ModuleExpr, ModuleExprDesc, ModuleTypeConstraint, ModuleTypeDesc,
    TypedModuleDeclaration,
};
use std::sync::Arc;

/// Where the tree is in one structure of the unit, or in the unit itself.
pub(super) struct Place<'a> {
    /// Its syntax (`Ended::structures`), `NONE` for the unit.
    pub(super) node: u32,
    /// Its members, `None` for the unit, whose scope is open.
    pub(super) table: Option<TableId>,
    /// A module of `%%private(..)`: nothing of it is published.
    pub(super) private: bool,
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
    /// How many of them exist at run time and are not hidden.
    runtime: i32,
}

impl<'a> Place<'a> {
    pub(super) fn new(
        (node, table): (u32, Option<TableId>),
        items: Items<'a>,
        rows: Bound<'a>,
        published: Signature,
    ) -> Place<'a> {
        Place {
            node,
            table,
            private: false,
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

    /// `binder`, a value, an exception or a module, is a member of this structure. A path has
    /// the place of a member among those it can lead to, so the caller leaves out a value that
    /// a later one of its name hides and a module of `%%private(..)`. O(1).
    pub(super) fn member(&mut self, binder: Binder, members: &mut Vec<(Binder, i32)>) {
        members.push((binder, self.runtime));
        self.runtime += 1;
    }

    /// The next item of the publication, when it wrote the one the tree is at: `shown` is the
    /// answer of `publication::is_member`, by which it chose too. Nothing is found by a name or
    /// by a stamp. O(1).
    pub(super) fn publishes(&mut self, shown: bool) -> Option<SignatureItem> {
        (shown && !self.private).then(|| self.published.next().expect("a member is published"))
    }

    /// The type of the module that is the last of `signature`. O(1).
    pub(super) fn module_type(&self) -> &ModuleType {
        let Some(SignatureItem::SigModule(_, declared, _)) = self.signature.last() else {
            unreachable!("the items of a publication are in their order")
        };
        &declared.md_type
    }

    /// The syntax of the module of the item before `at`, which is made; `nested` are before
    /// it. O(1).
    pub(super) fn end_module(&mut self, nested: usize) -> Syntax<'a> {
        self.made.push(TypedItem {
            desc: ItemDesc::Module(nested as u32),
            loc: item_loc(self.items, self.at - 1),
        });
        match self.items {
            Items::Implementation(items) => {
                if let StructureItemDesc::Pstr_module(syntax) = &items[self.at - 1].pstr_desc {
                    return Syntax::Bound(syntax);
                }
            }
            Items::Interface(items) => {
                if let SignatureItemDesc::Psig_module(syntax) = &items[self.at - 1].psig_desc {
                    return Syntax::Declared(syntax);
                }
            }
        }
        unreachable!("the item is a module")
    }
}

/// The module of an item of an implementation, or of an interface.
#[derive(Clone, Copy)]
pub(super) enum Syntax<'a> {
    Bound(&'a ast::ModuleBinding),
    Declared(&'a ast::ModuleDeclaration),
}

/// The same in the tree.
pub(crate) enum Module {
    Bound(ModuleBinding),
    Declared(TypedModuleDeclaration),
}

/// A module of the unit that has ended.
pub(super) struct Nested<'a> {
    pub(super) syntax: Syntax<'a>,
    pub(super) ident: Ident,
    /// Without the values that a later one of their name hides.
    pub(super) module_type: ModuleType,
    pub(super) body: Body,
}

pub(super) enum Body {
    Structure(Vec<TypedItem>, Signature),
    Alias(Path),
}

/// The modules of the unit as today's checker binds them, by their place in `nested`,
/// where those in a module come before it. `env` is the environment of the tree, and `stored` its
/// place in the context. [`structure`] of each, and of one with a hidden value 1 step more an
/// item (`shown_items_coercion`).
pub(super) fn bindings(
    check: &mut TypeCheckContext<'_>,
    arena: &ParseArena,
    nested: Vec<Nested<'_>>,
    (env, stored): (&Env, EnvRef),
) -> Vec<Option<Module>> {
    let mut bindings = Vec::with_capacity(nested.len());
    for module in nested {
        #[cfg(test)]
        crate::tc::steps::tick();
        let syntax = match module.syntax {
            Syntax::Bound(syntax) => syntax,
            Syntax::Declared(syntax) => {
                let made = declared(check, arena, syntax, module, &mut bindings);
                bindings.push(Some(Module::Declared(made)));
                continue;
            }
        };
        let expression = arena.get_mod_expr(syntax.pmb_expr);
        // GenType follows an alias in it (compiler/gentype/TranslateStructure.ml:174-183).
        // Today's is the one before the binding (compiler/ml/typemod.ml:1271), this one has all
        // of the unit: an identifier is found by its stamp, so a later module of the name of the
        // one the alias stands for is another.
        let mod_env = match module.body {
            Body::Alias(_) => stored,
            Body::Structure(..) => EnvRef::NONE,
        };
        let mut hiding = None;
        let mod_desc = match (module.body, &expression.pmod_desc) {
            (Body::Structure(items, signature), Parsed::Pmod_structure(_)) => {
                if let ModuleType::MtySignature(shown) = &module.module_type
                    && shown.len() < signature.len()
                {
                    let coercion = shown_items_coercion(&signature, shown);
                    let coercion = coercion.expect("those shown are among all");
                    hiding = Some((coercion, signature.clone()));
                }
                let made = structure(check, items, &mut bindings, signature, env);
                ModuleExprDesc::Tmod_structure(made)
            }
            (Body::Alias(path), Parsed::Pmod_ident(lid)) => ModuleExprDesc::Tmod_ident(path, *lid),
            _ => unreachable!("the publication says what the syntax does"),
        };
        let mut made = ModuleExpr {
            mod_desc,
            mod_loc: expression.pmod_loc,
            mod_type: module.module_type,
            mod_env,
            mod_attributes: expression.pmod_attributes.clone(),
        };
        // `wrap_constraint` (compiler/ml/typemod.ml:1244, 1311-1315): there whenever a value
        // is hidden, also when the coercion is none because all of those are externals.
        // The type of the expression inside has the hidden values too. No reader looks at
        // it: GenType, Lambda and the analysis go into the structure or take the type of the
        // constraint. It is in the `.cmt` file, which other tools read.
        if let Some((coercion, whole)) = hiding {
            let shown = made.mod_type.clone();
            made.mod_type = ModuleType::MtySignature(Arc::new(whole));
            made = ModuleExpr {
                mod_loc: made.mod_loc,
                mod_type: shown.clone(),
                mod_desc: ModuleExprDesc::Tmod_constraint(
                    check.typed.push_module_expr(made),
                    shown,
                    ModuleTypeConstraint::Tmodtype_implicit,
                    coercion,
                ),
                mod_env,
                mod_attributes: ast::Attributes::EMPTY,
            };
        }
        bindings.push(Some(Module::Bound(ModuleBinding {
            mb_id: module.ident,
            mb_name: text(arena, syntax.pmb_name),
            mb_expr: check.typed.push_module_expr(made),
            mb_attributes: syntax.pmb_attributes.clone(),
            mb_loc: syntax.pmb_loc,
        })));
    }
    bindings
}

/// `module M: {..}` or `module M = N` of an interface. As [`bindings`] of one.
fn declared(
    check: &mut TypeCheckContext<'_>,
    arena: &ParseArena,
    syntax: &ast::ModuleDeclaration,
    module: Nested<'_>,
    bindings: &mut [Option<Module>],
) -> TypedModuleDeclaration {
    let written = arena.get_mod_type(syntax.pmd_type);
    let mty_desc = match (module.body, &written.pmty_desc) {
        (Body::Structure(items, _), ast::ModuleTypeDesc::Pmty_signature(_)) => {
            ModuleTypeDesc::Tmty_signature(signature(&mut check.typed, items, bindings))
        }
        (Body::Alias(path), ast::ModuleTypeDesc::Pmty_alias(lid)) => {
            ModuleTypeDesc::Tmty_alias(path, *lid)
        }
        _ => unreachable!("the publication says what the syntax does"),
    };
    let made = typedtree::ModuleType {
        mty_desc,
        mty_type: module.module_type,
        mty_env: EnvRef::NONE,
        mty_loc: written.pmty_loc,
        // For the dump of the tree and the `.cmti` file: no part of the compiler reads them.
        mty_attributes: written.pmty_attributes.clone(),
    };
    TypedModuleDeclaration {
        md_id: module.ident,
        md_name: text(arena, syntax.pmd_name),
        md_type: check.typed.push_module_type(made),
        md_attributes: syntax.pmd_attributes.clone(),
        md_loc: syntax.pmd_loc,
    }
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
