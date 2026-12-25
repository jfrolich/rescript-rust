//! The typed tree of a checked unit, as the rest of today's compile reads it (R5c,
//! CHECKER_REWRITE.md 10.24, decisions 160 and 164 to 169). Syntax comes from the
//! parse tree, facts from the worker, declarations from the publication.

mod builder;
mod derived;
mod expressions;
mod patterns;

use self::builder::Builder;
use super::super::names::READ;
use super::super::scope::{BinderKind, Scopes};
use super::super::segment::{ExtraDescriptor, Segment};
use super::super::unit::{Checked, Item, Items, Unit, exported};
use super::members::external;
use super::to_old::own_signature;
use super::types::Types;
use crate::binary_ast::derive::plan::DerivedIdx;
use crate::parse_arena::{LocIdx, Located, ParseArena};
use crate::parser::ast::{self, RecFlag};
use crate::types::asttypes;
use crate::types::decl::{
    ConstructorArguments, Signature, SignatureItem, TypeDeclaration, TypeKind, ValueDescription,
    ValueKind,
};
use crate::types::env::Env;
use crate::types::path::Path;
use crate::types::type_expr::TypeExprRef;
use crate::types::typecore::TypeCheckContext;
use crate::types::typedtree::{
    EnvRef, Structure, StructureItem, StructureItemDesc, TCoreTypeIdx, TExprIdx, TVbList,
    TypedArena, TypedConstructorArguments, TypedConstructorDeclaration, TypedCoreType,
    TypedCoreTypeDesc, TypedLabelDeclaration, TypedSignature, TypedSignatureItem,
    TypedSignatureItemDesc, TypedTypeDeclaration, TypedTypeKind, TypedValueDescription,
};
use crate::types::typemod::{include_external_as_value, primitive_description_from_value_decl};

/// What today's checker gives for a unit.
pub(crate) trait Tree: Sized {
    /// `items` are those of the unit, `signature` what they declare in their order,
    /// one that a later one hides too; `env` is the environment after them.
    fn new(
        check: &mut TypeCheckContext<'_>,
        items: Vec<TypedItem>,
        signature: Signature,
        env: Env,
    ) -> Self;
}

/// An item of either kind of unit.
pub(crate) struct TypedItem {
    desc: ItemDesc,
    loc: LocIdx,
}

enum ItemDesc {
    Types(RecFlag, Vec<TypedTypeDeclaration>),
    Value(TypedValueDescription),
    /// An external of a relative path, its description, and the value it is to the items
    /// after it and to other units (decision 182).
    Included(TypedValueDescription, ValueDescription, SignatureItem),
    Let(RecFlag, TVbList),
    Derived(DerivedIdx),
    Evaluated(TExprIdx, ast::Attributes),
    Attribute(ast::Attribute),
}

impl Tree for (Structure, Env) {
    fn new(
        check: &mut TypeCheckContext<'_>,
        items: Vec<TypedItem>,
        signature: Signature,
        env: Env,
    ) -> Self {
        let mut typed = Vec::with_capacity(items.len());
        for item in items {
            typed.push(StructureItem {
                str_desc: match item.desc {
                    ItemDesc::Types(recursive, types) => {
                        StructureItemDesc::Tstr_type(recursive, types)
                    }
                    ItemDesc::Value(value) => {
                        StructureItemDesc::Tstr_primitive(check.typed.push_value_description(value))
                    }
                    ItemDesc::Included(external, declared, value) => {
                        let inner = SignatureItem::SigValue(external.val_id, declared);
                        let external = check.typed.push_value_description(external);
                        let item = StructureItem {
                            str_desc: StructureItemDesc::Tstr_primitive(external),
                            str_loc: item.loc,
                            str_env: EnvRef(0),
                        };
                        let include =
                            include_external_as_value(check, &env, item, vec![inner], value);
                        typed.push(include.expect("a value has its own type"));
                        continue;
                    }
                    ItemDesc::Let(recursive, bindings) => {
                        StructureItemDesc::Tstr_value(recursive, bindings)
                    }
                    ItemDesc::Derived(idx) => StructureItemDesc::Tstr_derived(idx),
                    ItemDesc::Evaluated(expression, attributes) => {
                        StructureItemDesc::Tstr_eval(expression, attributes)
                    }
                    ItemDesc::Attribute(attribute) => StructureItemDesc::Tstr_attribute(attribute),
                },
                str_loc: item.loc,
                str_env: EnvRef(0),
            });
        }
        let structure = Structure {
            str_items: check.typed.push_structure_items(typed),
            str_type: signature,
            str_final_env: EnvRef(0),
        };
        (structure, env)
    }
}

impl Tree for TypedSignature {
    fn new(check: &mut TypeCheckContext<'_>, items: Vec<TypedItem>, _: Signature, _: Env) -> Self {
        let arena = &mut check.typed;
        let mut typed = Vec::with_capacity(items.len());
        for item in items {
            typed.push(TypedSignatureItem {
                sig_desc: match item.desc {
                    ItemDesc::Types(recursive, mut types) => {
                        // Today's checker writes the path of a type an interface declares,
                        // and none for one of an implementation; it is in the fingerprint.
                        for declared in &mut types {
                            declared.typ_type.type_path = Some(Path::pident(declared.typ_id));
                        }
                        TypedSignatureItemDesc::Tsig_type(recursive, types)
                    }
                    ItemDesc::Value(value) => {
                        TypedSignatureItemDesc::Tsig_value(arena.push_value_description(value))
                    }
                    ItemDesc::Attribute(attribute) => {
                        TypedSignatureItemDesc::Tsig_attribute(attribute)
                    }
                    ItemDesc::Let(..)
                    | ItemDesc::Derived(_)
                    | ItemDesc::Evaluated(..)
                    | ItemDesc::Included(..) => {
                        unreachable!("an interface has no expression and no `include`")
                    }
                },
                sig_env: EnvRef(0),
                sig_loc: item.loc,
            });
        }
        TypedSignature {
            sig_items: arena.push_signature_items(typed),
        }
    }
}

/// Whether the unit is compiled from its rows, asked before anything of it is made:
/// [`tree`] cannot decline. A unit with a warning is not (decision 162), nor is one with
/// a module or an `open`, whose items and expressions have no tree here, or with a
/// polymorphic variant, an object, a coercion or a pattern `...t`: [`tree`] has no form
/// for them yet. `Checked::report`, and one comparison a descriptor of the unit's types.
pub(crate) fn has_tree(checked: &Checked<'_>, unit: &Unit<'_>) -> bool {
    let plain = |extra: &ExtraDescriptor| {
        matches!(extra, ExtraDescriptor::Poly | ExtraDescriptor::Univar(_))
    };
    !checked.w.modules
        && !checked.w.rows.formless
        && checked.c.extras.descriptors.iter().all(plain)
        && checked
            .report(unit)
            .is_ok_and(|warnings| warnings.is_empty())
}

/// The tree of the unit held, for which [`has_tree`] said yes, and `segment` its
/// publication. `env` is the environment the unit starts with. `check` is a context whose
/// identifiers start at `types::next_stamp`. The units the unit read are loaded in it
/// as well (decision 165).
///
/// Cost: `own_signature`; 1 step an item, a declaration, a member and a type of one, and a
/// value; [`Builder::expression`] of each body; a unit read is one lookup.
pub(crate) fn tree<T: Tree>(
    checked: &mut Checked<'_>,
    unit: &Unit<'_>,
    segment: &Segment,
    check: &mut TypeCheckContext<'_>,
    mut env: Env,
) -> T {
    let ctx = check.type_ctx;
    load_units(&checked.scopes, check);
    let published = own_signature(segment, ctx);
    for item in &published {
        if let SignatureItem::SigType(ident, declared, _) = item {
            env.add_type(*ident, declared.clone());
        }
    }
    let mut published = published.into_iter();
    let mut signature = Vec::with_capacity(published.len());
    let mut items = Vec::with_capacity(unit.items.len());
    let split = Types::split(checked.worker(), ctx);
    let held = split.1;
    let (typed, loaded) = (&mut check.typed, &mut check.persistent_env);
    let mut builder = Builder::new(split, ctx, typed, unit.arena, &env, loaded);
    let (mut ends, mut arities) = (held.w.item_ends.iter(), held.w.arities.iter());
    // The values of the items before, in `WalkState::exports`.
    let mut bound = 0;
    for at in 0..unit.items.len() {
        #[cfg(test)]
        crate::tc::steps::tick();
        let loc = item_loc(unit.items, at);
        let desc = match unit.items.item(unit.arena, at) {
            Item::Types(recursive, trees) => {
                let mut declarations = Vec::with_capacity(trees.len());
                for tree in trees {
                    let item = published.next().expect("a type is published");
                    let SignatureItem::SigType(ident, declared, _) = &item else {
                        unreachable!("the items of a publication are in their order")
                    };
                    let typed = declaration(builder.typed, unit.arena, tree, *ident, declared);
                    declarations.push(typed);
                    signature.push(item);
                }
                let recursive = match recursive {
                    true => RecFlag::Recursive,
                    false => RecFlag::Nonrecursive,
                };
                ItemDesc::Types(recursive, declarations)
            }
            Item::Declared(tree, _) => {
                let end = *ends.next().expect("a row an item") as usize;
                bound = end;
                let binder = held.w.exports[end - 1];
                let binders = &held.scopes.binders;
                let at = binder.0 as usize;
                let arity = (binders.kind[at] == BinderKind::External)
                    .then(|| *arities.next().expect("a row an external"));
                let item = match exported(held.scopes, binder) {
                    Some(_) => published.next().expect("a value is published"),
                    // Decision 169.
                    None => {
                        let ty = held.w.schemes[binders.payload[at] as usize].ty;
                        let value = match arity {
                            Some(arity) => {
                                external(&mut builder.types, unit.arena, tree, ty, arity)
                            }
                            None => regular(builder.types.convert(ty)),
                        };
                        SignatureItem::SigValue(builder.types.ident(binder), value)
                    }
                };
                let SignatureItem::SigValue(ident, value) = &item else {
                    unreachable!("the items of a publication are in their order")
                };
                if arity.is_some() {
                    builder.declare(binder, value);
                }
                let included = matches!(unit.items, Items::Implementation(_))
                    && binders.kind[at] == BinderKind::RelativeExternal;
                // Today's checker makes the external first and the value second; nothing
                // but the lowering of the item sees the external.
                let external = included.then(|| {
                    let prim = tree.pval_prim.as_ref().expect("an external");
                    let ty = value.val_type;
                    let prim = primitive_description_from_value_decl(
                        unit.arena,
                        ctx,
                        &env,
                        prim,
                        tree.pval_type,
                        ty,
                    );
                    let declared = ValueDescription {
                        val_kind: ValueKind::ValPrim(std::sync::Arc::new(prim)),
                        ..value.clone()
                    };
                    (ctx.create_ident(ident.name()), declared)
                });
                let typed = TypedValueDescription {
                    val_id: external.as_ref().map_or(*ident, |external| external.0),
                    val_name: text(unit.arena, tree.pval_name),
                    val_desc: core_type(builder.typed, value.val_type),
                    val_prim: tree.pval_prim.clone(),
                    val_kind: external
                        .as_ref()
                        .map_or(&value.val_kind, |it| &it.1.val_kind)
                        .clone(),
                    val_loc: tree.pval_loc,
                    val_attributes: crate::ast_jsx_component::description_attributes(
                        unit.arena, tree,
                    ),
                };
                let desc = match external {
                    Some((_, declared)) => ItemDesc::Included(typed, declared, item.clone()),
                    None => ItemDesc::Value(typed),
                };
                signature.push(item);
                desc
            }
            Item::Nothing => ItemDesc::Attribute(attribute(unit.items, at).clone()),
            item @ (Item::Values(..) | Item::Derived(_)) => {
                let end = *ends.next().expect("a row an item") as usize;
                for &binder in &held.w.exports[bound..end] {
                    signature.push(match exported(held.scopes, binder) {
                        Some(_) => published.next().expect("a value is published"),
                        None => {
                            let scheme = held.scopes.binders.payload[binder.0 as usize];
                            let ty = held.w.schemes[scheme as usize].ty;
                            let value = regular(builder.types.convert(ty));
                            SignatureItem::SigValue(builder.types.ident(binder), value)
                        }
                    });
                }
                bound = end;
                match item {
                    Item::Values(recursive, bindings) => {
                        ItemDesc::Let(recursive, builder.items(bindings))
                    }
                    Item::Derived(idx) => {
                        builder.derived(idx);
                        ItemDesc::Derived(idx)
                    }
                    _ => unreachable!("the arm's pattern"),
                }
            }
            Item::Evaluated(expression, attributes) => {
                ItemDesc::Evaluated(builder.expression(expression), attributes.clone())
            }
            Item::Module(_) | Item::Open(_) => unreachable!("`has_tree`"),
            Item::Declined(reason) => unreachable!("{reason:?} declined the unit"),
        };
        items.push(TypedItem { desc, loc });
    }
    assert!(
        published.next().is_none(),
        "every published item has its own"
    );
    drop(builder);
    T::new(check, items, signature, env)
}

/// Load the units whose interface the unit read, as the lookups of today's checker
/// do, for `PersistentEnv::loaded_units` (decision 165). One lookup a unit.
fn load_units(scopes: &Scopes, check: &mut TypeCheckContext<'_>) {
    let ctx = check.type_ctx;
    let Some(units) = &mut check.persistent_env else {
        return;
    };
    for &unit in &scopes.read_units {
        #[cfg(test)]
        crate::tc::steps::tick();
        if scopes.unit_read[unit as usize] & READ != 0 {
            let name = scopes.names.text(scopes.units[unit as usize].name);
            let found = units.find_pers_struct(name, ctx);
            debug_assert!(found.is_some(), "{name} was read");
        }
    }
}

fn item_loc(items: Items<'_>, at: usize) -> LocIdx {
    match items {
        Items::Implementation(items) => items[at].pstr_loc,
        Items::Interface(items) => items[at].psig_loc,
    }
}

/// The attribute that an item is.
fn attribute(items: Items<'_>, at: usize) -> &ast::Attribute {
    match items {
        Items::Implementation(items) => match &items[at].pstr_desc {
            ast::StructureItemDesc::Pstr_attribute(attribute) => attribute,
            other => unreachable!("{other:?} says something"),
        },
        Items::Interface(items) => match &items[at].psig_desc {
            ast::SignatureItemDesc::Psig_attribute(attribute) => attribute,
            other => unreachable!("{other:?} says something"),
        },
    }
}

fn text(arena: &ParseArena, name: ast::StringLoc) -> Located<String> {
    Located {
        txt: arena.get_string(name.txt).to_string(),
        loc: name.loc,
    }
}

/// A value of an interface that a later one of its name hides.
fn regular(ty: TypeExprRef) -> ValueDescription {
    ValueDescription {
        val_type: ty,
        val_kind: crate::types::decl::ValueKind::ValReg,
        // Nobody reads the three of a hidden value.
        val_loc: crate::types::DeclLoc::none(),
        val_attributes: Default::default(),
        val_path: None,
    }
}

/// A written type as the rest of the compile reads it: its type, of which the item reads
/// are made. How it is written is read by GenType and the printers of the typed tree only,
/// and a unit one of them asks for takes the old road.
fn core_type(arena: &mut TypedArena, ty: TypeExprRef) -> TCoreTypeIdx {
    #[cfg(test)]
    crate::tc::steps::tick();
    arena.push_core_type(TypedCoreType {
        ctyp_desc: TypedCoreTypeDesc::Ttyp_var(None),
        ctyp_type: ty,
        ctyp_env: EnvRef(0),
        ctyp_loc: LocIdx(0),
        ctyp_attributes: ast::Attributes::EMPTY,
    })
}

/// A declaration with the types it is made of. 1 step a member and a type.
fn declaration(
    arena: &mut TypedArena,
    parsed: &ParseArena,
    tree: &ast::TypeDeclaration,
    ident: crate::ident::Ident,
    declared: &TypeDeclaration,
) -> TypedTypeDeclaration {
    let kind = match &declared.type_kind {
        TypeKind::TypeAbstract => TypedTypeKind::Ttype_abstract,
        TypeKind::TypeOpen => TypedTypeKind::Ttype_open,
        TypeKind::TypeRecord(labels, _) => TypedTypeKind::Ttype_record(typed_labels(arena, labels)),
        TypeKind::TypeVariant(constructors, _) => {
            let mut typed = Vec::with_capacity(constructors.len());
            for constructor in constructors.iter() {
                #[cfg(test)]
                crate::tc::steps::tick();
                typed.push(TypedConstructorDeclaration {
                    cd_id: constructor.cd_id,
                    cd_name: unlocated(constructor.cd_id),
                    cd_runtime_tag: constructor.cd_runtime_tag.clone(),
                    cd_args: match &constructor.cd_args {
                        ConstructorArguments::CstrTuple(args) => {
                            let args: Vec<_> =
                                args.iter().map(|&ty| core_type(arena, ty)).collect();
                            TypedConstructorArguments::Cstr_tuple(arena.push_core_type_list(&args))
                        }
                        ConstructorArguments::CstrRecord(labels) => {
                            TypedConstructorArguments::Cstr_record(typed_labels(arena, labels))
                        }
                    },
                    cd_res: constructor.cd_res.map(|ty| core_type(arena, ty)),
                    cd_loc: LocIdx(0),
                    cd_attributes: ast::Attributes::EMPTY,
                });
            }
            TypedTypeKind::Ttype_variant(typed)
        }
    };
    let params = declared.type_params.iter().zip(&declared.type_variance);
    TypedTypeDeclaration {
        typ_id: ident,
        typ_name: text(parsed, tree.ptype_name),
        typ_params: params
            .map(|(&ty, &variance)| (core_type(arena, ty), variance))
            .collect(),
        typ_type: declared.clone(),
        // The parameters hold what a constraint says of them.
        typ_cstrs: Vec::new(),
        typ_kind: kind,
        typ_private: tree.ptype_private,
        typ_manifest: declared.type_manifest.map(|ty| core_type(arena, ty)),
        typ_loc: tree.ptype_loc,
        typ_attributes: tree.ptype_attributes.clone(),
    }
}

/// The labels of a record. 1 step each and [`core_type`].
fn typed_labels(
    arena: &mut TypedArena,
    labels: &[crate::types::decl::LabelDeclaration],
) -> Vec<TypedLabelDeclaration> {
    let mut typed = Vec::with_capacity(labels.len());
    for label in labels {
        #[cfg(test)]
        crate::tc::steps::tick();
        typed.push(TypedLabelDeclaration {
            ld_id: label.ld_id,
            ld_name: unlocated(label.ld_id),
            ld_runtime_name: label.ld_runtime_name.clone(),
            ld_mutable: match label.ld_mutable {
                asttypes::MutableFlag::Mutable => ast::MutableFlag::Mutable,
                asttypes::MutableFlag::Immutable => ast::MutableFlag::Immutable,
            },
            ld_optional: label.ld_optional,
            ld_type: core_type(arena, label.ld_type),
            ld_loc: LocIdx(0),
            ld_attributes: ast::Attributes::EMPTY,
            ld_types_attributes: None,
        });
    }
    typed
}

/// The name of a member; where it is written only GenType and the printers read.
fn unlocated(ident: crate::ident::Ident) -> Located<String> {
    Located {
        txt: ident.name().to_string(),
        loc: LocIdx(0),
    }
}
