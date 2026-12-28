//! The typed tree of a checked unit, as the rest of today's compile reads it (R5c,
//! CHECKER_REWRITE.md 10.24, decisions 160 and 164 to 169). Syntax comes from the
//! parse tree, facts from the worker, declarations from the publication.

mod builder;
mod cases;
mod derived;
mod dict;
pub(in crate::tc) mod exceptions;
mod expressions;
mod loops;
mod modules;
mod patterns;
mod promises;
mod raw;
mod spreads;
mod tags;
mod templates;
mod written;

use self::builder::Builder;
use self::modules::{Body, Nested, Place};
use super::super::decl::is_fixed;
use super::super::graph::NONE;
use super::super::include::{How, Includes};
use super::super::names::READ;
use super::super::publication::is_member;
use super::super::scope::{Binder, BinderKind, HIDDEN, Scopes, TableId};
use super::super::segment::Segment;
use super::super::unit::{Checked, Items, Unit};
use super::forms::{self, Form, ItemForm, Missing, asked};
use super::members::external;
use super::to_old::own_signature;
use super::types::Types;
use crate::binary_ast::derive::plan::DerivedIdx;
use crate::ident::Ident;
use crate::parse_arena::{ExprIdx, LidentIdx, LocIdx, Located, ParseArena, SHARED_EXPRESSION_BASE};
use crate::parser::ast::{self, RecFlag};
use crate::types::Variance;
use crate::types::asttypes;
use crate::types::context::TypeContext;
use crate::types::decl::{
    ConstructorArguments, ModuleType, Signature, SignatureItem, TypeDeclaration, TypeKind,
    ValueDescription, ValueKind,
};
use crate::types::env::Env;
use crate::types::includemod::simplify_signature;
use crate::types::path::{NOPOS, Path};
use crate::types::type_expr::TypeExprRef;
use crate::types::typecore::TypeCheckContext;
use crate::types::typedtree::{
    EnvRef, ModuleBinding, ModuleCoercion, OpenDeclaration, PrimitiveCoercion, Structure,
    StructureItem, StructureItemDesc, TCoreTypeIdx, TExprIdx, TExtIdx, TVbList, TypedArena,
    TypedConstructorArguments, TypedConstructorDeclaration, TypedCoreType, TypedCoreTypeDesc,
    TypedLabelDeclaration, TypedSignature, TypedSignatureItem, TypedSignatureItemDesc,
    TypedTypeDeclaration, TypedTypeKind, TypedValueDescription,
};
use crate::types::typemod::{include_external_as_value, primitive_description_from_value_decl};
use std::sync::Arc;

/// What today's checker gives for a unit.
pub(crate) trait Tree: Sized {
    /// `items` are those of the unit, `signature` what they declare in their order,
    /// one that a later one hides too; `env` is the environment after them. `modules` are
    /// the bindings `ItemDesc::Module` names, each taken once.
    fn new(
        check: &mut TypeCheckContext<'_>,
        items: Vec<TypedItem>,
        modules: &mut [Option<ModuleBinding>],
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
    Open(OpenDeclaration),
    /// The next of the bindings `modules::bindings` made.
    Module(u32),
    Exception(TExtIdx),
    Attribute(ast::Attribute),
}

impl Tree for (Structure, Env) {
    fn new(
        check: &mut TypeCheckContext<'_>,
        items: Vec<TypedItem>,
        modules: &mut [Option<ModuleBinding>],
        signature: Signature,
        env: Env,
    ) -> Self {
        (structure(check, items, modules, signature, &env), env)
    }
}

/// A structure of its items. 1 step an item was counted when it was made.
fn structure(
    check: &mut TypeCheckContext<'_>,
    items: Vec<TypedItem>,
    modules: &mut [Option<ModuleBinding>],
    signature: Signature,
    env: &Env,
) -> Structure {
    let mut typed = Vec::with_capacity(items.len());
    // The lowering reads it of `exception F = E`.
    let environment = check.type_ctx.store_typed_env(env);
    for item in items {
        typed.push(StructureItem {
            str_desc: match item.desc {
                ItemDesc::Types(recursive, types) => StructureItemDesc::Tstr_type(recursive, types),
                ItemDesc::Value(value) => {
                    StructureItemDesc::Tstr_primitive(check.typed.push_value_description(value))
                }
                ItemDesc::Included(external, declared, value) => {
                    let inner = SignatureItem::SigValue(external.val_id, declared);
                    let external = check.typed.push_value_description(external);
                    let item = StructureItem {
                        str_desc: StructureItemDesc::Tstr_primitive(external),
                        str_loc: item.loc,
                        str_env: EnvRef::NONE,
                    };
                    let include = include_external_as_value(check, env, item, vec![inner], value);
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
                ItemDesc::Open(open) => StructureItemDesc::Tstr_open(open),
                ItemDesc::Exception(declared) => StructureItemDesc::Tstr_exception(declared),
                ItemDesc::Module(at) => StructureItemDesc::Tstr_module(
                    modules[at as usize].take().expect("a module is one item"),
                ),
                ItemDesc::Attribute(attribute) => StructureItemDesc::Tstr_attribute(attribute),
            },
            str_loc: item.loc,
            str_env: environment,
        });
    }
    Structure {
        str_items: check.typed.push_structure_items(typed),
        str_type: signature,
        str_final_env: EnvRef::NONE,
    }
}

impl Tree for TypedSignature {
    fn new(
        check: &mut TypeCheckContext<'_>,
        items: Vec<TypedItem>,
        _: &mut [Option<ModuleBinding>],
        _: Signature,
        _: Env,
    ) -> Self {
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
                    ItemDesc::Open(open) => TypedSignatureItemDesc::Tsig_open(open),
                    ItemDesc::Exception(declared) => {
                        TypedSignatureItemDesc::Tsig_exception(declared)
                    }
                    ItemDesc::Attribute(attribute) => {
                        TypedSignatureItemDesc::Tsig_attribute(attribute)
                    }
                    ItemDesc::Let(..)
                    | ItemDesc::Derived(_)
                    | ItemDesc::Evaluated(..)
                    | ItemDesc::Module(_)
                    | ItemDesc::Included(..) => {
                        unreachable!("an interface with one of these is declined")
                    }
                },
                sig_env: EnvRef::NONE,
                sig_loc: item.loc,
            });
        }
        TypedSignature {
            sig_items: arena.push_signature_items(typed),
        }
    }
}

/// Why the unit is not compiled from its rows, or `None` when it is; asked before anything
/// of it is made, since [`tree`] cannot decline (decision 162). Every item, those of the
/// modules too, every node
/// the walk left, every pattern and every descriptor of its types is put to [`forms`], whose
/// answers [`tree`] is built from. 1 step each, one load of the syntax for an expression,
/// `Publisher::names_all` and `Checked::report`.
pub(crate) fn missing(checked: &mut Checked<'_>, unit: &Unit<'_>) -> Option<Missing> {
    #[cfg(test)]
    let tick = crate::tc::steps::tick;
    #[cfg(not(test))]
    let tick = || ();
    // `Checked::publish` refuses it, and [`tree`] needs the segment.
    if checked.w.unpublished {
        return Some(Missing::LocalModule);
    }
    let ended = &checked.w.ended.structures;
    for node in std::iter::once(NONE).chain(ended.iter().map(|row| row.node)) {
        let items = unit.items.inside(unit.arena, node);
        for at in 0..items.len() {
            tick();
            if let Err(missing) = forms::item(unit.arena, items.item(unit.arena, at)) {
                return Some(missing);
            }
        }
    }
    if let Some(missing) = exceptions::missing(&checked.scopes, &checked.decls, &checked.st.foreign)
    {
        return Some(missing);
    }
    let rows = &checked.w.rows;
    let own = rows.exprs.iter().zip(0..);
    let shared = rows.shared.iter().zip(SHARED_EXPRESSION_BASE..);
    let mut promises = false;
    for (row, node) in own.chain(shared) {
        tick();
        // Not left: the syntax of a rewrite, which has nodes of its own.
        if row.ty.0 == NONE {
            continue;
        }
        let expression = unit.arena.get_expanded_expr(ExprIdx(node));
        match forms::expression(unit.arena, &expression.pexp_desc) {
            Ok(Form::Await(_)) => promises = true,
            Ok(Form::Function(fun)) => promises |= fun.is_async,
            Ok(_) => {}
            Err(missing) => return Some(missing),
        }
    }
    if promises && !promises::known(&checked.scopes) {
        return Some(Missing::Async);
    }
    for &pat in &checked.w.pats.rows {
        tick();
        if let Err(missing) = forms::pattern(pat) {
            return Some(missing);
        }
    }
    for &extra in &checked.c.extras.descriptors {
        tick();
        if let Err(missing) = forms::descriptor(extra) {
            return Some(missing);
        }
    }
    // What the syntax and the patterns do not tell.
    if rows.unbridged {
        return Some(Missing::Unbridged);
    }
    let worker = checked.worker();
    if !(worker.publisher).names_all(&worker.scopes, &worker.st.foreign) {
        return Some(Missing::Unnamed);
    }
    match checked.report(unit) {
        Ok(warnings) if warnings.is_empty() => None,
        _ => Some(Missing::Warning),
    }
}

/// The tree of the unit held, for which [`missing`] said `None`, and what makes its
/// interface of it when it has one ([`coercion`]). `segment` is its publication. `env` is
/// the environment of the predefined types: nothing is looked up by name, so nothing is
/// opened (decision 179). `check` is a context whose
/// identifiers start at `types::next_stamp`. The units the unit read are loaded in it
/// as well (decision 165).
///
/// `written`: GenType reads how the declarations and the externals are written
/// ([`Builder::written_type`]).
///
/// The types of other units the source names go to `check` beside the tree
/// (`TypeCheckContext::named_types`): a node has one type, so the tree does not keep each.
///
/// Cost: `own_signature`; `Types::named`; 1 step an item, a declaration, a member and a type of one, and a
/// value; [`Builder::expression`] of each body; a unit read is one lookup.
pub(crate) fn tree<T: Tree>(
    checked: &mut Checked<'_>,
    unit: &Unit<'_>,
    segment: &Segment,
    check: &mut TypeCheckContext<'_>,
    mut env: Env,
    written: bool,
) -> (T, Option<ModuleCoercion>) {
    let ctx = check.type_ctx;
    // A type the bridge makes itself has the level of one it converts (`types::level`).
    ctx.init_def(ctx.current_stamp());
    load_units(&checked.scopes, check);
    check.command_line_opens = command_line_opens(&checked.scopes, unit);
    let published = own_signature(segment, checked.publisher.row_types(), ctx);
    modules::declare(&published, &mut env);
    let mut split = Types::split(checked.worker(), ctx);
    if written {
        split.0.place();
    }
    let held = split.1;
    let mut builder = Builder::new(split, ctx, &mut check.typed, unit.arena, &env);
    builder.name_exception_records();
    let mut place = Place::new((NONE, None), unit.items, held.w.bound(NONE), published);
    // Those around it, and those that have ended, a module after the ones in it.
    let mut around: Vec<Place<'_>> = Vec::new();
    let mut nested: Vec<Nested<'_>> = Vec::new();
    // The values and the modules of `place` and of those around it, for
    // `Builder::end_member`.
    let mut members: Vec<(Binder, i32)> = Vec::new();
    // In the order of the walk, those of expressions too.
    let mut opens = held.scopes.opens.iter();
    // The externals of the unit itself, by binder, with their place in its signature and in
    // the source.
    let mut externals = Vec::new();
    loop {
        #[cfg(test)]
        crate::tc::steps::tick();
        if place.at == place.items.len() {
            assert!(
                place.published.next().is_none(),
                "every published item has its own"
            );
            let Some(mut outer) = around.pop() else { break };
            let module = *outer.modules.next().expect("a binder a module");
            for (binder, position) in members.drain(place.members..) {
                #[cfg(test)]
                crate::tc::steps::tick();
                builder.end_member(binder, module, position);
            }
            let ended = std::mem::replace(&mut place, outer);
            builder.types.enter(place.node);
            let module_type = match ended.private {
                // What the publication gives the others (compiler/ml/typemod.ml:1309).
                true => ModuleType::MtySignature(Arc::new(simplify_signature(&ended.signature))),
                false => place.module_type().clone(),
            };
            let made = Nested {
                syntax: place.end_module(nested.len()),
                ident: builder.types.ident(module),
                module_type,
                body: Body::Structure(ended.made, ended.signature),
            };
            nested.push(made);
            if !ended.private {
                place.member(module, &mut members);
            }
            continue;
        }
        let at = place.at;
        place.at += 1;
        let (items, is_unit) = (place.items, around.is_empty());
        let loc = item_loc(items, at);
        let desc = match asked(forms::item(unit.arena, items.item(unit.arena, at))) {
            ItemForm::Module => {
                let &binder = place.modules.as_slice().first().expect("a binder a module");
                let private = held.scopes.binders.used[binder.0 as usize] & HIDDEN != 0;
                if !private {
                    let item = place.published.next().expect("a module is published");
                    place.signature.push(item);
                }
                match (!private).then(|| place.module_type()) {
                    // A module of `%%private(..)` is an item of the tree and of no signature
                    // (`rescript_hide`, compiler/ml/typemod.ml:1706).
                    inside @ (None | Some(ModuleType::MtySignature(_))) => {
                        let inside = match inside {
                            Some(ModuleType::MtySignature(inside)) => Signature::clone(inside),
                            _ => Signature::new(),
                        };
                        let table = TableId(held.scopes.binders.payload[binder.0 as usize]);
                        let ended = held
                            .w
                            .ended
                            .structures
                            .partition_point(|row| row.table.0 < table.0);
                        let node = held.w.ended.structures[ended].node;
                        let mut inner = Place::new(
                            (node, Some(table)),
                            unit.items.inside(unit.arena, node),
                            held.w.bound(ended as u32),
                            inside,
                        );
                        inner.members = members.len();
                        inner.private = private;
                        builder.types.enter(node);
                        around.push(std::mem::replace(&mut place, inner));
                    }
                    Some(alias @ ModuleType::MtyAlias(_, target)) => {
                        let (module_type, body) = (alias.clone(), Body::Alias(**target));
                        place.modules.next();
                        nested.push(Nested {
                            syntax: place.end_module(nested.len()),
                            ident: builder.types.ident(binder),
                            module_type,
                            body,
                        });
                        place.member(binder, &mut members);
                    }
                    Some(other) => unreachable!("{other:?} of a structure or an alias"),
                }
                continue;
            }
            ItemForm::Types(recursive, trees) => {
                let mut declarations = Vec::with_capacity(trees.len());
                // The `t#row` of the private rows of the group come before it, in its order
                // (compiler/ml/typedecl.ml:1447-1484).
                for tree in trees.iter().filter(|tree| is_fixed(unit.arena, tree)) {
                    let item = place.published.next().expect("a `t#row` is published");
                    declarations.push(builder.row_type(tree, &item, written));
                    place.signature.push(item);
                }
                for tree in trees {
                    let item = place.published.next().expect("a type is published");
                    let SignatureItem::SigType(ident, declared, _) = &item else {
                        unreachable!("the items of a publication are in their order")
                    };
                    let (params, manifest) = if written {
                        (builder.written_params(tree), builder.written_manifest(tree))
                    } else {
                        let made = &mut *builder.typed;
                        let params = core_types(made, &declared.type_params);
                        (params, declared.type_manifest.map(|ty| core_type(made, ty)))
                    };
                    let variances = declared.type_variance.iter().copied();
                    let head = (params.into_iter().zip(variances).collect(), manifest);
                    let spreads = builder.spread_records(tree);
                    let typed = declaration(
                        builder.typed,
                        unit.arena,
                        tree,
                        (*ident, declared),
                        head,
                        &spreads,
                    );
                    declarations.push(typed);
                    place.signature.push(item);
                }
                let recursive = match recursive {
                    true => RecFlag::Recursive,
                    false => RecFlag::Nonrecursive,
                };
                ItemDesc::Types(recursive, declarations)
            }
            ItemForm::Declared(tree) => {
                let end = *place.ends.next().expect("a row an item") as usize;
                place.bound = end;
                let binder = place.exports[end - 1];
                let binders = &held.scopes.binders;
                let at = binder.0 as usize;
                let arity = (binders.kind[at] == BinderKind::External)
                    .then(|| *place.arities.next().expect("a row an external"));
                let shown = is_member(held.scopes, place.table, binder);
                let item = match place.publishes(shown) {
                    Some(item) => item,
                    // Decision 169.
                    None => {
                        let ty = held.w.schemes[binders.payload[at] as usize].ty;
                        let loc = ctx.intern_ast_loc(unit.arena, tree.pval_loc);
                        let value = match arity {
                            Some(arity) => {
                                external(&mut builder.types, unit.arena, tree, ty, arity, loc)
                            }
                            // An external of a relative path: the lowering of the item
                            // puts what it makes at it in the source map.
                            None => ValueDescription {
                                val_loc: loc,
                                ..regular(builder.types.convert(ty))
                            },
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
                match arity {
                    Some(_) if is_unit => externals.push((binder, place.signature.len(), loc)),
                    Some(_) => members.push((binder, NOPOS)),
                    None if shown => place.member(binder, &mut members),
                    None => {}
                }
                let included = matches!(items, Items::Implementation(_))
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
                    val_desc: match written {
                        true => builder.written_type(tree.pval_type),
                        false => core_type(builder.typed, value.val_type),
                    },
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
                place.signature.push(item);
                desc
            }
            ItemForm::Open(open) => {
                let row = opens.find(|row| {
                    #[cfg(test)]
                    crate::tc::steps::tick();
                    row.loc == open.popen_loc.0
                });
                ItemDesc::Open(OpenDeclaration {
                    open_path: builder.open_path(row.expect("the walk opened it").path),
                    open_txt: open.popen_lid,
                    open_override: open.popen_override,
                    open_attributes: open.popen_attributes.clone(),
                })
            }
            ItemForm::Exception(tree) => {
                let &binder = place.extensions.next().expect("a binder an exception");
                let member = held.scopes.binders.payload[binder.0 as usize];
                // One of a module of `%%private(..)` is not published.
                let item = (place.publishes(true))
                    .unwrap_or_else(|| builder.unpublished_exception(binder, member));
                let SignatureItem::SigTypext(ident, declared, _) = &item else {
                    unreachable!("the items of a publication are in their order")
                };
                let desc = builder.extension(tree, *ident, member, declared.clone());
                debug_assert_eq!(*ident, builder.types.ident(binder));
                place.member(binder, &mut members);
                place.signature.push(item);
                ItemDesc::Exception(desc)
            }
            ItemForm::Nothing => ItemDesc::Attribute(attribute(items, at).clone()),
            item @ (ItemForm::Values(..) | ItemForm::Derived(_)) => {
                let end = *place.ends.next().expect("a row an item") as usize;
                for &binder in &place.exports[place.bound..end] {
                    let shown = is_member(held.scopes, place.table, binder);
                    if shown {
                        place.member(binder, &mut members);
                    }
                    let item = match place.publishes(shown) {
                        Some(item) => item,
                        None => {
                            let scheme = held.scopes.binders.payload[binder.0 as usize];
                            let ty = held.w.schemes[scheme as usize].ty;
                            let value = regular(builder.types.convert(ty));
                            SignatureItem::SigValue(builder.types.ident(binder), value)
                        }
                    };
                    place.signature.push(item);
                }
                place.bound = end;
                match item {
                    ItemForm::Values(recursive, bindings) => {
                        ItemDesc::Let(recursive, builder.items(bindings, written))
                    }
                    ItemForm::Derived(idx) => {
                        builder.derived(idx);
                        ItemDesc::Derived(idx)
                    }
                    _ => unreachable!("the arm's pattern"),
                }
            }
            ItemForm::Evaluated(expression, attributes) => {
                ItemDesc::Evaluated(builder.expression(expression), attributes.clone())
            }
        };
        place.made.push(TypedItem { desc, loc });
    }
    let coercion = unit.has_interface.then(|| {
        coercion(
            ctx,
            unit.arena,
            &mut builder.types,
            held.includes,
            &place.signature,
            &externals,
            &env,
        )
    });
    let named = builder.types.named();
    let stored = builder.env;
    drop(builder);
    check.named_types = named;
    let Place {
        made, signature, ..
    } = place;
    let mut bindings = modules::bindings(check, unit.arena, nested, (&env, stored));
    let tree = T::new(check, made, &mut bindings, signature, env);
    (tree, coercion)
}

/// The coercion of the unit to its interface from what the inclusion found (decision
/// 264), as `compunit` of today's checker gives it. `signature` is the unit's own, and
/// `externals` its externals by binder with their place in it and in the source, which
/// the publication may have left out. Its list of modules (`id_pos_list`) is empty: the
/// lowering takes out of it what is a field of the structure (compiler/ml/translmod.ml:340),
/// and each module of the unit is one. 1 step a runtime item of the interface, and the type
/// of an external it shows as a value.
fn coercion(
    ctx: &TypeContext,
    arena: &ParseArena,
    types: &mut Types<'_>,
    includes: &Includes,
    signature: &[SignatureItem],
    externals: &[(Binder, usize, LocIdx)],
    env: &Env,
) -> ModuleCoercion {
    if includes.identity {
        return ModuleCoercion::Tcoerce_none;
    }
    let mut fields = Vec::with_capacity(includes.rows.len());
    let mut names = Vec::with_capacity(includes.rows.len());
    for row in &includes.rows {
        #[cfg(test)]
        crate::tc::steps::tick();
        let id = types.ident(row.have);
        names.push(id.name().to_string());
        fields.push(match row.how {
            How::AsIs => (row.position as usize, ModuleCoercion::Tcoerce_none),
            How::External(wanted) => {
                let at = externals.binary_search_by_key(&row.have, |external| external.0);
                let (_, at, loc) = externals[at.expect("an external of the unit")];
                let SignatureItem::SigValue(_, declared) = &signature[at] else {
                    unreachable!("an external is a value")
                };
                let ValueKind::ValPrim(primitive) = &declared.val_kind else {
                    unreachable!("an external has its primitive")
                };
                // It has no place, and nothing reads one.
                let primitive = PrimitiveCoercion {
                    pc_desc: (**primitive).clone(),
                    pc_type: types.convert(wanted),
                    pc_env: ctx.store_typed_env(env),
                    pc_loc: ctx.intern_ast_loc(arena, loc),
                    pc_id: id,
                };
                (0, ModuleCoercion::Tcoerce_primitive(primitive))
            }
        });
    }
    ModuleCoercion::Tcoerce_structure(fields, Vec::new(), names)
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

/// What each `-open` of the unit resolved to, in order, for the item reads
/// (`TypeCheckContext::command_line_opens`): the path as the checker spells it, through the
/// open it was found by. The opens a unit starts with are its first and have no location;
/// `Pervasives` and `Stdlib` come before those, and today's road does not name them either.
/// 1 step an open and [`open_path`].
fn command_line_opens(scopes: &Scopes, unit: &Unit<'_>) -> Vec<Path> {
    let named = (unit.opens.modules.iter())
        .filter(|&module| module != unit.name)
        .count();
    let initial = (scopes.opens.iter())
        .take_while(|open| open.loc == NONE)
        .count();
    let opened = scopes.opens[initial - named..initial].iter().map(|open| {
        #[cfg(test)]
        crate::tc::steps::tick();
        open_path(scopes, open.path, |_| {
            unreachable!("no module of the unit yet")
        })
    });
    opened.collect()
}

/// The path of an opened module, row `at` of `Scopes::paths`: as the
/// checker resolved it, through the open it was found by; `own` is the identifier of a
/// module of this unit. 1 step a component, and one binary search.
fn open_path(scopes: &Scopes, mut at: u32, own: impl Fn(Binder) -> Ident) -> Path {
    let (mut names, mut first) = (Vec::new(), NONE);
    while at != NONE {
        #[cfg(test)]
        crate::tc::steps::tick();
        let step = scopes.paths[at as usize];
        names.push(scopes.names.text(step.name));
        (first, at) = (at, step.parent);
    }
    let root = names.pop().expect("an open has a path");
    let root = match scopes.own_roots.binary_search_by_key(&first, |row| row.0) {
        Ok(at) => own(scopes.own_roots[at].1),
        Err(_) => Ident::create_persistent(root),
    };
    let mut path = Path::pident(root);
    while let Some(name) = names.pop() {
        path = Path::pdot_pos(path, name, NOPOS);
    }
    path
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

/// A value of which nobody reads more than its type.
fn regular(ty: TypeExprRef) -> ValueDescription {
    ValueDescription {
        val_type: ty,
        val_kind: crate::types::decl::ValueKind::ValReg,
        val_loc: crate::types::DeclLoc::none(),
        val_attributes: Default::default(),
        val_path: None,
    }
}

/// A written type as the rest of the compile reads it: its type, of which the item reads
/// are made. How it is written is read by the printers of the typed tree, whose units take
/// the old road, and by GenType, for which [`Builder::written_params`] and
/// [`Builder::written_manifest`] make the two parts of a
/// declaration it reads.
fn core_type(arena: &mut TypedArena, ty: TypeExprRef) -> TCoreTypeIdx {
    #[cfg(test)]
    crate::tc::steps::tick();
    arena.push_core_type(TypedCoreType {
        ctyp_desc: TypedCoreTypeDesc::Ttyp_var(None),
        ctyp_type: ty,
        ctyp_env: EnvRef::NONE,
        ctyp_loc: LocIdx(0),
        ctyp_attributes: ast::Attributes::EMPTY,
    })
}

/// [`core_type`] of each.
fn core_types(arena: &mut TypedArena, types: &[TypeExprRef]) -> Vec<TCoreTypeIdx> {
    types.iter().map(|&ty| core_type(arena, ty)).collect()
}

/// A declaration with the types of its members; its parameters and its manifest are the
/// caller's, and so are the paths of the types it spreads. 1 step a member and a type.
fn declaration(
    arena: &mut TypedArena,
    parsed: &ParseArena,
    tree: &ast::TypeDeclaration,
    (ident, declared): (crate::ident::Ident, &TypeDeclaration),
    (params, manifest): (Vec<(TCoreTypeIdx, Variance)>, Option<TCoreTypeIdx>),
    spreads: &[(Path, Located<LidentIdx>)],
) -> TypedTypeDeclaration {
    let mut kind = match &declared.type_kind {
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
    if let TypedTypeKind::Ttype_record(labels) = &mut kind {
        // Each spread gives a label at least, but for one of a label another gave.
        for (label, (path, lid)) in labels.iter_mut().zip(spreads) {
            let none = arena.push_core_type_list(&[]);
            let written = TypedCoreType {
                ctyp_desc: TypedCoreTypeDesc::Ttyp_constr(*path, *lid, none),
                ..arena.core_type(label.ld_type).clone()
            };
            label.ld_type = arena.push_core_type(written);
        }
    }
    TypedTypeDeclaration {
        typ_id: ident,
        typ_name: text(parsed, tree.ptype_name),
        typ_params: params,
        typ_type: declared.clone(),
        // The parameters hold what a constraint says of them.
        typ_cstrs: Vec::new(),
        typ_kind: kind,
        typ_private: tree.ptype_private,
        typ_manifest: manifest,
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
