//! The types of the nodes of a typed tree as text, for the tests that compare the tree of
//! the new checker with today's (`tc::r5c_fork_tests`).

use super::context::TypeContext;
use super::ctype::{expand_head, lookup_type_decl_for_path};
use super::decl::{ConstructorArguments, LabelDeclaration, TypeKind};
use super::env::Env;
use super::path::Path;
use super::tast_iterator::{self as ti, TastIterator};
use super::type_expr::{RowField, TypeDesc, TypeExprRef};
use super::typedtree::{
    EnvRef, Expression, ExpressionDesc, ModuleExprDesc, Pattern, Structure, StructureItem,
    StructureItemDesc, TypedArena, TypedCoreType, TypedSignature, TypedTypeDeclaration,
};
use crate::parse_arena::{LocIdx, ParseArena};
use std::fmt::Write;

/// A line a node, in the order of the tree.
#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct NodeTypes {
    /// What GenType reads: the type of the pattern of each `let` that is an item
    /// (`translate_value_binding`); of a declaration its parameters and its manifest as
    /// written, and the types of its fields and constructors
    /// (`translate_type_declaration`); the type written for an external.
    pub read: Vec<String>,
    /// Of every expression and pattern; [`MADE_NONE`] stands for one without its type.
    pub other: Vec<String>,
}

struct Reader<'a> {
    ctx: &'a TypeContext,
    ta: &'a TypedArena,
    /// Has the file names of the unit's own places.
    arena: &'a ParseArena,
    /// Whether the types that are written are those of the source: they are placeholders
    /// in a unit without a reader of them (CHECKER_REWRITE.md 10.24, decision 177).
    written: bool,
    /// See [`of_structure`].
    declared: bool,
    out: NodeTypes,
}

impl Reader<'_> {
    /// [`line`] of a node in `env`.
    fn node(&self, desc: &impl std::fmt::Debug, ty: TypeExprRef, env: EnvRef, raw: bool) -> String {
        let env = match self.declared {
            true => self.ctx.get_typed_env(env),
            false => None,
        };
        line(
            self.ctx,
            desc,
            ty,
            env.as_deref().map(|env| (env, self.arena)),
            raw,
        )
    }
}

impl<'a> TastIterator<'a> for Reader<'a> {
    fn arena(&self) -> &'a TypedArena {
        self.ta
    }

    fn expr(&mut self, e: &Expression) {
        let mut ty = e.exp_type;
        // Today's checker makes the type of a tuple anew, the new one keeps the
        // expected type, which can be an abbreviation of it.
        if matches!(e.exp_desc, ExpressionDesc::Texp_tuple(_)) {
            let env = self.ctx.get_typed_env(e.exp_env).expect("its environment");
            ty = expand_head(self.ctx, &env, ty);
        }
        let said = self.node(&e.exp_desc, ty, e.exp_env, false);
        self.out.other.push(said);
        let ExpressionDesc::Texp_apply { funct, args, .. } = &e.exp_desc else {
            return ti::walk_expr(self, e);
        };
        self.expr(self.ta.expr(*funct));
        for arg in self.ta.apply_args(*args) {
            let Some(value) = arg.expression.map(|value| self.ta.expr(value)) else {
                continue;
            };
            if arg.label.is_optional() && is_made_none(value) {
                self.out.other.push(MADE_NONE.to_string());
            } else {
                self.expr(value);
            }
        }
    }

    fn pat(&mut self, p: &Pattern) {
        let said = self.node(&p.pat_desc, p.pat_type, p.pat_env, false);
        let place = match p.pat_loc.is_none() {
            true => "nowhere".to_string(),
            false => {
                let loc = self.arena.to_location(p.pat_loc);
                let (start, end) = (loc.loc_start.cnum, loc.loc_end.cnum);
                format!("{start}-{end}{}", if loc.loc_ghost { " ghost" } else { "" })
            }
        };
        self.out.other.push(format!("{said} at {place}"));
        ti::walk_pat(self, p);
    }

    /// Those in an expression or a pattern have no reader and no place in the new tree.
    fn typ(&mut self, _: &TypedCoreType) {}
}

/// [`Reader`] for the types that are written.
struct Written<'r, 'a>(&'r mut Reader<'a>);

impl<'a> TastIterator<'a> for Written<'_, 'a> {
    fn arena(&self) -> &'a TypedArena {
        self.0.ta
    }

    fn typ(&mut self, t: &TypedCoreType) {
        let said = line(self.0.ctx, &t.ctyp_desc, t.ctyp_type, None, true);
        self.0.out.read.push(said);
        ti::walk_typ(self, t);
    }

    fn type_declaration(&mut self, declaration: &TypedTypeDeclaration) {
        for (param, _) in &declaration.typ_params {
            self.typ(self.arena().core_type(*param));
        }
        if let Some(manifest) = declaration.typ_manifest {
            self.typ(self.arena().core_type(manifest));
        }
        let mut types = Vec::new();
        let fields = |labels: &[LabelDeclaration], types: &mut Vec<_>| {
            types.extend(labels.iter().map(|label| label.ld_type));
        };
        match &declaration.typ_type.type_kind {
            TypeKind::TypeAbstract | TypeKind::TypeOpen => {}
            TypeKind::TypeRecord(labels, _) => fields(labels, &mut types),
            TypeKind::TypeVariant(constructors, _) => {
                for constructor in constructors.iter() {
                    match &constructor.cd_args {
                        ConstructorArguments::CstrTuple(args) => types.extend(args),
                        ConstructorArguments::CstrRecord(labels) => fields(labels, &mut types),
                    }
                    types.extend(constructor.cd_res);
                }
            }
        }
        let ctx = self.0.ctx;
        (self.0.out.read).extend(
            types
                .into_iter()
                .map(|ty| line(ctx, &"part", ty, None, true)),
        );
    }
}

/// The types of an implementation. In a unit with a module a type is named by its
/// declaration: today's tree has the path from where the node is (`M.t`), the new one the
/// identifier or, for an alias, what it stands for. What GenType reads is as it is there.
pub(crate) fn of_structure(
    ctx: &TypeContext,
    (ta, arena): (&TypedArena, &ParseArena),
    structure: &Structure,
    written: bool,
) -> NodeTypes {
    let out = NodeTypes::default();
    let modules = |item: &StructureItem| matches!(item.str_desc, StructureItemDesc::Tstr_module(_));
    let declared = ta.structure_items(structure.str_items).iter().any(modules);
    let mut reader = Reader {
        ctx,
        ta,
        arena,
        written,
        declared,
        out,
    };
    // The structures that are open, those that are modules last.
    let mut open = vec![ta.structure_items(structure.str_items).iter()];
    while let Some(items) = open.last_mut() {
        let Some(item) = items.next() else {
            open.pop();
            continue;
        };
        match &item.str_desc {
            StructureItemDesc::Tstr_value(_, bindings) => {
                for binding in ta.value_bindings(*bindings) {
                    let pattern = ta.pattern(binding.vb_pat);
                    let said = match written {
                        true => line(ctx, &pattern.pat_desc, pattern.pat_type, None, true),
                        false => {
                            reader.node(&pattern.pat_desc, pattern.pat_type, pattern.pat_env, true)
                        }
                    };
                    reader.out.read.push(said);
                }
            }
            StructureItemDesc::Tstr_primitive(_) | StructureItemDesc::Tstr_type(..)
                if reader.written =>
            {
                Written(&mut reader).structure_item(item);
            }
            StructureItemDesc::Tstr_module(module) => {
                let expression = &ta.module_expr(module.mb_expr).mod_desc;
                if let ModuleExprDesc::Tmod_structure(inside) = expression {
                    open.push(ta.structure_items(inside.str_items).iter());
                }
            }
            _ => {}
        }
    }
    for item in ta.structure_items(structure.str_items) {
        reader.structure_item(item);
    }
    reader.out
}

/// The types of an interface: all are written.
pub(crate) fn of_signature(
    ctx: &TypeContext,
    (ta, arena): (&TypedArena, &ParseArena),
    signature: &TypedSignature,
    written: bool,
) -> NodeTypes {
    let out = NodeTypes::default();
    let mut reader = Reader {
        ctx,
        ta,
        arena,
        written,
        declared: false,
        out,
    };
    if written {
        Written(&mut reader).signature(signature);
    }
    reader.out
}

/// The line of the `None` the checker made for an optional argument that is left out,
/// without its type. The new checker keeps none: the callee's says it, and it has no
/// reader (`Builder::moved_arguments`).
pub(crate) const MADE_NONE: &str = "None of an omitted argument";

/// Whether an optional argument is that `None`. One that is written has a location.
fn is_made_none(e: &Expression) -> bool {
    e.exp_loc == LocIdx(0)
        && matches!(&e.exp_desc, ExpressionDesc::Texp_construct(_, constructor, _)
            if constructor.cstr_name == "None")
}

/// The kind of a node, without what is in it, and its type.
/// With `env` a type is named by its declaration there.
fn line(
    ctx: &TypeContext,
    desc: &impl std::fmt::Debug,
    ty: TypeExprRef,
    env: Option<(&Env, &ParseArena)>,
    raw: bool,
) -> String {
    let desc = format!("{desc:?}");
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let kind = desc.split(|c| !word(c)).find(|kind| !kind.is_empty());
    let out = format!("{}: ", kind.expect("a kind"));
    let mut text = Text {
        raw,
        ctx,
        env,
        variables: Vec::new(),
        above: Vec::new(),
        out,
    };
    text.ty(ty);
    text.out
}

/// A type with its paths and labels, by its structure. Variables are numbered by their
/// first place in it, and a type in itself is named by its depth.
struct Text<'a> {
    /// Whether rows are shown as GenType reads them.
    raw: bool,
    ctx: &'a TypeContext,
    env: Option<(&'a Env, &'a ParseArena)>,
    variables: Vec<TypeExprRef>,
    above: Vec<TypeExprRef>,
    out: String,
}

impl Text<'_> {
    fn list(&mut self, types: Vec<TypeExprRef>) {
        self.out.push('(');
        for ty in types {
            self.ty(ty);
            self.out.push(',');
        }
        self.out.push(')');
    }

    /// The declaration of `path` in `env`, or its text.
    fn path(&mut self, path: &Path) {
        let ctx = self.ctx;
        let Some((env, arena)) = self.env else {
            self.out.push_str(&path.name());
            return;
        };
        let place = |path: &Path| {
            let found = lookup_type_decl_for_path(ctx, env, path)?;
            let at = ctx.resolve_loc(found.type_loc).loc_start;
            // Each road interns the name of the file in a table of its own.
            let own = arena.own_file_name(at.file_name).map(str::to_string);
            let file = own
                .or_else(|| ctx.resolve_cmi_longident_component(at.file_name))
                .unwrap_or_else(|| at.file_name.raw().to_string());
            Some(format!("{}@{file}:{}:{}", path.last(), at.line, at.cnum))
        };
        let owner = || path.parent().and_then(|owner| place(&owner));
        let text = match (place(path), owner()) {
            (Some(at), _) => at,
            // The inline record of a constructor, `t.A`.
            (None, Some(at)) => format!("{at}.{}", path.last()),
            // That of an exception, or a type nobody declares. The module of an exception is
            // in the constructor beside it, which the lowering reads.
            (None, None) => path.last().to_string(),
        };
        self.out.push_str(&text);
    }

    fn ty(&mut self, ty: TypeExprRef) {
        let ctx = self.ctx;
        let ty = ctx.repr(ty);
        if let Some(depth) = self.above.iter().position(|above| *above == ty) {
            write!(self.out, "^{depth}").expect("a string");
            return;
        }
        self.above.push(ty);
        let desc = ctx.borrow_desc(ty);
        match &*desc {
            TypeDesc::Tvar(name) | TypeDesc::Tunivar(name) => {
                let known = self.variables.iter().position(|known| *known == ty);
                let number = known.unwrap_or_else(|| {
                    self.variables.push(ty);
                    self.variables.len() - 1
                });
                let kind = matches!(&*desc, TypeDesc::Tunivar(_));
                let name = name.as_ref().map(|name| name.to_string());
                write!(self.out, "'{number}{}", if kind { "!" } else { "" }).expect("a string");
                if let Some(name) = name {
                    self.out.push_str(&name);
                }
            }
            TypeDesc::Tarrow { args, ret } => {
                self.out.push('(');
                for arg in ctx.type_args(args).iter() {
                    if let Some(name) = arg.label().label_name() {
                        let optional = if arg.label().is_optional() { "=?" } else { "" };
                        write!(self.out, "~{name}{optional} ").expect("a string");
                    }
                    self.ty(arg.typ);
                    self.out.push(',');
                }
                self.out.push_str(")=>");
                self.ty(*ret);
            }
            TypeDesc::Ttuple(types) => self.list(ctx.type_list(types).iter().collect()),
            TypeDesc::Tconstr { path, args, .. } => {
                self.path(path);
                self.list(ctx.type_list(args).iter().collect());
            }
            TypeDesc::Tpoly { body, vars } => {
                self.list(ctx.type_list(vars).iter().collect());
                self.out.push('.');
                self.ty(*body);
            }
            TypeDesc::Tvariant(row) if self.raw => {
                // As GenType reads it (`process_variant`): no link is followed.
                self.out.push('[');
                for (label, field) in &ctx.row_desc(row).row_fields {
                    write!(self.out, "#{label}").expect("a string");
                    match field {
                        RowField::Rpresent(ty) => self.list(ty.iter().copied().collect()),
                        RowField::Reither { constant: true, .. } => self.list(Vec::new()),
                        _ => self.out.push_str(" unknown"),
                    }
                    self.out.push('|');
                }
                self.out.push(']');
            }
            TypeDesc::Tobject { fields } => {
                // The links followed, as every reader does. The order is GenType's alone.
                let mut found = Vec::new();
                let mut rest = ctx.repr(*fields);
                while let TypeDesc::Tfield {
                    name,
                    mutability,
                    typ,
                    rest: next,
                } = *ctx.get_desc(rest)
                {
                    found.push((name.to_string(), ctx.mutability_repr(mutability), typ));
                    rest = ctx.repr(next);
                }
                if !self.raw {
                    found.sort_by(|left, right| left.0.cmp(&right.0));
                }
                self.out.push('{');
                for (name, mutability, typ) in found {
                    write!(self.out, "{name} {mutability:?} ").expect("a string");
                    self.ty(typ);
                    self.out.push(';');
                }
                self.ty(rest);
                self.out.push('}');
            }
            TypeDesc::Tvariant(row) => {
                // As every reader sees it, the links followed. Left out is what
                // nobody reads of a node: the order of the tags, an absent one, the name of
                // the row, `matched`, and that two types of one possible tag are equal.
                let row = super::btype::row_repr(ctx, &ctx.row_desc(row));
                let mut fields: Vec<_> = row.row_fields.iter().collect();
                fields.sort_by_key(|(label, _)| label.to_string());
                self.out.push('[');
                for (label, field) in fields {
                    let from = self.out.len();
                    write!(self.out, "#{label}").expect("a string");
                    match super::btype::row_field_repr(ctx, field) {
                        RowField::Rpresent(ty) => self.list(ty.into_iter().collect()),
                        RowField::Rabsent => {
                            self.out.truncate(from);
                            continue;
                        }
                        RowField::Reither {
                            constant, types, ..
                        } => {
                            write!(self.out, " either {constant} ").expect("a string");
                            let mut known = Vec::new();
                            for ty in types {
                                let from = self.out.len();
                                self.ty(ty);
                                let text = self.out.split_off(from);
                                if !known.contains(&text) {
                                    self.out.push_str(&text);
                                    known.push(text);
                                }
                            }
                        }
                    }
                    self.out.push('|');
                }
                let ends = (row.row_closed, row.row_fixed);
                write!(self.out, "{ends:?}").expect("a string");
                self.ty(row.row_more);
                self.out.push(']');
            }
            TypeDesc::Tlink(_)
            | TypeDesc::Tsubst(_)
            | TypeDesc::Tfield { .. }
            | TypeDesc::Tnil
            | TypeDesc::Tpackage { .. } => {
                let kind = format!("{:?}", *desc);
                self.out
                    .push_str(kind.split([' ', '(']).next().expect("a word"));
                let mut below = Vec::new();
                super::btype::iter_type_expr(ctx, ty, |child| below.push(child));
                self.list(below);
            }
        }
        self.above.pop();
    }
}
