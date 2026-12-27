//! The types of the nodes of a typed tree as text, for the tests that compare the tree of
//! the new checker with today's (`tc::r5c_fork_tests`).

use super::context::TypeContext;
use super::ctype::expand_head;
use super::decl::{ConstructorArguments, LabelDeclaration, TypeKind};
use super::tast_iterator::{self as ti, TastIterator};
use super::type_expr::{TypeDesc, TypeExprRef};
use super::typedtree::{
    Expression, ExpressionDesc, Pattern, Structure, StructureItemDesc, TypedArena, TypedCoreType,
    TypedSignature, TypedTypeDeclaration,
};
use crate::parse_arena::LocIdx;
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
    /// Whether the types that are written are those of the source: they are placeholders
    /// in a unit without a reader of them (CHECKER_REWRITE.md 10.24, decision 177).
    written: bool,
    out: NodeTypes,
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
        self.out.other.push(line(self.ctx, &e.exp_desc, ty));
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
        self.out.other.push(line(self.ctx, &p.pat_desc, p.pat_type));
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
        let said = line(self.0.ctx, &t.ctyp_desc, t.ctyp_type);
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
        (self.0.out.read).extend(types.into_iter().map(|ty| line(ctx, &"part", ty)));
    }
}

/// The types of an implementation.
pub(crate) fn of_structure(
    ctx: &TypeContext,
    ta: &TypedArena,
    structure: &Structure,
    written: bool,
) -> NodeTypes {
    let out = NodeTypes::default();
    let mut reader = Reader {
        ctx,
        ta,
        written,
        out,
    };
    for item in ta.structure_items(structure.str_items) {
        match &item.str_desc {
            StructureItemDesc::Tstr_value(_, bindings) => {
                for binding in ta.value_bindings(*bindings) {
                    let pattern = ta.pattern(binding.vb_pat);
                    let said = line(ctx, &pattern.pat_desc, pattern.pat_type);
                    reader.out.read.push(said);
                }
            }
            StructureItemDesc::Tstr_primitive(_) | StructureItemDesc::Tstr_type(..)
                if reader.written =>
            {
                Written(&mut reader).structure_item(item);
            }
            _ => {}
        }
        reader.structure_item(item);
    }
    reader.out
}

/// The types of an interface: all are written.
pub(crate) fn of_signature(
    ctx: &TypeContext,
    ta: &TypedArena,
    signature: &TypedSignature,
    written: bool,
) -> NodeTypes {
    let out = NodeTypes::default();
    let mut reader = Reader {
        ctx,
        ta,
        written,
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
fn line(ctx: &TypeContext, desc: &impl std::fmt::Debug, ty: TypeExprRef) -> String {
    let desc = format!("{desc:?}");
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let kind = desc.split(|c| !word(c)).find(|kind| !kind.is_empty());
    let out = format!("{}: ", kind.expect("a kind"));
    let mut text = Text {
        ctx,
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
    ctx: &'a TypeContext,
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
                self.out.push_str(&path.name());
                self.list(ctx.type_list(args).iter().collect());
            }
            TypeDesc::Tpoly { body, vars } => {
                self.list(ctx.type_list(vars).iter().collect());
                self.out.push('.');
                self.ty(*body);
            }
            TypeDesc::Tlink(_)
            | TypeDesc::Tsubst(_)
            | TypeDesc::Tobject { .. }
            | TypeDesc::Tfield { .. }
            | TypeDesc::Tnil
            | TypeDesc::Tvariant(_)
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
