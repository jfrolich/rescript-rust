//! The descriptions of labels, constructors and externals as today's lowering
//! reads them (R5c, CHECKER_REWRITE.md 10.24).

use super::super::graph::{NONE, Ty};
use super::types::Types;
use crate::parse_arena::ParseArena;
use crate::parser::ast::{self, PrimitiveRepr};
use crate::types::context::TypeContext;
use crate::types::ctype::in_process_module_resolution_env;
use crate::types::decl::{
    ConstructorDescription, LabelDescription, PrimKind, PrimitiveDescription, RecordRepresentation,
    TypeDeclarationRef, TypeKind, ValueDescription, ValueKind,
};
use crate::types::decl_loc::DeclLoc;
use crate::types::env::Env;
use crate::types::env_lazy::{constructors_of_type_path, label_family};
use crate::types::path::{Path, PathView};
use crate::types::typecore::module_type_label_family;
use crate::types::variant_runtime::{Block, ConstructorCase};
use std::sync::Arc;

/// The members of the types one unit builds, reads or matches, described by the
/// functions today's environment uses, once a type.
pub(crate) struct Descriptions<'a> {
    ctx: &'a TypeContext,
    /// The environment every node of the unit has (decision 164).
    env: &'a Env,
    /// By type index: a record's row of `records`, where a variant starts in
    /// `constructors`, or [`NONE`].
    first: Vec<u32>,
    records: Vec<Record>,
    /// The labels asked for, by the place of their record and their position.
    labels: Vec<Option<Arc<LabelDescription>>>,
    constructors: Vec<Arc<ConstructorDescription>>,
}

/// A record that was asked for.
struct Record {
    /// The array `lbl_all` names: this unit's own, or the one the module of another unit
    /// keeps, which is not copied.
    all: Arc<Vec<LabelDescription>>,
    /// Where its labels start in [`Descriptions::labels`].
    first: u32,
}

impl<'a> Descriptions<'a> {
    /// One fill of a table of `types` type indices.
    pub(crate) fn new(ctx: &'a TypeContext, env: &'a Env, types: usize) -> Descriptions<'a> {
        Descriptions {
            ctx,
            env,
            first: vec![NONE; types],
            records: Vec::new(),
            labels: Vec::new(),
            constructors: Vec::new(),
        }
    }

    /// The label at `position` of record `owner`, a type index with the path
    /// `path`. Its `lbl_res` and `lbl_arg` are those of the declaration: a caller
    /// that needs the types of a use puts them in a copy. `inline`: the constructor
    /// whose inline record it is. O(1), and
    /// one copy the first time for a label. The first time for a type of the unit or an
    /// inline record 1 step a label; for one of another unit, whose labels the module it is
    /// in describes once for all units, one lookup and a fill of 8 bytes a label.
    pub(crate) fn label(
        &mut self,
        owner: u32,
        path: Path,
        position: u32,
        inline: Option<&ConstructorDescription>,
    ) -> &Arc<LabelDescription> {
        let first = &mut self.first[owner as usize];
        if *first == NONE {
            *first = self.records.len() as u32;
            let all = family(self.ctx, self.env, path, inline);
            let start = self.labels.len();
            self.labels.resize(start + all.len(), None);
            self.records.push(Record {
                all,
                first: start as u32,
            });
        }
        let Record { all, first } = &self.records[*first as usize];
        self.labels[(first + position) as usize].get_or_insert_with(|| {
            #[cfg(test)]
            crate::tc::steps::tick();
            Arc::new(all[position as usize].clone())
        })
    }

    /// The same of a constructor of a variant, with `cstr_res` and `cstr_args` of
    /// the declaration.
    pub(crate) fn constructor(
        &mut self,
        owner: u32,
        path: Path,
        position: u32,
    ) -> &Arc<ConstructorDescription> {
        let first = &mut self.first[owner as usize];
        if *first == NONE {
            *first = self.constructors.len() as u32;
            let declared = declaration(self.ctx, self.env, path);
            let constructors = constructors_of_type_path(&path, &declared, self.ctx);
            self.constructors
                .extend(constructors.into_iter().map(|constructor| {
                    #[cfg(test)]
                    crate::tc::steps::tick();
                    Arc::new(constructor)
                }));
        }
        &self.constructors[(*first + position) as usize]
    }

    /// The field with the tag of a constructor with an inline record, which a `...rest`
    /// of it leaves out (`runtime_excluded_labels`, compiler/ml/typecore_record_rest.ml:
    /// 103-111). `None` for an exception and an untagged one. O(1).
    pub(crate) fn tag_field(&self, constructor: &ConstructorDescription) -> Option<String> {
        let declared = inline_declaration(constructor);
        let TypeKind::TypeRecord(_, RecordRepresentation::RecordInlined { representation, .. }) =
            &declared.type_kind
        else {
            return None;
        };
        match representation.representation(self.ctx) {
            ConstructorCase::Block(Block::Tagged(block)) => {
                Some(block.tag_name.unwrap_or_else(|| "TAG".to_string()))
            }
            ConstructorCase::Block(Block::Untagged { .. }) | ConstructorCase::Constant(_) => None,
        }
    }

    /// The representation of the record type `path`, or of the inline record of
    /// `inline`, for `{}`. One lookup.
    pub(crate) fn representation(
        &self,
        path: Path,
        inline: Option<&ConstructorDescription>,
    ) -> RecordRepresentation {
        let declared = match inline {
            Some(constructor) => inline_declaration(constructor),
            None => declaration(self.ctx, self.env, path),
        };
        match &declared.type_kind {
            TypeKind::TypeRecord(_, representation) => representation.clone(),
            _ => unreachable!("`{{}}` is of a record"),
        }
    }
}

/// The declaration of the inline record of a constructor. O(1).
fn inline_declaration(constructor: &ConstructorDescription) -> TypeDeclarationRef<'_> {
    let declared = constructor.cstr_inlined.as_deref();
    TypeDeclarationRef::Borrowed(declared.expect("an inline record"))
}

/// The labels of the record type `path`, as [`Descriptions::label`] says. A type of the unit
/// is an identifier wherever it is declared (`Types::path`): a path with a dot is another
/// unit's.
fn family(
    ctx: &TypeContext,
    env: &Env,
    path: Path,
    inline: Option<&ConstructorDescription>,
) -> Arc<Vec<LabelDescription>> {
    if let PathView::Pdot(..) = path.view()
        && inline.is_none()
    {
        #[cfg(test)]
        crate::tc::steps::tick();
        let mut units = in_process_module_resolution_env(ctx);
        let stored = module_type_label_family(&path, env, &mut units, ctx);
        let labels = stored.and_then(|stored| ctx.label_family(stored));
        return labels.unwrap_or_else(|| panic!("no labels of {}", path.name()));
    }
    let declared = match inline {
        Some(constructor) => inline_declaration(constructor),
        None => declaration(ctx, env, path),
    };
    let result = ctx.new_generic_constr(path, declared.type_params.clone());
    let all = label_family(result, &declared, declared.type_private, ctx, |_| {})
        .expect("a label is of a record");
    #[cfg(test)]
    all.iter().for_each(|_| crate::tc::steps::tick());
    all
}

/// The declaration of a type a member of the unit belongs to. One lookup by the
/// path's identifiers.
fn declaration<'a>(ctx: &'a TypeContext, env: &'a Env, path: Path) -> TypeDeclarationRef<'a> {
    crate::types::ctype::lookup_type_decl_for_path(ctx, env, &path)
        .unwrap_or_else(|| panic!("no declaration of {}", path.name()))
}

/// An external of the unit: its declared type, and the primitive the publication
/// writes for it (`publication::Value`). It may not be published, when a later
/// value has its name. `arity` is its row of `WalkState::arities`, `loc` the place of `tree`:
/// each use of an external of a module is at it in a source map. O(its description) and
/// [`Types::convert`].
pub(crate) fn external(
    types: &mut Types<'_>,
    arena: &ParseArena,
    tree: &ast::ValueDescription,
    ty: Ty,
    arity: u32,
    loc: DeclLoc,
) -> ValueDescription {
    let (prim_name, prim_kind) = match &tree.pval_prim {
        Some(PrimitiveRepr::PrimName(name)) => {
            (arena.get_string(*name).to_string(), PrimKind::KindIntrinsic)
        }
        Some(PrimitiveRepr::PrimFfi { name, spec, .. }) => (
            name.clone(),
            PrimKind::KindExternal(Arc::new((**spec).clone())),
        ),
        Some(PrimitiveRepr::PrimInlineConst(constant)) => {
            (String::new(), PrimKind::KindInlineConst(constant.clone()))
        }
        None | Some(PrimitiveRepr::PrimRefused { .. }) => {
            unreachable!("a value without an arity, or a unit that is refused")
        }
    };
    let primitive = PrimitiveDescription {
        prim_name,
        prim_arity: (arity >> 1) as i32,
        prim_kind,
        prim_native_float: false,
        prim_from_constructor: arity & 1 != 0,
    };
    ValueDescription {
        val_type: types.convert(ty),
        val_kind: ValueKind::ValPrim(Arc::new(primitive)),
        val_loc: loc,
        // The lowering reads neither of the two, and GenType only those of what is published.
        val_attributes: Default::default(),
        val_path: None,
    }
}
