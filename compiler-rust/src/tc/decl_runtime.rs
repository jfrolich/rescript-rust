//! What a declaration states about its values at run time: `@notUndefined`,
//! `@instanceOf` and `@typeOf` (CHECKER_REWRITE 10.25, decisions 185 to 187).
//!
//! The rules are those of `types/variant_layout.rs`, which today's checker has
//! too. Here is what they ask of a type of this checker.
//!
//! Almost no declaration states anything, so what one does is a row of
//! [`Decls::stated`], and the declaration has [`STATED`].

use super::decl::{
    ABSTRACT, DeclErrorKind, DeclRow, Decls, NOT_LOCAL, OPEN, PRIVATE, RECORD, RECORD_ARRAY,
    STATED, VARIANT, predefined_index,
};
use super::expand::ExpandMode;
use super::graph::{ARROW, CONSTR, NONE, TUPLE, Ty};
use super::scope::Scopes;
use super::segment::{
    ConstructorArgumentsRow, DECL_UNBOXED, DeclarationKind, EXTENDED, ExtraDescriptor, LiteralRow,
    RecordRepresentationRow, RuntimeConstructorRow, Segment, TypeDecl,
};
use super::walk::typetexp::Annot;
use super::{Declined, Stop};
use crate::parse_arena::ParseArena;
use crate::parser::ast::TypeDeclaration;
use crate::raw_lambda::typeopt::Abstractness;
use crate::types::PrivateFlag;
use crate::types::typemod::{TypeModError, check_declaration_runtime_annotation};
use crate::types::variant_layout::{
    RuntimeAnnotation, RuntimeTypes, annotated_shape, annotation_error, check_annotation_of,
    is_annotation_attribute,
};
use crate::types::variant_runtime::{
    BlockType, ClassName, Instance, ShapeAllocation, ShapeBlocks, ValueShape,
};

/// What one declaration of the unit states.
pub struct Stated {
    pub type_index: u32,
    annotation: RuntimeAnnotation,
    /// `type_shape`, once the group is resolved ([`Decls::resolve_shapes`]).
    pub shape: ValueShape,
    /// [`Decls::resolve_shapes`] has met it.
    met: bool,
}

/// A block of a shape. Which shapes are one value is not kept here:
/// a segment does not have it either.
const BLOCK: ShapeAllocation = ShapeAllocation::predef(0);

/// `type_shape` of a predefined type (compiler/ml/predef.ml:264-380). O(1).
fn predefined_shape(type_index: u32) -> ValueShape {
    const BOOL: u32 = predefined_index("bool");
    const INT: u32 = predefined_index("int");
    const FLOAT: u32 = predefined_index("float");
    const BIGINT: u32 = predefined_index("bigint");
    const STRING: u32 = predefined_index("string");
    const ARRAY: u32 = predefined_index("array");
    const DICT: u32 = predefined_index("dict");
    const PROMISE: u32 = predefined_index("promise");
    let kind = match type_index {
        BOOL => BlockType::Boolean,
        INT | FLOAT => BlockType::Number,
        BIGINT => BlockType::Bigint,
        STRING => BlockType::String,
        ARRAY => BlockType::Instance(Instance::Array(BLOCK)),
        DICT => BlockType::Object,
        PROMISE => BlockType::Instance(Instance::Class {
            name: ClassName::global("Promise"),
            ancestors: Vec::new(),
            blocks: crate::types::variant_runtime::ClassBlocks::fresh(0),
        }),
        _ => return ValueShape::Unstated,
    };
    ValueShape::recognized_as(kind, ShapeBlocks { block: BLOCK })
}

/// Where a type is declared.
enum Declared<'a> {
    Predefined(u32),
    Own(DeclRow),
    Foreign(&'a Segment, u32),
}

/// The types of this checker, as the rules ask about them.
struct Types<'a, 'b> {
    decls: &'a Decls,
    annot: &'a mut Annot<'b>,
    /// A question no slice answers yet was asked, and answered with anything.
    stop: Option<Declined>,
}

impl Types<'_, '_> {
    /// O(1): the type index of a constructor, not expanded.
    fn constructor(&mut self, ty: Ty) -> Option<u32> {
        #[cfg(test)]
        super::steps::tick();
        let ty = self.annot.c.g.repr(ty);
        let node = self.annot.c.g.nodes[ty.0 as usize];
        (node.tag() == CONSTR).then_some(node.a)
    }

    /// `Env.find_type`. O(1); of a type of another unit one binary search of
    /// those entered.
    fn declared(&self, type_index: u32) -> Declared<'_> {
        if type_index < self.decls.first {
            return Declared::Predefined(type_index);
        }
        let row = self.decls.row_of(type_index);
        if row.kind != NOT_LOCAL {
            return Declared::Own(row);
        }
        let rows = &self.annot.st.foreign.rows;
        let at = rows
            .binary_search_by_key(&type_index, |row| row.type_index)
            .expect("a type is predefined, of the unit, or was entered");
        let scopes: &Scopes = self.annot.scopes;
        let segment = &*scopes.units[rows[at].unit as usize].segment;
        Declared::Foreign(segment, rows[at].declaration)
    }

    /// `expand_head_opt`, and the constructor it ends at.
    fn head(&mut self, ty: Ty) -> (Ty, Option<u32>) {
        let ty = self.annot.c.expand_head(ty, ExpandMode::Opt).unwrap_or(ty);
        let head = self.annot.c.g.repr(ty);
        (head, self.constructor(head))
    }

    /// The extra descriptor of an expanded type that has one. O(1).
    fn extra(&self, head: Ty) -> Option<ExtraDescriptor> {
        let node = self.annot.c.g.nodes[head.0 as usize];
        (node.tag() == TUPLE && node.head & EXTENDED != 0)
            .then(|| self.annot.c.extras.descriptors[node.a as usize])
    }

    /// The last cases of `cannot_contain_undefined` (compiler/ml/typeopt.ml)
    /// for a variant of another unit. 1 step a constructor.
    fn variant_never_undefined(
        segment: &Segment,
        decl: TypeDecl,
        layout: u32,
    ) -> Result<bool, Declined> {
        let pools = &segment.signature;
        let members = &segment.members[decl.members as usize..][..decl.member_len as usize];
        let layout = pools.layouts[layout as usize].constructors;
        let layout = &pools.runtime_constructors
            [layout.start as usize..(layout.start + layout.len) as usize];
        let arguments = |at: usize| {
            let constructor = pools.constructors[members[at].args as usize];
            match pools.constructor_arguments[constructor.arguments as usize] {
                ConstructorArgumentsRow::Tuple(types) => Some(types.len as usize),
                ConstructorArgumentsRow::Record(_) => None,
            }
        };
        let names = members.iter().map(|member| segment.text(member.name));
        if is_option_or_unit(names, arguments) {
            return Ok(false);
        }
        let mut untagged = false;
        for constructor in layout {
            #[cfg(test)]
            super::steps::tick();
            let literal = match *constructor {
                RuntimeConstructorRow::Constant { literal, .. }
                | RuntimeConstructorRow::Tagged { literal, .. } => literal,
                RuntimeConstructorRow::Untagged { literal, .. } => {
                    untagged = true;
                    literal
                }
            };
            if pools.literals[literal as usize] == LiteralRow::Undefined {
                return Ok(false);
            }
        }
        // The payloads are to be asked. (R6e, step 4)
        if untagged {
            return Err(Declined::VariantRuntime);
        }
        Ok(true)
    }
}

/// The three variants `cannot_contain_undefined` knows by their constructors:
/// those of `option`, in both orders, and of `unit`. `arguments`: how many a
/// constructor has, `None` for an inline record. At most two names.
fn is_option_or_unit<'n>(
    mut names: impl ExactSizeIterator<Item = &'n str>,
    arguments: impl Fn(usize) -> Option<usize>,
) -> bool {
    match (names.len(), names.next(), names.next()) {
        (1, Some("()"), _) => arguments(0) == Some(0),
        (2, Some("None"), Some("Some")) => arguments(0) == Some(0) && arguments(1) == Some(1),
        (2, Some("Some"), Some("None")) => arguments(0) == Some(1) && arguments(1) == Some(0),
        _ => false,
    }
}

impl RuntimeTypes for Types<'_, '_> {
    type Type = Ty;

    /// O(1); the search of a stated row or of a type of another unit.
    fn stated(&mut self, ty: Ty) -> Option<ValueShape> {
        let type_index = self.constructor(ty)?;
        Some(match self.declared(type_index) {
            Declared::Predefined(at) => predefined_shape(at),
            Declared::Own(_) => self.decls.shape(type_index).clone(),
            Declared::Foreign(segment, declaration) => {
                let details = segment.signature.type_details[declaration as usize];
                segment.value_shape(details.shape)
            }
        })
    }

    /// `Checker::expand_once`; a clash of the arguments with constrained
    /// parameters is no expansion, and step 18 refuses the unit.
    fn expand_once(&mut self, ty: Ty) -> Option<Ty> {
        let ty = self.annot.c.g.repr(ty);
        let next = self.annot.c.expand_once(ty, ExpandMode::Opt).ok()?;
        (next.0 != NONE).then_some(next)
    }

    /// `Checker::expand_head` and O(1).
    fn structure(&mut self, ty: Ty) -> Option<BlockType> {
        let (head, constructor) = self.head(ty);
        let array = Some(BlockType::Instance(Instance::Array(BLOCK)));
        let Some(type_index) = constructor else {
            return match (
                self.annot.c.g.nodes[head.0 as usize].tag(),
                self.extra(head),
            ) {
                (TUPLE, None) => array,
                (ARROW, _) => Some(BlockType::Function),
                (_, Some(ExtraDescriptor::Object)) => Some(BlockType::Object),
                _ => None,
            };
        };
        match self.declared(type_index) {
            Declared::Own(row) if row.kind == RECORD => match row.flags & RECORD_ARRAY {
                0 => Some(BlockType::Object),
                _ => array,
            },
            Declared::Foreign(segment, declaration) => {
                let decl = segment.type_declarations[declaration as usize];
                if decl.kind != DeclarationKind::Record {
                    return None;
                }
                let details = segment.signature.type_details[declaration as usize];
                let representations = &segment.signature.record_representations;
                match representations[details.representation as usize] {
                    RecordRepresentationRow::Unboxed(_) => None,
                    RecordRepresentationRow::Array => array,
                    _ => Some(BlockType::Object),
                }
            }
            // No predefined type is a record.
            Declared::Own(_) | Declared::Predefined(_) => None,
        }
    }

    /// `cannot_contain_undefined` (compiler/ml/typeopt.ml). The shape of `ty`,
    /// `Checker::expand_head`, and of a variant 1 step a constructor. A type of
    /// another unit that is unboxed or untagged stops the unit.
    fn never_undefined(&mut self, ty: Ty) -> bool {
        use crate::types::variant_layout::shape_of;
        if shape_of(self, ty) != ValueShape::Unstated {
            return true;
        }
        let (head, constructor) = self.head(ty);
        let Some(type_index) = constructor else {
            return match (
                self.annot.c.g.nodes[head.0 as usize].tag(),
                self.extra(head),
            ) {
                (TUPLE, None) | (ARROW, _) => true,
                (_, Some(ExtraDescriptor::Variant(_) | ExtraDescriptor::Package(_))) => true,
                _ => false,
            };
        };
        if shape_of(self, head) != ValueShape::Unstated {
            return true;
        }
        let answer = match self.declared(type_index) {
            Declared::Predefined(at) => {
                // `unknown` is unboxed, around a type nobody knows.
                Ok(![
                    predefined_index("option"),
                    predefined_index("unit"),
                    predefined_index("unknown"),
                ]
                .contains(&at))
            }
            Declared::Own(row) => Ok(match row.kind {
                RECORD => true,
                VARIANT => {
                    let members =
                        &self.decls.members[row.members as usize..][..row.member_len as usize];
                    let names = &self.annot.scopes.names;
                    !is_option_or_unit(members.iter().map(|member| names.text(member.name)), |at| {
                        Some(members[at].types().len())
                    })
                }
                _ => {
                    debug_assert!([ABSTRACT, OPEN].contains(&row.kind));
                    false
                }
            }),
            Declared::Foreign(segment, declaration) => {
                let decl = segment.type_declarations[declaration as usize];
                let details = segment.signature.type_details[declaration as usize];
                match decl.kind {
                    _ if decl.flags & DECL_UNBOXED != 0 => Err(Declined::Unboxed),
                    DeclarationKind::Record => Ok(true),
                    DeclarationKind::Variant => {
                        Types::variant_never_undefined(segment, decl, details.representation)
                    }
                    DeclarationKind::Abstract | DeclarationKind::Open => Ok(false),
                }
            }
        };
        answer.unwrap_or_else(|reason| {
            self.stop = Some(reason);
            false
        })
    }

    fn is_object(&mut self, ty: Ty) -> bool {
        let (head, _) = self.head(ty);
        matches!(self.extra(head), Some(ExtraDescriptor::Object))
    }

    /// `abstractness` (compiler/ml/typeopt.ml): `Checker::expand_head` and
    /// O(1). No type of a unit that is checked is a parameter of a functor or
    /// locally abstract: a module declines, and a group is no expression's.
    fn abstractness(&mut self, ty: Ty) -> Abstractness {
        let (_, Some(type_index)) = self.head(ty) else {
            return Abstractness::NotAbstract;
        };
        let opaque = match self.declared(type_index) {
            Declared::Predefined(_) => false,
            Declared::Own(row) => row.kind == ABSTRACT && row.manifest.0 == NONE,
            Declared::Foreign(segment, declaration) => {
                let decl = segment.type_declarations[declaration as usize];
                if segment.signature.type_details[declaration as usize].newtype_level != NONE {
                    return Abstractness::StandsForAnother;
                }
                decl.kind == DeclarationKind::Abstract && decl.manifest == NONE
            }
        };
        match opaque {
            true => Abstractness::Opaque,
            false => Abstractness::NotAbstract,
        }
    }

    fn fresh_block(&mut self) -> ShapeAllocation {
        BLOCK
    }
}

impl Decls {
    /// What a declaration of the unit states. O(1) for one that states nothing;
    /// else a binary search of those that do.
    pub fn shape(&self, type_index: u32) -> &ValueShape {
        if self.rows[type_index as usize].flags & STATED == 0 {
            return &ValueShape::Unstated;
        }
        let at = self
            .stated
            .binary_search_by_key(&type_index, |row| row.type_index)
            .expect("a row for each flag");
        &self.stated[at].shape
    }

    /// The error of an annotation, for the reporter. Cold.
    #[cold]
    fn refuse_annotation(&mut self, loc: u32, error: TypeModError) -> Stop {
        self.annotation_error = Some(Box::new(error));
        self.refuse(DeclErrorKind::Annotation, loc, Ty(NONE), Ty(NONE))
    }

    /// `check_runtime_annotation` (compiler/ml/typedecl.ml:415), the first check
    /// of a declaration. One comparison an attribute, and for one that has such
    /// an attribute a row of [`Decls::stated`].
    pub(super) fn state(
        &mut self,
        arena: &ParseArena,
        type_index: u32,
        declaration: &TypeDeclaration,
    ) -> Result<(), Stop> {
        let mut attributes = declaration.ptype_attributes.iter();
        if !attributes.any(|(name, _)| is_annotation_attribute(arena.get_string(name.txt))) {
            return Ok(());
        }
        match check_declaration_runtime_annotation(arena, declaration) {
            Ok(None) => {}
            Ok(Some(annotation)) => {
                self.rows[type_index as usize].flags |= STATED;
                self.stated.push(Stated {
                    type_index,
                    annotation,
                    shape: ValueShape::Unstated,
                    met: false,
                });
            }
            Err(error) => return Err(self.refuse_annotation(declaration.ptype_loc.0, error)),
        }
        Ok(())
    }

    /// The rows of [`Decls::stated`] of the last group. A binary search.
    fn stated_of_group(&self) -> std::ops::Range<usize> {
        let first = self.group;
        self.stated.partition_point(|row| row.type_index < first)..self.stated.len()
    }

    /// `resolve_shapes` (compiler/ml/variant_layout.ml) and
    /// `check_manifest_annotation` (typedecl.ml:1650) of the group.
    ///
    /// OCaml resolves the shapes in rounds, one more level of the group's
    /// abbreviations each, and does so before it looks for cycles. Here no cycle
    /// is left, so a declaration is resolved after the one its manifest leads to.
    /// A shape has no error, so when it is computed cannot be seen.
    ///
    /// Cost: one test for a unit that states nothing. Else, for each declaration
    /// that does, two walks of its manifest's expansions up to the next that
    /// states a shape, at most 100 (`shape_of`), and the check.
    pub(super) fn check_annotations(
        &mut self,
        annot: &mut Annot<'_>,
        group: &[TypeDeclaration],
    ) -> Result<(), Stop> {
        let stated = self.stated_of_group();
        if stated.is_empty() {
            return Ok(());
        }
        // An expansion can bind a variable of a use, as in `check_constraints`.
        let token = annot.c.g.speculate();
        let checked = self.annotations_of(annot, group, stated);
        annot.c.restore(token);
        annot.c.cleanup_abbrev();
        checked
    }

    /// [`Decls::check_annotations`] of the rows `stated`.
    fn annotations_of(
        &mut self,
        annot: &mut Annot<'_>,
        group: &[TypeDeclaration],
        stated: std::ops::Range<usize>,
    ) -> Result<(), Stop> {
        let mut waiting = Vec::new();
        for row in stated.clone() {
            waiting.push(row);
            while let Some(&row) = waiting.last() {
                if !std::mem::replace(&mut self.stated[row].met, true)
                    && let Some(next) = self.leads_to(annot, row)
                {
                    waiting.push(next);
                    continue;
                }
                waiting.pop();
                self.resolve(annot, row);
            }
        }
        for row in stated {
            #[cfg(test)]
            super::steps::tick();
            let Stated {
                type_index,
                ref annotation,
                ..
            } = self.stated[row];
            let decl = self.rows[type_index as usize];
            if decl.manifest.0 == NONE {
                continue;
            }
            let private = match decl.flags & PRIVATE {
                0 => PrivateFlag::Public,
                _ => PrivateFlag::Private,
            };
            let mut types = Types {
                decls: self,
                annot,
                stop: None,
            };
            let checked = check_annotation_of(&mut types, annotation, decl.manifest, private);
            if let Some(reason) = types.stop {
                return Err(Stop::Declined(reason));
            }
            if let Err(error) = checked {
                let loc = group[(type_index - self.group) as usize].ptype_loc;
                let error = annotation_error((annot.arena.to_location(loc), error));
                return Err(self.refuse_annotation(loc.0, error));
            }
        }
        Ok(())
    }

    /// The first declaration of the group that states a shape, on the expansions of
    /// the manifest of `row`, when it is not resolved. At most 100 expansions.
    fn leads_to(&self, annot: &mut Annot<'_>, row: usize) -> Option<usize> {
        let mut types = Types {
            decls: self,
            annot,
            stop: None,
        };
        let mut ty = self.rows[self.stated[row].type_index as usize].manifest;
        if ty.0 == NONE {
            return None;
        }
        for _ in 0..100 {
            let type_index = types.constructor(ty)?;
            if type_index >= self.group && self.row_of(type_index).flags & STATED != 0 {
                let rows = &self.stated;
                let next = rows
                    .binary_search_by_key(&type_index, |row| row.type_index)
                    .expect("a row for each flag");
                return (!rows[next].met).then_some(next);
            }
            ty = types.expand_once(ty)?;
        }
        None
    }

    /// The shape of `row`, once what its manifest leads to has one. The cost of
    /// `annotated_shape`.
    fn resolve(&mut self, annot: &mut Annot<'_>, row: usize) {
        let Stated {
            type_index,
            ref annotation,
            ..
        } = self.stated[row];
        let manifest = self.rows[type_index as usize].manifest;
        let mut types = Types {
            decls: self,
            annot,
            stop: None,
        };
        let shape = annotated_shape(
            &mut types,
            Some(annotation.clone()),
            (manifest.0 != NONE).then_some(manifest),
        );
        self.stated[row].shape = shape;
    }
}
