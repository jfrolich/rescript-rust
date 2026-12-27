//! What a declaration states about its values at run time: `@notUndefined`,
//! `@instanceOf` and `@typeOf`; `@unboxed`, `@tag` and `@as` (CHECKER_REWRITE
//! 10.25, decisions 185 to 190).
//!
//! The rules are those of `types/variant_layout.rs`, which today's checker has
//! too. Here is what they ask of a type of this checker.
//!
//! Almost no declaration states anything, so what one does is a row of
//! [`Decls::stated`] or of [`Decls::represented`], and the declaration has
//! [`STATED`].

use super::Stop;
use super::decl::{
    ABSTRACT, DeclErrorKind, DeclRow, Decls, MEMBER_FIELDS, MEMBER_RESULT, MemberRow, NOT_LOCAL,
    OPEN, PRIVATE, RECORD, RECORD_ARRAY, STATED, Spelled, VARIANT, predefined_index,
};
use super::decl_properties::is_constant_variant;
use super::expand::ExpandMode;
use super::graph::{ARROW, CONSTR, NONE, TUPLE, Ty};
use super::scope::Scopes;
use super::segment::{
    ConstructorArgumentsRow, DECL_UNBOXED, DeclarationKind, EXTENDED, ExtraDescriptor, LiteralRow,
    RecordRepresentationRow, RuntimeConstructorRow, Segment,
};
use super::walk::typetexp::Annot;
use crate::parse_arena::ParseArena;
use crate::parser::ast::{
    Attribute, ConstructorArguments, ConstructorDeclaration, MutableFlag, TypeDeclaration, TypeKind,
};
use crate::raw_lambda::typeopt::Abstractness;
use crate::types::PrivateFlag;
use crate::types::typemod::{
    AstUntaggedVariantError, TypeModError, ast_untagged_variant_error,
    check_declaration_runtime_annotation, check_unboxed_on_constructors,
    check_unboxed_type_attributes, parsed_tag_name, process_constructor_tag,
};
use crate::types::variant_layout::{
    Case, Payload, RuntimeAnnotation, RuntimeTypes, Undefinedness, annotated_shape,
    annotation_error, check_annotation_of, is_annotation_attribute, kind_of, layout_of, shape_of,
    undefinedness,
};
use crate::types::variant_runtime::{
    Block, BlockType, ClassName, Configuration, ConstructorCase, Instance, Layout, LiteralTag,
    ShapeAllocation, ShapeBlocks, Tag, ValueShape,
};

/// What an abstract type or an abbreviation of the unit states.
pub struct Stated {
    pub type_index: u32,
    annotation: RuntimeAnnotation,
    /// `type_shape`, once the group is resolved ([`Decls::resolve_shapes`]).
    pub shape: ValueShape,
    /// [`Decls::resolve_shapes`] has met it.
    met: bool,
}

/// How the values of a variant with `@unboxed`, `@tag` or `@as` are
/// represented, or those of a record with `@unboxed`.
pub struct Represented {
    pub type_index: u32,
    /// `type_representation = Unboxed` (compiler/ml/typedecl.ml:451-461): a value
    /// is that of its one field or argument.
    pub unboxed: bool,
    /// `cd_runtime_tag` of each constructor; empty for a record.
    pub tags: Vec<Option<LiteralTag>>,
    /// The `@tag` of the declaration of a variant, which one that spreads it has too.
    pub tag_name: Option<String>,
    /// Of a variant, once the group is closed ([`Decls::lay_out`]).
    pub layout: Option<Layout>,
    /// Of an unboxed type, what decides whether it is immediate.
    pub content: Content,
}

/// What the values of an unboxed type are in the end, as `maybe_pointer_type`
/// (compiler/ml/ctype.ml:4559-4581) asks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Content {
    /// Those of a type with this type index: immediate when that is.
    Constructor(u32),
    /// Those of a closed polymorphic variant whose tags have no argument.
    Constant,
    /// Anything else.
    Pointer,
}

/// Whether `@tag` is one of the attributes. One comparison an attribute.
pub fn has_tag_name(arena: &ParseArena, attributes: &[Attribute]) -> bool {
    attributes
        .iter()
        .any(|(name, _)| arena.get_string(name.txt) == "tag")
}

/// How many contents of unboxed types are looked into
/// (`get_unboxed_type_representation`, compiler/ml/ctype.ml:4619).
const CONTENTS: u32 = 100;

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
    decls: &'a mut Decls,
    annot: &'a mut Annot<'b>,
    /// A question no slice answers yet was asked, and answered with anything.
    stop: Option<Stop>,
}

impl<'a, 'b> Types<'a, 'b> {
    fn new(decls: &'a mut Decls, annot: &'a mut Annot<'b>) -> Self {
        Types {
            decls,
            annot,
            stop: None,
        }
    }

    /// `OwnTypes::declared`.
    fn declared_type(&self, type_index: u32) -> u32 {
        self.annot.st.foreign.own.declared(type_index)
    }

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
        let row = self.decls.row_of(self.declared_type(type_index));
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

    /// The argument of the constructor at `position` of `owner`, the first field of an
    /// inline record, or the field of a record, as declared. `Decls::member_at`, whose decline is kept.
    fn argument(&mut self, owner: u32, position: u32) -> Option<(MemberRow, Ty)> {
        match self.decls.member_at(self.annot, owner, position) {
            Ok(member) => {
                let (types, _) = self.decls.declared_types(&self.annot.c.g, member);
                let member = self.decls.members[member as usize];
                Some((member, self.decls.types[types.start]))
            }
            Err(stop) => {
                self.stop = Some(stop);
                None
            }
        }
    }

    /// Whether the type is `Unboxed` (`type_representation`). O(1), and a binary
    /// search.
    fn is_unboxed(&self, type_index: u32) -> bool {
        match self.declared(type_index) {
            // `unknown` is, around a type that is nowhere declared.
            Declared::Predefined(_) => false,
            Declared::Own(_) => self
                .decls
                .representation(self.declared_type(type_index))
                .is_some_and(|row| row.unboxed),
            Declared::Foreign(segment, declaration) => {
                let decl = segment.type_declarations[declaration as usize];
                decl.flags & DECL_UNBOXED != 0
            }
        }
    }

    /// `get_unboxed_type_representation` (compiler/ml/ctype.ml:4593): the type
    /// whose values those of `ty` are, expanded; `None` after [`CONTENTS`].
    /// For each an expansion of the head, an instance of the argument and a
    /// unification with the parameters.
    fn content(&mut self, ty: Ty) -> Option<Ty> {
        let (mut head, mut constructor) = self.head(ty);
        let mut left = CONTENTS;
        while let Some(owner) = constructor
            && self.is_unboxed(owner)
        {
            if left == 0 {
                return None;
            }
            left -= 1;
            let (member, argument) = self.argument(owner, 0)?;
            let c = &mut *self.annot.c;
            let node = c.g.nodes[argument.0 as usize];
            let poly = node.head & EXTENDED != 0
                && c.extras.descriptors[node.a as usize] == ExtraDescriptor::Poly;
            if poly {
                return Some(argument);
            }
            let mut copies = Vec::with_capacity(1);
            let result = c.instance_constructor(&[argument], member.result, &mut copies);
            // The variables of a constructor with a result are not the parameters.
            if member.flags & MEMBER_RESULT == 0 && c.unify(result, head).is_err() {
                return None;
            }
            (head, constructor) = self.head(copies[0]);
        }
        Some(head)
    }

    /// One type of [`RuntimeTypes::never_undefined`]: whether its values are not
    /// `undefined` by themselves. The arguments whose values are its values too are
    /// pushed on `waiting`. [`shape_of`], [`Types::content`], and 1 step a
    /// constructor of a variant that is met for the first time.
    fn is_defined(&mut self, ty: Ty, waiting: &mut Vec<Ty>, met: &mut Vec<u32>) -> bool {
        if shape_of(self, ty) != ValueShape::Unstated {
            return true;
        }
        let (mut head, mut constructor) = self.head(ty);
        if constructor.is_some_and(|owner| self.is_unboxed(owner))
            && let Some(content) = self.content(head)
        {
            head = content;
            constructor = self.constructor(content);
        }
        let Some(type_index) = constructor else {
            let tag = self.annot.c.g.nodes[head.0 as usize].tag();
            return match self.extra(head) {
                None => tag == TUPLE || tag == ARROW,
                Some(extra) => matches!(
                    extra,
                    ExtraDescriptor::Variant(_) | ExtraDescriptor::Package(_)
                ),
            };
        };
        if shape_of(self, head) != ValueShape::Unstated {
            return true;
        }
        let at = type_index as usize;
        if self.decls.defined.get(at) == Some(&true) {
            return true;
        }
        // The positions of the constructors that are their arguments.
        let mut payloads = Vec::new();
        let defined = match self.declared(type_index) {
            // `unknown` is unboxed, around a type nobody knows.
            Declared::Predefined(at) => ![
                predefined_index("option"),
                predefined_index("unit"),
                predefined_index("unknown"),
            ]
            .contains(&at),
            Declared::Own(row) => match row.kind {
                RECORD => true,
                VARIANT => self.is_defined_variant(type_index, row, &mut payloads),
                _ => {
                    debug_assert!([ABSTRACT, OPEN].contains(&row.kind));
                    false
                }
            },
            Declared::Foreign(segment, declaration) => {
                let decl = segment.type_declarations[declaration as usize];
                match decl.kind {
                    DeclarationKind::Record => true,
                    DeclarationKind::Variant => {
                        is_defined_foreign(segment, declaration, &mut payloads)
                    }
                    DeclarationKind::Abstract | DeclarationKind::Open => false,
                }
            }
        };
        if !defined {
            return false;
        }
        if at >= self.decls.defined.len() {
            self.decls.defined.resize(at + 1, false);
        }
        self.decls.defined[at] = true;
        met.push(type_index);
        for position in payloads {
            match self.argument(type_index, position) {
                Some((_, argument)) => waiting.push(argument),
                None => return false,
            }
        }
        true
    }

    /// The last cases of `cannot_contain_undefined` (compiler/ml/typeopt.ml) for a
    /// variant of the unit. 1 step a constructor of one with a layout of its own.
    fn is_defined_variant(&self, type_index: u32, row: DeclRow, payloads: &mut Vec<u32>) -> bool {
        let members = &self.decls.members[row.members as usize..][..row.member_len as usize];
        let names = members.iter();
        let names = names.map(|member| self.annot.scopes.names.text(member.name));
        let declared = |at: usize| {
            let member = row.members + at as u32;
            self.decls.declared_types(&self.annot.c.g, member)
        };
        let len = |at| {
            let (types, fields) = declared(at);
            (!fields).then_some(types.len())
        };
        if is_option_or_unit(names, len) {
            return false;
        }
        let Some(layout) = self.decls.layout(self.declared_type(type_index)) else {
            return true;
        };
        for (at, case) in layout.constructors.iter().enumerate() {
            #[cfg(test)]
            super::steps::tick();
            let tag = match case {
                ConstructorCase::Constant(tag) => tag,
                ConstructorCase::Block(block) => {
                    // Only a record of one field is that field.
                    if block.is_untagged()
                        && !matches!(declared(at), (types, true) if types.len() != 1)
                    {
                        payloads.push(at as u32);
                    }
                    block.tag()
                }
            };
            if tag.literal == LiteralTag::Undefined {
                return false;
            }
        }
        true
    }
}

/// [`Types::is_defined_variant`] of a variant of another unit. 1 step a
/// constructor.
fn is_defined_foreign(segment: &Segment, declaration: u32, payloads: &mut Vec<u32>) -> bool {
    let pools = &segment.signature;
    let decl = segment.type_declarations[declaration as usize];
    let members = &segment.members[decl.members as usize..][..decl.member_len as usize];
    let arguments = |at: usize| {
        let constructor = pools.constructors[members[at].args as usize];
        pools.constructor_arguments[constructor.arguments as usize]
    };
    let names = members.iter().map(|member| segment.text(member.name));
    let len = |at| match arguments(at) {
        ConstructorArgumentsRow::Tuple(types) => Some(types.len as usize),
        ConstructorArgumentsRow::Record(_) => None,
    };
    if is_option_or_unit(names, len) {
        return false;
    }
    for (at, case) in segment.cases(declaration).iter().enumerate() {
        #[cfg(test)]
        super::steps::tick();
        let literal = match *case {
            RuntimeConstructorRow::Constant { literal, .. }
            | RuntimeConstructorRow::Tagged { literal, .. } => literal,
            RuntimeConstructorRow::Untagged { literal, .. } => {
                // Only a record of one field is that field.
                if !matches!(arguments(at), ConstructorArgumentsRow::Record(fields) if fields.len != 1)
                {
                    payloads.push(at as u32);
                }
                literal
            }
        };
        if pools.literals[literal as usize] == LiteralRow::Undefined {
            return false;
        }
    }
    true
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
            Declared::Own(_) => self.decls.shape(self.declared_type(type_index)).clone(),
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
            Declared::Own(row) if row.kind == RECORD => match row.flags & (RECORD_ARRAY | STATED) {
                0 => Some(BlockType::Object),
                RECORD_ARRAY => array,
                _ => None,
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

    /// `cannot_contain_undefined` (compiler/ml/typeopt.ml:47): no type that is
    /// reached through the arguments of untagged constructors holds `undefined`. A
    /// variant that is met again adds nothing. [`Types::is_defined`] of each,
    /// and a variant found so once in a unit is not asked again.
    fn never_undefined(&mut self, ty: Ty) -> bool {
        let (mut waiting, mut met) = (vec![ty], Vec::new());
        while let Some(ty) = waiting.pop() {
            if !self.is_defined(ty, &mut waiting, &mut met) {
                for type_index in met {
                    self.decls.defined[type_index as usize] = false;
                }
                return false;
            }
        }
        true
    }

    fn is_object(&mut self, ty: Ty) -> bool {
        let (head, _) = self.head(ty);
        matches!(self.extra(head), Some(ExtraDescriptor::Object))
    }

    /// `abstractness` (compiler/ml/typeopt.ml): `Checker::expand_head` and
    /// O(1). No type of a unit that is checked is a parameter of a functor or
    /// locally abstract: a functor and `(type a) => ..` decline.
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
        let row = self.rows[type_index as usize];
        if row.flags & STATED == 0 || row.kind != ABSTRACT {
            return &ValueShape::Unstated;
        }
        let at = self
            .stated
            .binary_search_by_key(&type_index, |row| row.type_index)
            .expect("a row for each flag");
        &self.stated[at].shape
    }

    /// The row of a record or a variant of the unit that says how its values are
    /// represented. O(1) for one that does not; else a binary search.
    pub fn representation(&self, type_index: u32) -> Option<&Represented> {
        let row = self.rows[type_index as usize];
        if row.flags & STATED == 0 || row.kind == ABSTRACT {
            return None;
        }
        let at = self
            .represented
            .binary_search_by_key(&type_index, |row| row.type_index)
            .expect("a row for each flag");
        Some(&self.represented[at])
    }

    /// The layout of a variant of the unit, `None` for the plain one. The cost of
    /// [`Decls::representation`].
    pub fn layout(&self, type_index: u32) -> Option<&Layout> {
        self.representation(type_index)?.layout.as_ref()
    }

    /// Whether the declaration has `@unboxed`, or the error of one that cannot
    /// (compiler/ml/typedecl.ml:432-450). One comparison an attribute.
    pub(super) fn says_unboxed(
        &mut self,
        arena: &ParseArena,
        declaration: &TypeDeclaration,
    ) -> Result<bool, Stop> {
        check_unboxed_type_attributes(arena, declaration)
            .map_err(|error| self.refuse_annotation(declaration.ptype_loc.0, error))
    }

    /// A row of [`Decls::represented`]. O(1).
    pub(super) fn represent(&mut self, type_index: u32, unboxed: bool) {
        self.rows[type_index as usize].flags |= STATED;
        self.represented.push(Represented {
            type_index,
            unboxed,
            tags: Vec::new(),
            tag_name: None,
            layout: None,
            content: Content::Pointer,
        });
    }

    /// The same for a variant, whose constructors have no `@unboxed` of their own
    /// (compiler/ml/typedecl.ml:451-461, 491-513). One comparison an attribute.
    pub(super) fn represent_variant(
        &mut self,
        arena: &ParseArena,
        type_index: u32,
        constructors: &[ConstructorDeclaration],
        unboxed: bool,
    ) -> Result<(), Stop> {
        if let Err(error) = check_unboxed_on_constructors(arena, constructors) {
            let loc = self.rows[type_index as usize].loc;
            return Err(self.refuse_annotation(loc, error));
        }
        let content = match constructors {
            [constructor] => match &constructor.pcd_args {
                ConstructorArguments::Pcstr_tuple(arguments) => !arguments.is_empty(),
                ConstructorArguments::Pcstr_record(labels) => {
                    matches!(labels.as_slice(), [label] if label.pld_mutable == MutableFlag::Immutable)
                }
            },
            _ => false,
        };
        self.represent(type_index, unboxed && content);
        Ok(())
    }

    /// `process_constructor_tag` (compiler/ml/ast_untagged_variants.ml), before the
    /// arguments of the constructor are translated. One comparison an attribute.
    pub(super) fn constructor_tag(
        &mut self,
        arena: &ParseArena,
        constructor: &ConstructorDeclaration,
    ) -> Result<(), Stop> {
        match process_constructor_tag(arena, constructor) {
            Ok(tag) => {
                let row = self.represented.last_mut().expect("the variant's row");
                row.tags.push(tag);
                Ok(())
            }
            Err((loc, error)) => {
                let error = ast_untagged_variant_error(arena.to_location(loc), error);
                Err(self.refuse_annotation(loc.0, error))
            }
        }
    }

    /// The layouts of the variants of the group that have none by their names
    /// alone (compiler/ml/typedecl.ml:1625-1649), and the contents of the unboxed
    /// types. `layout_of`, 1 step a constructor, and [`Types::content`]. Before the
    /// layout of a variant [`Decls::tag_conflict`] of each inline record, also of the
    /// variants without a row here, in the order of the declarations (1633).
    fn lay_out(
        &mut self,
        annot: &mut Annot<'_>,
        group: &[TypeDeclaration],
        rows: std::ops::Range<usize>,
    ) -> Result<(), Stop> {
        let arena = annot.arena;
        // The rows of `fields` whose constructors are judged.
        let mut judged = 0;
        for at in rows {
            let first = self.rows[self.represented[at].type_index as usize].members;
            self.plain_conflicts(annot, group, &mut judged, first)?;
            let Represented {
                type_index,
                unboxed,
                ref tags,
                ..
            } = self.represented[at];
            let row = self.rows[type_index as usize];
            let declaration = &group[(type_index - self.group) as usize];
            if let TypeKind::Ptype_variant(constructors) = &declaration.ptype_kind {
                // They are put before those of each constructor (515-520).
                let declared: Vec<&Attribute> = declaration
                    .ptype_attributes
                    .iter()
                    .filter(|(name, _)| arena.get_string(name.txt) == "tag")
                    .collect();
                let spelled = self.spelled(type_index - self.group);
                let spread = spelled.is_some();
                let mut spelled = spelled
                    .unwrap_or(&[])
                    .iter()
                    .filter(|row| row.is_constructor());
                let mut cases = Vec::with_capacity(tags.len());
                let mut failed = None;
                for (at, (literal, member)) in tags.iter().zip(row.members..).enumerate() {
                    #[cfg(test)]
                    super::steps::tick();
                    let written = spelled
                        .next()
                        .copied()
                        .unwrap_or(Spelled::Written(at as u32));
                    let tag_name = match written {
                        Spelled::Spread(..) => unreachable!("no constructor"),
                        Spelled::Written(at) => {
                            let own = constructors[at as usize].pcd_attributes.iter();
                            match parsed_tag_name(arena, declared.iter().copied().chain(own)) {
                                Ok(tag_name) => tag_name,
                                Err(error) => {
                                    failed = Some((row.loc, NONE, error));
                                    break;
                                }
                            }
                        }
                        Spelled::Given(from, _) => self.given_tag_name(annot, from),
                    };
                    if let Some(&[of, first]) = self.fields.get(judged)
                        && of == member
                    {
                        judged += 1;
                        let tag = tag_name.as_deref();
                        if let Some(error) = self.tag_conflict(annot, member, first, tag) {
                            let loc = match written {
                                Spelled::Written(at) => constructors[at as usize].pcd_loc,
                                _ => declaration.ptype_loc,
                            };
                            let error = ast_untagged_variant_error(arena.to_location(loc), error);
                            failed = Some((loc.0, member, error));
                            break;
                        }
                    }
                    let name = self.members[member as usize].name;
                    let name = annot.scopes.names.text(name);
                    let row = self.members[member as usize];
                    let types = row.types();
                    cases.push(Case {
                        tag: Tag {
                            name: crate::name::Name::new(name),
                            literal: match literal {
                                Some(literal) => literal.clone(),
                                None => LiteralTag::String(name.to_owned()),
                            },
                        },
                        tag_name,
                        payload: match types.len() {
                            _ if row.flags & MEMBER_FIELDS != 0 => Payload::Record,
                            0 => Payload::None,
                            1 => Payload::One(self.types[types.start]),
                            _ => Payload::Many,
                        },
                    });
                }
                if let Some((loc, member, error)) = failed {
                    let stop = self.refuse_annotation(loc, error);
                    // The reporter finds the place of one a spread gives by its row.
                    if let Some(error) = &mut self.error {
                        error.definition = member;
                    }
                    return Err(stop);
                }
                let says_unboxed = declaration
                    .ptype_attributes
                    .iter()
                    .any(|(name, _)| arena.get_string(name.txt) == "unboxed");
                let configuration = Configuration {
                    unboxed: says_unboxed,
                    tag_name: parsed_tag_name(arena, declared.into_iter())
                        .map_err(|error| self.refuse_annotation(row.loc, error))?,
                };
                let mut types = Types::new(self, annot);
                match layout_of(&mut types, configuration, cases.into_iter()) {
                    Ok(layout) => self.represented[at].layout = Some(layout),
                    Err(error) => {
                        // The reporter finds the place of one a spread gives by its row.
                        let member = row.members + error.at as u32;
                        let loc = match spread {
                            true => declaration.ptype_loc,
                            false => constructors[error.at].pcd_loc,
                        };
                        let loc = arena.to_location(loc);
                        let reason = error.reason;
                        let error = TypeModError::InvalidUntaggedVariantDefinition { loc, reason };
                        let stop = self.refuse_annotation(row.loc, error);
                        if let Some(error) = &mut self.error {
                            error.definition = member;
                        }
                        return Err(stop);
                    }
                }
            }
            if unboxed {
                let argument = self.types[self.members[row.members as usize].types().start];
                let mut types = Types::new(self, annot);
                let content = types.content(argument);
                let content = match content.map(|ty| (ty, types.constructor(ty))) {
                    Some((_, Some(constructor))) => Content::Constructor(constructor),
                    Some((ty, None)) if is_constant_variant(types.annot.c, ty) => Content::Constant,
                    _ => Content::Pointer,
                };
                if let Some(stop) = types.stop {
                    return Err(stop);
                }
                self.represented[at].content = content;
            }
        }
        self.plain_conflicts(annot, group, &mut judged, NONE)
    }

    /// [`Decls::tag_conflict`] of the inline records from row `judged` of `fields` on,
    /// of constructors before row `end`: those of variants that have no `@tag` and no
    /// spread. 1 step an inline record and those of `tag_conflict`.
    fn plain_conflicts(
        &mut self,
        annot: &Annot<'_>,
        group: &[TypeDeclaration],
        judged: &mut usize,
        end: u32,
    ) -> Result<(), Stop> {
        while let Some(&[member, first]) = self.fields.get(*judged)
            && member < end
        {
            #[cfg(test)]
            super::steps::tick();
            *judged += 1;
            let Some(error) = self.tag_conflict(annot, member, first, None) else {
                continue;
            };
            // Cold: the declaration of the constructor.
            let (row, declaration) = (self.rows[self.group as usize..].iter().zip(group))
                .find(|(row, _)| {
                    row.kind == VARIANT
                        && (row.members..row.members + row.member_len).contains(&member)
                })
                .expect("the variant of a constructor");
            let TypeKind::Ptype_variant(constructors) = &declaration.ptype_kind else {
                unreachable!("a variant");
            };
            let loc = constructors[(member - row.members) as usize].pcd_loc;
            let error = ast_untagged_variant_error(annot.arena.to_location(loc), error);
            return Err(self.refuse_annotation(loc.0, error));
        }
        Ok(())
    }

    /// `check_tag_field_conflicts` (compiler/ml/ast_untagged_variants.ml:585-612) of the
    /// constructor `member`, whose fields start at row `first`: one has at run time the
    /// name of the field that holds the tag, `tag_name` or else the constructor's own
    /// name. 1 step a field, and a binary search for one with a name of its own there.
    fn tag_conflict(
        &self,
        annot: &Annot<'_>,
        member: u32,
        first: u32,
        tag_name: Option<&str>,
    ) -> Option<AstUntaggedVariantError> {
        let names = &annot.scopes.names;
        let row = self.members[member as usize];
        for field in first..first + row.types().len() as u32 {
            #[cfg(test)]
            super::steps::tick();
            let runtime = self.runtime_name(field);
            let same = match tag_name {
                Some(tag_name) => names.text(runtime) == tag_name,
                None => runtime == row.name,
            };
            if same {
                return Some(AstUntaggedVariantError::TagFieldNameConflict {
                    constructor_name: names.text(row.name).to_owned(),
                    field_name: names.text(self.members[field as usize].name).to_owned(),
                    runtime_value: names.text(runtime).to_owned(),
                });
            }
        }
        None
    }

    /// The name of the field with the tag of the constructor `member`, which a spread
    /// gives, as the layout of its own variant has it. Two binary searches.
    fn given_tag_name(&self, annot: &Annot<'_>, member: u32) -> Option<String> {
        let (owner, position) = self.place_of(&annot.c.g, member);
        let run = self.known_members(owner);
        if run.row != NONE {
            let row = annot.st.foreign.rows[run.row as usize];
            let segment = &*annot.scopes.units[row.unit as usize].segment;
            return match segment.cases(row.declaration)[position as usize] {
                RuntimeConstructorRow::Tagged { tag_name, .. } if tag_name != NONE => {
                    Some(segment.text(tag_name).to_owned())
                }
                _ => None,
            };
        }
        let owner = annot.st.foreign.own.declared(owner);
        match &self.layout(owner)?.constructors[position as usize] {
            ConstructorCase::Block(Block::Tagged(tagged)) => tagged.tag_name.clone(),
            ConstructorCase::Block(Block::Untagged { .. }) | ConstructorCase::Constant(_) => None,
        }
    }

    /// `compare_runtime_annotations` (compiler/ml/includecore.ml:535-566): whether `own`,
    /// a type of the unit over its parameters, has the values that `wanted`, what an
    /// interface states of it, says. The questions of [`undefinedness`], or [`kind_of`].
    pub(super) fn has_shape(
        &mut self,
        annot: &mut Annot<'_>,
        own: Ty,
        wanted: &ValueShape,
    ) -> Result<bool, Stop> {
        // As in `check_annotations`.
        let token = annot.c.g.speculate();
        let mut types = Types::new(self, annot);
        let same = match wanted {
            ValueShape::Unstated => true,
            ValueShape::NeverUndefined => matches!(
                undefinedness(&mut types, own),
                Undefinedness::CannotBeUndefined | Undefinedness::Unseen
            ),
            ValueShape::RecognizedAs(shape) => {
                kind_of(&mut types, own).as_ref() == Some(&shape.block_type)
            }
        };
        let stop = types.stop;
        annot.c.restore(token);
        annot.c.cleanup_abbrev();
        stop.map_or(Ok(same), Err)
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

    /// `resolve_shapes` (compiler/ml/variant_layout.ml) and
    /// `check_manifest_annotation` (typedecl.ml:1650) of the group, and between them
    /// [`Decls::lay_out`].
    ///
    /// OCaml resolves the shapes in rounds, one more level of the group's
    /// abbreviations each, and does so before it looks for cycles. Here no cycle
    /// is left, so a declaration is resolved after the one its manifest leads to.
    /// A shape has no error, so when it is computed cannot be seen.
    ///
    /// Cost: three tests for a unit that states nothing and has no inline record. Else two binary searches; the
    /// cost of [`Decls::lay_out`]; and for each annotated declaration
    /// two walks of its manifest's expansions up to the next that
    /// states a shape, at most 100 (`shape_of`), and the check.
    pub(super) fn check_annotations(
        &mut self,
        annot: &mut Annot<'_>,
        group: &[TypeDeclaration],
    ) -> Result<(), Stop> {
        let first = self.group;
        let stated = self.stated.partition_point(|row| row.type_index < first)..self.stated.len();
        let rows = &self.represented;
        let represented = rows.partition_point(|row| row.type_index < first)..rows.len();
        if stated.is_empty() && represented.is_empty() && self.fields.is_empty() {
            return Ok(());
        }
        // An expansion can bind a variable of a use, as in `check_constraints`.
        let token = annot.c.g.speculate();
        let checked = self.annotations_of(annot, group, stated, represented);
        annot.c.restore(token);
        annot.c.cleanup_abbrev();
        checked
    }

    /// [`Decls::check_annotations`] of the rows `stated` and `represented`.
    fn annotations_of(
        &mut self,
        annot: &mut Annot<'_>,
        group: &[TypeDeclaration],
        stated: std::ops::Range<usize>,
        represented: std::ops::Range<usize>,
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
        self.lay_out(annot, group, represented)?;
        for row in stated {
            #[cfg(test)]
            super::steps::tick();
            let Stated {
                type_index,
                ref annotation,
                ..
            } = self.stated[row];
            let annotation = annotation.clone();
            let decl = self.rows[type_index as usize];
            if decl.manifest.0 == NONE {
                continue;
            }
            let private = match decl.flags & PRIVATE {
                0 => PrivateFlag::Public,
                _ => PrivateFlag::Private,
            };
            let mut types = Types::new(self, annot);
            let checked = check_annotation_of(&mut types, &annotation, decl.manifest, private);
            if let Some(stop) = types.stop {
                return Err(stop);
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
    fn leads_to(&mut self, annot: &mut Annot<'_>, row: usize) -> Option<usize> {
        let mut ty = self.rows[self.stated[row].type_index as usize].manifest;
        if ty.0 == NONE {
            return None;
        }
        let group = self.group;
        let mut types = Types::new(self, annot);
        for _ in 0..100 {
            let type_index = types.constructor(ty)?;
            let decls = &*types.decls;
            let next = decls.row_of(type_index);
            if type_index >= group && next.kind == ABSTRACT && next.flags & STATED != 0 {
                let rows = &decls.stated;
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
        let annotation = annotation.clone();
        let manifest = self.rows[type_index as usize].manifest;
        let shape = annotated_shape(
            &mut Types::new(self, annot),
            Some(annotation),
            (manifest.0 != NONE).then_some(manifest),
        );
        self.stated[row].shape = shape;
    }
}
