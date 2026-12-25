//! Runtime shapes and canonical layouts of type declarations.
//!
//! Port of `compiler/ml/variant_layout.ml` together with the runtime
//! annotation part of `compiler/ml/ast_untagged_variants.ml`
//! (`process_runtime_annotation`, `check_runtime_annotation`,
//! `unsupported_class`, `is_class_path`) and `Typedecl.check_manifest_annotation`.
//!
//! A declaration's `@notUndefined`, `@instanceOf` or `@typeOf` is resolved
//! once, when the type is declared, into its `type_shape`
//! ([`resolve_shapes`], [`declaration_shape`]). Readers take the shape of the
//! first type on an expansion chain that states one ([`value_shape`]).

use crate::ident::Ident;
use crate::location::Location;
use crate::raw_lambda::typeopt::Abstractness;
use crate::types::PrivateFlag;
use crate::types::context::TypeContext;
use crate::types::decl::{
    ConstructorArguments, ConstructorDeclaration, RecordRepresentation, TypeDeclaration, TypeKind,
};
use crate::types::env::Env;
use crate::types::path::Path;
use crate::types::type_expr::{TypeDesc, TypeExprRef};
use crate::types::typemod::{AstUntaggedVariantError, TypeModError, TypeModResult};
use crate::types::variant_runtime::{
    Block, BlockType, ClassBlocks, ClassName, Configuration, ConstructorCase, Instance, Layout, LiteralTag,
    ShapeAllocation, ShapeBlocks, ShapeString, Tag, TaggedBlock, ValueShape,
};

/// ast_untagged_variants.ml `runtime_annotation`: what `@notUndefined`,
/// `@instanceOf` or `@typeOf` on a type declaration states about the runtime
/// representation of its values.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum RuntimeAnnotation {
    /// Values that are never `undefined`.
    NotUndefined,
    /// Instances of this class: a global, or with `@module`, an export.
    InstanceOf(ClassName),
    /// Values with this `typeof`.
    TypeOf(BlockType),
}

const NOT_UNDEFINED: &str = "notUndefined";
const INSTANCE_OF: &str = "instanceOf";
const TYPE_OF: &str = "typeOf";

/// Where an `@instanceOf` class is found, as for an external.
const CLASS_MODULE: &str = "module";
const CLASS_SCOPE: &str = "scope";

/// ast_untagged_variants.ml `invalid_scope`: why the properties of a
/// `@scope` cannot lead to an `@instanceOf` class.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvalidScope {
    /// The payload is not a string or a tuple of identifiers.
    NotProperties,
    /// Without `@module`, the first property is a global, which is named
    /// like this keyword.
    KeywordGlobal(String),
    /// The first property is `globalThis`.
    ScopeThroughGlobalThis,
}

/// ast_untagged_variants.ml `missing_class`: why a declaration with
/// `@module` or `@scope` has no `@instanceOf` class for them to locate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MissingClass {
    /// An abstract type or an abbreviation.
    NoAnnotation,
    /// Names the `@typeOf` or `@notUndefined` it has instead.
    OtherAnnotation(&'static str),
    /// A record, a variant or an extensible type.
    RepresentedType,
}

/// ast_untagged_variants.ml `unsupported_class`: why a syntactically valid
/// `@instanceOf` path is still not accepted.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UnsupportedClass {
    /// The path starts with `globalThis.`, which the compiler adds itself.
    ThroughGlobalThis,
    /// Names the `@typeOf` that says the same.
    EveryValueOf(&'static str),
    /// Names the `@typeOf` of the wrapped primitive.
    WrapperOf(&'static str),
    /// `Array`, whose instances `Array.isArray` recognizes.
    ArrayClass,
    /// A global that is not a class.
    NotAClass,
}

/// ast_untagged_variants.ml `unsupported_class`. Classes nested in
/// namespaces, such as `Intl.Locale`, are not checked.
fn unsupported_class(name: &str) -> Option<UnsupportedClass> {
    let segments: Vec<&str> = name.split('.').collect();
    match segments.as_slice() {
        ["globalThis", _, ..] => Some(UnsupportedClass::ThroughGlobalThis),
        [global] => match *global {
            "Object" => Some(UnsupportedClass::EveryValueOf("object")),
            "Function" => Some(UnsupportedClass::EveryValueOf("function")),
            "Array" => Some(UnsupportedClass::ArrayClass),
            "String" => Some(UnsupportedClass::WrapperOf("string")),
            "Number" => Some(UnsupportedClass::WrapperOf("number")),
            "Boolean" => Some(UnsupportedClass::WrapperOf("boolean")),
            "BigInt" => Some(UnsupportedClass::WrapperOf("bigint")),
            "Symbol" => Some(UnsupportedClass::WrapperOf("symbol")),
            "globalThis" | "undefined" | "NaN" | "Infinity" | "Math" | "JSON" | "Reflect"
            | "Atomics" | "Intl" | "Proxy" => Some(UnsupportedClass::NotAClass),
            _ => None,
        },
        _ => None,
    }
}

/// ast_untagged_variants.ml `is_identifier`.
fn is_identifier(segment: &str) -> bool {
    fn is_start(c: u8) -> bool {
        c.is_ascii_alphabetic() || c == b'_' || c == b'$'
    }
    let bytes = segment.as_bytes();
    !bytes.is_empty()
        && is_start(bytes[0])
        && bytes.iter().all(|c| c.is_ascii_digit() || is_start(*c))
}

/// ast_untagged_variants.ml `is_export_path`: a path of properties of a
/// module's exports, such as `default` or `shapes.Mesh`; properties may be
/// named like keywords.
fn is_export_path(name: &str) -> bool {
    name.split('.').all(is_identifier)
}

/// ast_untagged_variants.ml `is_class_path`: a dot-separated list of
/// identifiers whose first one is not a JavaScript keyword. Properties may be
/// named like keywords.
fn is_class_path(name: &str) -> bool {
    let global = name.split('.').next().unwrap_or_default();
    is_export_path(name) && !crate::js_ir::printer::is_js_keyword(global)
}

pub(crate) fn runtime_attribute_name(annotation: &RuntimeAnnotation) -> &'static str {
    match annotation {
        RuntimeAnnotation::NotUndefined => NOT_UNDEFINED,
        RuntimeAnnotation::InstanceOf(_) => INSTANCE_OF,
        RuntimeAnnotation::TypeOf(_) => TYPE_OF,
    }
}

/// ast_untagged_variants.ml `typeof_name`: a `@typeOf` states one of the
/// kinds `typeof` recognizes.
fn typeof_name(block_type: &BlockType) -> &'static str {
    block_type.typeof_name().unwrap_or("object")
}

/// ast_untagged_variants.ml `runtime_annotation_to_string`.
fn runtime_annotation_to_string(annotation: &RuntimeAnnotation) -> String {
    match annotation {
        RuntimeAnnotation::NotUndefined => format!("@{NOT_UNDEFINED}"),
        RuntimeAnnotation::InstanceOf(ClassName {
            module_: None,
            path,
        }) => format!("@{INSTANCE_OF}(\"{path}\")"),
        RuntimeAnnotation::InstanceOf(ClassName {
            module_: Some(module_),
            path,
        }) => format!(
            "@{CLASS_MODULE}(\"{}\") @{INSTANCE_OF}(\"{path}\")",
            crate::string_literal::encode_js_string(module_)
        ),
        RuntimeAnnotation::TypeOf(block_type) => {
            format!("@{TYPE_OF}(\"{}\")", typeof_name(block_type))
        }
    }
}

/// ast_untagged_variants.ml `describe_declared_values`: what a
/// declaration's annotations state about its values, for error messages.
pub(crate) fn describe_declared_values(block_type: Option<&BlockType>) -> String {
    match block_type {
        Some(BlockType::Instance(Instance::Class {
            name, ancestors, ..
        })) if ancestors.is_empty() => {
            format!("instances of {name}")
        }
        Some(BlockType::Instance(Instance::Class {
            name, ancestors, ..
        })) => {
            format!(
                "instances of {name}, a subclass of {}",
                ancestors
                    .iter()
                    .map(ClassName::to_string)
                    .collect::<Vec<_>>()
                    .join(" and ")
            )
        }
        Some(BlockType::Instance(Instance::Array(_))) => "arrays".to_string(),
        Some(block_type) => format!("typeof \"{}\"", typeof_name(block_type)),
        None => "no stated class or typeof".to_string(),
    }
}

/// One attribute as `process_runtime_annotation` reads it: its name, the
/// semantic string of its payload, and the location of its name.
pub(crate) struct AnnotationAttribute<'a> {
    pub name: &'a str,
    /// `Ast_payload.semantic_string_of_payload`, or the location of the
    /// template it raises on.
    pub semantic: Result<Option<String>, Location>,
    /// For a `@scope`, ast_untagged_variants.ml `strings_of_payload`: the
    /// strings of a payload such as `"a"` or `("a", "b")`.
    pub strings: Option<Vec<String>>,
    pub loc: Location,
}

/// Whether `process_runtime_annotation` reads the attribute named `name`.
pub(crate) fn is_annotation_attribute(name: &str) -> bool {
    matches!(
        name,
        NOT_UNDEFINED | INSTANCE_OF | TYPE_OF | CLASS_MODULE | CLASS_SCOPE
    )
}

/// Whether `name` is `@scope`, whose payload `strings_of_payload` reads.
pub(crate) fn is_scope_attribute(name: &str) -> bool {
    name == CLASS_SCOPE
}

/// ast_untagged_variants.ml `class_of_attributes`: the class at the path
/// `name` of `@instanceOf(name)`, read through the properties of `@scope` in
/// `attrs`, among the exports of the module of `@module` or else among the
/// globals. `name` is `None` when the payload of `@instanceOf` is not a
/// string; `loc` is the `@instanceOf`'s.
fn class_of_attributes(
    loc: Location,
    attrs: &[AnnotationAttribute<'_>],
    name: Option<String>,
    attribute_loc: impl Fn(Location) -> Location,
) -> AnnotationResult<ClassName> {
    let attribute = |txt: &str| -> AnnotationResult<Option<&AnnotationAttribute<'_>>> {
        let mut found = attrs.iter().filter(|attr| attr.name == txt);
        match (found.next(), found.next()) {
            (None, _) => Ok(None),
            (Some(attr), None) => Ok(Some(attr)),
            (Some(_), Some(second)) => Err(AnnotationError::Untagged(
                attribute_loc(second.loc),
                AstUntaggedVariantError::DuplicateRuntimeAnnotation(txt.to_string()),
            )),
        }
    };
    let module_ = match attribute(CLASS_MODULE)? {
        None => None,
        Some(attr) => match attr.semantic.clone().map_err(AnnotationError::InvalidStringEscape)? {
            Some(module_) if !module_.is_empty() => Some(module_),
            _ => {
                return Err(AnnotationError::Untagged(
                    attribute_loc(attr.loc),
                    AstUntaggedVariantError::InvalidClassModule,
                ));
            }
        },
    };
    let scopes = match attribute(CLASS_SCOPE)? {
        None => Vec::new(),
        Some(attr) => {
            let invalid = |reason| {
                AnnotationError::Untagged(
                    attribute_loc(attr.loc),
                    AstUntaggedVariantError::InvalidClassScope(reason),
                )
            };
            match &attr.strings {
                Some(scopes) if !scopes.is_empty() && scopes.iter().all(|s| is_identifier(s)) => {
                    // Without `@module`, the first property is a global.
                    if module_.is_none() {
                        if scopes[0] == "globalThis" {
                            return Err(invalid(InvalidScope::ScopeThroughGlobalThis));
                        }
                        if crate::js_ir::printer::is_js_keyword(&scopes[0]) {
                            return Err(invalid(InvalidScope::KeywordGlobal(scopes[0].clone())));
                        }
                    }
                    scopes.clone()
                }
                _ => return Err(invalid(InvalidScope::NotProperties)),
            }
        }
    };
    let path_of = |name: &str| {
        let mut path = scopes.join(".");
        if !path.is_empty() {
            path.push('.');
        }
        path.push_str(name);
        path
    };
    match (module_, name) {
        // Any export can be a class.
        (Some(module_), Some(name)) if is_export_path(&name) => Ok(ClassName {
            module_: Some(module_),
            path: path_of(&name),
        }),
        (Some(module_), _) => Err(AnnotationError::Untagged(
            loc,
            AstUntaggedVariantError::InvalidModuleClass(module_),
        )),
        (None, Some(name)) => {
            let path = path_of(&name);
            if !is_class_path(&path) {
                return Err(AnnotationError::Untagged(
                    loc,
                    AstUntaggedVariantError::InvalidInstanceOf,
                ));
            }
            match unsupported_class(&path) {
                None => Ok(ClassName::global(path)),
                Some(reason) => Err(AnnotationError::Untagged(
                    loc,
                    AstUntaggedVariantError::UnsupportedInstanceOf(path, reason),
                )),
            }
        }
        (None, None) => Err(AnnotationError::Untagged(
            loc,
            AstUntaggedVariantError::InvalidInstanceOf,
        )),
    }
}

pub(crate) type AnnotationResult<T> = Result<T, AnnotationError>;

/// An error `process_runtime_annotation` raises.
pub(crate) enum AnnotationError {
    /// `Ast_untagged_variants.Error`.
    Untagged(Location, AstUntaggedVariantError),
    /// `Ast_payload.semantic_string_of_payload` on a template with an
    /// invalid escape.
    InvalidStringEscape(Location),
}

impl From<(Location, AstUntaggedVariantError)> for AnnotationError {
    fn from((loc, error): (Location, AstUntaggedVariantError)) -> Self {
        AnnotationError::Untagged(loc, error)
    }
}

/// ast_untagged_variants.ml `process_runtime_annotation`: the
/// `@notUndefined`, `@instanceOf` or `@typeOf` annotation among `attrs`,
/// validated, with the `@module` and `@scope` of an `@instanceOf`. An
/// attribute without a location is reported at `loc`.
pub(crate) fn process_runtime_annotation<'a>(
    attrs: impl IntoIterator<Item = AnnotationAttribute<'a>>,
    loc: Location,
) -> AnnotationResult<Option<RuntimeAnnotation>> {
    let attrs: Vec<AnnotationAttribute<'a>> = attrs.into_iter().collect();
    // ast_untagged_variants.ml `attribute_loc`.
    let attribute_loc = |attr_loc: Location| if attr_loc.is_none() { loc } else { attr_loc };
    let mut annotations = Vec::new();
    for attr in &attrs {
        let attr_loc = attribute_loc(attr.loc);
        let annotation = if attr.name == NOT_UNDEFINED {
            RuntimeAnnotation::NotUndefined
        } else if attr.name == INSTANCE_OF {
            let name = attr
                .semantic
                .clone()
                .map_err(AnnotationError::InvalidStringEscape)?;
            RuntimeAnnotation::InstanceOf(class_of_attributes(
                attr_loc,
                &attrs,
                name,
                attribute_loc,
            )?)
        } else if attr.name == TYPE_OF {
            match attr
                .semantic
                .clone()
                .map_err(AnnotationError::InvalidStringEscape)?
            {
                Some(name) => match BlockType::of_typeof(&name) {
                    Some(block_type) => RuntimeAnnotation::TypeOf(block_type),
                    None => {
                        return Err(AnnotationError::Untagged(
                            attr_loc,
                            AstUntaggedVariantError::InvalidTypeOf(name),
                        ));
                    }
                },
                None => {
                    return Err(AnnotationError::Untagged(
                        attr_loc,
                        AstUntaggedVariantError::InvalidTypeOf(String::new()),
                    ));
                }
            }
        } else {
            continue;
        };
        annotations.push(annotation);
    }
    match annotations.as_slice() {
        [] => Ok(None),
        [_] => Ok(annotations.pop()),
        [first, second, ..] => Err(AnnotationError::Untagged(
            loc,
            if runtime_attribute_name(first) == runtime_attribute_name(second) {
                AstUntaggedVariantError::DuplicateRuntimeAnnotation(
                    runtime_attribute_name(first).to_string(),
                )
            } else {
                AstUntaggedVariantError::ConflictingRuntimeAnnotations
            },
        )),
    }
}

/// The attributes of a declaration as `process_runtime_annotation` reads
/// them.
pub(crate) fn decl_annotation_attributes<'a>(
    ctx: &'a TypeContext,
    attrs: &'a [crate::types::decl::Attribute],
) -> impl Iterator<Item = AnnotationAttribute<'a>> + 'a {
    attrs.iter().map(move |attr| AnnotationAttribute {
        name: attr.attr_name.txt.as_str(),
        semantic: attr
            .attr_payload
            .semantic_string()
            .map(|semantic| semantic.map(str::to_string))
            .map_err(|loc| ctx.resolve_loc(loc)),
        strings: if is_scope_attribute(&attr.attr_name.txt) {
            match &attr.attr_payload {
                crate::types::decl::AttributePayload::StrTuple(strings) => Some(strings.clone()),
                payload => match payload.semantic_string() {
                    Ok(Some(string)) => Some(vec![string.to_string()]),
                    Ok(None) | Err(_) => None,
                },
            }
        } else {
            None
        },
        loc: if is_annotation_attribute(&attr.attr_name.txt) {
            ctx.resolve_loc(attr.attr_name.loc)
        } else {
            Location::none()
        },
    })
}

/// The runtime annotation of a declaration accepted when it was declared
/// (`process_runtime_annotation decl.type_attributes`, without a location).
fn declared_runtime_annotation(
    ctx: &TypeContext,
    decl: &TypeDeclaration,
) -> AnnotationResult<Option<RuntimeAnnotation>> {
    process_runtime_annotation(
        decl_annotation_attributes(ctx, &decl.type_attributes),
        Location::none(),
    )
}

/// The runtime annotation a declaration states, as it is written, for
/// printing it (printtyp.ml `tree_of_type_decl`); a malformed one was
/// reported when the declaration was typed and is left out.
pub(crate) fn stated_runtime_annotation(
    ctx: &TypeContext,
    decl: &TypeDeclaration,
) -> Option<String> {
    match declared_runtime_annotation(ctx, decl) {
        Ok(Some(annotation)) => Some(runtime_annotation_to_string(&annotation)),
        Ok(None) | Err(_) => None,
    }
}

pub(crate) fn annotation_error(err: impl Into<AnnotationError>) -> TypeModError {
    match err.into() {
        AnnotationError::Untagged(loc, error) => {
            TypeModError::AstUntaggedVariantError { loc, error }
        }
        AnnotationError::InvalidStringEscape(loc) => TypeModError::InvalidStringEscape { loc },
    }
}

/// ast_untagged_variants.ml `check_runtime_annotation`: checks the runtime
/// annotations of a declaration whose kind is `is_abstract_or_abbreviation`,
/// and gives the one it has.
pub(crate) fn check_runtime_annotation<'a>(
    loc: Location,
    is_abstract_or_abbreviation: bool,
    attrs: impl IntoIterator<Item = AnnotationAttribute<'a>>,
) -> TypeModResult<Option<RuntimeAnnotation>> {
    let attrs: Vec<AnnotationAttribute<'a>> = attrs.into_iter().collect();
    // `@module` and `@scope` say where the class of an `@instanceOf` is
    // found, so they need one.
    let locations: Vec<(String, Location)> = attrs
        .iter()
        .filter(|attr| attr.name == CLASS_MODULE || attr.name == CLASS_SCOPE)
        .map(|attr| (attr.name.to_string(), attr.loc))
        .collect();
    let annotation = process_runtime_annotation(attrs, loc).map_err(annotation_error)?;
    if let Some(annotation) = &annotation
        && !is_abstract_or_abbreviation
    {
        return Err(annotation_error((
            loc,
            AstUntaggedVariantError::RuntimeAnnotationOnRepresentedType(
                runtime_attribute_name(annotation).to_string(),
            ),
        )));
    }
    let missing = match &annotation {
        Some(RuntimeAnnotation::InstanceOf(_)) => return Ok(annotation),
        Some(annotation) => MissingClass::OtherAnnotation(runtime_attribute_name(annotation)),
        None if is_abstract_or_abbreviation => MissingClass::NoAnnotation,
        None => MissingClass::RepresentedType,
    };
    match locations.into_iter().next() {
        None => Ok(annotation),
        Some((attribute, attr_loc)) => Err(annotation_error((
            if attr_loc.is_none() { loc } else { attr_loc },
            AstUntaggedVariantError::ClassLocationWithoutClass(attribute, missing),
        ))),
    }
}

/// `Env.find_type`.
fn find_type<'a>(
    ctx: &'a TypeContext,
    env: &'a Env,
    path: &Path,
) -> Option<crate::types::decl::TypeDeclarationRef<'a>> {
    crate::types::ctype::lookup_type_decl_for_path(ctx, env, path)
}

/// What the rules of this file ask about a type. Each checker answers for its
/// own types.
pub(crate) trait RuntimeTypes {
    type Type: Copy;
    /// What the declaration of `ty` states, or `None` when `ty` is no declared
    /// type. Its abbreviations are not expanded.
    fn stated(&mut self, ty: Self::Type) -> Option<ValueShape>;
    /// `Ctype.try_expand_once_opt`, through private abbreviations.
    fn expand_once(&mut self, ty: Self::Type) -> Option<Self::Type>;
    /// The payload kind the structure of `ty`, expanded, gives.
    fn structure(&mut self, ty: Self::Type) -> Option<BlockType>;
    /// typeopt.ml `type_cannot_contain_undefined`.
    fn never_undefined(&mut self, ty: Self::Type) -> bool;
    /// Whether `ty`, expanded, is a JavaScript object type.
    fn is_object(&mut self, ty: Self::Type) -> bool;
    fn abstractness(&mut self, ty: Self::Type) -> Abstractness;
    /// The identity of a block that a new shape allocates.
    fn fresh_block(&mut self) -> ShapeAllocation;
}

/// The types of an environment.
pub(crate) struct EnvTypes<'a> {
    pub ctx: &'a TypeContext,
    pub env: &'a Env,
}

impl RuntimeTypes for EnvTypes<'_> {
    type Type = TypeExprRef;

    fn stated(&mut self, ty: TypeExprRef) -> Option<ValueShape> {
        let path = match &*self.ctx.get_desc(self.ctx.repr(ty)) {
            TypeDesc::Tconstr { path, .. } => *path,
            _ => return None,
        };
        let decl = find_type(self.ctx, self.env, &path);
        Some(decl.map_or(ValueShape::Unstated, |decl| decl.type_shape.clone()))
    }

    fn expand_once(&mut self, ty: TypeExprRef) -> Option<TypeExprRef> {
        crate::types::ctype::expand_abbrev_opt_once(
            self.ctx,
            self.env,
            self.ctx.repr(ty),
            crate::types::ctype::Clash::Undo,
        )
        .ok()
        .flatten()
    }

    fn structure(&mut self, ty: TypeExprRef) -> Option<BlockType> {
        let (ctx, env) = (self.ctx, self.env);
        let expanded = crate::types::ctype::expand_head_opt(ctx, env, ty);
        let path = match &*ctx.get_desc(expanded) {
            TypeDesc::Ttuple(_) => {
                return Some(BlockType::Instance(Instance::Array(
                    ShapeAllocation::TUPLE_ARRAY,
                )));
            }
            TypeDesc::Tarrow { .. } => return Some(BlockType::Function),
            TypeDesc::Tobject { .. } => return Some(BlockType::Object),
            TypeDesc::Tconstr { path, .. } => *path,
            _ => return None,
        };
        match find_type(ctx, env, &path)
            .as_deref()
            .map(|decl| &decl.type_kind)
        {
            Some(TypeKind::TypeRecord(_, RecordRepresentation::RecordUnboxed(_))) => None,
            Some(TypeKind::TypeRecord(_, RecordRepresentation::RecordArray)) => Some(
                BlockType::Instance(Instance::Array(ShapeAllocation::RECORD_ARRAY)),
            ),
            Some(TypeKind::TypeRecord(_, _)) => Some(BlockType::Object),
            _ => None,
        }
    }

    fn never_undefined(&mut self, ty: TypeExprRef) -> bool {
        crate::raw_lambda::typeopt::type_cannot_contain_undefined(self.ctx, self.env, ty)
    }

    fn is_object(&mut self, ty: TypeExprRef) -> bool {
        let expanded = crate::types::ctype::expand_head_opt(self.ctx, self.env, ty);
        matches!(&*self.ctx.get_desc(expanded), TypeDesc::Tobject { .. })
    }

    fn abstractness(&mut self, ty: TypeExprRef) -> Abstractness {
        crate::raw_lambda::typeopt::abstractness(self.ctx, self.env, ty)
    }

    fn fresh_block(&mut self) -> ShapeAllocation {
        self.ctx.fresh_shape_allocation()
    }
}

/// variant_layout.ml `value_shape`: the shape stated by the first
/// declaration on the expansion chain of `ty` that states one. The bound of 100
/// ends the walk, since a recursive group's shapes are resolved before its
/// abbreviations are checked for cycles. One question an expansion.
pub(crate) fn shape_of<R: RuntimeTypes>(types: &mut R, mut ty: R::Type) -> ValueShape {
    for _ in 0..100 {
        match types.stated(ty) {
            None => return ValueShape::Unstated,
            Some(ValueShape::Unstated) => {}
            Some(shape) => return shape,
        }
        match types.expand_once(ty) {
            Some(expanded) => ty = expanded,
            None => return ValueShape::Unstated,
        }
    }
    ValueShape::Unstated
}

/// [`shape_of`] a type of `env`.
pub(crate) fn value_shape(ctx: &TypeContext, env: &Env, t: TypeExprRef) -> ValueShape {
    shape_of(&mut EnvTypes { ctx, env }, t)
}

/// variant_layout.ml `recognized_as`: the payload kind `ty` is declared to
/// have.
fn recognized_as<R: RuntimeTypes>(types: &mut R, ty: R::Type) -> Option<BlockType> {
    match shape_of(types, ty) {
        ValueShape::RecognizedAs(shape) => Some(shape.block_type),
        ValueShape::Unstated | ValueShape::NeverUndefined => None,
    }
}

/// variant_layout.ml `payload_kind`: the payload kind of the values of `ty`,
/// the one its declarations state or the one its structure gives. A private
/// abbreviation is expanded like any other. An unboxed record is the value of
/// its field, so it has no kind of its own.
pub(crate) fn kind_of<R: RuntimeTypes>(types: &mut R, ty: R::Type) -> Option<BlockType> {
    recognized_as(types, ty).or_else(|| types.structure(ty))
}

/// [`kind_of`] a type of `env`.
pub(crate) fn payload_kind(ctx: &TypeContext, env: &Env, t: TypeExprRef) -> Option<BlockType> {
    kind_of(&mut EnvTypes { ctx, env }, t)
}

/// typeopt.ml `undefinedness`: whether a type can hold `undefined`, as far
/// as the compiler sees.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Undefinedness {
    CannotBeUndefined,
    Unseen,
    StandsForAnother,
    CanBeUndefined,
}

/// typeopt.ml `undefinedness`: an opaque abstract type or a JavaScript
/// object type has a representation the compiler does not see. At most three
/// questions.
pub(crate) fn undefinedness<R: RuntimeTypes>(types: &mut R, ty: R::Type) -> Undefinedness {
    if types.never_undefined(ty) {
        return Undefinedness::CannotBeUndefined;
    }
    match types.abstractness(ty) {
        Abstractness::Opaque => Undefinedness::Unseen,
        Abstractness::StandsForAnother => Undefinedness::StandsForAnother,
        Abstractness::NotAbstract if types.is_object(ty) => Undefinedness::Unseen,
        Abstractness::NotAbstract => Undefinedness::CanBeUndefined,
    }
}

/// variant_layout.ml `declaration_shape`: what `annotation` states of a
/// declaration, resolved against what the type it abbreviates, `manifest`,
/// states. The cost of [`shape_of`] it.
pub(crate) fn annotated_shape<R: RuntimeTypes>(
    types: &mut R,
    annotation: Option<RuntimeAnnotation>,
    manifest: Option<R::Type>,
) -> ValueShape {
    match annotation {
        None => ValueShape::Unstated,
        Some(RuntimeAnnotation::TypeOf(block_type)) => ValueShape::recognized_as(
            block_type,
            ShapeBlocks {
                block: types.fresh_block(),
            },
        ),
        Some(RuntimeAnnotation::InstanceOf(name)) => {
            // `class_of_attributes` builds a record of its own.
            let name_string = ShapeString::Allocation(types.fresh_block());
            let (ancestors, ancestor_blocks) =
                match manifest.and_then(|manifest| recognized_as(types, manifest)) {
                    Some(BlockType::Instance(Instance::Class {
                        name: inner,
                        ancestors,
                        blocks,
                    })) => {
                        // An annotation repeating the abbreviated type's, as a
                        // module alias does, states no new class: its list of
                        // ancestors is kept. Otherwise a cell holding the
                        // superclass's name string is put in front of it.
                        if inner == name {
                            (ancestors, blocks.ancestors)
                        } else {
                            (
                                std::iter::once(inner).chain(ancestors).collect(),
                                std::iter::once((types.fresh_block(), blocks.name))
                                    .chain(blocks.ancestors)
                                    .collect(),
                            )
                        }
                    }
                    _ => (Vec::new(), Vec::new()),
                };
            ValueShape::recognized_as(
                BlockType::Instance(Instance::Class {
                    name,
                    ancestors,
                    blocks: ClassBlocks {
                        block: types.fresh_block(),
                        name: name_string,
                        ancestors: ancestor_blocks,
                    },
                }),
                ShapeBlocks {
                    block: types.fresh_block(),
                },
            )
        }
        Some(RuntimeAnnotation::NotUndefined) => {
            // Restating a kind the abbreviated type is recognized by keeps it.
            match manifest.map(|manifest| shape_of(types, manifest)) {
                Some(shape @ ValueShape::RecognizedAs(_)) => shape,
                _ => ValueShape::NeverUndefined,
            }
        }
    }
}

/// [`annotated_shape`] of a declaration in `env`.
pub(crate) fn declaration_shape(
    ctx: &TypeContext,
    env: &Env,
    decl: &TypeDeclaration,
) -> TypeModResult<ValueShape> {
    let annotation = declared_runtime_annotation(ctx, decl).map_err(annotation_error)?;
    Ok(annotated_shape(
        &mut EnvTypes { ctx, env },
        annotation,
        decl.type_manifest,
    ))
}

/// variant_layout.ml `resolve_shapes`: the shapes of a group of declarations,
/// which can abbreviate each other. Each round resolves one more level of
/// abbreviation within the group, so the rounds stop when one changes
/// nothing.
pub(crate) fn resolve_shapes(
    ctx: &TypeContext,
    env: &Env,
    ids: &[Ident],
    decls: &[TypeDeclaration],
) -> TypeModResult<Vec<ValueShape>> {
    let with_group = |shapes: &[ValueShape]| {
        let mut env = env.clone();
        for ((id, decl), shape) in ids.iter().zip(decls).zip(shapes) {
            let mut decl = decl.clone();
            decl.type_shape = shape.clone();
            env.store_type(ctx, *id, decl);
        }
        env
    };
    let mut previous: Vec<ValueShape> = decls.iter().map(|d| d.type_shape.clone()).collect();
    let mut round_env = with_group(&previous);
    let mut n = decls.len();
    loop {
        let shapes = decls
            .iter()
            .map(|decl| declaration_shape(ctx, &round_env, decl))
            .collect::<TypeModResult<Vec<_>>>()?;
        if n <= 1 || shapes == previous {
            return Ok(shapes);
        }
        round_env = with_group(&shapes);
        previous = shapes;
        n -= 1;
    }
}

fn invalid_untagged(ctx: &TypeContext, loc: crate::types::DeclLoc, reason: String) -> TypeModError {
    TypeModError::InvalidUntaggedVariantDefinition {
        loc: ctx.resolve_loc(loc),
        reason,
    }
}

/// variant_layout.ml `get_block_type`.
fn get_block_type(
    ctx: &TypeContext,
    env: &Env,
    cstr: &ConstructorDeclaration,
) -> TypeModResult<BlockType> {
    match &cstr.cd_args {
        ConstructorArguments::CstrTuple(args) => match args.as_slice() {
            [ty] => Ok(payload_kind(ctx, env, *ty).unwrap_or(BlockType::Unknown)),
            [_, _, ..] => Err(invalid_untagged(
                ctx,
                cstr.cd_loc,
                format!(
                    "Constructor {} has more than one argument.",
                    cstr.cd_id.name()
                ),
            )),
            [] => unreachable!("nullary constructors have no payload shape"),
        },
        ConstructorArguments::CstrRecord(_) => Ok(BlockType::Object),
    }
}

/// ast_untagged_variants.ml `report_error` of `AtMostOneOfKind`.
fn at_most_one_of_kind(kind: &BlockType) -> String {
    let kind = match kind {
        BlockType::Object => "an object type".to_string(),
        BlockType::Instance(Instance::Array(_)) => {
            "an array, a tuple or a record represented as an array".to_string()
        }
        BlockType::Instance(instance) => format!("an instance of {}", instance.to_ocaml_string()),
        BlockType::Function => "a function type".to_string(),
        BlockType::String => "a string type".to_string(),
        BlockType::Number => "a number type (int or float)".to_string(),
        BlockType::Bigint => "a bigint type".to_string(),
        BlockType::Boolean => "a boolean type".to_string(),
        BlockType::Symbol => "a symbol type".to_string(),
        BlockType::Unknown => "of an unknown type".to_string(),
    };
    format!("At most one case can be {kind}.")
}

/// variant_layout.ml `check_invariant`: the cases of a variant must be told
/// apart at run time: nullary cases and tagged blocks by distinct literals,
/// the untagged payloads of an `@unboxed` variant by distinct kinds.
fn check_invariant(
    ctx: &TypeContext,
    consts: &[(crate::types::DeclLoc, &Tag)],
    blocks: &[(crate::types::DeclLoc, &Block)],
) -> TypeModResult<()> {
    use std::collections::{HashMap, HashSet};
    let mut string_literals_consts: HashSet<String> = HashSet::new();
    let mut string_literals_blocks: HashSet<String> = HashSet::new();
    // Keyed by `literal_value_key`, with the spelling of the literal.
    let mut nonstring_literals_consts: HashMap<String, String> = HashMap::new();
    let mut nonstring_literals_blocks: HashMap<String, String> = HashMap::new();
    let mut check_literal = |is_const: bool, loc: crate::types::DeclLoc, tag: &Tag| {
        let (key, spelling) = match &tag.literal {
            LiteralTag::String(s) => {
                let set = if is_const {
                    &mut string_literals_consts
                } else {
                    &mut string_literals_blocks
                };
                if !set.insert(s.clone()) {
                    return Err(invalid_untagged(
                        ctx,
                        loc,
                        format!("Duplicate literal {s}."),
                    ));
                }
                return Ok(());
            }
            literal @ LiteralTag::Int(i) => (literal.value_key(), i.to_string()),
            literal @ LiteralTag::Float(f) => (literal.value_key(), f.clone()),
            literal @ LiteralTag::BigInt(i) => (literal.value_key(), format!("{i}n")),
            literal @ LiteralTag::Bool(b) => (literal.value_key(), b.to_string()),
            literal @ LiteralTag::Null => (literal.value_key(), "null".to_string()),
            literal @ LiteralTag::Undefined => (literal.value_key(), "undefined".to_string()),
        };
        let map = if is_const {
            &mut nonstring_literals_consts
        } else {
            &mut nonstring_literals_blocks
        };
        match map.get(&key) {
            Some(earlier) if *earlier == spelling => {
                return Err(invalid_untagged(
                    ctx,
                    loc,
                    format!("Duplicate literal {spelling}."),
                ));
            }
            Some(earlier) => {
                return Err(invalid_untagged(
                    ctx,
                    loc,
                    format!("The literal {spelling} is the same JavaScript value as {earlier}."),
                ));
            }
            None => {}
        }
        map.insert(key, spelling);
        Ok(())
    };
    for (loc, tag) in consts {
        check_literal(true, *loc, tag)?;
    }
    let true_and_false_are_cases = {
        let key = |b| LiteralTag::Bool(b).value_key();
        consts
            .iter()
            .any(|(_, tag)| tag.literal.value_key() == key(true))
            && consts
                .iter()
                .any(|(_, tag)| tag.literal.value_key() == key(false))
    };
    // The kinds of the untagged payloads seen so far. A class is identified
    // by its name.
    let mut kinds: Vec<BlockType> = Vec::new();
    let kind_key = |kind: &BlockType| match kind {
        BlockType::Instance(Instance::Class { name, blocks, .. }) => {
            BlockType::Instance(Instance::Class {
                name: name.clone(),
                ancestors: Vec::new(),
                blocks: ClassBlocks {
                    ancestors: Vec::new(),
                    ..blocks.clone()
                },
            })
        }
        kind => kind.clone(),
    };
    for (loc, block) in blocks {
        match block {
            Block::Tagged(TaggedBlock { tag, .. }) => check_literal(false, *loc, tag)?,
            Block::Untagged {
                tag,
                block_type: BlockType::Unknown,
            } => {
                // No check tells an unknown payload apart from another payload.
                if blocks.len() != 1 {
                    return Err(invalid_untagged(
                        ctx,
                        *loc,
                        format!(
                            "Case {} has a payload that is not of one of the recognized shapes (object, array, etc). Then it must be the only case with payloads.",
                            tag.name
                        ),
                    ));
                }
            }
            Block::Untagged { tag, block_type } => {
                // Literal cases are matched before payload cases, so a boolean
                // payload only receives the booleans that are not literal
                // cases. A partial overlap is allowed.
                if *block_type == BlockType::Boolean && true_and_false_are_cases {
                    return Err(invalid_untagged(
                        ctx,
                        *loc,
                        format!(
                            "Case {} can never match: both true and false are already cases of this variant.",
                            tag.name
                        ),
                    ));
                }
                let key = kind_key(block_type);
                if kinds.contains(&key) {
                    return Err(invalid_untagged(ctx, *loc, at_most_one_of_kind(block_type)));
                }
                kinds.push(key);
            }
        }
    }
    Ok(())
}

/// ast_untagged_variants.ml `declared_tag`: a constructor without `@as` is
/// represented by its name.
pub(crate) fn declared_tag(cstr: &ConstructorDeclaration) -> Tag {
    let name = cstr.cd_id.name_atom();
    Tag {
        literal: cstr
            .cd_runtime_tag
            .clone()
            .unwrap_or_else(|| LiteralTag::String(name.to_string())),
        name,
    }
}

/// variant_layout.ml `layout_from_type_variant`. `process_tag_name` reads a
/// constructor's `@tag`.
pub(crate) fn layout_from_type_variant(
    ctx: &TypeContext,
    env: &Env,
    configuration: Configuration,
    cstrs: &[ConstructorDeclaration],
    mut process_tag_name: impl FnMut(&ConstructorDeclaration) -> TypeModResult<Option<String>>,
) -> TypeModResult<Layout> {
    let mut located = Vec::with_capacity(cstrs.len());
    for cstr in cstrs {
        let is_nullary =
            matches!(&cstr.cd_args, ConstructorArguments::CstrTuple(args) if args.is_empty());
        if is_nullary {
            located.push((cstr.cd_loc, ConstructorCase::Constant(declared_tag(cstr))));
        } else {
            let tag = declared_tag(cstr);
            let tag_name = process_tag_name(cstr)?;
            let block = if configuration.unboxed {
                Block::Untagged {
                    tag,
                    block_type: get_block_type(ctx, env, cstr)?,
                }
            } else {
                Block::Tagged(TaggedBlock { tag, tag_name })
            };
            located.push((cstr.cd_loc, ConstructorCase::Block(block)));
        }
    }
    {
        let consts: Vec<_> = located
            .iter()
            .filter_map(|(loc, case)| match case {
                ConstructorCase::Constant(tag) => Some((*loc, tag)),
                ConstructorCase::Block(_) => None,
            })
            .collect();
        let blocks: Vec<_> = located
            .iter()
            .filter_map(|(loc, case)| match case {
                ConstructorCase::Block(block) => Some((*loc, block)),
                ConstructorCase::Constant(_) => None,
            })
            .collect();
        check_invariant(ctx, &consts, &blocks)?;
    }
    Ok(Layout::new(
        configuration,
        located.into_iter().map(|(_, case)| case).collect(),
    ))
}

/// typedecl.ml `check_manifest_annotation`: an annotation on an abbreviation
/// is a claim about the abbreviated type, so it must agree with what the
/// compiler knows about that type.
pub(crate) fn check_manifest_annotation(
    ctx: &TypeContext,
    loc: Location,
    env: &Env,
    decl: &TypeDeclaration,
) -> TypeModResult<()> {
    let annotation = declared_runtime_annotation(ctx, decl).map_err(annotation_error)?;
    let (Some(annotation), Some(manifest)) = (annotation, decl.type_manifest) else {
        return Ok(());
    };
    let types = &mut EnvTypes { ctx, env };
    check_annotation_of(types, &annotation, manifest, decl.type_private)
        .map_err(|error| annotation_error((loc, error)))
}

/// [`check_manifest_annotation`] of `outer` on an abbreviation of `manifest`.
/// The cost of [`kind_of`] it, and of its undefinedness or abstractness.
pub(crate) fn check_annotation_of<R: RuntimeTypes>(
    types: &mut R,
    outer: &RuntimeAnnotation,
    manifest: R::Type,
    private: PrivateFlag,
) -> Result<(), AstUntaggedVariantError> {
    let error = |error: AstUntaggedVariantError| Err(error);
    let name = runtime_attribute_name(outer).to_string();
    let stands_for_another = || {
        error(AstUntaggedVariantError::RuntimeAnnotationOnTypeParameter(
            name.clone(),
        ))
    };
    let unrelated = || {
        error(AstUntaggedVariantError::RuntimeAnnotationOnUnrelatedType(
            name.clone(),
        ))
    };
    match (outer, kind_of(types, manifest)) {
        (RuntimeAnnotation::NotUndefined, _) => match undefinedness(types, manifest) {
            Undefinedness::CannotBeUndefined | Undefinedness::Unseen => Ok(()),
            Undefinedness::StandsForAnother => stands_for_another(),
            Undefinedness::CanBeUndefined => unrelated(),
        },
        (RuntimeAnnotation::InstanceOf(_) | RuntimeAnnotation::TypeOf(_), None) => {
            match types.abstractness(manifest) {
                Abstractness::Opaque => match outer {
                    // Two public abbreviations of one type would declare its
                    // values instances of two classes.
                    RuntimeAnnotation::InstanceOf(name) if private == PrivateFlag::Public => error(
                        AstUntaggedVariantError::ClassOnPublicAbbreviation(name.to_string()),
                    ),
                    _ => Ok(()),
                },
                Abstractness::StandsForAnother => stands_for_another(),
                Abstractness::NotAbstract => unrelated(),
            }
        }
        (RuntimeAnnotation::TypeOf(block_type), Some(inner)) if *block_type == inner => Ok(()),
        (
            RuntimeAnnotation::InstanceOf(name),
            Some(BlockType::Instance(Instance::Class { name: inner, .. })),
        ) if *name == inner => Ok(()),
        (
            RuntimeAnnotation::InstanceOf(name),
            Some(inner @ (BlockType::Instance(Instance::Class { .. }) | BlockType::Object)),
        ) => {
            // A public abbreviation would make every value of the superclass
            // type a value of the subclass, without a coercion.
            let (superclass, ancestors) = match inner {
                BlockType::Instance(Instance::Class {
                    name: ancestor,
                    ancestors,
                    ..
                }) => (
                    ancestor.to_string(),
                    std::iter::once(ancestor)
                        .chain(ancestors)
                        .collect::<Vec<_>>(),
                ),
                // Every class instance is an object.
                _ => ("Object".to_string(), Vec::new()),
            };
            if private == PrivateFlag::Public {
                error(AstUntaggedVariantError::SubclassOfPublicAbbreviation(
                    name.to_string(),
                    superclass,
                ))
            } else if ancestors.contains(name) {
                error(AstUntaggedVariantError::ClassTwiceInChain(name.to_string()))
            } else {
                Ok(())
            }
        }
        (RuntimeAnnotation::InstanceOf(_), Some(BlockType::Instance(Instance::Array(_)))) => error(
            AstUntaggedVariantError::SubclassOfArray(runtime_annotation_to_string(outer)),
        ),
        (RuntimeAnnotation::InstanceOf(_) | RuntimeAnnotation::TypeOf(_), Some(inner)) => {
            let recognized_by = match &inner {
                BlockType::Instance(Instance::Class { name, .. }) => {
                    runtime_annotation_to_string(&RuntimeAnnotation::InstanceOf(name.clone()))
                }
                BlockType::Instance(Instance::Array(_)) => "Array.isArray".to_string(),
                block_type => {
                    runtime_annotation_to_string(&RuntimeAnnotation::TypeOf(block_type.clone()))
                }
            };
            error(
                AstUntaggedVariantError::RuntimeAnnotationContradictsManifest(
                    runtime_annotation_to_string(outer),
                    recognized_by,
                ),
            )
        }
    }
}
