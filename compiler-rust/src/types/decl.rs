//! Type declarations and signatures.
//!
//! This module defines the types for type declarations, value descriptions,
//! module types, and signatures - the building blocks of module interfaces.

use super::asttypes::{Located, MutableFlag, PrivateFlag};
use super::decl_loc::DeclLoc;
use super::path::Path;
use super::type_expr::TypeExprRef;
use super::variance::Variance;
use crate::ident::Ident;
use serde::{Deserialize, Serialize};

// ============================================================================
// Value Descriptions
// ============================================================================

/// A value description (type of a let-bound value).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ValueDescription {
    /// Type of the value
    pub val_type: TypeExprRef,
    /// Kind of value (regular or primitive)
    pub val_kind: ValueKind,
    /// Source location
    pub val_loc: DeclLoc,
    /// Attributes. Shared by copies, like the list OCaml's
    /// `Subst.value_description` keeps (compiler/ml/subst.ml:294).
    pub val_attributes: SharedSlice<Attribute>,
    /// Full path to the value (for module items, None for local bindings)
    pub val_path: Option<Path>,
}

/// Kind of value.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum ValueKind {
    /// Regular value
    ValReg,
    /// Primitive value. Copies of a value description share it, as OCaml's
    /// `Subst.value_description` keeps `val_kind` (compiler/ml/subst.ml:292).
    ValPrim(std::sync::Arc<PrimitiveDescription>),
}

/// `Primitive.prim_kind`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum PrimKind {
    /// A compiler intrinsic, named by the primitive's name (`"%..."`).
    KindIntrinsic,
    /// A JavaScript binding described by its FFI attributes.
    KindExternal(std::sync::Arc<crate::types::external_ffi_types::ExternalFfi>),
    /// An external declared as an inline constant.
    KindInlineConst(Box<crate::types::external_ffi_types::InlineConst>),
}

/// Description of a primitive operation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PrimitiveDescription {
    /// Primitive name
    pub prim_name: String,
    /// Arity
    pub prim_arity: i32,
    /// What the primitive is: an intrinsic, a digested external or an inline
    /// constant (`Primitive.prim_kind`).
    pub prim_kind: PrimKind,
    /// Native float flag
    pub prim_native_float: bool,
    /// Is it from a type constructor instead of a concrete function type?
    pub prim_from_constructor: bool,
}

// ============================================================================
// Type Declarations
// ============================================================================

/// A type declaration (`type t = ...`).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct TypeDeclaration {
    /// Type parameters
    pub type_params: Vec<TypeExprRef>,
    /// Number of type parameters
    pub type_arity: i32,
    /// Kind of type (abstract, record, variant, open)
    pub type_kind: TypeKind,
    /// Private flag
    pub type_private: PrivateFlag,
    /// Manifest type (for type aliases)
    pub type_manifest: Option<TypeExprRef>,
    /// Variance of type parameters
    pub type_variance: Vec<Variance>,
    /// Newtype level (for local abstract types)
    pub type_newtype_level: Option<(i32, i32)>,
    /// Source location
    pub type_loc: DeclLoc,
    /// Attributes
    pub type_attributes: Vec<Attribute>,
    /// Is this type immediate (unboxed)?
    pub type_immediate: bool,
    /// Runtime representation for single-payload unboxing.
    pub type_representation: TypeRepresentation,
    /// OCaml `type_shape`: what the declaration itself states about its
    /// values at run time, resolved in its own environment when it is
    /// declared (`Variant_layout.resolve_shapes`).
    pub type_shape: super::variant_runtime::ValueShape,
    /// Inlined types (for record printing)
    pub type_inlined_types: Vec<TypeInlinedType>,
    /// The path of this item where the declaration is read: `Unit.M.t` in the
    /// components of `Unit.M`, its identifier in a signature it is bound in,
    /// `None` when nothing has placed it. Always the item itself. What a type
    /// comes from (`F(Arg).t` for `N.t` of `module N = F(Arg)`) is only in
    /// `type_manifest`, as in OCaml (compiler/ml/mtype.ml:54-71).
    pub type_path: Option<super::path::Path>,
}

/// A lookup result that keeps an existing component declaration shared.
///
/// This owns no new type graph. Borrowed Env declarations and already-cached
/// component Arcs can be inspected without copying their metadata containers.
/// Call `into_owned` at a boundary that mutates or transfers the declaration.
pub(crate) enum TypeDeclarationRef<'a> {
    Borrowed(&'a TypeDeclaration),
    Shared(std::sync::Arc<TypeDeclaration>),
    Owned(Box<TypeDeclaration>),
}

impl TypeDeclarationRef<'_> {
    pub(crate) fn owned(decl: TypeDeclaration) -> Self {
        Self::Owned(Box::new(decl))
    }

    pub(crate) fn into_owned(self) -> TypeDeclaration {
        match self {
            Self::Borrowed(decl) => decl.clone(),
            Self::Shared(decl) => std::sync::Arc::unwrap_or_clone(decl),
            Self::Owned(decl) => *decl,
        }
    }
}

impl std::ops::Deref for TypeDeclarationRef<'_> {
    type Target = TypeDeclaration;

    fn deref(&self) -> &Self::Target {
        match self {
            Self::Borrowed(decl) => decl,
            Self::Shared(decl) => decl,
            Self::Owned(decl) => decl,
        }
    }
}

/// An inlined type representation.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum TypeInlinedType {
    /// Inlined record
    Record {
        /// The name of the record type.
        type_name: String,
        /// Its fields.
        labels: Vec<LabelDeclaration>,
    },
}

/// A `Vec` shared by reference count and copied on write.
///
/// Type declarations are cloned whenever they are strengthened, qualified, or
/// copied through a component substitution; OCaml shares the untouched
/// constructor and label lists physically in those copies. Sharing the lists
/// keeps those declaration copies from deep-cloning every constructor.
#[derive(Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct SharedVec<T>(std::sync::Arc<Vec<T>>);

impl<T> SharedVec<T> {
    /// Share `items`.
    pub fn new(items: Vec<T>) -> Self {
        Self(std::sync::Arc::new(items))
    }
}

impl<T> Default for SharedVec<T> {
    fn default() -> Self {
        Self::new(Vec::new())
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for SharedVec<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

impl<T> std::ops::Deref for SharedVec<T> {
    type Target = Vec<T>;
    fn deref(&self) -> &Vec<T> {
        &self.0
    }
}

impl<T: Clone> std::ops::DerefMut for SharedVec<T> {
    fn deref_mut(&mut self) -> &mut Vec<T> {
        std::sync::Arc::make_mut(&mut self.0)
    }
}

impl<T> From<Vec<T>> for SharedVec<T> {
    fn from(items: Vec<T>) -> Self {
        Self::new(items)
    }
}

impl<T> FromIterator<T> for SharedVec<T> {
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
        Self::new(iter.into_iter().collect())
    }
}

impl<'a, T> IntoIterator for &'a SharedVec<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

impl<'a, T: Clone> IntoIterator for &'a mut SharedVec<T> {
    type Item = &'a mut T;
    type IntoIter = std::slice::IterMut<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        std::sync::Arc::make_mut(&mut self.0).iter_mut()
    }
}

impl<T: Clone> IntoIterator for SharedVec<T> {
    type Item = T;
    type IntoIter = std::vec::IntoIter<T>;
    fn into_iter(self) -> Self::IntoIter {
        std::sync::Arc::unwrap_or_clone(self.0).into_iter()
    }
}

impl<T: Clone> SharedVec<T> {
    /// The items, cloned only when the vector is still shared.
    pub fn into_vec(self) -> Vec<T> {
        std::sync::Arc::unwrap_or_clone(self.0)
    }
}

/// Kind of type definition.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum TypeKind {
    /// Abstract type
    TypeAbstract,
    /// Record type
    TypeRecord(SharedVec<LabelDeclaration>, RecordRepresentation),
    /// Variant type with its canonical runtime layout.
    TypeVariant(
        SharedVec<ConstructorDeclaration>,
        super::variant_runtime::LayoutRef,
    ),
    /// Open type (extensible)
    TypeOpen,
}

impl TypeDeclaration {
    /// The variant layout of a variant declaration.
    pub fn variant_layout_ref(&self) -> Option<super::variant_runtime::LayoutRef> {
        match self.type_kind {
            TypeKind::TypeVariant(_, layout) => Some(layout),
            TypeKind::TypeAbstract | TypeKind::TypeRecord(..) | TypeKind::TypeOpen => None,
        }
    }
}

/// Record representation.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum RecordRepresentation {
    /// Regular record (all fields boxed/tagged)
    RecordRegular,
    /// A regular record whose fields have the runtime names "0", "1", ...
    /// in declaration order, represented as a JavaScript array
    RecordArray,
    /// Unboxed single-field record
    RecordUnboxed(bool),
    /// Inlined record (in variant constructor)
    RecordInlined {
        /// The constructor's name.
        name: String,
        /// The constructor whose payload the record is.
        representation: super::variant_runtime::ConstructorReference,
    },
    /// Extension record
    RecordExtension,
}

/// Runtime representation for single-payload unboxing.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum TypeRepresentation {
    /// The value is represented as a block.
    Boxed,
    /// The value is represented by its single payload (`@unboxed`).
    Unboxed,
}

/// A label (field) declaration in a record.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct LabelDeclaration {
    /// Label identifier
    pub ld_id: Ident,
    /// The name the field has at run time when an `@as` renames it, as its
    /// decoded value (OCaml `ld_runtime_name`).
    pub ld_runtime_name: Option<String>,
    /// Is the field mutable?
    pub ld_mutable: MutableFlag,
    /// Is the field optional?
    pub ld_optional: bool,
    /// Field type
    pub ld_type: TypeExprRef,
    /// Source location
    pub ld_loc: DeclLoc,
    /// Attributes
    pub ld_attributes: Vec<Attribute>,
}

impl LabelDeclaration {
    /// OCaml `Record_runtime.declaration_name`: the field's runtime name,
    /// its `@as` rename or else its declared name.
    pub fn declaration_name(&self) -> crate::name::Name {
        match &self.ld_runtime_name {
            Some(name) => crate::name::Name::new(name),
            None => self.ld_id.name_atom(),
        }
    }
}

/// A constructor declaration in a variant.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ConstructorDeclaration {
    /// Constructor identifier
    pub cd_id: Ident,
    /// The decoded `@as` value of the constructor (OCaml `cd_runtime_tag`).
    pub cd_runtime_tag: Option<super::variant_runtime::LiteralTag>,
    /// Constructor arguments
    pub cd_args: ConstructorArguments,
    /// Result type (for GADTs)
    pub cd_res: Option<TypeExprRef>,
    /// Source location
    pub cd_loc: DeclLoc,
    /// Attributes
    pub cd_attributes: Vec<Attribute>,
}

/// Constructor arguments.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum ConstructorArguments {
    /// Tuple arguments
    CstrTuple(Vec<TypeExprRef>),
    /// Inline record arguments
    CstrRecord(Vec<LabelDeclaration>),
}

// ============================================================================
// Extension Constructors
// ============================================================================

/// An extension constructor.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ExtensionConstructor {
    /// Path to the extensible type
    pub ext_type_path: Path,
    /// Type parameters
    pub ext_type_params: Vec<TypeExprRef>,
    /// Constructor arguments
    pub ext_args: ConstructorArguments,
    /// Result type (for GADTs)
    pub ext_ret_type: Option<TypeExprRef>,
    /// Private flag
    pub ext_private: PrivateFlag,
    /// Source location
    pub ext_loc: DeclLoc,
    /// Attributes
    pub ext_attributes: Vec<Attribute>,
    /// Is this an exception?
    pub ext_is_exception: bool,
}

// ============================================================================
// Constructor and Label Descriptions
// ============================================================================

/// A constructor description (used in typing environment).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ConstructorDescription {
    /// Constructor name
    pub cstr_name: String,
    /// Result type
    pub cstr_res: TypeExprRef,
    /// Existential type variables
    pub cstr_existentials: Vec<TypeExprRef>,
    /// Argument types
    pub cstr_args: Vec<TypeExprRef>,
    /// Number of arguments
    pub cstr_arity: i32,
    /// Semantic constructor kind and canonical runtime representation.
    pub cstr_kind: ConstructorKind,
    /// Is this a GADT constructor?
    pub cstr_generalized: bool,
    /// Private flag
    pub cstr_private: PrivateFlag,
    /// Source location
    pub cstr_loc: DeclLoc,
    /// Attributes
    pub cstr_attributes: Vec<Attribute>,
    /// Inlined record declaration (if any)
    pub cstr_inlined: Option<Box<TypeDeclaration>>,
}

/// Semantic constructor identity.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum ConstructorKind {
    /// Constructor declared by an ordinary variant.
    Ordinary(super::variant_runtime::ConstructorReference),
    /// Extensible constructor, identified by its extension path.
    Extension(Path),
}

/// Whether two descriptions denote the same constructor for a common
/// scrutinee type.
pub fn same_constructor(c1: &ConstructorDescription, c2: &ConstructorDescription) -> bool {
    match (&c1.cstr_kind, &c2.cstr_kind) {
        (ConstructorKind::Ordinary(_), ConstructorKind::Ordinary(_)) => {
            c1.cstr_name == c2.cstr_name
        }
        (ConstructorKind::Extension(p1), ConstructorKind::Extension(p2)) => p1.same(p2),
        _ => false,
    }
}

/// Conservative equality used while checking extension patterns.
pub fn may_equal_constructor(c1: &ConstructorDescription, c2: &ConstructorDescription) -> bool {
    match (&c1.cstr_kind, &c2.cstr_kind) {
        (ConstructorKind::Extension(_), ConstructorKind::Extension(_)) => {
            c1.cstr_arity == c2.cstr_arity
        }
        _ => same_constructor(c1, c2),
    }
}

/// A label description (used in typing environment).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct LabelDescription {
    /// Short name
    pub lbl_name: crate::name::Name,
    /// The name the field has at run time: its `@as` payload when it has
    /// one, otherwise `lbl_name` (OCaml `lbl_runtime_name`).
    pub lbl_runtime_name: crate::name::Name,
    /// Result type (the record type)
    pub lbl_res: TypeExprRef,
    /// Argument type (the field type)
    pub lbl_arg: TypeExprRef,
    /// Is this mutable?
    pub lbl_mut: MutableFlag,
    /// Is this optional?
    pub lbl_optional: bool,
    /// Position in block
    pub lbl_pos: i32,
    /// All labels in this type (index reference)
    pub lbl_all: LabelArrayRef,
    /// Record representation
    pub lbl_repres: RecordRepresentation,
    /// Private flag
    pub lbl_private: PrivateFlag,
    /// Source location
    pub lbl_loc: DeclLoc,
}

/// OCaml `lbl_all`: a handle to the array of all labels of a record, shared
/// by those labels (`Datarepr.label_descrs`, compiler/ml/datarepr.ml:261-288).
///
/// Like `TypeExprRef`, the handle names one of three pools: with
/// `type_expr::SHARED_REF_BITS` an array of the build's world
/// (`World::label_array`), frozen and valid on every worker; with
/// `type_expr::STORE_REF_TAG` alone an array built during a worker-store
/// build, valid for every compilation leasing that store; otherwise entry
/// `n - 1` of the compilation's own pool. `NONE` is `dummy_label`'s empty
/// `lbl_all` (datarepr.ml:245-258) and never names an array.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct LabelArrayRef(pub u32);

/// The pool a [`LabelArrayRef`] names, with the array's index there.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum LabelArrayTier {
    Frozen(usize),
    Store(usize),
    Local(usize),
}

impl LabelArrayRef {
    /// `dummy_label.lbl_all`: no array.
    pub const NONE: LabelArrayRef = LabelArrayRef(0);

    /// The `idx`-th array of the compilation's pool.
    pub(crate) fn local(idx: usize) -> Self {
        let raw = u32::try_from(idx + 1).expect("label array index exceeds u32::MAX");
        assert!(
            raw & super::type_expr::STORE_REF_TAG == 0,
            "local label array index collides with the store tag"
        );
        LabelArrayRef(raw)
    }

    /// The `idx`-th array of the worker store's pool.
    pub(crate) fn store(idx: usize) -> Self {
        let raw = u32::try_from(idx).expect("label array index exceeds u32::MAX");
        assert!(
            raw & super::type_expr::SHARED_REF_BITS == 0,
            "store label array index exceeds the tag range"
        );
        LabelArrayRef(raw | super::type_expr::STORE_REF_TAG)
    }

    /// The `idx`-th array of the world's table.
    pub(crate) fn frozen(idx: usize) -> Self {
        let raw = u32::try_from(idx).expect("label array index exceeds u32::MAX");
        assert!(
            raw & super::type_expr::SHARED_REF_BITS == 0,
            "frozen label array index exceeds the tag range"
        );
        LabelArrayRef(raw | super::type_expr::SHARED_REF_BITS)
    }

    /// Where the handle points; `None` for `NONE`. Two bit tests.
    #[inline]
    pub(crate) fn tier(self) -> Option<LabelArrayTier> {
        use super::type_expr::{SHARED_REF_BITS, STORE_REF_TAG};
        if self.0 & SHARED_REF_BITS == SHARED_REF_BITS {
            Some(LabelArrayTier::Frozen((self.0 & !SHARED_REF_BITS) as usize))
        } else if self.0 & STORE_REF_TAG != 0 {
            Some(LabelArrayTier::Store((self.0 & !STORE_REF_TAG) as usize))
        } else {
            (self.0 as usize).checked_sub(1).map(LabelArrayTier::Local)
        }
    }
}

// ============================================================================
// Module Types
// ============================================================================

/// A module type.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum ModuleType {
    /// Module type identifier
    MtyIdent(Path),
    /// Signature. Shared like OCaml's immutable signature list, so copying a
    /// module type during lookup does not copy every item.
    MtySignature(std::sync::Arc<Signature>),
    /// Functor
    MtyFunctor {
        /// The parameter.
        param: Ident,
        /// The parameter's module type; `None` for a generative functor `()`.
        param_type: Option<Box<ModuleType>>,
        /// The result's module type.
        result: Box<ModuleType>,
    },
    /// Module alias. The target is a shared path block, like a `Pdot`
    /// prefix: copies of the declaration share it, and `Subst.module_path`
    /// returns an unreplaced `Pident` target itself (subst.ml:69-75).
    MtyAlias(AliasPresence, std::sync::Arc<Path>),
}

impl ModuleType {
    /// The path of an `Mty_ident` or an `Mty_alias`.
    pub fn ident_or_alias_path(&self) -> Option<&Path> {
        match self {
            ModuleType::MtyIdent(path) => Some(path),
            ModuleType::MtyAlias(_, path) => Some(path),
            _ => None,
        }
    }
}

/// Alias presence flag.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum AliasPresence {
    /// Alias is present
    MtaPresent,
    /// Alias is absent
    MtaAbsent,
}

/// A signature (list of signature items).
pub type Signature = Vec<SignatureItem>;

/// Copy-on-write access to a shared module-type signature.
pub fn signature_mut(signature: &mut std::sync::Arc<Signature>) -> &mut Signature {
    std::sync::Arc::make_mut(signature)
}

/// A signature item.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum SignatureItem {
    /// Value in signature
    SigValue(Ident, ValueDescription),
    /// Type in signature. The declaration is shared like OCaml's immutable
    /// record, so lookups can return it without copying.
    SigType(Ident, std::sync::Arc<TypeDeclaration>, RecStatus),
    /// Type extension in signature
    SigTypext(Ident, ExtensionConstructor, ExtStatus),
    /// Module in signature
    SigModule(Ident, ModuleDeclaration, RecStatus),
    /// Module type in signature
    SigModtype(Ident, ModtypeDeclaration),
    /// Class (dummy for OCaml compatibility)
    SigClass,
    /// Class type (dummy for OCaml compatibility)
    SigClassType,
}

/// Return the runtime slot and declaration for the last submodule with the
/// given name in a signature, using OCaml's component-table slot accounting.
pub fn signature_runtime_module<'a>(
    sig: &'a [SignatureItem],
    name: &str,
) -> Option<(usize, &'a ModuleDeclaration)> {
    let mut runtime_pos = 0usize;
    let mut found = None;
    for item in sig {
        match item {
            SignatureItem::SigValue(_, desc) => {
                if !matches!(desc.val_kind, ValueKind::ValPrim(_)) {
                    runtime_pos += 1;
                }
            }
            SignatureItem::SigModule(id, md, _) => {
                let current = runtime_pos;
                if id.name() == name {
                    found = Some((current, md));
                }
                runtime_pos += 1;
            }
            SignatureItem::SigTypext(_, _, _) | SignatureItem::SigClass => {
                runtime_pos += 1;
            }
            SignatureItem::SigType(_, _, _)
            | SignatureItem::SigModtype(_, _)
            | SignatureItem::SigClassType => {}
        }
    }
    found
}

/// Return runtime-bound identifiers from a signature, paired with their
/// runtime slot, following OCaml `Translmod.bound_value_identifiers`.
pub fn signature_runtime_bound_idents(sig: &[SignatureItem]) -> Vec<(Ident, usize)> {
    let mut runtime_pos = 0usize;
    let mut bound = Vec::new();
    for item in sig {
        match item {
            SignatureItem::SigValue(id, desc) => {
                if !matches!(desc.val_kind, ValueKind::ValPrim(_)) {
                    bound.push((*id, runtime_pos));
                    runtime_pos += 1;
                }
            }
            SignatureItem::SigTypext(id, _, _) | SignatureItem::SigModule(id, _, _) => {
                bound.push((*id, runtime_pos));
                runtime_pos += 1;
            }
            SignatureItem::SigClass => {
                runtime_pos += 1;
            }
            SignatureItem::SigType(_, _, _)
            | SignatureItem::SigModtype(_, _)
            | SignatureItem::SigClassType => {}
        }
    }
    bound
}

/// A module declaration.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ModuleDeclaration {
    /// Module type
    pub md_type: ModuleType,
    /// Attributes
    pub md_attributes: Vec<Attribute>,
    /// Source location
    pub md_loc: DeclLoc,
    /// Qualified path for this module when accessed through an opened parent.
    /// E.g., Pdot(Pident "Stdlib") "Console" for Console from opened Stdlib.
    ///
    /// A lookup of the module's bare name returns it, so it is renamed and
    /// prefixed as a module path wherever the declaration is.
    pub md_path: Option<super::path::Path>,
}

/// A module type declaration.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ModtypeDeclaration {
    /// Module type (None for abstract)
    pub mtd_type: Option<ModuleType>,
    /// Attributes
    pub mtd_attributes: Vec<Attribute>,
    /// Source location
    pub mtd_loc: DeclLoc,
}

/// Recursive status for type/module declarations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum RecStatus {
    /// Not first in a nonrecursive group
    TrecNot,
    /// First in a recursive group
    TrecFirst,
    /// Not first in a recursive/nonrecursive group
    TrecNext,
}

/// Extension status.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum ExtStatus {
    /// First constructor of an extension
    TextFirst,
    /// Not first constructor
    TextNext,
    /// An exception
    TextException,
}

// ============================================================================
// Attributes
// ============================================================================

/// An immutable list that copies share, like the physically shared lists of
/// OCaml declaration copies. The empty list allocates nothing. Serializes as
/// a plain sequence, so encodings and digests match a `Vec`.
#[derive(Clone, PartialEq, Eq)]
pub struct SharedSlice<T>(Option<std::sync::Arc<[T]>>);

impl<T> Default for SharedSlice<T> {
    fn default() -> Self {
        Self(None)
    }
}

impl<T> std::ops::Deref for SharedSlice<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        self.0.as_deref().unwrap_or(&[])
    }
}

impl<T: Clone> SharedSlice<T> {
    /// The items for in-place edits, copied first if another copy shares them.
    pub fn make_mut(&mut self) -> &mut [T] {
        match &mut self.0 {
            Some(items) => std::sync::Arc::make_mut(items),
            None => &mut [],
        }
    }
}

impl<T> From<Vec<T>> for SharedSlice<T> {
    fn from(items: Vec<T>) -> Self {
        Self((!items.is_empty()).then(|| items.into()))
    }
}

impl<T> FromIterator<T> for SharedSlice<T> {
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
        iter.into_iter().collect::<Vec<T>>().into()
    }
}

impl<'a, T> IntoIterator for &'a SharedSlice<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for SharedSlice<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        (**self).fmt(f)
    }
}

impl<T: Serialize> Serialize for SharedSlice<T> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(self.iter())
    }
}

impl<'de, T: Deserialize<'de>> Deserialize<'de> for SharedSlice<T> {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Vec::<T>::deserialize(deserializer).map(Self::from)
    }
}

/// An attribute.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Attribute {
    /// Attribute name
    pub attr_name: Located<String, DeclLoc>,
    /// Attribute payload (simplified)
    pub attr_payload: AttributePayload,
    /// Source location
    pub attr_loc: DeclLoc,
}

/// Attribute payload.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum AttributePayload {
    /// Empty payload
    Empty,
    /// String payload
    Str(String),
    /// Integer payload
    Int(i64),
    /// Unparsed integer payload from source attributes.
    IntLiteral(String),
    /// Float payload
    Float(String),
    /// BigInt payload
    BigInt(String),
    /// Boolean payload
    Bool(bool),
    /// Identifier payload
    Ident(String),
    /// Record-form `@deprecated({reason, migrate})` payload with optional
    /// migration metadata (the plain string form is `Str`).
    Deprecated {
        /// The first `reason` field that is a semantic string
        /// (builtin_attributes.ml:72-78 `List.find_map`): `Ok(None)` when
        /// there is none, which `deprecated_of_attrs_with_migrate` reads as
        /// not deprecated; `Err` the location of a template with an invalid
        /// escape met first, where reading it raises.
        reason: Result<Option<String>, DeclLoc>,
        /// Whether the migration can be applied automatically.
        can_be_automigrated: bool,
        /// The `migrate` template expression, marshalled in the current
        /// parsetree layout (`Cmt_utils.deprecated_used.migration_template`).
        migrate: Option<crate::binary_ast::marshal::MarshalFragment>,
        /// The `migrateInPipeChain` template expression, marshalled likewise.
        migrate_in_pipe_chain: Option<crate::binary_ast::marshal::MarshalFragment>,
    },
    /// Structure payload (list of string pairs)
    Structure(Vec<(String, String)>),
    /// A string payload that is not a bare string constant but that
    /// `Ast_payload.semantic_string_of_payload` reads: one in braces, or a
    /// backquoted string without interpolation.
    SemanticString(Box<SemanticStringPayload>),
    /// A tuple of string constants, such as the `("./module", "Name")` of
    /// `@genType.import`, which genType reads back from a stored signature
    /// (compiler/gentype/annotation.ml:136-148).
    StrTuple(Vec<String>),
}

/// The expression of an [`AttributePayload::SemanticString`]: `braces`
/// `Pexp_braces` around a string constant, or around `Pexp_template
/// {source_segments = [_]; values = []}` when `template`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SemanticStringPayload {
    /// `Ast_payload.semantic_string_of_expression`: what JavaScript
    /// evaluates the string to; or, for a backquoted string with an invalid
    /// escape (only a PPX makes one: the parser rejects them), the
    /// template's `pexp_loc`, where reading it raises "Invalid string escape
    /// sequence" (compiler/ml/ast_payload.ml:39-51).
    pub semantic: Result<String, DeclLoc>,
    /// The `Pexp_braces` around it.
    pub braces: u32,
    /// A backquoted string rather than a string constant.
    pub template: bool,
}

impl AttributePayload {
    /// `Ast_payload.semantic_string_of_payload`; `Err` is the location of
    /// a template it raises on.
    pub fn semantic_string(&self) -> Result<Option<&str>, DeclLoc> {
        match self {
            AttributePayload::Str(semantic) => Ok(Some(semantic)),
            AttributePayload::SemanticString(payload) => match &payload.semantic {
                Ok(semantic) => Ok(Some(semantic)),
                Err(loc) => Err(*loc),
            },
            _ => Ok(None),
        }
    }

    /// The location of the template a [`Self::SemanticString`] payload
    /// failed to decode, or a record-form `@deprecated`'s `reason`.
    pub fn invalid_escape_loc_mut(&mut self) -> Option<&mut DeclLoc> {
        match self {
            AttributePayload::SemanticString(payload) => payload.semantic.as_mut().err(),
            AttributePayload::Deprecated { reason, .. } => reason.as_mut().err(),
            _ => None,
        }
    }

    /// `Builtin_attributes.string_of_opt_payload` (builtin_attributes.ml:21-24)
    /// of a `@deprecated` payload, as `deprecated_of_attrs` reads it: the
    /// semantic string, or `""` (the record form included); `Err` where
    /// `string_of_payload` raises.
    pub fn deprecated_string_of_opt_payload(&self) -> Result<&str, DeclLoc> {
        Ok(self.semantic_string()?.unwrap_or(""))
    }

    /// `Builtin_attributes.deprecated_of_attrs_with_migrate`
    /// (builtin_attributes.ml:68-112) of a `@deprecated` payload: the reason
    /// and whether a migration template makes it automigratable, `None` for
    /// a record without a `reason`; `Err` where a reader raises.
    pub fn deprecated_with_migrate(&self) -> Result<Option<(&str, bool)>, DeclLoc> {
        match self {
            AttributePayload::Deprecated {
                reason,
                can_be_automigrated,
                ..
            } => match reason {
                Ok(reason) => Ok(reason
                    .as_deref()
                    .map(|reason| (reason, *can_be_automigrated))),
                Err(loc) => Err(*loc),
            },
            _ => Ok(Some((self.deprecated_string_of_opt_payload()?, false))),
        }
    }
}

/// Visitor over the location handles of a signature (see
/// [`walk_signature_locations`]). Type-expression labels are not visited:
/// they belong to the type graph.
pub trait SignatureLocationVisitor {
    /// A declaration or attribute-name location.
    fn location(&mut self, loc: &mut DeclLoc);
    /// An attribute: by default its own locations.
    fn attribute(&mut self, attr: &mut Attribute) {
        self.location(&mut attr.attr_loc);
        self.location(&mut attr.attr_name.loc);
        if let Some(loc) = attr.attr_payload.invalid_escape_loc_mut() {
            self.location(loc);
        }
    }
}

/// Visit every location handle of a signature: declaration locations and the
/// locations of their attributes, recursively through module types.
pub fn for_each_signature_location(sig: &mut [SignatureItem], f: &mut dyn FnMut(&mut DeclLoc)) {
    struct Locations<'a>(&'a mut dyn FnMut(&mut DeclLoc));
    impl SignatureLocationVisitor for Locations<'_> {
        fn location(&mut self, loc: &mut DeclLoc) {
            (self.0)(loc);
        }
    }
    walk_signature_locations(sig, &mut Locations(f));
}

/// Visit the `type_shape` of every type declaration of a signature,
/// recursively through module types.
pub fn for_each_signature_shape(
    sig: &mut [SignatureItem],
    f: &mut dyn FnMut(&mut crate::types::ValueShape),
) {
    fn module_type(mty: &mut ModuleType, f: &mut dyn FnMut(&mut crate::types::ValueShape)) {
        match mty {
            ModuleType::MtySignature(sig) => {
                for_each_signature_shape(&mut std::sync::Arc::make_mut(sig)[..], f)
            }
            ModuleType::MtyFunctor {
                param_type, result, ..
            } => {
                if let Some(param) = param_type {
                    module_type(param, f);
                }
                module_type(result, f);
            }
            ModuleType::MtyIdent(_) | ModuleType::MtyAlias(..) => {}
        }
    }
    for item in sig {
        match item {
            SignatureItem::SigType(_, td, _) => {
                if matches!(td.type_shape, crate::types::ValueShape::RecognizedAs(_)) {
                    f(&mut std::sync::Arc::make_mut(td).type_shape);
                }
            }
            SignatureItem::SigModule(_, md, _) => module_type(&mut md.md_type, f),
            SignatureItem::SigModtype(_, mtd) => {
                if let Some(mty) = &mut mtd.mtd_type {
                    module_type(mty, f);
                }
            }
            SignatureItem::SigValue(..)
            | SignatureItem::SigTypext(..)
            | SignatureItem::SigClass
            | SignatureItem::SigClassType => {}
        }
    }
}

/// Walk the declarations of a signature, recursively through module types,
/// reporting their locations and attributes to `v`.
pub fn walk_signature_locations(sig: &mut [SignatureItem], v: &mut dyn SignatureLocationVisitor) {
    fn attrs(attrs: &mut [Attribute], v: &mut dyn SignatureLocationVisitor) {
        for attr in attrs {
            v.attribute(attr);
        }
    }
    fn labels(labels: &mut [LabelDeclaration], v: &mut dyn SignatureLocationVisitor) {
        for ld in labels {
            v.location(&mut ld.ld_loc);
            attrs(&mut ld.ld_attributes, v);
        }
    }
    fn args(args: &mut ConstructorArguments, v: &mut dyn SignatureLocationVisitor) {
        if let ConstructorArguments::CstrRecord(lds) = args {
            labels(lds, v);
        }
    }
    fn module_type(mty: &mut ModuleType, v: &mut dyn SignatureLocationVisitor) {
        match mty {
            ModuleType::MtySignature(sig) => {
                walk_signature_locations(&mut std::sync::Arc::make_mut(sig)[..], v)
            }
            ModuleType::MtyFunctor {
                param_type, result, ..
            } => {
                if let Some(param) = param_type {
                    module_type(param, v);
                }
                module_type(result, v);
            }
            ModuleType::MtyIdent(_) | ModuleType::MtyAlias(..) => {}
        }
    }
    for item in sig {
        match item {
            SignatureItem::SigValue(_, vd) => {
                v.location(&mut vd.val_loc);
                attrs(vd.val_attributes.make_mut(), v);
            }
            SignatureItem::SigType(_, td, _) => {
                let td = std::sync::Arc::make_mut(td);
                v.location(&mut td.type_loc);
                attrs(&mut td.type_attributes, v);
                match &mut td.type_kind {
                    TypeKind::TypeRecord(lds, _) => labels(lds, v),
                    TypeKind::TypeVariant(cds, _) => {
                        for cd in cds {
                            v.location(&mut cd.cd_loc);
                            attrs(&mut cd.cd_attributes, v);
                            args(&mut cd.cd_args, v);
                        }
                    }
                    TypeKind::TypeAbstract | TypeKind::TypeOpen => {}
                }
                for inlined in &mut td.type_inlined_types {
                    let TypeInlinedType::Record { labels: lds, .. } = inlined;
                    labels(lds, v);
                }
            }
            SignatureItem::SigTypext(_, ext, _) => {
                v.location(&mut ext.ext_loc);
                attrs(&mut ext.ext_attributes, v);
                args(&mut ext.ext_args, v);
            }
            SignatureItem::SigModule(_, md, _) => {
                v.location(&mut md.md_loc);
                attrs(&mut md.md_attributes, v);
                module_type(&mut md.md_type, v);
            }
            SignatureItem::SigModtype(_, mtd) => {
                v.location(&mut mtd.mtd_loc);
                attrs(&mut mtd.mtd_attributes, v);
                if let Some(mty) = &mut mtd.mtd_type {
                    module_type(mty, v);
                }
            }
            SignatureItem::SigClass | SignatureItem::SigClassType => {}
        }
    }
}

/// The attribute marking constructors of a variant shaped like `option`
/// (OCaml `Datarepr.internal_optional`).
pub const INTERNAL_OPTIONAL_ATTR_NAME: &str = "internal.optional";

/// Whether the attributes include the [`INTERNAL_OPTIONAL_ATTR_NAME`]
/// marker.
pub fn has_internal_optional_attr(attrs: &[Attribute]) -> bool {
    attrs
        .iter()
        .any(|attr| attr.attr_name.txt == INTERNAL_OPTIONAL_ATTR_NAME)
}

/// A new [`INTERNAL_OPTIONAL_ATTR_NAME`] marker attribute.
pub fn internal_optional_attr() -> Attribute {
    Attribute {
        attr_name: Located::noloc(INTERNAL_OPTIONAL_ATTR_NAME.to_string()),
        attr_payload: AttributePayload::Structure(vec![]),
        attr_loc: DeclLoc::none(),
    }
}

/// Whether the constructors are exactly `None` and `Some(_)`, in either
/// order.
pub fn variant_has_optional_shape(cdecls: &[ConstructorDeclaration]) -> bool {
    matches!(
        cdecls,
        [
            ConstructorDeclaration {
                cd_id,
                cd_args: ConstructorArguments::CstrTuple(args1),
                ..
            },
            ConstructorDeclaration {
                cd_id: cd_id2,
                cd_args: ConstructorArguments::CstrTuple(args2),
                ..
            }
        ] if (
            cd_id.name() == "None" && args1.is_empty() && cd_id2.name() == "Some" && args2.len() == 1
        ) || (
            cd_id.name() == "Some" && args1.len() == 1 && cd_id2.name() == "None" && args2.is_empty()
        )
    )
}

/// A constructor's attributes as its description carries them: with the
/// [`INTERNAL_OPTIONAL_ATTR_NAME`] marker when the variant is shaped like
/// `option`.
pub fn constructor_description_attrs_for_variant(
    cdecls: &[ConstructorDeclaration],
    cd: &ConstructorDeclaration,
) -> Vec<Attribute> {
    let mut attrs = cd.cd_attributes.clone();
    if variant_has_optional_shape(cdecls) && !has_internal_optional_attr(&attrs) {
        attrs.insert(0, internal_optional_attr());
    }
    attrs
}

/// `value` in the 63 bits an OCaml integer has. O(1).
pub(crate) fn wrap_ocaml_int(value: i64) -> i64 {
    (value << 1) >> 1
}

/// `s` as OCaml's integer readers take it apart (runtime/ints.c,
/// `parse_sign_and_base` and `parse_intnat`): whether it is negative, its base
/// and its magnitude. One sign and one prefix, then a digit of the base, and
/// only after it separators. O(length), no allocation.
pub(crate) fn read_ocaml_int(s: &str) -> Option<(bool, u32, u64)> {
    let (negative, digits) = match s.as_bytes() {
        [b'-', digits @ ..] => (true, digits),
        [b'+', digits @ ..] => (false, digits),
        digits => (false, digits),
    };
    let (base, digits) = match digits {
        [b'0', b'x' | b'X', digits @ ..] => (16, digits),
        [b'0', b'o' | b'O', digits @ ..] => (8, digits),
        [b'0', b'b' | b'B', digits @ ..] => (2, digits),
        _ => (10, digits),
    };
    if digits.first() == Some(&b'_') || digits.is_empty() {
        return None;
    }
    let mut magnitude = 0u64;
    for &byte in digits {
        if byte != b'_' {
            let digit = char::from(byte).to_digit(base)?;
            magnitude = magnitude.checked_mul(base.into())?.checked_add(digit.into())?;
        }
    }
    Some((negative, base, magnitude))
}

/// The 63 bits of a literal [`read_ocaml_int`] read: one with a radix prefix
/// may use all of them and wraps, a decimal one has to be in range. O(1).
fn ocaml_int_of_magnitude(negative: bool, base: u32, magnitude: u64) -> Option<i64> {
    let max = match (base, negative) {
        (10, false) => (1 << 62) - 1,
        (10, true) => 1 << 62,
        _ => (1 << 63) - 1,
    };
    if magnitude > max {
        return None;
    }
    let value = magnitude as i64;
    Some(wrap_ocaml_int(if negative { -value } else { value }))
}

/// Parse like OCaml's `int_of_string` on a 64-bit runtime, whose integers have
/// 63 bits. O(length), no allocation.
pub(crate) fn parse_ocaml_int_literal(s: &str) -> Option<i64> {
    let (negative, base, magnitude) = read_ocaml_int(s)?;
    ocaml_int_of_magnitude(negative, base, magnitude)
}

/// OCaml `Misc.Int_literal_converter.int` (misc.ml:118): an integer constant.
/// It is read as a negative number and negated, so the decimal 2^62, one more
/// than the largest integer, is accepted and wraps. O(length), no allocation.
pub(crate) fn parse_ocaml_int_constant(s: &str) -> Option<i64> {
    if s.starts_with('-') {
        return parse_ocaml_int_literal(s);
    }
    let (_, base, magnitude) = read_ocaml_int(s)?;
    ocaml_int_of_magnitude(true, base, magnitude).map(|value| wrap_ocaml_int(-value))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_record_representation() {
        let r1 = RecordRepresentation::RecordRegular;
        let r2 = RecordRepresentation::RecordRegular;
        assert_eq!(r1, r2);
    }

    #[test]
    fn parse_ocaml_int_literal_rejects_doubled_sign() {
        assert_eq!(parse_ocaml_int_literal("-5"), Some(-5));
        assert_eq!(parse_ocaml_int_literal("+0x1_0"), Some(16));
        assert_eq!(parse_ocaml_int_literal("--5"), None);
        assert_eq!(parse_ocaml_int_literal("-+5"), None);
        assert_eq!(parse_ocaml_int_literal("0x-5"), None);
    }

    #[test]
    fn parse_ocaml_int_literal_has_63_bits() {
        assert_eq!(parse_ocaml_int_literal("0xFFFF_FFFF"), Some(0xFFFF_FFFF));
        assert_eq!(parse_ocaml_int_literal("4611686018427387903"), Some((1 << 62) - 1));
        assert_eq!(parse_ocaml_int_literal("4611686018427387904"), None);
        assert_eq!(parse_ocaml_int_literal("-4611686018427387904"), Some(-(1 << 62)));
        assert_eq!(parse_ocaml_int_literal("0x4000000000000000"), Some(-(1 << 62)));
        assert_eq!(parse_ocaml_int_literal("0x7FFF_FFFF_FFFF_FFFF"), Some(-1));
        assert_eq!(parse_ocaml_int_literal("-0x7FFFFFFFFFFFFFFF"), Some(1));
        assert_eq!(parse_ocaml_int_literal("0x8000000000000000"), None);
    }

    #[test]
    fn an_integer_constant_may_be_one_more_than_the_largest_integer() {
        let min = -(1i64 << 62);
        for (literal, value) in [
            ("4611686018427387903", Some(-(min + 1))),
            ("4_611_686_018_427_387_904", Some(min)),
            ("0004611686018427387904", Some(min)),
            ("4611686018427387905", None),
            ("-4611686018427387904", Some(min)),
            ("-4611686018427387905", None),
            ("18446744073709551616", None),
            ("0x4000000000000000", Some(min)),
            ("0x7fff_ffff_ffff_ffff", Some(-1)),
            ("-0x7fffffffffffffff", Some(1)),
            ("0x8000000000000000", None),
            ("0x10000000000000000", None),
            ("0o777777777777777777777", Some(-1)),
            ("0x_10", None),
            ("-0b_1", None),
        ] {
            assert_eq!(parse_ocaml_int_constant(literal), value, "{literal}");
        }
    }

    #[test]
    fn parse_ocaml_int_literal_needs_a_digit_before_a_separator() {
        for literal in ["0x_10", "-0x_10", "0b_1", "0o_7", "_1", "-_1", "0x", "0b2", "0o8", ""] {
            assert_eq!(parse_ocaml_int_literal(literal), None, "{literal}");
        }
        assert_eq!(parse_ocaml_int_literal("0x1_0_"), Some(16));
        assert_eq!(parse_ocaml_int_literal("0_7"), Some(7));
    }

    #[test]
    fn test_value_kind() {
        let vk = ValueKind::ValReg;
        assert!(matches!(vk, ValueKind::ValReg));
    }
}
