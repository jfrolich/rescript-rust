//! Core type operations.
//!
//! This module provides the main type operations used in type checking:
//!
//! - **Unification**: Making two types equal by finding substitutions
//! - **Instantiation**: Creating fresh instances of polymorphic types
//! - **Generalization**: Abstracting types to polymorphic forms
//! - **Type expansion**: Following type abbreviations
//!
//! # Unification Algorithm
//!
//! The unification algorithm follows the standard union-find approach with
//! several optimizations for the OCaml type system:
//!
//! 1. Path compression (in `repr`)
//! 2. Occurs check to prevent infinite types
//! 3. Level-based generalization tracking
//! 4. Special handling for row types (objects, variants)
//!
//! # Error Handling
//!
//! Type errors are represented as `TypeError` with detailed information
//! about what went wrong during unification or other operations.

use super::asttypes::{Label, MutableFlag, PrivateFlag};
use super::btype::{self, iter_type_expr, row_fixed, row_more, row_repr, row_repr_ref};
use super::context::TypeContext;
use super::decl::LabelDeclaration;
use super::env::Env;
use super::path::Path;
use super::type_expr::{
    AbbrevMemo, AbbrevMemoRef, FieldMutability, GENERIC_LEVEL, MutabilityRef, RowDesc, RowField,
    TypeDesc, TypeExprRef, TypeExprRefSet,
};
use super::variance::{Variance, VarianceFlag};
use crate::fast_hash::{AHashMap as HashMap, AHashSet as HashSet};
use crate::ident::Ident;
use crate::types::path::PathView;
use std::sync::Arc;

pub(crate) fn in_process_module_resolution_env(
    ctx: &TypeContext,
) -> Option<crate::cmi::persistent_env::PersistentEnv> {
    // OCaml compiler/ml/env.ml:1000-1007 resolves persistent units through
    // the current persistent environment before any CMI lookup. In Rust's
    // in-process build, TypeContext owns that environment and it is backed by
    // registry/source entries rather than disk artifacts.
    ctx.persistent_env_clone()
        .filter(|env| env.is_in_process_mode())
}
// ============================================================================
// Type Errors
// ============================================================================

/// A pair of types that failed to unify.
pub type TypePair = (TypeExprRef, TypeExprRef);

/// Error during type checking.
#[derive(Debug, Clone)]
pub enum TypeError {
    /// Failed to unify two types.
    Unify(Vec<TypePair>),

    /// Recursive type detected (occurs check failed).
    RecursiveType(TypeExprRef),

    /// The expansion of an abbreviation came back to a type it had expanded:
    /// the abbreviation is cyclic. OCaml expands it without end.
    CyclicAbbreviation,

    /// Cannot expand a type abbreviation.
    CannotExpand,

    /// Cannot apply a type constructor.
    CannotApply,

    /// Type tags conflict in polymorphic variant.
    TagsConflict(String, String),

    /// Subtype constraint violated.
    Subtype {
        /// OCaml's first trace (`expand_trace env (List.rev trace)`), as
        /// unexpanded pairs.
        trace: Vec<TypePair>,
        /// The unification trace of the failed constraint, without its
        /// outermost pair.
        trace2: Vec<TypePair>,
        /// What the coercion was checking, for the error's explanation.
        context: Option<SubtypeContext>,
    },
}

/// Context for subtype errors.
#[derive(Debug, Clone)]
pub enum SubtypeContext {
    /// Generic error with error code.
    Generic {
        /// The error code shown in the explanation.
        error_code: String,
    },

    /// Primitive-to-variant coercion target is not unboxed.
    CoercionTargetVariantNotUnboxed {
        /// The target variant.
        variant_name: Path,
        /// The primitive type coerced from.
        primitive: Path,
    },

    /// Primitive-to-variant coercion target does not cover the primitive type.
    CoercionTargetVariantDoesNotCoverType {
        /// The target variant.
        variant_name: Path,
        /// The primitive type coerced from.
        primitive: Path,
    },

    /// Variant constructors do not have the runtime representation required by the target.
    VariantConstructorRuntimeRepresentationMismatch {
        /// The variant being coerced.
        variant_name: Path,
        /// Each constructor whose representation does not fit.
        issues: Vec<VariantRuntimeRepresentationIssue>,
    },

    /// Variant type declarations have incompatible runtime configuration.
    VariantConfigurationsMismatch {
        /// The source variant.
        left_variant_name: Path,
        /// The target variant.
        right_variant_name: Path,
        /// How their configurations differ.
        issue: Box<VariantConfigurationIssue>,
    },

    /// Different type kinds.
    DifferentTypeKinds {
        /// The source type.
        left_typename: Path,
        /// The target type.
        right_typename: Path,
        /// The source type's kind.
        left_type_kind: SubtypeTypeKind,
        /// The target type's kind.
        right_type_kind: SubtypeTypeKind,
    },

    /// Records have fields that are not compatible.
    RecordFieldsMismatch {
        /// The source record.
        left_record_name: Path,
        /// The target record.
        right_record_name: Path,
        /// Each incompatible field.
        issues: Vec<RecordFieldSubtypeViolation>,
    },

    /// The target is a private record or variant, whose values only its own
    /// module can build.
    CoercionIntoPrivateType {
        /// The private type.
        typename: Path,
    },

    /// One record is represented as a JavaScript array, the other as an
    /// object.
    RecordArrayMismatch {
        /// The record represented as an array.
        array_record_name: Path,
        /// The record represented as an object.
        object_record_name: Path,
    },
}

/// User-facing type kind for subtype diagnostics.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SubtypeTypeKind {
    /// Abstract type.
    Abstract,
    /// Record type.
    Record,
    /// Variant type.
    Variant,
    /// Open type.
    Open,
}

/// Runtime representation problem for variant-to-primitive coercions.
#[derive(Debug, Clone)]
pub enum VariantRuntimeRepresentationIssue {
    /// A constructor's unboxed payload is not of the target type.
    MismatchedUnboxedPayload {
        /// The constructor.
        constructor_name: String,
        /// The primitive type coerced to.
        expected_typename: Path,
    },
    /// A constructor's `@as` value is not of the target type.
    MismatchedAsPayload {
        /// The constructor.
        constructor_name: String,
        /// The primitive type coerced to.
        expected_typename: Path,
        /// The runtime type of the constructor's `@as` value, if it has one.
        as_payload: Option<VariantConstructorAsPayload>,
    },
    /// A constructor's `@as` value has a type that cannot be coerced.
    AsPayloadNotEligibleForCoercion {
        /// The constructor.
        constructor_name: String,
        /// The primitive type coerced to.
        expected_typename: Path,
        /// The runtime type of the constructor's `@as` value.
        as_payload: VariantConstructorAsPayload,
    },
    /// A constructor with an inline record payload.
    InlineRecordCannotBeCoerced {
        /// The constructor.
        constructor_name: String,
    },
    /// A constructor of a boxed variant has a payload.
    CannotCoerceNonUnboxedWithPayload {
        /// The constructor.
        constructor_name: String,
        /// The primitive type coerced to.
        expected_typename: Path,
    },
}

/// Runtime type encoded by a variant constructor `@as` payload.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VariantConstructorAsPayload {
    /// A string.
    String,
    /// An `int`.
    Int,
    /// A `float`.
    Float,
    /// A `bigint`.
    BigInt,
    /// A boolean.
    Bool,
    /// `null`.
    Null,
    /// `undefined`.
    Undefined,
}

/// Runtime configuration differences for variant-to-variant coercions.
#[derive(Debug, Clone)]
pub enum VariantConfigurationIssue {
    /// The variants differ in whether they are marked `@unboxed`.
    UnboxedConfigNotMatching {
        /// Whether the source variant is unboxed.
        left_unboxed: bool,
        /// Whether the target variant is unboxed.
        right_unboxed: bool,
    },
    /// The variants differ in their `@tag` attribute.
    TagNameNotMatching {
        /// The source variant tag field name.
        left_tag: Option<String>,
        /// The target variant tag field name.
        right_tag: Option<String>,
    },
    /// The source variant has constructors the target cannot represent.
    IncompatibleConstructorCount {
        /// Constructor names present only on the source variant.
        constructor_names: Vec<String>,
    },
}

/// A record field incompatibility found while checking subtype coercions.
#[derive(Debug, Clone)]
pub enum RecordFieldSubtypeViolation {
    /// One side marks a field optional and the other does not.
    OptionalMismatch {
        /// The field.
        label: String,
        /// Whether the source field is optional.
        left_optional: bool,
        /// Whether the target field is optional.
        right_optional: bool,
    },
    /// The field runtime names differ, either by label or `@as` payload.
    FieldRuntimeNameMismatch {
        /// The field.
        label: String,
        /// The source field's `@as` name, if any.
        left_as: Option<String>,
        /// The target field's `@as` name, if any.
        right_as: Option<String>,
    },
    /// A field present in the target record is missing from the source record.
    FieldMissing {
        /// The missing field.
        label: String,
    },
    /// A field immutable in the source record is mutable in the target
    /// record (record_coercion.ml:13, 44-49).
    MutableMismatch {
        /// The field.
        label: String,
    },
}

/// Result type for type operations.
pub type TypeResult<T> = Result<T, TypeError>;

// ============================================================================
// Unification Mode
// ============================================================================

/// Unification mode.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnifyMode {
    /// Expression mode: standard unification.
    Expression,
    /// Pattern mode: generate equations for GADTs.
    Pattern,
}

// ============================================================================
// Unification State
// ============================================================================

/// State for unification operations.
///
/// This tracks the state needed during unification, including:
/// - Already unified pairs (to handle cycles)
/// - Current unification mode
/// - Backtracking information
pub struct UnifyState {
    /// Set of already unified type pairs.
    unified_pairs: UnifiedPairSet,

    /// Current unification mode.
    pub mode: UnifyMode,

    /// Whether we're generating equations (for GADTs).
    pub generate_equations: bool,

    /// Whether to assume type constructors are injective.
    pub assume_injective: bool,

    /// Environment snapshot for type alias expansion during unification.
    /// Store an owned clone to avoid dangling pointers when nested typing
    /// temporarily switches environments.
    env: Option<Env>,

    /// Current recursive call depth in `unify`.
    recursion_depth: usize,

    /// Whether this unifies for the expansion of an abbreviation: the
    /// unification that asked for the expansion expands the whole trace.
    in_expansion: bool,

    /// Current newtype level for GADT equation reification.
    pub newtype_level: Option<i32>,

    /// OCaml `univar_pairs` (newest entry last) and the shared slots its
    /// entries point to (OCaml's `type_expr option ref`).
    univar_pairs: Vec<UnivarPairEntry>,
    univar_slots: Vec<Option<TypeExprRef>>,
    /// OCaml's `univar_pairs` are the entries from this index on: see
    /// [`forget_univar_pairs`].
    univar_floor: usize,
}

/// Multiplicative hash for the packed type-pair keys of `UnifiedPairSet`.
#[derive(Default, Clone, Copy)]
struct PairKeyHasher(u64);

impl std::hash::Hasher for PairKeyHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0.rotate_left(8) ^ u64::from(b)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        }
    }

    #[inline]
    fn write_u64(&mut self, n: u64) {
        self.0 = (n ^ (n >> 29)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    }
}

/// Unordered type pairs already entered by `unify`, packed as
/// `(smaller id << 32) | larger id`.
type PairTable = std::collections::HashSet<u64, std::hash::BuildHasherDefault<PairKeyHasher>>;

/// Pair tables kept per thread for reuse, and the largest one worth keeping.
const PAIR_POOL_LIMIT: usize = 16;
const PAIR_POOL_MAX_CAPACITY: usize = 1 << 12;

thread_local! {
    static PAIR_TABLE_POOL: std::cell::RefCell<Vec<PairTable>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// Drop this thread's pooled pair tables and occurrence marks.
pub(crate) fn release_thread_pools() {
    PAIR_TABLE_POOL.with(|pool| pool.borrow_mut().clear());
    OCCUR_MARKS.with(|marks| *marks.borrow_mut() = OccurMarks::default());
}

/// The unified-pair set of a [`UnifyState`]. Most states live for one
/// `unify`/`moregen` call, so their tables come from a per-thread pool and go
/// back to it, cleared, on drop instead of regrowing from empty every time.
struct UnifiedPairSet(PairTable);

impl Default for UnifiedPairSet {
    fn default() -> Self {
        UnifiedPairSet(
            PAIR_TABLE_POOL
                .try_with(|pool| pool.borrow_mut().pop())
                .ok()
                .flatten()
                .unwrap_or_default(),
        )
    }
}

impl Clone for UnifiedPairSet {
    fn clone(&self) -> Self {
        UnifiedPairSet(self.0.clone())
    }
}

impl Drop for UnifiedPairSet {
    fn drop(&mut self) {
        let mut table = std::mem::take(&mut self.0);
        if table.capacity() == 0 || table.capacity() > PAIR_POOL_MAX_CAPACITY {
            return;
        }
        table.clear();
        PAIR_TABLE_POOL
            .try_with(|pool| {
                let mut pool = pool.borrow_mut();
                if pool.len() < PAIR_POOL_LIMIT {
                    pool.push(table);
                }
            })
            .ok();
    }
}

/// A unified-pair set moved out of a [`UnifyState`].
pub(crate) struct UnifiedPairSetOwned(UnifiedPairSet);

#[inline]
fn unified_pair_key(t1: TypeExprRef, t2: TypeExprRef) -> u64 {
    let (lo, hi) = if t1.0 < t2.0 {
        (t1.0, t2.0)
    } else {
        (t2.0, t1.0)
    };
    (u64::from(lo) << 32) | u64::from(hi)
}

/// Snapshot of mutable unifier state for OCaml-style speculative pattern
/// backtracking.
pub(crate) struct UnifyStateSnapshot {
    unified_pairs: UnifiedPairSet,
    mode: UnifyMode,
    generate_equations: bool,
    assume_injective: bool,
    env: Option<Env>,
    recursion_depth: usize,
    newtype_level: Option<i32>,
}

impl UnifyState {
    /// Create a new unify state.
    pub fn new() -> Self {
        UnifyState {
            unified_pairs: UnifiedPairSet::default(),
            mode: UnifyMode::Expression,
            generate_equations: false,
            assume_injective: false,
            env: None,
            recursion_depth: 0,
            in_expansion: false,
            newtype_level: None,
            univar_pairs: Vec::new(),
            univar_slots: Vec::new(),
            univar_floor: 0,
        }
    }

    /// Create a state for pattern matching.
    pub fn pattern_mode() -> Self {
        UnifyState {
            unified_pairs: UnifiedPairSet::default(),
            mode: UnifyMode::Pattern,
            generate_equations: true,
            assume_injective: false,
            env: None,
            recursion_depth: 0,
            in_expansion: false,
            newtype_level: None,
            univar_pairs: Vec::new(),
            univar_slots: Vec::new(),
            univar_floor: 0,
        }
    }

    /// The state for the expansion of an abbreviation in `env`. A trace is not
    /// expanded here: OCaml does (ctype.ml:2728-2733), and expands it again in
    /// every unification around it. To expand it here would forget the
    /// expansions that are still running (`backtrack`), and each would start
    /// again, without end when the group is cyclic.
    fn for_expansion(env: &Env) -> Self {
        UnifyState {
            in_expansion: true,
            env: Some(env.clone()),
            ..Self::new()
        }
    }

    /// Set the environment snapshot for type alias expansion.
    pub fn set_env(&mut self, env: &Env) {
        if self
            .env
            .as_ref()
            .is_some_and(|current| current.id() == env.id())
        {
            return;
        }
        self.env = Some(env.clone());
    }

    /// `f` with `env` as the environment of the unifications, which is the
    /// one before again when `f` returns, whatever it returns: a use of
    /// OCaml's `unify env`, which takes the environment as an argument. Cost:
    /// one comparison, and one clone of `env` when it is another.
    pub(crate) fn in_env<R>(&mut self, env: &Env, f: impl FnOnce(&mut Self) -> R) -> R {
        if self.env.as_ref().is_some_and(|current| current.id() == env.id()) {
            return f(self);
        }
        let before = self.env.replace(env.clone());
        let result = f(self);
        self.env = before;
        result
    }

    /// Get the environment reference, if set.
    pub fn env(&self) -> Option<&Env> {
        self.env.as_ref()
    }

    /// Get a mutable reference to the environment, if set.
    pub fn env_mut(&mut self) -> Option<&mut Env> {
        self.env.as_mut()
    }

    /// Save the complete mutable state that can be affected by speculative
    /// pattern typing.
    pub(crate) fn snapshot_backtrack_state(&self) -> UnifyStateSnapshot {
        UnifyStateSnapshot {
            unified_pairs: self.unified_pairs.clone(),
            mode: self.mode,
            generate_equations: self.generate_equations,
            assume_injective: self.assume_injective,
            env: self.env.as_ref().cloned(),
            recursion_depth: self.recursion_depth,
            newtype_level: self.newtype_level,
        }
    }

    /// Restore a snapshot created by `snapshot_backtrack_state`.
    pub(crate) fn restore_backtrack_state(&mut self, snapshot: UnifyStateSnapshot) {
        self.unified_pairs = snapshot.unified_pairs;
        self.mode = snapshot.mode;
        self.generate_equations = snapshot.generate_equations;
        self.assume_injective = snapshot.assume_injective;
        self.env = snapshot.env;
        self.recursion_depth = snapshot.recursion_depth;
        self.newtype_level = snapshot.newtype_level;
    }

    /// Drop the environment snapshot.
    pub(crate) fn take_env(&mut self) -> Option<Env> {
        self.env.take()
    }

    /// Check if two types have already been unified.
    pub fn already_unified(&self, t1: TypeExprRef, t2: TypeExprRef) -> bool {
        self.unified_pairs.0.contains(&unified_pair_key(t1, t2))
    }

    /// Mark two types as unified.
    pub fn mark_unified(&mut self, t1: TypeExprRef, t2: TypeExprRef) {
        self.unified_pairs.0.insert(unified_pair_key(t1, t2));
    }

    /// Move the unified-pair set out, leaving an empty one, for a
    /// speculative region that is always backtracked; hand it back with
    /// [`Self::put_back_unified_pairs`]. Avoids cloning a set that grows over
    /// the whole module.
    pub(crate) fn take_unified_pairs(&mut self) -> UnifiedPairSetOwned {
        UnifiedPairSetOwned(std::mem::take(&mut self.unified_pairs))
    }

    pub(crate) fn put_back_unified_pairs(&mut self, pairs: UnifiedPairSetOwned) {
        self.unified_pairs = pairs.0;
    }
}

impl Default for UnifyState {
    fn default() -> Self {
        Self::new()
    }
}

// ============================================================================
// GADT Equation Support
// ============================================================================

/// OCaml `is_instantiable` (compiler/ml/ctype.ml:1874-1881): the declaration
/// found for the whole path (local constraints first, as `Env.find_type`) is
/// abstract, public, nullary and without manifest, and not `non_aliasable`.
/// So an abstract type reached through a module path (`X.t`) is instantiable
/// without a newtype level, and a bare identifier needs one. One call is one
/// declaration lookup.
fn is_instantiable(ctx: &TypeContext, env: &Env, path: &Path) -> bool {
    lookup_type_decl_for_path(ctx, env, path).is_some_and(|decl| {
        matches!(decl.type_kind, super::TypeKind::TypeAbstract)
            && decl.type_private == super::PrivateFlag::Public
            && decl.type_arity == 0
            && decl.type_manifest.is_none()
            && !non_aliasable(path, &decl)
    })
}

/// OCaml `is_newtype env p` (compiler/ml/ctype.ml:1862-1868): `p` is a
/// public abstract type with a newtype level. One declaration lookup.
fn is_newtype(ctx: &TypeContext, env: &Env, path: &Path) -> bool {
    lookup_type_decl_for_path(ctx, env, path).is_some_and(|decl| {
        decl.type_newtype_level.is_some()
            && matches!(decl.type_kind, super::TypeKind::TypeAbstract)
            && decl.type_private == super::PrivateFlag::Public
    })
}

/// OCaml `unify`'s arm for two nullary locally abstract types under local
/// constraints (compiler/ml/ctype.ml:2255-2268): "do not use local
/// constraints more than necessary". Only the type with the later newtype
/// level is expanded, once, and unified with the other; no level is lowered
/// before. `None` when the arm does not apply or the type cannot be
/// expanded, and unification goes on as `unify2`. One call is four
/// declaration lookups and one expansion; only under local constraints.
fn unify_newtypes(
    ctx: &TypeContext,
    state: &mut UnifyState,
    t1: TypeExprRef,
    t2: TypeExprRef,
) -> Option<TypeResult<()>> {
    let env = state.env()?;
    let nullary_path = |ty: TypeExprRef| match &*ctx.borrow_desc(ty) {
        TypeDesc::Tconstr { path, args, abbrev } if args.is_empty() => Some((*path, *abbrev)),
        _ => None,
    };
    let ((p1, a1), (p2, a2)) = (nullary_path(t1)?, nullary_path(t2)?);
    // The arm before it (ctype.ml:2247-2254) links the same constructor
    // without a memorized expansion; `unify_types` starts with it.
    if p1.same(&p2) && !(has_cached_expansion(ctx, &p1, a1) || has_cached_expansion(ctx, &p2, a2)) {
        return None;
    }
    if !(is_newtype(ctx, env, &p1) && is_newtype(ctx, env, &p2)) {
        return None;
    }
    let expand_first = find_newtype_level(ctx, env, &p1) >= find_newtype_level(ctx, env, &p2);
    let expanded = if expand_first { t1 } else { t2 };
    match try_expand_head_traced(ctx, env, expanded, ExpandHeadMode::Unify, Clash::Keep) {
        Ok(Some(expansion)) => {
            let expansion = ctx.repr(expansion);
            Some(if expand_first {
                unify(ctx, state, expansion, t2)
            } else {
                unify(ctx, state, t1, expansion)
            })
        }
        Ok(None) => None,
        Err(clash) => Some(Err(clash.into_clash(ctx).into())),
    }
}

/// OCaml `find_newtype_level` (compiler/ml/ctype.ml:2084-2091): the newtype
/// level of the declaration, else the path's binding time twice. One call is
/// one declaration lookup.
fn find_newtype_level(ctx: &TypeContext, env: &Env, path: &Path) -> (i32, i32) {
    lookup_type_decl_for_path(ctx, env, path)
        .and_then(|decl| decl.type_newtype_level)
        .unwrap_or_else(|| {
            let lev = path.binding_time();
            (lev, lev)
        })
}

pub(crate) fn lookup_type_decl_for_path<'a>(
    ctx: &'a TypeContext,
    env: &'a Env,
    path: &Path,
) -> Option<super::decl::TypeDeclarationRef<'a>> {
    if let Some(decl) = env.find_local_constraint(path) {
        return Some(super::decl::TypeDeclarationRef::Borrowed(decl));
    }

    // Try direct env lookup. For qualified paths, only accept exact
    // identity matches (`Path.same`) to mirror OCaml's stamp-based lookup.
    // Name-only equality can pick declarations from different scopes.
    let exact_env_decl = match path.view() {
        PathView::Pident(id) => env.find_type_by_ident(id),
        _ => env.lookup_type(path),
    };
    if let Ok(decl) = exact_env_decl {
        let exact_lookup = match path.view() {
            PathView::Pident(_) => true,
            _ => decl
                .type_path
                .as_ref()
                .is_some_and(|decl_path| decl_path.same(path)),
        };
        if exact_lookup {
            return Some(super::decl::TypeDeclarationRef::Borrowed(decl));
        }
    }

    // OCaml compiler/ml/ctype.ml:759-762 asks `Env.find_type` for
    // constructor variances, and compiler/ml/env.ml:800-813 resolves dotted
    // types through the existing module component tables before falling back to
    // persistent structures. Prefer the env/component path here so lookups like
    // `Js.Types.tagged_t` do not eagerly read `Js.cmi`.
    if let Some(decl) = resolve_type_through_env(ctx, env, path, true) {
        return Some(decl);
    }

    if let Some(decl) = resolve_type_through_modules(ctx, path) {
        return Some(super::decl::TypeDeclarationRef::owned(decl));
    }

    None
}

pub(crate) fn lookup_type_decl_for_path_pub(
    ctx: &TypeContext,
    env: &Env,
    path: &Path,
) -> Option<super::decl::TypeDeclaration> {
    lookup_type_decl_for_path(ctx, env, path).map(super::decl::TypeDeclarationRef::into_owned)
}

/// OCaml `get_level env p` (ctype.ml:666-673): the newtype level of `p`'s
/// declaration, or `Path.binding_time p`.
fn get_level_in_env(ctx: &TypeContext, env: &Env, path: &Path) -> i32 {
    // A declaration reached through a persistent unit never carries a newtype
    // level (`Subst.type_declaration` clears it, compiler/ml/subst.ml:292),
    // so the answer for such a path does not depend on the declaration and
    // needs no lookup.
    //
    // `Env.find_type` answers from bindings fixed within one module scope, so
    // repeated level checks of the same path reuse the first lookup.
    if path_root_is_persistent(path) {
        return path.binding_time();
    }
    let scope_id = env.scope_id();
    if let Some(found_level) = ctx.find_type_newtype_level(scope_id, path) {
        return found_level.unwrap_or_else(|| path.binding_time());
    }
    let found_level = match path.view() {
        PathView::Pident(id) => env
            .find_type_by_ident(id)
            .ok()
            .and_then(|decl| decl.type_newtype_level.map(|(level, _)| level)),
        PathView::Pdot(_, _, _) => {
            // OCaml compiler/ml/ctype.ml:666-673 calls Env.find_type, whose
            // dotted path lookup (compiler/ml/env.ml:800-813) reads the
            // parent's `comp_types`. It does not perform the env.ml:865-887
            // find_module alias scrape used by normalize_path/module lookup.
            let mut persistent_env = in_process_module_resolution_env(ctx);
            crate::types::typecore::lookup_type_decl_for_path(path, env, &mut persistent_env, ctx)
                .and_then(|decl| decl.type_newtype_level.map(|(level, _)| level))
        }
        PathView::Papply(_, _) => None,
    };
    ctx.register_type_newtype_level(scope_id, path, found_level);
    found_level.unwrap_or_else(|| path.binding_time())
}

pub(crate) fn path_root_is_persistent(path: &Path) -> bool {
    match path.view() {
        PathView::Pident(id) => id.is_persistent(),
        PathView::Pdot(parent, _, _) => path_root_is_persistent(parent),
        PathView::Papply(_, _) => false,
    }
}

fn is_contractive(ctx: &TypeContext, env: &Env, path: &Path) -> bool {
    lookup_type_decl_for_path(ctx, env, path).is_some_and(|decl| {
        matches!(
            decl.type_kind,
            super::decl::TypeKind::TypeRecord(..) | super::decl::TypeKind::TypeVariant(..)
        ) || (is_predef_type_name(path.head_name()) && decl.type_manifest.is_none())
    })
}

fn local_non_recursive_abbrev(
    ctx: &TypeContext,
    env: &Env,
    source: &Path,
    ty: TypeExprRef,
) -> bool {
    fn go(
        ctx: &TypeContext,
        env: &Env,
        source: &Path,
        strict: bool,
        visited: &mut TypeExprRefSet,
        ty: TypeExprRef,
    ) -> bool {
        let ty = ctx.repr(ty);
        let desc = ctx.borrow_desc(ty);
        match &*desc {
            TypeDesc::Tconstr { path, args, .. } => {
                if path.same(source) {
                    return false;
                }
                if !strict && is_contractive(ctx, env, path) {
                    return true;
                }
                let path = *path;
                let args = *args;

                if !visited.insert(ty) {
                    return true;
                }

                if let Some(expanded) = try_expand_head(ctx, env, ty) {
                    let expanded = ctx.repr(expanded);
                    if expanded != ty {
                        return go(ctx, env, source, strict, visited, expanded);
                    }
                }

                let params = lookup_type_decl_for_path(ctx, env, &path)
                    .map(|decl| decl.type_params.clone())
                    .unwrap_or_else(|| ctx.type_list(args).to_vec());
                for (param, arg) in params.iter().zip(ctx.type_list(args).iter()) {
                    let strict = strict || !btype::is_tvar(ctx, ctx.repr(*param));
                    if !go(ctx, env, source, strict, visited, arg) {
                        return false;
                    }
                }
                true
            }
            _ => {
                if !strict {
                    return true;
                }
                if !visited.insert(ty) {
                    return true;
                }
                let mut children = Vec::new();
                iter_type_expr(ctx, ty, |child| children.push(child));
                children
                    .into_iter()
                    .all(|child| go(ctx, env, source, true, visited, child))
            }
        }
    }

    let mut visited = TypeExprRefSet::new();
    go(ctx, env, source, false, &mut visited, ty)
}

// ============================================================================
// Pattern compatibility (OCaml `mcomp`, compiler/ml/ctype.ml:1729-1964)
// ============================================================================

/// OCaml `in_current_module` (compiler/ml/ctype.ml:243-245).
fn in_current_module(path: &Path) -> bool {
    matches!(path.view(), PathView::Pident(_))
}

/// OCaml `non_aliasable` (compiler/ml/ctype.ml:1729-1731).
fn non_aliasable(path: &Path, decl: &super::TypeDeclaration) -> bool {
    in_current_module(path) && decl.type_newtype_level.is_none()
}

/// OCaml `Btype.is_datatype`.
fn is_datatype(decl: &super::TypeDeclaration) -> bool {
    matches!(
        decl.type_kind,
        super::TypeKind::TypeRecord(..)
            | super::TypeKind::TypeVariant(..)
            | super::TypeKind::TypeOpen
    )
}

/// OCaml `expands_to_datatype` (compiler/ml/ctype.ml:1745-1754).
fn expands_to_datatype(ctx: &TypeContext, env: &Env, ty: TypeExprRef) -> bool {
    let ty = ctx.repr(ty);
    let path = match &*ctx.borrow_desc(ty) {
        TypeDesc::Tconstr { path, .. } => *path,
        _ => return false,
    };
    let Some(decl) = lookup_type_decl_for_path(ctx, env, &path) else {
        return false;
    };
    if is_datatype(&decl) {
        return true;
    }
    drop(decl);
    match try_expand_head(ctx, env, ty) {
        Some(expanded) => expands_to_datatype(ctx, env, expanded),
        None => false,
    }
}

/// OCaml `Types.same_record_representation` (compiler/ml/types.ml:303-315).
fn same_record_representation(
    left: &super::decl::RecordRepresentation,
    right: &super::decl::RecordRepresentation,
) -> bool {
    use super::decl::RecordRepresentation as R;
    match (left, right) {
        (R::RecordRegular, R::RecordRegular)
        | (R::RecordArray, R::RecordArray)
        | (R::RecordExtension, R::RecordExtension) => true,
        (R::RecordInlined { name: left, .. }, R::RecordInlined { name: right, .. }) => {
            left == right
        }
        (R::RecordUnboxed(left), R::RecordUnboxed(right)) => left == right,
        _ => false,
    }
}

/// `univar_pairs` entry: each univar is paired with a shared slot (OCaml's
/// `type_expr option ref`).
type UnivarPairEntry = (Vec<(TypeExprRef, usize)>, Vec<(TypeExprRef, usize)>);

struct McompState {
    type_pairs: HashSet<(TypeExprRef, TypeExprRef)>,
    /// OCaml `univar_pairs`, newest entry last.
    univar_pairs: Vec<UnivarPairEntry>,
    univar_slots: Vec<Option<TypeExprRef>>,
}

fn mcomp_fail() -> TypeResult<()> {
    Err(TypeError::Unify(Vec::new()))
}

/// OCaml `mcomp env t1 t2` (compiler/ml/ctype.ml:1964): succeeds when `t1`
/// and `t2` might be equal under some instantiation of abstract types.
fn mcomp(ctx: &TypeContext, env: &Env, t1: TypeExprRef, t2: TypeExprRef) -> TypeResult<()> {
    let mut state = McompState {
        type_pairs: HashSet::new(),
        univar_pairs: Vec::new(),
        univar_slots: Vec::new(),
    };
    mcomp_rec(ctx, env, &mut state, t1, t2)
}

fn mcomp_rec(
    ctx: &TypeContext,
    env: &Env,
    state: &mut McompState,
    t1: TypeExprRef,
    t2: TypeExprRef,
) -> TypeResult<()> {
    if t1 == t2 {
        return Ok(());
    }
    let t1 = ctx.repr(t1);
    let t2 = ctx.repr(t2);
    if t1 == t2 {
        return Ok(());
    }
    {
        let d1 = ctx.borrow_desc(t1);
        let d2 = ctx.borrow_desc(t2);
        match (&*d1, &*d2) {
            (TypeDesc::Tvar(..), _) | (_, TypeDesc::Tvar(..)) => return Ok(()),
            (
                TypeDesc::Tconstr {
                    path: p1, args: a1, ..
                },
                TypeDesc::Tconstr {
                    path: p2, args: a2, ..
                },
            ) if a1.is_empty() && a2.is_empty() && p1.same(p2) => return Ok(()),
            _ => {}
        }
    }
    let t1p = ctx.repr(expand_head_opt(ctx, env, t1));
    let t2p = ctx.repr(expand_head_opt(ctx, env, t2));
    if t1p == t2p {
        return Ok(());
    }
    if !state.type_pairs.insert((t1p, t2p)) {
        return Ok(());
    }
    let d1 = ctx.get_desc(t1p).into_desc();
    let d2 = ctx.get_desc(t2p).into_desc();
    match (&d1, &d2) {
        (TypeDesc::Tvar(..), TypeDesc::Tvar(..)) => {
            panic!("Ctype.mcomp: unexpected pair of type variables")
        }
        (
            TypeDesc::Tarrow {
                args: params1,
                ret: ret1,
            },
            TypeDesc::Tarrow {
                args: params2,
                ret: ret2,
            },
        ) if params1.len() == params2.len()
            && ctx
                .type_args(params1)
                .iter()
                .zip(ctx.type_args(params2).iter())
                .all(|(a1, a2)| {
                    a1.label().same_label(a2.label())
                        || !(a1.label().is_optional() || a2.label().is_optional())
                }) =>
        {
            for (a1, a2) in ctx
                .type_args(params1)
                .iter()
                .zip(ctx.type_args(params2).iter())
            {
                mcomp_rec(ctx, env, state, a1.typ, a2.typ)?;
            }
            mcomp_rec(ctx, env, state, *ret1, *ret2)
        }
        (TypeDesc::Ttuple(tl1), TypeDesc::Ttuple(tl2)) => {
            mcomp_list(ctx, env, state, ctx.type_list(tl1), ctx.type_list(tl2))
        }
        (
            TypeDesc::Tconstr {
                path: p1,
                args: tl1,
                ..
            },
            TypeDesc::Tconstr {
                path: p2,
                args: tl2,
                ..
            },
        ) => mcomp_type_decl(
            ctx,
            env,
            state,
            p1,
            p2,
            ctx.type_list(tl1),
            ctx.type_list(tl2),
        ),
        (TypeDesc::Tconstr { path, .. }, _) | (_, TypeDesc::Tconstr { path, .. }) => {
            match lookup_type_decl_for_path(ctx, env, path) {
                Some(decl) if non_aliasable(path, &decl) || is_datatype(&decl) => mcomp_fail(),
                _ => Ok(()),
            }
        }
        (TypeDesc::Tpackage { .. }, TypeDesc::Tpackage { .. }) => Ok(()),
        (TypeDesc::Tvariant(row1), TypeDesc::Tvariant(row2)) => {
            mcomp_row(ctx, env, state, &ctx.row_desc(row1), &ctx.row_desc(row2))
        }
        (TypeDesc::Tobject { fields: fi1 }, TypeDesc::Tobject { fields: fi2 }) => {
            mcomp_fields(ctx, env, state, *fi1, *fi2)
        }
        (TypeDesc::Tfield { .. }, TypeDesc::Tfield { .. }) => {
            mcomp_fields(ctx, env, state, t1p, t2p)
        }
        (TypeDesc::Tnil, TypeDesc::Tnil) => Ok(()),
        (TypeDesc::Tpoly { body: b1, vars: v1 }, TypeDesc::Tpoly { body: b2, vars: v2 })
            if v1.is_empty() && v2.is_empty() =>
        {
            mcomp_rec(ctx, env, state, *b1, *b2)
        }
        (TypeDesc::Tpoly { body: b1, vars: v1 }, TypeDesc::Tpoly { body: b2, vars: v2 }) => {
            mcomp_enter_poly(
                ctx,
                env,
                state,
                *b1,
                ctx.type_list(v1),
                *b2,
                ctx.type_list(v2),
            )
        }
        (TypeDesc::Tunivar(..), TypeDesc::Tunivar(..)) => mcomp_unify_univar(ctx, state, t1p, t2p),
        _ => mcomp_fail(),
    }
}

/// OCaml `get_univar_family` (compiler/ml/ctype.ml:1517-1528).
fn mcomp_univar_family(
    ctx: &TypeContext,
    pairs: &[UnivarPairEntry],
    univars: &[TypeExprRef],
) -> HashSet<TypeExprRef> {
    let mut family = HashSet::new();
    if univars.is_empty() {
        return family;
    }
    family.extend(univars.iter().copied());
    for (cl1, cl2) in pairs.iter().rev() {
        if !cl2.is_empty() && cl1.iter().any(|(t1, _)| family.contains(&ctx.repr(*t1))) {
            family.extend(cl2.iter().map(|(t, _)| ctx.repr(*t)));
        }
    }
    family
}

/// OCaml `univars_escape` (compiler/ml/ctype.ml:1531-1558).
fn mcomp_univars_escape(
    ctx: &TypeContext,
    env: &Env,
    pairs: &[UnivarPairEntry],
    vl: &[TypeExprRef],
    body: TypeExprRef,
    vars: &[TypeExprRef],
) -> bool {
    fn occur(
        ctx: &TypeContext,
        env: &Env,
        family: &HashSet<TypeExprRef>,
        visited: &mut HashSet<TypeExprRef>,
        t: TypeExprRef,
    ) -> bool {
        let t = ctx.repr(t);
        if !visited.insert(t) {
            return false;
        }
        let desc = ctx.get_desc(t).into_desc();
        match desc {
            TypeDesc::Tpoly { body, vars } => {
                if ctx
                    .type_list(vars)
                    .iter()
                    .any(|v| family.contains(&ctx.repr(v)))
                {
                    false
                } else {
                    occur(ctx, env, family, visited, body)
                }
            }
            TypeDesc::Tunivar(..) => family.contains(&t),
            TypeDesc::Tconstr { args, .. } if args.is_empty() => false,
            TypeDesc::Tconstr { path, args, .. } => {
                match lookup_type_decl_for_path(ctx, env, &path).map(|d| d.into_owned()) {
                    Some(td) => {
                        if td.type_variance.len() != args.len() {
                            panic!("Ctype.univars_escape: arity mismatch in List.iter2");
                        }
                        ctx.type_list(args)
                            .iter()
                            .zip(td.type_variance.iter())
                            .any(|(arg, v)| {
                                (v.mem(VarianceFlag::MayPos) || v.mem(VarianceFlag::MayNeg))
                                    && occur(ctx, env, family, visited, arg)
                            })
                    }
                    None => ctx
                        .type_list(args)
                        .iter()
                        .any(|arg| occur(ctx, env, family, visited, arg)),
                }
            }
            _ => {
                let mut children = Vec::new();
                iter_type_expr(ctx, t, |c| children.push(c));
                children
                    .into_iter()
                    .any(|c| occur(ctx, env, family, visited, c))
            }
        }
    }
    let family = mcomp_univar_family(ctx, pairs, vl);
    let mut visited = HashSet::new();
    // `newty (Tpoly (t, tl))`: the fresh wrapper is visited first.
    if vars.iter().any(|v| family.contains(&ctx.repr(*v))) {
        return false;
    }
    occur(ctx, env, &family, &mut visited, body)
}

/// OCaml `enter_poly` (compiler/ml/ctype.ml:1561-1584) specialised to `mcomp`.
fn mcomp_enter_poly(
    ctx: &TypeContext,
    env: &Env,
    state: &mut McompState,
    body1: TypeExprRef,
    vars1: crate::types::type_expr::TypeSlice<'_>,
    body2: TypeExprRef,
    vars2: crate::types::type_expr::TypeSlice<'_>,
) -> TypeResult<()> {
    let Some((tl1, tl2)) =
        enter_poly_univars(
            ctx,
            env,
            &state.univar_pairs,
            body1,
            vars1,
            body2,
            vars2,
        )
    else {
        return mcomp_fail();
    };
    let saved = push_univar_scope(&mut state.univar_pairs, &mut state.univar_slots, &tl1, &tl2);
    let result = mcomp_rec(ctx, env, state, body1, body2);
    state.univar_pairs.truncate(saved);
    result
}

/// Pushes the scope OCaml `enter_poly` builds, `(cl1, cl2) :: (cl2, cl1) ::
/// old_univars` (compiler/ml/ctype.ml:1669-1672; newest last here), with one
/// fresh slot per binder. Returns the length to truncate `pairs` to when the
/// scope is left. One call costs O(|tl1| + |tl2|) and allocates the four
/// binder lists of the two entries.
fn push_univar_scope(
    pairs: &mut Vec<UnivarPairEntry>,
    slots: &mut Vec<Option<TypeExprRef>>,
    tl1: &[TypeExprRef],
    tl2: &[TypeExprRef],
) -> usize {
    let mut new_slot = || {
        #[cfg(test)]
        crate::tc::steps::tick();
        slots.push(None);
        slots.len() - 1
    };
    let cl1: Vec<_> = tl1.iter().map(|&t| (t, new_slot())).collect();
    let cl2: Vec<_> = tl2.iter().map(|&t| (t, new_slot())).collect();
    let saved = pairs.len();
    pairs.push((cl2.clone(), cl1.clone()));
    pairs.push((cl1, cl2));
    saved
}

/// An inclusion check of two packages that compared a value, type or
/// extension constructor pair ran `Ctype.moregeneral` or `Ctype.equal`, and
/// the subtyping trial of two packages runs the public `Ctype.unify`; each
/// sets OCaml's one global `univar_pairs` to `[]` (compiler/ml/ctype.ml:2770,
/// 3089, 3358), and only the exit of the polymorphic body open there puts
/// back the list it saved at its entry (ctype.ml:1675, 1678). The walk that
/// asked forgets its pairs the same way: the entries below `floor` are not
/// OCaml's list; a body entered later sees none of them and its exit
/// restores the floor it saw at its entry. O(1).
// Out of line: only packages of different module types reach it.
#[cold]
#[inline(never)]
fn forget_univar_pairs(pairs: &[UnivarPairEntry], floor: &mut usize) {
    *floor = pairs.len();
}

/// OCaml `univar_pairs` of one `moregen` or `eqtype` run, which both start
/// from an empty list (compiler/ml/ctype.ml:3093, 3362), with the slots its
/// entries share.
#[derive(Default)]
struct UnivarPairs {
    pairs: Vec<UnivarPairEntry>,
    slots: Vec<Option<TypeExprRef>>,
    /// OCaml's list is `pairs[floor..]` (see [`forget_univar_pairs`]).
    floor: usize,
}

/// What [`UnivarPairs::leave`] restores.
struct UnivarScopeMark {
    pairs: usize,
    slots: usize,
    floor: usize,
}

impl UnivarPairs {
    /// OCaml `enter_poly` (compiler/ml/ctype.ml:1656-1679) before it calls
    /// `f`: `None` when a binder of one side escapes into the other side;
    /// otherwise the binders are paired and the mark to leave the scope with
    /// is returned. Costs what `enter_poly_univars` and
    /// [`push_univar_scope`] cost.
    // Out of line: only polymorphic types reach it, and keeping it out of
    // `moregen` and `eqtype` keeps their hot arms inlined.
    #[cold]
    #[inline(never)]
    fn enter(
        &mut self,
        ctx: &TypeContext,
        env: &Env,
        body1: TypeExprRef,
        vars1: crate::types::type_expr::TypeSlice<'_>,
        body2: TypeExprRef,
        vars2: crate::types::type_expr::TypeSlice<'_>,
    ) -> Option<UnivarScopeMark> {
        let (tl1, tl2) = enter_poly_univars(
            ctx,
            env,
            &self.pairs[self.floor..],
            body1,
            vars1,
            body2,
            vars2,
        )?;
        let slots = self.slots.len();
        let pairs = push_univar_scope(&mut self.pairs, &mut self.slots, &tl1, &tl2);
        Some(UnivarScopeMark {
            pairs,
            slots,
            floor: self.floor,
        })
    }

    /// Leaves the scope [`UnivarPairs::enter`] entered (OCaml restores
    /// `old_univars`, ctype.ml:1675-1678). O(1).
    fn leave(&mut self, mark: UnivarScopeMark) {
        self.pairs.truncate(mark.pairs);
        self.slots.truncate(mark.slots);
        self.floor = mark.floor;
    }

    /// [`forget_univar_pairs`] for this run. O(1).
    fn forget(&mut self) {
        forget_univar_pairs(&self.pairs, &mut self.floor);
    }

    /// OCaml `unify_univar t1 t2 !univar_pairs` (ctype.ml:1544-1559): whether
    /// the two (represented) universal variables are paired. Costs what
    /// `univars_unify` costs: one scan of the entered binder lists.
    // Out of line: only polymorphic types reach it, and keeping it out of
    // `moregen` and `eqtype` keeps their hot arms inlined.
    #[cold]
    #[inline(never)]
    fn unify(&mut self, ctx: &TypeContext, t1: TypeExprRef, t2: TypeExprRef) -> bool {
        // A test counts the entries the scan may read: the ones above the
        // floor.
        #[cfg(test)]
        for _ in &self.pairs[self.floor..] {
            crate::tc::steps::tick();
        }
        univars_unify(ctx, &self.pairs[self.floor..], &mut self.slots, t1, t2)
    }
}

/// The state of one `moregen` run: OCaml's `type_pairs` table and
/// `univar_pairs`.
struct MoregenState {
    type_pairs: HashSet<(TypeExprRef, TypeExprRef)>,
    univars: UnivarPairs,
}

/// OCaml `enter_poly` (compiler/ml/ctype.ml:1561-1584) escape check, shared
/// by `mcomp` and `unify`. Returns the represented `(tl1, tl2)`, or `None`
/// when a univar would escape.
fn enter_poly_univars(
    ctx: &TypeContext,
    env: &Env,
    univar_pairs: &[UnivarPairEntry],
    body1: TypeExprRef,
    vars1: crate::types::type_expr::TypeSlice<'_>,
    body2: TypeExprRef,
    vars2: crate::types::type_expr::TypeSlice<'_>,
) -> Option<(Vec<TypeExprRef>, Vec<TypeExprRef>)> {
    let known: HashSet<TypeExprRef> = univar_pairs
        .iter()
        .flat_map(|(cl, _)| cl.iter().map(|(t, _)| ctx.repr(*t)))
        .collect();
    let tl1: Vec<_> = vars1.iter().map(|t| ctx.repr(t)).collect();
    let tl2: Vec<_> = vars2.iter().map(|t| ctx.repr(t)).collect();
    let escapes = (tl1.iter().any(|t| known.contains(t))
        && mcomp_univars_escape(ctx, env, univar_pairs, &tl1, body2, &tl2))
        || (tl2.iter().any(|t| known.contains(t))
            && mcomp_univars_escape(ctx, env, univar_pairs, &tl2, body1, &tl1));
    (!escapes).then_some((tl1, tl2))
}

/// OCaml `unify_univar` (compiler/ml/ctype.ml:1449-1464), shared by `mcomp`
/// and `unify`. Returns whether `t1` and `t2` are bound to each other.
fn univars_unify(
    ctx: &TypeContext,
    univar_pairs: &[UnivarPairEntry],
    univar_slots: &mut [Option<TypeExprRef>],
    t1: TypeExprRef,
    t2: TypeExprRef,
) -> bool {
    for (cl1, cl2) in univar_pairs.iter().rev() {
        let r1 = cl1
            .iter()
            .find(|(t, _)| ctx.repr(*t) == t1)
            .map(|(_, r)| *r);
        let r2 = cl2
            .iter()
            .find(|(t, _)| ctx.repr(*t) == t2)
            .map(|(_, r)| *r);
        match (r1, r2) {
            (Some(r1), Some(_)) if univar_slots[r1].is_some_and(|t| ctx.repr(t) == t2) => {
                return true;
            }
            (Some(r1), Some(r2)) if univar_slots[r1].is_none() && univar_slots[r2].is_none() => {
                univar_slots[r1] = Some(t2);
                univar_slots[r2] = Some(t1);
                return true;
            }
            (None, None) => continue,
            _ => return false,
        }
    }
    false
}

/// OCaml `unify_univar` (compiler/ml/ctype.ml:1449-1464) for `mcomp`.
fn mcomp_unify_univar(
    ctx: &TypeContext,
    state: &mut McompState,
    t1: TypeExprRef,
    t2: TypeExprRef,
) -> TypeResult<()> {
    if univars_unify(ctx, &state.univar_pairs, &mut state.univar_slots, t1, t2) {
        Ok(())
    } else {
        mcomp_fail()
    }
}

/// OCaml `unify_univar` (ctype.ml) over the unifier's `univar_pairs`.
fn unify_univar(
    ctx: &TypeContext,
    state: &mut UnifyState,
    t1: TypeExprRef,
    t2: TypeExprRef,
) -> TypeResult<()> {
    let pairs = &state.univar_pairs[state.univar_floor..];
    if univars_unify(ctx, pairs, &mut state.univar_slots, t1, t2) {
        Ok(())
    } else {
        Err(TypeError::Unify(Vec::new()))
    }
}

/// OCaml `enter_poly env univar_pairs t1 tl1 t2 tl2 (unify env)`.
fn unify_enter_poly(
    ctx: &TypeContext,
    state: &mut UnifyState,
    body1: TypeExprRef,
    vars1: crate::types::type_expr::TypeSlice<'_>,
    body2: TypeExprRef,
    vars2: crate::types::type_expr::TypeSlice<'_>,
) -> TypeResult<()> {
    let empty_env;
    let env = match state.env() {
        Some(env) => env,
        None => {
            empty_env = Env::empty();
            &empty_env
        }
    };
    let Some((tl1, tl2)) =
        enter_poly_univars(
            ctx,
            env,
            &state.univar_pairs[state.univar_floor..],
            body1,
            vars1,
            body2,
            vars2,
        )
    else {
        return Err(TypeError::Unify(Vec::new()));
    };
    let saved_slots = state.univar_slots.len();
    let saved_floor = state.univar_floor;
    let saved = push_univar_scope(&mut state.univar_pairs, &mut state.univar_slots, &tl1, &tl2);
    let result = unify(ctx, state, body1, body2);
    state.univar_pairs.truncate(saved);
    state.univar_slots.truncate(saved_slots);
    state.univar_floor = saved_floor;
    result
}

fn mcomp_list(
    ctx: &TypeContext,
    env: &Env,
    state: &mut McompState,
    tl1: crate::types::type_expr::TypeSlice<'_>,
    tl2: crate::types::type_expr::TypeSlice<'_>,
) -> TypeResult<()> {
    if tl1.len() != tl2.len() {
        return mcomp_fail();
    }
    for (t1, t2) in tl1.iter().zip(tl2.iter()) {
        mcomp_rec(ctx, env, state, t1, t2)?;
    }
    Ok(())
}

fn object_row_of_fields(ctx: &TypeContext, ty: TypeExprRef) -> TypeExprRef {
    let mut current = ctx.repr(ty);
    loop {
        let next = match &*ctx.borrow_desc(current) {
            TypeDesc::Tfield { rest, .. } => *rest,
            _ => return current,
        };
        current = ctx.repr(next);
    }
}

fn mcomp_fields(
    ctx: &TypeContext,
    env: &Env,
    state: &mut McompState,
    ty1: TypeExprRef,
    ty2: TypeExprRef,
) -> TypeResult<()> {
    let concrete = |ty| {
        !matches!(
            &*ctx.borrow_desc(object_row_of_fields(ctx, ty)),
            TypeDesc::Tvar(..)
        )
    };
    if !(concrete(ty1) && concrete(ty2)) {
        panic!("Ctype.mcomp_fields: non-concrete object");
    }
    let (fields2, rest2) = flatten_fields(ctx, ty2);
    let (fields1, rest1) = flatten_fields(ctx, ty1);
    let (pairs, miss1, miss2) = associate_fields(fields1, fields2);
    mcomp_rec(ctx, env, state, rest1, rest2)?;
    let row_is_nil = |ty| {
        matches!(
            &*ctx.borrow_desc(object_row_of_fields(ctx, ty)),
            TypeDesc::Tnil
        )
    };
    if (!miss1.is_empty() && row_is_nil(ty2)) || (!miss2.is_empty() && row_is_nil(ty1)) {
        return mcomp_fail();
    }
    for (f1, f2) in pairs {
        mcomp_rec(ctx, env, state, f1.typ, f2.typ)?;
    }
    Ok(())
}

fn mcomp_row(
    ctx: &TypeContext,
    env: &Env,
    state: &mut McompState,
    row1: &RowDesc,
    row2: &RowDesc,
) -> TypeResult<()> {
    let row1 = row_repr(ctx, row1);
    let row2 = row_repr(ctx, row2);
    let (r1, r2, pairs) = merge_row_fields(&row1.row_fields, &row2.row_fields);
    let cannot_erase =
        |f: &RowField| matches!(btype::row_field_repr(ctx, f), RowField::Rpresent(_));
    if (row1.row_closed && r2.iter().any(|(_, f)| cannot_erase(f)))
        || (row2.row_closed && r1.iter().any(|(_, f)| cannot_erase(f)))
    {
        return mcomp_fail();
    }
    let pairs: Vec<(RowField, RowField)> = pairs
        .into_iter()
        .map(|(_, f1, f2)| {
            (
                btype::row_field_repr(ctx, f1),
                btype::row_field_repr(ctx, f2),
            )
        })
        .collect();
    for (f1, f2) in pairs {
        match (&f1, &f2) {
            (RowField::Rpresent(None), RowField::Rpresent(Some(_)) | RowField::Rabsent)
            | (RowField::Rpresent(Some(_)), RowField::Rpresent(None) | RowField::Rabsent)
            | (RowField::Rabsent, RowField::Rpresent(_)) => return mcomp_fail(),
            (RowField::Rpresent(None), RowField::Reither { types, .. })
            | (RowField::Reither { types, .. }, RowField::Rpresent(None))
                if !types.is_empty() =>
            {
                return mcomp_fail();
            }
            (RowField::Rpresent(Some(_)), RowField::Reither { constant: true, .. })
            | (RowField::Reither { constant: true, .. }, RowField::Rpresent(Some(_))) => {
                return mcomp_fail();
            }
            (RowField::Rpresent(Some(t1)), RowField::Rpresent(Some(t2))) => {
                mcomp_rec(ctx, env, state, *t1, *t2)?;
            }
            (
                RowField::Rpresent(Some(t1)),
                RowField::Reither {
                    constant: false,
                    types,
                    ..
                },
            ) => {
                for &t2 in types {
                    mcomp_rec(ctx, env, state, *t1, t2)?;
                }
            }
            (
                RowField::Reither {
                    constant: false,
                    types,
                    ..
                },
                RowField::Rpresent(Some(t2)),
            ) => {
                for &t1 in types {
                    mcomp_rec(ctx, env, state, *t2, t1)?;
                }
            }
            _ => {}
        }
    }
    Ok(())
}

fn mcomp_type_decl(
    ctx: &TypeContext,
    env: &Env,
    state: &mut McompState,
    p1: &Path,
    p2: &Path,
    tl1: crate::types::type_expr::TypeSlice<'_>,
    tl2: crate::types::type_expr::TypeSlice<'_>,
) -> TypeResult<()> {
    let Some(decl) = lookup_type_decl_for_path(ctx, env, p1).map(|d| d.into_owned()) else {
        return Ok(());
    };
    let Some(decl2) = lookup_type_decl_for_path(ctx, env, p2).map(|d| d.into_owned()) else {
        return Ok(());
    };
    // compatible_paths (compiler/ml/ctype.ml:1743) is `Path.same`.
    if p1.same(p2) {
        let inj: Vec<bool> = if decl.type_variance.len() == tl1.len() {
            decl.type_variance
                .iter()
                .map(|v| v.mem(VarianceFlag::Inj))
                .collect()
        } else {
            vec![false; tl1.len()]
        };
        for (i, (t1, t2)) in inj.into_iter().zip(tl1.iter().zip(tl2.iter())) {
            if i {
                mcomp_rec(ctx, env, state, t1, t2)?;
            }
        }
        return Ok(());
    }
    if non_aliasable(p1, &decl) && non_aliasable(p2, &decl2) {
        return mcomp_fail();
    }
    use super::TypeKind as K;
    match (&decl.type_kind, &decl2.type_kind) {
        (K::TypeRecord(lst, r), K::TypeRecord(lst2, r2)) if same_record_representation(r, r2) => {
            mcomp_list(ctx, env, state, tl1, tl2)?;
            mcomp_record_description(ctx, env, state, lst, lst2)
        }
        (K::TypeVariant(v1, _), K::TypeVariant(v2, _)) => {
            mcomp_list(ctx, env, state, tl1, tl2)?;
            mcomp_variant_description(ctx, env, state, v1, v2)
        }
        (K::TypeOpen, K::TypeOpen) => mcomp_list(ctx, env, state, tl1, tl2),
        (K::TypeAbstract, K::TypeAbstract) => Ok(()),
        (K::TypeAbstract, _) if !non_aliasable(p1, &decl) => Ok(()),
        (_, K::TypeAbstract) if !non_aliasable(p2, &decl2) => Ok(()),
        _ => mcomp_fail(),
    }
}

fn mcomp_variant_description(
    ctx: &TypeContext,
    env: &Env,
    state: &mut McompState,
    xs: &[super::decl::ConstructorDeclaration],
    ys: &[super::decl::ConstructorDeclaration],
) -> TypeResult<()> {
    use super::decl::ConstructorArguments as A;
    for (c1, c2) in xs.iter().zip(ys.iter()) {
        match (c1.cd_res, c2.cd_res) {
            (None, None) => {}
            (Some(t), Some(t2)) => mcomp_rec(ctx, env, state, t, t2)?,
            _ => return mcomp_fail(),
        }
        match (&c1.cd_args, &c2.cd_args) {
            (A::CstrTuple(l1), A::CstrTuple(l2)) => mcomp_list(ctx, env, state, l1.into(), l2.into())?,
            (A::CstrRecord(l1), A::CstrRecord(l2)) => {
                mcomp_record_description(ctx, env, state, l1, l2)?
            }
            _ => return mcomp_fail(),
        }
        if c1.cd_id.name() != c2.cd_id.name() {
            return mcomp_fail();
        }
    }
    if xs.len() != ys.len() {
        return mcomp_fail();
    }
    Ok(())
}

fn mcomp_record_description(
    ctx: &TypeContext,
    env: &Env,
    state: &mut McompState,
    xs: &[LabelDeclaration],
    ys: &[LabelDeclaration],
) -> TypeResult<()> {
    for (l1, l2) in xs.iter().zip(ys.iter()) {
        mcomp_rec(ctx, env, state, l1.ld_type, l2.ld_type)?;
        if !(l1.ld_id.name() == l2.ld_id.name()
            && l1.ld_mutable == l2.ld_mutable
            && l1.ld_optional == l2.ld_optional)
        {
            return mcomp_fail();
        }
    }
    if xs.len() != ys.len() {
        return mcomp_fail();
    }
    Ok(())
}

/// OCaml `unify3`'s same-path constructor case (compiler/ml/ctype.ml:2218-2245):
/// argument unification depends on the unification mode, equation
/// generation, and injectivity.
/// Constructor arguments paired for unification; most constructors have few.
type TypePairs = smallvec::SmallVec<[(TypeExprRef, TypeExprRef); 8]>;

fn unify_same_path_constructor_args(
    ctx: &TypeContext,
    state: &mut UnifyState,
    t1_expanded: TypeExprRef,
    t1: TypeExprRef,
    t2: TypeExprRef,
    path: &Path,
    pairs: TypePairs,
) -> TypeResult<()> {
    if state.mode == UnifyMode::Expression || !state.generate_equations {
        for (a, b) in pairs {
            unify(ctx, state, a, b)?;
        }
        return Ok(());
    }
    if state.assume_injective {
        let saved = (state.mode, state.generate_equations, state.assume_injective);
        state.mode = UnifyMode::Pattern;
        state.generate_equations = true;
        state.assume_injective = false;
        let result = pairs
            .into_iter()
            .try_for_each(|(a, b)| unify(ctx, state, a, b));
        (state.mode, state.generate_equations, state.assume_injective) = saved;
        return result;
    }
    let datatype = match state.env() {
        Some(env) => [t1_expanded, t1, t2]
            .into_iter()
            .any(|ty| expands_to_datatype(ctx, env, ty)),
        None => false,
    };
    if in_current_module(path) || datatype {
        for (a, b) in pairs {
            unify(ctx, state, a, b)?;
        }
        return Ok(());
    }
    let inj: smallvec::SmallVec<[bool; 8]> = match state
        .env()
        .and_then(|env| lookup_type_decl_for_path(ctx, env, path).map(|d| d.into_owned()))
    {
        Some(decl) => {
            if decl.type_variance.len() != pairs.len() {
                panic!("Ctype.unify3: variance arity mismatch in List.iter2");
            }
            decl.type_variance
                .iter()
                .map(|v| v.mem(VarianceFlag::Inj))
                .collect()
        }
        None => smallvec::smallvec![false; pairs.len()],
    };
    for (injective, (a, b)) in inj.into_iter().zip(pairs) {
        if injective {
            unify(ctx, state, a, b)?;
            continue;
        }
        let saved = (state.mode, state.generate_equations, state.assume_injective);
        state.mode = UnifyMode::Pattern;
        state.generate_equations = false;
        state.assume_injective = false;
        let snap = ctx.snapshot_type_state();
        let result = unify(ctx, state, a, b);
        let result = match result {
            Err(TypeError::Unify(_)) => {
                ctx.restore_type_state(snap);
                reify_in_unify_state(ctx, state, a)
                    .and_then(|()| reify_in_unify_state(ctx, state, b))
            }
            other => {
                drop(snap);
                other
            }
        };
        (state.mode, state.generate_equations, state.assume_injective) = saved;
        result?;
    }
    Ok(())
}

/// OCaml `reify env t` using the unifier's environment and newtype level.
fn reify_in_unify_state(
    ctx: &TypeContext,
    state: &mut UnifyState,
    ty: TypeExprRef,
) -> TypeResult<()> {
    let Some(newtype_level) = state.newtype_level else {
        panic!("Ctype.reify: get_newtype_level called outside pattern unification");
    };
    match state.env_mut() {
        Some(env) => reify(ctx, env, newtype_level, ty),
        None => Ok(()),
    }
}

/// OCaml `unify3` pattern-mode constructor mismatch and row clash
/// (compiler/ml/ctype.ml:2396-2399 and 2405-2411): reify both sides and,
/// when generating equations, accept the pair if `mcomp` finds it
/// compatible.
fn unify_pattern_constructor_mismatch(
    ctx: &TypeContext,
    state: &mut UnifyState,
    t1: TypeExprRef,
    t2: TypeExprRef,
) -> TypeResult<()> {
    reify_in_unify_state(ctx, state, t1)?;
    reify_in_unify_state(ctx, state, t2)?;
    if state.generate_equations {
        // ctype.ml:2266-2269: `mcomp` raises `Unify []`; the enclosing
        // `unify` adds the pair.
        let Some(env) = state.env() else {
            return Err(TypeError::Unify(vec![]));
        };
        if mcomp(ctx, env, t1, t2).is_err() {
            return Err(TypeError::Unify(vec![]));
        }
    }
    Ok(())
}

/// OCaml `unify3`'s equation arms (compiler/ml/ctype.ml:2370-2392), for
/// pattern unification that generates equations: when both sides are
/// instantiable nullary constructors, the one with the later newtype level
/// gets the other as its equation; when one side is, the other side is
/// reified and becomes its equation. `None` when no arm applies. One call is
/// at most two declaration lookups per side plus the reification and the
/// equation's copy of the destination.
fn unify_gadt_equation(
    ctx: &TypeContext,
    state: &mut UnifyState,
    t1: TypeExprRef,
    t2: TypeExprRef,
    path1: Option<Path>,
    path2: Option<Path>,
) -> Option<TypeResult<()>> {
    let env = state.env()?;
    let inst1 = path1.filter(|p| is_instantiable(ctx, env, p));
    let inst2 = path2.filter(|p| is_instantiable(ctx, env, p));
    let (source, destination) = match (inst1, inst2) {
        (Some(p1), Some(p2)) => {
            if find_newtype_level(ctx, env, &p1) > find_newtype_level(ctx, env, &p2) {
                (p1, t2)
            } else {
                (p2, t1)
            }
        }
        (Some(p1), None) => {
            if let Err(err) = reify_in_unify_state(ctx, state, t2) {
                return Some(Err(err));
            }
            (p1, t2)
        }
        (None, Some(p2)) => {
            if let Err(err) = reify_in_unify_state(ctx, state, t1) {
                return Some(Err(err));
            }
            (p2, t1)
        }
        (None, None) => return None,
    };
    let Some(newtype_level) = state.newtype_level else {
        panic!("Ctype.add_gadt_equation: get_newtype_level called outside pattern unification");
    };
    let env = state.env_mut()?;
    add_gadt_equation(ctx, env, &source, destination, newtype_level);
    Some(Ok(()))
}

/// OCaml `add_gadt_equation` (compiler/ml/ctype.ml:2093-2100). One call is
/// the recursion check on the destination plus a copy of it.
fn add_gadt_equation(
    ctx: &TypeContext,
    env: &mut Env,
    source_path: &Path,
    destination: TypeExprRef,
    newtype_level: i32,
) {
    if !local_non_recursive_abbrev(ctx, env, source_path, destination) {
        return;
    }

    // duplicate_type: structural copy of destination
    let destination_copy = subst_identity_copy(ctx, destination);
    let source_lev = find_newtype_level(ctx, env, source_path);

    // Create a new declaration with manifest = destination_copy
    let decl = super::TypeDeclaration {
        type_params: vec![],
        type_arity: 0,
        type_kind: super::TypeKind::TypeAbstract,
        type_private: super::PrivateFlag::Public,
        type_manifest: Some(destination_copy),
        type_variance: vec![],
        // OCaml `Env.add_local_constraint` (compiler/ml/env.ml:1805-1810)
        // keeps the definition level and records the pattern's newtype
        // level as the expansion level, the level of the GADT instance set
        // an expansion of this equation joins (ctype.ml:1215-1227).
        type_newtype_level: Some((source_lev.0, newtype_level)),
        type_loc: crate::types::DeclLoc::none(),
        type_attributes: vec![],
        type_immediate: false,
        type_representation: super::TypeRepresentation::Boxed,
        type_shape: crate::types::ValueShape::Unstated,
        type_inlined_types: vec![],
        type_path: None,
    };

    // Add as a local constraint
    env.add_local_constraint(*source_path, decl);
    // OCaml add_gadt_equation calls cleanup_abbrev after installing the new
    // local constraint so future expansions observe the updated equation.
    ctx.clear_abbrev_memos();
}

fn reified_type_decl(newtype_level: i32) -> super::TypeDeclaration {
    super::TypeDeclaration {
        type_params: vec![],
        type_arity: 0,
        type_kind: super::TypeKind::TypeAbstract,
        type_private: super::PrivateFlag::Public,
        type_manifest: None,
        type_variance: vec![],
        type_newtype_level: Some((newtype_level, newtype_level)),
        type_loc: crate::types::DeclLoc::none(),
        type_attributes: vec![],
        type_immediate: false,
        type_representation: super::TypeRepresentation::Boxed,
        type_shape: crate::types::ValueShape::Unstated,
        type_inlined_types: vec![],
        type_path: None,
    }
}

fn create_reified_constr(
    ctx: &TypeContext,
    env: &mut Env,
    newtype_level: i32,
    level: i32,
    name: Option<crate::name::Name>,
) -> TypeExprRef {
    let prefix = name.map_or_else(|| "$".to_string(), |name| format!("$'{name}"));
    let name = ctx.next_reified_abstract_name(&prefix);
    let ident = ctx.create_ident(&name);
    let decl = reified_type_decl(newtype_level);
    env.add_type(ident, decl);
    let path = Path::pident(ident);
    let abbrev = ctx.alloc_abbrev(AbbrevMemo::Mnil);
    ctx.alloc_type_at_level(
        TypeDesc::Tconstr {
            path,
            args: ctx.new_type_list(&[]),
            abbrev,
        },
        level,
    )
}

/// Match OCaml `Ctype.reify`: replace free RHS variables in a local GADT
/// equation with fresh local abstract types before installing the constraint.
fn reify(ctx: &TypeContext, env: &mut Env, newtype_level: i32, ty: TypeExprRef) -> TypeResult<()> {
    fn iterator(
        ctx: &TypeContext,
        env: &mut Env,
        newtype_level: i32,
        visited: &mut TypeExprRefSet,
        ty: TypeExprRef,
    ) -> TypeResult<()> {
        let ty = ctx.repr(ty);
        if !visited.insert(ty) {
            return Ok(());
        }

        let desc = ctx.get_desc(ty);
        match &*desc {
            TypeDesc::Tvar(name) => {
                let name = *name;
                let level = ctx.get_level(ty);
                let reified = create_reified_constr(ctx, env, newtype_level, level, name);
                link_type(ctx, ty, reified);
                if level < newtype_level {
                    let rhs = ctx.alloc_type_at_level(
                        TypeDesc::Tvar(None),
                        level,
                    );
                    return Err(TypeError::Unify(vec![(reified, rhs)]));
                }
                Ok(())
            }
            // compiler/ml/ctype.ml:1698-1714: non-static rows get a fresh
            // abstract row variable (or recurse into the fixed row_more), then
            // only the row's field types are visited through `iter_row`.
            TypeDesc::Tvariant(row) => {
                let row = super::btype::row_repr(ctx, &ctx.row_desc(row));
                if !super::btype::static_row(ctx, &row) {
                    if row.row_fixed {
                        iterator(
                            ctx,
                            env,
                            newtype_level,
                            visited,
                            super::btype::row_more(ctx, &row),
                        )?;
                    } else {
                        let m = ctx.repr(row.row_more);
                        let TypeDesc::Tvar(name) = ctx.get_desc(m).into_desc() else {
                            panic!("Ctype.reify: non-variable row_more in a non-static row");
                        };
                        let m_level = ctx.get_level(m);
                        let t = create_reified_constr(ctx, env, newtype_level, m_level, name);
                        let fixed_row = RowDesc {
                            row_fields: Default::default(),
                            row_fixed: true,
                            row_more: t,
                            ..row.clone()
                        };
                        let fixed = ctx.alloc_type_at_level(
                            TypeDesc::Tvariant(ctx.new_row_desc(fixed_row)),
                            m_level,
                        );
                        link_type(ctx, m, fixed);
                        if m_level < newtype_level {
                            let rhs = ctx.alloc_type_at_level(
                                TypeDesc::Tvar(None),
                                m_level,
                            );
                            return Err(TypeError::Unify(vec![(t, rhs)]));
                        }
                    }
                }
                let mut children = Vec::new();
                super::btype::iter_row(ctx, &row, |child| children.push(child));
                for child in children {
                    iterator(ctx, env, newtype_level, visited, child)?;
                }
                Ok(())
            }
            // compiler/ml/ctype.ml:1715-1716.
            TypeDesc::Tconstr { path, .. } if path.head_name().starts_with('#') => {
                let expanded = full_expand(ctx, env, ty);
                let mut children = Vec::new();
                iter_type_expr(ctx, expanded, |child| children.push(child));
                for child in children {
                    iterator(ctx, env, newtype_level, visited, child)?;
                }
                Ok(())
            }
            _ => {
                let mut children = Vec::new();
                iter_type_expr(ctx, ty, |child| children.push(child));
                for child in children {
                    iterator(ctx, env, newtype_level, visited, child)?;
                }
                Ok(())
            }
        }
    }

    let mut visited = TypeExprRefSet::new();
    iterator(ctx, env, newtype_level, &mut visited, ty)
}

// ============================================================================
// Occurs Check
// ============================================================================

/// Check if a type variable occurs in another type.
///
/// This is the occurs check that prevents infinite types.
/// Returns `true` if `needle` occurs in `haystack`.
/// Whether `needle` is reachable from `haystack`, searched without a visited
/// set within `budget` nodes: `Some(found)` when the search finished, `None`
/// when the budget ran out (which also bounds cycles and repeatedly visited
/// shared nodes). With `shallow_rows`, object and variant nodes are not
/// entered (the `occurs` check); otherwise every child is.
fn reaches_quick(
    ctx: &TypeContext,
    needle: TypeExprRef,
    haystack: TypeExprRef,
    shallow_rows: bool,
    budget: &mut u32,
) -> Option<bool> {
    let haystack = ctx.repr(haystack);
    if needle == haystack {
        return Some(true);
    }
    if *budget == 0 {
        return None;
    }
    *budget -= 1;
    let desc = ctx.borrow_desc(haystack);
    let mut search = |children: &mut dyn Iterator<Item = TypeExprRef>| {
        for child in children {
            if reaches_quick(ctx, needle, child, shallow_rows, budget)? {
                return Some(true);
            }
        }
        Some(false)
    };
    match &*desc {
        TypeDesc::Tobject { .. } | TypeDesc::Tvariant(_) if shallow_rows => Some(false),
        TypeDesc::Tvar(..) | TypeDesc::Tnil | TypeDesc::Tunivar(..) => Some(false),
        TypeDesc::Tconstr { args, .. } | TypeDesc::Ttuple(args) => {
            search(&mut ctx.type_list(args).iter())
        }
        TypeDesc::Tarrow { args, ret } => search(
            &mut ctx
                .type_args(args)
                .iter()
                .map(|arg| arg.typ)
                .chain(std::iter::once(*ret)),
        ),
        _ => {
            let mut children: smallvec::SmallVec<[TypeExprRef; 8]> = smallvec::SmallVec::new();
            iter_type_expr(ctx, haystack, |child| children.push(child));
            search(&mut children.into_iter())
        }
    }
}

/// What one complete walk of a type found (see [`binding_facts`]).
#[derive(Clone, Copy)]
struct BindingFacts {
    /// The variable is not reachable from the type, so `deep_occur` is false
    /// and `occur_check` succeeds.
    var_free: bool,
    /// No `Tunivar` or `Tpoly` is reachable from the type, so `occur_univar`
    /// succeeds.
    univar_free: bool,
}

/// Walks every node reachable from `ty`, objects and variant rows included,
/// without a visited set. `None` when the type has more than a small budget
/// of nodes; that also bounds cycles and repeatedly visited shared nodes, so
/// a finished walk saw a finite tree and the checks that fail on a repeated
/// node (`occur_check`) cannot fail on it.
fn binding_facts(ctx: &TypeContext, var: TypeExprRef, ty: TypeExprRef) -> Option<BindingFacts> {
    fn walk(
        ctx: &TypeContext,
        var: TypeExprRef,
        ty: TypeExprRef,
        budget: &mut u32,
        facts: &mut BindingFacts,
    ) -> Option<()> {
        let ty = ctx.repr(ty);
        if ty == var {
            facts.var_free = false;
            return Some(());
        }
        if *budget == 0 {
            return None;
        }
        *budget -= 1;
        let desc = ctx.borrow_desc(ty);
        match &*desc {
            TypeDesc::Tvar(_) | TypeDesc::Tnil => Some(()),
            TypeDesc::Tunivar(_) => {
                facts.univar_free = false;
                Some(())
            }
            TypeDesc::Tconstr { args, .. } | TypeDesc::Ttuple(args) => ctx
                .type_list(args)
                .iter()
                .try_for_each(|arg| walk(ctx, var, arg, budget, facts)),
            TypeDesc::Tarrow { args, ret } => {
                ctx.type_args(args)
                    .iter()
                    .try_for_each(|arg| walk(ctx, var, arg.typ, budget, facts))?;
                walk(ctx, var, *ret, budget, facts)
            }
            other => {
                if matches!(other, TypeDesc::Tpoly { .. }) {
                    facts.univar_free = false;
                }
                let mut children: smallvec::SmallVec<[TypeExprRef; 8]> = smallvec::SmallVec::new();
                iter_type_expr(ctx, ty, |child| children.push(child));
                children
                    .into_iter()
                    .try_for_each(|child| walk(ctx, var, child, budget, facts))
            }
        }
    }

    let mut facts = BindingFacts {
        var_free: true,
        univar_free: true,
    };
    let mut budget = 64;
    walk(ctx, ctx.repr(var), ty, &mut budget, &mut facts)?;
    Some(facts)
}

/// OCaml `Ctype.occur` as a predicate: whether `needle` occurs in
/// `haystack` (through links and abbreviation memos).
pub fn occurs(ctx: &TypeContext, needle: TypeExprRef, haystack: TypeExprRef) -> bool {
    fn occurs_rec(
        ctx: &TypeContext,
        needle: TypeExprRef,
        haystack: TypeExprRef,
        visited: &mut TypeExprRefSet,
    ) -> bool {
        let haystack = ctx.repr(haystack);
        if needle == haystack {
            return true;
        }
        if !visited.insert(haystack) {
            return false;
        }

        // OCaml ctype.ml occur_rec does not recurse into object/variant nodes
        // for regular expression-mode occurs checks.
        let should_recurse = {
            let desc = ctx.borrow_desc(haystack);
            !matches!(&*desc, TypeDesc::Tobject { .. } | TypeDesc::Tvariant(_))
        };
        if !should_recurse {
            return false;
        }

        let mut found = false;
        iter_type_expr(ctx, haystack, |child| {
            if !found && occurs_rec(ctx, needle, child, visited) {
                found = true;
            }
        });
        found
    }

    let needle = ctx.repr(needle);
    let mut budget = 256;
    if let Some(found) = reaches_quick(ctx, needle, haystack, true, &mut budget) {
        return found;
    }
    let mut visited = TypeExprRefSet::new();
    occurs_rec(ctx, needle, haystack, &mut visited)
}

/// Whether the `occur_univar` walk from `ty` certainly meets no `Tunivar`.
///
/// Visits a superset of that walk's nodes (every constructor argument, where
/// the walk skips invariant ones) without its visited set, variance lookups
/// or argument copies, and gives up (`false`) on reaching a `Tunivar` or
/// `Tpoly` or after `budget` nodes, which also bounds cycles and sharing.
fn surely_univar_free(ctx: &TypeContext, ty: TypeExprRef, budget: &mut u32) -> bool {
    let ty = ctx.repr(ty);
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    let desc = ctx.borrow_desc(ty);
    match &*desc {
        TypeDesc::Tvar(_) | TypeDesc::Tnil => true,
        TypeDesc::Tunivar(_) | TypeDesc::Tpoly { .. } => false,
        TypeDesc::Tconstr { args, .. } | TypeDesc::Ttuple(args) => ctx
            .type_list(args)
            .iter()
            .all(|arg| surely_univar_free(ctx, arg, budget)),
        TypeDesc::Tarrow { args, ret } => {
            ctx.type_args(args)
                .iter()
                .all(|arg| surely_univar_free(ctx, arg.typ, budget))
                && surely_univar_free(ctx, *ret, budget)
        }
        _ => {
            let mut children: smallvec::SmallVec<[TypeExprRef; 8]> = smallvec::SmallVec::new();
            iter_type_expr(ctx, ty, |child| children.push(child));
            children
                .into_iter()
                .all(|child| surely_univar_free(ctx, child, budget))
        }
    }
}

/// Whether checking `ty` against a fresh expected variable at `level`
/// would only link the expected variable to `ty`.
///
/// Unlike a ground-type shortcut this permits variables below a structure,
/// but never skips a level update: `update_level_checked` itself returns at
/// this root level. Keep variable roots (unify_types links the *left* variable
/// to the expected one), possible universal escapes, and higher levels on the
/// ordinary path. The bounded walk also conservatively excludes large/cyclic
/// types, without forcing any declaration or abbreviation.
pub(crate) fn fresh_expected_only_links(ctx: &TypeContext, ty: TypeExprRef, level: i32) -> bool {
    let ty = ctx.repr(ty);
    !matches!(&*ctx.borrow_desc(ty), TypeDesc::Tvar(_))
        && ctx.get_level(ty) <= level
        && surely_univar_free(ctx, ty, &mut 256)
}

/// OCaml `occur` / `occur_rec` (compiler/ml/ctype.ml:1347-1395).
///
/// Fails when `ty0` occurs in `ty`. An occurrence found below a type
/// constructor is retried after expanding the constructor head, so
/// abbreviations such as `type t<'a> = int` do not count as recursion. In
/// pattern mode, recursion through contractive (datatype) constructors and
/// through structural nodes is allowed (`allow_recursive`).
#[derive(PartialEq, Eq)]
enum OccurMark {
    Unseen,
    OnPath,
    Done,
}

/// Visit marks of the occurs pre-pass: local nodes in an epoch-stamped
/// array indexed by node, store nodes in a set (`epoch * 2` = on the
/// current path, `epoch * 2 + 1` = fully visited).
#[derive(Default)]
struct OccurMarks {
    epoch: u32,
    local: Vec<u32>,
    store: crate::fast_hash::AHashMap<TypeExprRef, bool>,
}

impl OccurMarks {
    fn begin(&mut self) {
        self.epoch += 1;
        if self.epoch >= u32::MAX / 2 {
            self.epoch = 1;
            self.local.iter_mut().for_each(|m| *m = 0);
        }
        self.store.clear();
    }

    fn get(&self, ty: TypeExprRef) -> OccurMark {
        if ty.is_store() {
            return match self.store.get(&ty) {
                None => OccurMark::Unseen,
                Some(false) => OccurMark::OnPath,
                Some(true) => OccurMark::Done,
            };
        }
        match self.local.get(ty.index()).copied() {
            Some(m) if m == self.epoch * 2 => OccurMark::OnPath,
            Some(m) if m == self.epoch * 2 + 1 => OccurMark::Done,
            _ => OccurMark::Unseen,
        }
    }

    fn set(&mut self, ty: TypeExprRef, mark: OccurMark) {
        if ty.is_store() {
            self.store.insert(ty, mark == OccurMark::Done);
            return;
        }
        let idx = ty.index();
        if idx >= self.local.len() {
            self.local.resize((idx + 1).next_power_of_two(), 0);
        }
        self.local[idx] = self.epoch * 2 + u32::from(mark == OccurMark::Done);
    }
}

thread_local! {
    static OCCUR_MARKS: std::cell::RefCell<OccurMarks> = std::cell::RefCell::new(OccurMarks::default());
}

/// Why the occurs check ends.
enum OccurStop {
    /// OCaml's `Occur`.
    Occur,
    /// `Unify` of an expansion: it leaves the check, because `occur_rec`
    /// expands with `try_expand_once` and catches `Occur` only
    /// (compiler/ml/ctype.ml:1397-1404).
    Clash(HeadClash),
}

pub(crate) fn occur_check(
    ctx: &TypeContext,
    env: Option<&Env>,
    mode: UnifyMode,
    ty0: TypeExprRef,
    ty: TypeExprRef,
) -> TypeResult<()> {
    fn occur_rec(
        ctx: &TypeContext,
        env: Option<&Env>,
        allow_recursive: bool,
        visited: &mut Vec<TypeExprRef>,
        ty0: TypeExprRef,
        ty: TypeExprRef,
    ) -> Result<(), OccurStop> {
        let ty = ctx.repr(ty);
        if ty == ty0 {
            return Err(OccurStop::Occur);
        }
        let desc = ctx.get_desc(ty);
        match &*desc {
            TypeDesc::Tconstr { path, .. } => {
                let path = *path;
                if allow_recursive && env.is_some_and(|env| is_contractive(ctx, env, &path)) {
                    return Ok(());
                }
                let direct = if visited.contains(&ty) {
                    Err(OccurStop::Occur)
                } else {
                    visited.push(ty);
                    let mut children = Vec::new();
                    iter_type_expr(ctx, ty, |child| children.push(child));
                    let result = children.into_iter().try_for_each(|child| {
                        occur_rec(ctx, env, allow_recursive, visited, ty0, child)
                    });
                    visited.pop();
                    result
                };
                let Err(OccurStop::Occur) = direct else {
                    return direct;
                };
                // `try_expand_head try_expand_once env ty`, then retry.
                // To the end of the head, not one step: an expansion on the
                // way may have linked `ty0` (`(int as 'a)` with this type
                // for `'a`), and the caller links it anew. Reading the head
                // while the first link stands makes the memorized
                // expansions point past `ty0` (`repr`).
                let expanded = match env {
                    Some(env) => expand_head_unif(ctx, env, ty).map_err(OccurStop::Clash)?,
                    None => ty,
                };
                if expanded == ty {
                    return Err(OccurStop::Occur);
                }
                occur_rec(ctx, env, allow_recursive, visited, ty0, expanded)
            }
            TypeDesc::Tobject { .. } | TypeDesc::Tvariant(_) => Ok(()),
            _ => {
                if allow_recursive || visited.contains(&ty) {
                    return Ok(());
                }
                visited.push(ty);
                let mut children = Vec::new();
                iter_type_expr(ctx, ty, |child| children.push(child));
                let result = children.into_iter().try_for_each(|child| {
                    occur_rec(ctx, env, allow_recursive, visited, ty0, child)
                });
                visited.pop();
                result
            }
        }
    }

    /// `occur_rec` can only fail by reaching `ty0` or by revisiting a node on
    /// its current path; when one walk over the graph (each node once,
    /// stopping where `occur_rec` stops at objects and variants) sees
    /// neither, every branch of `occur_rec` succeeds.
    fn surely_occur_free(
        ctx: &TypeContext,
        ty0: TypeExprRef,
        ty: TypeExprRef,
        marks: &mut OccurMarks,
    ) -> bool {
        let ty = ctx.repr(ty);
        if ty == ty0 {
            return false;
        }
        // Shared-store nodes never point at a compilation's own nodes, so a
        // local `ty0` cannot occur below one.
        if ty.is_store() && !ty0.is_store() {
            return true;
        }
        // Children in `iter_type_expr` order, read under one borrow; leaves
        // and the nodes `occur_rec` stops at need no bookkeeping.
        let mut children: smallvec::SmallVec<[TypeExprRef; 8]> = smallvec::SmallVec::new();
        {
            let desc = ctx.borrow_desc(ty);
            match &*desc {
                TypeDesc::Tvar(..)
                | TypeDesc::Tnil
                | TypeDesc::Tunivar(..)
                | TypeDesc::Tobject { .. }
                | TypeDesc::Tvariant(_) => return true,
                TypeDesc::Tconstr { args, .. } | TypeDesc::Tpackage { args, .. }
                    if args.is_empty() =>
                {
                    return true;
                }
                TypeDesc::Tconstr { args, .. } | TypeDesc::Tpackage { args, .. } => {
                    children.extend(ctx.type_list(args).iter())
                }
                TypeDesc::Ttuple(types) => children.extend(ctx.type_list(types).iter()),
                TypeDesc::Tarrow { args, ret } => {
                    children.extend(ctx.type_args(args).iter().map(|arg| arg.typ));
                    children.push(*ret);
                }
                TypeDesc::Tfield { typ, rest, .. } => children.extend([*typ, *rest]),
                TypeDesc::Tlink(t) | TypeDesc::Tsubst(t) => children.push(*t),
                TypeDesc::Tpoly { body, vars } => {
                    children.push(*body);
                    children.extend(ctx.type_list(vars).iter());
                }
            }
        }
        match marks.get(ty) {
            OccurMark::Done => return true,
            OccurMark::OnPath => return false,
            OccurMark::Unseen => {}
        }
        marks.set(ty, OccurMark::OnPath);
        for child in children {
            if !surely_occur_free(ctx, ty0, child, marks) {
                return false;
            }
        }
        marks.set(ty, OccurMark::Done);
        true
    }

    let allow_recursive = mode == UnifyMode::Pattern;
    let ty0 = ctx.repr(ty0);
    let free = OCCUR_MARKS.with(|marks| {
        let mut marks = marks.borrow_mut();
        marks.begin();
        surely_occur_free(ctx, ty0, ty, &mut marks)
    });
    if free {
        return Ok(());
    }
    let mut visited = Vec::new();
    occur_rec(ctx, env, allow_recursive, &mut visited, ty0, ty).map_err(|stop| match stop {
        OccurStop::Occur => TypeError::Unify(vec![]),
        OccurStop::Clash(clash) => clash.into(),
    })
}

/// Match OCaml's `occur_univar` pass before linking a type variable.
///
/// OCaml compiler/ml/ctype.ml:1688-1724 walks the candidate type after the
/// regular occurs check. For parameterized constructors it calls
/// `Env.find_type` to read variance before deciding which arguments to visit;
/// that lookup is observable because env.ml:800-813 reaches lazy component
/// tables. Keep this as part of variable unification instead of forcing module
/// signatures from typecore call sites.
fn occur_univar(ctx: &TypeContext, env: &Env, ty: TypeExprRef) -> TypeResult<()> {
    // The walk below can only fail on a reachable `Tunivar`, which is rare;
    // rule it out cheaply first.
    let mut budget = 256;
    if surely_univar_free(ctx, ty, &mut budget) {
        return Ok(());
    }
    fn occur_rec(
        ctx: &TypeContext,
        env: &Env,
        bound: &mut Vec<TypeExprRef>,
        visited: &mut TypeExprRefSet,
        ty: TypeExprRef,
    ) -> TypeResult<()> {
        let ty = ctx.repr(ty);
        if !visited.insert(ty) {
            return Ok(());
        }

        let desc = ctx.borrow_desc(ty);
        match &*desc {
            TypeDesc::Tunivar(..) => {
                if !bound.contains(&ty) {
                    return Err(TypeError::Unify(vec![(ty, ctx.new_var(None))]));
                }
                Ok(())
            }
            TypeDesc::Tpoly { body, vars } => {
                let body = *body;
                let vars = *vars;
                let old_bound_len = bound.len();
                for var in ctx.type_list(vars) {
                    bound.push(ctx.repr(var));
                }
                let result = occur_rec(ctx, env, bound, visited, body);
                bound.truncate(old_bound_len);
                result
            }
            TypeDesc::Tconstr { args, .. } if args.is_empty() => Ok(()),
            TypeDesc::Tconstr { path, args, .. } => {
                let path = *path;
                let args: smallvec::SmallVec<[TypeExprRef; 8]> =
                    ctx.type_list(args).iter().collect();
                // OCaml compiler/ml/ctype.ml occur_univar reads only the
                // declaration's variances through `Env.find_type`, which is
                // fixed within one module scope; memoize the visit mask.
                let scope_id = env.scope_id();
                let mask = match ctx.find_occur_variance_mask(scope_id, &path) {
                    Some(mask) => mask,
                    None => {
                        let mask = lookup_type_decl_for_path(ctx, env, &path).map(|decl| {
                            // A declaration with more than 64 parameters would
                            // not fit the mask; visit every argument instead.
                            if decl.type_variance.len() > 64 {
                                return u64::MAX;
                            }
                            let mut mask = 0u64;
                            for (index, variance) in decl.type_variance.iter().enumerate() {
                                if variance.mem(VarianceFlag::MayPos)
                                    || variance.mem(VarianceFlag::MayNeg)
                                {
                                    mask |= 1 << index;
                                }
                            }
                            mask
                        });
                        ctx.register_occur_variance_mask(scope_id, &path, mask);
                        mask
                    }
                };
                if let Some(mask) = mask.filter(|mask| *mask != u64::MAX) {
                    for (index, arg) in args.iter().enumerate().take(64) {
                        if mask & (1 << index) != 0 {
                            occur_rec(ctx, env, bound, visited, *arg)?;
                        }
                    }
                    Ok(())
                } else {
                    for arg in args {
                        occur_rec(ctx, env, bound, visited, arg)?;
                    }
                    Ok(())
                }
            }
            _ => {
                let mut children: smallvec::SmallVec<[TypeExprRef; 8]> = smallvec::SmallVec::new();
                iter_type_expr(ctx, ty, |child| children.push(child));
                for child in children {
                    occur_rec(ctx, env, bound, visited, child)?;
                }
                Ok(())
            }
        }
    }

    // Univars bound by enclosing `Tpoly`s; a short stack, restored on exit.
    let mut bound = Vec::new();
    let mut visited = TypeExprRefSet::new();
    occur_rec(ctx, env, &mut bound, &mut visited, ty)
}

/// Deep occur check - follows type constructors.
pub fn deep_occur(ctx: &TypeContext, needle: TypeExprRef, haystack: TypeExprRef) -> bool {
    fn deep_occur_rec(
        ctx: &TypeContext,
        needle: TypeExprRef,
        haystack: TypeExprRef,
        visited: &mut TypeExprRefSet,
    ) -> bool {
        let haystack = ctx.repr(haystack);
        if needle == haystack {
            return true;
        }
        if !visited.insert(haystack) {
            return false;
        }

        let desc = ctx.borrow_desc(haystack);
        match &*desc {
            TypeDesc::Tconstr { args, .. } => ctx
                .type_list(args)
                .iter()
                .any(|arg| deep_occur_rec(ctx, needle, arg, visited)),
            _ => {
                let mut found = false;
                iter_type_expr(ctx, haystack, |child| {
                    if !found && deep_occur_rec(ctx, needle, child, visited) {
                        found = true;
                    }
                });
                found
            }
        }
    }

    let needle = ctx.repr(needle);
    let mut budget = 256;
    if let Some(found) = reaches_quick(ctx, needle, haystack, false, &mut budget) {
        return found;
    }
    let mut visited = TypeExprRefSet::new();
    deep_occur_rec(ctx, needle, haystack, &mut visited)
}

/// Check if a type contains any Tvariant node (shallow check of Tconstr args).
/// Used to prevent identity sharing of types whose variant args would be
/// contaminated across branches (e.g. result<string, [#InvalidString]>).
pub fn type_contains_variant(ctx: &TypeContext, ty: TypeExprRef) -> bool {
    let ty = ctx.repr(ty);
    let desc = ctx.borrow_desc(ty);
    match &*desc {
        TypeDesc::Tvariant(_) => true,
        TypeDesc::Tconstr { args, .. } => ctx
            .type_list(args)
            .iter()
            .any(|arg| matches!(&*ctx.borrow_desc(ctx.repr(arg)), TypeDesc::Tvariant(_))),
        _ => false,
    }
}

// ============================================================================
// Link Types
// ============================================================================

/// Link two types together (for unification).
///
/// This makes `t1` point to `t2`, effectively making them the same type.
/// The level of `t2` is updated to be the minimum of both levels.
pub fn link_type(ctx: &TypeContext, t1: TypeExprRef, t2: TypeExprRef) {
    // OCaml btype.ml:633-651 performs this mutation even for dependency
    // declaration nodes (e.g. ctype.ml:2118-2127 and record coercion). The
    // context overlays stored-node writes for this compilation; do not skip
    // the link, since later repr/instance calls must observe it.
    let t1_repr = ctx.repr(t1);
    let t2_repr = ctx.repr(t2);
    let source_name = {
        let desc = ctx.borrow_desc(t1_repr);
        match &*desc {
            TypeDesc::Tvar(name) => Some(*name),
            _ => None,
        }
    };
    let target_name = {
        let desc = ctx.borrow_desc(t2_repr);
        match &*desc {
            TypeDesc::Tvar(name) => Some(*name),
            _ => None,
        }
    };

    // Match OCaml Btype.link_type naming behavior:
    // - propagate source name to an anonymous target variable
    // - when both are named, keep source name if source level is lower
    match (source_name, target_name) {
        (Some(Some(name)), Some(None)) => {
            ctx.set_desc(
                t2_repr,
                TypeDesc::Tvar(Some(name)),
            );
        }
        (Some(Some(name)), Some(Some(_existing)))
            if ctx.get_level(t1_repr) < ctx.get_level(t2_repr) =>
        {
            ctx.set_desc(t2_repr, TypeDesc::Tvar(Some(name)));
        }
        _ => {}
    }

    let level1 = ctx.get_level(t1);
    let level2 = ctx.get_level(t2);

    // Update level to minimum
    if level1 < level2 {
        ctx.set_level(t2, level1);
    }

    // Make t1 point to t2
    ctx.set_desc(t1, TypeDesc::Tlink(t2));
}

/// Update the level of a type and its children.
pub fn update_level(ctx: &TypeContext, level: i32, ty: TypeExprRef) {
    let ty = ctx.repr(ty);
    if level < ctx.get_level(ty) {
        if ctx.compiler_counters_enabled() {
            crate::perf_counters::census_update_level(ctx, level, ty);
        }
        update_level_rec(ctx, level, ty);
    }
}

/// `ty` is a representative above `level`.
fn update_level_rec(ctx: &TypeContext, level: i32, ty: TypeExprRef) {
    ctx.set_level(ty, level);
    iter_type_expr(ctx, ty, |child| {
        let child = ctx.repr(child);
        if level < ctx.get_level(child) {
            update_level_rec(ctx, level, child);
        }
    });
}

/// Environment-aware update_level matching OCaml ctype.ml:652-676.
/// When lowering the level of a Tconstr whose constructor's binding level
/// is above the target, expand the abbreviation and link the original type
/// to its expansion. This normalizes module-alias paths (e.g.,
/// `Pdot(Pident("U"), "t")` → `Pident("list")`).
pub fn update_level_expand(ctx: &TypeContext, env: &Env, level: i32, ty: TypeExprRef) {
    // Callers of this form ignore an escaping constructor, like the memoized
    // expansion in OCaml `expand_abbrev` (ctype.ml:1153-1160).
    let _ = update_level_checked(ctx, env, level, ty);
}

/// The tail of OCaml `unify1_var` (ctype.ml:2086-2095): link the variable,
/// then lower levels; if a constructor would escape, undo the link.
fn unify1_var_link(
    ctx: &TypeContext,
    state: &mut UnifyState,
    var: TypeExprRef,
    ty: TypeExprRef,
) -> Result<(), TypeError> {
    let level = ctx.get_level(var);
    let Some(env) = state.env() else {
        update_level(ctx, level, ty);
        link_type(ctx, var, ty);
        return Ok(());
    };
    let var_desc = ctx.get_desc(var).into_desc();
    link_type(ctx, var, ty);
    if let Err(err) = update_level_checked(ctx, env, level, ty) {
        ctx.set_desc(var, var_desc);
        return Err(err);
    }
    Ok(())
}

/// OCaml `update_level !env` where Rust makes the plain [`update_level`]:
/// once a type has joined an instance set in this unit and `env` has an
/// instance scope, [`update_level_checked`], which refuses to lower a member
/// below the level of its set (compiler/ml/ctype.ml:587-589). Inline: a unit
/// where no type has joined a set pays one load and one branch, and the plain
/// update as before.
#[inline(always)]
fn update_level_with_gadt_instances(
    ctx: &TypeContext,
    env: Option<&Env>,
    level: i32,
    ty: TypeExprRef,
) -> Result<(), TypeError> {
    if ctx.has_gadt_instances()
        && let Some(env) = env
        && !env.gadt_instance_scope().is_none()
    {
        return update_level_checked(ctx, env, level, ty);
    }
    update_level(ctx, level, ty);
    Ok(())
}

/// OCaml `update_level` (ctype.ml:615-622): first lower levels without
/// expanding parameterized constructors; if a constructor would escape its
/// scope, backtrack and retry expanding them. The error is OCaml's
/// `Unify [(ty, newvar2 level)]`.
pub(crate) fn update_level_checked(
    ctx: &TypeContext,
    env: &Env,
    level: i32,
    ty: TypeExprRef,
) -> Result<(), TypeError> {
    let ty = ctx.repr(ty);
    if ctx.get_level(ty) <= level {
        return Ok(());
    }
    update_level_checked_above(ctx, env, level, ty)
}

/// [`update_level_checked`] of a representative above `level`.
fn update_level_checked_above(
    ctx: &TypeContext,
    env: &Env,
    level: i32,
    ty: TypeExprRef,
) -> Result<(), TypeError> {
    if ctx.compiler_counters_enabled() {
        crate::perf_counters::census_update_level(ctx, level, ty);
    }
    // A node in a GADT instance set may refuse to be lowered
    // (`update_level_pass`), which the plain update does not test: it is
    // skipped in an environment with an instance scope. One load and one
    // branch when the unit has none.
    let instances = ctx.has_gadt_instances() && !env.gadt_instance_scope().is_none();
    if !instances && lower_plain_levels(ctx, env, level, ty) {
        return Ok(());
    }
    let snapshot = ctx.snapshot_type_state();
    if update_level_pass(ctx, env, level, false, ty).is_ok() {
        return Ok(());
    }
    ctx.restore_type_state(snapshot);
    update_level_pass(ctx, env, level, true, ty)
        .map_err(|escaping| TypeError::Unify(vec![(escaping, new_var_at_level(ctx, level))]))
}

/// Whether a level update that meets a constructor or row name `path` has
/// to look the path up: OCaml `get_level env p` (ctype.ml:666-673) is the
/// declaration's newtype level, or the binding time of the path's head, and
/// the update expands or fails when that is above the target level.
///
/// This is the `HAS_SCOPED` flag of docs/CHECKER_REDESIGN.md C.2, made
/// conservative. The design calls a path scoped when it is bound above the
/// level `init_def` set for the current structure item. That is not enough:
/// a weak variable of an earlier item keeps that item's level, which is
/// below the binding time of every type declared later, so lowering a later
/// type to it must fail
/// (`tests/build_tests/super_errors/fixtures/weak_variable_escapes_later_type.res`).
/// Only the two kinds of path whose level is a constant that no level in use
/// can be below are unscoped:
///
/// - A path rooted in another compilation unit: binding time 0, and its
///   declaration never has a newtype level ([`get_level_in_env`]).
/// - A predefined type: binding time at most `PREDEF_STAMP_BARRIER`, no
///   newtype level. [`lower_plain_levels`] is not used for a target level at
///   or below the barrier.
fn path_is_scoped(path: &Path) -> bool {
    match path.view() {
        // Only a stamp up to the barrier can be one of `Predef`'s: test the
        // range before the name.
        PathView::Pident(id) => {
            id.stamp() > super::predef::PREDEF_STAMP_BARRIER
                || !(id.is_persistent() || super::predef::is_predef_type_ident(id))
        }
        PathView::Pdot(parent, _, _) => !path_root_is_persistent(parent),
        PathView::Papply(_, _) => true,
    }
}

/// The level update of a plain type: lower to `level` every node of `ty`
/// above it, with no snapshot, no declaration lookup and no retry. Returns
/// `false`, having changed nothing, when `ty` is not plain; the caller then
/// runs the general update.
///
/// A type is plain when every node the update would lower is a variable, a
/// tuple, an arrow, or a constructor whose path is not scoped
/// ([`path_is_scoped`]). That covers the ground types of
/// docs/CHECKER_REDESIGN.md F.3 that name no type of the unit being
/// compiled, and the same types with variables in them.
///
/// The design has a level update *return* on a ground type, deciding from a
/// flags byte kept on the node. Neither part survives on this
/// representation:
///
/// - The levels must still be written. A node's level decides whether
///   `instance` copies or shares it, and so which nodes a later unification
///   links, and through that the name an inferred type is printed with
///   (`tests/build_tests/super_errors/fixtures/alias_name_follows_unification.res`).
///   What a plain type saves is everything `update_level_pass` does besides
///   writing levels.
/// - The decision is made per node, from the node's descriptor, as the walk
///   reaches it. A flag stored on a node says nothing about what is behind a
///   link below it: a variable may have been bound since, and a structure
///   node may have been linked to another (a unification links before it
///   unifies the children; a failed or undone one restores the node). And a
///   flags byte costs more than it returns here: nodes are copied, not
///   shared, so each is lowered about once, and computing its flags is a
///   second walk.
///
/// Why this equals `update_level_pass(ctx, env, level, false, ty)` followed
/// by a commit:
///
/// - That pass fails or expands only at a `Tconstr` or a row name whose path
///   level ([`get_level_in_env`]) is above `level`. Every constructor
///   lowered here has an unscoped path, whose level is at most
///   `PREDEF_STAMP_BARRIER`, and `level` is above the barrier. For every
///   other shape lowered here that pass writes the level and visits the
///   children in the same order.
/// - Any other node above `level` (a row, an object, a universal variable,
///   a package, a scoped constructor, a node of a dependency) makes the walk
///   give up.
/// - Giving up restores the levels written so far, in reverse, so the
///   general update starts from the state it would have seen.
/// - That pass runs under a snapshot of its own, so each level it writes is
///   journaled for an enclosing snapshot whatever the node's age. The
///   levels are written the same way here
///   (`TypeContext::set_level_as_under_new_snapshot`).
fn lower_plain_levels(ctx: &TypeContext, env: &Env, level: i32, ty: TypeExprRef) -> bool {
    fn lower(
        ctx: &TypeContext,
        level: i32,
        ty: TypeExprRef,
        lowered: &mut smallvec::SmallVec<[(TypeExprRef, i32); 16]>,
    ) -> bool {
        let ty = ctx.repr(ty);
        let current = ctx.get_level(ty);
        if current <= level {
            return true;
        }
        // A dependency's node: its level is written to an overlay.
        if ty.is_store() {
            return false;
        }
        let desc = ctx.borrow_desc(ty);
        match &*desc {
            TypeDesc::Tvar(_) => {
                lowered.push((ty, current));
                ctx.set_level_as_under_new_snapshot(ty, level);
                true
            }
            TypeDesc::Tconstr { path, args, .. } => {
                if path_is_scoped(path) {
                    return false;
                }
                lowered.push((ty, current));
                ctx.set_level_as_under_new_snapshot(ty, level);
                ctx.type_list(args)
                    .iter()
                    .all(|arg| lower(ctx, level, arg, lowered))
            }
            TypeDesc::Ttuple(types) => {
                lowered.push((ty, current));
                ctx.set_level_as_under_new_snapshot(ty, level);
                ctx.type_list(types)
                    .iter()
                    .all(|ty| lower(ctx, level, ty, lowered))
            }
            TypeDesc::Tarrow { args, ret } => {
                lowered.push((ty, current));
                ctx.set_level_as_under_new_snapshot(ty, level);
                ctx.type_args(args)
                    .iter()
                    .all(|arg| lower(ctx, level, arg.typ, lowered))
                    && lower(ctx, level, *ret, lowered)
            }
            _ => false,
        }
    }

    if level <= super::predef::PREDEF_STAMP_BARRIER {
        return false;
    }
    // Debug builds run the general update's decisions on the side
    // (docs/CHECKER_REDESIGN.md C.2): where the fast path applies, they must
    // find nothing to expand and nothing that escapes.
    let general_is_plain = cfg!(debug_assertions)
        .then(|| level_update_is_plain(ctx, env, level, ty, &mut TypeExprRefSet::new()));
    let mut lowered = smallvec::SmallVec::new();
    if lower(ctx, level, ty, &mut lowered) {
        assert!(
            general_is_plain != Some(false),
            "plain level update skipped an expansion or an escaping constructor"
        );
        return true;
    }
    for (node, old) in lowered.into_iter().rev() {
        ctx.set_level_as_under_new_snapshot(node, old);
    }
    false
}

/// Whether `update_level_pass(ctx, env, level, false, ty)` would only write
/// levels: it meets no constructor and no row name bound above `level`.
/// Reads what that pass reads, writes nothing. For the debug cross-check of
/// [`lower_plain_levels`].
fn level_update_is_plain(
    ctx: &TypeContext,
    env: &Env,
    level: i32,
    ty: TypeExprRef,
    visited: &mut TypeExprRefSet,
) -> bool {
    let ty = ctx.repr(ty);
    if ctx.get_level(ty) <= level || !visited.insert(ty) {
        return true;
    }
    let scoped_path = match &*ctx.borrow_desc(ty) {
        TypeDesc::Tconstr { path, .. } => Some(*path),
        TypeDesc::Tvariant(row) => row_repr_ref(ctx, &ctx.row_desc(row))
            .row_name
            .as_ref()
            .map(|(path, _)| *path),
        _ => None,
    };
    if scoped_path.is_some_and(|path| level < get_level_in_env(ctx, env, &path)) {
        return false;
    }
    let mut children: smallvec::SmallVec<[TypeExprRef; 8]> = smallvec::SmallVec::new();
    iter_type_expr(ctx, ty, |child| children.push(child));
    children
        .into_iter()
        .all(|child| level_update_is_plain(ctx, env, level, child, visited))
}

/// OCaml `Env.gadt_instance_level env ty` (compiler/ml/env.ml:1314-1323)
/// of the representative of `ty`: the level of the innermost GADT instance
/// set of `env` holding it. One load and one branch when the unit has no
/// instance scope; otherwise [`TypeContext::gadt_instance_level`].
#[inline]
pub(crate) fn gadt_instance_level(ctx: &TypeContext, env: &Env, ty: TypeExprRef) -> Option<i32> {
    if !ctx.has_gadt_instances() {
        return None;
    }
    let scope = env.gadt_instance_scope();
    if scope.is_none() {
        return None;
    }
    ctx.gadt_instance_level(scope, ctx.repr(ty))
}

/// OCaml `newvar2 level`.
#[track_caller]
fn new_var_at_level(ctx: &TypeContext, level: i32) -> TypeExprRef {
    let var = ctx.new_var(None);
    ctx.set_level(var, level);
    var
}

/// OCaml `update_level env level expand` (ctype.ml:561-613). Returns the type
/// whose constructor would escape its scope.
fn update_level_pass(
    ctx: &TypeContext,
    env: &Env,
    level: i32,
    expand: bool,
    ty: TypeExprRef,
) -> Result<(), TypeExprRef> {
    let ty = ctx.repr(ty);
    let current = ctx.get_level(ty);

    if level < current {
        // OCaml ctype.ml:587-589: a GADT instance cannot be lowered below
        // the level of its set; the error is the same pair as an escaping
        // constructor's.
        if let Some(instance_level) = gadt_instance_level(ctx, env, ty)
            && level < instance_level
        {
            return Err(ty);
        }
        let desc = ctx.borrow_desc(ty);
        match &*desc {
            TypeDesc::Tconstr { path, args, .. } => {
                let has_args = !args.is_empty();
                // OCaml compiler/ml/ctype.ml:695 calls `get_level env p`
                // here, including its `Env.find_type` lookup.
                let path = *path;
                let path_level = get_level_in_env(ctx, env, &path);
                // OCaml compiler/ml/ctype.ml:742-768 only requires
                // `level < get_level env p` after the outer `ty.level > level`
                // check. Generic-level constructor nodes are still eligible
                // for abbreviation expansion during `moregeneral`.
                let should_try_expand = level < path_level;
                // OCaml compiler/ml/ctype.ml:568-578: try to replace the
                // constructor by its expansion; a constructor that cannot be
                // expanded would escape its scope.
                if should_try_expand {
                    if let Some(expanded) = try_expand_head(ctx, env, ty) {
                        let expanded = ctx.repr(expanded);
                        if expanded != ty && !deep_occur(ctx, ty, expanded) {
                            link_type(ctx, ty, expanded);
                            // Recursively update the expansion
                            return update_level_pass(ctx, env, level, expand, expanded);
                        }
                    }
                }
                // OCaml ctype.ml:574-578: a constructor that cannot be
                // expanded would escape its scope.
                if should_try_expand {
                    return Err(ty);
                }
                // ctype.ml:579-585: the second pass also expands parameterized
                // constructors.
                if expand && has_args {
                    if let Some(expanded) = try_expand_head(ctx, env, ty) {
                        let expanded = ctx.repr(expanded);
                        if expanded != ty && !deep_occur(ctx, ty, expanded) {
                            link_type(ctx, ty, expanded);
                            return update_level_pass(ctx, env, level, expand, expanded);
                        }
                    }
                }
                ctx.set_level(ty, level);
                return update_level_children(ctx, env, level, expand, ty);
            }
            TypeDesc::Tvariant(row) => {
                let name_path = row_repr_ref(ctx, &ctx.row_desc(row))
                    .row_name
                    .as_ref()
                    .map(|(path, _)| *path);
                // OCaml compiler/ml/ctype.ml:723-730 checks the polymorphic
                // variant `row_name` path with `get_level env p` before
                // lowering the row. That call reaches Env.find_type
                // (compiler/ml/ctype.ml:666-673), so persistent alias
                // signatures force at the same point as OCaml.
                if let Some(path) = name_path
                    && level < get_level_in_env(ctx, env, &path)
                {
                    let mut row = match &*ctx.borrow_desc(ty) {
                        TypeDesc::Tvariant(row) => row_repr(ctx, &ctx.row_desc(row)),
                        _ => unreachable!("update_level: variant descriptor changed"),
                    };
                    row.row_name = None;
                    ctx.set_desc(ty, TypeDesc::Tvariant(ctx.new_row_desc(row)));
                }
                ctx.set_level(ty, level);
                return update_level_children(ctx, env, level, expand, ty);
            }
            _ => {
                ctx.set_level(ty, level);
                return update_level_children(ctx, env, level, expand, ty);
            }
        }
    }
    Ok(())
}

/// `iter_type_expr (update_level env level expand) ty`.
fn update_level_children(
    ctx: &TypeContext,
    env: &Env,
    level: i32,
    expand: bool,
    ty: TypeExprRef,
) -> Result<(), TypeExprRef> {
    let mut children: smallvec::SmallVec<[TypeExprRef; 8]> = smallvec::SmallVec::new();
    iter_type_expr(ctx, ty, |child| children.push(child));
    for child in children {
        update_level_pass(ctx, env, level, expand, child)?;
    }
    Ok(())
}

// ============================================================================
// Predef Type Names
// ============================================================================

/// Check if a type name is a predef (builtin) type.
/// Predef types may appear under different paths (e.g., `ref` vs `Pervasives.ref`)
/// but should be treated as the same type during unification.
fn is_predef_type_name(name: &str) -> bool {
    matches!(
        name,
        "int"
            | "char"
            | "float"
            | "bool"
            | "unit"
            | "exn"
            | "array"
            | "list"
            | "option"
            | "nativeint"
            | "int32"
            | "int64"
            | "lazy_t"
            | "bytes"
            | "string"
            | "ref"
            | "result"
            | "dict"
            | "promise"
            | "unknown"
            | "bigint"
            | "symbol"
            | "regexp"
    )
}

// ============================================================================
// Type Alias Expansion
// ============================================================================

/// Find `<module_name>.cmi` (or its uncapitalized spelling) in the load paths.
fn find_cmi_file(load_paths: &[std::path::PathBuf], module_name: &str) -> Option<String> {
    let cmi_filename = format!("{}.cmi", module_name);
    for dir in load_paths {
        let exact = dir.join(&cmi_filename);
        if exact.exists() {
            return Some(exact.to_string_lossy().into_owned());
        }
        if let Some(first_char) = cmi_filename.chars().next() {
            if first_char.is_ascii_uppercase() {
                let uncap = format!("{}{}", first_char.to_ascii_lowercase(), &cmi_filename[1..]);
                let uncap_path = dir.join(&uncap);
                if uncap_path.exists() {
                    return Some(uncap_path.to_string_lossy().into_owned());
                }
            }
        }
    }
    None
}

pub(crate) fn resolve_module_signature_through_cmi_shared(
    ctx: &TypeContext,
    load_paths: &[std::path::PathBuf],
    module_path: &Path,
    visiting: &mut HashSet<Path>,
) -> Option<Arc<super::decl::Signature>> {
    use crate::cmi::{cmi_format, sig_reader::SigReadContext};
    use crate::types::decl::{ModuleType, SignatureItem};

    if ctx.persistent_env_is_in_process() {
        return resolve_module_signature_through_persistent_env_shared(ctx, module_path, visiting);
    }

    let cache_key = module_path.name();
    if let Some((cached_path, cached_sig)) = ctx.find_resolved_module_sig(&cache_key, None) {
        if cached_path.same(module_path) {
            return Some(cached_sig);
        }
    }

    // Keep visited module paths for the full resolution walk. Removing entries
    // re-opens alias cycles (`A -> B -> A`) and can recurse until stack overflow.
    if !visiting.insert(*module_path) {
        return None;
    }

    let result = match module_path.view() {
        PathView::Pident(id) => {
            // Match OCaml Env.find_module path semantics: only persistent
            // identifiers can fall back to loading a .cmi by name.
            if !id.is_persistent() {
                return None;
            }
            let full_path = find_cmi_file(load_paths, id.name())?;
            let cmi = cmi_format::read_cmi(&full_path).ok()?;
            let mut sig_ctx = SigReadContext::new(ctx);
            let mut sig = sig_ctx.read_signature(&cmi.cmi_sign);
            // As `PersistentEnv::load_module` does.
            crate::cmi::persistent_env::qualify_loaded_signature(&mut sig, module_path, ctx);
            Some(Arc::new(sig))
        }
        PathView::Pdot(parent, module_name, _) => {
            let parent_sig =
                resolve_module_signature_through_cmi_shared(ctx, load_paths, parent, visiting)?;
            let mut resolved = None;
            for item in parent_sig.iter() {
                if let SignatureItem::SigModule(id, md, _) = item {
                    if id.name() == module_name {
                        resolved = match &md.md_type {
                            ModuleType::MtySignature(sig) => {
                                // Mirror OCaml Subst behavior when descending into
                                // submodules: keep parent substitutions visible.
                                crate::cmi::persistent_env::substitute_type_paths_in_child_sig(
                                    sig,
                                    parent_sig.as_ref(),
                                    parent,
                                    ctx,
                                );
                                Some(sig.clone())
                            }
                            ModuleType::MtyAlias(..) | ModuleType::MtyIdent(_) => {
                                let alias_path = md.md_type.ident_or_alias_path().unwrap();
                                resolve_module_signature_through_cmi_shared(
                                    ctx, load_paths, alias_path, visiting,
                                )
                            }
                            _ => None,
                        };
                        break;
                    }
                }
            }
            resolved
        }
        PathView::Papply(_, _) => None,
    };

    if let Some(sig) = result.as_ref() {
        ctx.register_resolved_module_sig(&cache_key, None, *module_path, sig.clone());
    }

    result
}

fn resolve_module_signature_through_persistent_env_shared(
    ctx: &TypeContext,
    module_path: &Path,
    visiting: &mut HashSet<Path>,
) -> Option<Arc<super::decl::Signature>> {
    use crate::types::decl::{ModuleType, SignatureItem};

    let cache_key = module_path.name();
    if let Some((cached_path, cached_sig)) = ctx.find_resolved_module_sig(&cache_key, None) {
        if cached_path.same(module_path) {
            return Some(cached_sig);
        }
    }

    if !visiting.insert(*module_path) {
        return None;
    }

    let result = match module_path.view() {
        PathView::Pident(id) => {
            if !id.is_persistent() {
                return None;
            }

            // OCaml compiler/ml/env.ml:865-873 resolves persistent module
            // identifiers through find_pers_struct and then forces ps_sig.
            // In --in-process, PersistentEnv is the equivalent source of truth:
            // it can read already-published registry entries or source fallbacks,
            // but it must not fall through to disk .cmi files.
            let mut pers_env = ctx.persistent_env_clone()?;
            let ps = pers_env.find_pers_struct(id.name(), ctx)?;
            ctx.set_persistent_env(pers_env);
            Some(ps.ps_sig.clone())
        }
        PathView::Pdot(parent, module_name, _) => {
            let parent_sig =
                resolve_module_signature_through_persistent_env_shared(ctx, parent, visiting)?;
            let mut resolved = None;
            for item in parent_sig.iter() {
                if let SignatureItem::SigModule(id, md, _) = item {
                    if id.name() == module_name {
                        resolved = match &md.md_type {
                            ModuleType::MtySignature(sig) => Some(sig.clone()),
                            ModuleType::MtyAlias(..) | ModuleType::MtyIdent(_) => {
                                let alias_path = md.md_type.ident_or_alias_path().unwrap();
                                resolve_module_signature_through_persistent_env_shared(
                                    ctx, alias_path, visiting,
                                )
                            }
                            _ => None,
                        };
                        break;
                    }
                }
            }
            resolved
        }
        PathView::Papply(_, _) => None,
    };

    if let Some(sig) = result.as_ref() {
        ctx.register_resolved_module_sig(&cache_key, None, *module_path, sig.clone());
    }

    result
}

fn normalize_module_path_through_components(
    ctx: &TypeContext,
    load_paths: &[std::path::PathBuf],
    module_path: &Path,
    visiting: &mut HashSet<Path>,
) -> Option<Path> {
    use crate::types::decl::{ModuleType, SignatureItem};

    if !visiting.insert(*module_path) {
        return Some(*module_path);
    }

    let normalized_path = match module_path.view() {
        PathView::Pdot(parent, name, pos) => {
            let parent =
                normalize_module_path_through_components(ctx, load_paths, parent, visiting)
                    .unwrap_or(*parent);
            // env.ml:868-870 rebuilds the dot but keeps its suffix string.
            let _ = (name, pos);
            ctx.copy_dotted_with_prefix(module_path, std::sync::Arc::new(parent))
        }
        PathView::Papply(functor, arg) => {
            let functor =
                normalize_module_path_through_components(ctx, load_paths, functor, visiting)
                    .unwrap_or(*functor);
            let arg = normalize_module_path_through_components(ctx, load_paths, arg, visiting)
                .unwrap_or(*arg);
            Path::papply(functor, arg)
        }
        PathView::Pident(_) => *module_path,
    };

    let alias_target = match normalized_path.view() {
        PathView::Pdot(parent, module_name, _) => {
            let mut lookup_visiting = HashSet::new();
            let parent_sig = resolve_module_signature_through_cmi_shared(
                ctx,
                load_paths,
                parent,
                &mut lookup_visiting,
            )?;
            parent_sig.iter().find_map(|item| match item {
                SignatureItem::SigModule(id, md, _) if id.name() == module_name => {
                    match &md.md_type {
                        ModuleType::MtyAlias(_, alias_path) => Some(alias_path.clone()),
                        _ => None,
                    }
                }
                _ => None,
            })
        }
        _ => None,
    };

    if let Some(alias_path) = alias_target {
        // OCaml `normalize_path` rewrites module aliases before component
        // lookup (compiler/ml/env.ml:903-913). Use the normalized module path
        // only as declaration metadata; the caller still caches the lookup
        // under the original access path.
        normalize_module_path_through_components(ctx, load_paths, &alias_path, visiting)
            .or(Some(*alias_path))
    } else {
        Some(normalized_path)
    }
}

/// Resolve a type declaration by walking through module signatures.
///
/// For a path like `Pdot(Pdot(Pident(Js), "Promise"), "t")`:
/// 1. Load the root module's CMI (`Js.cmi`)
/// 2. Find the sub-module `Promise` in its signature
/// 3. If it's an alias, load the aliased module
/// 4. Find type `t` in the resolved module's signature
///
/// Returns the type declaration.
pub(crate) fn resolve_type_item_through_modules(
    ctx: &TypeContext,
    path: &Path,
) -> Option<(crate::ident::Ident, super::decl::TypeDeclaration)> {
    use crate::types::decl::SignatureItem;

    let (module_path, type_name) = match path.view() {
        PathView::Pdot(parent, name, _) => (parent, name.as_str()),
        _ => return None,
    };
    let counters_enabled = ctx.compiler_counters_enabled();

    let load_paths = ctx.load_paths();
    if load_paths.is_empty() && !ctx.persistent_env_is_in_process() {
        return None;
    }

    let mut visiting = HashSet::new();
    // OCaml compiler/ml/env.ml:800-823 resolves dotted type paths through
    // persistent module components; compiler/ml/ctype.ml:1395-1439 then uses
    // those declarations for abbreviation expansion. In --in-process, the
    // persistent registry is the component source instead of disk `.cmi` files.
    let current_sig =
        resolve_module_signature_through_cmi_shared(ctx, &load_paths, module_path, &mut visiting)?;
    let type_module_path = normalize_module_path_through_components(
        ctx,
        &load_paths,
        module_path,
        &mut HashSet::new(),
    )
    .unwrap_or(*module_path);

    let type_module_path = std::sync::Arc::new(type_module_path);

    let mut result = None;
    let mut scanned_items = 0usize;
    let mut type_items = 0usize;
    for item in current_sig.iter() {
        if counters_enabled {
            scanned_items += 1;
        }
        if let SignatureItem::SigType(id, decl, _) = item {
            if counters_enabled {
                type_items += 1;
            }
            if id.name() == type_name {
                let qualified_decl =
                    qualify_type_decl_for_module_access_path(ctx, &type_module_path, id, decl);
                result = Some((*id, qualified_decl));
            }
        }
    }
    if counters_enabled {
        crate::perf_counters::record_type_item_resolve_scan(
            ctx,
            scanned_items,
            type_items,
            result.is_some(),
        );
    }
    result
}

/// The declaration of a dotted type path, found by walking the module
/// components its prefix names.
pub fn resolve_type_through_modules(
    ctx: &TypeContext,
    path: &Path,
) -> Option<super::decl::TypeDeclaration> {
    resolve_type_item_through_modules(ctx, path).map(|(_, decl)| decl)
}

fn resolve_module_type_through_env_path(
    ctx: &TypeContext,
    env: &super::env::Env,
    path: &Path,
    visiting: &mut HashSet<Path>,
) -> Option<super::decl::ModuleType> {
    // Keep visited paths for the entire alias-resolution chain; this mirrors
    // OCaml's cycle-safe alias scraping and prevents re-entering `Mty_ident`
    // loops through `resolve_signature_through_env_module_type`.
    if !visiting.insert(*path) {
        return None;
    }

    match path.view() {
        PathView::Pident(id) => {
            let name = id.name();
            if id.is_persistent() {
                // OCaml env.ml:865-875 checks the local module table first,
                // then loads persistent Pident signatures with find_pers_struct.
                // The component resolver below is intentionally stricter for
                // flattened namespace heads, so keep the direct persistent path.
                let mut direct_persistent_env = ctx.persistent_env_clone();
                if let Some(sig) = direct_persistent_env
                    .as_mut()
                    .and_then(|pers| pers.find_pers_struct(name, ctx))
                    .map(|ps| ps.ps_sig.clone())
                {
                    Some(super::decl::ModuleType::MtySignature(sig))
                } else {
                    let mut persistent_env = in_process_module_resolution_env(ctx);
                    crate::types::typecore::resolve_module_signature_for_path(
                        path,
                        env,
                        &mut persistent_env,
                        ctx,
                    )
                    .map(|(_, sig)| super::decl::ModuleType::MtySignature(std::sync::Arc::new(sig)))
                    .or_else(|| {
                        let load_paths = ctx.load_paths();
                        if load_paths.is_empty() {
                            None
                        } else {
                            // Mirror OCaml Env.find_module: if not found in local env,
                            // consult .cmi signatures. Prefer the env_lazy-backed path
                            // above so persistent module lookups share the same
                            // qualified-view source of truth as other hot callers.
                            let mut cmi_visiting = HashSet::new();
                            resolve_module_signature_through_cmi_shared(
                                ctx,
                                &load_paths,
                                path,
                                &mut cmi_visiting,
                            )
                            .map(super::decl::ModuleType::MtySignature)
                        }
                    })
                }
            } else if let Ok(md) = env.lookup_module(path) {
                Some(md.md_type.clone())
            } else if let Ok(md) = env.find_module(name) {
                Some(md.md_type.clone())
            } else if let Ok(mtd) = env.find_modtype(name) {
                mtd.mtd_type.clone()
            } else {
                None
            }
        }
        PathView::Pdot(parent, name, _) => {
            let mut persistent_env = in_process_module_resolution_env(ctx);
            let parent_is_opened_component = env.path_starts_with_opened_component(parent);
            if parent_is_opened_component {
                let selected_child_path = Path::pdot(*parent, name.to_string());
                if let Some((_, sig)) = crate::types::typecore::resolve_module_signature_for_path(
                    &selected_child_path,
                    env,
                    &mut persistent_env,
                    ctx,
                ) {
                    // OCaml compiler/ml/env.ml:1094-1100 value lookup uses
                    // `lookup_module_descr`, which descends through
                    // env.ml:781-793's `comp_components`; that does not force
                    // env.ml:1568's child `comp_modules` thunk. For any path
                    // whose first dotted component came from an open, reuse
                    // the selected component signature and leave the
                    // module-declaration force to env.ml:865-882-equivalent
                    // callers that actually ask for `find_module`.
                    return Some(super::decl::ModuleType::MtySignature(std::sync::Arc::new(
                        sig,
                    )));
                }
            }
            let mut persistent_env = in_process_module_resolution_env(ctx);
            let parent_alias_target = crate::types::typecore::module_alias_target_for_path(
                parent,
                env,
                &mut persistent_env,
                ctx,
            );
            if let Some((_, access_path, md)) =
                crate::types::typecore::lookup_module_in_resolved_path(
                    parent,
                    name,
                    env,
                    &mut persistent_env,
                    ctx,
                )
            {
                match &md.md_type {
                    super::decl::ModuleType::MtySignature(_) => {
                        let parent_is_opened_component =
                            env.path_starts_with_opened_component(parent);
                        let preferred_child_path = (!parent_is_opened_component)
                            .then_some(parent_alias_target.as_ref())
                            .flatten()
                            .map(|target_parent_path| {
                                Path::pdot(*target_parent_path, name.to_string())
                            });
                        // OCaml compiler/ml/env.ml:1094-1100 resolves value
                        // prefixes through `lookup_module_descr`; for dotted
                        // opened components that path reads env.ml:781-793's
                        // selected `comp_components` table. Do not
                        // immediately rebuild the flattened alias target after
                        // selecting an opened component path; OCaml only
                        // forces the selected component module declaration at
                        // env.ml:865-882 when normalization explicitly asks
                        // for it.
                        crate::types::typecore::resolve_module_signature_for_path(
                            preferred_child_path.as_ref().unwrap_or(&access_path),
                            env,
                            &mut persistent_env,
                            ctx,
                        )
                        .or_else(|| {
                            preferred_child_path.as_ref().and_then(|_| {
                                crate::types::typecore::resolve_module_signature_for_path(
                                    &access_path,
                                    env,
                                    &mut persistent_env,
                                    ctx,
                                )
                            })
                        })
                        .map(|(_, sig)| {
                            super::decl::ModuleType::MtySignature(std::sync::Arc::new(sig))
                        })
                    }
                    other => {
                        let child_mty = other.clone();
                        if let Some(target_parent_path) = parent_alias_target.as_ref() {
                            let child_target_path =
                                Path::pdot(*target_parent_path, name.to_string());
                            Some(strengthen_module_type_for_module_access_path(
                                ctx,
                                env,
                                true,
                                &child_target_path,
                                &child_mty,
                            ))
                        } else {
                            Some(child_mty)
                        }
                    }
                }
            } else if let Some((_, mtd)) = crate::types::typecore::lookup_modtype_in_resolved_path(
                parent,
                name,
                env,
                &mut persistent_env,
                ctx,
            ) {
                mtd.mtd_type.clone()
            } else {
                None
            }
        }
        PathView::Papply(_, _) => None,
    }
}

/// The module type a module path denotes in `env`, following aliases.
pub fn resolve_module_type_through_env(
    ctx: &TypeContext,
    env: &super::env::Env,
    path: &Path,
) -> Option<super::decl::ModuleType> {
    let mut visiting = HashSet::new();
    resolve_module_type_through_env_path(ctx, env, path, &mut visiting)
}

fn resolve_signature_through_env_module_type(
    ctx: &TypeContext,
    env: &super::env::Env,
    mty: &super::decl::ModuleType,
    visiting: &mut HashSet<Path>,
) -> Option<super::decl::Signature> {
    use super::decl::ModuleType;

    match mty {
        // The env_lazy-backed signature view is already the qualified source of
        // truth for this access path. Reusing it preserves the same sharing
        // shape OCaml keeps in components_of_module_maker.
        ModuleType::MtySignature(sig) => Some((**sig).clone()),
        ModuleType::MtyAlias(..) | ModuleType::MtyIdent(_) => {
            let path = mty.ident_or_alias_path().unwrap();
            let mut no_persistent_env = None;
            if let Some((_, sig)) = crate::types::typecore::resolve_module_signature_for_path(
                path,
                env,
                &mut no_persistent_env,
                ctx,
            ) {
                return Some(sig);
            }
            let resolved = resolve_module_type_through_env_path(ctx, env, path, visiting)?;
            resolve_signature_through_env_module_type(ctx, env, &resolved, visiting)
        }
        _ => None,
    }
}

fn strengthen_type_decl_for_module_access_path(
    ctx: &TypeContext,
    module_access_path: &Arc<Path>,
    id: &crate::ident::Ident,
    decl: &super::decl::TypeDeclaration,
) -> super::decl::TypeDeclaration {
    // Match OCaml compiler/ml/mtype.ml:55-70 `strengthen_sig`:
    // - Keep explicit manifests for public types
    // - Keep explicit manifests for private record/variant types
    // - Otherwise add `type t = <module_access_path>.t`
    let keep_manifest = matches!(
        (&decl.type_manifest, decl.type_private, &decl.type_kind),
        (Some(_), PrivateFlag::Public, _)
            | (
                Some(_),
                PrivateFlag::Private,
                crate::types::TypeKind::TypeRecord(..) | crate::types::TypeKind::TypeVariant(..),
            )
    );
    // `Pdot (p, Ident.name id, nopos)` around the one `p` of the signature.
    let qualified_type_path =
        ctx.dotted_from_ident(module_access_path.clone(), *id, crate::types::path::NOPOS);

    if keep_manifest {
        let mut strengthened = decl.clone();
        strengthened.type_path = Some(qualified_type_path);
        return strengthened;
    }

    let mut strengthened = decl.clone();
    let manifest = ctx.new_generic_constr(qualified_type_path, decl.type_params.clone());
    strengthened.type_manifest = Some(manifest);
    strengthened.type_path = Some(qualified_type_path);
    if matches!(decl.type_kind, crate::types::TypeKind::TypeAbstract) {
        strengthened.type_private = PrivateFlag::Public;
    }
    strengthened
}

fn qualify_type_decl_for_module_access_path(
    ctx: &TypeContext,
    module_access_path: &std::sync::Arc<Path>,
    id: &crate::ident::Ident,
    decl: &super::decl::TypeDeclaration,
) -> super::decl::TypeDeclaration {
    let qualified_type_path =
        ctx.dotted_from_ident(module_access_path.clone(), *id, crate::types::path::NOPOS);

    // OCaml `Env.find_type` resolves dotted paths through module components
    // (compiler/ml/env.ml:800-823), and component construction substitutes
    // signature type declarations under that component path
    // (compiler/ml/env.ml:1530-1544). Rust keeps the selected path as
    // out-of-band metadata on TypeDeclaration, so rewrite imported flattened
    // cmi paths to the component lookup path without allocating a strengthened
    // self-manifest at this point.
    let mut qualified = decl.clone();
    qualified.type_path = Some(qualified_type_path);
    qualified
}

fn strengthen_module_type_for_module_access_path(
    ctx: &TypeContext,
    env: &super::env::Env,
    aliasable: bool,
    module_access_path: &Path,
    mty: &super::decl::ModuleType,
) -> super::decl::ModuleType {
    use super::decl::ModuleType;

    /// OCaml `Mtype.scrape` (compiler/ml/mtype.ml:21-25): follow `Mty_ident`
    /// through `Env.find_modtype_expansion`. A dotted path is expanded
    /// through its parent module's components, which carry that module's
    /// prefix (`R.T = Y.T` declared inside `R` expands to `R.Y.T`, not to the
    /// `Y.T` written in `R`'s own signature). Cost: one module type lookup
    /// per abbreviation followed; nothing for a module type that is not a
    /// path.
    fn scrape_modtype_ident_for_strengthen(
        ctx: &TypeContext,
        env: &super::env::Env,
        mty: &super::decl::ModuleType,
        visiting: &mut HashSet<Path>,
    ) -> super::decl::ModuleType {
        match mty {
            super::decl::ModuleType::MtyIdent(path) => {
                if !visiting.insert(*path) {
                    return mty.clone();
                }
                let mut persistent_env = in_process_module_resolution_env(ctx);
                let expanded = crate::types::typemod::find_modtype_expansion(
                    path,
                    env,
                    &mut persistent_env,
                    ctx,
                )
                .map(|expanded| scrape_modtype_ident_for_strengthen(ctx, env, &expanded, visiting));
                visiting.remove(path);
                expanded.unwrap_or_else(|| mty.clone())
            }
            _ => mty.clone(),
        }
    }

    let mut visiting = HashSet::new();
    let scraped = scrape_modtype_ident_for_strengthen(ctx, env, mty, &mut visiting);

    match &scraped {
        ModuleType::MtySignature(sig) => ModuleType::MtySignature(std::sync::Arc::new(
            strengthen_signature_for_module_access_path(
                ctx,
                env,
                aliasable,
                module_access_path,
                sig,
                0,
            ),
        )),
        ModuleType::MtyAlias(..) | ModuleType::MtyIdent(..) => scraped,
        ModuleType::MtyFunctor {
            param,
            param_type,
            result,
        } if param.name() != "*" => ModuleType::MtyFunctor {
            param: *param,
            param_type: param_type.clone(),
            result: Box::new(strengthen_module_type_for_module_access_path(
                ctx,
                env,
                false,
                &Path::papply(*module_access_path, Path::pident(*param)),
                result,
            )),
        },
        ModuleType::MtyFunctor { .. } => mty.clone(),
    }
}

/// OCaml `Mtype.strengthen ~aliasable:true`: make the abstract types of
/// `mty` equal to their counterparts under `module_access_path`.
pub fn strengthen_module_type_for_inclusion_path(
    ctx: &TypeContext,
    env: &super::env::Env,
    module_access_path: &Path,
    mty: &super::decl::ModuleType,
) -> super::decl::ModuleType {
    strengthen_module_type_for_module_access_path(ctx, env, true, module_access_path, mty)
}

/// OCaml `Mtype.strengthen ~aliasable:false`: like
/// [`strengthen_module_type_for_inclusion_path`], but submodules are not
/// turned into aliases.
pub fn strengthen_module_type_for_non_aliasable_path(
    ctx: &TypeContext,
    env: &super::env::Env,
    module_access_path: &Path,
    mty: &super::decl::ModuleType,
) -> super::decl::ModuleType {
    strengthen_module_type_for_module_access_path(ctx, env, false, module_access_path, mty)
}

fn strengthen_module_decl_for_module_access_path(
    ctx: &TypeContext,
    env: &super::env::Env,
    aliasable: bool,
    module_access_path: &Path,
    md: &super::decl::ModuleDeclaration,
) -> super::decl::ModuleDeclaration {
    use super::decl::{AliasPresence, ModuleType};

    let mut strengthened = md.clone();
    strengthened.md_type = match &md.md_type {
        ModuleType::MtyAlias(..) => md.md_type.clone(),
        _ if aliasable => ModuleType::MtyAlias(
            AliasPresence::MtaPresent,
            std::sync::Arc::new(*module_access_path),
        ),
        _ => strengthen_module_type_for_module_access_path(
            ctx,
            env,
            aliasable,
            module_access_path,
            &md.md_type,
        ),
    };
    strengthened
}

fn strengthen_signature_for_module_access_path(
    ctx: &TypeContext,
    env: &super::env::Env,
    aliasable: bool,
    module_access_path: &Path,
    sig: &[super::decl::SignatureItem],
    mut pos: i32,
) -> super::decl::Signature {
    use super::decl::{SignatureItem, ValueKind};

    // mtype.ml:40-91: every item is strengthened with the same `p`.
    let module_access_path = &Arc::new(*module_access_path);
    let mut strengthened = Vec::with_capacity(sig.len());
    let mut env = env.clone();
    let mut index = 0;
    while index < sig.len() {
        let item = &sig[index];
        if let SignatureItem::SigType(id, decl, _) = item
            && matches!(decl.type_kind, crate::types::TypeKind::TypeAbstract)
            && let Some(SignatureItem::SigType(next_id, next_decl, _)) = sig.get(index + 1)
            && next_decl.type_private == PrivateFlag::Private
            && id.name().strip_suffix("#row") == Some(next_id.name())
        {
            index += 1;
            continue;
        }
        let new_item = match item {
            SignatureItem::SigValue(id, desc) => {
                if !matches!(desc.val_kind, ValueKind::ValPrim(_)) {
                    pos += 1;
                }
                SignatureItem::SigValue(*id, desc.clone())
            }
            SignatureItem::SigType(id, decl, rec_status) => SignatureItem::SigType(
                *id,
                std::sync::Arc::new(strengthen_type_decl_for_module_access_path(
                    ctx,
                    module_access_path,
                    id,
                    decl,
                )),
                *rec_status,
            ),
            SignatureItem::SigTypext(id, ext, ext_status) => {
                pos += 1;
                SignatureItem::SigTypext(*id, ext.clone(), *ext_status)
            }
            SignatureItem::SigModule(id, md, rec_status) => {
                let child_path = ctx.dotted_from_ident(module_access_path.clone(), *id, pos);
                pos += 1;
                let strengthened_md = strengthen_module_decl_for_module_access_path(
                    ctx,
                    &env,
                    aliasable,
                    &child_path,
                    md,
                );
                let new_item = SignatureItem::SigModule(*id, strengthened_md, *rec_status);
                env.add_module(*id, md.clone());
                new_item
            }
            SignatureItem::SigModtype(id, mtd) => {
                let mut strengthened_mtd = mtd.clone();
                if mtd.mtd_type.is_none() {
                    let modtype_path = ctx.dotted_from_ident(
                        module_access_path.clone(),
                        *id,
                        crate::types::path::NOPOS,
                    );
                    strengthened_mtd.mtd_type =
                        Some(super::decl::ModuleType::MtyIdent(modtype_path));
                }
                let new_item = SignatureItem::SigModtype(*id, strengthened_mtd);
                env.add_modtype(*id, mtd.clone());
                new_item
            }
            SignatureItem::SigClass => SignatureItem::SigClass,
            SignatureItem::SigClassType => SignatureItem::SigClassType,
        };
        strengthened.push(new_item);
        index += 1;
    }
    strengthened
}

/// Resolve a type through local environment modules.
/// For paths like Pdot(Pident(Ord), "t"), look up module Ord in env,
/// follow aliases (MtyAlias/MtyIdent), and then find type t in its signature.
fn lookup_component_module_sig_type(
    ctx: &TypeContext,
    env: &super::env::Env,
    module_path: &Path,
    type_name: &str,
) -> Option<(crate::ident::Ident, Arc<super::decl::TypeDeclaration>)> {
    use super::decl::SignatureItem;

    if matches!(
        module_path.view(),
        PathView::Pdot(..) | PathView::Papply(..)
    ) {
        let mut persistent_env = in_process_module_resolution_env(ctx);
        // OCaml compiler/ml/env.ml:781-793 resolves dotted module descriptors
        // through `comp_components`, and env.ml:800-813 then reads `comp_types`.
        // That path may reach persistent `ps_comps` at env.ml:786-788, but it
        // still does not force env.ml:865-882's `comp_modules` declaration
        // thunk. Use the in-process persistent env so dotted persistent paths
        // such as `Layout__Types.Name.t` can be found through component tables
        // instead of falling back to module-declaration lookup.
        return crate::types::typecore::with_resolved_module_components_for_path_with_cache_mode(
            module_path,
            env,
            &mut persistent_env,
            ctx,
            crate::types::typecore::ComponentLookupApi::FindType,
            |components| {
                components
                    .lookup_type(type_name, ctx)
                    .map(|(id, decl)| (*id, decl.clone()))
            },
        )
        .flatten();
    }

    let raw_sig = match module_path.view() {
        PathView::Pident(id) => {
            // OCaml compiler/ml/env.ml:781-788 path lookup uses exact
            // `IdTbl.find_same` for persistent `Pident`s; only source
            // Longident lookup uses name fallback before persistent lookup
            // (compiler/ml/env.ml:1000-1007).
            let module_decl = if id.is_persistent() {
                env.lookup_module_ident_exact(id).ok()
            } else {
                env.find_module_same(id)
                    .or_else(|_| env.find_module(id.name_atom()))
                    .ok()
            };
            module_decl.and_then(|md| match &md.md_type {
                super::decl::ModuleType::MtySignature(sig) => Some(sig.clone()),
                _ => None,
            })
        }
        PathView::Pdot(..) | PathView::Papply(..) => None,
    }?;
    raw_sig.iter().find_map(|item| match item {
        SignatureItem::SigType(id, decl, _) if id.name() == type_name => Some((*id, decl.clone())),
        _ => None,
    })
}

/// The declaration of a type of `module_path` as the module's signature has it,
/// not strengthened, and with the module's other types at the module's path, as
/// a component has them (`prefix_idents`, compiler/ml/env.ml:1530-1542): a
/// parameter `constraint 'a = k` is `M.k` for `M.t`, or no use of `M.t` fits it.
///
/// Cost: two passes over the signature and one copy of the declaration; the
/// caller keeps the answer for the scope.
fn lookup_raw_module_sig_type(
    ctx: &TypeContext,
    env: &super::env::Env,
    module_path: &Path,
    type_name: &str,
) -> Option<(crate::ident::Ident, Arc<super::decl::TypeDeclaration>)> {
    use super::decl::SignatureItem;

    if let Some((id, decl)) = lookup_component_module_sig_type(ctx, env, module_path, type_name) {
        let queried_type_path = Path::pdot(*module_path, type_name.to_string());
        let is_self_manifest = decl.type_manifest.is_some_and(|manifest| {
            matches!(
                &*ctx.get_desc(ctx.repr(manifest)),
                TypeDesc::Tconstr { path, .. } if path.same(&queried_type_path)
            )
        });
        // The components of a dotted path are at the path already.
        let is_local_signature =
            matches!(module_path.view(), PathView::Pident(id) if !id.is_persistent());
        if !is_self_manifest && !is_local_signature {
            return Some((id, decl));
        }
    }

    if let PathView::Pident(id) = module_path.view()
        && id.is_persistent()
    {
        // OCaml compiler/ml/env.ml:800-813 `find_type_full` reaches persistent
        // roots through env.ml:781-788 `find_module_descr`, then reads the
        // already-built `comp_types` table. It does not force env.ml:865-882
        // `find_module` just to check whether a raw persistent parent has a
        // direct type item. Mirror that by scanning the raw signature and
        // returning `None` when the type is absent.
        return ctx
            .with_raw_module_sig(id.name(), |raw_sig| {
                raw_sig.iter().find_map(|item| match item {
                    SignatureItem::SigType(raw_id, raw_decl, _) if raw_id.name() == type_name => {
                        Some((*raw_id, raw_decl.clone()))
                    }
                    _ => None,
                })
            })
            .flatten();
    }

    let mut visiting = HashSet::new();
    let raw_sig = resolve_module_type_through_env_path(ctx, env, module_path, &mut visiting)
        .and_then(|resolved| {
            resolve_signature_through_env_module_type(ctx, env, &resolved, &mut visiting)
        })?;
    let (id, decl) = raw_sig.iter().find_map(|item| match item {
        SignatureItem::SigType(id, decl, _) if id.name() == type_name => Some((*id, decl)),
        _ => None,
    })?;
    let prefix = crate::cmi::persistent_env::ComponentSubst::of_identifiers(
        &raw_sig,
        module_path,
        ctx,
    );
    Some((id, prefix.type_declaration(id, decl, ctx)))
}

/// Resolve a dotted type path to its declaration, memoized per module scope.
///
/// OCaml `Env.find_type` (compiler/ml/env.ml:800-813) reads the declaration
/// from the module's lazily built component table
/// (compiler/ml/env.ml:1516-1552), so repeated lookups of one path under the
/// same module-level bindings return the same declaration. The result only
/// depends on those bindings (`Env::scope_id`), so later lookups reuse the
/// first result instead of re-walking the component tables.
fn resolve_type_item_through_env<'a>(
    ctx: &'a TypeContext,
    env: &super::env::Env,
    path: &Path,
    strengthen_alias_types: bool,
) -> Option<(crate::ident::Ident, super::decl::TypeDeclarationRef<'a>)> {
    let scope_id = env.scope_id();
    if let Some((id, decl)) = ctx.find_resolved_type_item(scope_id, path, strengthen_alias_types) {
        return Some((id, super::decl::TypeDeclarationRef::Shared(decl)));
    }
    let (id, decl) =
        resolve_type_item_through_env_uncached(ctx, env, path, strengthen_alias_types)?;
    let decl = match decl {
        super::decl::TypeDeclarationRef::Borrowed(decl) => Arc::new(decl.clone()),
        super::decl::TypeDeclarationRef::Shared(decl) => decl,
        super::decl::TypeDeclarationRef::Owned(decl) => Arc::new(*decl),
    };
    ctx.register_resolved_type_item(scope_id, path, strengthen_alias_types, id, decl.clone());
    Some((id, super::decl::TypeDeclarationRef::Shared(decl)))
}

fn resolve_type_item_through_env_uncached<'a>(
    ctx: &'a TypeContext,
    env: &super::env::Env,
    path: &Path,
    strengthen_alias_types: bool,
) -> Option<(crate::ident::Ident, super::decl::TypeDeclarationRef<'a>)> {
    let (module_path, type_name) = match path.view() {
        PathView::Pdot(parent, name, _) => (parent, name.as_str()),
        _ => return None,
    };

    let mut persistent_env = in_process_module_resolution_env(ctx);
    if let Some((qualified_module_path, id, decl)) =
        crate::types::typecore::lookup_type_in_resolved_path(
            module_path,
            type_name,
            env,
            &mut persistent_env,
            ctx,
        )
    {
        // `lookup_type_in_resolved_path` already reads from the cached
        // env_lazy-qualified module view. Keep that declaration graph shared
        // instead of re-copying it on every lookup.
        let resolved_decl = super::decl::TypeDeclarationRef::Shared(decl);
        // OCaml compiler/ml/env.ml:1438-1444 scrapes `Mty_alias` by looking
        // up the target module with `path`, compiler/ml/mtype.ml:55-70 then
        // strengthens abstract types to that alias target, and
        // compiler/ml/env.ml:1513-1552 prefixes the component lookup path
        // separately. Keep the expansion body rooted at the alias target for
        // local aliases too (e.g. `module ZoomT = Zoom`: `ZoomT.t` expands to
        // `Zoom.t`), while the queried access path remains `ZoomT.t`.
        let alias_target_for_strengthening = if strengthen_alias_types {
            let mut persistent_env = in_process_module_resolution_env(ctx);
            crate::types::typecore::module_alias_target_for_path(
                module_path,
                env,
                &mut persistent_env,
                ctx,
            )
        } else {
            None
        };

        let queried_type_path = Path::pdot(qualified_module_path, type_name.to_string());
        let self_manifest = resolved_decl.type_manifest.is_some_and(|manifest| {
            let manifest = ctx.repr(manifest);
            let manifest_desc = ctx.get_desc(manifest);
            matches!(
                &*manifest_desc,
                TypeDesc::Tconstr {
                    path: manifest_path, ..
                } if manifest_path.same(&queried_type_path)
            )
        });
        if self_manifest {
            if let Some(target_path) = alias_target_for_strengthening.as_ref() {
                // OCaml compiler/ml/env.ml:1438-1444 scrapes `Mty_alias`
                // with the alias target path before compiler/ml/mtype.ml:55-70
                // strengthens abstract type manifests; compiler/ml/env.ml:1513-1552
                // then prefixes the visible component lookup path separately.
                // Rust may already be holding that visible, self-manifested
                // component decl, so rewrite this alias-scrape case to the
                // target manifest without changing general strengthening.
                let mut target_decl = resolved_decl.clone();
                target_decl.type_manifest = Some(ctx.new_generic_constr(
                    Path::pdot(*target_path, id.name()),
                    resolved_decl.type_params.clone(),
                ));
                target_decl.type_path = Some(queried_type_path);
                if matches!(
                    resolved_decl.type_kind,
                    crate::types::TypeKind::TypeAbstract
                ) {
                    target_decl.type_private = PrivateFlag::Public;
                }
                return Some((id, super::decl::TypeDeclarationRef::owned(target_decl)));
            }
            let raw_module_path = alias_target_for_strengthening
                .as_ref()
                .unwrap_or(module_path);
            if let Some((raw_id, raw_decl)) =
                lookup_raw_module_sig_type(ctx, env, raw_module_path, type_name)
            {
                return Some((raw_id, super::decl::TypeDeclarationRef::Shared(raw_decl)));
            }
        }
        if let Some(target_path) = alias_target_for_strengthening.as_ref() {
            return Some((
                id,
                super::decl::TypeDeclarationRef::owned(
                    strengthen_type_decl_for_module_access_path(
                        ctx,
                        &Arc::new(*target_path),
                        &id,
                        &resolved_decl,
                    ),
                ),
            ));
        }
        return Some((id, resolved_decl));
    }

    // Fall back to CMI-based resolution if local env-based lookup didn't find
    // the type item (e.g. when only the persistent path is available).
    // OCaml compiler/ml/env.ml:800-813 returns the existing component-table
    // entry, which compiler/ml/env.ml:1542-1552 built from the `Sig_type`
    // item. Keep that item id here; allocating a fresh `t` would advance the
    // global stamp clock at a lookup point where OCaml only inspects.
    resolve_type_item_through_modules(ctx, path)
        .map(|(id, decl)| (id, super::decl::TypeDeclarationRef::owned(decl)))
}

fn resolve_type_through_env<'a>(
    ctx: &'a TypeContext,
    env: &super::env::Env,
    path: &Path,
    strengthen_alias_types: bool,
) -> Option<super::decl::TypeDeclarationRef<'a>> {
    resolve_type_item_through_env(ctx, env, path, strengthen_alias_types).map(|(_, decl)| decl)
}

/// Normalize a path by following module aliases, using both the local env
/// and persistent environment (CMI files) for module lookup.
///
/// This is equivalent to OCaml's `Env.normalize_path` but with access to
/// the full module resolution machinery. For `Pdot(p, s)`, it:
/// 1. Recursively normalizes the prefix `p`
/// 2. Looks up the module at the path (checking env + CMI)
/// 3. If the module is an alias (`MtyAlias`), follows it
pub(crate) fn normalize_path_full(ctx: &TypeContext, env: &Env, path: &Path) -> Path {
    // Normalization only reads module-level bindings (see `Env::scope_id`).
    let env_id = env.scope_id();
    let recipe = match ctx.find_normalized_path_full(env_id, path) {
        Some(recipe) => recipe,
        None => {
            let (_, recipe) =
                normalize_path_full_inner(ctx, env, path, 0, &mut HashSet::new(), false);
            let recipe = std::sync::Arc::new(recipe);
            ctx.register_normalized_path_full(env_id, path, recipe.clone());
            recipe
        }
    };
    recipe.materialize(ctx, path)
}

pub(crate) fn normalize_path_full_strict(
    ctx: &TypeContext,
    env: &Env,
    path: &Path,
) -> Result<Path, Path> {
    // OCaml `Env.normalize_path (Some loc)` raises `Missing_module` when
    // alias normalization lands on a persistent path with no compiled
    // interface. The lax `None` form only returns the dangling path.
    let normalized = normalize_path_full(ctx, env, path);
    if module_path_exists_for_strict_normalize(ctx, env, &normalized) {
        Ok(normalized)
    } else {
        Err(normalized)
    }
}

fn module_path_exists_for_strict_normalize(ctx: &TypeContext, env: &Env, path: &Path) -> bool {
    match path.view() {
        PathView::Pident(id) => {
            if env.find_module_same(id).is_ok() {
                return true;
            }
            if id.is_persistent() {
                let mut persistent_env = ctx.persistent_env_clone();
                if persistent_env
                    .as_mut()
                    .and_then(|pers| pers.find_pers_struct(id.name(), ctx))
                    .is_some()
                {
                    return true;
                }
            }
            if !id.is_persistent() && id.stamp() != 0 {
                return false;
            }
        }
        PathView::Pdot(parent, module_name, _) => {
            let mut persistent_env = in_process_module_resolution_env(ctx);
            if crate::types::typecore::lookup_module_in_resolved_path(
                parent,
                module_name,
                env,
                &mut persistent_env,
                ctx,
            )
            .is_some()
            {
                return true;
            }
        }
        PathView::Papply(_, _) => {}
    }

    let mut persistent_env = in_process_module_resolution_env(ctx);
    crate::types::typecore::resolve_module_signature_for_path(path, env, &mut persistent_env, ctx)
        .is_some()
}

pub(crate) fn force_normalize_path_full_side_effects(
    ctx: &TypeContext,
    env: &Env,
    path: &Path,
) -> Path {
    // OCaml compiler/ml/ctype.ml:1367-1372 calls
    // compiler/ml/env.ml:923-934 `Env.normalize_path` as an expansion fallback.
    // That path is intentionally side-effectful: env.ml:896-900 reads
    // `comp_modules` and forces the env.ml:1568 module-declaration thunk even
    // when the normalized path is discarded by the caller. Use a distinct cache
    // from normal structural normalization: the first lookup still performs
    // those side effects at the OCaml compare point, while repeated label
    // disambiguation compares observe the already-forced lazy state.
    let env_id = env.scope_id();
    let recipe = match ctx.find_forced_normalized_path_full(env_id, path) {
        Some(recipe) => recipe,
        None => {
            let (_, recipe) =
                normalize_path_full_inner(ctx, env, path, 0, &mut HashSet::new(), true);
            let recipe = std::sync::Arc::new(recipe);
            ctx.register_forced_normalized_path_full(env_id, path, recipe.clone());
            recipe
        }
    };
    recipe.materialize(ctx, path)
}

fn normalize_path_forward_only(ctx: &TypeContext, env: &Env, path: &Path) -> Path {
    // Like `normalize_path_full`, this only reads module-level bindings, so
    // memoize it per `Env::scope_id`; unification asks for the same abstract
    // type heads many times per scope.
    let env_id = env.scope_id();
    let recipe = match ctx.find_normalized_path_forward(env_id, path) {
        Some(recipe) => recipe,
        None => {
            let (_, recipe) =
                normalize_path_full_inner(ctx, env, path, 0, &mut HashSet::new(), false);
            let recipe = std::sync::Arc::new(recipe);
            ctx.register_normalized_path_forward(env_id, path, recipe.clone());
            recipe
        }
    };
    recipe.materialize(ctx, path)
}

fn normalize_path_full_inner(
    ctx: &TypeContext,
    env: &Env,
    path: &Path,
    depth: usize,
    visiting: &mut HashSet<Path>,
    force_module_lookup_side_effects: bool,
) -> (Path, NormRecipe) {
    if depth > 20 {
        return (*path, NormRecipe::Same);
    }

    // ctype.ml:1367-1372 normalizes the path of a type that does not expand,
    // so most paths that arrive here end in a type name. No module has a
    // lowercase name: `find_module` (env.ml:876-882) reads the components of
    // the prefix (`find_module_descr`), finds no such module in them and
    // forces nothing else, and `normalize_path` (env.ml:903-914) returns the
    // path with its prefix normalized.
    if let PathView::Pdot(parent, name, pos) = path.view()
        && !may_name_module(name.as_str())
    {
        let (parent_norm, parent_recipe) = normalize_path_full_inner(
            ctx,
            env,
            parent,
            depth + 1,
            visiting,
            force_module_lookup_side_effects,
        );
        let mut persistent_env = in_process_module_resolution_env(ctx);
        crate::types::typecore::with_resolved_module_components_for_path_with_cache_mode(
            &parent_norm,
            env,
            &mut persistent_env,
            ctx,
            crate::types::typecore::ComponentLookupApi::FindModuleDescr,
            |_| (),
        );
        return (
            Path::pdot_pos(parent_norm, *name, *pos),
            NormRecipe::Dot(Box::new(parent_recipe)),
        );
    }

    if let PathView::Pdot(parent, module_name, _) = path.view() {
        let path_starts_with_implicit_opened_component =
            env.path_starts_with_implicit_opened_component(path);
        if !force_module_lookup_side_effects
            && !path_starts_with_implicit_opened_component
            && let Some(alias_path) = ctx.find_module_alias_in_components(parent, module_name)
            && !alias_path.same(path)
        {
            // OCaml compiler/ml/env.ml:781-793 lets `find_module_descr`
            // navigate persistent components through `ps_comps`, and
            // env.ml:876-880 reads a dotted module from those components before
            // alias normalization continues. `open_signature` at
            // env.ml:1841-1877 installs opened child component tables too.
            // Initial-env opens from compiler/core/res_compmisc.ml:48-63 keep
            // their root force behavior; source-level opens follow the opened
            // component descriptor path instead of forcing the opened root
            // through env.ml:865-875. Side-effectful compare_type_path calls
            // skip this shortcut so compiler/ml/env.ml:903-914 can reach
            // find_module at env.ml:865-882 and force component module thunks.
            return normalize_alias_target(
                ctx,
                env,
                alias_path.clone(),
                depth,
                visiting,
                force_module_lookup_side_effects,
            );
        }
    }

    // First, recursively normalize module-path structure. OCaml
    // compiler/ml/env.ml:903-910 handles both `Pdot` prefixes and both sides
    // of `Papply`; functor arguments use lax normalization but still force
    // local module-declaration thunks through env.ml:865-875.
    // env.ml:868-872 rebuilds every `Pdot`/`Papply` with a fresh block and
    // returns a `Pident` itself. `path` below is the logical value used for
    // lookups; `recipe` says how each call allocates its result.
    let (path, recipe) = match &path.view() {
        PathView::Pdot(p, s, pos) => {
            let (p_norm, p_recipe) = normalize_path_full_inner(
                ctx,
                env,
                p,
                depth + 1,
                visiting,
                force_module_lookup_side_effects,
            );
            (
                Path::pdot_pos(p_norm, *s, *pos),
                NormRecipe::Dot(Box::new(p_recipe)),
            )
        }
        PathView::Papply(p1, p2) => {
            let (p1_norm, p1_recipe) = normalize_path_full_inner(
                ctx,
                env,
                p1,
                depth + 1,
                visiting,
                force_module_lookup_side_effects,
            );
            let (p2_norm, p2_recipe) = normalize_path_full_inner(
                ctx,
                env,
                p2,
                depth + 1,
                visiting,
                force_module_lookup_side_effects,
            );
            (
                Path::papply(p1_norm, p2_norm),
                NormRecipe::Apply(Box::new(p1_recipe), Box::new(p2_recipe)),
            )
        }
        _ => (*path, NormRecipe::Same),
    };

    // Match OCaml compiler/ml/ctype.ml:1367-1372 and
    // compiler/ml/env.ml:865-875/env.ml:903-914: `normalize_path` calls
    // `find_module ~alias:true`, which forces a persistent structure's
    // `ps_sig` unless the exact module id is already present in `env.modules`.
    // Implicit opens in compiler/core/res_compmisc.ml:61-62 go through
    // compiler/ml/env.ml:1874-1877 `open_signature`, which exposes opened
    // components but not root module bindings, so implicit `Pervasives` and
    // `Stdlib` roots naturally take the persistent force path here.
    if let PathView::Pident(id) = path.view() {
        let has_local_module = env.find_module_same(id).is_ok();
        if id.is_persistent() && !has_local_module {
            ctx.trigger_module_sig_rename(id.name());
        }
    }

    if !force_module_lookup_side_effects
        && let PathView::Pdot(parent, module_name, _) = path.view()
        && let Some(alias_path) = ctx.find_module_alias_in_components(parent, module_name)
        && !alias_path.same(&path)
    {
        // OCaml compiler/ml/ctype.ml:1367-1372 falls back to
        // `Env.normalize_path`, and compiler/ml/env.ml:865-882 implements that
        // by reading the component module declaration with alias preservation.
        // Use the same forward alias fact when Rust already has the qualified
        // component table, so `expand_head` observes aliases such as
        // `Js.File -> Js_file` without forcing the full persistent signature.
        return normalize_alias_target(
            ctx,
            env,
            alias_path,
            depth,
            visiting,
            force_module_lookup_side_effects,
        );
    }

    // Then check if the path itself is a module alias. For dotted paths, use
    // the side-effectful module resolution path first: OCaml
    // compiler/ml/env.ml:876-882 reaches `comp_modules` and forces
    // `EnvLazy.force subst_modtype_maker data` before seeing whether the
    // module is an alias. A plain env lookup would inspect the declaration but
    // skip the freshening side effects that determine later identifier stamps.
    if matches!(path.view(), PathView::Pdot(..)) {
        if !visiting.insert(path) {
            return (path, recipe);
        }
        let mut resolve_visiting = HashSet::new();
        if let Some(super::decl::ModuleType::MtyAlias(_, alias_path)) =
            resolve_module_type_through_env_path(ctx, env, &path, &mut resolve_visiting)
        {
            return normalize_alias_target(
                ctx,
                env,
                alias_path.clone(),
                depth,
                visiting,
                force_module_lookup_side_effects,
            );
        }
    } else {
        let md = match path.view() {
            PathView::Pident(id) => env.find_module_same(id).map(std::borrow::Cow::Borrowed),
            _ => env.lookup_module(&path),
        };
        if let Ok(md) = md
            && let super::decl::ModuleType::MtyAlias(_, alias_path) = &md.md_type
        {
            // OCaml compiler/ml/env.ml:865-875 uses `IdTbl.find_same` for
            // exact `Path.Pident` module lookup, and env.ml:285-290 skips
            // opened component tables. Do not let an opened alias such as
            // `Webapi.Dom` satisfy normalization of the persistent runtime
            // root `Dom`; env.ml:872-874 would force `Dom.ps_sig` first.
            return normalize_alias_target(
                ctx,
                env,
                alias_path.clone(),
                depth,
                visiting,
                force_module_lookup_side_effects,
            );
        }
    }

    (path, recipe)
}

/// Whether a module can be called `name`: module names are capitalized.
fn may_name_module(name: &str) -> bool {
    !name
        .as_bytes()
        .first()
        .is_some_and(|first| first.is_ascii_lowercase() || *first == b'_')
}

/// Follow a module alias: env.ml:878 `normalize_path lax env path1`, where
/// `path1` is the declaration's stored alias path.
#[allow(clippy::too_many_arguments)]
fn normalize_alias_target(
    ctx: &TypeContext,
    env: &Env,
    alias_path: std::sync::Arc<Path>,
    depth: usize,
    visiting: &mut HashSet<Path>,
    force_module_lookup_side_effects: bool,
) -> (Path, NormRecipe) {
    let (normalized, recipe) = normalize_path_full_inner(
        ctx,
        env,
        &alias_path,
        depth + 1,
        visiting,
        force_module_lookup_side_effects,
    );
    (normalized, NormRecipe::Alias(alias_path, Box::new(recipe)))
}

/// How `Env.normalize_path` (env.ml:868-888) allocates its result, relative
/// to the path it was called on. A resolution cache keeps the logical
/// decisions; every call still builds its own fresh `Pdot`/`Papply` blocks,
/// keeps an unchanged `Pident` (the caller's own prefix block) and the
/// alias declaration's path, and retains each rebuilt suffix string.
#[derive(Debug)]
pub(crate) enum NormRecipe {
    /// The path itself, unchanged.
    Same,
    /// A fresh `Pdot` around the normalized prefix of the dotted path.
    Dot(Box<NormRecipe>),
    /// A fresh `Papply` around both normalized module paths.
    Apply(Box<NormRecipe>, Box<NormRecipe>),
    /// Continue from a module alias's stored path.
    Alias(std::sync::Arc<Path>, Box<NormRecipe>),
}

impl NormRecipe {
    pub(crate) fn materialize(&self, ctx: &TypeContext, origin: &Path) -> Path {
        match (self, &origin.view()) {
            (NormRecipe::Same, _) => *origin,
            (NormRecipe::Alias(target, recipe), _) => recipe.materialize(ctx, target),
            (NormRecipe::Dot(prefix), PathView::Pdot(..)) => {
                ctx.rebuild_dotted(origin, |p| prefix.materialize_shared(ctx, p))
            }
            (NormRecipe::Apply(functor, argument), PathView::Papply(f, a)) => Path::papply(
                functor.materialize(ctx, f),
                argument.materialize(ctx, a),
            ),
            _ => unreachable!("normalization recipe does not match its path"),
        }
    }

    fn materialize_shared(
        &self,
        ctx: &TypeContext,
        origin: &std::sync::Arc<Path>,
    ) -> std::sync::Arc<Path> {
        match self {
            NormRecipe::Same => origin.clone(),
            NormRecipe::Alias(target, recipe) => recipe.materialize_shared(ctx, target),
            _ => std::sync::Arc::new(self.materialize(ctx, origin)),
        }
    }
}

/// has a manifest (i.e., `type t = <body>`), expand it by substituting
/// the type parameters with the given arguments.
///
/// Returns `Some(expanded)` if expansion was possible, `None` otherwise.
#[inline]
fn proper_abbrevs(
    ctx: &TypeContext,
    path: &Path,
    args: crate::types::type_expr::TypeSlice<'_>,
    abbrev: AbbrevMemoRef,
) -> AbbrevMemoRef {
    if !args.is_empty() || ctx.trace_gadt_instances() || path.head_name().starts_with('#') {
        abbrev
    } else {
        ctx.simple_abbrevs_memo()
    }
}

/// How a `Pdot`-headed constructor expands in one module scope.
#[derive(Clone)]
pub(crate) enum PdotExpansion {
    /// Substitute the arguments into the declaration's manifest.
    Expand {
        params: Vec<TypeExprRef>,
        manifest: TypeExprRef,
    },
    /// Rebuild the head at another path: an alias target (strengthened
    /// self-manifest) or the normalized path (OCaml ctype.ml:1370).
    Rewrite(Path),
    /// No expansion.
    None,
}

/// The `Pdot` route of `try_expand_head_with_mode`: OCaml
/// `expand_abbrev_gen` (compiler/ml/ctype.ml:1346-1372) through
/// `Env.find_type_expansion` and then `Env.normalize_path`.
fn pdot_expansion(
    ctx: &TypeContext,
    env: &Env,
    path: &Path,
    arity: usize,
    mode: ExpandHeadMode,
    can_expand_decl_manifest: &dyn Fn(&super::decl::TypeDeclaration, TypeExprRef) -> bool,
) -> PdotExpansion {
    if let Some(decl) = resolve_type_through_env(ctx, env, path, true)
        && let Some(manifest) = decl.type_manifest
    {
        let synthetic_self_manifest = {
            let manifest_repr = ctx.repr(manifest);
            let manifest_desc = ctx.borrow_desc(manifest_repr);
            matches!(
                &*manifest_desc,
                TypeDesc::Tconstr {
                    path: manifest_path,
                    args: manifest_args,
                    ..
                } if manifest_path.same(path)
                    && manifest_args.len() == arity
                    && matches!(decl.type_kind, crate::types::TypeKind::TypeAbstract)
            )
        };
        // See the general route: parameterized strengthened self-manifests
        // rewrite to the alias target instead of substituting.
        if matches!(mode, ExpandHeadMode::General) && synthetic_self_manifest && arity != 0 {
            if let PathView::Pdot(parent, type_name, pos) = path.view() {
                let mut persistent_env = in_process_module_resolution_env(ctx);
                let target = crate::types::typecore::module_alias_target_for_path(
                    parent,
                    env,
                    &mut persistent_env,
                    ctx,
                )
                .filter(|target_module_path| !target_module_path.same(parent))
                .map(|target_module_path| Path::pdot_pos(target_module_path, *type_name, *pos));
                if let Some(target) = target {
                    return PdotExpansion::Rewrite(target);
                }
            }
        }
        if can_expand_decl_manifest(&decl, manifest) && decl.type_params.len() == arity {
            return PdotExpansion::Expand {
                params: decl.type_params.clone(),
                manifest,
            };
        }
    }
    let path_norm = match mode {
        ExpandHeadMode::General | ExpandHeadMode::Optimize => normalize_path_full(ctx, env, path),
        ExpandHeadMode::Unify => normalize_path_forward_only(ctx, env, path),
    };
    if path_norm != *path {
        PdotExpansion::Rewrite(path_norm)
    } else {
        PdotExpansion::None
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ExpandHeadMode {
    General,
    Unify,
    Optimize,
}

impl ExpandHeadMode {
    /// What a clash leaves in the loops that expand a head all the way:
    /// `expand_head_unif` uses `try_expand_once`, `expand_head` and
    /// `expand_head_opt` undo it (compiler/ml/ctype.ml:1254-1330).
    fn head_clash(self) -> Clash {
        match self {
            Self::Unify => Clash::Keep,
            Self::General | Self::Optimize => Clash::Undo,
        }
    }
}

/// The expansion of a head: `Ok(None)` is OCaml's `Cannot_expand`, `Err` its
/// `Unify`, an argument that is no instance of the declaration's parameter.
pub(crate) type Expansion = Result<Option<TypeExprRef>, HeadClash>;

/// A clash in an expansion, with the head it was met at. One box, so that an
/// expansion that meets none is returned in registers.
pub(crate) struct HeadClash(Box<(TypeExprRef, TypeError)>);

impl HeadClash {
    /// The expansion of `head` is one its chain has met.
    #[cold]
    #[inline(never)]
    fn cycle_at(head: TypeExprRef) -> Self {
        Self(Box::new((head, TypeError::CyclicAbbreviation)))
    }

    /// Whether the expansion ended in a cycle, not in a clash.
    pub(crate) fn is_cycle(&self) -> bool {
        matches!(self.0.1, TypeError::CyclicAbbreviation)
    }

    /// `try_expand_safe` (compiler/ml/ctype.ml:1254-1260): `Cannot_expand`.
    #[cold]
    #[inline(never)]
    fn cannot_expand(self) -> Option<TypeExprRef> {
        None
    }

    /// `expand_head`: the expansion ends at the head that clashed.
    #[cold]
    #[inline(never)]
    fn last_head(self) -> TypeExprRef {
        self.0.0
    }

    /// `expand_head_opt`: the type itself, `ty`, as the clash left it.
    #[cold]
    #[inline(never)]
    fn unexpanded(self, ctx: &TypeContext, ty: TypeExprRef) -> TypeExprRef {
        ctx.repr(ty)
    }
}

/// OCaml's `Unify`, for a unification that fails with it.
impl From<HeadClash> for TypeError {
    #[cold]
    #[inline(never)]
    fn from(clash: HeadClash) -> Self {
        clash.0.1
    }
}

/// Whether the representative `ty` is a type constructor: no other head has
/// an expansion. One load and one test, inlined so that a type of another
/// form costs no call.
#[inline(always)]
fn has_constructor_head(ctx: &TypeContext, ty: TypeExprRef) -> bool {
    matches!(*ctx.borrow_desc(ty), TypeDesc::Tconstr { .. })
}

/// OCaml `expand_abbrev_gen` (compiler/ml/ctype.ml:1187-1229) without its
/// instance test. `clash` says what an `Err` leaves ([`subst_with_memo`]).
fn try_expand_head_with_mode(
    ctx: &TypeContext,
    env: &Env,
    ty: TypeExprRef,
    mode: ExpandHeadMode,
    clash: Clash,
) -> Expansion {
    let ty = ctx.repr(ty);
    let desc = ctx.borrow_desc(ty);
    match &*desc {
        TypeDesc::Tconstr {
            path, args, abbrev, ..
        } => {
            // OCaml runs check_abbrev_env from expand_abbrev_gen, which is only
            // reached for Tconstr heads (try_expand_once pattern-matches first).
            // Matching that behavior avoids clearing simple_abbrevs on non-constr
            // expand_head calls.
            ctx.check_abbrev_env(env);

            let args = *args;
            let path = *path;
            let orig_abbrev = *abbrev;
            let lookup_abbrev = proper_abbrevs(ctx, &path, ctx.type_list(args), *abbrev);

            let private_flag = match mode {
                ExpandHeadMode::Optimize => PrivateFlag::Private,
                ExpandHeadMode::General | ExpandHeadMode::Unify => PrivateFlag::Public,
            };

            // OCaml ctype.ml expand_abbrev_gen: check memoized expansions first.
            if let Some(cached) = ctx.find_abbrev_expansion(lookup_abbrev, private_flag, &path) {
                let level = ctx.get_level(ty);
                if level != GENERIC_LEVEL {
                    // OCaml compiler/ml/ctype.ml:1353-1359 lowers a
                    // memoized abbreviation expansion with
                    // `update_level env level ty'`. That is observable:
                    // ctype.ml:666-673 `get_level` calls
                    // Env.find_type, which can force component signatures
                    // while expanding the head. Keep the env-aware path
                    // here rather than the cheaper structural lowering.
                    update_level_expand(ctx, env, level, cached);
                }
                // The cached expansion is returned even when it is `ty`
                // itself (ctype.ml:1360-1362, PR#7324).
                return Ok(Some(ctx.repr(cached)));
            }

            let expand_with_subst = |params: &[TypeExprRef], manifest: TypeExprRef| -> Expansion {
                subst_with_memo(
                    ctx,
                    env,
                    ty,
                    lookup_abbrev,
                    private_flag,
                    AbbrevApplication {
                        params: params.into(),
                        body: manifest,
                        args: ctx.type_list(args),
                    },
                    clash,
                )
                .map(Some)
            };

            let can_expand_decl_manifest =
                |decl: &super::decl::TypeDeclaration, manifest: TypeExprRef| {
                    // OCaml `expand_head_opt` exposes private abstract
                    // manifests for type-based optimizations
                    // (compiler/ml/ctype.ml:1464-1478). The regular
                    // `expand_head` path still follows `Env.find_type_expansion`
                    // privacy (compiler/ml/env.ml:944-957).
                    matches!(mode, ExpandHeadMode::Optimize)
                        || matches!(decl.type_private, PrivateFlag::Public)
                        || !matches!(decl.type_kind, crate::types::TypeKind::TypeAbstract)
                        || btype::has_constr_row(ctx, manifest)
                };

            // 0. Check local constraints first (GADT equations)
            if let Some(constraint_decl) = env.find_local_constraint(&path) {
                if let Some(manifest) = constraint_decl.type_manifest {
                    let params = &constraint_decl.type_params;
                    if params.len() == args.len() {
                        return expand_with_subst(params, manifest);
                    }
                }
            }

            // Predefined types have no manifest (compiler/ml/predef.ml:239-424):
            // the general route below finds the abstract declaration with
            // `IdTbl.find_same` and stops without expanding.
            if let PathView::Pident(id) = path.view()
                && super::predef::is_predef_type_ident(id)
                && env
                    .find_type_by_ident(id)
                    .is_ok_and(|decl| decl.type_manifest.is_none())
            {
                return Ok(None);
            }

            // Qualified heads: the outcome depends only on the module scope,
            // the path, the mode and the arity (each lookup on this route is
            // memoized per `Env::scope_id`), so it is computed once per key.
            if matches!(path.view(), PathView::Pdot(..)) {
                let scope_id = env.scope_id();
                let mode_tag = mode as u8;
                let expansion = match ctx.find_pdot_expansion(scope_id, mode_tag, args.len(), &path)
                {
                    Some(expansion) => expansion,
                    None => {
                        let expansion = pdot_expansion(
                            ctx,
                            env,
                            &path,
                            args.len(),
                            mode,
                            &can_expand_decl_manifest,
                        );
                        ctx.register_pdot_expansion(
                            scope_id,
                            mode_tag,
                            args.len(),
                            &path,
                            expansion.clone(),
                        );
                        expansion
                    }
                };
                return match expansion {
                    PdotExpansion::Expand { params, manifest } => {
                        expand_with_subst(&params, manifest)
                    }
                    PdotExpansion::Rewrite(target) => {
                        let level = ctx.get_level(ty);
                        let rewritten = ctx.new_type(TypeDesc::Tconstr {
                            path: target,
                            args,
                            abbrev: orig_abbrev,
                        });
                        ctx.set_level(rewritten, level);
                        Ok(Some(rewritten))
                    }
                    PdotExpansion::None => Ok(None),
                };
            }

            // 1. Prefer environment lookup when the declaration matches the
            // queried path exactly. For qualified paths, reject leaf-fallback
            // hits to unrelated declarations.
            let mut forbid_fallback_manifest_expansion = false;
            let mut local_env_type_is_authoritative = false;
            let exact_env_decl = match path.view() {
                PathView::Pident(id) => {
                    // OCaml compiler/ml/env.ml:800-813 uses
                    // `IdTbl.find_same` for Pident paths, and ctype.ml:1367-1372
                    // falls through to normalization only after that exact
                    // expansion lookup fails. Do not let a same-name local type
                    // suppress stamp-based expansion for imported aliases.
                    env.find_type_by_ident(id)
                }
                _ => env.lookup_type(&path),
            };
            if let Ok(env_decl) = exact_env_decl {
                let exact_lookup = match path.view() {
                    PathView::Pident(_) => {
                        // OCaml abbreviation expansion calls `Env.find_type`,
                        // whose `Pident` case is exact `IdTbl.find_same`;
                        // do not use Rust's broader recovery fallback here
                        // (compiler/ml/env.ml:800-813,862,
                        // compiler/ml/ctype.ml:1395-1439).
                        true
                    }
                    PathView::Pdot(_, _, _) => {
                        // OCaml `Env.find_type` resolves every qualified path
                        // through `find_module_descr` and the parent component
                        // table (compiler/ml/env.ml:781-813). Even an exact
                        // declaration cached in Rust's flat Env must take that
                        // route: a `Papply` parent forces the functor component
                        // and result substitutions in env.ml:1595-1602 and
                        // env.ml:1699-1710 before exposing the type.
                        false
                    }
                    PathView::Papply(_, _) => false,
                };
                local_env_type_is_authoritative = matches!(path.view(), crate::types::path::PathView::Pident(id) if !id.is_persistent() && id.stamp() != 0)
                    && exact_lookup;
                if exact_lookup {
                    let self_manifest = env_decl.type_manifest.is_some_and(|manifest| {
                        let manifest = ctx.repr(manifest);
                        let manifest_desc = ctx.borrow_desc(manifest);
                        matches!(
                            &*manifest_desc,
                            TypeDesc::Tconstr {
                                path: manifest_path, ..
                            } if manifest_path.same(&path)
                        )
                    });
                    let alias_backed_parent = match path.view() {
                        PathView::Pdot(parent, _, _) => {
                            let mut persistent_env = in_process_module_resolution_env(ctx);
                            // OCaml compiler/ml/env.ml:800-813 resolves type
                            // expansions through `find_type_full`, whose
                            // dotted case descends via env.ml:781-793
                            // `find_module_descr` and `comp_components`.
                            // Probe the alias from that component table instead
                            // of forcing env.ml:865-882 `find_module`.
                            crate::types::typecore::module_alias_target_for_path(
                                parent,
                                env,
                                &mut persistent_env,
                                ctx,
                            )
                            .is_some()
                        }
                        _ => false,
                    };
                    if self_manifest && alias_backed_parent {
                    } else if let Some(manifest) = env_decl.type_manifest {
                        if can_expand_decl_manifest(env_decl, manifest) {
                            let params = &env_decl.type_params;
                            if params.len() == args.len() {
                                return expand_with_subst(params, manifest);
                            } else {
                                forbid_fallback_manifest_expansion = true;
                            }
                        } else {
                            forbid_fallback_manifest_expansion = true;
                        }
                    } else {
                        // Abstract type with no manifest found in env.
                        // Don't fall through to stamp-based lookup — the env is
                        // authoritative and this type should NOT be expanded.
                        forbid_fallback_manifest_expansion = true;
                    }
                }
            }

            // 1b. For qualified paths, mirror OCaml `find_type` resolution by
            // descending through the current environment's module signatures
            // before consulting global fallbacks. OCaml
            // compiler/ml/ctype.ml:1346-1372 uses the same
            // `Env.find_type_expansion` path for both `expand_head` and
            // `expand_head_unif`, so alias-module strengthening from
            // compiler/ml/env.ml:1438-1444 and compiler/ml/mtype.ml:55-70
            // applies in both Rust expansion modes.
            let strengthen_alias_types = true;
            let resolved_env_decl = if matches!(path.view(), PathView::Pdot(..)) {
                resolve_type_through_env(ctx, env, &path, strengthen_alias_types)
            } else {
                None
            };
            if let Some(decl) = resolved_env_decl {
                if let Some(manifest) = decl.type_manifest {
                    let synthetic_self_manifest = {
                        let manifest_repr = ctx.repr(manifest);
                        let manifest_desc = ctx.borrow_desc(manifest_repr);
                        matches!(
                            &*manifest_desc,
                            TypeDesc::Tconstr {
                                path: manifest_path,
                                args: manifest_args,
                                ..
                            } if manifest_path.same(&path)
                                && manifest_args.len() == args.len()
                                && matches!(decl.type_kind, crate::types::TypeKind::TypeAbstract)
                        )
                    };
                    // Match OCaml's nullary alias behavior: strengthened
                    // self-manifests like `Stdlib.Intl.Locale.t = Stdlib.Intl.Locale.t`
                    // still need to flow through `subst` so simple_abbrevs can
                    // preserve sharing across repeated uses. For parameterized
                    // synthetic manifests (`M.t<'a> = M.t<'a>`), keeping the old
                    // rewrite-to-target behavior avoids collapsing distinct
                    // instantiations onto a single cached copy.
                    if matches!(mode, ExpandHeadMode::General)
                        && synthetic_self_manifest
                        && !args.is_empty()
                    {
                        let immediate_alias_target_path = match path.view() {
                            PathView::Pdot(parent, type_name, pos) => {
                                let mut persistent_env = in_process_module_resolution_env(ctx);
                                // OCaml compiler/ml/env.ml:800-813 reaches
                                // aliases for type expansion through
                                // `find_module_descr`/`comp_components`
                                // (env.ml:781-793), leaving the module
                                // declaration thunk at env.ml:865-882 lazy.
                                crate::types::typecore::module_alias_target_for_path(
                                    parent,
                                    env,
                                    &mut persistent_env,
                                    ctx,
                                )
                                .filter(|target_module_path| !target_module_path.same(parent))
                                .map(|target_module_path| {
                                    Path::pdot_pos(target_module_path, *type_name, *pos)
                                })
                            }
                            _ => None,
                        };
                        if let Some(target_path) = immediate_alias_target_path {
                            let level = ctx.get_level(ty);
                            let rewritten = ctx.new_type(TypeDesc::Tconstr {
                                path: target_path,
                                args,
                                abbrev: orig_abbrev,
                            });
                            ctx.set_level(rewritten, level);
                            return Ok(Some(rewritten));
                        }
                    }
                    if can_expand_decl_manifest(&decl, manifest) {
                        let params = &decl.type_params;
                        if params.len() == args.len() {
                            return expand_with_subst(params, manifest);
                        } else {
                            forbid_fallback_manifest_expansion = true;
                        }
                    } else {
                        forbid_fallback_manifest_expansion = true;
                    }
                }
            }

            // 4. Path normalization fallback (OCaml ctype.ml:1370).
            // `expand_abbrev_gen` does this for both `expand_head` and
            // `expand_head_unif`, so keep unification on the same path instead
            // of recovering later with Rust-only alias fallback work.
            if local_env_type_is_authoritative && forbid_fallback_manifest_expansion {
                return Ok(None);
            }
            {
                let path_norm = match mode {
                    ExpandHeadMode::General | ExpandHeadMode::Optimize => {
                        normalize_path_full(ctx, env, &path)
                    }
                    ExpandHeadMode::Unify => normalize_path_forward_only(ctx, env, &path),
                };
                if path_norm != path {
                    let level = ctx.get_level(ty);
                    let normalized = ctx.new_type(TypeDesc::Tconstr {
                        path: path_norm,
                        args,
                        abbrev: orig_abbrev,
                    });
                    ctx.set_level(normalized, level);
                    Ok(Some(normalized))
                } else {
                    Ok(None)
                }
            }
        }
        _ => Ok(None),
    }
}

/// OCaml `expand_abbrev_gen` (compiler/ml/ctype.ml:1190-1229) of one head
/// with its GADT instance test (ctype.ml:1215-1227), around trunk's
/// expansion. While instances are traced and the expansion is not a
/// memorized one (OCaml tests only when it substitutes), the level of the
/// equation (`Env.find_type_expansion`'s `lv`) or of an instance set
/// holding `ty`, whichever is higher, is compared with `ty`'s: below it,
/// `ty` is ambiguous (`Err(ty)`, OCaml's `Unify [(ty, newvar2 level)]`);
/// otherwise `ty` and its expansion join that set. For an equation the
/// test is made before the expansion, which leaves `ty` as it is. For a
/// type that is an instance through another route it is made after, and a
/// refused expansion is forgotten from `ty`'s memo, as OCaml's
/// `try_expand_safe` backtracks it. Cost: one scan of `ty`'s memo, one
/// local-constraint lookup and one [`gadt_instance_level`] beside trunk's
/// expansion.
fn try_expand_head_traced(
    ctx: &TypeContext,
    env: &Env,
    ty: TypeExprRef,
    mode: ExpandHeadMode,
    clash: Clash,
) -> Result<Option<TypeExprRef>, NoExpansion> {
    if !ctx.trace_gadt_instances() {
        return Ok(try_expand_head_with_mode(ctx, env, ty, mode, clash)?);
    }
    let ty = ctx.repr(ty);
    let (path, arity, abbrev) = match &*ctx.borrow_desc(ty) {
        TypeDesc::Tconstr { path, args, abbrev } => (*path, args.len(), *abbrev),
        _ => return Ok(try_expand_head_with_mode(ctx, env, ty, mode, clash)?),
    };
    // While tracing, `proper_abbrevs` gives the constructor's own memo.
    let private_flag = match mode {
        ExpandHeadMode::Optimize => PrivateFlag::Private,
        ExpandHeadMode::General | ExpandHeadMode::Unify => PrivateFlag::Public,
    };
    if ctx.has_memorized_expansion(abbrev, private_flag, &path) {
        return Ok(try_expand_head_with_mode(ctx, env, ty, mode, clash)?);
    }
    let level = ctx.get_level(ty);
    let set_level = gadt_instance_level(ctx, env, ty);
    // The expansion's first route after the memo: an equation of the same
    // arity, whose expansion level is its newtype level's second part.
    let equation = env
        .find_local_constraint(&path)
        .filter(|decl| decl.type_manifest.is_some() && decl.type_params.len() == arity)
        .map(|decl| decl.type_newtype_level.map(|(_, level)| level));
    let instance_level = match equation {
        Some(expansion_level) => {
            let instance_level = expansion_level.max(set_level);
            if instance_level.is_some_and(|instance_level| level < instance_level) {
                return Err(NoExpansion::Ambiguous(ty));
            }
            instance_level
        }
        None => set_level,
    };
    let expanded = try_expand_head_with_mode(ctx, env, ty, mode, clash)?;
    if let (Some(instance_level), Some(expanded)) = (instance_level, expanded) {
        if equation.is_none() && level < instance_level {
            if abbrev != AbbrevMemoRef::nil() {
                ctx.forget_abbrev(abbrev, &path);
            }
            return Err(NoExpansion::Ambiguous(ty));
        }
        ctx.add_gadt_instances(env.gadt_instance_scope(), instance_level, &[ty, expanded]);
    }
    Ok(expanded)
}

/// Why a head has no expansion where OCaml raises `Unify`.
enum NoExpansion {
    /// A type that is an instance of a local equation, above its level.
    Ambiguous(TypeExprRef),
    /// An argument that is no instance of its parameter.
    Clash(HeadClash),
}

impl From<HeadClash> for NoExpansion {
    fn from(clash: HeadClash) -> Self {
        Self::Clash(clash)
    }
}

impl NoExpansion {
    /// OCaml's exception, for an expansion that passes it on.
    #[cold]
    #[inline(never)]
    fn into_clash(self, ctx: &TypeContext) -> HeadClash {
        match self {
            Self::Ambiguous(at) => HeadClash(Box::new((at, ambiguous_instance(ctx, at)))),
            Self::Clash(clash) => clash,
        }
    }
}

/// OCaml `try_expand_once` (compiler/ml/ctype.ml:1246-1250): `Ok(None)` for
/// `Cannot_expand`, `Err` for a clash, which leaves what `clash` says. An
/// ambiguous GADT instance has no expansion here.
fn try_expand_once(ctx: &TypeContext, env: &Env, ty: TypeExprRef, clash: Clash) -> Expansion {
    if expands_gadt_instances(ctx, env) {
        match try_expand_head_traced(ctx, env, ty, ExpandHeadMode::General, clash) {
            Err(NoExpansion::Ambiguous(_)) => Ok(None),
            Err(NoExpansion::Clash(clash)) => Err(clash),
            Ok(expanded) => Ok(expanded),
        }
    } else {
        try_expand_head_with_mode(ctx, env, ty, ExpandHeadMode::General, clash)
    }
}

/// OCaml `try_expand_safe` (compiler/ml/ctype.ml:1254-1260): `None` for a
/// clash too, which leaves nothing.
fn try_expand_head(ctx: &TypeContext, env: &Env, ty: TypeExprRef) -> Option<TypeExprRef> {
    match try_expand_once(ctx, env, ty, Clash::Undo) {
        Ok(expanded) => expanded,
        Err(clash) => clash.cannot_expand(),
    }
}

/// Fully expand a type through all aliases until it can't be expanded further.
/// Like OCaml's expand_head_opt: repeatedly calls try_expand_head until stable.
pub fn expand_head_once(ctx: &TypeContext, env: &Env, ty: TypeExprRef) -> Option<TypeExprRef> {
    let ty = ctx.repr(ty);
    try_expand_head(ctx, env, ty).map(|expanded| ctx.repr(expanded))
}

/// OCaml `try_expand_once_opt` (compiler/ml/ctype.ml:1318-1322): `Ok(None)`
/// for `Cannot_expand`, `Err` for `Unify`. OCaml's is [`Clash::Keep`]; a
/// caller that goes on after a clash, and has no snapshot of its own, passes
/// [`Clash::Undo`].
pub(crate) fn expand_abbrev_opt_once(
    ctx: &TypeContext,
    env: &Env,
    ty: TypeExprRef,
    clash: Clash,
) -> Expansion {
    let ty = ctx.repr(ty);
    // OCaml compiler/ml/ctype.ml:4165 calls `expand_abbrev_opt` from
    // `cyclic_abbrev`; ctype.ml:1464-1478 defines that as the Private
    // expansion path through `Env.find_type_expansion_opt`.
    try_expand_head_with_mode(ctx, env, ty, ExpandHeadMode::Optimize, clash)
        .map(|expanded| expanded.map(|expanded| ctx.repr(expanded)))
}

/// Ctype.instance_declaration (compiler/ml/ctype.ml:962-972): copy the
/// declaration's params, manifest and kind within one shared copy window.
pub(crate) fn instance_declaration(
    ctx: &crate::types::context::TypeContext,
    decl: &crate::types::decl::TypeDeclaration,
) -> crate::types::decl::TypeDeclaration {
    if ctx.counts_this_call() {
        return ctx.counted_copy(crate::perf_counters::CopyCause::Instance, || {
            instance_declaration(ctx, decl)
        });
    }
    let mut cache = CopyCache::new(ctx);
    let mut copy = |ty: TypeExprRef| copy_type_cached(ctx, ty, &mut cache);
    let type_kind = match &decl.type_kind {
        crate::types::TypeKind::TypeAbstract => crate::types::TypeKind::TypeAbstract,
        crate::types::TypeKind::TypeRecord(labels, repr) => crate::types::TypeKind::TypeRecord(
            labels
                .iter()
                .map(|label| crate::types::decl::LabelDeclaration {
                    ld_id: label.ld_id,
                    ld_runtime_name: label.ld_runtime_name.clone(),
                    ld_mutable: label.ld_mutable,
                    ld_optional: label.ld_optional,
                    ld_type: copy(label.ld_type),
                    ld_loc: label.ld_loc,
                    ld_attributes: label.ld_attributes.clone(),
                })
                .collect(),
            repr.clone(),
        ),
        crate::types::TypeKind::TypeVariant(constrs, layout) => {
            crate::types::TypeKind::TypeVariant(
                constrs
                    .iter()
                    .map(|cstr| {
                        let mut cstr = cstr.clone();
                        match &cstr.cd_args {
                            crate::types::ConstructorArguments::CstrTuple(args) => {
                                cstr.cd_args = crate::types::ConstructorArguments::CstrTuple(
                                    args.iter().map(|arg| copy(*arg)).collect(),
                                );
                            }
                            crate::types::ConstructorArguments::CstrRecord(labels) => {
                                cstr.cd_args = crate::types::ConstructorArguments::CstrRecord(
                                    labels
                                        .iter()
                                        .map(|label| {
                                            let mut label = label.clone();
                                            label.ld_type = copy(label.ld_type);
                                            label
                                        })
                                        .collect(),
                                );
                            }
                        }
                        if let Some(res) = cstr.cd_res {
                            cstr.cd_res = Some(copy(res));
                        }
                        cstr
                    })
                    .collect(),
                *layout,
            )
        }
        crate::types::TypeKind::TypeOpen => crate::types::TypeKind::TypeOpen,
    };
    crate::types::decl::TypeDeclaration {
        type_params: decl.type_params.iter().map(|p| copy(*p)).collect(),
        type_manifest: decl.type_manifest.map(copy),
        type_kind,
        ..decl.clone()
    }
}

/// OCaml `Ctype.cyclic_abbrev env id ty` (ctype.ml:3953-3968): whether the
/// manifest `ty` of the declaration `id` expands back to `id` or loops.
pub(crate) fn cyclic_abbrev(ctx: &TypeContext, env: &Env, id: &Ident, ty: TypeExprRef) -> bool {
    let mut seen: Vec<TypeExprRef> = Vec::new();
    let mut current = ty;
    loop {
        let ty = ctx.repr(current);
        let path = match &*ctx.get_desc(ty) {
            TypeDesc::Tconstr { path, .. } => *path,
            _ => return false,
        };
        if matches!(path.view(), crate::types::path::PathView::Pident(p) if p.same(id))
            || seen.contains(&ty)
        {
            return true;
        }
        match expand_abbrev_opt_once(ctx, env, ty, Clash::Keep) {
            // `Unify _ -> true` (ctype.ml:4271).
            Err(_) => return true,
            Ok(Some(expanded)) => {
                seen.push(ty);
                current = expanded;
            }
            Ok(None) => {
                // `expand_abbrev_opt` still normalizes the path when
                // `Env.find_type_expansion` fails (ctype.ml:1367-1372).
                force_normalize_path_full_side_effects(ctx, env, &path);
                return false;
            }
        }
    }
}

/// OCaml `Ctype.same_constr` (ctype.ml:4259-4264): whether two types expand
/// to constructors with the same path.
pub fn same_constr(ctx: &TypeContext, env: &Env, t1: TypeExprRef, t2: TypeExprRef) -> bool {
    let t1 = ctx.repr(expand_head(ctx, env, t1));
    let t2 = ctx.repr(expand_head(ctx, env, t2));
    match (&*ctx.get_desc(t1), &*ctx.get_desc(t2)) {
        (TypeDesc::Tconstr { path: p1, .. }, TypeDesc::Tconstr { path: p2, .. }) => p1.same(p2),
        _ => false,
    }
}

/// Fully expand a type through all aliases until it can't be expanded further.
/// Like OCaml's expand_head_opt: repeatedly calls try_expand_head until stable.
#[inline]
pub fn expand_head(ctx: &TypeContext, env: &Env, ty: TypeExprRef) -> TypeExprRef {
    let ty = ctx.repr(ty);
    if !has_constructor_head(ctx, ty) {
        return ty;
    }
    if expands_gadt_instances(ctx, env) {
        return expand_head_safe_traced(ctx, env, ty);
    }
    match expand_head_plain(ctx, env, ty, ExpandHeadMode::General) {
        Ok(expanded) => expanded,
        Err(clash) => clash.last_head(),
    }
}

/// [`expand_head`] where instances are traced. Out of line: few units have a
/// GADT, and `expand_head` is inlined into all its callers.
#[cold]
#[inline(never)]
fn expand_head_safe_traced(ctx: &TypeContext, env: &Env, ty: TypeExprRef) -> TypeExprRef {
    match expand_head_traced::<false>(ctx, env, ty, ExpandHeadMode::General) {
        Ok(expanded) => expanded,
        Err(_) => unreachable!("a safe expansion raises nothing"),
    }
}

/// OCaml `expand_head_unif` (compiler/ml/ctype.ml:1279-1280): `Err` for a
/// clash. Cost: one test for a type that is no constructor, else its
/// expansions.
#[inline]
pub(crate) fn expand_head_unif(
    ctx: &TypeContext,
    env: &Env,
    ty: TypeExprRef,
) -> Result<TypeExprRef, HeadClash> {
    let ty = ctx.repr(ty);
    if !has_constructor_head(ctx, ty) {
        return Ok(ty);
    }
    if expands_gadt_instances(ctx, env) {
        expand_head_traced::<true>(ctx, env, ty, ExpandHeadMode::Unify)
            .map_err(|clash| clash.into_clash(ctx))
    } else {
        expand_head_plain(ctx, env, ty, ExpandHeadMode::Unify)
    }
}

/// OCaml `expand_head_opt` (compiler/ml/ctype.ml:1328-1335): the type itself
/// when an expansion on the way clashes. Cost: that of [`expand_head_unif`].
#[inline]
pub(crate) fn expand_head_opt(ctx: &TypeContext, env: &Env, ty: TypeExprRef) -> TypeExprRef {
    let ty = ctx.repr(ty);
    if !has_constructor_head(ctx, ty) {
        return ty;
    }
    let expanded = if expands_gadt_instances(ctx, env) {
        expand_head_traced::<true>(ctx, env, ty, ExpandHeadMode::Optimize)
            .map_err(|clash| clash.into_clash(ctx))
    } else {
        expand_head_plain(ctx, env, ty, ExpandHeadMode::Optimize)
    };
    match expanded {
        Ok(expanded) => expanded,
        Err(clash) => clash.unexpanded(ctx, ty),
    }
}

// ============================================================================
// Subtyping
// ============================================================================

/// Check whether `ty1` is a subtype of `ty2`.
///
/// This mirrors the shape of OCaml `Ctype.subtype`: walk the two type
/// descriptors structurally, expanding safe abbreviations at the head and
/// accumulating the source/target pair for diagnostics. The Rust port does not
/// yet model OCaml's delayed constraint closure, so variable constraints are
/// forced immediately through ordinary unification.
fn primitive_coercion_path(path: &Path) -> bool {
    path.same(&crate::types::predef::path_string())
        || path.same(&crate::types::predef::path_int())
        || path.same(&crate::types::predef::path_float())
        || path.same(&crate::types::predef::path_bigint())
}

fn variant_runtime_configuration(
    ctx: &TypeContext,
    decl: &crate::types::TypeDeclaration,
) -> crate::types::VariantConfiguration {
    let mut configuration = decl
        .variant_layout_ref()
        .map(|layout_ref| ctx.variant_layout(layout_ref).configuration())
        .unwrap_or(crate::types::VariantConfiguration {
            unboxed: false,
            tag_name: None,
        });
    configuration.unboxed |= decl.type_representation == crate::types::TypeRepresentation::Unboxed;
    configuration
}

fn variant_configuration_issue(
    ctx: &TypeContext,
    decl1: &crate::types::TypeDeclaration,
    decl2: &crate::types::TypeDeclaration,
) -> Option<VariantConfigurationIssue> {
    let left = variant_runtime_configuration(ctx, decl1);
    let right = variant_runtime_configuration(ctx, decl2);
    let left_unboxed = left.unboxed;
    let right_unboxed = right.unboxed;
    if left_unboxed != right_unboxed {
        return Some(VariantConfigurationIssue::UnboxedConfigNotMatching {
            left_unboxed,
            right_unboxed,
        });
    }

    let left_tag = left.tag_name;
    let right_tag = right.tag_name;
    if left_tag != right_tag {
        return Some(VariantConfigurationIssue::TagNameNotMatching {
            left_tag,
            right_tag,
        });
    }

    None
}

fn subtype_type_kind(kind: &crate::types::TypeKind) -> SubtypeTypeKind {
    match kind {
        crate::types::TypeKind::TypeAbstract => SubtypeTypeKind::Abstract,
        crate::types::TypeKind::TypeRecord(_, _) => SubtypeTypeKind::Record,
        crate::types::TypeKind::TypeVariant(_, _) => SubtypeTypeKind::Variant,
        crate::types::TypeKind::TypeOpen => SubtypeTypeKind::Open,
    }
}

fn generic_private_abbrev(ctx: &TypeContext, env: &Env, path: &Path) -> bool {
    lookup_type_decl_for_path(ctx, env, path).is_some_and(|decl| {
        matches!(decl.type_kind, crate::types::TypeKind::TypeAbstract)
            && decl.type_private == PrivateFlag::Private
            && decl
                .type_manifest
                .is_some_and(|manifest| ctx.get_level(ctx.repr(manifest)) == GENERIC_LEVEL)
    })
}

fn type_expr_path_same(ctx: &TypeContext, ty: TypeExprRef, target_path: &Path) -> bool {
    matches!(
        &*ctx.get_desc(ctx.repr(ty)),
        TypeDesc::Tconstr { path, args, .. } if args.is_empty() && path.same(target_path)
    )
}

fn variant_constructor_as_payload(
    tag: &Option<crate::types::VariantLiteralTag>,
) -> Option<VariantConstructorAsPayload> {
    tag.as_ref().map(|tag| match tag {
        crate::types::VariantLiteralTag::String(_) => VariantConstructorAsPayload::String,
        crate::types::VariantLiteralTag::Int(_) => VariantConstructorAsPayload::Int,
        crate::types::VariantLiteralTag::Float(_) => VariantConstructorAsPayload::Float,
        crate::types::VariantLiteralTag::BigInt(_) => VariantConstructorAsPayload::BigInt,
        crate::types::VariantLiteralTag::Bool(_) => VariantConstructorAsPayload::Bool,
        crate::types::VariantLiteralTag::Null => VariantConstructorAsPayload::Null,
        crate::types::VariantLiteralTag::Undefined => VariantConstructorAsPayload::Undefined,
    })
}

/// variant_coercion.ml `variant_representation_matches`: the runtime
/// literals of `Variant_runtime.constructor_tag layout position`, compared
/// by value.
fn variant_representation_matches(
    layout1: &crate::types::VariantLayout,
    position1: usize,
    layout2: &crate::types::VariantLayout,
    position2: usize,
) -> bool {
    crate::types::variant_runtime::same_literal_value(
        layout1.constructor_tag(position1),
        layout2.constructor_tag(position2),
    )
}

fn variant_constructor_covers_primitive(
    ctx: &TypeContext,
    constructor: &crate::types::decl::ConstructorDeclaration,
    primitive_path: &Path,
) -> bool {
    match &constructor.cd_args {
        crate::types::decl::ConstructorArguments::CstrTuple(args) if args.len() == 1 => {
            type_expr_path_same(ctx, args[0], primitive_path)
        }
        _ => false,
    }
}

fn variant_constructor_matches_polyvariant_label(
    ctx: &TypeContext,
    constructor: &crate::types::decl::ConstructorDeclaration,
    tag: &Option<crate::types::VariantLiteralTag>,
    label: &str,
    unboxed: bool,
) -> bool {
    if let Some(crate::types::VariantLiteralTag::String(as_string)) = tag {
        return as_string == label;
    }
    if tag.is_some() {
        return false;
    }
    // variant_coercion.ml:266-268: in an unboxed variant, a constructor whose
    // one payload is a type constructor matches every value when that is
    // `string` and none otherwise; its name is not compared.
    if unboxed
        && let crate::types::decl::ConstructorArguments::CstrTuple(args) = &constructor.cd_args
        && let [arg] = args.as_slice()
        && let TypeDesc::Tconstr { path, .. } = &*ctx.get_desc(ctx.repr(*arg))
    {
        return path.same(&crate::types::predef::path_string());
    }
    constructor.cd_id.name() == label
}

fn can_coerce_polyvariant_to_variant(
    ctx: &TypeContext,
    row: &RowDesc,
    constructors: &[crate::types::decl::ConstructorDeclaration],
    unboxed: bool,
) -> bool {
    // OCaml compiler/ml/variant_coercion.ml:232-273 accepts only closed
    // payload-free polymorphic variant rows, then compares each row label with
    // the target variant constructor runtime representation. A field counts
    // only when the row holds `Rpresent None` itself (variant_coercion.ml:239):
    // a conjunction resolved to present through its link does not.
    row.row_fields.iter().all(|(label, field)| {
        matches!(field, RowField::Rpresent(None))
            && constructors.iter().any(|constructor| {
                variant_constructor_matches_polyvariant_label(
                    ctx,
                    constructor,
                    &constructor.cd_runtime_tag,
                    label,
                    unboxed,
                )
            })
    })
}

/// OCaml `Typeopt.is_base_type env ty base` (compiler/ml/typeopt.ml:170-173):
/// `scrape env ty`, which expands the head (private abbreviations included)
/// and takes the representation of an unboxed type, is a constructor of
/// `base`, with any arguments.
///
/// A target that is `base` itself answers with one load: `scrape` would copy
/// it and find `base` again. Any other target costs one `scrape_ty`, a copy of
/// the target and the expansion of its head.
fn target_is_base_type(ctx: &TypeContext, env: &Env, target: TypeExprRef, base: &Path) -> bool {
    let is_base = |ty: TypeExprRef| {
        matches!(
            &*ctx.get_desc(ctx.repr(ty)),
            TypeDesc::Tconstr { path, .. } if path.same(base)
        )
    };
    is_base(target) || is_base(crate::raw_lambda::typeopt::scrape_ty(ctx, env, target))
}

fn variant_row_is_subtype_of_primitive(
    ctx: &TypeContext,
    env: &Env,
    row: &RowDesc,
    target: TypeExprRef,
) -> bool {
    // OCaml compiler/core/matching_polyfill.ml:29-49 plugs
    // Ctype.variant_is_subtype at compiler/core/bs_conditional_initial.ml:34:
    // closed payload-free numeric rows coerce to int, and closed payload-free
    // nonnumeric rows coerce to string. It reads each field as the row holds
    // it: a conjunctive field (`Reither`) does not coerce, even when a later
    // unification resolved it to present through its link.
    let row = row_repr(ctx, row);
    if !row.row_closed {
        return false;
    }
    let mut numeric_row = None;
    for (label, field) in &row.row_fields {
        if !matches!(field, RowField::Rabsent | RowField::Rpresent(None)) {
            return false;
        }
        let numeric = crate::types::typecore::is_valid_hash_number(label);
        match numeric_row {
            Some(expected) if expected != numeric => return false,
            Some(_) => {}
            None => numeric_row = Some(numeric),
        }
    }
    match numeric_row {
        Some(true) => target_is_base_type(ctx, env, target, &crate::types::predef::path_int()),
        Some(false) => target_is_base_type(ctx, env, target, &crate::types::predef::path_string()),
        None => false,
    }
}

fn variant_runtime_representation_issues(
    ctx: &TypeContext,
    constructors: &[crate::types::decl::ConstructorDeclaration],
    target_path: &Path,
    unboxed: bool,
) -> Vec<VariantRuntimeRepresentationIssue> {
    constructors
        .iter()
        .filter_map(|constructor| {
            let constructor_name = constructor.cd_id.name().to_string();
            // variant_coercion.ml:59 `Cstr_tuple [{desc = Tconstr (p, [], _)}]
            // when unboxed`: one payload that is a constructor without
            // arguments, read as the declaration holds it. Any other payload
            // falls to `Cstr_tuple _` (line 109).
            let unboxed_payload = match &constructor.cd_args {
                crate::types::decl::ConstructorArguments::CstrTuple(args) if unboxed => {
                    match args.as_slice() {
                        [arg] => match &*ctx.get_desc(*arg) {
                            TypeDesc::Tconstr { path, args, .. } if args.is_empty() => Some(*path),
                            _ => None,
                        },
                        _ => None,
                    }
                }
                _ => None,
            };
            match &constructor.cd_args {
                crate::types::decl::ConstructorArguments::CstrTuple(_)
                    if let Some(payload_path) = unboxed_payload =>
                {
                    let matches_unboxed_payload = (target_path
                        .same(&crate::types::predef::path_string())
                        || target_path.same(&crate::types::predef::path_float())
                        || target_path.same(&crate::types::predef::path_bigint()))
                        && payload_path.same(target_path);
                    if matches_unboxed_payload {
                        None
                    } else {
                        Some(
                            VariantRuntimeRepresentationIssue::MismatchedUnboxedPayload {
                                constructor_name,
                                expected_typename: *target_path,
                            },
                        )
                    }
                }
                crate::types::decl::ConstructorArguments::CstrTuple(args) if args.is_empty() => {
                    // variant_coercion.ml: the messages name the declared `@as`.
                    let as_payload = variant_constructor_as_payload(&constructor.cd_runtime_tag);
                    let matches_as_payload = match as_payload {
                        None | Some(VariantConstructorAsPayload::String) => {
                            target_path.same(&crate::types::predef::path_string())
                        }
                        Some(VariantConstructorAsPayload::Int) => {
                            target_path.same(&crate::types::predef::path_int())
                        }
                        Some(VariantConstructorAsPayload::Float) => {
                            target_path.same(&crate::types::predef::path_float())
                        }
                        Some(VariantConstructorAsPayload::BigInt) => {
                            target_path.same(&crate::types::predef::path_bigint())
                        }
                        Some(
                            VariantConstructorAsPayload::Bool
                            | VariantConstructorAsPayload::Null
                            | VariantConstructorAsPayload::Undefined,
                        ) => {
                            return Some(
                                VariantRuntimeRepresentationIssue::AsPayloadNotEligibleForCoercion {
                                    constructor_name,
                                    expected_typename: *target_path,
                                    as_payload: as_payload.expect("matched Some payload"),
                                },
                            );
                        }
                    };
                    if matches_as_payload {
                        None
                    } else {
                        Some(VariantRuntimeRepresentationIssue::MismatchedAsPayload {
                            constructor_name,
                            expected_typename: *target_path,
                            as_payload,
                        })
                    }
                }
                crate::types::decl::ConstructorArguments::CstrTuple(_) => Some(
                    VariantRuntimeRepresentationIssue::CannotCoerceNonUnboxedWithPayload {
                        constructor_name,
                        expected_typename: *target_path,
                    },
                ),
                crate::types::decl::ConstructorArguments::CstrRecord(_) => Some(
                    VariantRuntimeRepresentationIssue::InlineRecordCannotBeCoerced {
                        constructor_name,
                    },
                ),
            }
        })
        .collect()
}

/// A constraint collected by `subtype_rec`: OCaml's
/// `(trace, t1, t2, univar_pairs, ctx)` (ctype.ml:3435-3897). The trace is
/// kept outermost first, i.e. OCaml's `List.rev trace`.
#[derive(Debug, Clone)]
pub struct SubtypeConstraint {
    trace: Vec<TypePair>,
    t1: TypeExprRef,
    t2: TypeExprRef,
    univar_pairs: Vec<UnivarPairEntry>,
    context: Option<SubtypeContext>,
}

/// The constraint set built by [`subtype`]; [`force_subtype`] enforces it.
/// `univar_slots` are the slots the constraints' `univar_pairs` share
/// (OCaml's `type_expr option ref`s).
#[derive(Debug, Clone, Default)]
pub struct SubtypeConstraints {
    cstrs: Vec<SubtypeConstraint>,
    univar_slots: Vec<Option<TypeExprRef>>,
}

/// The constraint accumulator threaded through `subtype_rec`, with OCaml's
/// global `univar_pairs` at the current point.
#[derive(Debug, Clone, Default)]
struct SubtypeAcc {
    cstrs: Vec<SubtypeConstraint>,
    univar_pairs: Vec<UnivarPairEntry>,
    univar_slots: Vec<Option<TypeExprRef>>,
    /// OCaml's global is `univar_pairs[univar_floor..]` (see
    /// [`forget_univar_pairs`]).
    univar_floor: usize,
}

impl SubtypeAcc {
    /// An empty accumulator at the same `univar_pairs`.
    fn child(&self) -> SubtypeAcc {
        SubtypeAcc {
            cstrs: Vec::new(),
            univar_pairs: self.univar_pairs.clone(),
            univar_slots: self.univar_slots.clone(),
            univar_floor: self.univar_floor,
        }
    }

    /// OCaml's global `univar_pairs` at the current point.
    fn visible_univar_pairs(&self) -> &[UnivarPairEntry] {
        &self.univar_pairs[self.univar_floor..]
    }
}

impl std::ops::Deref for SubtypeAcc {
    type Target = Vec<SubtypeConstraint>;
    fn deref(&self) -> &Self::Target {
        &self.cstrs
    }
}

impl std::ops::DerefMut for SubtypeAcc {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.cstrs
    }
}

/// ctype.ml `change`: how `build_subtype` changed a type.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum SubtypeChange {
    Unchanged,
    Changed,
}

/// The state threaded through ctype.ml `build_subtype`: the `warn` flag
/// (whether double coercion might do better).
struct BuildSubtype<'a, 'e> {
    ctx: &'a TypeContext,
    env: &'e Env,
    warn: bool,
}

/// ctype.ml `pred_expand`.
fn pred_expand(n: i32) -> i32 {
    if n % 2 == 0 && n > 0 { n - 1 } else { n }
}

/// ctype.ml `pred_enlarge`.
fn pred_enlarge(n: i32) -> i32 {
    if n % 2 == 1 { n - 1 } else { n }
}

impl BuildSubtype<'_, '_> {
    /// ctype.ml `filter_visited`.
    fn filter_visited(&self, visited: &[TypeExprRef]) -> Vec<TypeExprRef> {
        let start = visited
            .iter()
            .position(|t| {
                matches!(
                    &*self.ctx.get_desc(*t),
                    TypeDesc::Tobject { .. } | TypeDesc::Tvariant(_)
                )
            })
            .unwrap_or(visited.len());
        visited[start..].to_vec()
    }

    /// ctype.ml `memq_warn`.
    fn memq_warn(&mut self, t: TypeExprRef, visited: &[TypeExprRef]) -> bool {
        if visited.contains(&t) {
            self.warn = true;
            true
        } else {
            false
        }
    }

    /// ctype.ml `safe_abbrev`.
    fn safe_abbrev(&self, ty: TypeExprRef) -> bool {
        let snap = self.ctx.snapshot_type_state();
        if try_expand_head(self.ctx, self.env, ty).is_some() {
            true
        } else {
            self.ctx.restore_type_state(snap);
            false
        }
    }

    /// ctype.ml `has_constr_row'`.
    fn has_constr_row_expanded(&self, t: TypeExprRef) -> bool {
        try_expand_head(self.ctx, self.env, t).is_some_and(|t| btype::has_constr_row(self.ctx, t))
    }

    /// ctype.ml `build_subtype env visited loops posi level t`. Rust has no
    /// positive loops to reproduce (`loops` is always empty in
    /// `enlarge_type`).
    fn build(
        &mut self,
        visited: &[TypeExprRef],
        posi: bool,
        level: i32,
        t: TypeExprRef,
    ) -> (TypeExprRef, SubtypeChange) {
        let ctx = self.ctx;
        let t = ctx.repr(t);
        let desc = *ctx.get_desc(t);
        match desc {
            TypeDesc::Tvar(..) => (t, SubtypeChange::Unchanged),
            TypeDesc::Tarrow { args, ret } => {
                if self.memq_warn(t, visited) {
                    return (t, SubtypeChange::Unchanged);
                }
                let mut visited = visited.to_vec();
                visited.insert(0, t);
                let params: Vec<_> = ctx
                    .type_args(args)
                    .iter()
                    .map(|arg| {
                        let (t1, c1) = self.build(&visited, !posi, level, arg.typ);
                        let mut arg = arg;
                        arg.typ = t1;
                        (arg, c1)
                    })
                    .collect();
                let (t2, c2) = self.build(&visited, posi, level, ret);
                let c = params.iter().fold(c2, |acc, (_, c1)| acc.max(*c1));
                if c > SubtypeChange::Unchanged {
                    let args = ctx.new_type_args_from(params.into_iter().map(|(arg, _)| arg));
                    (ctx.new_type(TypeDesc::Tarrow { args, ret: t2 }), c)
                } else {
                    (t, SubtypeChange::Unchanged)
                }
            }
            TypeDesc::Ttuple(tlist) => {
                if self.memq_warn(t, visited) {
                    return (t, SubtypeChange::Unchanged);
                }
                let mut visited = visited.to_vec();
                visited.insert(0, t);
                let tlist2: Vec<_> = ctx
                    .type_list(tlist)
                    .iter()
                    .map(|t| self.build(&visited, posi, level, t))
                    .collect();
                let c = tlist2
                    .iter()
                    .fold(SubtypeChange::Unchanged, |acc, (_, c)| acc.max(*c));
                if c > SubtypeChange::Unchanged {
                    (
                        ctx.new_tuple(tlist2.into_iter().map(|(t, _)| t).collect()),
                        c,
                    )
                } else {
                    (t, SubtypeChange::Unchanged)
                }
            }
            TypeDesc::Tconstr { ref path, .. }
                if level > 0
                    && generic_abbrev(ctx, self.env, path)
                    && self.safe_abbrev(t)
                    && !self.has_constr_row_expanded(t) =>
            {
                let expanded = try_expand_head(ctx, self.env, t).expect("safe_abbrev");
                let t1 = ctx.repr(expanded);
                let (t2, c) = self.build(visited, posi, pred_expand(level), t1);
                if c > SubtypeChange::Unchanged {
                    (t2, c)
                } else {
                    (t, SubtypeChange::Unchanged)
                }
            }
            TypeDesc::Tconstr { path, args, .. } => {
                // Must check recursion on constructors, since we do not
                // always expand them.
                if self.memq_warn(t, visited) {
                    return (t, SubtypeChange::Unchanged);
                }
                let mut visited = visited.to_vec();
                visited.insert(0, t);
                let Some(decl) = lookup_type_decl_for_path(ctx, self.env, &path) else {
                    return (t, SubtypeChange::Unchanged);
                };
                let variance = decl.type_variance.clone();
                if level == 0
                    && generic_abbrev(ctx, self.env, &path)
                    && self.safe_abbrev(t)
                    && !self.has_constr_row_expanded(t)
                {
                    self.warn = true;
                }
                let tl2: Vec<_> = variance
                    .iter()
                    .zip(ctx.type_list(args).iter())
                    .map(|(v, t)| {
                        let (co, cn) = v.get_upper();
                        if cn {
                            if co {
                                (t, SubtypeChange::Unchanged)
                            } else {
                                self.build(&visited, !posi, level, t)
                            }
                        } else if co {
                            self.build(&visited, posi, level, t)
                        } else {
                            (ctx.new_var(None), SubtypeChange::Changed)
                        }
                    })
                    .collect();
                let c = tl2
                    .iter()
                    .fold(SubtypeChange::Unchanged, |acc, (_, c)| acc.max(*c));
                if c > SubtypeChange::Unchanged {
                    (
                        ctx.new_constr(path, tl2.into_iter().map(|(t, _)| t).collect()),
                        c,
                    )
                } else {
                    (t, SubtypeChange::Unchanged)
                }
            }
            TypeDesc::Tvariant(row) => {
                let row = btype::row_repr(ctx, &ctx.row_desc(row));
                if self.memq_warn(t, visited) || !btype::static_row(ctx, &row) {
                    return (t, SubtypeChange::Unchanged);
                }
                let level2 = pred_enlarge(level);
                let mut visited = if level2 < level {
                    Vec::new()
                } else {
                    self.filter_visited(visited)
                };
                visited.insert(0, t);
                // `filter_row_fields false`: drop absent fields.
                let fields: Vec<_> = row
                    .row_fields
                    .iter()
                    .filter(|(_, f)| !btype::row_field_is_absent(ctx, f))
                    .cloned()
                    .collect();
                let fields: Vec<_> = fields
                    .into_iter()
                    .map(|(l, f)| match btype::row_field_repr(ctx, &f) {
                        RowField::Rpresent(None) => {
                            if posi {
                                (
                                    (
                                        l,
                                        RowField::Reither {
                                            constant: true,
                                            types: Vec::new(),
                                            matched: false,
                                            link: ctx.alloc_row_field(None),
                                        },
                                    ),
                                    SubtypeChange::Unchanged,
                                )
                            } else {
                                ((l, f), SubtypeChange::Unchanged)
                            }
                        }
                        RowField::Rpresent(Some(t)) => {
                            let (t2, c) = self.build(&visited, posi, level2, t);
                            let f = if posi && level > 0 {
                                RowField::Reither {
                                    constant: false,
                                    types: vec![t2],
                                    matched: false,
                                    link: ctx.alloc_row_field(None),
                                }
                            } else {
                                RowField::Rpresent(Some(t2))
                            };
                            ((l, f), c)
                        }
                        _ => unreachable!("build_subtype: non-static row field"),
                    })
                    .collect();
                let c = fields
                    .iter()
                    .fold(SubtypeChange::Unchanged, |acc, (_, c)| acc.max(*c));
                let row = RowDesc {
                    row_fields: fields
                        .into_iter()
                        .map(|(f, _)| f)
                        .collect::<Vec<_>>()
                        .into(),
                    row_more: ctx.new_var(None),
                    row_closed: posi,
                    row_fixed: false,
                    row_name: if c > SubtypeChange::Unchanged {
                        None
                    } else {
                        row.row_name.clone()
                    },
                };
                (ctx.new_variant(row), SubtypeChange::Changed)
            }
            TypeDesc::Tobject { fields: t1 } => {
                if self.memq_warn(t, visited) || object_row_is_structurally_open(ctx, t1) {
                    return (t, SubtypeChange::Unchanged);
                }
                let level2 = pred_enlarge(level);
                let mut visited = if level2 < level {
                    Vec::new()
                } else {
                    self.filter_visited(visited)
                };
                visited.insert(0, t);
                let (t2, c) = self.build(&visited, posi, level2, t1);
                if c > SubtypeChange::Unchanged {
                    (ctx.new_type(TypeDesc::Tobject { fields: t2 }), c)
                } else {
                    (t, SubtypeChange::Unchanged)
                }
            }
            TypeDesc::Tfield {
                name,
                mutability,
                typ: t1,
                rest: t2,
            } => {
                let flag = ctx.mutability_repr(mutability);
                let (t1b, c1) = match flag {
                    // Do not enlarge a mutable field's type. The unification
                    // performed after enlargement will then require the
                    // source and target field types to be equivalent.
                    crate::types::asttypes::MutableFlag::Mutable => (t1, SubtypeChange::Unchanged),
                    crate::types::asttypes::MutableFlag::Immutable => {
                        self.build(visited, posi, level, t1)
                    }
                };
                let (t2b, c2) = self.build(visited, posi, level, t2);
                let c = c1.max(c2);
                if c > SubtypeChange::Unchanged {
                    // The enlarged type is an approximation, not a view of the
                    // declared type: it gets its own unlinked cell.
                    (
                        ctx.new_type(TypeDesc::Tfield {
                            name,
                            mutability: ctx.alloc_mutability(
                                crate::types::type_expr::FieldMutability::Value(flag),
                            ),
                            typ: t1b,
                            rest: t2b,
                        }),
                        c,
                    )
                } else {
                    (t, SubtypeChange::Unchanged)
                }
            }
            TypeDesc::Tnil => {
                if posi {
                    (ctx.new_var(None), SubtypeChange::Changed)
                } else {
                    self.warn = true;
                    (t, SubtypeChange::Unchanged)
                }
            }
            TypeDesc::Tsubst(_) | TypeDesc::Tlink(_) => unreachable!("build_subtype"),
            TypeDesc::Tpoly { body, vars } => {
                let (t1, c) = self.build(visited, posi, level, body);
                if c > SubtypeChange::Unchanged {
                    (ctx.new_type(TypeDesc::Tpoly { body: t1, vars }), c)
                } else {
                    (t, SubtypeChange::Unchanged)
                }
            }
            TypeDesc::Tunivar(..) | TypeDesc::Tpackage { .. } => (t, SubtypeChange::Unchanged),
        }
    }
}

/// ctype.ml `enlarge_type env ty`: a supertype approximation of `ty` and
/// whether double coercion might do better.
pub fn enlarge_type(ctx: &TypeContext, env: &Env, ty: TypeExprRef) -> (TypeExprRef, bool) {
    let mut builder = BuildSubtype {
        ctx,
        env,
        warn: false,
    };
    // `level = 4` allows 2 expansions involving objects/variants.
    let (ty, _) = builder.build(&[], true, 4, ty);
    (ty, builder.warn)
}

/// OCaml `Ctype.subtype env ty1 ty2` (ctype.ml:3905-3923): build the
/// constraint set, raising only the structural errors `subtype_rec` raises
/// directly. The returned constraints are enforced by [`force_subtype`], the
/// closure OCaml returns.
pub fn subtype(
    ctx: &TypeContext,
    env: &Env,
    ty1: TypeExprRef,
    ty2: TypeExprRef,
) -> TypeResult<SubtypeConstraints> {
    let mut subtypes = HashSet::new();
    let mut cstrs = SubtypeAcc::default();
    subtype_rec(ctx, env, &mut subtypes, &[(ty1, ty2)], ty1, ty2, &mut cstrs)?;
    Ok(SubtypeConstraints {
        cstrs: cstrs.cstrs,
        univar_slots: cstrs.univar_slots,
    })
}

/// The closure returned by OCaml `Ctype.subtype`: unify each constraint in
/// registration order (`List.rev cstrs`); a failure raises
/// `Subtype (expand_trace env (List.rev trace0), List.tl (List.tl trace), ctx)`.
pub fn force_subtype(ctx: &TypeContext, env: &Env, cstrs: SubtypeConstraints) -> TypeResult<()> {
    let mut univar_slots = cstrs.univar_slots;
    for cstr in cstrs.cstrs {
        // ctype.ml `unify_pairs (ref env) t1 t2 pairs`.
        let mut unify_state = UnifyState::new();
        unify_state.set_env(env);
        unify_state.univar_pairs = cstr.univar_pairs;
        unify_state.univar_slots = std::mem::take(&mut univar_slots);
        let result = unify(ctx, &mut unify_state, cstr.t1, cstr.t2);
        univar_slots = std::mem::take(&mut unify_state.univar_slots);
        if let Err(err) = result {
            let trace = match err {
                TypeError::Unify(trace) => trace,
                _ => Vec::new(),
            };
            record_trace_expansions(ctx, env, &cstr.trace);
            // Rust traces hold one pair per level; OCaml's expanded trace has
            // two entries per level, so `List.tl (List.tl trace)` drops one.
            let trace2 = trace.get(1..).map(<[TypePair]>::to_vec).unwrap_or_default();
            return Err(TypeError::Subtype {
                trace: cstr.trace,
                trace2,
                context: cstr.context,
            });
        }
    }
    Ok(())
}

/// `subtype env ty1 ty2 ()`: build and enforce the constraints at once.
pub fn subtype_now(
    ctx: &TypeContext,
    env: &Env,
    ty1: TypeExprRef,
    ty2: TypeExprRef,
) -> TypeResult<()> {
    let cstrs = subtype(ctx, env, ty1, ty2)?;
    force_subtype(ctx, env, cstrs)
}

/// OCaml `subtype_error env trace` (ctype.ml:3427-3428).
fn subtype_error(ctx: &TypeContext, env: &Env, trace: &[TypePair]) -> TypeError {
    record_trace_expansions(ctx, env, trace);
    TypeError::Subtype {
        trace: trace.to_vec(),
        trace2: Vec::new(),
        context: None,
    }
}

fn push_subtype_cstr(
    cstrs: &mut SubtypeAcc,
    trace: &[TypePair],
    t1: TypeExprRef,
    t2: TypeExprRef,
    context: Option<SubtypeContext>,
) {
    let univar_pairs = cstrs.visible_univar_pairs().to_vec();
    cstrs.push(SubtypeConstraint {
        trace: trace.to_vec(),
        t1,
        t2,
        univar_pairs,
        context,
    });
}

fn with_trace(trace: &[TypePair], t1: TypeExprRef, t2: TypeExprRef) -> Vec<TypePair> {
    let mut trace = trace.to_vec();
    trace.push((t1, t2));
    trace
}

/// OCaml `generic_abbrev env path` (ctype.ml:1317-1321), through
/// `Env.find_type_expansion` (env.ml:830-838).
fn generic_abbrev(ctx: &TypeContext, env: &Env, path: &Path) -> bool {
    lookup_type_decl_for_path(ctx, env, path).is_some_and(|decl| {
        decl.type_manifest.is_some_and(|body| {
            (decl.type_private == PrivateFlag::Public
                || !matches!(decl.type_kind, crate::types::TypeKind::TypeAbstract)
                || btype::has_constr_row(ctx, body))
                && ctx.get_level(ctx.repr(body)) == GENERIC_LEVEL
        })
    })
}

/// OCaml `extract_concrete_typedecl env ty` (ctype.ml:1249-1261):
/// `(p, p', decl)` for the path of `ty` and the first non-abstract
/// declaration its expansion reaches.
pub(crate) fn extract_concrete_typedecl(
    ctx: &TypeContext,
    env: &Env,
    ty: TypeExprRef,
) -> Option<(Path, Path, crate::types::TypeDeclaration)> {
    let ty = ctx.repr(ty);
    let path = match &*ctx.get_desc(ty) {
        TypeDesc::Tconstr { path, .. } => *path,
        _ => return None,
    };
    let decl = lookup_type_decl_for_path(ctx, env, &path)?;
    if !matches!(decl.type_kind, crate::types::TypeKind::TypeAbstract) {
        return Some((path, path, decl.into_owned()));
    }
    let expanded = try_expand_head(ctx, env, ty)?;
    let (_, concrete, decl) = extract_concrete_typedecl(ctx, env, expanded)?;
    Some((path, concrete, decl))
}

/// `Variant_coercion.is_bool_or_unit` (variant_coercion.ml:22-26): `bool`
/// and `unit` are declared as variants, but their values are `true`, `false`
/// and `undefined` at runtime, not what a declared variant's constructors
/// compile to, so no variant coercion or spread applies to them.
pub(crate) fn is_bool_or_unit(path: &Path) -> bool {
    path.same(&crate::types::predef::path_bool())
        || path.same(&crate::types::predef::path_unit())
}

/// `Variant_coercion.can_try_coerce_variant_to_primitive`
/// (variant_coercion.ml:125-140): the concrete variant path, constructors,
/// layout and unboxed flag of a parameterless variant other than `bool` and
/// `unit`.
fn can_try_coerce_variant_to_primitive_opt(
    ctx: &TypeContext,
    concrete: Option<(Path, Path, crate::types::TypeDeclaration)>,
) -> Option<(Path, Vec<crate::types::decl::ConstructorDeclaration>, bool)> {
    let (_, path, decl) = concrete?;
    match &decl.type_kind {
        crate::types::TypeKind::TypeVariant(constructors, _)
            if decl.type_params.is_empty() && !is_bool_or_unit(&path) =>
        {
            let unboxed = variant_runtime_configuration(ctx, &decl).unboxed;
            Some((path, constructors.to_vec(), unboxed))
        }
        _ => None,
    }
}

/// `Variant_coercion.can_try_coerce_polyvariant_to_variant`
/// (variant_coercion.ml:275-279): whether a closed polymorphic variant may
/// coerce to this concrete declaration, a variant other than `bool` and `unit`.
fn can_try_coerce_polyvariant_to_variant(
    concrete: Option<(Path, Path, crate::types::TypeDeclaration)>,
) -> bool {
    matches!(
        concrete,
        Some((_, path, decl))
            if matches!(decl.type_kind, crate::types::TypeKind::TypeVariant(..))
                && !is_bool_or_unit(&path)
    )
}

/// OCaml `coerces_into_private_type env t1 t2` (ctype.ml:3504-3516):
/// whether `t2` is a private record or variant that `t1`, another type,
/// would be coerced into.
fn coerces_into_private_type(
    ctx: &TypeContext,
    env: &Env,
    t1: TypeExprRef,
    t2: TypeExprRef,
) -> bool {
    match extract_concrete_typedecl(ctx, env, t2) {
        Some((p2, _, decl))
            if decl.type_private == PrivateFlag::Private
                && matches!(
                    decl.type_kind,
                    crate::types::TypeKind::TypeRecord(..)
                        | crate::types::TypeKind::TypeVariant(..)
                ) =>
        {
            match extract_concrete_typedecl(ctx, env, t1) {
                Some((p1, _, _)) => !p1.same(&p2),
                None => true,
            }
        }
        Some(_) | None => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn subtype_rec(
    ctx: &TypeContext,
    env: &Env,
    subtypes: &mut HashSet<(TypeExprRef, TypeExprRef)>,
    trace: &[TypePair],
    t1: TypeExprRef,
    t2: TypeExprRef,
    cstrs: &mut SubtypeAcc,
) -> TypeResult<()> {
    let t1 = ctx.repr(t1);
    let t2 = ctx.repr(t2);
    if t1 == t2 || !subtypes.insert((t1, t2)) {
        return Ok(());
    }
    let desc1 = *ctx.get_desc(t1);
    let desc2 = *ctx.get_desc(t2);
    match (&desc1, &desc2) {
        (TypeDesc::Tvar(..), _) | (_, TypeDesc::Tvar(..)) => {
            push_subtype_cstr(cstrs, trace, t1, t2, None);
            Ok(())
        }
        (
            TypeDesc::Tarrow {
                args: args1,
                ret: ret1,
            },
            TypeDesc::Tarrow {
                args: args2,
                ret: ret2,
            },
        ) if args1.len() == args2.len()
            && ctx
                .type_args(args1)
                .iter()
                .zip(ctx.type_args(args2).iter())
                .all(|(a1, a2)| a1.label().same_label(a2.label())) =>
        {
            for (a1, a2) in ctx.type_args(args1).iter().zip(ctx.type_args(args2).iter()) {
                subtype_rec(
                    ctx,
                    env,
                    subtypes,
                    &with_trace(trace, a2.typ, a1.typ),
                    a2.typ,
                    a1.typ,
                    cstrs,
                )?;
            }
            subtype_rec(
                ctx,
                env,
                subtypes,
                &with_trace(trace, *ret1, *ret2),
                *ret1,
                *ret2,
                cstrs,
            )
        }
        (TypeDesc::Ttuple(tl1), TypeDesc::Ttuple(tl2)) => subtype_list(
            ctx,
            env,
            subtypes,
            trace,
            ctx.type_list(tl1),
            ctx.type_list(tl2),
            cstrs,
        ),
        (
            TypeDesc::Tconstr {
                path: p1, args: a1, ..
            },
            TypeDesc::Tconstr {
                path: p2, args: a2, ..
            },
        ) if a1.is_empty() && a2.is_empty() && p1.same(p2) => Ok(()),
        (TypeDesc::Tconstr { path: p1, .. }, _)
            if generic_abbrev(ctx, env, p1) && try_expand_head(ctx, env, t1).is_some() =>
        {
            let expanded = try_expand_head(ctx, env, t1).expect("checked by safe_abbrev");
            subtype_rec(ctx, env, subtypes, trace, expanded, t2, cstrs)
        }
        (_, TypeDesc::Tconstr { path: p2, .. })
            if generic_abbrev(ctx, env, p2) && try_expand_head(ctx, env, t2).is_some() =>
        {
            let expanded = try_expand_head(ctx, env, t2).expect("checked by safe_abbrev");
            subtype_rec(ctx, env, subtypes, trace, t1, expanded, cstrs)
        }
        (
            TypeDesc::Tconstr {
                path: p1,
                args: tl1,
                ..
            },
            TypeDesc::Tconstr {
                path: p2,
                args: tl2,
                ..
            },
        ) if p1.same(p2) => {
            let Some(decl) = lookup_type_decl_for_path(ctx, env, p1) else {
                push_subtype_cstr(cstrs, trace, t1, t2, None);
                return Ok(());
            };
            for (variance, (a1, a2)) in decl
                .type_variance
                .iter()
                .zip(ctx.type_list(tl1).iter().zip(ctx.type_list(tl2).iter()))
            {
                let (co, cn) = variance.get_upper();
                if co && cn {
                    // Invariant argument: check both ways.
                    let mut forward = cstrs.child();
                    subtype_rec(
                        ctx,
                        env,
                        subtypes,
                        &with_trace(trace, a1, a2),
                        a1,
                        a2,
                        &mut forward,
                    )?;
                    // OCaml's walks share one `univar_pairs`: what a child
                    // forgot stays forgotten here.
                    cstrs.univar_floor = forward.univar_floor;
                    let mut backward = cstrs.child();
                    let both_empty = forward.is_empty() && {
                        subtype_rec(
                            ctx,
                            env,
                            subtypes,
                            &with_trace(trace, a2, a1),
                            a2,
                            a1,
                            &mut backward,
                        )?;
                        cstrs.univar_floor = backward.univar_floor;
                        backward.is_empty()
                    };
                    if !both_empty {
                        let tuple1 = ctx.alloc_type_at_level(
                            TypeDesc::Ttuple(ctx.new_type_list(&[a1])),
                            ctx.get_level(a1),
                        );
                        let tuple2 = ctx.alloc_type_at_level(
                            TypeDesc::Ttuple(ctx.new_type_list(&[a2])),
                            ctx.get_level(a2),
                        );
                        push_subtype_cstr(cstrs, trace, tuple1, tuple2, None);
                    }
                } else if co {
                    subtype_rec(
                        ctx,
                        env,
                        subtypes,
                        &with_trace(trace, a1, a2),
                        a1,
                        a2,
                        cstrs,
                    )?;
                } else if cn {
                    subtype_rec(
                        ctx,
                        env,
                        subtypes,
                        &with_trace(trace, a2, a1),
                        a2,
                        a1,
                        cstrs,
                    )?;
                }
            }
            Ok(())
        }
        (TypeDesc::Tconstr { path: p1, .. }, _) if generic_private_abbrev(ctx, env, p1) => {
            match expand_abbrev_opt_once(ctx, env, t1, Clash::Undo).unwrap_or(None) {
                Some(expanded) => subtype_rec(ctx, env, subtypes, trace, expanded, t2, cstrs),
                None => {
                    push_subtype_cstr(cstrs, trace, t1, t2, None);
                    Ok(())
                }
            }
        }
        (_, TypeDesc::Tconstr { .. }) if coerces_into_private_type(ctx, env, t1, t2) => {
            // Only the module defining a private record or variant builds its
            // values; a coercion from another type would build one anywhere
            // (ctype.ml:3582-3595).
            let (typename, _, _) =
                extract_concrete_typedecl(ctx, env, t2).expect("checked by the guard");
            push_subtype_cstr(
                cstrs,
                trace,
                t1,
                t2,
                Some(SubtypeContext::CoercionIntoPrivateType { typename }),
            );
            Ok(())
        }
        (
            TypeDesc::Tconstr {
                path: p1, args: a1, ..
            },
            TypeDesc::Tconstr {
                path: p2, args: a2, ..
            },
        ) if a1.is_empty()
            && a2.is_empty()
            && p1.same(&crate::types::predef::path_int())
            && p2.same(&crate::types::predef::path_float()) =>
        {
            // Int can always be coerced to float.
            Ok(())
        }
        (TypeDesc::Tconstr { path, args: a1, .. }, TypeDesc::Tconstr { args: a2, .. })
            if a1.is_empty()
                && a2.is_empty()
                && primitive_coercion_path(path)
                && can_try_coerce_variant_to_primitive_opt(
                    ctx,
                    extract_concrete_typedecl(ctx, env, t2),
                )
                .is_some() =>
        {
            // Primitive to an eligible unboxed variant.
            let (p, constructors, unboxed) = can_try_coerce_variant_to_primitive_opt(
                ctx,
                extract_concrete_typedecl(ctx, env, t2),
            )
            .expect("checked above");
            if !unboxed {
                push_subtype_cstr(
                    cstrs,
                    trace,
                    t1,
                    t2,
                    Some(SubtypeContext::CoercionTargetVariantNotUnboxed {
                        variant_name: p,
                        primitive: *path,
                    }),
                );
            } else if !constructors
                .iter()
                .any(|constructor| variant_constructor_covers_primitive(ctx, constructor, path))
            {
                push_subtype_cstr(
                    cstrs,
                    trace,
                    t1,
                    t2,
                    Some(SubtypeContext::CoercionTargetVariantDoesNotCoverType {
                        variant_name: p,
                        primitive: *path,
                    }),
                );
            }
            Ok(())
        }
        (TypeDesc::Tconstr { args: a1, .. }, TypeDesc::Tconstr { path, args: a2, .. })
            if a1.is_empty()
                && a2.is_empty()
                && primitive_coercion_path(path)
                && can_try_coerce_variant_to_primitive_opt(
                    ctx,
                    extract_concrete_typedecl(ctx, env, t1),
                )
                .is_some() =>
        {
            // Variant to a primitive.
            let (p, constructors, unboxed) = can_try_coerce_variant_to_primitive_opt(
                ctx,
                extract_concrete_typedecl(ctx, env, t1),
            )
            .expect("checked above");
            let issues = variant_runtime_representation_issues(ctx, &constructors, path, unboxed);
            if !issues.is_empty() {
                push_subtype_cstr(
                    cstrs,
                    trace,
                    t1,
                    t2,
                    Some(
                        SubtypeContext::VariantConstructorRuntimeRepresentationMismatch {
                            variant_name: p,
                            issues,
                        },
                    ),
                );
            }
            Ok(())
        }
        (TypeDesc::Tconstr { args: a1, .. }, TypeDesc::Tconstr { args: a2, .. })
            if a1.is_empty() && a2.is_empty() =>
        {
            subtype_concrete_typedecls(ctx, env, subtypes, trace, t1, t2, cstrs)
        }
        (TypeDesc::Tobject { fields: f1, .. }, TypeDesc::Tobject { fields: f2, .. })
            if matches!(
                &*ctx.borrow_desc(object_row_of_fields(ctx, *f1)),
                TypeDesc::Tvar(..)
            ) && matches!(
                &*ctx.borrow_desc(object_row_of_fields(ctx, *f2)),
                TypeDesc::Tvar(..)
            ) =>
        {
            // Same row variable implies same object.
            push_subtype_cstr(cstrs, trace, t1, t2, None);
            Ok(())
        }
        (TypeDesc::Tobject { fields: f1, .. }, TypeDesc::Tobject { fields: f2, .. }) => {
            subtype_fields(ctx, env, subtypes, trace, *f1, *f2, cstrs)
        }
        (TypeDesc::Tvariant(row1), TypeDesc::Tvariant(row2)) => {
            let mut row_cstrs = cstrs.clone();
            match subtype_row(
                ctx,
                env,
                subtypes,
                trace,
                &ctx.row_desc(row1),
                &ctx.row_desc(row2),
                &mut row_cstrs,
            )? {
                true => *cstrs = row_cstrs,
                // ctype.ml:4035-4038: `Exit` leaves OCaml's one global as
                // the walk of the rows left it.
                false => {
                    cstrs.univar_floor = row_cstrs.univar_floor;
                    push_subtype_cstr(cstrs, trace, t1, t2, None)
                }
            }
            Ok(())
        }
        (TypeDesc::Tvariant(row), TypeDesc::Tconstr { args, .. })
            if ctx.row_desc(row).row_closed
                && args.is_empty()
                && can_try_coerce_polyvariant_to_variant(extract_concrete_typedecl(ctx, env, t2)) =>
        {
            // Polymorphic variant to variant. OCaml matches the row as the
            // type holds it, without `row_repr` (ctype.ml:4039): a row whose
            // `row_more` a unification linked to a closed row is open here.
            let row = ctx.row_desc(row);
            if let Some((_, _, decl)) = extract_concrete_typedecl(ctx, env, t2)
                && let crate::types::TypeKind::TypeVariant(constructors, _) = &decl.type_kind
                && can_coerce_polyvariant_to_variant(
                    ctx,
                    &row,
                    constructors,
                    variant_runtime_configuration(ctx, &decl).unboxed,
                )
            {
                return Ok(());
            }
            push_subtype_cstr(cstrs, trace, t1, t2, None);
            Ok(())
        }
        (TypeDesc::Tvariant(row), _)
            if variant_row_is_subtype_of_primitive(ctx, env, &ctx.row_desc(row), t2) =>
        {
            Ok(())
        }
        (
            TypeDesc::Tpoly {
                body: u1,
                vars: tl1,
            },
            TypeDesc::Tpoly {
                body: u2,
                vars: tl2,
            },
        ) if tl1.is_empty() && tl2.is_empty() => {
            subtype_rec(ctx, env, subtypes, trace, *u1, *u2, cstrs)
        }
        (
            TypeDesc::Tpoly {
                body: u1,
                vars: tl1,
            },
            TypeDesc::Tpoly {
                body: u2,
                vars: tl2,
            },
        ) if tl2.is_empty() => {
            let (_, u1) = instance_poly(ctx, false, false, ctx.type_list(tl1), *u1);
            subtype_rec(ctx, env, subtypes, trace, u1, *u2, cstrs)
        }
        (
            TypeDesc::Tpoly {
                body: u1,
                vars: tl1,
            },
            TypeDesc::Tpoly {
                body: u2,
                vars: tl2,
            },
        ) => {
            // ctype.ml: `try enter_poly env univar_pairs u1 tl1 u2 tl2 (fun t1
            // t2 -> subtype_rec env trace t1 t2 cstrs) with Unify _ -> (trace,
            // t1, t2, !univar_pairs, None) :: cstrs`.
            let (u1, u2) = (*u1, *u2);
            let tl1: Vec<_> = ctx.type_list(tl1).iter().map(|t| ctx.repr(t)).collect();
            let tl2: Vec<_> = ctx.type_list(tl2).iter().map(|t| ctx.repr(t)).collect();
            let old_univars = cstrs.visible_univar_pairs();
            let known: HashSet<TypeExprRef> = old_univars
                .iter()
                .flat_map(|(cl, _)| cl.iter().map(|(t, _)| ctx.repr(*t)))
                .collect();
            if (tl1.iter().any(|t| known.contains(t))
                && mcomp_univars_escape(ctx, env, old_univars, &tl1, u2, &tl2))
                || (tl2.iter().any(|t| known.contains(t))
                    && mcomp_univars_escape(ctx, env, old_univars, &tl2, u1, &tl1))
            {
                push_subtype_cstr(cstrs, trace, t1, t2, None);
                return Ok(());
            }
            let new_slot = |cstrs: &mut SubtypeAcc| {
                cstrs.univar_slots.push(None);
                cstrs.univar_slots.len() - 1
            };
            let cl1: Vec<_> = tl1.iter().map(|&t| (t, new_slot(cstrs))).collect();
            let cl2: Vec<_> = tl2.iter().map(|&t| (t, new_slot(cstrs))).collect();
            let saved = cstrs.univar_pairs.len();
            let saved_floor = cstrs.univar_floor;
            cstrs.univar_pairs.push((cl2.clone(), cl1.clone()));
            cstrs.univar_pairs.push((cl1, cl2));
            let result = subtype_rec(ctx, env, subtypes, trace, u1, u2, cstrs);
            cstrs.univar_pairs.truncate(saved);
            cstrs.univar_floor = saved_floor;
            result
        }
        (
            TypeDesc::Tpackage {
                path: p1,
                lids: lids1,
                args: args1,
            },
            TypeDesc::Tpackage {
                path: p2,
                lids: lids2,
                args: args2,
            },
        ) => {
            subtype_package(
                ctx,
                env,
                trace,
                t1,
                (*p1, *lids1, *args1),
                t2,
                (*p2, *lids2, *args2),
                cstrs,
            );
            Ok(())
        }
        _ => {
            push_subtype_cstr(cstrs, trace, t1, t2, None);
            Ok(())
        }
    }
}

/// The package arm of OCaml `subtype_rec` (compiler/ml/ctype.ml:4077-4104):
/// `t1 = module(P1 with nl1 = tl1)` is a subtype of `t2 = module(P2 with
/// nl2 = tl2)` when, after completing each constraint list with the
/// manifests the other side's module type gives the other side's labels,
/// every type `t2` constrains is one `t1` gives it, and the module types are
/// the same or `P1` with its constraints is included in `P2` with its
/// constraints without coercion (`Typemod.package_subtype`). The pairs of
/// constrained types are recorded as constraints, unified when the subtype
/// check is enforced; any other outcome records `(t1, t2)` itself. Cost: two
/// `complete_type_list` and one constraint per label of `t2`; for different
/// paths, one speculative unification per label and one module inclusion
/// check, all undone.
#[allow(clippy::too_many_arguments)]
fn subtype_package(
    ctx: &TypeContext,
    env: &Env,
    trace: &[TypePair],
    t1: TypeExprRef,
    (p1, lids1, args1): (
        Path,
        super::type_expr::PackageLidsRef,
        super::type_expr::TypeRefList,
    ),
    t2: TypeExprRef,
    (p2, lids2, args2): (
        Path,
        super::type_expr::PackageLidsRef,
        super::type_expr::TypeRefList,
    ),
    cstrs: &mut SubtypeAcc,
) {
    let nl1 = ctx.package_lids(lids1);
    let nl2 = ctx.package_lids(lids2);
    let completed = complete_type_list(
        ctx,
        env,
        &nl2,
        (ctx.get_level(t1), p1, &nl1, ctx.type_list(args1)),
        false,
    )
    .and_then(|ntl1| {
        let ntl2 = complete_type_list(
            ctx,
            env,
            &nl1,
            (ctx.get_level(t2), p2, &nl2, ctx.type_list(args2)),
            true,
        )?;
        // `List.assoc n2 ntl1`. Both lists are sorted and `ntl1` holds
        // every label of `nl2` and `nl1`, so one forward walk finds each.
        let mut ntl1 = ntl1.into_iter();
        ntl2.into_iter()
            .map(|(label, ty2)| {
                ntl1.find(|(label1, _)| package_longident_cmp(ctx, label1, &label).is_eq())
                    .map(|(_, ty1)| (ty1, ty2))
            })
            .collect::<Option<Vec<_>>>()
    });
    let Some(pairs) = completed else {
        return push_subtype_cstr(cstrs, trace, t1, t2, None);
    };
    if eq_package_path(ctx, env, &p1, &p2) {
        return push_package_cstrs(cstrs, trace, &pairs);
    }
    // ctype.ml:4089-4099: unify the constrained types speculatively, then ask
    // whether the module types are included; undo both.
    let snapshot = ctx.snapshot_type_state();
    let unified = pairs.iter().all(|&(ty1, ty2)| {
        let mut state = UnifyState::new();
        state.set_env(env);
        unify(ctx, &mut state, ty1, ty2).is_ok()
    });
    let (included, compared) = if unified {
        crate::types::typemod::package_subtype(
            ctx,
            env,
            (&p1, &nl1, ctx.type_list(args1)),
            (&p2, &nl2, ctx.type_list(args2)),
        )
    } else {
        (false, false)
    };
    ctx.restore_type_state(snapshot);
    // `cstrs'` hold the pairs as they were before the trial (ctype.ml:4083);
    // the trial's public `unify` (ctype.ml:2769-2773) and the relations of
    // the inclusion check empty them for what follows, the constraint
    // `(t1, t2)` of a failed trial included (ctype.ml:4100).
    if included {
        push_package_cstrs(cstrs, trace, &pairs);
    }
    if !pairs.is_empty() || compared {
        forget_univar_pairs(&cstrs.univar_pairs, &mut cstrs.univar_floor);
    }
    if !included {
        push_subtype_cstr(cstrs, trace, t1, t2, None);
    }
}

/// `cstrs' @ cstrs` of the package arm of OCaml `subtype_rec`
/// (ctype.ml:4080-4091): enforced in the reverse of `ntl2`'s order. One
/// constraint per pair.
fn push_package_cstrs(
    cstrs: &mut SubtypeAcc,
    trace: &[TypePair],
    pairs: &[(TypeExprRef, TypeExprRef)],
) {
    for &(ty1, ty2) in pairs.iter().rev() {
        push_subtype_cstr(cstrs, trace, ty1, ty2, None);
    }
}

/// OCaml `subtype_list` (ctype.ml:3796-3800).
fn subtype_list(
    ctx: &TypeContext,
    env: &Env,
    subtypes: &mut HashSet<(TypeExprRef, TypeExprRef)>,
    trace: &[TypePair],
    tl1: crate::types::type_expr::TypeSlice<'_>,
    tl2: crate::types::type_expr::TypeSlice<'_>,
    cstrs: &mut SubtypeAcc,
) -> TypeResult<()> {
    if tl1.len() != tl2.len() {
        return Err(subtype_error(ctx, env, trace));
    }
    for (t1, t2) in tl1.iter().zip(tl2) {
        subtype_rec(
            ctx,
            env,
            subtypes,
            &with_trace(trace, t1, t2),
            t1,
            t2,
            cstrs,
        )?;
    }
    Ok(())
}

/// OCaml `subtype_fields` (ctype.ml:3802-3831).
fn subtype_fields(
    ctx: &TypeContext,
    env: &Env,
    subtypes: &mut HashSet<(TypeExprRef, TypeExprRef)>,
    trace: &[TypePair],
    ty1: TypeExprRef,
    ty2: TypeExprRef,
    cstrs: &mut SubtypeAcc,
) -> TypeResult<()> {
    let (fields1, rest1) = flatten_fields(ctx, ty1);
    let (fields2, rest2) = flatten_fields(ctx, ty2);
    let (pairs, miss1, miss2) = associate_fields(fields1, fields2);
    let rest2_is_nil = matches!(&*ctx.borrow_desc(ctx.repr(rest2)), TypeDesc::Tnil);
    if !rest2_is_nil {
        if miss1.is_empty() {
            subtype_rec(
                ctx,
                env,
                subtypes,
                &with_trace(trace, rest1, rest2),
                rest1,
                rest2,
                cstrs,
            )?;
        } else {
            let level = ctx.get_level(ctx.repr(ty1));
            let built = build_fields(ctx, level, &miss1, rest1);
            push_subtype_cstr(cstrs, trace, built, rest2, None);
        }
    }
    if !miss2.is_empty() {
        let level = ctx.get_level(ctx.repr(ty2));
        let built = build_fields(ctx, level, &miss2, ctx.new_var(None));
        push_subtype_cstr(cstrs, trace, rest1, built, None);
    }
    for (f1, f2) in pairs {
        match ctx.mutability_repr(f2.mutability) {
            // Read-only target: covariant; a mutable source just forgets its
            // write permission.
            MutableFlag::Immutable => {
                let (t1, t2) = (f1.typ, f2.typ);
                subtype_rec(
                    ctx,
                    env,
                    subtypes,
                    &with_trace(trace, t1, t2),
                    t1,
                    t2,
                    cstrs,
                )?;
            }
            // A writable target requires equivalent field types: a deferred
            // unification constraint over transient one-field fragments. The
            // source fragment retains `rest1`, so `unify_fields` can observe
            // whether the source row was open and promote the field.
            MutableFlag::Mutable => {
                let src = ctx.new_type(TypeDesc::Tfield {
                    name: f1.name,
                    mutability: f1.mutability,
                    typ: f1.typ,
                    rest: rest1,
                });
                let rest = ctx.new_var(None);
                let tgt = ctx.new_type(TypeDesc::Tfield {
                    name: f2.name,
                    mutability: f2.mutability,
                    typ: f2.typ,
                    rest,
                });
                push_subtype_cstr(cstrs, trace, src, tgt, None);
            }
        }
    }
    Ok(())
}

/// OCaml `subtype_row` (ctype.ml:3833-3869); `Ok(false)` is its `Exit`.
fn subtype_row(
    ctx: &TypeContext,
    env: &Env,
    subtypes: &mut HashSet<(TypeExprRef, TypeExprRef)>,
    trace: &[TypePair],
    row1: &RowDesc,
    row2: &RowDesc,
    cstrs: &mut SubtypeAcc,
) -> TypeResult<bool> {
    let row1 = row_repr(ctx, row1);
    let row2 = row_repr(ctx, row2);
    let (r1, r2, pairs) = merge_row_fields(&row1.row_fields, &row2.row_fields);
    let more1 = ctx.repr(row_more(ctx, &row1));
    let more2 = ctx.repr(row_more(ctx, &row2));
    let more1_desc = *ctx.get_desc(more1);
    let more2_desc = *ctx.get_desc(more2);
    match (&more1_desc, &more2_desc) {
        (TypeDesc::Tconstr { path: p1, .. }, TypeDesc::Tconstr { path: p2, .. }) if p1.same(p2) => {
            subtype_rec(
                ctx,
                env,
                subtypes,
                &with_trace(trace, more1, more2),
                more1,
                more2,
                cstrs,
            )?;
            Ok(true)
        }
        (
            TypeDesc::Tvar(..) | TypeDesc::Tconstr { .. } | TypeDesc::Tnil,
            TypeDesc::Tvar(..) | TypeDesc::Tconstr { .. } | TypeDesc::Tnil,
        ) if row1.row_closed && r1.is_empty() => {
            for (_, f1, f2) in pairs {
                match (
                    btype::row_field_repr(ctx, f1),
                    btype::row_field_repr(ctx, f2),
                ) {
                    (
                        RowField::Rpresent(None) | RowField::Reither { constant: true, .. },
                        RowField::Rpresent(None),
                    )
                    | (RowField::Rabsent, _) => {}
                    (RowField::Rpresent(Some(t1)), RowField::Rpresent(Some(t2))) => {
                        subtype_rec(
                            ctx,
                            env,
                            subtypes,
                            &with_trace(trace, t1, t2),
                            t1,
                            t2,
                            cstrs,
                        )?;
                    }
                    (
                        RowField::Reither {
                            constant: false,
                            types,
                            ..
                        },
                        RowField::Rpresent(Some(t2)),
                    ) if !types.is_empty() => {
                        let t1 = types[0];
                        subtype_rec(
                            ctx,
                            env,
                            subtypes,
                            &with_trace(trace, t1, t2),
                            t1,
                            t2,
                            cstrs,
                        )?;
                    }
                    _ => return Ok(false),
                }
            }
            Ok(true)
        }
        (TypeDesc::Tunivar(..), TypeDesc::Tunivar(..))
            if row1.row_closed == row2.row_closed && r1.is_empty() && r2.is_empty() =>
        {
            subtype_rec(
                ctx,
                env,
                subtypes,
                &with_trace(trace, more1, more2),
                more1,
                more2,
                cstrs,
            )?;
            for (_, f1, f2) in pairs {
                match (
                    btype::row_field_repr(ctx, f1),
                    btype::row_field_repr(ctx, f2),
                ) {
                    (RowField::Rpresent(None), RowField::Rpresent(None))
                    | (RowField::Rabsent, RowField::Rabsent) => {}
                    (
                        RowField::Reither {
                            constant: true,
                            types: types1,
                            ..
                        },
                        RowField::Reither {
                            constant: true,
                            types: types2,
                            ..
                        },
                    ) if types1.is_empty() && types2.is_empty() => {}
                    (RowField::Rpresent(Some(t1)), RowField::Rpresent(Some(t2))) => {
                        subtype_rec(
                            ctx,
                            env,
                            subtypes,
                            &with_trace(trace, t1, t2),
                            t1,
                            t2,
                            cstrs,
                        )?;
                    }
                    (
                        RowField::Reither {
                            constant: false,
                            types: types1,
                            ..
                        },
                        RowField::Reither {
                            constant: false,
                            types: types2,
                            ..
                        },
                    ) if types1.len() == 1 && types2.len() == 1 => {
                        let (t1, t2) = (types1[0], types2[0]);
                        subtype_rec(
                            ctx,
                            env,
                            subtypes,
                            &with_trace(trace, t1, t2),
                            t1,
                            t2,
                            cstrs,
                        )?;
                    }
                    _ => return Ok(false),
                }
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}

/// Whether a variant constructor coerces to the same-named constructor of the
/// target variant, and if not, whether the error can say why
/// (ctype.ml `constructor_coercion`).
enum ConstructorCoercion {
    Coerces,
    FailsWith(SubtypeContext),
    FailsUnexplained,
}

/// The `Tconstr (_, [], _), Tconstr (_, [], _)` case of `subtype_rec`
/// (ctype.ml:3760-3950): coercion between variants and between records.
#[allow(clippy::too_many_arguments)]
fn subtype_concrete_typedecls(
    ctx: &TypeContext,
    env: &Env,
    subtypes: &mut HashSet<(TypeExprRef, TypeExprRef)>,
    trace: &[TypePair],
    t1: TypeExprRef,
    t2: TypeExprRef,
    cstrs: &mut SubtypeAcc,
) -> TypeResult<()> {
    let (Some((p1, concrete1, decl1)), Some((p2, concrete2, decl2))) = (
        extract_concrete_typedecl(ctx, env, t1),
        extract_concrete_typedecl(ctx, env, t2),
    ) else {
        push_subtype_cstr(cstrs, trace, t1, t2, None);
        return Ok(());
    };
    if is_bool_or_unit(&concrete1) || is_bool_or_unit(&concrete2) {
        // ctype.ml:3701-3706: no other type coerces to or from `bool` or
        // `unit`, and the variant errors below would describe them as variants.
        push_subtype_cstr(cstrs, trace, t1, t2, None);
        return Ok(());
    }
    match (&decl1.type_kind, &decl2.type_kind) {
        (
            crate::types::TypeKind::TypeVariant(c1, layout_ref1),
            crate::types::TypeKind::TypeVariant(c2, layout_ref2),
        ) => {
            if let Some(issue) = variant_configuration_issue(ctx, &decl1, &decl2) {
                push_subtype_cstr(
                    cstrs,
                    trace,
                    t1,
                    t2,
                    Some(SubtypeContext::VariantConfigurationsMismatch {
                        left_variant_name: p1,
                        right_variant_name: p2,
                        issue: Box::new(issue),
                    }),
                );
                return Ok(());
            }
            if c1.len() > c2.len() {
                let c2_names: HashSet<&str> = c2.iter().map(|c| c.cd_id.name()).collect();
                let constructor_names = c1
                    .iter()
                    .map(|c| c.cd_id.name())
                    .filter(|name| !c2_names.contains(name))
                    .map(str::to_string)
                    .collect();
                push_subtype_cstr(
                    cstrs,
                    trace,
                    t1,
                    t2,
                    Some(SubtypeContext::VariantConfigurationsMismatch {
                        left_variant_name: p1,
                        right_variant_name: p2,
                        issue: Box::new(VariantConfigurationIssue::IncompatibleConstructorCount {
                            constructor_names,
                        }),
                    }),
                );
                return Ok(());
            }
            let layout1 = ctx.variant_layout(*layout_ref1);
            let layout2 = ctx.variant_layout(*layout_ref2);
            let c2_by_name: HashMap<&str, (usize, &crate::types::decl::ConstructorDeclaration)> =
                c2.iter()
                    .enumerate()
                    .map(|(position, c)| (c.cd_id.name(), (position, c)))
                    .collect();
            // ctype.ml:3769-3817: every constructor is checked; the error
            // explains the first failure it can, an inline record's fields.
            let mut has_violation = false;
            let mut context = None;
            for (position1, c) in c1.iter().enumerate() {
                let coercion = match (&c.cd_args, c2_by_name.get(c.cd_id.name())) {
                    (
                        crate::types::decl::ConstructorArguments::CstrRecord(fields1),
                        Some((
                            position2,
                            crate::types::decl::ConstructorDeclaration {
                                cd_args:
                                    crate::types::decl::ConstructorArguments::CstrRecord(fields2),
                                ..
                            },
                        )),
                    ) => {
                        if variant_representation_matches(&layout1, position1, &layout2, *position2)
                        {
                            let (violations, mut tl1, mut tl2) =
                                check_record_fields(fields1, fields2);
                            if violations.is_empty() {
                                tl1.reverse();
                                tl2.reverse();
                                let mut probe = cstrs.clone();
                                let probed = subtype_list(
                                    ctx, env, subtypes, trace, crate::types::type_expr::PoolSlice::from(&tl1), crate::types::type_expr::PoolSlice::from(&tl2), &mut probe,
                                );
                                // ctype.ml:3900-3901: the probe walks with
                                // OCaml's one global, which stays as the
                                // probe left it.
                                cstrs.univar_floor = probe.univar_floor;
                                match probed {
                                    Ok(()) if probe.len() == cstrs.len() => {
                                        ConstructorCoercion::Coerces
                                    }
                                    // A field type mismatch gets no reason yet.
                                    Ok(()) | Err(_) => ConstructorCoercion::FailsUnexplained,
                                }
                            } else {
                                // The inline record types are named like the
                                // compiler prints them, e.g. `v1.A`.
                                ConstructorCoercion::FailsWith(
                                    SubtypeContext::RecordFieldsMismatch {
                                        left_record_name: Path::pdot(p1, c.cd_id.name()),
                                        right_record_name: Path::pdot(p2, c.cd_id.name()),
                                        issues: violations,
                                    },
                                )
                            }
                        } else {
                            ConstructorCoercion::FailsUnexplained
                        }
                    }
                    (
                        crate::types::decl::ConstructorArguments::CstrTuple(tl1),
                        Some((
                            position2,
                            crate::types::decl::ConstructorDeclaration {
                                cd_args: crate::types::decl::ConstructorArguments::CstrTuple(tl2),
                                ..
                            },
                        )),
                    ) if variant_representation_matches(
                        &layout1,
                        position1,
                        &layout2,
                        *position2,
                    ) =>
                    {
                        let mut probe = cstrs.clone();
                        let probed = subtype_list(
                            ctx,
                            env,
                            subtypes,
                            trace,
                            tl1.into(),
                            tl2.into(),
                            &mut probe,
                        );
                        // ctype.ml:3934-3935: the probe walks with OCaml's
                        // one global, which stays as the probe left it.
                        cstrs.univar_floor = probe.univar_floor;
                        match probed {
                            Ok(()) if probe.len() == cstrs.len() => ConstructorCoercion::Coerces,
                            Ok(()) | Err(_) => ConstructorCoercion::FailsUnexplained,
                        }
                    }
                    _ => ConstructorCoercion::FailsUnexplained,
                };
                match coercion {
                    ConstructorCoercion::Coerces => {}
                    ConstructorCoercion::FailsWith(reason) => {
                        has_violation = true;
                        context.get_or_insert(reason);
                    }
                    ConstructorCoercion::FailsUnexplained => has_violation = true,
                }
            }
            if has_violation {
                push_subtype_cstr(cstrs, trace, t1, t2, context);
            }
            Ok(())
        }
        (
            crate::types::TypeKind::TypeRecord(fields1, repr1),
            crate::types::TypeKind::TypeRecord(fields2, repr2),
        ) => {
            // Not between `RecordArray` and `RecordRegular`: an object is no
            // array, and an array coerced to an object record would still
            // pass for the array case of an untagged variant
            // (compiler/ml/ctype.ml `subtype_rec`).
            if repr1 != repr2 {
                use crate::types::RecordRepresentation as R;
                let context = match (repr1, repr2) {
                    (R::RecordRegular, R::RecordArray) => Some(SubtypeContext::RecordArrayMismatch {
                        array_record_name: p2,
                        object_record_name: p1,
                    }),
                    (R::RecordArray, R::RecordRegular) => Some(SubtypeContext::RecordArrayMismatch {
                        array_record_name: p1,
                        object_record_name: p2,
                    }),
                    _ => None,
                };
                push_subtype_cstr(cstrs, trace, t1, t2, context);
                return Ok(());
            }
            let (violations, mut tl1, mut tl2) = check_record_fields(fields1, fields2);
            if !violations.is_empty() {
                push_subtype_cstr(
                    cstrs,
                    trace,
                    t1,
                    t2,
                    Some(SubtypeContext::RecordFieldsMismatch {
                        left_record_name: p1,
                        right_record_name: p2,
                        issues: violations,
                    }),
                );
                return Ok(());
            }
            // Record_coercion.check_record_fields builds its type lists with
            // cons during a left fold.
            tl1.reverse();
            tl2.reverse();
            subtype_list(ctx, env, subtypes, trace, crate::types::type_expr::PoolSlice::from(&tl1), crate::types::type_expr::PoolSlice::from(&tl2), cstrs)
        }
        (kind1, kind2) => {
            push_subtype_cstr(
                cstrs,
                trace,
                t1,
                t2,
                Some(SubtypeContext::DifferentTypeKinds {
                    left_typename: p1,
                    right_typename: p2,
                    left_type_kind: subtype_type_kind(kind1),
                    right_type_kind: subtype_type_kind(kind2),
                }),
            );
            Ok(())
        }
    }
}

fn check_record_fields(
    fields1: &[LabelDeclaration],
    fields2: &[LabelDeclaration],
) -> (
    Vec<RecordFieldSubtypeViolation>,
    Vec<TypeExprRef>,
    Vec<TypeExprRef>,
) {
    let mut issues = Vec::new();
    let mut field_types1 = Vec::new();
    let mut field_types2 = Vec::new();

    for field2 in fields2 {
        let Some(field1) = fields1
            .iter()
            .find(|field1| field1.ld_id.name() == field2.ld_id.name())
        else {
            issues.push(RecordFieldSubtypeViolation::FieldMissing {
                label: field2.ld_id.name().to_string(),
            });
            continue;
        };

        if field1.ld_optional != field2.ld_optional {
            issues.push(RecordFieldSubtypeViolation::OptionalMismatch {
                label: field1.ld_id.name().to_string(),
                left_optional: field1.ld_optional,
                right_optional: field2.ld_optional,
            });
        }

        if label_declaration_runtime_name(field1) != label_declaration_runtime_name(field2) {
            issues.push(RecordFieldSubtypeViolation::FieldRuntimeNameMismatch {
                label: field1.ld_id.name().to_string(),
                left_as: field1.ld_runtime_name.clone(),
                right_as: field2.ld_runtime_name.clone(),
            });
        }

        // record_coercion.ml:44-49: writing through the target would change
        // a field that the source treats as immutable.
        if field1.ld_mutable == MutableFlag::Immutable && field2.ld_mutable == MutableFlag::Mutable
        {
            issues.push(RecordFieldSubtypeViolation::MutableMismatch {
                label: field1.ld_id.name().to_string(),
            });
        }

        // record_coercion.ml:50-53: a field mutable in both records is read
        // and written through both types, so it is a subtype both ways:
        // `ld1 :: ld2 :: acc1` and `ld2 :: ld1 :: acc2`. The lists are built
        // forward here and reversed by the callers, so each pair is pushed
        // in reverse.
        if field1.ld_mutable == MutableFlag::Mutable && field2.ld_mutable == MutableFlag::Mutable {
            field_types1.push(field2.ld_type);
            field_types1.push(field1.ld_type);
            field_types2.push(field1.ld_type);
            field_types2.push(field2.ld_type);
        } else {
            field_types1.push(field1.ld_type);
            field_types2.push(field2.ld_type);
        }
    }

    // Issues are accumulated by prepending (OCaml list cons order).
    issues.reverse();
    (issues, field_types1, field_types2)
}

/// `Record_runtime.declaration_name`, without allocating.
fn label_declaration_runtime_name(label: &LabelDeclaration) -> &str {
    label
        .ld_runtime_name
        .as_deref()
        .unwrap_or_else(|| label.ld_id.name())
}

/// The expansion of a head outside an instance scope, for a representative
/// `ty` that is a constructor. `Err` is a clash or a cycle, with the head it
/// was met at. OCaml `try_expand_head` (compiler/ml/ctype.ml:1267-1285):
/// expand until the head cannot be expanded, however many expansions that
/// takes. Cost: one memo scan, or one declaration lookup and a substitution,
/// an expansion, and the test of [`HeadCycle`].
fn expand_head_plain(
    ctx: &TypeContext,
    env: &Env,
    ty: TypeExprRef,
    mode: ExpandHeadMode,
) -> Result<TypeExprRef, HeadClash> {
    let mut current = ty;
    let mut cycle = HeadCycle::starting_at(ty);
    while let Some(expanded) =
        try_expand_head_with_mode(ctx, env, current, mode, mode.head_clash())?
    {
        let expanded = ctx.repr(expanded);
        if !has_constructor_head(ctx, expanded) {
            return Ok(expanded);
        }
        if expanded == current {
            break;
        }
        if cycle.closes_at(expanded) {
            return Err(HeadClash::cycle_at(current));
        }
        current = expanded;
    }
    Ok(current)
}

/// Finds a cycle in the expansions of a head (Brent's algorithm): a head is
/// compared with one earlier head, the mark, which moves up to the current
/// one after 1, 2, 4, ... expansions. A cycle of `c` heads entered after `t`
/// expansions is found within `2 * max(t + 1, c) + c` of them; a chain without
/// a cycle pays one comparison and one count an expansion.
///
/// Only a group of declarations that is still being checked has a cycle
/// (`check_well_founded` refuses it); OCaml does not return from one.
struct HeadCycle {
    mark: TypeExprRef,
    /// Expansions since the mark, and how many move it.
    since: u32,
    until: u32,
}

impl HeadCycle {
    fn starting_at(head: TypeExprRef) -> Self {
        Self {
            mark: head,
            since: 0,
            until: 1,
        }
    }

    /// Whether the next head of the chain is one it has met. Constant.
    fn closes_at(&mut self, head: TypeExprRef) -> bool {
        #[cfg(test)]
        crate::tc::steps::tick();
        if head == self.mark {
            return true;
        }
        self.since += 1;
        if self.since == self.until {
            self.mark = head;
            self.since = 0;
            self.until = self.until.saturating_mul(2);
        }
        false
    }
}

/// OCaml `expand_head_unif` (compiler/ml/ctype.ml:2289-2292) of both sides
/// of a unification: two [`expand_head_unif`].
#[inline]
fn expand_heads_unif(
    ctx: &TypeContext,
    env: &Env,
    t1: TypeExprRef,
    t2: TypeExprRef,
) -> Result<(TypeExprRef, TypeExprRef), HeadClash> {
    Ok((
        expand_head_unif(ctx, env, t1)?,
        expand_head_unif(ctx, env, t2)?,
    ))
}

/// OCaml's `Unify [(ty, newvar2 level)]` for an ambiguous GADT instance
/// `ty` (compiler/ml/ctype.ml:589, 1225). Cost: one fresh variable and a
/// one-pair trace vector; only on the error path.
fn ambiguous_instance(ctx: &TypeContext, ty: TypeExprRef) -> TypeError {
    let level = ctx.get_level(ty);
    TypeError::Unify(vec![(ty, new_var_at_level(ctx, level))])
}

/// OCaml `try_expand_head` (compiler/ml/ctype.ml:1266-1276) in an
/// environment with an instance scope: expand the head of `ty` until it
/// cannot be expanded. With `PROPAGATE` an ambiguous GADT instance, a clash
/// or a cycle is `Err` (`try_expand_once`); without, it ends the expansion
/// (`try_expand_safe`). When the result is an instance, `ty` and the
/// expansions memorized from it join its set. Cost: one
/// [`try_expand_head_traced`] an expansion and the test of [`HeadCycle`].
fn expand_head_traced<const PROPAGATE: bool>(
    ctx: &TypeContext,
    env: &Env,
    ty: TypeExprRef,
    mode: ExpandHeadMode,
) -> Result<TypeExprRef, NoExpansion> {
    let start = ctx.repr(ty);
    let mut current = start;
    let mut cycle = HeadCycle::starting_at(start);
    loop {
        let stop = match try_expand_head_traced(ctx, env, current, mode, mode.head_clash()) {
            Ok(Some(expanded)) => {
                let expanded = ctx.repr(expanded);
                if expanded == current {
                    break;
                }
                if !cycle.closes_at(expanded) {
                    current = expanded;
                    continue;
                }
                NoExpansion::Clash(HeadClash::cycle_at(current))
            }
            Ok(None) => break,
            Err(stop) => stop,
        };
        if PROPAGATE {
            return Err(stop);
        }
        break;
    }
    // ctype.ml:1273-1275.
    if current != start
        && let Some(level) = gadt_instance_level(ctx, env, current)
    {
        ctx.add_gadt_instance_chain(env.gadt_instance_scope(), level, start);
    }
    Ok(current)
}

// ============================================================================
// Method Filtering (Objects)
// ============================================================================

/// ctype.ml `object_row`: the terminator of an object's row.
pub(crate) fn object_row(ctx: &TypeContext, ty: TypeExprRef) -> TypeExprRef {
    let mut current = ctx.repr(ty);
    loop {
        let next = match &*ctx.borrow_desc(current) {
            TypeDesc::Tobject { fields } => *fields,
            TypeDesc::Tfield { rest, .. } => *rest,
            _ => return current,
        };
        current = ctx.repr(next);
    }
}

/// ctype.ml `object_row_is_structurally_open`.
pub(crate) fn object_row_is_structurally_open(ctx: &TypeContext, ty: TypeExprRef) -> bool {
    matches!(
        &*ctx.borrow_desc(object_row(ctx, ty)),
        TypeDesc::Tvar(..) | TypeDesc::Tunivar(..) | TypeDesc::Tconstr { .. }
    )
}

/// ctype.ml `filter_method_field`.
fn filter_method_field(
    ctx: &TypeContext,
    env: &Env,
    method_name: &str,
    ty: TypeExprRef,
) -> TypeResult<TypeExprRef> {
    let ty = expand_head(ctx, env, ty);
    enum FieldAction {
        FreshField {
            level: i32,
        },
        ExistingField {
            matches: bool,
            typ: TypeExprRef,
            rest: TypeExprRef,
        },
        Error,
    }
    let action = match &*ctx.get_desc(ty) {
        TypeDesc::Tvar(..) => FieldAction::FreshField {
            level: ctx.get_level(ty),
        },
        TypeDesc::Tfield {
            name, typ, rest, ..
        } => FieldAction::ExistingField {
            matches: name == method_name,
            typ: *typ,
            rest: *rest,
        },
        _ => FieldAction::Error,
    };
    match action {
        FieldAction::FreshField { level } => {
            let field_ty = ctx.new_var(None);
            let rest_ty = ctx.new_var(None);
            ctx.set_level(field_ty, level);
            ctx.set_level(rest_ty, level);
            let mutability = ctx.alloc_mutability(FieldMutability::Value(MutableFlag::Immutable));
            let linked = ctx.new_type(TypeDesc::Tfield {
                name: crate::name::Name::new(method_name),
                mutability,
                typ: field_ty,
                rest: rest_ty,
            });
            ctx.set_level(linked, level);
            link_type(ctx, ty, linked);
            Ok(field_ty)
        }
        FieldAction::ExistingField {
            matches: true, typ, ..
        } => Ok(typ),
        FieldAction::ExistingField { rest, .. } => filter_method_field(ctx, env, method_name, rest),
        FieldAction::Error => Err(TypeError::Unify(vec![])),
    }
}

/// ctype.ml `filter_method`: require a readable `name` field and return its
/// type. If lookup reaches a `Tvar` row terminator, it can acquire the
/// missing field; rigid and closed rows cannot. This does not require or
/// introduce write capability.
pub fn filter_method(
    ctx: &TypeContext,
    env: &Env,
    method_name: &str,
    ty: TypeExprRef,
) -> TypeResult<TypeExprRef> {
    let ty = expand_head(ctx, env, ty);
    let action = match &*ctx.get_desc(ty) {
        TypeDesc::Tvar(..) => Some(Err(ctx.get_level(ty))),
        TypeDesc::Tobject { fields } => Some(Ok(*fields)),
        _ => None,
    };
    match action {
        Some(Err(level)) => {
            let fields_ty = ctx.new_var(None);
            ctx.set_level(fields_ty, level);
            let object_ty = ctx.new_type(TypeDesc::Tobject { fields: fields_ty });
            update_level(ctx, level, object_ty);
            link_type(ctx, ty, object_ty);
            filter_method_field(ctx, env, method_name, fields_ty)
        }
        Some(Ok(fields)) => filter_method_field(ctx, env, method_name, fields),
        None => Err(TypeError::Unify(vec![])),
    }
}

/// ctype.ml `object_field_write_error`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ObjectFieldWriteError {
    /// The field is absent and the row is closed.
    OwriteMissing,
    /// The field exists but is immutable.
    OwriteNotMutable,
}

/// ctype.ml `filter_object_field_for_write`: look up `name` for assignment
/// in the object type `ty`.
/// - A `Mutable` field yields its type.
/// - An `Immutable` field is promoted iff the row ends in a `Tvar`, the same
///   predicate `unify_mutability` uses.
/// - An absent field is added as `Mutable` through a `Tvar` rest; on a closed
///   or private row the write is rejected as missing.
pub fn filter_object_field_for_write(
    ctx: &TypeContext,
    env: &Env,
    name: &str,
    ty: TypeExprRef,
) -> TypeResult<Result<TypeExprRef, ObjectFieldWriteError>> {
    fn write_field(
        ctx: &TypeContext,
        env: &Env,
        name: &str,
        can_promote: bool,
        ty: TypeExprRef,
    ) -> Result<TypeExprRef, ObjectFieldWriteError> {
        let ty = expand_head(ctx, env, ty);
        enum Action {
            Fresh(i32),
            Field {
                matches: bool,
                mutability: MutabilityRef,
                typ: TypeExprRef,
                rest: TypeExprRef,
            },
            Missing,
        }
        let action = match &*ctx.get_desc(ty) {
            TypeDesc::Tvar(..) => Action::Fresh(ctx.get_level(ty)),
            TypeDesc::Tfield {
                name: n,
                mutability,
                typ,
                rest,
            } => Action::Field {
                matches: n == name,
                mutability: *mutability,
                typ: *typ,
                rest: *rest,
            },
            _ => Action::Missing,
        };
        match action {
            Action::Fresh(level) => {
                let ty1 = ctx.new_var(None);
                let ty2 = ctx.new_var(None);
                ctx.set_level(ty1, level);
                ctx.set_level(ty2, level);
                let mutability = ctx.alloc_mutability(FieldMutability::Value(MutableFlag::Mutable));
                let field = ctx.new_type(TypeDesc::Tfield {
                    name: crate::name::Name::new(name),
                    mutability,
                    typ: ty1,
                    rest: ty2,
                });
                ctx.set_level(field, level);
                link_type(ctx, ty, field);
                Ok(ty1)
            }
            Action::Field {
                matches: true,
                mutability,
                typ,
                ..
            } => match ctx.mutability_repr(mutability) {
                MutableFlag::Mutable => Ok(typ),
                MutableFlag::Immutable if can_promote => {
                    ctx.set_mutability(
                        ctx.mutability_ref_repr(mutability),
                        FieldMutability::Value(MutableFlag::Mutable),
                    );
                    Ok(typ)
                }
                MutableFlag::Immutable => Err(ObjectFieldWriteError::OwriteNotMutable),
            },
            Action::Field { rest, .. } => write_field(ctx, env, name, can_promote, rest),
            Action::Missing => Err(ObjectFieldWriteError::OwriteMissing),
        }
    }

    let ty = expand_head(ctx, env, ty);
    let action = match &*ctx.get_desc(ty) {
        TypeDesc::Tvar(..) => Some(Err(ctx.get_level(ty))),
        TypeDesc::Tobject { fields } => Some(Ok(*fields)),
        _ => None,
    };
    match action {
        Some(Err(level)) => {
            let fields_ty = ctx.new_var(None);
            let object_ty = ctx.new_type(TypeDesc::Tobject { fields: fields_ty });
            update_level(ctx, level, object_ty);
            link_type(ctx, ty, object_ty);
            Ok(write_field(ctx, env, name, true, fields_ty))
        }
        Some(Ok(fields)) => {
            let can_promote = matches!(&*ctx.borrow_desc(object_row(ctx, ty)), TypeDesc::Tvar(..));
            Ok(write_field(ctx, env, name, can_promote, fields))
        }
        None => Ok(Err(ObjectFieldWriteError::OwriteMissing)),
    }
}

/// Substitute type parameters in a type expression.
///
/// Given a mapping from parameter type refs to argument type refs,
/// create a copy of `ty` with all occurrences of parameters replaced by arguments.
fn subst_type(
    ctx: &TypeContext,
    params: &[TypeExprRef],
    args: &[TypeExprRef],
    ty: TypeExprRef,
) -> TypeExprRef {
    let ty = ctx.repr(ty);

    // Check if this type is one of the parameters
    for (i, param) in params.iter().enumerate() {
        if ctx.repr(*param) == ty {
            return args[i];
        }
    }

    let desc = ctx.get_desc(ty);
    match &*desc {
        TypeDesc::Tvar(..) | TypeDesc::Tunivar(..) => {
            // Not a parameter, return as-is
            ty
        }
        TypeDesc::Tconstr {
            path,
            args: inner_args,
            ..
        } => {
            let new_args: Vec<TypeExprRef> = ctx
                .type_list(inner_args)
                .iter()
                .map(|a| subst_type(ctx, params, args, a))
                .collect();
            if new_args
                .iter()
                .zip(ctx.type_list(inner_args).iter())
                .all(|(a, b)| *a == b)
            {
                // No change
                ty
            } else {
                let path = *path;
                ctx.new_constr(path, new_args)
            }
        }
        TypeDesc::Tarrow {
            args: arrow_args,
            ret,
        } => {
            // Map types in the original order, but only copy owned labels when
            // rebuilding the arrow. A no-op substitution returns its original id.
            let new_types = ctx
                .type_args(arrow_args)
                .iter()
                .map(|arg| subst_type(ctx, params, args, arg.typ))
                .collect::<Vec<_>>();
            let new_ret = subst_type(ctx, params, args, *ret);
            if new_types
                .iter()
                .zip(ctx.type_args(arrow_args).iter())
                .all(|(a, b)| *a == b.typ)
                && new_ret == *ret
            {
                ty
            } else {
                let new_args = ctx.new_type_args_from(
                    ctx.type_args(arrow_args)
                        .iter()
                        .zip(new_types)
                        .map(|(arg, typ)| super::TypeArg::with_label(arg.label(), typ)),
                );
                ctx.new_type(TypeDesc::Tarrow {
                    args: new_args,
                    ret: new_ret,
                })
            }
        }
        TypeDesc::Ttuple(tl) => {
            let new_tl: Vec<TypeExprRef> = ctx
                .type_list(tl)
                .iter()
                .map(|t| subst_type(ctx, params, args, t))
                .collect();
            if new_tl
                .iter()
                .zip(ctx.type_list(tl).iter())
                .all(|(a, b)| *a == b)
            {
                ty
            } else {
                ctx.new_tuple(new_tl)
            }
        }
        TypeDesc::Tpackage {
            path,
            lids,
            args: package_args,
        } => {
            let new_args: Vec<TypeExprRef> = ctx
                .type_list(package_args)
                .iter()
                .map(|arg| subst_type(ctx, params, args, arg))
                .collect();
            if new_args
                .iter()
                .zip(ctx.type_list(package_args).iter())
                .all(|(new_arg, old_arg)| *new_arg == old_arg)
            {
                ty
            } else {
                let path = *path;
                let lids = *lids;
                ctx.new_type(TypeDesc::Tpackage {
                    path,
                    lids,
                    args: ctx.new_type_list(&new_args),
                })
            }
        }
        _ => {
            // For other cases (Tpoly, Tvariant, Tobject, etc.), return as-is for now.
            // Full substitution would be more complex but these cases are rare for type aliases.
            ty
        }
    }
}

/// A type abbreviation applied to its arguments: its declared parameters,
/// the manifest they occur in and the arguments, as many as the parameters.
#[derive(Clone, Copy)]
struct AbbrevApplication<'a> {
    params: crate::types::type_expr::TypeSlice<'a>,
    body: TypeExprRef,
    args: crate::types::type_expr::TypeSlice<'a>,
}

/// OCaml's `subst` with abbreviation memoization.
///
/// Matches OCaml ctype.ml:1218 `subst`:
/// 1. Create stub variable (body0)
/// 2. Memorize the original type in the Tconstr's abbrev chain BEFORE instantiation
/// 3. Set current_abbreviations so copy_type_cached can use find_repr
/// 4. Call instance_parameterized_type (copy will check abbreviations)
/// 5. Clear current_abbreviations
/// 6. Unify stub with fresh body
/// 7. Unify the fresh parameters with the arguments
///
/// `Err` is OCaml's `Unify`: an argument that is no instance of a constrained
/// parameter (ctype.ml:1129-1130), or a body that contains the type itself.
/// `clash` says what the clash leaves: all of it, as `try_expand_once` does,
/// or nothing (`try_expand_safe`, ctype.ml:1254-1260).
fn subst_with_memo(
    ctx: &TypeContext,
    env: &Env,
    ty: TypeExprRef,              // original Tconstr being expanded
    lookup_abbrev: AbbrevMemoRef, // proper_abbrevs target memo
    private_flag: PrivateFlag,    // OCaml subst `priv` argument
    application: AbbrevApplication<'_>,
    clash: Clash,
) -> Result<TypeExprRef, HeadClash> {
    let AbbrevApplication { params, body, args } = application;
    // Match OCaml subst: run the whole substitution/unification at the
    // Tconstr's level, then restore.
    let tconstr_level = ctx.get_level(ctx.repr(ty));
    let old_level = ctx.current_level();
    ctx.set_current_level(tconstr_level);

    // 1. Create stub variable (OCaml: body0 = newvar())
    let body0 = ctx.new_var(None);

    // OCaml's Tconstr carries `ref (ref Mnil)` — each node gets its own
    // mutable inner ref. Rust's alloc_abbrev_nil() returns a shared sentinel
    // (index 0) that memorize_abbrev_expansion refuses to mutate. Allocate a
    // fresh, mutable Mnil cell when the Tconstr's abbrev is the nil sentinel.
    let memo_ref = if lookup_abbrev == AbbrevMemoRef::nil() {
        ctx.alloc_abbrev(AbbrevMemo::Mnil)
    } else {
        lookup_abbrev
    };

    // 2. Memorize BEFORE instantiation (OCaml: memorize_abbrev abbrev priv path ty body0)
    let mut own_abbrev = memo_ref;
    if let TypeDesc::Tconstr { path, abbrev, .. } = &*ctx.get_desc(ctx.repr(ty)) {
        let path = *path;
        own_abbrev = *abbrev;
        ctx.memorize_abbrev_expansion(
            memo_ref,
            private_flag,
            path,
            ty,    // abbrev: original type (returned by find_repr)
            body0, // expansion: stub (returned by find_expans)
        );
    }

    // 3. Set global abbreviations context so copy_type_cached can use find_repr.
    // A nullary constructor memorizes in the shared table, but its body is
    // copied with the constructor's own memo (`abbreviations := abbrev`,
    // ctype.ml:1126, not the `proper_abbrevs` of 1124): a link to the memo of
    // the expansion that made the constructor (ctype.ml:797-799), or empty.
    // With the shared table every constructor of the copy would seem to have
    // a memorized expansion (`has_cached_expansion`), and two of the same name
    // would be expanded where OCaml links them.
    let body_memo = if memo_ref == ctx.simple_abbrevs_memo() {
        own_abbrev
    } else {
        memo_ref
    };
    ctx.set_current_abbreviations(body_memo);

    // 4. `instance_parameterized_type` (ctype.ml:1087). `copy` leaves
    // non-generic nodes shared (ctype.ml `copy`: level <> generic_level), so
    // a recursive stub's manifest variable is the body that unification binds.
    let (fresh_params, fresh_body) =
        instance_parameterized_type(ctx, &params.to_smallvec::<4>(), body);

    // 5. Clear instantiation abbreviations before the unifications below.
    // OCaml sets the global `abbreviations` ref back to `ref Mnil` here rather
    // than restoring any previous outer context.
    ctx.set_current_abbreviations(AbbrevMemoRef::nil());

    // 6. Unify stub with body (OCaml: !unify' env body0 body'). `unify'` is
    // `unify_var` (ctype.ml:2609-2628), which links a variable without the
    // top-level `unify` snapshot (ctype.ml:2589-2594); a snapshot here would
    // trail links of the fresh instance that an outer backtrack must keep.
    let mut unify_state = UnifyState::for_expansion(env);
    let unified = unify_var(ctx, &mut unify_state, body0, fresh_body)
        // 7. Unify params with args (OCaml: List.iter2 (!unify' env) params' args)
        .and_then(|()| unify_params(ctx, &mut unify_state, &fresh_params, args, clash));

    // 8. Restore typing level after all substitutions/unifications.
    ctx.set_current_level(old_level);

    match unified {
        Ok(()) => Ok(fresh_body),
        Err(error) => {
            if clash == Clash::Undo {
                // `backtrack` forgets every memorized expansion
                // (btype.ml:779), the stub's among them.
                ctx.clear_abbrev_memos();
            }
            Err(HeadClash(Box::new((ty, error))))
        }
    }
}

/// What a clash in [`subst_with_memo`] leaves behind.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Clash {
    /// What the unification did, and the memo.
    Keep,
    /// Nothing.
    Undo,
}

/// The parameters of an instance of an abbreviation, each unified with its
/// argument in order. 1 `unify_var` a parameter.
fn unify_params(
    ctx: &TypeContext,
    state: &mut UnifyState,
    params: &[TypeExprRef],
    args: crate::types::type_expr::TypeSlice<'_>,
    clash: Clash,
) -> TypeResult<()> {
    for (at, (&param, arg)) in params.iter().zip(args.iter()).enumerate() {
        if !btype::is_tvar(ctx, ctx.repr(param)) {
            return unify_constrained_params(ctx, state, &params[at..], args, clash);
        }
        unify_var(ctx, state, param, arg)?;
    }
    Ok(())
}

/// The parameters of an abbreviation from the first that is no variable on,
/// each unified with its argument: a parameter with a constraint, or a
/// variable that is an earlier parameter too. Only these can clash with an
/// argument and only they can change it. Out of line: nearly every parameter
/// is a variable of its own. Cost: the unifications, and with
/// [`Clash::Undo`] one snapshot.
#[cold]
#[inline(never)]
fn unify_constrained_params(
    ctx: &TypeContext,
    state: &mut UnifyState,
    params: &[TypeExprRef],
    args: crate::types::type_expr::TypeSlice<'_>,
    clash: Clash,
) -> TypeResult<()> {
    let snapshot = (clash == Clash::Undo).then(|| ctx.snapshot_type_state());
    let first = args.len() - params.len();
    let unified = params
        .iter()
        .zip(args.iter().skip(first))
        .try_for_each(|(&param, arg)| unify_var(ctx, state, param, arg));
    if unified.is_err()
        && let Some(snapshot) = snapshot
    {
        ctx.restore_type_state(snapshot);
    }
    unified
}

/// ctype.ml `apply env params body args` = `subst env generic_level Public
/// (ref Mnil) None params args body`; `None` for OCaml's `Cannot_apply`.
pub(crate) fn apply(
    ctx: &TypeContext,
    env: &Env,
    params: &[TypeExprRef],
    body: TypeExprRef,
    args: &[TypeExprRef],
) -> Option<TypeExprRef> {
    if params.len() != args.len() {
        return None;
    }
    let old_level = ctx.current_level();
    ctx.set_current_level(GENERIC_LEVEL);
    let body0 = ctx.new_var(None);
    ctx.set_current_abbreviations(ctx.alloc_abbrev(AbbrevMemo::Mnil));
    let (fresh_params, fresh_body) = instance_parameterized_type(ctx, params, body);
    ctx.set_current_abbreviations(AbbrevMemoRef::nil());
    let mut unify_state = UnifyState::new();
    unify_state.set_env(env);
    let mut ok = unify_var(ctx, &mut unify_state, body0, fresh_body).is_ok();
    for (p, a) in fresh_params.iter().zip(args.iter()) {
        ok = ok && unify_var(ctx, &mut unify_state, *p, *a).is_ok();
    }
    ctx.set_current_level(old_level);
    ok.then_some(fresh_body)
}

// ============================================================================
// Core Unification
// ============================================================================

/// OCaml `Longident.cmp` (compiler/ml/longident.ml:17-28) on package labels:
/// identifiers before dotted paths, components compared as strings. CMI
/// labels carry synthetic `StrIdx` values, so unequal indices are compared by
/// their resolved names. Cost: one step per component of the shorter label.
fn package_longident_cmp(
    ctx: &TypeContext,
    left: &crate::parser::longident::Longident,
    right: &crate::parser::longident::Longident,
) -> std::cmp::Ordering {
    use crate::parser::longident::Longident;
    use std::cmp::Ordering;

    let component = |left: crate::intern::StrIdx, right: crate::intern::StrIdx| {
        if left == right {
            return Ordering::Equal;
        }
        ctx.resolve_any_longident_component(left)
            .cmp(&ctx.resolve_any_longident_component(right))
    };
    match (left, right) {
        (Longident::Lident(left), Longident::Lident(right)) => component(*left, *right),
        (Longident::Lident(_), _) => Ordering::Less,
        (_, Longident::Lident(_)) => Ordering::Greater,
        (Longident::Ldot(left_prefix, left), Longident::Ldot(right_prefix, right)) => {
            package_longident_cmp(ctx, left_prefix, right_prefix)
                .then_with(|| component(*left, *right))
        }
        // A package label is never a functor application.
        (Longident::Lapply(..), _) | (_, Longident::Lapply(..)) => Ordering::Equal,
    }
}

/// The module path `Pkg.M1...Mn` and the type name of the label `M1...Mn.t`
/// read in the module `pkg` (OCaml `concat_longident (Lident "Pkg") n`,
/// compiler/ml/ctype.ml:2146). `None` for a functor application, which no
/// package label is. Cost: one step per component.
fn package_label_type_path(
    ctx: &TypeContext,
    pkg: Ident,
    label: &crate::parser::longident::Longident,
) -> Option<(Path, String)> {
    use crate::parser::longident::Longident;

    fn module_path(
        ctx: &TypeContext,
        pkg: Ident,
        lid: &crate::parser::longident::Longident,
    ) -> Option<Path> {
        match lid {
            Longident::Lident(name) => Some(Path::pdot(
                Path::pident(pkg),
                ctx.resolve_any_longident_component(*name)?,
            )),
            Longident::Ldot(prefix, name) => Some(Path::pdot(
                module_path(ctx, pkg, prefix)?,
                ctx.resolve_any_longident_component(*name)?,
            )),
            Longident::Lapply(..) => None,
        }
    }
    match label {
        Longident::Lident(name) => Some((
            Path::pident(pkg),
            ctx.resolve_any_longident_component(*name)?,
        )),
        Longident::Ldot(prefix, name) => Some((
            module_path(ctx, pkg, prefix)?,
            ctx.resolve_any_longident_component(*name)?,
        )),
        Longident::Lapply(..) => None,
    }
}

/// OCaml `complete_type_list ?allow_absent env nl1 lv2 (Mty_ident mty2) nl2
/// tl2` (compiler/ml/ctype.ml:2135-2169): the sorted labels `lids` with their
/// types `args`, merged with every label of the sorted `required` that the
/// module type `mty_path` defines as a public, parameterless, abstract type
/// with a manifest. That manifest is read through a fresh module `Pkg` of
/// type `mty_path` and copied without its dependency on `Pkg` at `level`
/// (`nondep_instance`, ctype.ml:2123-2131). `None` is OCaml's `Not_found`: a
/// required label the module type does not define so. With `allow_absent` a
/// label that is not found, abstract without a manifest, or whose manifest
/// depends on `Pkg` is skipped instead (ctype.ml:2156-2166).
///
/// Cost: one merge step per label of both lists; the environment with `Pkg`
/// is built, and one type lookup and one dependency-free copy of its
/// manifest made, only for a required label missing from `lids`, so two
/// packages with the same labels cost the merge alone.
fn complete_type_list(
    ctx: &TypeContext,
    env: &Env,
    required: &[crate::parser::longident::Longident],
    (level, mty_path, lids, args): (
        i32,
        Path,
        &[crate::parser::longident::Longident],
        crate::types::type_expr::TypeSlice<'_>,
    ),
    allow_absent: bool,
) -> Option<Vec<(crate::parser::longident::Longident, TypeExprRef)>> {
    use std::cmp::Ordering;

    let mut pkg_env: Option<(Ident, Env)> = None;
    let mut completed = Vec::with_capacity(lids.len().max(required.len()));
    let mut existing = lids.iter().zip(args.iter()).peekable();
    let mut required = required.iter().peekable();
    while let Some(&label) = required.peek() {
        #[cfg(test)]
        crate::tc::steps::tick();
        // ctype.ml:2141-2142: an existing label not after the required one
        // is kept; the required label is consumed when it is the same.
        if let Some(&(existing_label, ty)) = existing.peek() {
            let order = package_longident_cmp(ctx, label, existing_label);
            if order != Ordering::Less {
                completed.push((existing_label.clone(), ty));
                existing.next();
                if order == Ordering::Equal {
                    required.next();
                }
                continue;
            }
        }
        required.next();
        // ctype.ml:2136-2137: `Pkg` and the environment holding it.
        let (pkg, pkg_env) = pkg_env.get_or_insert_with(|| {
            let pkg = ctx.create_ident("Pkg");
            let mut pkg_env = env.clone();
            pkg_env.add_module(
                pkg,
                super::decl::ModuleDeclaration {
                    md_type: super::decl::ModuleType::MtyIdent(mty_path),
                    md_attributes: vec![],
                    md_loc: crate::types::DeclLoc::none(),
                    md_path: None,
                },
            );
            (pkg, pkg_env)
        });
        let found = package_label_type_path(ctx, *pkg, label).and_then(|(parent, name)| {
            let mut persistent_env = in_process_module_resolution_env(ctx);
            crate::types::typecore::lookup_type_in_resolved_path(
                &parent,
                &name,
                pkg_env,
                &mut persistent_env,
                ctx,
            )
        });
        let Some((_, _, decl)) = found else {
            if allow_absent {
                continue;
            }
            return None;
        };
        let parameterless_abstract = decl.type_arity == 0
            && matches!(decl.type_kind, super::decl::TypeKind::TypeAbstract)
            && decl.type_private == PrivateFlag::Public;
        match decl.type_manifest {
            Some(manifest) if parameterless_abstract => {
                // `nondep_instance env' lv2 id2 t2`; its `Not_found` is
                // caught like a missing label (ctype.ml:2166).
                let Some(ty) = nondep_type(ctx, pkg_env, pkg, manifest) else {
                    if allow_absent {
                        continue;
                    }
                    return None;
                };
                // At the generic level OCaml copies the copy once more
                // (`duplicate_type`); the nondep copy is already fresh.
                let ty = if level == GENERIC_LEVEL {
                    ty
                } else {
                    let old_level = ctx.current_level();
                    ctx.set_current_level(level);
                    let ty = instance(ctx, ty);
                    ctx.set_current_level(old_level);
                    ty
                };
                completed.push((label.clone(), ty));
            }
            None if parameterless_abstract && allow_absent => {}
            // ctype.ml:2164 and 2167: `Exit`, raised as `Not_found` even
            // with `allow_absent`.
            _ => return None,
        }
    }
    completed.extend(existing.map(|(label, ty)| (label.clone(), ty)));
    Some(completed)
}

/// OCaml `normalize_package_path` (compiler/ml/ctype.ml:571-582): follow the
/// module type abbreviations `module type T = U` from `path`, then the
/// module aliases of its prefix, until neither changes it. Cost: one module
/// type lookup and one prefix normalization per abbreviation followed.
pub(crate) fn normalize_package_path(ctx: &TypeContext, env: &Env, path: &Path) -> Path {
    let mut path = *path;
    loop {
        let mut persistent_env = in_process_module_resolution_env(ctx);
        if let Some(super::decl::ModuleType::MtyIdent(target)) =
            crate::types::typemod::find_modtype_expansion(&path, env, &mut persistent_env, ctx)
        {
            path = target;
            continue;
        }
        let PathView::Pdot(prefix, name, pos) = path.view() else {
            return path;
        };
        let normalized = normalize_path_full(ctx, env, prefix);
        if normalized.same(prefix) {
            return path;
        }
        path = Path::pdot_pos(normalized, *name, *pos);
    }
}

/// OCaml `eq_package_path` (compiler/ml/ctype.ml:2110-2112): the same path,
/// or the same path once both are normalized. Cost: nothing for the same
/// path, otherwise two `normalize_package_path`.
fn eq_package_path(ctx: &TypeContext, env: &Env, p1: &Path, p2: &Path) -> bool {
    p1.same(p2) || normalize_package_path(ctx, env, p1).same(&normalize_package_path(ctx, env, p2))
}

/// One side of a package comparison: the level of its type node, the
/// module type path, the constraint labels and their types.
pub(crate) type PackageSide = (
    i32,
    Path,
    super::type_expr::PackageLidsRef,
    super::type_expr::TypeRefList,
);

/// OCaml `unify_package env unify_list lv1 p1 n1 tl1 lv2 p2 n2 tl2`
/// (compiler/ml/ctype.ml:2172-2181), the package arm of unification,
/// `moregen` and `eqtype`: complete each side's constraints with the
/// manifests its module type gives the other side's labels, relate the
/// completed types with `relate`, then accept the same module type, or two
/// module types each included in the other (`Typemod.package_subtype`).
/// `None` is OCaml's `Not_found`: a label one module type does not define
/// as a manifest, or module types that differ. The flag says whether an
/// inclusion check compared an item, after which the caller forgets its
/// universal pairs ([`forget_univar_pairs`]). Cost: two
/// `complete_type_list` and one `relate` on the completed lists; for
/// different paths, two path normalizations and two module inclusion checks.
pub(crate) fn unify_package(
    ctx: &TypeContext,
    env: &Env,
    (lv1, p1, lids1, args1): PackageSide,
    (lv2, p2, lids2, args2): PackageSide,
    relate: impl FnOnce(&[TypeExprRef], &[TypeExprRef]) -> TypeResult<()>,
) -> (Option<TypeResult<()>>, bool) {
    let nl1 = ctx.package_lids(lids1);
    let nl2 = ctx.package_lids(lids2);
    let Some(ntl2) =
        complete_type_list(ctx, env, &nl1, (lv2, p2, &nl2, ctx.type_list(args2)), false)
    else {
        return (None, false);
    };
    let Some(ntl1) =
        complete_type_list(ctx, env, &nl2, (lv1, p1, &nl1, ctx.type_list(args1)), false)
    else {
        return (None, false);
    };
    let tl1: smallvec::SmallVec<[TypeExprRef; 4]> = ntl1.iter().map(|&(_, ty)| ty).collect();
    let tl2: smallvec::SmallVec<[TypeExprRef; 4]> = ntl2.iter().map(|&(_, ty)| ty).collect();
    if let Err(error) = relate(&tl1, &tl2) {
        return (Some(Err(error)), false);
    }
    if eq_package_path(ctx, env, &p1, &p2) {
        return (Some(Ok(())), false);
    }
    let side1 = (&p1, nl1.as_slice(), ctx.type_list(args1));
    let side2 = (&p2, nl2.as_slice(), ctx.type_list(args2));
    let (included, compared) = crate::types::typemod::package_subtype(ctx, env, side1, side2);
    let (included, compared) = if included {
        let (back, compared_back) = crate::types::typemod::package_subtype(ctx, env, side2, side1);
        (back, compared || compared_back)
    } else {
        (false, compared)
    };
    (included.then_some(Ok(())), compared)
}

/// Unify two types.
///
/// This is the main entry point for unification. It attempts to make
/// `t1` and `t2` equal by finding substitutions for type variables.
///
/// # Errors
///
/// Returns `TypeError::Unify` if the types cannot be unified.
pub fn unify(
    ctx: &TypeContext,
    state: &mut UnifyState,
    t1: TypeExprRef,
    t2: TypeExprRef,
) -> TypeResult<()> {
    // The depth tells the outermost call (snapshot, trace expansion) from
    // the nested ones. Like OCaml's `unify` (ctype.ml:2227-2305) it is no
    // bound: `unify3` links the first type to the second before it unifies
    // their parts (ctype.ml:2330-2331), so a cycle through recursive types
    // meets types already made equal; two types 10,000 constructors deep
    // unify on a build worker's and bsc's stacks.
    state.recursion_depth += 1;
    // OCaml's outer `unify` (ctype.ml:2589-2594) takes a snapshot so a
    // failure can `undo_compress` before expanding the trace.
    let top_snapshot = if state.recursion_depth == 1 {
        if ctx.compiler_counters_enabled() {
            crate::perf_counters::census_unify(ctx, t1, t2);
        }
        // Success mode omits diagnostic-only snapshots. A failure without
        // one requires the caller to discard and explain the whole unit.
        ctx.unify_takes_snapshot()
            .then(|| ctx.snapshot_type_state_for_undo_compress())
    } else {
        None
    };

    // Fast path: same reference
    let t1 = ctx.repr(t1);
    let t2 = ctx.repr(t2);

    if t1 == t2 {
        state.recursion_depth -= 1;
        return Ok(());
    }

    // Check if already unified (for cycles)
    if state.already_unified(t1, t2) {
        state.recursion_depth -= 1;
        return Ok(());
    }

    let has_local_constraints = state.env().is_some_and(|env| env.has_local_constraints());
    let reset_tracing = ctx.check_trace_gadt_instances(has_local_constraints);

    // Mark as being unified
    state.mark_unified(t1, t2);

    // Get descriptors
    let newtypes = if has_local_constraints {
        unify_newtypes(ctx, state, t1, t2)
    } else {
        None
    };
    let result = match newtypes {
        Some(result) => result,
        None => unify_types(ctx, state, t1, t2, t2),
    };

    let result = if let Err(TypeError::Unify(trace)) = &result {
        // Add this pair to the trace
        let mut new_trace = vec![(t1, t2)];
        new_trace.extend(trace.iter().cloned());
        Err(TypeError::Unify(new_trace))
    } else {
        result
    };

    ctx.reset_trace_gadt_instances(reset_tracing);
    state.recursion_depth -= 1;
    // OCaml's outer `unify` (ctype.ml:2589-2594) expands the whole trace with
    // `full_expand` in the unification environment.
    if state.recursion_depth == 0
        && let Err(TypeError::Unify(trace)) = &result
    {
        if let Some(snapshot) = &top_snapshot {
            ctx.undo_compress(snapshot);
        }
        if let Some(env) = state.env()
            && !state.in_expansion
        {
            record_trace_expansions(ctx, env, trace);
        }
    }
    if result.is_err() && state.recursion_depth == 0 && top_snapshot.is_none() {
        ctx.note_unexplained_unify_failure();
    }
    drop(top_snapshot);
    result
}

/// OCaml `Ctype.enforce_constraints` (ctype.ml:1292-1301) for a constructor
/// whose declaration `decl` was found: `subst` the declaration against the
/// constructor's arguments, unifying them with the constrained parameters.
/// Callers where OCaml treats a failure as impossible (typedecl.ml:769).
pub(crate) fn enforce_constraints(
    ctx: &TypeContext,
    env: &Env,
    ty: TypeExprRef,
    decl: &crate::types::TypeDeclaration,
) {
    let unified = try_enforce_constraints(ctx, env, ty, decl);
    debug_assert!(unified.is_ok(), "enforce_constraints failed to unify");
}

/// OCaml `Ctype.enforce_constraints` (ctype.ml:1292-1301), raising `Unify`
/// as typetexp.ml:369-371 expects.
pub(crate) fn try_enforce_constraints(
    ctx: &TypeContext,
    env: &Env,
    ty: TypeExprRef,
    decl: &crate::types::TypeDeclaration,
) -> TypeResult<()> {
    let ty = ctx.repr(ty);
    let args = match &*ctx.get_desc(ty) {
        TypeDesc::Tconstr { args, .. } => *args,
        _ => unreachable!("enforce_constraints expects a type constructor"),
    };
    let level = ctx.get_level(ty);
    // `subst env level Public (ref Mnil) None decl.type_params args
    // (newvar2 level)` (ctype.ml:1127-1149).
    if decl.type_params.len() != args.len() {
        return Err(TypeError::Unify(vec![]));
    }
    let body = new_var_at_level(ctx, level);
    let old_level = ctx.current_level();
    ctx.set_current_level(level);
    let body0 = ctx.new_var(None);
    let (params, body) = instance_parameterized_type(ctx, &decl.type_params, body);
    let mut state = UnifyState::new();
    state.set_env(env);
    let unified = unify(ctx, &mut state, body0, body).and_then(|()| {
        params
            .iter()
            .zip(ctx.type_list(args).iter())
            .try_for_each(|(param, arg)| unify(ctx, &mut state, *param, arg))
    });
    ctx.set_current_level(old_level);
    unified
}

/// OCaml `Ctype.rigidify` (ctype.ml:2926-2950): the variables of `ty`, with
/// open polymorphic-variant rows fixed.
fn rigidify(ctx: &TypeContext, ty: TypeExprRef) -> Vec<TypeExprRef> {
    fn walk(
        ctx: &TypeContext,
        ty: TypeExprRef,
        seen: &mut TypeExprRefSet,
        vars: &mut Vec<TypeExprRef>,
    ) {
        let ty = ctx.repr(ty);
        if !seen.insert(ty) {
            return;
        }
        let desc = ctx.get_desc(ty).into_desc();
        match desc {
            TypeDesc::Tvar(..) => {
                if !vars.contains(&ty) {
                    vars.push(ty);
                }
            }
            TypeDesc::Tvariant(row) => {
                let row = crate::types::btype::row_repr(ctx, &ctx.row_desc(row));
                let more = ctx.repr(row.row_more);
                if matches!(&*ctx.borrow_desc(more), TypeDesc::Tvar(..))
                    && !crate::types::btype::row_fixed(ctx, &row)
                {
                    let more_prime = ctx.new_type(ctx.get_desc(more).into_desc());
                    ctx.set_level(more_prime, ctx.get_level(more));
                    let fixed_row = crate::types::type_expr::RowDesc {
                        row_fields: Default::default(),
                        row_more: more_prime,
                        row_fixed: true,
                        ..row.clone()
                    };
                    let variant = ctx.new_type(TypeDesc::Tvariant(ctx.new_row_desc(fixed_row)));
                    ctx.set_level(variant, ctx.get_level(ty));
                    link_type(ctx, more, variant);
                }
                let mut children = Vec::new();
                crate::types::btype::iter_row(ctx, &row, |child| children.push(child));
                for child in children {
                    walk(ctx, child, seen, vars);
                }
                if !crate::types::btype::static_row(ctx, &row) {
                    let more = crate::types::btype::row_repr(ctx, &row).row_more;
                    walk(ctx, more, seen, vars);
                }
            }
            _ => {
                let mut children = Vec::new();
                iter_type_expr(ctx, ty, |child| children.push(child));
                for child in children {
                    walk(ctx, child, seen, vars);
                }
            }
        }
    }
    let mut vars = Vec::new();
    walk(ctx, ty, &mut TypeExprRefSet::new(), &mut vars);
    vars
}

/// OCaml `Ctype.matches` (ctype.ml:2952-2974): `ty'` is an instance of `ty`
/// without instantiating `ty`'s variables. All effects are undone except
/// `cleanup_abbrev`, which OCaml does not log.
pub(crate) fn matches(ctx: &TypeContext, env: &Env, ty: TypeExprRef, ty2: TypeExprRef) -> bool {
    ctx.clear_abbrev_memos();
    let snapshot = ctx.snapshot_type_state();
    let vars = rigidify(ctx, ty);
    let mut state = UnifyState::new();
    state.set_env(env);
    let ok = unify(ctx, &mut state, ty, ty2).is_ok() && {
        let mut seen = Vec::new();
        vars.iter().all(|&var| {
            let expanded = expand_head(ctx, env, var);
            if seen.contains(&expanded) {
                false
            } else {
                seen.push(expanded);
                matches!(&*ctx.borrow_desc(expanded), TypeDesc::Tvar(..))
            }
        })
    };
    ctx.restore_type_state(snapshot);
    ok
}

/// OCaml `full_expand` (ctype.ml:1283).
fn full_expand(ctx: &TypeContext, env: &Env, ty: TypeExprRef) -> TypeExprRef {
    ctx.repr(expand_head(ctx, env, ty))
}

/// OCaml `expand_trace` (ctype.ml:1601-1605), kept beside the raw trace.
pub(crate) fn record_trace_expansions(
    ctx: &TypeContext,
    env: &Env,
    trace: &[(TypeExprRef, TypeExprRef)],
) {
    for &(t1, t2) in trace {
        for ty in [t1, t2] {
            let ty = ctx.repr(ty);
            let expansion = full_expand(ctx, env, ty);
            ctx.record_trace_expansion(ty, expansion);
        }
    }
}

/// Unify with OCaml's `unify_var` fast path.
///
/// OCaml compiler/ml/ctype.ml:2820-2837 links a left-hand `Tvar` directly
/// after the occurs check and level update, falling back to full `unify` for
/// constructor self-occurrences and non-variable left sides.
pub fn unify_var(
    ctx: &TypeContext,
    state: &mut UnifyState,
    t1: TypeExprRef,
    t2: TypeExprRef,
) -> TypeResult<()> {
    let t1 = ctx.repr(t1);
    let t2 = ctx.repr(t2);
    if t1 == t2 {
        return Ok(());
    }

    // Only the variants are needed; read them without cloning descriptors.
    let var1 = matches!(&*ctx.borrow_desc(t1), TypeDesc::Tvar(..));
    let constr2 = matches!(&*ctx.borrow_desc(t2), TypeDesc::Tconstr { .. });
    match (var1, constr2) {
        (true, true) if deep_occur(ctx, t1, t2) => unify(ctx, state, t1, t2),
        (true, _) => {
            // OCaml compiler/ml/ctype.ml:2820-2837 `unify_var`
            // performs `occur`, lowers levels, and links directly. It does
            // not call `occur_univar`; that check belongs to the full
            // `unify1_var` path at ctype.ml:2278-2286.
            // OCaml compiler/ml/ctype.ml:2618 `occur env t1 t2`.
            if occur_check(ctx, state.env(), state.mode, t1, t2).is_err() {
                return Err(TypeError::Unify(vec![(t1, t2)]));
            }
            let level = ctx.get_level(t1);
            let lowered = if let Some(env) = state.env() {
                update_level_checked(ctx, env, level, t2)
            } else {
                update_level(ctx, level, t2);
                Ok(())
            };
            // OCaml ctype.ml:2617-2625: `update_level` raising aborts before
            // `link_type`, and the trace starts with the variable pair.
            if let Err(TypeError::Unify(trace)) = lowered {
                let mut full = vec![(t1, t2)];
                full.extend(trace);
                // ctype.ml:2622-2625: `unify_var` expands its trace.
                if let Some(env) = state.env()
                    && !state.in_expansion
                {
                    record_trace_expansions(ctx, env, &full);
                }
                return Err(TypeError::Unify(full));
            }
            link_type(ctx, t1, t2);
            Ok(())
        }
        _ => unify(ctx, state, t1, t2),
    }
}

// Match OCaml ctype.ml unify2/unify3 alias-expansion linking direction.
// OCaml still picks a relinking direction when both sides expanded:
//   if t1 == t1' || t2 != t2' then unify3 t1 t1' t2 t2'
//   else unify3 t2 t2' t1 t1'
// and unify3 links t1' -> t2 for expression-mode unification.
// We mirror that branch choice so alias identity is preserved for both
// one-sided and two-sided expansion cases.
fn unify_after_expansion(
    ctx: &TypeContext,
    state: &mut UnifyState,
    t1: TypeExprRef,
    t1_expanded: TypeExprRef,
    t2: TypeExprRef,
    t2_expanded: TypeExprRef,
) -> TypeResult<()> {
    let t1_changed = t1_expanded != t1;
    let t2_changed = t2_expanded != t2;

    // Match OCaml unify2 branching:
    //   if t1 == t1' || t2 != t2' then unify3(t1,t1',t2,t2')
    //   else unify3(t2,t2',t1,t1')
    // Swap only when left changed and right did not.
    let swap = t1_changed && !t2_changed;
    let lhs = if swap { t2_expanded } else { t1_expanded };
    let rhs = if swap { t1_expanded } else { t2_expanded };
    let relink_target = if swap { t1 } else { t2 };
    let swap_trace = |result: TypeResult<()>| -> TypeResult<()> {
        match result {
            Err(TypeError::Unify(trace)) if swap => Err(TypeError::Unify(
                trace
                    .into_iter()
                    .map(|(left, right)| (right, left))
                    .collect(),
            )),
            other => other,
        }
    };

    let lhs = ctx.repr(lhs);
    let rhs = ctx.repr(rhs);
    if lhs == rhs {
        // OCaml ctype.ml:2348 returns immediately when the expanded heads are
        // physically equal; the unify3 relink at lines 2393-2397 is not run.
        return Ok(());
    }
    {
        // OCaml `unify3` (compiler/ml/ctype.ml:2181-2192) handles type
        // variables before anything else: `occur`, `occur_univar`, then link
        // the expanded variable to the ORIGINAL opposite side. unify2 always
        // reaches unify3, including when neither head was expanded.
        let swap = t1_changed && !t2_changed;
        let (left, left_exp, right, right_exp) = if swap {
            (t2, ctx.repr(t2_expanded), t1, ctx.repr(t1_expanded))
        } else {
            (t1, ctx.repr(t1_expanded), t2, ctx.repr(t2_expanded))
        };
        let left_is_var = matches!(&*ctx.borrow_desc(left_exp), TypeDesc::Tvar(..));
        let right_is_var = matches!(&*ctx.borrow_desc(right_exp), TypeDesc::Tvar(..));
        let left_is_univar = matches!(&*ctx.borrow_desc(left_exp), TypeDesc::Tunivar(..));
        let right_is_univar = matches!(&*ctx.borrow_desc(right_exp), TypeDesc::Tunivar(..));
        if !(left_is_univar && right_is_univar) {
            let var_link = if left_is_var {
                Some((left_exp, ctx.repr(right)))
            } else if right_is_var {
                Some((right_exp, ctx.repr(left)))
            } else {
                None
            };
            if let Some((var, target)) = var_link {
                if var == target {
                    return Ok(());
                }
                // `occur` raises `Unify []`; the caller's `unify` adds (t1, t2).
                occur_check(ctx, state.env(), state.mode, var, target)?;
                if let Some(env) = state.env() {
                    occur_univar(ctx, env, target)?;
                }
                link_type(ctx, var, target);
                return Ok(());
            }
        }
    }
    if !t1_changed && !t2_changed {
        // OCaml's unify2 calls unify3 directly here (ctype.ml:2169); the
        // pair the nested `unify` adds to a failure trace is not part of
        // OCaml's trace.
        let (e1, e2) = (ctx.repr(t1_expanded), ctx.repr(t2_expanded));
        return match unify(ctx, state, t1_expanded, t2_expanded) {
            Err(TypeError::Unify(mut trace)) if trace.first() == Some(&(e1, e2)) => {
                trace.remove(0);
                Err(TypeError::Unify(trace))
            }
            other => other,
        };
    }

    {
        let lhs_desc = ctx.get_desc(lhs);
        let rhs_desc = ctx.get_desc(rhs);
        if let (
            TypeDesc::Tconstr {
                path: path1,
                args: args1,
                ..
            },
            TypeDesc::Tconstr {
                path: path2,
                args: args2,
                ..
            },
        ) = (&*lhs_desc, &*rhs_desc)
            && path1.same(path2)
            && args1.len() == args2.len()
        {
            let same_path = *path1;
            let pairs: TypePairs = ctx
                .type_list(args1)
                .iter()
                .zip(ctx.type_list(args2).iter())
                .collect();

            // ctype.ml:2178: `d1` is restored if unification fails.
            let lhs_desc = ctx.get_desc(lhs).into_desc();
            if state.mode != crate::types::UnifyMode::Pattern {
                // OCaml unify3 Expression mode (compiler/ml/ctype.ml:2198-2201):
                // `occur !env t1' t2'` before `link_type t1' t2`.
                occur_check(ctx, state.env(), state.mode, lhs, rhs)?;
                // OCaml ctype.ml:2393-2414 links the selected expanded
                // side to the original opposite side before unifying
                // constructor arguments, so nested alias spelling follows
                // the original argument type.
                let to_ty = ctx.repr(relink_target);
                if lhs != to_ty && !deep_occur(ctx, lhs, rhs) {
                    ctx.set_desc(lhs, TypeDesc::Tlink(to_ty));
                }
            }

            let original_lhs = if swap { t2 } else { t1 };
            if let Err(err) = unify_same_path_constructor_args(
                ctx,
                state,
                lhs,
                original_lhs,
                relink_target,
                &same_path,
                pairs,
            ) {
                // ctype.ml:2321-2323 `with Unify trace -> t1'.desc <- d1`.
                ctx.set_desc(lhs, lhs_desc);
                return swap_trace(Err(err));
            }

            return Ok(());
        }
    }

    if state.mode == crate::types::UnifyMode::Pattern {
        // OCaml runs unify3 on the expanded pair without a trace entry of
        // its own (ctype.ml:2169-2173); drop the pair the nested `unify`
        // adds.
        return swap_trace(match unify(ctx, state, lhs, rhs) {
            Err(TypeError::Unify(mut trace)) if trace.first() == Some(&(lhs, rhs)) => {
                trace.remove(0);
                Err(TypeError::Unify(trace))
            }
            other => other,
        });
    }

    // OCaml `unify3` in expression mode (compiler/ml/ctype.ml:2304-2440):
    // `create_recursion` is read before the link (2309; `t2 != t2'` holds,
    // since the selected original side is always one that was expanded);
    // then `occur t1' t2'` and `link_type t1' t2` link the expanded head to
    // the ORIGINAL opposite side before the children are unified
    // (2330-2331), and a failure puts `d1` back (2437). `unify_types` does
    // the occurrence check, the link to `relink_target` and the restore in
    // each structural arm.
    let create_recursion = deep_occur(ctx, lhs, relink_target);
    swap_trace(unify_types(ctx, state, lhs, rhs, relink_target))?;
    if create_recursion && let Some(env) = state.env() {
        repair_recursion(ctx, env, relink_target, rhs)?;
    }
    Ok(())
}

/// OCaml `unify3`'s `create_recursion` repair (compiler/ml/ctype.ml:2428-2436)
/// after the children of a pair whose original side `t2` expanded to
/// `t2_expanded`: while `t2` itself (not its representative) is still a
/// constructor, forget its memorized expansion, expand it again, and link it
/// to `t2_expanded` when the new expansion is not closed over `t2`'s
/// arguments. One memo-chain walk, one `expand_head_unif` and one
/// [`closed_parameterized_type`] walk.
fn repair_recursion(
    ctx: &TypeContext,
    env: &Env,
    t2: TypeExprRef,
    t2_expanded: TypeExprRef,
) -> TypeResult<()> {
    let (path, args, abbrev) = match &*ctx.borrow_desc(t2) {
        TypeDesc::Tconstr { path, args, abbrev } => (*path, *args, *abbrev),
        // ctype.ml:2436: "t2 has already been expanded by update_level".
        _ => return Ok(()),
    };
    ctx.forget_abbrev(abbrev, &path);
    let expansion = expand_head_unif(ctx, env, t2)?;
    if !closed_parameterized_type(ctx, ctx.type_list(args).iter(), expansion) {
        link_type(ctx, ctx.repr(t2), ctx.repr(t2_expanded));
    }
    Ok(())
}

/// OCaml `closed_parameterized_type params ty` (compiler/ml/ctype.ml:441-451):
/// whether every type variable reachable from `ty` without passing through a
/// node reachable from `params` is reachable from `params`, that is, whether
/// `ty` has no variable outside `params`. As in OCaml's `free_vars_rec`
/// (ctype.ml:408-423), the row variable of a static polymorphic variant is
/// not visited. One explicit stack and one visited set: one step per node
/// reachable from `params` and from `ty`, each node visited once.
fn closed_parameterized_type(
    ctx: &TypeContext,
    params: impl Iterator<Item = TypeExprRef>,
    ty: TypeExprRef,
) -> bool {
    let mut seen = TypeExprRefSet::new();
    let mut work: Vec<TypeExprRef> = params.collect();
    // `List.iter mark_type params`: everything reachable from the parameters.
    while let Some(node) = work.pop() {
        let node = ctx.repr(node);
        if !seen.insert(node) {
            continue;
        }
        #[cfg(test)]
        crate::tc::steps::tick();
        iter_type_expr(ctx, node, |child| work.push(child));
    }
    // `closed_type ty`: a variable not marked by the parameters is free.
    work.push(ty);
    while let Some(node) = work.pop() {
        let node = ctx.repr(node);
        if !seen.insert(node) {
            continue;
        }
        #[cfg(test)]
        crate::tc::steps::tick();
        match &*ctx.borrow_desc(node) {
            TypeDesc::Tvar(..) => return false,
            // `Tobject ty -> free_vars_rec false ty`: the fields only.
            TypeDesc::Tobject { fields, .. } => {
                work.push(*fields);
                continue;
            }
            TypeDesc::Tvariant(row) => {
                let row = crate::types::btype::row_repr(ctx, &ctx.row_desc(*row));
                crate::types::btype::iter_row(ctx, &row, |child| work.push(child));
                if !crate::types::btype::static_row(ctx, &row) {
                    work.push(row.row_more);
                }
                continue;
            }
            _ => {}
        }
        iter_type_expr(ctx, node, |child| work.push(child));
    }
    true
}

/// OCaml `free_variables ty = []` (compiler/ml/ctype.ml:431-434): `ty` has
/// no type variable. Cost: one step per node reachable from `ty`.
pub(crate) fn is_closed_type(ctx: &TypeContext, ty: TypeExprRef) -> bool {
    closed_parameterized_type(ctx, std::iter::empty(), ty)
}

/// OCaml `has_cached_expansion` (ctype.ml:1688-1692): whether the chain `memo`
/// memorizes an expansion of `path`. Cost: one step per cell before it, all
/// cells for a miss.
fn has_cached_expansion(ctx: &TypeContext, path: &Path, mut memo: AbbrevMemoRef) -> bool {
    loop {
        #[cfg(test)]
        crate::tc::steps::tick();
        match ctx.get_abbrev_memo(memo) {
            AbbrevMemo::Mnil => return false,
            AbbrevMemo::Mcons {
                path: cached_path,
                next,
                ..
            } => {
                if path.same(&cached_path) {
                    return true;
                }
                memo = next;
            }
            AbbrevMemo::Mlink(next) => {
                memo = next;
            }
        }
    }
}

/// Internal unification logic: OCaml's `unify3` (compiler/ml/ctype.ml:2304-2440)
/// on `t1` against `t2`, reached directly or through the expansion cases.
/// The arms that link `t1` before the children link it to `link_to`: OCaml's
/// original `t2` where `t2` is `t2'` expanded (ctype.ml:2330-2331), `t2`
/// itself otherwise. Passing the target costs nothing beyond the argument.
fn unify_types(
    ctx: &TypeContext,
    state: &mut UnifyState,
    t1: TypeExprRef,
    t2: TypeExprRef,
    link_to: TypeExprRef,
) -> TypeResult<()> {
    let t1 = ctx.repr(t1);
    let t2 = ctx.repr(t2);
    if t1 == t2 {
        return Ok(());
    }

    let same_nullary = match (&*ctx.borrow_desc(t1), &*ctx.borrow_desc(t2)) {
        (
            TypeDesc::Tconstr {
                path: path1,
                args: args1,
                abbrev: abbrev1,
                ..
            },
            TypeDesc::Tconstr {
                path: path2,
                args: args2,
                abbrev: abbrev2,
                ..
            },
        ) => {
            args1.is_empty()
                && args2.is_empty()
                && path1.same(path2)
                && !(has_cached_expansion(ctx, path1, *abbrev1) || has_cached_expansion(ctx, path2, *abbrev2))
        }
        _ => false,
    };
    if same_nullary {
        // `update_level !env t1.level t2` (ctype.ml:2256), which refuses a
        // member of an instance set (587-589).
        update_level_with_gadt_instances(ctx, state.env(), ctx.get_level(t1), t2)?;
        link_type(ctx, t1, t2);
        return Ok(());
    }

    // Match OCaml update-level behavior before structural matching.
    if let Some(env) = state.env() {
        // `unify2` (ctype.ml:2276-2286) expands both heads before it lowers
        // them. It shows in two places. Where instances are traced, the
        // expansion puts an abbreviation in its instance set, so the lowering
        // refuses the type itself, which the error then names, and not its
        // expansion. And a generic type can hold the parameters of the
        // declaration it is expanded with (`check_constraints_rec` matches
        // the types of a declaration, not copies): lowered first, they are no
        // longer copied by the expansion, which unifies them with their own
        // arguments.
        // A variable gets to `unify2` only against a constructor it occurs in
        // (2239-2240).
        let reaches_unify2 = |ty, other| match &*ctx.borrow_desc(ty) {
            TypeDesc::Tvar(..) => {
                matches!(&*ctx.borrow_desc(other), TypeDesc::Tconstr { .. }) && deep_occur(ctx, ty, other)
            }
            _ => true,
        };
        let generic = |ty| ctx.get_level(ty) == GENERIC_LEVEL;
        let expands_first = generic(t1) || generic(t2) || expands_gadt_instances(ctx, env);
        let (head1, head2) = if expands_first && reaches_unify2(t1, t2) && reaches_unify2(t2, t1) {
            expand_heads_unif(ctx, env, t1, t2)?
        } else {
            (t1, t2)
        };
        let lv = std::cmp::min(ctx.get_level(head1), ctx.get_level(head2));
        // OCaml ctype.ml:2285-2286 `update_level !env lv t2; update_level !env lv t1`.
        update_level_checked(ctx, env, lv, t2)?;
        update_level_checked(ctx, env, lv, t1)?;
    }

    // Re-repr after update_level_expand may have linked types.
    let t1 = ctx.repr(t1);
    let t2 = ctx.repr(t2);
    if t1 == t2 {
        return Ok(());
    }

    // The type-variable cases below read only the two descriptors' variants;
    // take them without cloning the descriptors (arms in the same order and
    // with the same guards as the full match).
    let (var1, constr1) = {
        let desc = ctx.borrow_desc(t1);
        (
            matches!(&*desc, TypeDesc::Tvar(..)),
            matches!(&*desc, TypeDesc::Tconstr { .. }),
        )
    };
    let (var2, constr2) = {
        let desc = ctx.borrow_desc(t2);
        (
            matches!(&*desc, TypeDesc::Tvar(..)),
            matches!(&*desc, TypeDesc::Tconstr { .. }),
        )
    };
    if var1 || var2 {
        // OCaml compiler/ml/ctype.ml:2280-2286 and 2302-2304: `unify1_var`
        // of the variable side with the other one, unless the other side is
        // a constructor the variable occurs in (see the full match below).
        let (var, ty, ty_is_constr) = if var1 {
            (t1, t2, constr2)
        } else {
            (t2, t1, constr1)
        };
        // Three checks precede the link, each a walk over `ty`: `deep_occur`,
        // `occur` and `occur_univar`. One walk settles all of them for the
        // usual small type that holds neither the variable nor a universal
        // variable.
        let facts = binding_facts(ctx, var, ty);
        if !facts.is_some_and(|facts| facts.var_free) {
            if ty_is_constr && state.env().is_some() && deep_occur(ctx, var, ty) {
                let env = state.env().expect("checked above");
                let (exp1, exp2) = expand_heads_unif(ctx, env, t1, t2)?;
                return unify_after_expansion(ctx, state, t1, exp1, t2, exp2);
            }
            occur_check(ctx, state.env(), state.mode, var, ty)?;
        }
        if let Some(env) = state.env()
            && !facts.is_some_and(|facts| facts.univar_free)
        {
            occur_univar(ctx, env, ty)?;
        }
        return unify1_var_link(ctx, state, var, ty);
    }

    let desc1 = ctx.get_desc(t1);
    let desc2 = ctx.get_desc(t2);

    // Match on both descriptors
    match (&*desc1, &*desc2) {
        // Type-variable cases were handled above.

        // Universal type variables
        // ctype.ml unify: `Tunivar _, Tunivar _ -> unify_univar t1 t2
        // !univar_pairs; update_level !env t1.level t2; link_type t1 t2`.
        (TypeDesc::Tunivar(..), TypeDesc::Tunivar(..)) => {
            unify_univar(ctx, state, t1, t2)?;
            // As OCaml has it. No program is known in which a universal
            // variable is in an instance set, so none is known to need it.
            update_level_with_gadt_instances(ctx, state.env(), ctx.get_level(t1), t2)?;
            link_type(ctx, t1, t2);
            Ok(())
        }

        // compiler/ml/ctype.ml:2204-2218: n-ary arrows unify only when
        // parameter counts agree and labels are pairwise compatible.
        (
            TypeDesc::Tarrow {
                args: args1,
                ret: ret1,
            },
            TypeDesc::Tarrow {
                args: args2,
                ret: ret2,
            },
        ) if args1.len() == args2.len()
            && ctx
                .type_args(args1)
                .iter()
                .zip(ctx.type_args(args2).iter())
                .all(|(a1, a2)| {
                    a1.label().same_label(a2.label())
                        || (state.mode == UnifyMode::Pattern
                            && !(a1.label().is_optional() || a2.label().is_optional()))
                }) =>
        {
            let original_desc1 = *desc1;
            let args1 = *args1;
            let args2 = *args2;
            let ret1 = *ret1;
            let ret2 = *ret2;

            // ctype.ml:2197-2201: in Expression mode unify3 runs
            // `occur !env t1' t2'` before linking and unifying children.
            if state.mode == UnifyMode::Expression {
                occur_check(ctx, state.env(), state.mode, t1, t2)?;
            }
            // OCaml links t1' to the original t2 (`link_to`) before recursively unifying children.
            link_type(ctx, t1, link_to);
            let result = (|| {
                for (arg1, arg2) in ctx.type_args(args1).iter().zip(ctx.type_args(args2).iter()) {
                    unify(ctx, state, arg1.typ, arg2.typ)?;
                }
                unify(ctx, state, ret1, ret2)
            })();
            if matches!(result, Err(TypeError::Unify(_))) {
                ctx.set_desc(t1, original_desc1);
            }
            result
        }

        // Tuple types
        (TypeDesc::Ttuple(tl1), TypeDesc::Ttuple(tl2)) => {
            if tl1.len() != tl2.len() {
                return Err(TypeError::Unify(vec![]));
            }

            let original_desc1 = *desc1;
            let pairs: Vec<_> = ctx
                .type_list(tl1)
                .iter()
                .zip(ctx.type_list(tl2).iter())
                .collect();

            // ctype.ml:2197-2201: in Expression mode unify3 runs
            // `occur !env t1' t2'` before linking and unifying children.
            if state.mode == UnifyMode::Expression {
                occur_check(ctx, state.env(), state.mode, t1, t2)?;
            }
            // OCaml links t1' to the original t2 (`link_to`) BEFORE recursing into children
            link_type(ctx, t1, link_to);

            let result = (|| {
                for (a, b) in pairs {
                    unify(ctx, state, a, b)?;
                }

                Ok(())
            })();

            if matches!(result, Err(TypeError::Unify(_))) {
                ctx.set_desc(t1, original_desc1);
            }

            result
        }

        // Type constructors
        (
            TypeDesc::Tconstr {
                path: path1,
                args: args1,
                ..
            },
            TypeDesc::Tconstr {
                path: path2,
                args: args2,
                ..
            },
        ) => {
            if !path1.same(path2) {
                if let Some(env) = state.env() {
                    // OCaml compiler/ml/ctype.ml:2338-2344 (`unify2`) expands
                    // both constructor heads before the constructor-path cases
                    // at ctype.ml:2412-2414 are considered.
                    let (exp1, exp2) = expand_heads_unif(ctx, env, t1, t2)?;
                    if exp1 != t1 || exp2 != t2 {
                        return unify_after_expansion(ctx, state, t1, exp1, t2, exp2);
                    }
                }
                // OCaml compiler/ml/ctype.ml:2413-2433 only takes the
                // constructor argument-only path for `Path.same`; divergent
                // stamps with the same printed path fall through to normal
                // expansion, equation generation, or failure.
                if let Some(env) = state.env() {
                    let norm1 = normalize_path_full(ctx, env, path1);
                    let norm2 = normalize_path_full(ctx, env, path2);
                    if norm1.same(&norm2) && args1.len() == args2.len() {
                        let pairs: Vec<_> = ctx
                            .type_list(args1)
                            .iter()
                            .zip(ctx.type_list(args2).iter())
                            .collect();
                        let p1_changed = !norm1.same(path1);
                        let p2_changed = !norm2.same(path2);
                        let p1_persistent = path_root_is_persistent(path1);
                        let p2_persistent = path_root_is_persistent(path2);
                        if p1_changed && !p2_changed && p1_persistent && p2_persistent {
                            link_type(ctx, t2, t1);
                            for (a, b) in pairs {
                                unify(ctx, state, a, b)?;
                            }
                            return Ok(());
                        } else if p2_changed && !p1_changed && p1_persistent && p2_persistent {
                            link_type(ctx, t1, t2);
                            for (a, b) in pairs {
                                unify(ctx, state, a, b)?;
                            }
                            return Ok(());
                        }
                        // When a local target path normalizes through a current
                        // letmodule alias (e.g. Int32Array.t -> Array.t), keep
                        // the unchanged alias path as the representative so the
                        // typedtree matches OCaml's local-alias spelling.
                        if p1_changed
                            && !p2_changed
                            && !p1_persistent
                            && !p2_persistent
                            && norm1.same(path2)
                        {
                            link_type(ctx, t1, t2);
                            for (a, b) in pairs {
                                unify(ctx, state, a, b)?;
                            }
                            return Ok(());
                        } else if p2_changed
                            && !p1_changed
                            && !p1_persistent
                            && !p2_persistent
                            && norm2.same(path1)
                        {
                            link_type(ctx, t2, t1);
                            for (a, b) in pairs {
                                unify(ctx, state, a, b)?;
                            }
                            return Ok(());
                        }
                    }
                }

                // Paths differ after `expand_head_unif`; match OCaml
                // compiler/ml/ctype.ml:2413-2433 by leaving the constructor
                // argument path unless the expanded paths are `Path.same`.
                // Extract paths for potential GADT equation handling (nullary Tconstr only)
                let gadt_path1 = if args1.is_empty() {
                    Some(*path1)
                } else {
                    None
                };
                let gadt_path2 = if args2.is_empty() {
                    Some(*path2)
                } else {
                    None
                };


                if state.generate_equations {
                    if let Some(result) =
                        unify_gadt_equation(ctx, state, t1, t2, gadt_path1, gadt_path2)
                    {
                        return result;
                    }
                }

                if state.mode == UnifyMode::Pattern {
                    return unify_pattern_constructor_mismatch(ctx, state, t1, t2);
                }
                return Err(TypeError::Unify(vec![]));
            }

            if args1.len() != args2.len() {
                return Err(TypeError::Unify(vec![]));
            }

            let same_path = *path1;
            let args1 = *args1;
            let args2 = *args2;

            // OCaml ctype.ml:2338-2414 runs same-constructor cases through
            // `unify2`, expanding abbreviations before structurally comparing
            // arguments. This keeps phantom parameters of manifest aliases
            // (for example `type t<'k, 'id> = N.t<'k>`) out of result unification.
            if let Some(env) = state.env() {
                // OCaml compiler/ml/ctype.ml:2341-2344 expands constructor
                // heads during unification with `expand_head_unif`, not the
                // general safe `expand_head`. Keep the same mode here so
                // persistent aliases such as `Stdlib.Lazy.t` do not repeatedly
                // allocate normalized-but-still-abstract heads before argument
                // unification.
                let (exp1, exp2) = expand_heads_unif(ctx, env, t1, t2)?;
                if exp1 != t1 || exp2 != t2 {
                    return unify_after_expansion(ctx, state, t1, exp1, t2, exp2);
                }
            }

            // OCaml ctype.ml:2412-2414: after abbreviation expansion, equal
            // concrete constructor paths unify their full argument lists.
            let pairs: TypePairs = ctx
                .type_list(args1)
                .iter()
                .zip(ctx.type_list(args2).iter())
                .collect();

            // ctype.ml:2197-2201: in Expression mode unify3 runs
            // `occur !env t1' t2'` before linking and unifying children.
            if state.mode == UnifyMode::Expression {
                occur_check(ctx, state.env(), state.mode, t1, t2)?;
            }
            unify_same_path_constructor_args(ctx, state, t1, t1, t2, &same_path, pairs)?;

            if state.mode != crate::types::UnifyMode::Pattern {
                let mut link_source = t1;
                if let Some(env) = state.env() {
                    let desc = ctx.get_desc(t1);
                    if let TypeDesc::Tconstr { path, args, .. } = &*desc {
                        let path_norm = normalize_path_full(ctx, env, path);
                        if path_norm != *path {
                            link_source = ctx.new_constr(path_norm, ctx.type_list(args).to_vec());
                        } else if let Some(expanded) = try_expand_head(ctx, env, t1) {
                            let expanded = ctx.repr(expanded);
                            if expanded != t1 {
                                link_source = expanded;
                            }
                        }
                    }
                }
                let source = ctx.repr(link_source);
                let target = ctx.repr(t2);
                if source != target && !deep_occur(ctx, source, target) {
                    link_type(ctx, source, target);
                }
            }

            Ok(())
        }

        // Polymorphic types
        (
            TypeDesc::Tpoly {
                body: body1,
                vars: vars1,
            },
            TypeDesc::Tpoly {
                body: body2,
                vars: vars2,
            },
        ) => {
            let original_desc1 = *desc1;
            let body1 = *body1;
            let body2 = *body2;
            let vars1 = ctx.type_list(*vars1);
            let vars2 = ctx.type_list(*vars2);

            // ctype.ml:2197-2201: in Expression mode unify3 runs
            // `occur !env t1' t2'` before linking and unifying children.
            if state.mode == UnifyMode::Expression {
                occur_check(ctx, state.env(), state.mode, t1, t2)?;
            }
            // OCaml links t1' to the original t2 (`link_to`) BEFORE recursing into children
            link_type(ctx, t1, link_to);

            // ctype.ml unify3: `Tpoly (t1, []), Tpoly (t2, []) -> unify env
            // t1 t2 | Tpoly (t1, tl1), Tpoly (t2, tl2) -> enter_poly !env
            // univar_pairs t1 tl1 t2 tl2 (unify env)`.
            let result = if vars1.is_empty() && vars2.is_empty() {
                unify(ctx, state, body1, body2)
            } else {
                unify_enter_poly(ctx, state, body1, vars1, body2, vars2)
            };

            if matches!(result, Err(TypeError::Unify(_))) {
                ctx.set_desc(t1, original_desc1);
            }

            result
        }

        // Nil types (for objects)
        (TypeDesc::Tnil, TypeDesc::Tnil) => {
            link_type(ctx, t1, link_to);
            Ok(())
        }

        // Variant types
        (TypeDesc::Tvariant(row1), TypeDesc::Tvariant(row2)) => {
            let original_desc1 = *desc1;
            let row1 = ctx.row_desc(row1);
            let row2 = ctx.row_desc(row2);

            if state.mode == UnifyMode::Expression {
                // ctype.ml:2197-2201: in Expression mode unify3 runs
                // `occur !env t1' t2'` before linking and unifying children.
                occur_check(ctx, state.env(), state.mode, t1, t2)?;
                // OCaml links t1' to the original t2 (`link_to`) BEFORE recursing into children
                link_type(ctx, t1, link_to);
                let result = unify_rows(ctx, state, &row1, &row2);
                if matches!(result, Err(TypeError::Unify(_))) {
                    ctx.set_desc(t1, original_desc1);
                }
                return result;
            }
            // ctype.ml:2400-2411: in Pattern mode a row clash is undone and
            // retried as a constructor mismatch: both sides are reified and,
            // when generating equations, only their compatibility is tested.
            // The snapshot also undoes the link of t1.
            let snap = ctx.snapshot_type_state();
            link_type(ctx, t1, link_to);
            match unify_rows(ctx, state, &row1, &row2) {
                Err(TypeError::Unify(_)) => {
                    ctx.restore_type_state(snap);
                    unify_pattern_constructor_mismatch(ctx, state, t1, t2)
                }
                other => {
                    drop(snap);
                    other
                }
            }
        }

        // Object types
        (
            TypeDesc::Tobject {
                fields: fields1, ..
            },
            TypeDesc::Tobject {
                fields: fields2, ..
            },
        ) => {
            let original_desc1 = *desc1;
            let fields1 = *fields1;
            let fields2 = *fields2;

            // ctype.ml:2197-2201: in Expression mode unify3 runs
            // `occur !env t1' t2'` before linking and unifying children.
            if state.mode == UnifyMode::Expression {
                occur_check(ctx, state.env(), state.mode, t1, t2)?;
            }
            // OCaml links t1' to the original t2 (`link_to`) BEFORE recursing into children
            link_type(ctx, t1, link_to);

            let result = unify_object_fields(ctx, state, fields1, fields2);
            if matches!(result, Err(TypeError::Unify(_))) {
                ctx.set_desc(t1, original_desc1);
            }
            result
        }

        // ctype.ml unify3 `Tfield _, Tfield _` (special case for GADTs):
        // `unify_fields env t1' t2'`, without linking.
        (TypeDesc::Tfield { .. }, TypeDesc::Tfield { .. }) => {
            unify_object_fields(ctx, state, t1, t2)
        }

        // Package types
        (
            TypeDesc::Tpackage {
                path: path1,
                lids: lids1,
                args: args1,
            },
            TypeDesc::Tpackage {
                path: path2,
                lids: lids2,
                args: args2,
            },
        ) => {
            let original_desc1 = *desc1;
            let side1 = (ctx.get_level(t1), *path1, *lids1, *args1);
            let side2 = (ctx.get_level(t2), *path2, *lids2, *args2);
            let env = state.env().cloned().unwrap_or_else(Env::empty);

            // ctype.ml:2330-2331: in Expression mode unify3 runs
            // `occur !env t1' t2'` and links t1' to the original t2 before
            // the arms.
            if state.mode == UnifyMode::Expression {
                occur_check(ctx, state.env(), state.mode, t1, t2)?;
            }
            link_type(ctx, t1, link_to);

            // ctype.ml:2416-2424.
            let (result, compared) = unify_package(ctx, &env, side1, side2, |tl1, tl2| {
                if tl1.len() != tl2.len() {
                    return Err(TypeError::Unify(vec![]));
                }
                for (&a, &b) in tl1.iter().zip(tl2) {
                    unify(ctx, state, a, b)?;
                }
                Ok(())
            });
            if compared {
                forget_univar_pairs(&state.univar_pairs, &mut state.univar_floor);
            }
            let result = match result {
                Some(result) => result,
                None if state.mode == UnifyMode::Expression => Err(TypeError::Unify(vec![])),
                None => ctx
                    .type_list(side1.3)
                    .iter()
                    .chain(ctx.type_list(side2.3).iter())
                    .try_for_each(|ty| reify_in_unify_state(ctx, state, ty)),
            };
            // ctype.ml:2437: a failure puts t1's descriptor back.
            if matches!(result, Err(TypeError::Unify(_))) {
                ctx.set_desc(t1, original_desc1);
            }
            result
        }

        // Substitution types (used during copying)
        (TypeDesc::Tsubst(sub1), _) => {
            let sub1 = *sub1;
            unify(ctx, state, sub1, t2)
        }

        (_, TypeDesc::Tsubst(sub2)) => {
            let sub2 = *sub2;
            unify(ctx, state, t1, sub2)
        }

        // Link types (should have been resolved by repr)
        (TypeDesc::Tlink(link1), _) => {
            let link1 = *link1;
            unify(ctx, state, link1, t2)
        }

        (_, TypeDesc::Tlink(link2)) => {
            let link2 = *link2;
            unify(ctx, state, t1, link2)
        }

        // Tpoly with empty vars: unwrap and retry
        (TypeDesc::Tpoly { body, vars }, _) if vars.is_empty() => {
            let body = *body;
            unify(ctx, state, body, t2)
        }
        (_, TypeDesc::Tpoly { body, vars }) if vars.is_empty() => {
            let body = *body;
            unify(ctx, state, t1, body)
        }

        // Types don't match — try fully expanding type aliases as last resort
        _ => {
            let is_constr1 = matches!(&*desc1, TypeDesc::Tconstr { .. });
            let is_constr2 = matches!(&*desc2, TypeDesc::Tconstr { .. });
            // Extract paths for GADT equation checks (nullary Tconstr only)
            let path1_for_gadt = match &*desc1 {
                TypeDesc::Tconstr { path, args, .. } if args.is_empty() => Some(*path),
                _ => None,
            };
            let path2_for_gadt = match &*desc2 {
                TypeDesc::Tconstr { path, args, .. } if args.is_empty() => Some(*path),
                _ => None,
            };

            if is_constr1 || is_constr2 {
                if let Some(env) = state.env() {
                    // `unify2` (ctype.ml:2279-2282). A clash leaves the
                    // unification: to undo it here would forget the memory of
                    // the expansions that are still running, and each would
                    // start again.
                    let (exp1, exp2) = expand_heads_unif(ctx, env, t1, t2)?;
                    // Only retry if at least one side actually changed
                    if exp1 != t1 || exp2 != t2 {
                        return unify_after_expansion(ctx, state, t1, exp1, t2, exp2);
                    }
                }
            }

            // GADT equation handling (OCaml ctype.ml:2370-2392)
            if state.generate_equations {
                if let Some(result) =
                    unify_gadt_equation(ctx, state, t1, t2, path1_for_gadt, path2_for_gadt)
                {
                    return result;
                }
            }

            if (is_constr1 || is_constr2) && state.mode == UnifyMode::Pattern {
                return unify_pattern_constructor_mismatch(ctx, state, t1, t2);
            }
            Err(TypeError::Unify(vec![]))
        }
    }
}

// ============================================================================
// Row Unification
// ============================================================================

/// Sort row fields alphabetically by label, matching OCaml's `sort_row_fields`.
pub(crate) type RowFieldEntryRef<'a> = (&'a Label, &'a RowField);
pub(crate) type RowPairRef<'a, 'b> = (&'a str, &'a RowField, &'b RowField);

fn sort_row_fields<'a>(fields: &'a [(Label, RowField)]) -> Vec<RowFieldEntryRef<'a>> {
    let mut sorted: Vec<_> = fields.iter().map(|(label, field)| (label, field)).collect();
    sorted.sort_by_key(|(a, _)| *a);
    sorted
}

fn row_fields_are_strictly_sorted(fields: &[(Label, RowField)]) -> bool {
    fields.windows(2).all(|pair| pair[0].0 < pair[1].0)
}

/// Merge two sorted row field lists, matching OCaml's `merge_rf`.
/// Returns (r1, r2, pairs) where:
/// - r1: fields only in fi1 (sorted)
/// - r2: fields only in fi2 (sorted)
/// - pairs: matched fields from both sides
fn merge_rf<'a, 'b>(
    fi1: &[RowFieldEntryRef<'a>],
    fi2: &[RowFieldEntryRef<'b>],
) -> (
    Vec<RowFieldEntryRef<'a>>,
    Vec<RowFieldEntryRef<'b>>,
    Vec<RowPairRef<'a, 'b>>,
) {
    let mut r1 = Vec::new();
    let mut r2 = Vec::new();
    let mut pairs = Vec::new();

    let mut i1 = 0;
    let mut i2 = 0;

    while i1 < fi1.len() && i2 < fi2.len() {
        let (l1, f1) = &fi1[i1];
        let (l2, f2) = &fi2[i2];
        if l1 == l2 {
            pairs.push((l1.as_str(), *f1, *f2));
            i1 += 1;
            i2 += 1;
        } else if l1 < l2 {
            r1.push((*l1, *f1));
            i1 += 1;
        } else {
            r2.push((*l2, *f2));
            i2 += 1;
        }
    }
    // Remaining elements
    while i1 < fi1.len() {
        r1.push(fi1[i1]);
        i1 += 1;
    }
    while i2 < fi2.len() {
        r2.push(fi2[i2]);
        i2 += 1;
    }

    // OCaml's merge_rf prepends matched pairs during recursion and does not
    // reverse them at the end, so the final pair order is the reverse of the
    // sorted traversal order.
    pairs.reverse();

    (r1, r2, pairs)
}

fn merge_strictly_sorted_row_fields<'a, 'b>(
    fi1: &'a [(Label, RowField)],
    fi2: &'b [(Label, RowField)],
) -> (
    Vec<RowFieldEntryRef<'a>>,
    Vec<RowFieldEntryRef<'b>>,
    Vec<RowPairRef<'a, 'b>>,
) {
    let mut r1 = Vec::new();
    let mut r2 = Vec::new();
    let mut pairs = Vec::new();

    let mut i1 = 0;
    let mut i2 = 0;

    while i1 < fi1.len() && i2 < fi2.len() {
        let (l1, f1) = (&fi1[i1].0, &fi1[i1].1);
        let (l2, f2) = (&fi2[i2].0, &fi2[i2].1);
        if l1 == l2 {
            pairs.push((l1.as_str(), f1, f2));
            i1 += 1;
            i2 += 1;
        } else if l1 < l2 {
            r1.push((l1, f1));
            i1 += 1;
        } else {
            r2.push((l2, f2));
            i2 += 1;
        }
    }
    while i1 < fi1.len() {
        let (label, field) = (&fi1[i1].0, &fi1[i1].1);
        r1.push((label, field));
        i1 += 1;
    }
    while i2 < fi2.len() {
        let (label, field) = (&fi2[i2].0, &fi2[i2].1);
        r2.push((label, field));
        i2 += 1;
    }

    pairs.reverse();

    (r1, r2, pairs)
}

/// Merge row fields matching OCaml's `merge_row_fields`.
/// Sorts both inputs, then uses sorted merge to partition into
/// (r1_only, r2_only, pairs).
pub(crate) fn merge_row_fields<'a, 'b>(
    fi1: &'a [(Label, RowField)],
    fi2: &'b [(Label, RowField)],
) -> (
    Vec<RowFieldEntryRef<'a>>,
    Vec<RowFieldEntryRef<'b>>,
    Vec<RowPairRef<'a, 'b>>,
) {
    // Match OCaml's fast paths
    if fi1.is_empty() || fi2.is_empty() {
        return (
            fi1.iter().map(|(label, field)| (label, field)).collect(),
            fi2.iter().map(|(label, field)| (label, field)).collect(),
            Vec::new(),
        );
    }
    if fi1.len() == 1 && fi2.iter().all(|(l, _)| l != &fi1[0].0) {
        return (
            fi1.iter().map(|(label, field)| (label, field)).collect(),
            fi2.iter().map(|(label, field)| (label, field)).collect(),
            Vec::new(),
        );
    }
    if fi2.len() == 1 && fi1.iter().all(|(l, _)| l != &fi2[0].0) {
        return (
            fi1.iter().map(|(label, field)| (label, field)).collect(),
            fi2.iter().map(|(label, field)| (label, field)).collect(),
            Vec::new(),
        );
    }
    if fi1.len() >= 8
        && fi2.len() >= 8
        && row_fields_are_strictly_sorted(fi1)
        && row_fields_are_strictly_sorted(fi2)
    {
        return merge_strictly_sorted_row_fields(fi1, fi2);
    }
    let sorted1 = sort_row_fields(fi1);
    let sorted2 = sort_row_fields(fi2);
    merge_rf(&sorted1, &sorted2)
}

/// Unify two row types (for polymorphic variants).
/// Matches OCaml's `unify_row` (ctype.ml:2538): uses `merge_row_fields` to sort
/// and partition fields, then unifies pairs. The result has fields in alphabetical
/// order, matching OCaml's `row_repr` which flattens the sorted chain.
///
/// While GADT instances are traced, `set_more` first lowers the whole row
/// to the level of its row variable (compiler/ml/ctype.ml:2609-2611); a
/// unit that is not tracing pays one load and one branch per side for that.
/// The row built from the other side's unmatched fields is lowered as
/// OCaml's `update_level !env` (ctype.ml:2618) does once a type has joined
/// an instance set; until one has, one load and one branch per side.
fn unify_rows<'a>(
    ctx: &'a TypeContext,
    state: &mut UnifyState,
    row1: &RowDesc,
    row2: &RowDesc,
) -> TypeResult<()> {
    let row1 = row_repr_ref(ctx, row1);
    let row2 = row_repr_ref(ctx, row2);
    let row1 = row1.as_ref();
    let row2 = row2.as_ref();

    let rm1 = row_more(ctx, row1);
    let rm2 = row_more(ctx, row2);
    if rm1 == rm2 {
        return Ok(());
    }

    let (r1, r2, pairs) = merge_row_fields(&row1.row_fields, &row2.row_fields);

    let fixed1 = row_fixed(ctx, row1);
    let fixed2 = row_fixed(ctx, row2);
    let more = if fixed1 {
        rm1
    } else if fixed2 {
        rm2
    } else {
        let more = ctx.new_var(None);
        let level = std::cmp::min(ctx.get_level(rm1), ctx.get_level(rm2));
        ctx.set_level(more, level);
        more
    };
    let fixed = fixed1 || fixed2;
    let closed = row1.row_closed || row2.row_closed;

    let filter_row_fields =
        |erase: bool, fields: &[RowFieldEntryRef<'_>]| -> Vec<(Label, RowField)> {
            let mut filtered = Vec::new();
            for (label, field) in fields.iter().copied() {
                if super::btype::row_field_is_absent(ctx, field) {
                    continue;
                }
                if erase {
                    if let Some(link) = super::btype::row_field_unmatched_reither_link(ctx, field) {
                        ctx.set_row_field(link, RowField::Rabsent);
                        continue;
                    }
                }
                filtered.push((label.clone(), field.clone()));
            }
            filtered
        };
    let empty = |fields: &[RowFieldEntryRef<'_>]| {
        fields
            .iter()
            .copied()
            .all(|(_, f)| super::btype::row_field_is_absent(ctx, f))
    };

    if closed {
        let all_absent = pairs.iter().all(|(_, f1, f2)| {
            super::btype::row_field_is_absent(ctx, f1) || super::btype::row_field_is_absent(ctx, f2)
        });
        if (empty(&r1) || row2.row_closed) && (empty(&r2) || row1.row_closed) && all_absent {
            // ctype.ml:2432 `raise (Unify [(mkvariant [] true, mkvariant [] true)])`.
            return Err(TypeError::Unify(vec![(
                mkvariant(ctx, Vec::new(), true),
                mkvariant(ctx, Vec::new(), true),
            )]));
        }
    }

    let keep = |swap: bool| {
        pairs.iter().all(|(_, f1, f2)| {
            let (left, right) = if swap { (f2, f1) } else { (f1, f2) };
            super::btype::row_field_is_absent(ctx, left)
                || !super::btype::row_field_is_absent(ctx, right)
        })
    };
    let name = if row1.row_name.is_some()
        && (row1.row_closed || empty(&r2))
        && (!row2.row_closed || (keep(false) && empty(&r1)))
    {
        row1.row_name.clone()
    } else if row2.row_name.is_some()
        && (row2.row_closed || empty(&r1))
        && (!row1.row_closed || (keep(true) && empty(&r2)))
    {
        row2.row_name.clone()
    } else {
        None
    };
    let row0 = RowDesc {
        row_fields: vec![].into(),
        row_more: more,
        row_closed: closed,
        row_fixed: fixed,
        row_name: name,
    };

    let set_more = |ctx: &'a TypeContext,
                    state: &mut UnifyState,
                    row: &RowDesc,
                    is_row1: bool,
                    rest: &[RowFieldEntryRef<'_>]|
     -> TypeResult<()> {
        let row_is_fixed = row_fixed(ctx, row);
        let rest = if closed {
            filter_row_fields(row.row_closed, rest)
        } else {
            rest.iter()
                .copied()
                .map(|(label, field)| (label.clone(), field.clone()))
                .collect()
        };
        if (!rest.is_empty() && (row.row_closed || row_is_fixed))
            || (closed && row_is_fixed && !row.row_closed)
        {
            // ctype.ml:2463-2464.
            let t1 = mkvariant(ctx, Vec::new(), true);
            let t2 = mkvariant(ctx, rest, false);
            return Err(TypeError::Unify(vec![if is_row1 {
                (t1, t2)
            } else {
                (t2, t1)
            }]));
        }
        let rm = row_more(ctx, row);
        // OCaml compiler/ml/ctype.ml:2609-2611: while tracing GADT instances,
        // the whole row is lowered to the level of its own row variable,
        // which refuses an instance of a deeper equation's set. OCaml lowers
        // a fresh node `newgenty (Tvariant row)`, so that no node of the
        // program changes level but the row's contents: one node and one row
        // descriptor, only while tracing.
        if ctx.trace_gadt_instances()
            && let Some(env) = state.env()
        {
            let whole = ctx.new_generic_type(TypeDesc::Tvariant(ctx.new_row_desc(row.clone())));
            update_level_checked(ctx, env, ctx.get_level(rm), whole)?;
        }
        if row_is_fixed {
            if more == rm {
                return Ok(());
            }
            if super::btype::is_tvar(ctx, rm) {
                link_type(ctx, rm, more);
                return Ok(());
            }
            return unify(ctx, state, rm, more);
        }

        let ty = ctx.new_generic_type(TypeDesc::Tvariant(ctx.new_row_desc(RowDesc {
            row_fields: rest.into(),
            ..row0.clone()
        })));
        // OCaml compiler/ml/ctype.ml:2618 `update_level !env`, before the
        // link.
        update_level_with_gadt_instances(ctx, state.env(), ctx.get_level(rm), ty)?;
        link_type(ctx, rm, ty);
        Ok(())
    };

    let md1 = {
        let desc = ctx.get_desc(rm1);
        *desc
    };
    let md2 = {
        let desc = ctx.get_desc(rm2);
        *desc
    };
    let result = (|| -> TypeResult<()> {
        set_more(ctx, state, row2, false, &r1)?;
        set_more(ctx, state, row1, true, &r2)?;
        for (label, f1, f2) in &pairs {
            // ctype.ml:2485-2491 prefixes the single-field variants.
            if let Err(err) = unify_row_field(ctx, state, fixed1, fixed2, more, f1, f2) {
                return Err(match err {
                    TypeError::Unify(trace) => {
                        let mut new_trace = vec![(
                            mkvariant(ctx, vec![((*label).into(), (*f1).clone())], true),
                            mkvariant(ctx, vec![((*label).into(), (*f2).clone())], true),
                        )];
                        new_trace.extend(trace);
                        TypeError::Unify(new_trace)
                    }
                    err => err,
                });
            }
        }
        if super::btype::static_row(ctx, row1) {
            let rm = row_more(ctx, row1);
            if super::btype::is_tvar(ctx, rm) {
                let nil = ctx.new_type(TypeDesc::Tnil);
                ctx.set_level(nil, ctx.get_level(rm));
                link_type(ctx, rm, nil);
            }
        }
        Ok(())
    })();
    if let Err(err) = result {
        ctx.set_desc(rm1, md1);
        ctx.set_desc(rm2, md2);
        return Err(err);
    }
    Ok(())
}

/// `mkvariant fields closed` (ctype.ml): a generic row with a fresh row
/// variable, used for unification traces.
fn mkvariant(ctx: &TypeContext, fields: Vec<(Label, RowField)>, closed: bool) -> TypeExprRef {
    let row_more = ctx.new_var(None);
    ctx.new_generic_type(TypeDesc::Tvariant(ctx.new_row_desc(RowDesc {
        row_fields: fields.into(),
        row_more,
        row_closed: closed,
        row_fixed: false,
        row_name: None,
    })))
}

/// Unify two row fields.
/// Matches OCaml's `unify_row_field` behavior, including Reither link updates.
/// A present field matched with a conjunction is lowered to the level of
/// `more` as OCaml's `update_level !env` (ctype.ml:2714, 2721) does once a
/// type has joined an instance set; until one has, one load and one branch.
fn unify_row_field(
    ctx: &TypeContext,
    state: &mut UnifyState,
    fixed1: bool,
    fixed2: bool,
    more: TypeExprRef,
    field1: &RowField,
    field2: &RowField,
) -> TypeResult<()> {
    // Follow links before matching, like OCaml does
    let f1 = super::btype::row_field_repr(ctx, field1);
    let f2 = super::btype::row_field_repr(ctx, field2);
    match (&f1, &f2) {
        (RowField::Rpresent(Some(t1)), RowField::Rpresent(Some(t2))) => unify(ctx, state, *t1, *t2),
        (RowField::Rpresent(None), RowField::Rpresent(None)) => Ok(()),
        (RowField::Rabsent, RowField::Rabsent) => Ok(()),
        (
            RowField::Reither {
                constant: c1,
                types: types1,
                matched: m1,
                link: e1,
                ..
            },
            RowField::Reither {
                constant: c2,
                types: types2,
                matched: m2,
                link: e2,
                ..
            },
        ) => {
            if e1 == e2 {
                return Ok(());
            }

            if (fixed1 || fixed2) && !(*c1 || *c2) && types1.len() == types2.len() {
                // OCaml fixed-row fast path (PR#7496): collapse both to a shared
                // Reither and unify payloads pairwise.
                let shared = RowField::Reither {
                    constant: *c1 || *c2,
                    types: vec![],
                    matched: *m1 || *m2,
                    link: ctx.alloc_row_field(None),
                };
                ctx.set_row_field(*e1, shared.clone());
                ctx.set_row_field(*e2, shared);
                for (t1, t2) in types1.iter().zip(types2.iter()) {
                    unify(ctx, state, *t1, *t2)?;
                }
                return Ok(());
            }

            // ctype.ml:2488-2492: `redo` when the fields are matched or
            // fixed, or, under `expand_head_rigid`, when either side has a
            // single conjunct.
            let active = !ctx.passive_variants()
                && (*m1
                    || *m2
                    || fixed1
                    || fixed2
                    || (ctx.rigid_variants() && (types1.len() == 1 || types2.len() == 1)));
            if active {
                let mut all_types: Vec<TypeExprRef> =
                    Vec::with_capacity(types1.len() + types2.len());
                all_types.extend(types1.iter().copied());
                all_types.extend(types2.iter().copied());
                if !all_types.is_empty() {
                    if *c1 || *c2 {
                        return Err(TypeError::Unify(vec![]));
                    }
                    let head = all_types[0];
                    for ty in all_types.iter().skip(1) {
                        unify(ctx, state, head, *ty)?;
                    }
                    let has_existing_link =
                        ctx.get_row_field(*e1).is_some() || ctx.get_row_field(*e2).is_some();
                    if has_existing_link {
                        return unify_row_field(ctx, state, fixed1, fixed2, more, &f1, &f2);
                    }
                }
            }

            let tl1: Vec<TypeExprRef> = types1.iter().map(|ty| ctx.repr(*ty)).collect();
            let tl2: Vec<TypeExprRef> = types2.iter().map(|ty| ctx.repr(*ty)).collect();

            // OCaml `remq`: remove physical duplicates by identity.
            let remq = |remove: &[TypeExprRef], src: &[TypeExprRef]| -> Vec<TypeExprRef> {
                src.iter()
                    .copied()
                    .filter(|ty| !remove.iter().any(|x| x == ty))
                    .collect()
            };
            let tl2_prime = remq(&tl2, &tl1);
            let tl1_prime = remq(&tl1, &tl2);

            // ctype.ml:2685-2701 (PR#6744): a payload holding a free
            // universal variable is neither lowered nor kept in the new
            // conjunction; those of the two sides are unified with each
            // other, and one on a single side cannot be matched. Costs one
            // `occur_univar` per payload (its bounded quick walk when the
            // payload holds no universal variable) and allocates only when
            // one does.
            let empty_env;
            let env = match state.env() {
                Some(env) => env,
                None => {
                    empty_env = Env::empty();
                    &empty_env
                }
            };
            let holds_univar = |ty: &TypeExprRef| {
                #[cfg(test)]
                crate::tc::steps::tick();
                occur_univar(ctx, env, *ty).is_err()
            };
            let (tl1_prime, tl2_prime) =
                if tl1_prime.iter().chain(tl2_prime.iter()).any(holds_univar) {
                    let (tlu1, tl1_prime): (Vec<_>, Vec<_>) =
                        tl1_prime.into_iter().partition(holds_univar);
                    let (tlu2, tl2_prime): (Vec<_>, Vec<_>) =
                        tl2_prime.into_iter().partition(holds_univar);
                    match (tlu1.split_first(), tlu2.first()) {
                        (Some((tu1, rest1)), Some(_)) => {
                            if !ctx.passive_variants() {
                                for ty in rest1.iter().chain(tlu2.iter()) {
                                    unify(ctx, state, *tu1, *ty)?;
                                }
                            }
                        }
                        (Some((tu, _)), None) | (None, Some(tu)) => occur_univar(ctx, env, *tu)?,
                        (None, None) => {}
                    }
                    (tl1_prime, tl2_prime)
                } else {
                    (tl1_prime, tl2_prime)
                };

            let more_level = ctx.get_level(ctx.repr(more));
            for ty in tl1_prime.iter().chain(tl2_prime.iter()) {
                update_level(ctx, more_level, *ty);
            }

            let shared_link = ctx.alloc_row_field(None);
            let f1_prime = RowField::Reither {
                constant: *c1 || *c2,
                types: tl1_prime,
                matched: *m1 || *m2,
                link: shared_link,
            };
            let f2_prime = RowField::Reither {
                constant: *c1 || *c2,
                types: tl2_prime,
                matched: *m1 || *m2,
                link: shared_link,
            };
            ctx.set_row_field(*e1, f1_prime);
            ctx.set_row_field(*e2, f2_prime);
            Ok(())
        }

        (
            RowField::Reither {
                matched: false,
                link: e1,
                ..
            },
            RowField::Rabsent,
        ) if !fixed1 => {
            ctx.set_row_field(*e1, f2.clone());
            Ok(())
        }
        (
            RowField::Rabsent,
            RowField::Reither {
                matched: false,
                link: e2,
                ..
            },
        ) if !fixed2 => {
            ctx.set_row_field(*e2, f1.clone());
            Ok(())
        }

        (
            RowField::Reither {
                constant: false,
                types,
                link: e1,
                ..
            },
            RowField::Rpresent(Some(t2)),
        ) if !fixed1 => {
            ctx.set_row_field(*e1, f2.clone());
            let more_level = ctx.get_level(ctx.repr(more));
            // OCaml compiler/ml/ctype.ml:2714 `update_level !env`: a refused
            // instance leaves the field linked, as there.
            update_level_with_gadt_instances(ctx, state.env(), more_level, *t2)?;
            for t1 in types {
                if let Err(err) = unify(ctx, state, *t1, *t2) {
                    ctx.clear_row_field(*e1);
                    return Err(err);
                }
            }
            Ok(())
        }
        (
            RowField::Rpresent(Some(t1)),
            RowField::Reither {
                constant: false,
                types,
                link: e2,
                ..
            },
        ) if !fixed2 => {
            ctx.set_row_field(*e2, f1.clone());
            let more_level = ctx.get_level(ctx.repr(more));
            // OCaml compiler/ml/ctype.ml:2721, as above.
            update_level_with_gadt_instances(ctx, state.env(), more_level, *t1)?;
            for t2 in types {
                if let Err(err) = unify(ctx, state, *t1, *t2) {
                    ctx.clear_row_field(*e2);
                    return Err(err);
                }
            }
            Ok(())
        }

        (
            RowField::Reither {
                constant: true,
                types,
                link: e1,
                ..
            },
            RowField::Rpresent(None),
        ) if !fixed1 && types.is_empty() => {
            ctx.set_row_field(*e1, f2.clone());
            Ok(())
        }
        (
            RowField::Rpresent(None),
            RowField::Reither {
                constant: true,
                types,
                link: e2,
                ..
            },
        ) if !fixed2 && types.is_empty() => {
            ctx.set_row_field(*e2, f1.clone());
            Ok(())
        }
        _ => Err(TypeError::Unify(vec![])),
    }
}

/// Unify object fields.
/// ctype.ml `field_info`: an object field as stored. `mutability` is the
/// field's cell; read its class value with `TypeContext::mutability_repr`.
#[derive(Debug, Clone)]
pub(crate) struct FieldInfo {
    pub(crate) name: crate::name::Name,
    pub(crate) mutability: MutabilityRef,
    pub(crate) typ: TypeExprRef,
}

/// ctype.ml `flatten_fields`: the fields of a row sorted by name, and the
/// row's terminator.
pub(crate) fn flatten_fields(ctx: &TypeContext, ty: TypeExprRef) -> (Vec<FieldInfo>, TypeExprRef) {
    let mut fields = Vec::new();
    let mut current = ctx.repr(ty);
    while let TypeDesc::Tfield {
        name,
        mutability,
        typ,
        rest,
    } = *ctx.get_desc(current)
    {
        fields.push(FieldInfo {
            name,
            mutability,
            typ,
        });
        current = ctx.repr(rest);
    }
    // OCaml accumulates the fields in reverse before its stable sort.
    fields.reverse();
    fields.sort_by_key(|a| a.name);
    (fields, current)
}

/// ctype.ml `associate_fields`: pair two sorted field lists by name.
/// Returns (paired, surplus_from_1, surplus_from_2).
pub(crate) fn associate_fields(
    fields1: Vec<FieldInfo>,
    fields2: Vec<FieldInfo>,
) -> (Vec<(FieldInfo, FieldInfo)>, Vec<FieldInfo>, Vec<FieldInfo>) {
    let mut pairs = Vec::new();
    let mut miss1 = Vec::new();
    let mut miss2 = Vec::new();
    let mut it1 = fields1.into_iter().peekable();
    let mut it2 = fields2.into_iter().peekable();
    loop {
        match (it1.peek(), it2.peek()) {
            (Some(f1), Some(f2)) => match f1.name.cmp(&f2.name) {
                std::cmp::Ordering::Equal => {
                    pairs.push((it1.next().unwrap(), it2.next().unwrap()));
                }
                std::cmp::Ordering::Less => miss1.push(it1.next().unwrap()),
                std::cmp::Ordering::Greater => miss2.push(it2.next().unwrap()),
            },
            (Some(_), None) => miss1.push(it1.next().unwrap()),
            (None, Some(_)) => miss2.push(it2.next().unwrap()),
            (None, None) => break,
        }
    }
    (pairs, miss1, miss2)
}

/// Build a Tfield chain from a list of fields with a given rest.
/// Matches OCaml `build_fields` in ctype.ml.
fn build_fields(
    ctx: &TypeContext,
    level: i32,
    fields: &[FieldInfo],
    rest: TypeExprRef,
) -> TypeExprRef {
    let mut current = rest;
    for field in fields.iter().rev() {
        current = ctx.alloc_type_at_level(
            TypeDesc::Tfield {
                name: field.name,
                mutability: field.mutability,
                typ: field.typ,
                rest: current,
            },
            level,
        );
    }
    current
}

/// Unify two object field chains using OCaml's field-order-independent algorithm.
/// Matches OCaml `unify_fields` in ctype.ml.
fn unify_object_fields(
    ctx: &TypeContext,
    state: &mut UnifyState,
    fields1: TypeExprRef,
    fields2: TypeExprRef,
) -> TypeResult<()> {
    // Flatten both field chains into sorted lists + rest
    let (flds1, rest1) = flatten_fields(ctx, fields1);
    let (flds2, rest2) = flatten_fields(ctx, fields2);

    // Associate fields by name
    let (pairs, miss1, miss2) = associate_fields(flds1, flds2);

    // Determine levels
    let l1 = ctx.get_level(ctx.repr(fields1));
    let l2 = ctx.get_level(ctx.repr(fields2));
    let min_level = std::cmp::min(l1, l2);
    // ctype.ml:2298-2301: sample openness before unifying the row tails;
    // `unify_mutability` needs the pre-unification state because tail
    // unification can close an open row.
    let open1 = matches!(&*ctx.borrow_desc(ctx.repr(rest1)), TypeDesc::Tvar(..));
    let open2 = matches!(&*ctx.borrow_desc(ctx.repr(rest2)), TypeDesc::Tvar(..));

    // Create shared row variable (OCaml make_rowvar)
    let va = if miss2.is_empty() {
        rest1
    } else if miss1.is_empty() {
        rest2
    } else {
        // ctype.ml:2427: `newty2 (min ...) (Tvar None)`, the static constant.
        ctx.alloc_type_at_level(
            TypeDesc::Tvar(None),
            min_level,
        )
    };

    // ctype.ml:2356-2377: on failure, restore the rest descriptions.
    let d1 = *ctx.get_desc(rest1);
    let d2 = *ctx.get_desc(rest2);
    let result = unify_object_field_pairs(
        ctx,
        state,
        &pairs,
        &miss1,
        &miss2,
        (l1, l2),
        (open1, open2),
        va,
        rest1,
        rest2,
    );
    if result.is_err() {
        ctx.set_desc(rest1, d1);
        ctx.set_desc(rest2, d2);
    }
    result
}

/// The body of [`unify_object_fields`]: unify the row tails, then each pair
/// of common fields. While GADT instances are traced, each left field is
/// first lowered to the level of the shared row variable
/// (compiler/ml/ctype.ml:2489-2490); a unit that is not tracing pays one
/// load and one branch per common field for that.
#[allow(clippy::too_many_arguments)]
fn unify_object_field_pairs(
    ctx: &TypeContext,
    state: &mut UnifyState,
    pairs: &[(FieldInfo, FieldInfo)],
    miss1: &[FieldInfo],
    miss2: &[FieldInfo],
    (l1, l2): (i32, i32),
    (open1, open2): (bool, bool),
    va: TypeExprRef,
    rest1: TypeExprRef,
    rest2: TypeExprRef,
) -> TypeResult<()> {
    // unify(build_fields miss1 va, rest2) — rest2 must absorb miss1 fields
    let extended1 = build_fields(ctx, l1, miss1, va);
    unify(ctx, state, extended1, rest2)?;

    // unify(rest1, build_fields miss2 va) — rest1 must absorb miss2 fields
    let extended2 = build_fields(ctx, l2, miss2, va);
    unify(ctx, state, rest1, extended2)?;

    // Unify paired fields (matching names from both sides)
    for (f1, f2) in pairs {
        unify_mutability(ctx, open1, open2, f1, f2)?;
        // OCaml compiler/ml/ctype.ml:2489-2490: while tracing GADT instances,
        // the left field's type is lowered to the level of the shared row
        // variable before the field types are unified. A type known only
        // through an equation is so lowered below the equation's level, and
        // its expansion is then refused (ctype.ml:1220-1225). The refusal
        // is wrapped in the pair of fields, as a failed unification is.
        let lowered = match state.env() {
            Some(env) if ctx.trace_gadt_instances() => {
                update_level_checked(ctx, env, ctx.get_level(va), f1.typ)
            }
            _ => Ok(()),
        };
        if let Err(err) = lowered.and_then(|()| unify(ctx, state, f1.typ, f2.typ)) {
            return Err(match err {
                TypeError::Unify(trace) => {
                    let field1 = ctx.new_type(TypeDesc::Tfield {
                        name: f1.name,
                        mutability: f1.mutability,
                        typ: f1.typ,
                        rest: ctx.new_type(TypeDesc::Tnil),
                    });
                    let field2 = ctx.new_type(TypeDesc::Tfield {
                        name: f2.name,
                        mutability: f2.mutability,
                        typ: f2.typ,
                        rest: ctx.new_type(TypeDesc::Tnil),
                    });
                    let mut wrapped_trace = vec![(field1, field2)];
                    wrapped_trace.extend(trace);
                    TypeError::Unify(wrapped_trace)
                }
                err => err,
            });
        }
    }

    Ok(())
}

/// ctype.ml `unify_mutability`: `open1`/`open2` describe the rows before
/// their tails were unified. Promotion and class merging operate on
/// representatives and are recorded on the trail.
fn unify_mutability(
    ctx: &TypeContext,
    open1: bool,
    open2: bool,
    f1: &FieldInfo,
    f2: &FieldInfo,
) -> TypeResult<()> {
    let r1 = ctx.mutability_ref_repr(f1.mutability);
    let r2 = ctx.mutability_ref_repr(f2.mutability);
    if r1 == r2 {
        return Ok(());
    }
    let value = |r| match ctx.get_mutability(r) {
        FieldMutability::Value(flag) => flag,
        FieldMutability::Link(_) => unreachable!("mutability_ref_repr returns a value cell"),
    };
    match (value(r1), value(r2)) {
        (MutableFlag::Immutable, MutableFlag::Immutable)
        | (MutableFlag::Mutable, MutableFlag::Mutable) => {}
        (MutableFlag::Immutable, MutableFlag::Mutable) => {
            if !open1 {
                return Err(TypeError::Unify(vec![]));
            }
            ctx.set_mutability(r1, FieldMutability::Value(MutableFlag::Mutable));
        }
        (MutableFlag::Mutable, MutableFlag::Immutable) => {
            if !open2 {
                return Err(TypeError::Unify(vec![]));
            }
            ctx.set_mutability(r2, FieldMutability::Value(MutableFlag::Mutable));
        }
    }
    // Merge the two equivalence classes.
    ctx.set_mutability(r2, FieldMutability::Link(r1));
    Ok(())
}

// ============================================================================
// More-general Inclusion Check
// ============================================================================

fn moregen_may_instantiate(ctx: &TypeContext, inst_nongen: bool, ty: TypeExprRef) -> bool {
    if inst_nongen {
        ctx.get_level(ty) != GENERIC_LEVEL - 1
    } else {
        ctx.get_level(ty) == GENERIC_LEVEL
    }
}

/// OCaml `moregen_occur` (compiler/ml/ctype.ml:2901-2919): `ty` may be linked
/// to a pattern variable of level `level`. `univars` is the binder scope
/// `moregen` has entered; a universal variable can be free in a subject
/// subterm only below one of its binders (a scheme's root has none, and
/// only the `Tpoly` arm descends into a binder's body), so OCaml's
/// `occur_univar` (2918) runs only when that scope is not empty.
fn moregen_occur(
    ctx: &TypeContext,
    env: &Env,
    univars: &UnivarPairs,
    level: i32,
    ty: TypeExprRef,
) -> TypeResult<()> {
    fn occur(
        ctx: &TypeContext,
        level: i32,
        ty: TypeExprRef,
        seen: &mut TypeExprRefSet,
    ) -> TypeResult<()> {
        let ty = ctx.repr(ty);
        if !seen.insert(ty) {
            return Ok(());
        }
        if ctx.get_level(ty) > level {
            let desc = ctx.get_desc(ty);
            if matches!(&*desc, TypeDesc::Tvar(..)) && ctx.get_level(ty) >= GENERIC_LEVEL - 1 {
                return Err(TypeError::Unify(vec![]));
            }
            let static_variant_row = match &*desc {
                TypeDesc::Tvariant(row) if btype::static_row(ctx, &ctx.row_desc(row)) => {
                    Some(*row)
                }
                _ => None,
            };
            if let Some(row) = static_variant_row {
                let mut children = Vec::new();
                btype::iter_row(ctx, &ctx.row_desc(row), |child| children.push(child));
                for child in children {
                    occur(ctx, level, child, seen)?;
                }
            } else {
                let mut children = Vec::new();
                iter_type_expr(ctx, ty, |child| children.push(child));
                for child in children {
                    occur(ctx, level, child, seen)?;
                }
            }
        }
        Ok(())
    }

    // OCaml compiler/ml/ctype.ml:2901-2919 checks that subject-side generic
    // variables are not captured before lowering the candidate with the
    // raising `update_level`: a constructor that would escape the variable's
    // level fails `moregen`, which `moregeneral` (ctype.ml:3104-3124) turns
    // into `false`, before the variable is linked.
    let mut seen = TypeExprRefSet::new();
    occur(ctx, level, ty, &mut seen)?;
    if !univars.pairs.is_empty() {
        occur_univar(ctx, env, ty)?;
    }
    update_level_checked(ctx, env, level, ty)
}

fn moregen_list(
    ctx: &TypeContext,
    inst_nongen: bool,
    state: &mut MoregenState,
    env: &Env,
    left: crate::types::type_expr::TypeSlice<'_>,
    right: crate::types::type_expr::TypeSlice<'_>,
) -> TypeResult<()> {
    // OCaml compiler/ml/ctype.ml:3018-3020 rejects different arities before
    // recursing pairwise.
    if left.len() != right.len() {
        return Err(TypeError::Unify(vec![]));
    }
    for (left, right) in left.iter().zip(right.iter()) {
        moregen(ctx, inst_nongen, state, env, left, right)?;
    }
    Ok(())
}

fn moregen_fields(
    ctx: &TypeContext,
    inst_nongen: bool,
    state: &mut MoregenState,
    env: &Env,
    ty1: TypeExprRef,
    ty2: TypeExprRef,
) -> TypeResult<()> {
    // OCaml compiler/ml/ctype.ml:3022-3039 flattens both object field chains,
    // requires the implementation-side fields to cover the signature-side
    // fields, then compares paired field payloads.
    let (fields1, rest1) = flatten_fields(ctx, ty1);
    let (fields2, rest2) = flatten_fields(ctx, ty2);
    let (pairs, miss1, miss2) = associate_fields(fields1, fields2);
    if !miss1.is_empty() {
        return Err(TypeError::Unify(vec![]));
    }
    let rest2_with_missing = build_fields(ctx, ctx.get_level(ctx.repr(ty2)), &miss2, rest2);
    moregen(ctx, inst_nongen, state, env, rest1, rest2_with_missing)?;
    for (f1, f2) in pairs {
        // ctype.ml moregen_fields: the field capabilities must agree.
        if ctx.mutability_repr(f1.mutability) != ctx.mutability_repr(f2.mutability) {
            return Err(TypeError::Unify(vec![]));
        }
        moregen(ctx, inst_nongen, state, env, f1.typ, f2.typ)?;
    }
    Ok(())
}

fn moregen_filter_row_fields(
    ctx: &TypeContext,
    erase: bool,
    fields: Vec<RowFieldEntryRef<'_>>,
) -> Vec<(Label, RowField)> {
    // OCaml compiler/ml/ctype.ml:473-482 drops absent row fields and, when
    // requested, mutates unmatched Reither refs to Rabsent while filtering.
    let mut filtered = Vec::new();
    for (label, field) in fields {
        match btype::row_field_repr(ctx, field) {
            RowField::Rabsent => {}
            RowField::Reither {
                matched: false,
                link,
                ..
            } if erase => {
                ctx.set_row_field(link, RowField::Rabsent);
            }
            field => filtered.push((label.clone(), field)),
        }
    }
    filtered
}

fn moregen_row(
    ctx: &TypeContext,
    inst_nongen: bool,
    state: &mut MoregenState,
    env: &Env,
    row1: &RowDesc,
    row2: &RowDesc,
) -> TypeResult<()> {
    // OCaml compiler/ml/ctype.ml:3051-3109 compares row descriptors after
    // `row_repr`, preserving the same row-field mutation order.
    let row1 = row_repr(ctx, row1);
    let row2 = row_repr(ctx, row2);
    let rm1 = ctx.repr(row_more(ctx, &row1));
    let rm2 = ctx.repr(row_more(ctx, &row2));
    if rm1 == rm2 {
        return Ok(());
    }

    let may_inst = {
        let rm1_desc = ctx.get_desc(rm1);
        let is_instantiable_var = matches!(&*rm1_desc, TypeDesc::Tvar(..))
            && moregen_may_instantiate(ctx, inst_nongen, rm1);
        let is_nil = matches!(&*rm1_desc, TypeDesc::Tnil);
        is_instantiable_var || is_nil
    };
    let (r1, r2, pairs) = merge_row_fields(&row1.row_fields, &row2.row_fields);
    let (r1, r2) = if row2.row_closed {
        (
            moregen_filter_row_fields(ctx, may_inst, r1),
            moregen_filter_row_fields(ctx, false, r2),
        )
    } else {
        (
            r1.into_iter()
                .map(|(label, field)| (label.clone(), field.clone()))
                .collect(),
            r2.into_iter()
                .map(|(label, field)| (label.clone(), field.clone()))
                .collect(),
        )
    };

    if !r1.is_empty() || (row1.row_closed && (!row2.row_closed || !r2.is_empty())) {
        return Err(TypeError::Unify(vec![]));
    }

    let rm1_desc = ctx.get_desc(rm1);
    let rm2_desc = ctx.get_desc(rm2);
    match (&*rm1_desc, &*rm2_desc) {
        // ctype.ml:3048: universal row tails agree when they are paired.
        (TypeDesc::Tunivar(..), TypeDesc::Tunivar(..)) => {
            if !state.univars.unify(ctx, rm1, rm2) {
                return Err(TypeError::Unify(vec![]));
            }
        }
        (TypeDesc::Tunivar(..), _) | (_, TypeDesc::Tunivar(..)) => {
            return Err(TypeError::Unify(vec![]));
        }
        _ if btype::static_row(ctx, &row1) => {}
        _ if may_inst => {
            let ext = ctx.new_generic_type(TypeDesc::Tvariant(ctx.new_row_desc(RowDesc {
                row_fields: r2.into(),
                row_name: None,
                ..row2.clone()
            })));
            moregen_occur(ctx, env, &state.univars, ctx.get_level(rm1), ext)?;
            link_type(ctx, rm1, ext);
        }
        (TypeDesc::Tconstr { .. }, TypeDesc::Tconstr { .. }) => {
            moregen(ctx, inst_nongen, state, env, rm1, rm2)?;
        }
        _ => return Err(TypeError::Unify(vec![])),
    }

    for (_label, field1, field2) in pairs {
        let field1 = btype::row_field_repr(ctx, field1);
        let field2 = btype::row_field_repr(ctx, field2);
        match (&field1, &field2) {
            (RowField::Rpresent(Some(ty1)), RowField::Rpresent(Some(ty2))) => {
                moregen(ctx, inst_nongen, state, env, *ty1, *ty2)?;
            }
            (RowField::Rpresent(None), RowField::Rpresent(None))
            | (RowField::Rabsent, RowField::Rabsent) => {}
            (
                RowField::Reither {
                    constant: false,
                    types,
                    link,
                    ..
                },
                RowField::Rpresent(Some(ty2)),
            ) if may_inst => {
                ctx.set_row_field(*link, field2.clone());
                for ty1 in types {
                    moregen(ctx, inst_nongen, state, env, *ty1, *ty2)?;
                }
            }
            (
                RowField::Reither {
                    constant: c1,
                    types: types1,
                    link: link1,
                    ..
                },
                RowField::Reither {
                    constant: c2,
                    types: types2,
                    matched: matched2,
                    link: link2,
                },
            ) => {
                if link1 != link2 {
                    if *c1 && !*c2 {
                        return Err(TypeError::Unify(vec![]));
                    }
                    ctx.set_row_field(
                        *link1,
                        RowField::Reither {
                            constant: *c2,
                            types: vec![],
                            matched: *matched2,
                            link: *link2,
                        },
                    );
                    if types1.len() == types2.len() {
                        for (&ty1, &ty2) in types1.iter().zip(types2.iter()) {
                            moregen(ctx, inst_nongen, state, env, ty1, ty2)?;
                        }
                    } else if let Some(&ty2) = types2.first() {
                        for &ty1 in types1 {
                            moregen(ctx, inst_nongen, state, env, ty1, ty2)?;
                        }
                    } else if !types1.is_empty() {
                        return Err(TypeError::Unify(vec![]));
                    }
                }
            }
            (
                RowField::Reither {
                    constant: true,
                    types,
                    link,
                    ..
                },
                RowField::Rpresent(None),
            ) if may_inst && types.is_empty() => {
                ctx.set_row_field(*link, field2.clone());
            }
            (RowField::Reither { link, .. }, RowField::Rabsent) if may_inst => {
                ctx.set_row_field(*link, field2.clone());
            }
            _ => return Err(TypeError::Unify(vec![])),
        }
    }
    Ok(())
}

fn moregen(
    ctx: &TypeContext,
    inst_nongen: bool,
    state: &mut MoregenState,
    env: &Env,
    t1: TypeExprRef,
    t2: TypeExprRef,
) -> TypeResult<()> {
    let t1 = ctx.repr(t1);
    let t2 = ctx.repr(t2);
    if t1 == t2 {
        return Ok(());
    }

    // OCaml compiler/ml/ctype.ml:2958-3016 first handles instantiable pattern
    // variables, then expands both heads and records the expanded pair before
    // structural recursion. The pair table is what prevents recursive alias
    // expansion from becoming an eager unification loop.
    {
        let desc1 = ctx.get_desc(t1);
        if matches!(&*desc1, TypeDesc::Tvar(..)) && moregen_may_instantiate(ctx, inst_nongen, t1) {
            moregen_occur(ctx, env, &state.univars, ctx.get_level(t1), t2)?;
            occur_check(ctx, Some(env), UnifyMode::Expression, t1, t2)?;
            link_type(ctx, t1, t2);
            return Ok(());
        }
    }

    {
        let desc1 = ctx.get_desc(t1);
        let desc2 = ctx.get_desc(t2);
        if let (
            TypeDesc::Tconstr {
                path: path1,
                args: args1,
                ..
            },
            TypeDesc::Tconstr {
                path: path2,
                args: args2,
                ..
            },
        ) = (&*desc1, &*desc2)
        {
            if args1.is_empty() && args2.is_empty() && path1.same(path2) {
                return Ok(());
            }
        }
    }

    let t1_expanded = ctx.repr(expand_head(ctx, env, t1));
    let t2_expanded = ctx.repr(expand_head(ctx, env, t2));
    if t1_expanded == t2_expanded {
        return Ok(());
    }
    if !state.type_pairs.insert((t1_expanded, t2_expanded)) {
        return Ok(());
    }

    let desc1 = ctx.get_desc(t1_expanded);
    let desc2 = ctx.get_desc(t2_expanded);
    match (&*desc1, &*desc2) {
        (TypeDesc::Tvar(..), _) if moregen_may_instantiate(ctx, inst_nongen, t1_expanded) => {
            moregen_occur(ctx, env, &state.univars, ctx.get_level(t1_expanded), t2)?;
            link_type(ctx, t1_expanded, t2);
            Ok(())
        }
        // OCaml compiler/ml/ctype.ml:2986-2989 uses
        // `Asttypes.same_arg_label`, so source locations on labels do not
        // participate in the inclusion check.
        (
            TypeDesc::Tarrow {
                args: args1,
                ret: ret1,
            },
            TypeDesc::Tarrow {
                args: args2,
                ret: ret2,
            },
        ) if args1.len() == args2.len()
            && ctx
                .type_args(args1)
                .iter()
                .zip(ctx.type_args(args2).iter())
                .all(|(a1, a2)| a1.label().same_label(a2.label())) =>
        {
            let args1 = *args1;
            let args2 = *args2;
            let ret1 = *ret1;
            let ret2 = *ret2;
            for (arg1, arg2) in ctx.type_args(args1).iter().zip(ctx.type_args(args2).iter()) {
                moregen(ctx, inst_nongen, state, env, arg1.typ, arg2.typ)?;
            }
            moregen(ctx, inst_nongen, state, env, ret1, ret2)
        }
        (TypeDesc::Ttuple(left), TypeDesc::Ttuple(right)) => {
            let left = *left;
            let right = *right;
            moregen_list(
                ctx,
                inst_nongen,
                state,
                env,
                ctx.type_list(left),
                ctx.type_list(right),
            )
        }
        (
            TypeDesc::Tconstr {
                path: path1,
                args: args1,
                ..
            },
            TypeDesc::Tconstr {
                path: path2,
                args: args2,
                ..
            },
        ) if path1.same(path2) => {
            let args1 = *args1;
            let args2 = *args2;
            moregen_list(
                ctx,
                inst_nongen,
                state,
                env,
                ctx.type_list(args1),
                ctx.type_list(args2),
            )
        }
        (
            TypeDesc::Tpackage {
                path: path1,
                lids: lids1,
                args: args1,
            },
            TypeDesc::Tpackage {
                path: path2,
                lids: lids2,
                args: args2,
            },
        ) => {
            // ctype.ml:2969-2974.
            let side1 = (ctx.get_level(t1_expanded), *path1, *lids1, *args1);
            let side2 = (ctx.get_level(t2_expanded), *path2, *lids2, *args2);
            let (result, compared) = unify_package(ctx, env, side1, side2, |tl1, tl2| {
                moregen_list(ctx, inst_nongen, state, env, tl1.into(), tl2.into())
            });
            if compared {
                state.univars.forget();
            }
            result.unwrap_or(Err(TypeError::Unify(vec![])))
        }
        (TypeDesc::Tvariant(row1), TypeDesc::Tvariant(row2)) => {
            let row1 = ctx.row_desc(row1);
            let row2 = ctx.row_desc(row2);
            moregen_row(ctx, inst_nongen, state, env, &row1, &row2)
        }
        (
            TypeDesc::Tobject {
                fields: fields1, ..
            },
            TypeDesc::Tobject {
                fields: fields2, ..
            },
        ) => {
            let fields1 = *fields1;
            let fields2 = *fields2;
            moregen_fields(ctx, inst_nongen, state, env, fields1, fields2)
        }
        (TypeDesc::Tfield { .. }, TypeDesc::Tfield { .. }) => {
            moregen_fields(ctx, inst_nongen, state, env, t1_expanded, t2_expanded)
        }
        (TypeDesc::Tnil, TypeDesc::Tnil) => Ok(()),
        (
            TypeDesc::Tpoly { body: body1, vars },
            TypeDesc::Tpoly {
                body: body2,
                vars: vars2,
            },
        ) if vars.is_empty() && vars2.is_empty() => {
            let body1 = *body1;
            let body2 = *body2;
            moregen(ctx, inst_nongen, state, env, body1, body2)
        }
        (
            TypeDesc::Tpoly { body: body1, vars },
            TypeDesc::Tpoly {
                body: body2,
                vars: vars2,
            },
        ) => {
            // ctype.ml:2985-2987: the binders are entered as a scope of pairs.
            let (body1, body2) = (*body1, *body2);
            let Some(saved) = state.univars.enter(
                ctx,
                env,
                body1,
                ctx.type_list(vars),
                body2,
                ctx.type_list(vars2),
            ) else {
                return Err(TypeError::Unify(vec![]));
            };
            let result = moregen(ctx, inst_nongen, state, env, body1, body2);
            state.univars.leave(saved);
            result
        }
        // ctype.ml:2988-2989: two universal variables agree when they are paired.
        (TypeDesc::Tunivar(..), TypeDesc::Tunivar(..)) => {
            if state.univars.unify(ctx, t1_expanded, t2_expanded) {
                Ok(())
            } else {
                Err(TypeError::Unify(vec![]))
            }
        }
        _ => Err(TypeError::Unify(vec![])),
    }
}

/// OCaml `Ctype.moregeneral`: whether the scheme `pat_sch` is at least as
/// general as `subj_sch`.
pub fn moregeneral(
    ctx: &TypeContext,
    env: &Env,
    inst_nongen: bool,
    pat_sch: TypeExprRef,
    subj_sch: TypeExprRef,
) -> bool {
    // OCaml compiler/ml/ctype.ml:3124-3144 copies the subject with
    // `current_level = generic_level - 1`, then copies the pattern with
    // `current_level = generic_level`, and finally runs `moregen` with a fresh
    // TypePairs table.
    let old_level = ctx.current_level();
    ctx.set_current_level(GENERIC_LEVEL - 1);
    let subj = subst_identity_copy(ctx, instance(ctx, subj_sch));
    ctx.set_current_level(GENERIC_LEVEL);
    let patt = instance(ctx, pat_sch);
    // ctype.ml:3092-3094: `moregen` starts from an empty `univar_pairs`.
    let mut state = MoregenState {
        type_pairs: HashSet::new(),
        univars: UnivarPairs::default(),
    };
    let result = moregen(ctx, inst_nongen, &mut state, env, patt, subj).is_ok();
    ctx.set_current_level(old_level);
    result
}

fn closed_schema_rec(
    ctx: &TypeContext,
    env: &Env,
    ty: TypeExprRef,
    visited: &mut TypeExprRefSet,
) -> bool {
    let ty = ctx.repr(ty);
    if !visited.insert(ty) {
        return true;
    }

    enum Action {
        Tvar,
        Tconstr(Vec<TypeExprRef>),
        Tfield { typ: TypeExprRef, rest: TypeExprRef },
        Tvariant(RowDesc),
        Children(Vec<TypeExprRef>),
    }

    let action = {
        let desc = ctx.get_desc(ty);
        match &*desc {
            TypeDesc::Tvar(_) => Action::Tvar,
            TypeDesc::Tconstr { args, .. } => Action::Tconstr(ctx.type_list(args).to_vec()),
            TypeDesc::Tfield { typ, rest, .. } => Action::Tfield {
                typ: *typ,
                rest: *rest,
            },
            TypeDesc::Tvariant(row) => Action::Tvariant(ctx.row_desc(row)),
            _ => {
                let mut children = Vec::new();
                iter_type_expr(ctx, ty, |child| children.push(child));
                Action::Children(children)
            }
        }
    };

    match action {
        Action::Tvar => ctx.get_level(ty) == GENERIC_LEVEL,
        Action::Tconstr(children) => {
            let old_visited = visited.clone();
            if children
                .iter()
                .all(|child| closed_schema_rec(ctx, env, *child, visited))
            {
                true
            } else if let Some(expanded) = expand_head_once(ctx, env, ty) {
                *visited = old_visited;
                closed_schema_rec(ctx, env, expanded, visited)
            } else {
                false
            }
        }
        // OCaml compiler/ml/ctype.ml closed_schema_rec handles variant rows
        // separately from generic `iter_type_expr`: static variant rows
        // deliberately do not visit `row_more`.
        Action::Tfield { typ, rest } => {
            closed_schema_rec(ctx, env, typ, visited) && closed_schema_rec(ctx, env, rest, visited)
        }
        Action::Tvariant(row) => {
            let row = crate::types::btype::row_repr(ctx, &row);
            let mut row_children = Vec::new();
            crate::types::btype::iter_row(ctx, &row, |child| row_children.push(child));
            row_children
                .into_iter()
                .all(|child| closed_schema_rec(ctx, env, child, visited))
                && (crate::types::btype::static_row(ctx, &row)
                    || closed_schema_rec(ctx, env, row.row_more, visited))
        }
        Action::Children(children) => children
            .iter()
            .all(|child| closed_schema_rec(ctx, env, *child, visited)),
    }
}

/// Return whether all variables of type `ty` are generic.
///
/// Mirrors OCaml `Ctype.closed_schema`: a non-generic `Tvar` means the inferred
/// signature contains a weak type variable and must be rejected.
pub fn closed_schema(ctx: &TypeContext, env: &Env, ty: TypeExprRef) -> bool {
    let mut visited = TypeExprRefSet::new();
    closed_schema_rec(ctx, env, ty, &mut visited)
}

// ============================================================================
// Generalization
// ============================================================================

/// Generalize a type.
///
/// This marks all type variables at or above the current level as generic,
/// making the type polymorphic.
fn generalize_rec(ctx: &TypeContext, ty: TypeExprRef) {
    let ty = ctx.repr(ty);
    let level = ctx.get_level(ty);
    let current = ctx.current_level();

    if level > current && level != GENERIC_LEVEL {
        // Mark as generic
        ctx.set_level(ty, GENERIC_LEVEL);
        let abbrev = match &*ctx.borrow_desc(ty) {
            TypeDesc::Tconstr { abbrev, .. } => Some(*abbrev),
            _ => None,
        };
        if let Some(abbrev) = abbrev {
            btype::iter_abbrev(ctx, abbrev, |memo_ty| {
                generalize_rec(ctx, memo_ty);
            });
        }
        iter_type_expr(ctx, ty, |child| {
            generalize_rec(ctx, child);
        });
    }
}

/// OCaml `Ctype.generalize`: raise to the generic level every node of `ty`
/// above the current level.
pub fn generalize(ctx: &TypeContext, ty: TypeExprRef) {
    if ctx.compiler_counters_enabled() {
        crate::perf_counters::census_generalize(ctx, ctx.current_level(), ty);
    }
    // OCaml: simple_abbrevs := Mnil
    ctx.clear_simple_abbrevs();
    generalize_rec(ctx, ty);
}

fn lower_nongen_type_expr_rec(
    ctx: &TypeContext,
    nglev: i32,
    ty: TypeExprRef,
    seen: &mut TypeExprRefSet,
) {
    let ty = ctx.repr(ty);
    if !seen.insert(ty) {
        return;
    }

    let level = ctx.get_level(ty);
    let is_tvar = matches!(&*ctx.borrow_desc(ty), TypeDesc::Tvar(..));
    if is_tvar && level < GENERIC_LEVEL && level > nglev {
        ctx.set_level(ty, nglev);
    }

    let mut children: smallvec::SmallVec<[TypeExprRef; 8]> = smallvec::SmallVec::new();
    iter_type_expr(ctx, ty, |child| children.push(child));
    for child in children {
        lower_nongen_type_expr_rec(ctx, nglev, child, seen);
    }
}

fn lower_nongen_type_decl_rec(
    ctx: &TypeContext,
    nglev: i32,
    decl: &crate::types::decl::TypeDeclaration,
    seen: &mut TypeExprRefSet,
) {
    use crate::types::decl::ConstructorArguments;
    use crate::types::decl::TypeInlinedType;
    use crate::types::decl::TypeKind;

    for &param in &decl.type_params {
        lower_nongen_type_expr_rec(ctx, nglev, param, seen);
    }
    if let Some(manifest) = decl.type_manifest {
        lower_nongen_type_expr_rec(ctx, nglev, manifest, seen);
    }
    match &decl.type_kind {
        TypeKind::TypeRecord(labels, _) => {
            for label in labels {
                lower_nongen_type_expr_rec(ctx, nglev, label.ld_type, seen);
            }
        }
        TypeKind::TypeVariant(constructors, _) => {
            for cstr in constructors {
                match &cstr.cd_args {
                    ConstructorArguments::CstrTuple(args) => {
                        for &arg in args {
                            lower_nongen_type_expr_rec(ctx, nglev, arg, seen);
                        }
                    }
                    ConstructorArguments::CstrRecord(labels) => {
                        for label in labels {
                            lower_nongen_type_expr_rec(ctx, nglev, label.ld_type, seen);
                        }
                    }
                }
                if let Some(ret) = cstr.cd_res {
                    lower_nongen_type_expr_rec(ctx, nglev, ret, seen);
                }
            }
        }
        TypeKind::TypeAbstract | TypeKind::TypeOpen => {}
    }
    for inlined in &decl.type_inlined_types {
        match inlined {
            TypeInlinedType::Record { labels, .. } => {
                for label in labels {
                    lower_nongen_type_expr_rec(ctx, nglev, label.ld_type, seen);
                }
            }
        }
    }
}

fn lower_nongen_extension_constructor_rec(
    ctx: &TypeContext,
    nglev: i32,
    ext: &crate::types::decl::ExtensionConstructor,
    seen: &mut TypeExprRefSet,
) {
    use crate::types::decl::ConstructorArguments;

    for &param in &ext.ext_type_params {
        lower_nongen_type_expr_rec(ctx, nglev, param, seen);
    }
    match &ext.ext_args {
        ConstructorArguments::CstrTuple(args) => {
            for &arg in args {
                lower_nongen_type_expr_rec(ctx, nglev, arg, seen);
            }
        }
        ConstructorArguments::CstrRecord(labels) => {
            for label in labels {
                lower_nongen_type_expr_rec(ctx, nglev, label.ld_type, seen);
            }
        }
    }
    if let Some(ret) = ext.ext_ret_type {
        lower_nongen_type_expr_rec(ctx, nglev, ret, seen);
    }
}

fn lower_nongen_module_type_rec(
    ctx: &TypeContext,
    nglev: i32,
    mty: &crate::types::decl::ModuleType,
    seen: &mut TypeExprRefSet,
) {
    use crate::types::decl::ModuleType;
    use crate::types::decl::SignatureItem;

    match mty {
        ModuleType::MtyIdent(_) | ModuleType::MtyAlias(_, _) => {}
        ModuleType::MtySignature(sig_items) => {
            for item in sig_items.iter() {
                match item {
                    SignatureItem::SigValue(_, vd) => {
                        lower_nongen_type_expr_rec(ctx, nglev, vd.val_type, seen);
                    }
                    SignatureItem::SigType(_, decl, _) => {
                        lower_nongen_type_decl_rec(ctx, nglev, decl, seen);
                    }
                    SignatureItem::SigTypext(_, ext, _) => {
                        lower_nongen_extension_constructor_rec(ctx, nglev, ext, seen);
                    }
                    SignatureItem::SigModule(_, md, _) => {
                        lower_nongen_module_type_rec(ctx, nglev, &md.md_type, seen);
                    }
                    SignatureItem::SigModtype(_, mtd) => {
                        if let Some(inner) = &mtd.mtd_type {
                            lower_nongen_module_type_rec(ctx, nglev, inner, seen);
                        }
                    }
                    SignatureItem::SigClass | SignatureItem::SigClassType => {}
                }
            }
        }
        ModuleType::MtyFunctor {
            param_type, result, ..
        } => {
            if let Some(param_mty) = param_type.as_deref() {
                lower_nongen_module_type_rec(ctx, nglev, param_mty, seen);
            }
            lower_nongen_module_type_rec(ctx, nglev, result, seen);
        }
    }
}

/// OCaml `Ctype.lower_nongen` over every value type of a module type.
pub fn lower_nongen_module_type(
    ctx: &TypeContext,
    nglev: i32,
    mty: &crate::types::decl::ModuleType,
) {
    let mut seen = TypeExprRefSet::new();
    lower_nongen_module_type_rec(ctx, nglev, mty, &mut seen);
}

fn force_generalize_sig_type_rec(ctx: &TypeContext, ty: TypeExprRef, seen: &mut TypeExprRefSet) {
    let ty = ctx.repr(ty);
    if !seen.insert(ty) {
        return;
    }

    if ctx.get_level(ty) != GENERIC_LEVEL {
        ctx.set_level(ty, GENERIC_LEVEL);
    }

    let mut children = Vec::new();
    iter_type_expr(ctx, ty, |child| children.push(child));
    for child in children {
        force_generalize_sig_type_rec(ctx, child, seen);
    }
}

/// Generalize every node of a signature item's type, regardless of its
/// level.
pub fn force_generalize_sig_type(ctx: &TypeContext, ty: TypeExprRef) {
    ctx.clear_simple_abbrevs();
    let mut seen = TypeExprRefSet::new();
    force_generalize_sig_type_rec(ctx, ty, &mut seen);
}

fn force_generalize_module_type_rec(
    ctx: &TypeContext,
    mty: &crate::types::decl::ModuleType,
    seen: &mut TypeExprRefSet,
) {
    use crate::types::decl::ModuleType;
    use crate::types::decl::SignatureItem;

    match mty {
        ModuleType::MtyIdent(_) | ModuleType::MtyAlias(_, _) => {}
        ModuleType::MtySignature(sig_items) => {
            for item in sig_items.iter() {
                match item {
                    SignatureItem::SigValue(_, vd) => {
                        force_generalize_sig_type_rec(ctx, vd.val_type, seen);
                    }
                    SignatureItem::SigModule(_, md, _) => {
                        force_generalize_module_type_rec(ctx, &md.md_type, seen);
                    }
                    SignatureItem::SigModtype(_, mtd) => {
                        if let Some(inner) = &mtd.mtd_type {
                            force_generalize_module_type_rec(ctx, inner, seen);
                        }
                    }
                    _ => {}
                }
            }
        }
        ModuleType::MtyFunctor {
            param_type, result, ..
        } => {
            if let Some(param_mty) = param_type.as_deref() {
                force_generalize_module_type_rec(ctx, param_mty, seen);
            }
            force_generalize_module_type_rec(ctx, result, seen);
        }
    }
}

/// [`force_generalize_sig_type`] on every value of a module type.
pub fn force_generalize_module_sig_values(ctx: &TypeContext, mty: &crate::types::decl::ModuleType) {
    let mut seen = TypeExprRefSet::new();
    force_generalize_module_type_rec(ctx, mty, &mut seen);
}

/// [`force_generalize_sig_type`] on every value of a signature.
pub fn force_generalize_signature_values(
    ctx: &TypeContext,
    sig_items: &[crate::types::decl::SignatureItem],
) {
    use crate::types::decl::SignatureItem;

    let mut seen = TypeExprRefSet::new();
    for item in sig_items {
        match item {
            SignatureItem::SigValue(_, vd) => {
                force_generalize_sig_type_rec(ctx, vd.val_type, &mut seen);
            }
            SignatureItem::SigModule(_, md, _) => {
                force_generalize_module_type_rec(ctx, &md.md_type, &mut seen);
            }
            SignatureItem::SigModtype(_, mtd) => {
                if let Some(inner) = &mtd.mtd_type {
                    force_generalize_module_type_rec(ctx, inner, &mut seen);
                }
            }
            _ => {}
        }
    }
}

/// Generalize the structure of a type at a given level.
fn generalize_structure_rec(ctx: &TypeContext, var_level: i32, ty: TypeExprRef) {
    let ty = ctx.repr(ty);
    let level = ctx.get_level(ty);

    if level == GENERIC_LEVEL {
        return;
    }

    enum Action {
        LowerVar,
        PromoteAndRecurse {
            children: Vec<TypeExprRef>,
            clear_abbrev: Option<AbbrevMemoRef>,
        },
        Noop,
    }

    let action = {
        let desc = ctx.get_desc(ty);
        if matches!(&*desc, TypeDesc::Tvar(..)) && level > var_level {
            Action::LowerVar
        } else if level > ctx.current_level() {
            match &*desc {
                // Match OCaml ctype.ml is_object_type path guard in generalize_structure:
                // object types (names starting with '#') are not promoted here.
                TypeDesc::Tconstr { path, .. } if path.head_name().starts_with('#') => Action::Noop,
                TypeDesc::Tconstr { abbrev, .. } => {
                    let mut children = Vec::new();
                    iter_type_expr(ctx, ty, |child| children.push(child));
                    Action::PromoteAndRecurse {
                        children,
                        clear_abbrev: Some(*abbrev),
                    }
                }
                _ => {
                    let mut children = Vec::new();
                    iter_type_expr(ctx, ty, |child| children.push(child));
                    Action::PromoteAndRecurse {
                        children,
                        clear_abbrev: None,
                    }
                }
            }
        } else {
            Action::Noop
        }
    };

    match action {
        Action::LowerVar => {
            ctx.set_level(ty, var_level);
        }
        Action::PromoteAndRecurse {
            children,
            clear_abbrev,
        } => {
            if let Some(abbrev) = clear_abbrev {
                ctx.clear_abbrev_memo(abbrev);
            }
            ctx.set_level(ty, GENERIC_LEVEL);
            for child in children {
                generalize_structure_rec(ctx, var_level, child);
            }
        }
        Action::Noop => {}
    }
}

/// OCaml `Ctype.generalize_structure`: generalize the nodes above
/// `var_level`, but leave type variables at their level.
pub fn generalize_structure(ctx: &TypeContext, var_level: i32, ty: TypeExprRef) {
    if ctx.compiler_counters_enabled() {
        crate::perf_counters::census_generalize(ctx, ctx.current_level(), ty);
    }
    // OCaml: simple_abbrevs := Mnil
    ctx.clear_simple_abbrevs();
    generalize_structure_rec(ctx, var_level, ty);
}

fn generalize_expansive_rec(
    ctx: &TypeContext,
    env: &Env,
    var_level: i32,
    visited: &mut TypeExprRefSet,
    ty: TypeExprRef,
) {
    let ty = ctx.repr(ty);
    let level = ctx.get_level(ty);
    if level == GENERIC_LEVEL || level <= var_level {
        return;
    }
    if !visited.insert(ty) {
        return;
    }

    enum Action {
        Constr {
            path: Path,
            args: Vec<TypeExprRef>,
        },
        Package {
            args: Vec<TypeExprRef>,
        },
        Arrow {
            args: Vec<TypeExprRef>,
            ret: TypeExprRef,
        },
        Recurse(Vec<TypeExprRef>),
    }

    let action = {
        let desc = ctx.get_desc(ty);
        match &*desc {
            TypeDesc::Tconstr { path, args, .. } => Action::Constr {
                path: *path,
                args: ctx.type_list(args).to_vec(),
            },
            TypeDesc::Tpackage { args, .. } => Action::Package {
                args: ctx.type_list(args).to_vec(),
            },
            TypeDesc::Tarrow { args, ret } => Action::Arrow {
                args: ctx.type_args(args).iter().map(|arg| arg.typ).collect(),
                ret: *ret,
            },
            _ => {
                let mut children = Vec::new();
                iter_type_expr(ctx, ty, |child| children.push(child));
                Action::Recurse(children)
            }
        }
    };

    match action {
        Action::Constr { path, args } => {
            let mut variances = lookup_type_decl_for_path(ctx, env, &path)
                .map(|decl| decl.type_variance.clone())
                .unwrap_or_else(|| vec![Variance::MAY_INV; args.len()]);
            if !args.is_empty() && variances.iter().all(|v| *v == Variance::NULL) {
                variances = vec![Variance::MAY_INV; args.len()];
            }
            for (index, arg) in args.iter().enumerate() {
                let variance = variances.get(index).copied().unwrap_or(Variance::MAY_INV);
                if variance.mem(VarianceFlag::MayWeak) {
                    generalize_structure(ctx, var_level, *arg);
                } else {
                    generalize_expansive_rec(ctx, env, var_level, visited, *arg);
                }
            }
        }
        Action::Package { args } => {
            for arg in args {
                generalize_structure(ctx, var_level, arg);
            }
        }
        Action::Arrow { args, ret } => {
            for arg in args {
                generalize_structure(ctx, var_level, arg);
            }
            generalize_expansive_rec(ctx, env, var_level, visited, ret);
        }
        Action::Recurse(children) => {
            for child in children {
                generalize_expansive_rec(ctx, env, var_level, visited, child);
            }
        }
    }
}

/// OCaml `Ctype.generalize_expansive`: generalize `ty` except where it
/// appears in an expansive position (contravariant or under a mutable
/// constructor), which is lowered to the non-generalizable level.
pub fn generalize_expansive(ctx: &TypeContext, env: &Env, ty: TypeExprRef) {
    if ctx.compiler_counters_enabled() {
        crate::perf_counters::census_generalize(ctx, ctx.nongen_level(), ty);
    }
    // OCaml: simple_abbrevs := Mnil
    ctx.clear_simple_abbrevs();
    let mut visited = TypeExprRefSet::new();
    generalize_expansive_rec(ctx, env, ctx.nongen_level(), &mut visited, ty);
}

/// Compute actual variance for each type parameter of a type declaration.
/// This matches OCaml's compute_variance_decl in typedecl.ml.
///
/// Without this, unannotated type params default to FULL (all flags including MayWeak),
/// causing generalize_expansive to prevent generalization of covariant params.
/// OCaml infers actual variance from the type body.
pub fn compute_variance_decl(
    ctx: &TypeContext,
    env: &Env,
    decl: &super::decl::TypeDeclaration,
    required: &[(bool, bool, bool)],
) -> Vec<Variance> {
    let params = &decl.type_params;
    let make = |p: bool, n: bool, i: bool| {
        Variance::null()
            .set(VarianceFlag::MayPos, p)
            .set(VarianceFlag::MayNeg, n)
            .set(VarianceFlag::MayWeak, n)
            .set(VarianceFlag::Inj, i)
    };

    // OCaml typedecl.ml:1277-1285 handles abstract/open types without
    // manifests before the general occurrence walk. This keeps abstract
    // covariant parameters non-injective, which is observable in constrained
    // parameter propagation diagnostics.
    if matches!(
        decl.type_kind,
        super::TypeKind::TypeAbstract | super::TypeKind::TypeOpen
    ) && decl.type_manifest.is_none()
    {
        return params
            .iter()
            .enumerate()
            .map(|(idx, _)| {
                let (c, n, i) = required.get(idx).copied().unwrap_or((true, true, false));
                make(
                    !n,
                    !c,
                    !matches!(decl.type_kind, super::TypeKind::TypeAbstract) || i,
                )
            })
            .collect();
    }

    // OCaml typedecl.ml:1278-1312.
    let mut mn: Vec<(bool, TypeExprRef)> = Vec::new();
    if let Some(manifest) = decl.type_manifest {
        mn.push((false, manifest));
    }
    let is_abstract = matches!(decl.type_kind, super::TypeKind::TypeAbstract);
    match &decl.type_kind {
        super::TypeKind::TypeAbstract | super::TypeKind::TypeOpen => compute_variance_type(
            ctx,
            env,
            params,
            is_abstract,
            decl.type_private,
            required,
            &mn,
        ),
        super::TypeKind::TypeVariant(constructors, _)
            if constructors.iter().all(|cstr| cstr.cd_res.is_none()) =>
        {
            let mut tyl = mn;
            for cstr in constructors {
                tyl.extend(constructor_fields(&cstr.cd_args));
            }
            compute_variance_type(
                ctx,
                env,
                params,
                is_abstract,
                decl.type_private,
                required,
                &tyl,
            )
        }
        super::TypeKind::TypeVariant(constructors, _) => {
            // `compute_variance_gadt` on the manifest and on each
            // constructor, then the union of the results.
            // Each part's (strictness, type) fields and GADT result type.
            type VariancePart = (Vec<(bool, TypeExprRef)>, Option<TypeExprRef>);
            let mut tll: Vec<VariancePart> =
                mn.into_iter().map(|field| (vec![field], None)).collect();
            for cstr in constructors {
                tll.push((constructor_fields(&cstr.cd_args), cstr.cd_res));
            }
            let mut varl: Option<Vec<Variance>> = None;
            for (tl, ret_type) in &tll {
                let vari =
                    compute_variance_gadt(ctx, env, params, is_abstract, required, tl, *ret_type);
                varl = Some(match varl {
                    None => vari,
                    Some(acc) => acc
                        .iter()
                        .zip(vari.iter())
                        .map(|(a, b)| a.union(b))
                        .collect(),
                });
            }
            varl.unwrap_or_default()
                .into_iter()
                .map(|v| {
                    if v.mem(VarianceFlag::Pos) && v.mem(VarianceFlag::Neg) {
                        Variance::full()
                    } else {
                        v
                    }
                })
                .collect()
        }
        super::TypeKind::TypeRecord(labels, _) => {
            let mut tyl = mn;
            for label in labels {
                tyl.push((
                    label.ld_mutable == super::asttypes::MutableFlag::Mutable,
                    label.ld_type,
                ));
            }
            compute_variance_type(
                ctx,
                env,
                params,
                is_abstract,
                decl.type_private,
                required,
                &tyl,
            )
        }
    }
}

/// OCaml `compute_variance_gadt` (typedecl.ml:1235-1263): a constructor
/// without a return type is computed as if the declaration were private; one
/// with a return type `t<tyl>` uses `tyl` as the parameters.
fn compute_variance_gadt(
    ctx: &TypeContext,
    env: &Env,
    params: &[TypeExprRef],
    is_abstract: bool,
    required: &[(bool, bool, bool)],
    tl: &[(bool, TypeExprRef)],
    ret_type: Option<TypeExprRef>,
) -> Vec<Variance> {
    match ret_type {
        None => compute_variance_type(
            ctx,
            env,
            params,
            is_abstract,
            PrivateFlag::Private,
            required,
            tl,
        ),
        Some(ret_type) => {
            let ret_type = ctx.repr(ret_type);
            let tyl: Vec<TypeExprRef> = match &*ctx.get_desc(ret_type) {
                TypeDesc::Tconstr { args, .. } => {
                    ctx.type_list(args).iter().map(|ty| ctx.repr(ty)).collect()
                }
                _ => params.to_vec(),
            };
            compute_variance_type(
                ctx,
                env,
                &tyl,
                is_abstract,
                PrivateFlag::Private,
                required,
                tl,
            )
        }
    }
}

/// The occurrence walk and final per-parameter step of OCaml
/// `compute_variance_type` (typedecl.ml:1121-1224) with `check = false`.
fn compute_variance_type(
    ctx: &TypeContext,
    env: &Env,
    params: &[TypeExprRef],
    is_abstract: bool,
    private: PrivateFlag,
    required: &[(bool, bool, bool)],
    tyl: &[(bool, TypeExprRef)],
) -> Vec<Variance> {
    let make = |p: bool, n: bool, i: bool| {
        Variance::null()
            .set(VarianceFlag::MayPos, p)
            .set(VarianceFlag::MayNeg, n)
            .set(VarianceFlag::MayWeak, n)
            .set(VarianceFlag::Inj, i)
    };
    let mut visited: HashMap<TypeExprRef, Variance> = HashMap::new();
    // OCaml compiler/ml/typedecl.ml:1128-1143 still walks the body of a
    // zero-parameter declaration to compute occurrences. That traversal has
    // observable `Env.find_type` lazy-forcing effects for constructor payloads
    // such as `Pervasives.ref`, so do not return early when `params` is empty.
    let param_reprs: Vec<TypeExprRef> = params.iter().map(|p| ctx.repr(*p)).collect();
    for (is_mutable, ty) in tyl {
        let initial_variance = if *is_mutable {
            Variance::FULL
        } else {
            Variance::covariant()
        };
        compute_variance_rec(ctx, env, &mut visited, initial_variance, *ty);
    }

    let is_type_var =
        |ty: TypeExprRef| matches!(&*ctx.borrow_desc(ctx.repr(ty)), TypeDesc::Tvar(..));
    let is_concrete = !is_abstract;

    // OCaml typedecl.ml:1200-1224: occurrence variance is unioned with the
    // required row only where the declaration kind/private flag makes that
    // row semantically relevant.
    param_reprs
        .iter()
        .enumerate()
        .map(|(idx, p)| {
            let mut variance = visited.get(p).copied().unwrap_or(Variance::NULL);
            let (required_pos, required_neg, required_inj) =
                required.get(idx).copied().unwrap_or((false, false, false));
            let (required_pos, required_neg) = if required_pos || required_neg {
                (required_pos, required_neg)
            } else {
                (true, true)
            };
            let is_tvar = is_type_var(*p);
            let (pos, neg) = if private == PrivateFlag::Private || !is_tvar {
                (required_pos, required_neg)
            } else {
                (false, false)
            };
            let inj = is_concrete || (required_inj && private == PrivateFlag::Private);
            variance = variance.union(&make(pos, neg, inj));
            if is_concrete {
                let (lower_pos, lower_neg, _, _) = variance.get_lower();
                if lower_pos && lower_neg {
                    variance = Variance::full();
                } else if !is_tvar {
                    let required_variance = if required_pos {
                        if required_neg {
                            Variance::full()
                        } else {
                            Variance::covariant()
                        }
                    } else {
                        Variance::covariant().conjugate()
                    };
                    variance = variance.union(&required_variance);
                }
            }
            // typedecl.ml:1222: `set May_weak (mem May_neg v) v`, the
            // upper (may) bound, not the lower `Neg`.
            if is_abstract && private == PrivateFlag::Public {
                variance
            } else {
                let may_neg = variance.mem(VarianceFlag::MayNeg);
                variance.set(VarianceFlag::MayWeak, may_neg)
            }
        })
        .collect()
}

/// Why `compute_variance_type` or `compute_variance_gadt` refuses a
/// declaration.
pub(crate) enum VarianceError {
    /// `Varying_anonymous`.
    Anonymous,
    /// `Bad_variance`: the parameter, counted from 1, or the code of a type
    /// variable that is no parameter.
    Bad {
        param_index: i32,
        actual: (bool, bool, bool),
        expected: (bool, bool, bool),
    },
}

/// The arguments of the result of a GADT constructor, `None` without one
/// (typedecl.ml:1290-1295).
fn gadt_result_params(
    ctx: &TypeContext,
    ret_type: Option<TypeExprRef>,
) -> Option<Vec<TypeExprRef>> {
    let ret_type = ctx.repr(ret_type?);
    match &*ctx.get_desc(ret_type) {
        TypeDesc::Tconstr { args, .. } => {
            Some(ctx.type_list(args).iter().map(|ty| ctx.repr(ty)).collect())
        }
        _ => None,
    }
}

/// The fields of a constructor, each with whether it is mutable
/// (`for_constr`, typedecl.ml:1277-1282).
fn constructor_fields(args: &super::decl::ConstructorArguments) -> Vec<(bool, TypeExprRef)> {
    match args {
        super::decl::ConstructorArguments::CstrTuple(types) => {
            types.iter().map(|ty| (false, *ty)).collect()
        }
        super::decl::ConstructorArguments::CstrRecord(labels) => label_fields(labels).collect(),
    }
}

fn label_fields(labels: &[LabelDeclaration]) -> impl Iterator<Item = (bool, TypeExprRef)> + '_ {
    labels.iter().map(|label| {
        (
            label.ld_mutable == super::asttypes::MutableFlag::Mutable,
            label.ld_type,
        )
    })
}

/// The test of `compute_variance_gadt` (typedecl.ml:1294-1307): an argument
/// of the result `params` with a sign must be a variable that occurs in no
/// other argument. Cost: nothing without a sign, else the free variables of
/// every argument.
fn check_gadt_result(
    ctx: &TypeContext,
    params: &[TypeExprRef],
    required: &[(bool, bool, bool)],
) -> Result<(), VarianceError> {
    if required.iter().all(|&(c, n, _)| !c && !n) {
        return Ok(());
    }
    let free: Vec<HashSet<TypeExprRef>> = (params.iter())
        .map(|&param| free_type_variables(ctx, &[param]))
        .collect();
    for (at, (&param, &(c, n, _))) in params.iter().zip(required).enumerate() {
        let constrained = !btype::is_tvar(ctx, param)
            || (free.iter().enumerate()).any(|(other, free)| other != at && free.contains(&param));
        if (c || n) && constrained {
            return Err(VarianceError::Anonymous);
        }
    }
    Ok(())
}

/// [`check_gadt_result`] of every constructor of `decl` that has a result.
pub(crate) fn check_gadt_results(
    ctx: &TypeContext,
    decl: &super::decl::TypeDeclaration,
    required: &[(bool, bool, bool)],
) -> Result<(), VarianceError> {
    let super::TypeKind::TypeVariant(constructors, _) = &decl.type_kind else {
        return Ok(());
    };
    for constructor in constructors {
        if let Some(params) = gadt_result_params(ctx, constructor.cd_res) {
            check_gadt_result(ctx, &params, required)?;
        }
    }
    Ok(())
}

/// `compute_variance_decl env true` (typedecl.ml:1319-1358) without its
/// result: whether the variances of `decl` in `env` are what `required`
/// asks, a (positive, negative, injective) a parameter. The caller has
/// asked [`check_gadt_results`]. Cost: for a declaration whose parameters
/// are variables without a sign, and that has no GADT result, one test a
/// parameter, since nothing can fail; else a variance walk of its body and
/// [`check_variance_type`].
pub(crate) fn check_variance_decl(
    ctx: &TypeContext,
    env: &Env,
    decl: &super::decl::TypeDeclaration,
    required: &[(bool, bool, bool)],
) -> Result<(), VarianceError> {
    let params: Vec<TypeExprRef> = decl.type_params.iter().map(|ty| ctx.repr(*ty)).collect();
    let gadt = match &decl.type_kind {
        super::TypeKind::TypeVariant(constructors, _) => constructors
            .iter()
            .any(|constructor| constructor.cd_res.is_some()),
        _ => false,
    };
    if !gadt
        && required.iter().all(|&(c, n, i)| !c && !n && !i)
        && params.iter().all(|&param| btype::is_tvar(ctx, param))
    {
        return Ok(());
    }
    let mut fields: Vec<(bool, TypeExprRef)> = Vec::new();
    fields.extend(decl.type_manifest.map(|manifest| (false, manifest)));
    match &decl.type_kind {
        super::TypeKind::TypeAbstract | super::TypeKind::TypeOpen => {
            if fields.is_empty() {
                return Ok(());
            }
        }
        super::TypeKind::TypeRecord(labels, _) => fields.extend(label_fields(labels)),
        super::TypeKind::TypeVariant(constructors, _) if gadt => {
            if !fields.is_empty() {
                check_variance_type(ctx, env, &params, required, &fields)?;
            }
            for constructor in constructors {
                let fields = constructor_fields(&constructor.cd_args);
                let result = gadt_result_params(ctx, constructor.cd_res);
                check_variance_type(
                    ctx,
                    env,
                    result.as_deref().unwrap_or(&params),
                    required,
                    &fields,
                )?;
            }
            return Ok(());
        }
        super::TypeKind::TypeVariant(constructors, _) => {
            for constructor in constructors {
                fields.extend(constructor_fields(&constructor.cd_args));
            }
        }
    }
    check_variance_type(ctx, env, &params, required, &fields)
}

/// `compute_variance_extension env true` (typedecl.ml:1314-1317) without its
/// result. Cost: [`check_gadt_result`] and [`check_variance_type`].
pub(crate) fn check_variance_extension(
    ctx: &TypeContext,
    env: &Env,
    ext: &super::ExtensionConstructor,
    required: &[(bool, bool, bool)],
) -> Result<(), VarianceError> {
    let params = match gadt_result_params(ctx, ext.ext_ret_type) {
        Some(params) => {
            check_gadt_result(ctx, &params, required)?;
            params
        }
        None => ext.ext_type_params.iter().map(|ty| ctx.repr(*ty)).collect(),
    };
    check_variance_type(
        ctx,
        env,
        &params,
        required,
        &constructor_fields(&ext.ext_args),
    )
}

/// The part of `compute_variance_type` under `if check`
/// (typedecl.ml:1184-1240): the variance of every parameter that is a
/// variable, then what the constrained parameters allow the other variables.
/// `params` are representatives; two of them can be one variable. Cost: a
/// variance walk of `fields`; with a variable that is no parameter also one
/// of the constrained parameters, and for each node of `fields` one
/// [`equal`] with each of theirs.
fn check_variance_type(
    ctx: &TypeContext,
    env: &Env,
    params: &[TypeExprRef],
    required: &[(bool, bool, bool)],
    fields: &[(bool, TypeExprRef)],
) -> Result<(), VarianceError> {
    // typedecl.ml:1167-1171: no sign asks for nothing.
    let required = |at: usize| match required[at] {
        (false, false, i) => (true, true, i),
        required => required,
    };
    let mut occurrences: HashMap<TypeExprRef, Variance> = HashMap::new();
    for &(mutable, ty) in fields {
        let variance = if mutable {
            Variance::FULL
        } else {
            Variance::covariant()
        };
        compute_variance_rec(ctx, env, &mut occurrences, variance, ty);
    }
    let occurrence = |ty: &TypeExprRef| occurrences.get(ty).copied().unwrap_or(Variance::NULL);
    for (at, param) in params.iter().enumerate() {
        if !btype::is_tvar(ctx, *param) {
            continue;
        }
        let (c, n, i) = required(at);
        let variance = occurrence(param);
        let ((co, cn), ij) = (variance.get_upper(), variance.is_injective());
        if (co && !c) || (cn && !n) || (!ij && i) {
            return Err(VarianceError::Bad {
                param_index: at as i32 + 1,
                actual: (co, cn, ij),
                expected: (c, n, i),
            });
        }
    }

    let mut free = free_type_variables(ctx, params);
    for param in params {
        free.remove(param);
    }
    if free.is_empty() {
        return Ok(());
    }
    let mut allowed: HashMap<TypeExprRef, Variance> = HashMap::new();
    for (at, param) in params.iter().enumerate() {
        if btype::is_tvar(ctx, *param) {
            continue;
        }
        let variance = match required(at) {
            (true, true, _) => Variance::full(),
            (true, false, _) => Variance::covariant(),
            (false, ..) => Variance::covariant().conjugate(),
        };
        compute_variance_rec(ctx, env, &mut allowed, variance, *param);
    }
    let mut visited = TypeExprRefSet::new();
    let mut children = Vec::new();
    // The nodes still to check, the next one last.
    let mut pending: Vec<TypeExprRef> = fields.iter().rev().map(|(_, ty)| *ty).collect();
    while let Some(ty) = pending.pop() {
        let ty = ctx.repr(ty);
        if !visited.insert(ty) {
            continue;
        }
        let (c1, n1) = occurrence(&ty).get_upper();
        if !c1 && !n1 {
            continue;
        }
        let (c2, n2, _, i2) = (allowed.iter())
            .filter(|(other, _)| equal(ctx, env, false, &[ty], &[**other]))
            .fold(Variance::NULL, |joined, (_, variance)| {
                joined.union(variance)
            })
            .get_lower();
        if (c2 || !c1) && (n2 || !n1) {
            continue;
        }
        if free.contains(&ty) {
            return Err(VarianceError::Bad {
                param_index: match (i2, c2 || n2) {
                    (false, _) => -2,
                    (true, true) => -1,
                    (true, false) => -3,
                },
                actual: (c1, n1, false),
                expected: (c2, n2, false),
            });
        }
        iter_type_expr(ctx, ty, |child| children.push(child));
        pending.extend(children.drain(..).rev());
    }
    Ok(())
}

/// `Ctype.free_variables` (ctype.ml:370-404) of `types` without an
/// environment. Cost: one visit of each node.
fn free_type_variables(ctx: &TypeContext, types: &[TypeExprRef]) -> HashSet<TypeExprRef> {
    let mut free = HashSet::new();
    let mut visited = TypeExprRefSet::new();
    let mut pending = types.to_vec();
    while let Some(ty) = pending.pop() {
        let ty = ctx.repr(ty);
        if !visited.insert(ty) {
            continue;
        }
        match &*ctx.get_desc(ty) {
            TypeDesc::Tvar(..) => {
                free.insert(ty);
            }
            TypeDesc::Tobject { fields, .. } => pending.push(*fields),
            TypeDesc::Tfield { typ, rest, .. } => pending.extend([*typ, *rest]),
            TypeDesc::Tvariant(row) => {
                let row = btype::row_repr(ctx, &ctx.row_desc(row));
                btype::iter_row(ctx, &row, |child| pending.push(child));
                if !btype::static_row(ctx, &row) {
                    pending.push(row.row_more);
                }
            }
            _ => iter_type_expr(ctx, ty, |child| pending.push(child)),
        }
    }
    free
}

pub(crate) fn equal_type_exprs_without_renaming(
    ctx: &TypeContext,
    env: &Env,
    left: TypeExprRef,
    right: TypeExprRef,
) -> bool {
    equal(ctx, env, false, &[left], &[right])
}

/// `type_pairs`, `subst` and `rename` of OCaml `eqtype`
/// (compiler/ml/ctype.ml:2996-3165).
pub(crate) struct EqtypeState {
    pairs: HashSet<(TypeExprRef, TypeExprRef)>,
    subst: Vec<(TypeExprRef, TypeExprRef)>,
    rename: bool,
    /// ctype.ml:3361-3362: `eqtype_list` starts from an empty `univar_pairs`.
    univars: UnivarPairs,
}

/// `Ctype.equal env rename tyl1 tyl2` (ctype.ml:3357-3372): whether two
/// lists of types are the same, with `rename` up to one renaming of the
/// variables of all of them. It leaves the types as they were: expanding a
/// type whose parameter has a constraint unifies the parameter with the
/// argument, which changes the argument (ctype.ml:3359-3363). Cost: one
/// snapshot and the walk.
pub(crate) fn equal(
    ctx: &TypeContext,
    env: &Env,
    rename: bool,
    left: &[TypeExprRef],
    right: &[TypeExprRef],
) -> bool {
    if left.is_empty() && right.is_empty() {
        return true;
    }
    let mut state = EqtypeState {
        pairs: HashSet::new(),
        subst: Vec::new(),
        rename,
        univars: UnivarPairs::default(),
    };
    let snapshot = ctx.snapshot_type_state();
    let equal =
        equal_type_expr_lists_without_renaming(ctx, env, &mut state, left.into(), right.into())
            .is_ok();
    ctx.restore_type_state(snapshot);
    equal
}

/// The `Tvar _, Tvar _ when rename` case of `eqtype`: the renaming must stay
/// a bijection.
fn eqtype_rename_vars(
    ctx: &TypeContext,
    state: &mut EqtypeState,
    left: TypeExprRef,
    right: TypeExprRef,
) -> TypeResult<()> {
    // normalize_subst
    if state
        .subst
        .iter()
        .any(|(a, b)| ctx.repr(*a) != *a || ctx.repr(*b) != *b)
    {
        for (a, b) in state.subst.iter_mut() {
            *a = ctx.repr(*a);
            *b = ctx.repr(*b);
        }
    }
    match state.subst.iter().find(|(a, _)| *a == left) {
        Some((_, mapped)) => {
            if *mapped != right {
                return Err(TypeError::Unify(vec![]));
            }
        }
        None => {
            if state.subst.iter().any(|(_, b)| *b == right) {
                return Err(TypeError::Unify(vec![]));
            }
            state.subst.insert(0, (left, right));
        }
    }
    Ok(())
}

fn equal_type_exprs_without_renaming_rec(
    ctx: &TypeContext,
    env: &Env,
    type_pairs: &mut EqtypeState,
    left: TypeExprRef,
    right: TypeExprRef,
) -> TypeResult<()> {
    if left == right {
        return Ok(());
    }

    let left = ctx.repr(left);
    let right = ctx.repr(right);
    if left == right {
        return Ok(());
    }

    if type_pairs.rename
        && matches!(*ctx.get_desc(left), TypeDesc::Tvar(..))
        && matches!(*ctx.get_desc(right), TypeDesc::Tvar(..))
    {
        return eqtype_rename_vars(ctx, type_pairs, left, right);
    }

    {
        let left_desc = ctx.get_desc(left);
        let right_desc = ctx.get_desc(right);
        if let (
            TypeDesc::Tconstr {
                path: left_path,
                args: left_args,
                ..
            },
            TypeDesc::Tconstr {
                path: right_path,
                args: right_args,
                ..
            },
        ) = (&*left_desc, &*right_desc)
        {
            if left_args.is_empty() && right_args.is_empty() && left_path.same(right_path) {
                return Ok(());
            }
        }
    }

    // ctype.ml:3041-3042.
    let left_expanded = ctx.repr(expand_head_rigid(ctx, env, left));
    let right_expanded = ctx.repr(expand_head_rigid(ctx, env, right));
    if left_expanded == right_expanded {
        return Ok(());
    }
    if !type_pairs.pairs.insert((left_expanded, right_expanded)) {
        return Ok(());
    }
    if type_pairs.rename
        && matches!(*ctx.get_desc(left_expanded), TypeDesc::Tvar(..))
        && matches!(*ctx.get_desc(right_expanded), TypeDesc::Tvar(..))
    {
        return eqtype_rename_vars(ctx, type_pairs, left_expanded, right_expanded);
    }

    let left_desc = ctx.get_desc(left_expanded);
    let right_desc = ctx.get_desc(right_expanded);
    match (&*left_desc, &*right_desc) {
        (
            TypeDesc::Tarrow {
                args: left_args,
                ret: left_ret,
            },
            TypeDesc::Tarrow {
                args: right_args,
                ret: right_ret,
            },
        ) if left_args.len() == right_args.len()
            && ctx
                .type_args(left_args)
                .iter()
                .zip(ctx.type_args(right_args).iter())
                .all(|(a, b)| a.label().same_label(b.label())) =>
        {
            let left_args = *left_args;
            let right_args = *right_args;
            let left_ret = *left_ret;
            let right_ret = *right_ret;
            for (left, right) in ctx
                .type_args(left_args)
                .iter()
                .zip(ctx.type_args(right_args).iter())
            {
                equal_type_exprs_without_renaming_rec(ctx, env, type_pairs, left.typ, right.typ)?;
            }
            equal_type_exprs_without_renaming_rec(ctx, env, type_pairs, left_ret, right_ret)
        }
        (TypeDesc::Ttuple(left_items), TypeDesc::Ttuple(right_items)) => {
            let left_items = *left_items;
            let right_items = *right_items;
            equal_type_expr_lists_without_renaming(
                ctx,
                env,
                type_pairs,
                ctx.type_list(left_items),
                ctx.type_list(right_items),
            )
        }
        (
            TypeDesc::Tconstr {
                path: left_path,
                args: left_args,
                ..
            },
            TypeDesc::Tconstr {
                path: right_path,
                args: right_args,
                ..
            },
        ) if left_path.same(right_path) => {
            let left_args = *left_args;
            let right_args = *right_args;
            equal_type_expr_lists_without_renaming(
                ctx,
                env,
                type_pairs,
                ctx.type_list(left_args),
                ctx.type_list(right_args),
            )
        }
        (
            TypeDesc::Tpackage {
                path: left_path,
                lids: left_lids,
                args: left_args,
            },
            TypeDesc::Tpackage {
                path: right_path,
                lids: right_lids,
                args: right_args,
            },
        ) => {
            // ctype.ml:3252-3257.
            let left = (
                ctx.get_level(left_expanded),
                *left_path,
                *left_lids,
                *left_args,
            );
            let right = (
                ctx.get_level(right_expanded),
                *right_path,
                *right_lids,
                *right_args,
            );
            let (result, compared) = unify_package(ctx, env, left, right, |left, right| {
                equal_type_expr_lists_without_renaming(
                    ctx,
                    env,
                    type_pairs,
                    left.into(),
                    right.into(),
                )
            });
            if compared {
                type_pairs.univars.forget();
            }
            result.unwrap_or(Err(TypeError::Unify(vec![])))
        }
        (TypeDesc::Tvariant(left_row), TypeDesc::Tvariant(right_row)) => {
            let left_row = ctx.row_desc(left_row);
            let right_row = ctx.row_desc(right_row);
            equal_rows_without_renaming(ctx, env, type_pairs, &left_row, &right_row)
        }
        (
            TypeDesc::Tobject {
                fields: left_fields,
                ..
            },
            TypeDesc::Tobject {
                fields: right_fields,
                ..
            },
        ) => {
            let left_fields = *left_fields;
            let right_fields = *right_fields;
            equal_object_fields_without_renaming(ctx, env, type_pairs, left_fields, right_fields)
        }
        (TypeDesc::Tfield { .. }, TypeDesc::Tfield { .. }) => {
            equal_object_fields_without_renaming(
                ctx,
                env,
                type_pairs,
                left_expanded,
                right_expanded,
            )
        }
        (TypeDesc::Tnil, TypeDesc::Tnil) => Ok(()),
        (
            TypeDesc::Tpoly {
                body: left_body,
                vars,
            },
            TypeDesc::Tpoly {
                body: right_body,
                vars: right_vars,
            },
        ) if vars.is_empty() && right_vars.is_empty() => {
            let left_body = *left_body;
            let right_body = *right_body;
            equal_type_exprs_without_renaming_rec(ctx, env, type_pairs, left_body, right_body)
        }
        (
            TypeDesc::Tpoly {
                body: left_body,
                vars,
            },
            TypeDesc::Tpoly {
                body: right_body,
                vars: right_vars,
            },
        ) => {
            // ctype.ml:3268-3270: the binders are entered as a scope of pairs.
            let (left_body, right_body) = (*left_body, *right_body);
            let Some(saved) = type_pairs.univars.enter(
                ctx,
                env,
                left_body,
                ctx.type_list(vars),
                right_body,
                ctx.type_list(right_vars),
            ) else {
                return Err(TypeError::Unify(vec![]));
            };
            let result =
                equal_type_exprs_without_renaming_rec(ctx, env, type_pairs, left_body, right_body);
            type_pairs.univars.leave(saved);
            result
        }
        // ctype.ml:3271-3272: two universal variables are equal when paired.
        (TypeDesc::Tunivar(..), TypeDesc::Tunivar(..)) => {
            if type_pairs.univars.unify(ctx, left_expanded, right_expanded) {
                Ok(())
            } else {
                Err(TypeError::Unify(vec![]))
            }
        }
        _ => Err(TypeError::Unify(vec![])),
    }
}

fn equal_type_expr_lists_without_renaming(
    ctx: &TypeContext,
    env: &Env,
    type_pairs: &mut EqtypeState,
    left: crate::types::type_expr::TypeSlice<'_>,
    right: crate::types::type_expr::TypeSlice<'_>,
) -> TypeResult<()> {
    if left.len() != right.len() {
        return Err(TypeError::Unify(vec![]));
    }
    for (left_item, right_item) in left.iter().zip(right.iter()) {
        equal_type_exprs_without_renaming_rec(ctx, env, type_pairs, left_item, right_item)?;
    }
    Ok(())
}

/// `Ctype.expand_head_rigid` (ctype.ml:3007-3012).
fn expand_head_rigid(ctx: &TypeContext, env: &Env, ty: TypeExprRef) -> TypeExprRef {
    let old = ctx.set_rigid_variants(true);
    let expanded = expand_head(ctx, env, ty);
    ctx.set_rigid_variants(old);
    expanded
}

fn equal_rows_without_renaming(
    ctx: &TypeContext,
    env: &Env,
    type_pairs: &mut EqtypeState,
    left: &RowDesc,
    right: &RowDesc,
) -> TypeResult<()> {
    // ctype.ml:3147-3150 `eqtype_row`: try expanding the right row's
    // `row_more` first (needed when called from Includecore.type_manifest).
    let right_more = ctx.repr(expand_head_rigid(ctx, env, btype::row_more(ctx, right)));
    let expanded_right = match &*ctx.get_desc(right_more) {
        TypeDesc::Tvariant(row) => Some(*row),
        _ => None,
    };
    if let Some(expanded_right) = expanded_right {
        return equal_rows_without_renaming(
            ctx,
            env,
            type_pairs,
            left,
            &ctx.row_desc(expanded_right),
        );
    }
    let left = row_repr_ref(ctx, left);
    let right = row_repr_ref(ctx, right);
    let left = left.as_ref();
    let right = right.as_ref();
    let (left_only, right_only, pairs) = merge_row_fields(&left.row_fields, &right.row_fields);
    if left.row_closed != right.row_closed
        || (!left.row_closed && (!left_only.is_empty() || !right_only.is_empty()))
        || left_only
            .iter()
            .chain(right_only.iter())
            .any(|(_, field)| !btype::row_field_is_absent(ctx, field))
    {
        return Err(TypeError::Unify(vec![]));
    }

    if !btype::static_row(ctx, left) {
        equal_type_exprs_without_renaming_rec(ctx, env, type_pairs, left.row_more, right.row_more)?;
    }
    for (_, left_field, right_field) in pairs {
        equal_row_fields_without_renaming(ctx, env, type_pairs, left_field, right_field)?;
    }
    Ok(())
}

fn equal_row_fields_without_renaming(
    ctx: &TypeContext,
    env: &Env,
    type_pairs: &mut EqtypeState,
    left: &RowField,
    right: &RowField,
) -> TypeResult<()> {
    let left = btype::row_field_repr(ctx, left);
    let right = btype::row_field_repr(ctx, right);
    match (&left, &right) {
        (RowField::Rpresent(None), RowField::Rpresent(None))
        | (RowField::Rabsent, RowField::Rabsent) => Ok(()),
        (RowField::Rpresent(Some(left_ty)), RowField::Rpresent(Some(right_ty))) => {
            equal_type_exprs_without_renaming_rec(ctx, env, type_pairs, *left_ty, *right_ty)
        }
        (
            RowField::Reither {
                constant: left_constant,
                types: left_types,
                ..
            },
            RowField::Reither {
                constant: right_constant,
                types: right_types,
                ..
            },
        ) if left_constant == right_constant && left_types.is_empty() && right_types.is_empty() => {
            Ok(())
        }
        (
            RowField::Reither {
                constant: left_constant,
                types: left_types,
                ..
            },
            RowField::Reither {
                constant: right_constant,
                types: right_types,
                ..
            },
        ) if left_constant == right_constant
            && !left_types.is_empty()
            && !right_types.is_empty() =>
        {
            equal_type_exprs_without_renaming_rec(
                ctx,
                env,
                type_pairs,
                left_types[0],
                right_types[0],
            )?;
            if left_types.len() == right_types.len() {
                equal_type_expr_lists_without_renaming(
                    ctx,
                    env,
                    type_pairs,
                    crate::types::type_expr::PoolSlice::from(&left_types[1..]),
                    crate::types::type_expr::PoolSlice::from(&right_types[1..]),
                )
            } else {
                for right_ty in right_types.iter().skip(1) {
                    equal_type_exprs_without_renaming_rec(
                        ctx,
                        env,
                        type_pairs,
                        left_types[0],
                        *right_ty,
                    )?;
                }
                for left_ty in left_types.iter().skip(1) {
                    equal_type_exprs_without_renaming_rec(
                        ctx,
                        env,
                        type_pairs,
                        *left_ty,
                        right_types[0],
                    )?;
                }
                Ok(())
            }
        }
        _ => Err(TypeError::Unify(vec![])),
    }
}

fn equal_object_fields_without_renaming(
    ctx: &TypeContext,
    env: &Env,
    type_pairs: &mut EqtypeState,
    left: TypeExprRef,
    right: TypeExprRef,
) -> TypeResult<()> {
    let (left_fields, left_rest) = flatten_fields(ctx, left);
    let (right_fields, right_rest) = flatten_fields(ctx, right);
    let same_row = left_rest == right_rest
        || type_pairs.pairs.contains(&(left_rest, right_rest))
        || (type_pairs.rename && type_pairs.subst.contains(&(left_rest, right_rest)));
    // The same row is taken as equal with its fields (ctype.ml:3278-3284).
    if same_row {
        return Ok(());
    }
    // ctype.ml:3287-3288.
    let right_rest_expanded = ctx.repr(expand_head_rigid(ctx, env, right_rest));
    if let TypeDesc::Tobject { fields, .. } = &*ctx.get_desc(right_rest_expanded) {
        return equal_object_fields_without_renaming(ctx, env, type_pairs, left, *fields);
    }

    let (pairs, missing_left, missing_right) = associate_fields(left_fields, right_fields);
    equal_type_exprs_without_renaming_rec(ctx, env, type_pairs, left_rest, right_rest)?;
    if !missing_left.is_empty() || !missing_right.is_empty() {
        return Err(TypeError::Unify(vec![]));
    }
    for (f1, f2) in pairs {
        // ctype.ml eqtype_fields: the field capabilities must agree.
        if ctx.mutability_repr(f1.mutability) != ctx.mutability_repr(f2.mutability) {
            return Err(TypeError::Unify(vec![]));
        }
        equal_type_exprs_without_renaming_rec(ctx, env, type_pairs, f1.typ, f2.typ)?;
    }
    Ok(())
}

/// OCaml `compute_variance_rec` (compiler/ml/typedecl.ml:1076-1124): add
/// `vari` to the variance of `ty` in `visited` and propagate it below. A node
/// is entered again only when its variance grows, and a [`Variance`] has
/// seven flags, so the walk ends without a depth bound, after at most seven
/// visits of each node reachable from `ty`.
fn compute_variance_rec(
    ctx: &TypeContext,
    env: &Env,
    visited: &mut HashMap<TypeExprRef, Variance>,
    vari: Variance,
    ty: TypeExprRef,
) {
    let ty = ctx.repr(ty);
    let current = visited.get(&ty).copied().unwrap_or(Variance::NULL);
    if vari.subset(&current) {
        return; // already fully computed
    }

    let vari = vari.union(&current);
    visited.insert(ty, vari);

    let desc = ctx.get_desc(ty);
    match &*desc {
        TypeDesc::Tarrow { args, ret } => {
            let v = vari.conjugate();
            let v1 = if v.mem(VarianceFlag::MayPos) || v.mem(VarianceFlag::MayNeg) {
                v.set(VarianceFlag::MayWeak, true)
            } else {
                v
            };
            let args = *args;
            let ret = *ret;
            for arg in ctx.type_args(args) {
                compute_variance_rec(ctx, env, visited, v1, arg.typ);
            }
            compute_variance_rec(ctx, env, visited, vari, ret);
        }
        TypeDesc::Ttuple(tl) => {
            let tl = *tl;
            for t in ctx.type_list(tl).iter() {
                compute_variance_rec(ctx, env, visited, vari, t);
            }
        }
        TypeDesc::Tconstr { path, args, .. } => {
            if !args.is_empty() {
                let path = *path;
                let args = *args;
                // OCaml compiler/ml/typedecl.ml:1064-1066 asks
                // `Env.find_type` for constructor variance, which goes through
                // compiler/ml/env.ml:800-813 path lookup and can force the
                // same lazy persistent signature components that later stamps
                // depend on. Use Rust's path-aware helper instead of the
                // name fallback-only env lookup.
                let Some(variances) =
                    lookup_type_decl_for_path(ctx, env, &path).map(|d| d.type_variance.clone())
                else {
                    // typedecl.ml:1125: a type not found propagates `may_inv`
                    // to each argument.
                    for arg in ctx.type_list(args).iter() {
                        compute_variance_rec(ctx, env, visited, Variance::MAY_INV, arg);
                    }
                    return;
                };
                for (i, arg) in ctx.type_list(args).iter().enumerate() {
                    let var = variances.get(i).copied().unwrap_or(Variance::MAY_INV);
                    let cv = |f: VarianceFlag| var.mem(f);
                    let cvari = |f: VarianceFlag| vari.mem(f);
                    let strict = (cvari(VarianceFlag::Inv) && cv(VarianceFlag::Inj))
                        || ((cvari(VarianceFlag::Pos) || cvari(VarianceFlag::Neg))
                            && cv(VarianceFlag::Inv));
                    if strict {
                        compute_variance_rec(ctx, env, visited, Variance::FULL, arg);
                    } else {
                        let p1 = var.inter(&vari);
                        let n1 = var.inter(&vari.conjugate());
                        let cov = Variance::covariant();
                        let neg_cov = cov.conjugate();
                        let v1 = cov
                            .inter(&p1.union(&p1.conjugate()))
                            .union(&neg_cov.inter(&n1.union(&n1.conjugate())));
                        let weak = (cvari(VarianceFlag::MayWeak)
                            && (cv(VarianceFlag::MayPos) || cv(VarianceFlag::MayNeg)))
                            || ((cvari(VarianceFlag::MayPos) || cvari(VarianceFlag::MayNeg))
                                && cv(VarianceFlag::MayWeak));
                        let v2 = v1.set(VarianceFlag::MayWeak, weak);
                        compute_variance_rec(ctx, env, visited, v2, arg);
                    }
                }
            }
        }
        TypeDesc::Tpackage { args, .. } => {
            let v = if vari.mem(VarianceFlag::Pos) || vari.mem(VarianceFlag::Neg) {
                Variance::FULL
            } else {
                Variance::MAY_INV
            };
            let args: Vec<TypeExprRef> = ctx.type_list(args).to_vec();
            for t in &args {
                compute_variance_rec(ctx, env, visited, v, *t);
            }
        }
        TypeDesc::Tpoly { body, .. } => {
            let body = *body;
            compute_variance_rec(ctx, env, visited, vari, body);
        }
        TypeDesc::Tobject { fields, .. } => {
            let fields = *fields;
            compute_variance_rec(ctx, env, visited, vari, fields);
        }
        TypeDesc::Tfield {
            mutability,
            typ,
            rest,
            ..
        } => {
            let mutability = *mutability;
            let typ = *typ;
            let rest = *rest;
            // typedecl.ml compute_variance: a settable field can be both read
            // and written, so its payload is an invariant occurrence, like a
            // mutable record label.
            let typ_vari = match ctx.mutability_repr(mutability) {
                MutableFlag::Mutable => Variance::FULL,
                MutableFlag::Immutable => vari,
            };
            compute_variance_rec(ctx, env, visited, typ_vari, typ);
            compute_variance_rec(ctx, env, visited, vari, rest);
        }
        TypeDesc::Tvariant(row) => {
            let row = &ctx.row_desc(row);
            let row_fields = row.row_fields.clone();
            let row_more = row.row_more;
            for (_, field) in &row_fields {
                match field {
                    RowField::Rpresent(Some(ty)) => {
                        compute_variance_rec(ctx, env, visited, vari, *ty);
                    }
                    RowField::Reither { types, .. } => {
                        let upper = Variance::NULL
                            .set(VarianceFlag::MayPos, true)
                            .set(VarianceFlag::MayNeg, true)
                            .set(VarianceFlag::MayWeak, true);
                        let v = vari.inter(&upper);
                        for t in types {
                            compute_variance_rec(ctx, env, visited, v, *t);
                        }
                    }
                    _ => {}
                }
            }
            compute_variance_rec(ctx, env, visited, vari, row_more);
        }
        // Tvar, Tnil, Tlink, Tunivar, Tsubst: no children to recurse into
        _ => {}
    }
}

/// OCaml `wrap_trace_gadt_instances env f x` (compiler/ml/ctype.ml:188-192):
/// run `f` with GADT instance tracing turned on when `env` has local
/// constraints, and turn it off afterwards only if this call turned it on.
/// While tracing, an expansion of an equation adds the type and its
/// expansion to the equation's instance set (ctype.ml:1215-1227). Cost: one
/// local-constraint test and one branch, beside `f`; turning tracing on also
/// forgets the memorized expansions, as OCaml's `cleanup_abbrev`.
pub fn wrap_trace_gadt_instances<T>(ctx: &TypeContext, env: &Env, f: impl FnOnce() -> T) -> T {
    let turned_on = ctx.check_trace_gadt_instances(env.has_local_constraints());
    let result = f();
    ctx.reset_trace_gadt_instances(turned_on);
    result
}

/// OCaml's lower_args: walk an arrow type, expanding each component with
/// expand_head. This triggers type alias expansion for function argument/return
/// types, matching OCaml's behavior during Pexp_apply processing.
pub fn lower_args(ctx: &TypeContext, env: &Env, ty: TypeExprRef) {
    let mut seen: smallvec::SmallVec<[TypeExprRef; 8]> = smallvec::SmallVec::new();
    let mut current = ty;
    loop {
        let expanded = expand_head(ctx, env, current);
        if seen.contains(&expanded) {
            return;
        }
        let arrow = {
            let desc = ctx.get_desc(expanded);
            if let TypeDesc::Tarrow { args, ret } = &*desc {
                Some((
                    ctx.type_args(args)
                        .iter()
                        .map(|arg| arg.typ)
                        .collect::<smallvec::SmallVec<[TypeExprRef; 8]>>(),
                    *ret,
                ))
            } else {
                None
            }
        };
        let Some((arg_types, ret_ty)) = arrow else {
            return;
        };

        // OCaml compiler/ml/typecore.ml:2341 calls
        // `unify_var env (newvar ()) arg.typ` (ctype.ml:2820-2837). The
        // variable is new, so it cannot occur in the argument type and
        // nothing else refers to it: all the call leaves behind is the
        // argument type lowered to the variable's level, the current one.
        let level = ctx.current_level();
        for arg_ty in arg_types {
            if update_level_checked(ctx, env, level, arg_ty).is_err() {
                unreachable!("lower_args failed to lower an argument type")
            }
        }

        seen.push(expanded);
        current = ret_ty;
    }
}

// ============================================================================
// Instantiation
// ============================================================================

/// Create an instance of a type by copying it.
///
/// This replaces all generic type variables with fresh ones,
/// creating a new instance of a polymorphic type.
pub fn instance(ctx: &TypeContext, ty: TypeExprRef) -> TypeExprRef {
    if ctx.counts_this_call() {
        return counted_instance(ctx, [ty], || instance(ctx, ty));
    }
    let ty = ctx.repr(ty);
    // OCaml compiler/ml/ctype.ml:762: a non-generic root needs no copy session.
    // Partial copies must still use instance_partial's forgetting rules.
    if ctx.get_level(ty) != GENERIC_LEVEL {
        return ty;
    }
    let mut cache = CopyCache::new(ctx);
    copy_type_cached(ctx, ty, &mut cache)
}

/// OCaml `instance env sch` (compiler/ml/ctype.ml:879-887): [`instance`],
/// and, once a type has joined an instance set in this unit and `env` has an
/// instance scope, `instance_with_gadt_instances`.
/// The test is one load and one branch while no type has joined a set.
pub fn instance_in(ctx: &TypeContext, env: &Env, ty: TypeExprRef) -> TypeExprRef {
    if has_gadt_instance_scope(ctx, env) {
        instance_with_gadt_instances(ctx, env, ty)
    } else {
        instance(ctx, ty)
    }
}

/// OCaml `instance_list env schl` (compiler/ml/ctype.ml:891-894): as
/// [`instance_in`], sharing one copy session. Cost: [`instance_list`]'s
/// after one load and one branch while no type has joined an instance set;
/// otherwise that of `instance_list_with_gadt_instances`.
pub fn instance_list_in(ctx: &TypeContext, env: &Env, types: &[TypeExprRef]) -> Vec<TypeExprRef> {
    if has_gadt_instance_scope(ctx, env) {
        instance_list_with_gadt_instances(ctx, env, types)
    } else {
        instance_list(ctx, types)
    }
}

/// The guard of the GADT instance tests of copies and level updates: a type
/// has joined an instance set in this unit (until one has, every set is
/// empty and each test answers nothing) and `env`, the environment at hand,
/// has an instance scope. One load and one branch while no type has.
fn has_gadt_instance_scope(ctx: &TypeContext, env: &Env) -> bool {
    ctx.has_gadt_instances() && !env.gadt_instance_scope().is_none()
}

/// The guard of the traced expansion: instances are traced (the test of
/// `expand_abbrev_gen`, ctype.ml:1215-1227, may add the first member of a
/// set) or a type has joined a set, and `env` has an instance scope. One
/// load and one branch while neither holds.
fn expands_gadt_instances(ctx: &TypeContext, env: &Env) -> bool {
    ctx.expands_gadt_instances() && !env.gadt_instance_scope().is_none()
}

/// [`instance`] in an environment with an instance scope: `copy ?env`
/// (compiler/ml/ctype.ml:770-774) adds the copy of each instance to its
/// set when `env` has local constraints. Cost: the copy, then per copied
/// node one [`TypeContext::gadt_instance_level`]. Not inlined, so that
/// `instance_in` keeps trunk's inlined `instance`.
#[inline(never)]
fn instance_with_gadt_instances(ctx: &TypeContext, env: &Env, ty: TypeExprRef) -> TypeExprRef {
    if ctx.counts_this_call() {
        return counted_instance(ctx, [ty], || instance_with_gadt_instances(ctx, env, ty));
    }
    let ty = ctx.repr(ty);
    if ctx.get_level(ty) != GENERIC_LEVEL {
        return ty;
    }
    let mut cache = CopyCache::new(ctx);
    let copy = copy_type_cached(ctx, ty, &mut cache);
    add_copied_gadt_instances(ctx, env, &cache);
    copy
}

/// [`instance_list`] in an environment with an instance scope, as
/// [`instance_with_gadt_instances`]. Cost: the copy of every type in one
/// session, then per copied node one [`TypeContext::gadt_instance_level`]
/// under local constraints. Not inlined, so that `instance_list_in` keeps
/// trunk's inlined `instance_list` (measured with the first attempt of the
/// second turn on the pull request).
#[inline(never)]
fn instance_list_with_gadt_instances(
    ctx: &TypeContext,
    env: &Env,
    types: &[TypeExprRef],
) -> Vec<TypeExprRef> {
    if ctx.counts_this_call() {
        return counted_instance(ctx, types.iter().copied(), || {
            instance_list_with_gadt_instances(ctx, env, types)
        });
    }
    let mut cache = CopyCache::new(ctx);
    let copies = types
        .iter()
        .map(|&ty| copy_type_cached(ctx, ty, &mut cache))
        .collect();
    add_copied_gadt_instances(ctx, env, &cache);
    copies
}

/// `copy ?env` (compiler/ml/ctype.ml:770-774) for a finished copy session in
/// `env`: under local constraints (OCaml's `gadt_env`, ctype.ml:877), the
/// copy of each node in an instance set joins that set. The originals are
/// not changed by the copy, so testing them afterwards is testing them when
/// they were copied. Cost: per copied node, one
/// [`TypeContext::gadt_instance_level`].
fn add_copied_gadt_instances(ctx: &TypeContext, env: &Env, cache: &CopyCache<'_>) {
    if !env.has_local_constraints() {
        return;
    }
    let scope = env.gadt_instance_scope();
    cache.nodes.for_each(|original, &copy| {
        if let Some(level) = ctx.gadt_instance_level(scope, ctx.repr(original)) {
            ctx.add_gadt_instances(scope, level, &[copy]);
        }
    });
}

/// For the compiler counters (see `TypeContext::counts_this_call`): count
/// the instantiation of `roots` that `again`, the caller called again,
/// runs.
#[cold]
#[inline(never)]
fn counted_instance<R>(
    ctx: &TypeContext,
    roots: impl IntoIterator<Item = TypeExprRef>,
    again: impl FnOnce() -> R,
) -> R {
    crate::perf_counters::census_instance(ctx, roots);
    ctx.counted_copy(crate::perf_counters::CopyCause::Instance, again)
}

/// Create an instance using OCaml `Ctype.instance ~partial`.
///
/// With `keep = false`, non-generic subtrees without free universal variables
/// are forgotten as fresh variables at the current level instead of being
/// copied structurally. This is used by polymorphic variant pattern typing.
///
/// `copy` also makes the copy of a member of a GADT instance set a member
/// (ctype.ml:770-774). Not here: every caller passes a type `correct_levels`
/// has just copied (typecore.ml:4056, 4803), whose new nodes are in no set.
///
/// Cost: one walk of `ty` for the nodes that hold a universal variable, and
/// one step per copied node.
pub fn instance_partial(ctx: &TypeContext, ty: TypeExprRef, keep: bool) -> TypeExprRef {
    if ctx.counts_this_call() {
        return counted_instance(ctx, [ty], || instance_partial(ctx, ty, keep));
    }
    let mut cache = CopyCache::new_partial(ctx, ty, keep);
    copy_type_cached(ctx, ty, &mut cache)
}

/// Like instance_for_expansion, but also caches the result in simple_expansion_cache
/// Instantiate a list of types, sharing variable substitutions across all of them.
/// Matches OCaml's Ctype.instance_list.
pub fn instance_list(ctx: &TypeContext, types: &[TypeExprRef]) -> Vec<TypeExprRef> {
    if ctx.counts_this_call() {
        return counted_instance(ctx, types.iter().copied(), || instance_list(ctx, types));
    }
    let mut cache = CopyCache::new(ctx);
    types
        .iter()
        .map(|&ty| copy_type_cached(ctx, ty, &mut cache))
        .collect()
}

/// Instantiate a parameterized type, creating fresh copies of both the parameters
/// and the body while sharing the same copy cache. This matches OCaml's
/// `instance_parameterized_type` which ensures the copied params and body are
/// completely independent of the originals, preventing issues where prior
/// unification linkings corrupt the manifest.
///
/// Returns (fresh_params, fresh_body).
pub fn instance_parameterized_type(
    ctx: &TypeContext,
    params: &[TypeExprRef],
    body: TypeExprRef,
) -> (Vec<TypeExprRef>, TypeExprRef) {
    if ctx.counts_this_call() {
        return counted_instance(ctx, params.iter().copied().chain([body]), || {
            instance_parameterized_type(ctx, params, body)
        });
    }
    let mut cache = CopyCache::new(ctx);
    let fresh_params: Vec<TypeExprRef> = params
        .iter()
        .map(|&p| copy_type_cached(ctx, p, &mut cache))
        .collect();
    let fresh_body = copy_type_cached(ctx, body, &mut cache);
    (fresh_params, fresh_body)
}

/// [`instance_parameterized_type`] with `~keep_names:true`: a variable of the
/// copy has the name of the one it copies (ctype.ml:744, btype.ml:509-511). One
/// step more a copied node.
pub(crate) fn instance_parameterized_type_keep_names(
    ctx: &TypeContext,
    params: &[TypeExprRef],
    body: TypeExprRef,
) -> (Vec<TypeExprRef>, TypeExprRef) {
    let mut cache = CopyCache::new(ctx);
    let fresh_params = params
        .iter()
        .map(|&param| copy_type_cached(ctx, param, &mut cache))
        .collect();
    let fresh_body = copy_type_cached(ctx, body, &mut cache);
    cache.nodes.for_each(|ty, &copy| {
        let name = match *ctx.borrow_desc(ty) {
            TypeDesc::Tvar(name) => name,
            _ => None,
        };
        if name.is_some() && matches!(*ctx.borrow_desc(copy), TypeDesc::Tvar(None)) {
            ctx.set_desc(copy, TypeDesc::Tvar(name));
        }
    });
    (fresh_params, fresh_body)
}

fn diff_bound_list(bound: &[TypeExprRef], bound_t: &[TypeExprRef]) -> Vec<TypeExprRef> {
    if bound == bound_t {
        return vec![];
    }

    if bound.len() >= bound_t.len() {
        let split = bound.len() - bound_t.len();
        if bound[split..] == *bound_t {
            return bound[..split].to_vec();
        }
    }

    debug_assert!(
        false,
        "invalid bound-list relation in instance_poly copy_sep"
    );
    vec![]
}

fn bound_conflicts(
    ctx: &TypeContext,
    free_univars: &HashSet<TypeExprRef>,
    bound: &[TypeExprRef],
) -> bool {
    bound.iter().any(|ty| free_univars.contains(&ctx.repr(*ty)))
}

fn build_inverse_type_graph(
    ctx: &TypeContext,
    parent: Option<TypeExprRef>,
    ty: TypeExprRef,
    inverted: &mut HashMap<TypeExprRef, Vec<TypeExprRef>>,
) {
    let ty = ctx.repr(ty);

    if let Some(parents) = inverted.get_mut(&ty) {
        if let Some(parent) = parent {
            parents.push(parent);
        }
        return;
    }

    let mut parents = Vec::new();
    if let Some(parent) = parent {
        parents.push(parent);
    }
    inverted.insert(ty, parents);

    let mut children = Vec::new();
    iter_type_expr(ctx, ty, |child| children.push(child));
    for child in children {
        build_inverse_type_graph(ctx, Some(ty), child, inverted);
    }
}

fn add_univar_to_parents(
    ctx: &TypeContext,
    univar: TypeExprRef,
    node: TypeExprRef,
    inverted: &HashMap<TypeExprRef, Vec<TypeExprRef>>,
    node_univars: &mut HashMap<TypeExprRef, HashSet<TypeExprRef>>,
) {
    let node = ctx.repr(node);
    let univar = ctx.repr(univar);

    let desc = ctx.get_desc(node);
    let is_locally_bound = match &*desc {
        TypeDesc::Tpoly { vars, .. } => ctx
            .type_list(vars)
            .iter()
            .any(|var| ctx.repr(var) == univar),
        _ => false,
    };

    if is_locally_bound {
        return;
    }

    let inserted = node_univars.entry(node).or_default().insert(univar);
    if !inserted {
        return;
    }

    if let Some(parents) = inverted.get(&node) {
        for parent in parents {
            add_univar_to_parents(ctx, univar, *parent, inverted, node_univars);
        }
    }
}

fn compute_univars_per_node(
    ctx: &TypeContext,
    ty: TypeExprRef,
) -> HashMap<TypeExprRef, HashSet<TypeExprRef>> {
    let mut inverted: HashMap<TypeExprRef, Vec<TypeExprRef>> = HashMap::new();
    build_inverse_type_graph(ctx, None, ty, &mut inverted);

    let mut node_univars: HashMap<TypeExprRef, HashSet<TypeExprRef>> = HashMap::new();
    let nodes: Vec<TypeExprRef> = inverted.keys().copied().collect();
    for node in nodes {
        let node = ctx.repr(node);
        let desc = ctx.get_desc(node);
        let is_univar = matches!(&*desc, TypeDesc::Tunivar(..));
        if is_univar {
            add_univar_to_parents(ctx, node, node, &inverted, &mut node_univars);
        }
    }
    node_univars
}

#[derive(Clone)]
struct CopySepVisitedEntry {
    ty: TypeExprRef,
    copied: TypeExprRef,
    bound: Vec<TypeExprRef>,
}

/// Copy a row's fields and name with `copy` (`copy_sep` on each type),
/// terminating the copy at `more`.
fn copy_sep_row(
    ctx: &TypeContext,
    row: &RowDesc,
    fixed: bool,
    keep: bool,
    more: TypeExprRef,
    copy: &mut dyn FnMut(TypeExprRef) -> TypeExprRef,
) -> RowDesc {
    RowDesc {
        row_fields: row
            .row_fields
            .iter()
            .map(|(label, field)| {
                let field = super::btype::row_field_repr(ctx, field);
                let copied = match field {
                    RowField::Rpresent(Some(ty)) => RowField::Rpresent(Some(copy(ty))),
                    RowField::Reither {
                        constant,
                        types,
                        matched,
                        link,
                    } => RowField::Reither {
                        constant,
                        types: types.iter().map(|t| copy(*t)).collect(),
                        matched: if row.row_fixed { fixed } else { matched },
                        link: if keep {
                            link
                        } else {
                            ctx.alloc_row_field(None)
                        },
                    },
                    _ => field,
                };
                (label.clone(), copied)
            })
            .collect(),
        row_more: more,
        row_closed: row.row_closed,
        row_fixed: row.row_fixed && fixed,
        row_name: row
            .row_name
            .as_ref()
            .map(|(path, types)| (*path, types.iter().map(|t| copy(*t)).collect())),
    }
}

fn copy_sep_inner(
    ctx: &TypeContext,
    ty: TypeExprRef,
    fixed: bool,
    free_univars: &HashMap<TypeExprRef, HashSet<TypeExprRef>>,
    bound: &[TypeExprRef],
    visited: &[CopySepVisitedEntry],
    delayed_copy: &mut Vec<(TypeExprRef, TypeExprRef)>,
) -> TypeExprRef {
    let ty = ctx.repr(ty);
    let desc = ctx.get_desc(ty).into_desc();

    if let TypeDesc::Tsubst(target) = desc {
        return copy_sep_inner(
            ctx,
            target,
            fixed,
            free_univars,
            bound,
            visited,
            delayed_copy,
        );
    }

    let node_univars = free_univars.get(&ty).cloned().unwrap_or_default();
    if node_univars.is_empty() {
        if ctx.get_level(ty) != GENERIC_LEVEL {
            return ty;
        }
        let fresh = ctx.new_var(None);
        delayed_copy.push((fresh, ty));
        return fresh;
    }

    let ty_is_tunivar = matches!(desc, TypeDesc::Tunivar(..));
    for entry in visited {
        if entry.ty == ty {
            let dl = if ty_is_tunivar {
                vec![]
            } else {
                diff_bound_list(bound, &entry.bound)
            };
            if dl.is_empty() || !bound_conflicts(ctx, &node_univars, &dl) {
                return entry.copied;
            }
        }
    }

    let fresh = ctx.new_var(None);
    let mut visited_for_children = visited.to_vec();
    if matches!(
        desc,
        TypeDesc::Tarrow { .. }
            | TypeDesc::Ttuple(_)
            | TypeDesc::Tvariant(_)
            | TypeDesc::Tconstr { .. }
            | TypeDesc::Tobject { .. }
            | TypeDesc::Tpackage { .. }
    ) {
        visited_for_children.insert(
            0,
            CopySepVisitedEntry {
                ty,
                copied: fresh,
                bound: bound.to_vec(),
            },
        );
    }

    let copied_desc = match desc {
        // btype.ml:510: the static `Tvar None`.
        TypeDesc::Tvar(..) => TypeDesc::Tvar(None),
        // btype.ml:511-512: the result before the parameters (see the
        // `Arrow` arm of `copy_type_cached`); the order of `delayed_copy`
        // follows it.
        TypeDesc::Tarrow { args, ret } => {
            let ret = copy_sep_inner(
                ctx,
                ret,
                fixed,
                free_univars,
                bound,
                &visited_for_children,
                delayed_copy,
            );
            let args = ctx.new_type_args_from(ctx.type_args(args).into_iter().map(|mut arg| {
                arg.typ = copy_sep_inner(
                    ctx,
                    arg.typ,
                    fixed,
                    free_univars,
                    bound,
                    &visited_for_children,
                    delayed_copy,
                );
                arg
            }));
            TypeDesc::Tarrow { args, ret }
        }
        TypeDesc::Ttuple(types) => {
            TypeDesc::Ttuple(ctx.new_type_list_from(ctx.type_list(types).iter().map(|t| {
                copy_sep_inner(
                    ctx,
                    t,
                    fixed,
                    free_univars,
                    bound,
                    &visited_for_children,
                    delayed_copy,
                )
            })))
        }
        TypeDesc::Tconstr { path, args, .. } => TypeDesc::Tconstr {
            path,
            args: ctx.new_type_list_from(ctx.type_list(args).iter().map(|t| {
                copy_sep_inner(
                    ctx,
                    t,
                    fixed,
                    free_univars,
                    bound,
                    &visited_for_children,
                    delayed_copy,
                )
            })),
            abbrev: ctx.alloc_abbrev_nil(),
        },
        TypeDesc::Tobject { fields } => TypeDesc::Tobject {
            fields: copy_sep_inner(
                ctx,
                fields,
                fixed,
                free_univars,
                bound,
                &visited_for_children,
                delayed_copy,
            ),
        },
        TypeDesc::Tfield {
            name,
            mutability,
            typ,
            rest,
        } => {
            // btype.ml copy_type_desc: classify the row before copying either
            // child.
            let mutability = ctx.copy_field_mutability(mutability, rest, false, &|_| None);
            // btype.ml:532: the rest before the type.
            let rest = copy_sep_inner(
                ctx,
                rest,
                fixed,
                free_univars,
                bound,
                &visited_for_children,
                delayed_copy,
            );
            let typ = copy_sep_inner(
                ctx,
                typ,
                fixed,
                free_univars,
                bound,
                &visited_for_children,
                delayed_copy,
            );
            TypeDesc::Tfield {
                name,
                mutability,
                typ,
                rest,
            }
        }
        TypeDesc::Tnil => TypeDesc::Tnil,
        TypeDesc::Tlink(target) | TypeDesc::Tsubst(target) => {
            return copy_sep_inner(
                ctx,
                target,
                fixed,
                free_univars,
                bound,
                &visited_for_children,
                delayed_copy,
            );
        }
        TypeDesc::Tunivar(name) => TypeDesc::Tunivar(name),
        TypeDesc::Tvariant(row0) => {
            let row_desc = ctx.row_desc(row0);
            let row = row_repr_ref(ctx, &row_desc);
            let row = row.as_ref();
            let more = ctx.repr(row.row_more);
            let keep = super::btype::is_tvar(ctx, more) && ctx.get_level(more) != GENERIC_LEVEL;
            let more_copy = copy_sep_inner(
                ctx,
                more,
                fixed,
                free_univars,
                bound,
                &visited_for_children,
                delayed_copy,
            );
            let fixed_prime = fixed && super::btype::is_tvar(ctx, ctx.repr(more_copy));
            TypeDesc::Tvariant(ctx.new_row_desc(copy_sep_row(
                ctx,
                row,
                fixed_prime,
                keep,
                more_copy,
                &mut |ty| {
                    copy_sep_inner(
                        ctx,
                        ty,
                        fixed_prime,
                        free_univars,
                        bound,
                        &visited_for_children,
                        delayed_copy,
                    )
                },
            )))
        }
        TypeDesc::Tpoly { body, vars } => {
            if !vars.is_empty() {
                ctx.note_bound_universal();
            }
            let vars: Vec<_> = ctx
                .type_list(vars)
                .into_iter()
                .map(|v| ctx.repr(v))
                .collect();
            let fresh_vars: Vec<_> = vars
                .iter()
                .map(|v| {
                    // ctype.ml:1047 `newty t.desc` shares the descriptor.
                    let copied = ctx.get_desc(*v).into_desc();
                    ctx.new_type(copied)
                })
                .collect();

            let mut bound_prime = vars.clone();
            bound_prime.extend_from_slice(bound);

            let mut visited_poly: Vec<_> = vars
                .iter()
                .zip(fresh_vars.iter())
                .map(|(src, copied)| CopySepVisitedEntry {
                    ty: *src,
                    copied: *copied,
                    bound: bound_prime.clone(),
                })
                .collect();
            visited_poly.extend(visited_for_children);

            TypeDesc::Tpoly {
                body: copy_sep_inner(
                    ctx,
                    body,
                    fixed,
                    free_univars,
                    &bound_prime,
                    &visited_poly,
                    delayed_copy,
                ),
                vars: ctx.new_type_list(&fresh_vars),
            }
        }
        TypeDesc::Tpackage { path, lids, args } => TypeDesc::Tpackage {
            path,
            lids,
            args: ctx.new_type_list_from(ctx.type_list(args).iter().map(|t| {
                copy_sep_inner(
                    ctx,
                    t,
                    fixed,
                    free_univars,
                    bound,
                    &visited_for_children,
                    delayed_copy,
                )
            })),
        },
    };

    ctx.set_desc(fresh, copied_desc);
    fresh
}

/// Instantiate a polymorphic type with free universal variables.
/// Matches OCaml's `instance_poly` / `copy_sep` behavior.
pub fn instance_poly(
    ctx: &TypeContext,
    keep_names: bool,
    fixed: bool,
    univars: crate::types::type_expr::TypeSlice<'_>,
    sch: TypeExprRef,
) -> (Vec<TypeExprRef>, TypeExprRef) {
    if ctx.counts_this_call() {
        return counted_instance(ctx, univars.iter().chain([sch]), || {
            instance_poly(ctx, keep_names, fixed, univars, sch)
        });
    }
    let univars = univars.to_smallvec::<4>();
    let mut cache = CopyCache::new(ctx);
    instance_poly_in_session(ctx, keep_names, fixed, &univars, sch, &mut cache)
}

/// `instance_poly` inside the copy operation `cache` belongs to: the parts of
/// `sch` free of universal variables are copied through `cache`, so a node
/// that an earlier copy of the same operation reached maps to the same copy
/// (OCaml's delayed `copy ty` sees the `Tsubst` marks of the enclosing
/// session, compiler/ml/ctype.ml:1037-1041 and 1097-1105). One call costs one
/// visit per node of `sch` plus the copy of its univar-free parts.
fn instance_poly_in_session(
    ctx: &TypeContext,
    keep_names: bool,
    fixed: bool,
    univars: &[TypeExprRef],
    sch: TypeExprRef,
    cache: &mut CopyCache<'_>,
) -> (Vec<TypeExprRef>, TypeExprRef) {
    let univars: Vec<_> = univars.iter().map(|u| ctx.repr(*u)).collect();
    let vars: Vec<TypeExprRef> = univars
        .iter()
        .map(|u| {
            let desc = ctx.get_desc(*u);
            match &*desc {
                TypeDesc::Tunivar(name) => {
                    if keep_names {
                        ctx.new_type(TypeDesc::Tvar(*name))
                    } else {
                        ctx.new_var(None)
                    }
                }
                _ => {
                    debug_assert!(false, "instance_poly expects Tunivar inputs");
                    ctx.new_var(None)
                }
            }
        })
        .collect();

    let free_univars = compute_univars_per_node(ctx, sch);
    let mut delayed_copy = Vec::new();
    let visited_pairs: Vec<_> = univars
        .iter()
        .zip(vars.iter())
        .map(|(u, v)| CopySepVisitedEntry {
            ty: *u,
            copied: *v,
            bound: vec![],
        })
        .collect();

    let instantiated = copy_sep_inner(
        ctx,
        sch,
        fixed,
        &free_univars,
        &[],
        &visited_pairs,
        &mut delayed_copy,
    );

    // OCaml pushes delayed copies onto a list head (`::`) and forces them in
    // list order, so materialization runs in reverse discovery order under one
    // shared copy window.
    for (stub, source) in delayed_copy.into_iter().rev() {
        let copied = copy_type_cached(ctx, source, cache);
        ctx.set_desc(stub, TypeDesc::Tlink(copied));
    }

    (vars, instantiated)
}

/// Instantiate a constructor description, creating fresh type variables for its
/// result type and argument types while sharing the same variable substitutions.
/// Matches OCaml's Ctype.instance_constructor.
pub fn instance_constructor(
    ctx: &TypeContext,
    cstr: &super::ConstructorDescription,
) -> (Vec<TypeExprRef>, TypeExprRef) {
    if ctx.counts_this_call() {
        let roots = cstr.cstr_args.iter().copied().chain([cstr.cstr_res]);
        return counted_instance(ctx, roots, || instance_constructor(ctx, cstr));
    }
    let mut cache = CopyCache::new(ctx);
    let ty_res = copy_type_cached(ctx, cstr.cstr_res, &mut cache);
    let ty_args: Vec<TypeExprRef> = cstr
        .cstr_args
        .iter()
        .map(|&arg| copy_type_cached(ctx, arg, &mut cache))
        .collect();
    (ty_args, ty_res)
}

/// Instantiate a constructor description in a pattern context, processing GADT
/// existential type variables. For each existential `'a`, creates an abstract
/// type `$a` (numbered when the name is taken) and links the copied
/// existential to it.
/// Matches OCaml's Ctype.instance_constructor ~in_pattern:(env, newtype_lev).
pub fn instance_constructor_in_pattern(
    ctx: &TypeContext,
    env: &mut super::env::Env,
    newtype_lev: i32,
    cstr: &super::ConstructorDescription,
) -> (Vec<TypeExprRef>, TypeExprRef) {
    if ctx.counts_this_call() {
        let roots = cstr.cstr_args.iter().copied().chain([cstr.cstr_res]);
        return counted_instance(ctx, roots, || {
            instance_constructor_in_pattern(ctx, env, newtype_lev, cstr)
        });
    }
    let mut cache = CopyCache::new(ctx);

    // Process existential type variables before copying cstr_res/cstr_args.
    // This ensures the copy cache maps existential Tvars to abstract Tconstr nodes.
    for &existential in &cstr.cstr_existentials {
        let existential_repr = ctx.repr(existential);
        let name = {
            let desc = ctx.get_desc(existential_repr);
            match &*desc {
                // `$a` for the variable `'a`, numbered when the name is
                // taken, so that distinct existentials print differently
                // (ctype.ml:953-958).
                super::type_expr::TypeDesc::Tvar(Some(name)) => format!("${name}"),
                _ => format!("${}", cstr.cstr_name),
            }
        };

        // Create abstract type declaration
        let decl = super::TypeDeclaration {
            type_params: vec![],
            type_arity: 0,
            type_kind: super::TypeKind::TypeAbstract,
            type_private: super::asttypes::PrivateFlag::Public,
            type_manifest: None,
            type_variance: vec![],
            type_newtype_level: Some((newtype_lev, newtype_lev)),
            type_loc: crate::types::DeclLoc::none(),
            type_attributes: vec![],
            type_immediate: false,
            type_representation: super::decl::TypeRepresentation::Boxed,
            type_shape: crate::types::ValueShape::Unstated,
            type_inlined_types: vec![],
            type_path: None,
        };

        // OCaml compiler/ml/ctype.ml:1111-1123 creates existential abstract
        // type names with `Ident.create`, so they consume the same stamp
        // stream as typedtree binders.
        let id = ctx.create_ident(ctx.next_reified_abstract_name(&name));
        ctx.record_existential_constructor(id.binding_time(), &cstr.cstr_name);
        let path = super::path::Path::pident(id);
        env.add_local_constraint(path, decl);

        // Create Tconstr pointing to the abstract type
        let to_unify = ctx.new_constr(path, vec![]);

        // Copy the existential (adds it to cache), then link the copy to the Tconstr
        let tv = copy_type_cached(ctx, existential, &mut cache);
        link_type(ctx, tv, to_unify);
    }

    let ty_res = copy_type_cached(ctx, cstr.cstr_res, &mut cache);
    let ty_args: Vec<TypeExprRef> = cstr
        .cstr_args
        .iter()
        .map(|&arg| copy_type_cached(ctx, arg, &mut cache))
        .collect();
    (ty_args, ty_res)
}

/// Remap named type variables in a label type to the declaration's canonical
/// type parameter nodes. This keeps `lbl_arg` and `lbl_res` sharing the same
/// type parameter identities when labels are rebuilt from declarations.
pub fn remap_label_type_to_params(
    ctx: &TypeContext,
    label_ty: TypeExprRef,
    type_params: &[TypeExprRef],
) -> TypeExprRef {
    let label_ty = ctx.repr(label_ty);
    let desc = ctx.get_desc(label_ty);
    match &*desc {
        TypeDesc::Tvar(Some(name)) | TypeDesc::Tunivar(Some(name)) => {
            for &param in type_params {
                let param = ctx.repr(param);
                let param_desc = ctx.get_desc(param);
                match &*param_desc {
                    TypeDesc::Tvar(Some(param_name)) | TypeDesc::Tunivar(Some(param_name))
                        if param_name == name =>
                    {
                        return param;
                    }
                    _ => {}
                }
            }
            label_ty
        }
        TypeDesc::Tpoly { body, vars } => {
            let body = ctx.repr(*body);
            let vars = *vars;

            if ctx.type_list(vars).iter().any(|v| ctx.repr(v) == body) {
                return label_ty;
            }

            let body_desc = ctx.get_desc(body);
            let body_name = match &*body_desc {
                TypeDesc::Tvar(Some(name)) | TypeDesc::Tunivar(Some(name)) => Some(*name),
                _ => None,
            };

            let Some(body_name) = body_name else {
                return label_ty;
            };

            for &param in type_params {
                let param = ctx.repr(param);
                let param_desc = ctx.get_desc(param);
                match &*param_desc {
                    TypeDesc::Tvar(Some(param_name)) | TypeDesc::Tunivar(Some(param_name))
                        if *param_name == body_name =>
                    {
                        if param == body {
                            return label_ty;
                        }
                        let remapped = ctx.new_poly(param, ctx.type_list(vars).to_vec());
                        let level = ctx.get_level(label_ty);
                        if ctx.get_level(remapped) != level {
                            ctx.set_level(remapped, level);
                        }
                        return remapped;
                    }
                    _ => {}
                }
            }

            label_ty
        }
        _ => label_ty,
    }
}

pub(crate) fn subst_type_params(
    ctx: &TypeContext,
    params: &[TypeExprRef],
    args: &[TypeExprRef],
    ty: TypeExprRef,
) -> TypeExprRef {
    subst_type(ctx, params, args, ty)
}

/// Instantiate a label description, creating fresh type variables for its
/// result type (record type) and argument type (field type) while sharing
/// the same variable substitutions between them.
/// Handles Tpoly unwrapping like OCaml's instance_label in ctype.ml.
pub fn instance_label(
    ctx: &TypeContext,
    fixed: bool,
    lbl: &super::LabelDescription,
) -> (Vec<TypeExprRef>, TypeExprRef, TypeExprRef) {
    if ctx.counts_this_call() {
        return counted_instance(ctx, [lbl.lbl_res, lbl.lbl_arg], || {
            instance_label(ctx, fixed, lbl)
        });
    }
    // Match OCaml ctype.ml instance_label:
    //   let ty_res = copy lbl.lbl_res
    //   let vars, ty_arg = match repr lbl.lbl_arg with
    //     | Tpoly (ty, tl) -> instance_poly fixed tl ty
    //     | _ -> [], copy lbl.lbl_arg
    // copy lbl_res / copy lbl_arg must share the same copy window.
    let mut cache = CopyCache::new(ctx);
    let ty_res = copy_type_cached(ctx, lbl.lbl_res, &mut cache);
    let arg_repr = ctx.repr(lbl.lbl_arg);
    let (poly_vars, ty_arg) = {
        let desc = ctx.get_desc(arg_repr);
        match &*desc {
            super::TypeDesc::Tpoly { body, vars } => {
                let body = *body;
                let univars = ctx.type_list(*vars).to_smallvec::<4>();
                // OCaml runs copy(lbl_res) and then instance_poly(lbl_arg) in
                // one copy session (ctype.ml:1097-1105): a type parameter of
                // the record that the field's body mentions is the copy made
                // for `ty_res`, not a fresh variable.
                instance_poly_in_session(ctx, false, fixed, &univars, body, &mut cache)
            }
            _ => {
                let copied = copy_type_cached(ctx, lbl.lbl_arg, &mut cache);
                (vec![], copied)
            }
        }
    };
    (poly_vars, ty_arg, ty_res)
}

/// The type parameters of a record label paired with the arguments of the
/// record type a record expression is checked against, for
/// [`instance_label_arg_at`].
pub(crate) struct LabelParamSubst {
    lbl_res: TypeExprRef,
    record_ty: TypeExprRef,
    params: smallvec::SmallVec<[TypeExprRef; 8]>,
    args: super::type_expr::TypeRefList,
}

impl LabelParamSubst {
    /// Whether this pairs the parameters of `lbl_res` with the arguments of
    /// `record_ty`.
    pub(crate) fn is_for(
        &self,
        ctx: &TypeContext,
        lbl_res: TypeExprRef,
        record_ty: TypeExprRef,
    ) -> bool {
        self.lbl_res == ctx.repr(lbl_res) && self.record_ty == ctx.repr(record_ty)
    }

    fn arg_for(&self, ctx: &TypeContext, param: TypeExprRef) -> Option<TypeExprRef> {
        let index = self.params.iter().position(|p| *p == param)?;
        Some(ctx.type_list_at(self.args, index))
    }
}

/// Pair the type parameters of a record label with the arguments of
/// `record_ty`, when instantiating the label against `record_ty` needs no
/// unification.
///
/// OCaml `type_label_exp` (compiler/ml/typecore.ml:3677-3698) instantiates a
/// label with fresh variables for the record's type parameters and unifies
/// the resulting record type with the expected one:
///
/// ```text
/// let vars, ty_arg, ty_res = instance_label true label in
/// unify env (instance_def ty_res) (instance env ty_expected)
/// ```
///
/// For a record with `n` type parameters that is `n` fresh variables and `n`
/// unifications per field, so a record expression costs `fields * n`. JSX
/// component props are the common large case: `props<'a, 'b, ...>` has one
/// parameter per prop.
///
/// When `record_ty` is already an application of the label's own type
/// constructor, that unification can only link the fresh copy of each
/// parameter to the argument in the same position, and the label's argument
/// type is then its declared type with the arguments substituted. This
/// returns the pairing for that case, and `None` whenever the unification
/// could do anything else:
///
/// - `record_ty` is generic, so `instance` would copy it, or otherwise above
///   the current level, so unification would lower it;
/// - the two types are not applications of the same constructor with the same
///   arity (unification expands abbreviations or fails);
/// - a parameter is not a distinct generic type variable (constrained
///   parameters unify structurally);
/// - an argument has a higher level than `record_ty` (unification lowers it)
///   or may contain a universal variable (binding a variable to it can fail).
pub(crate) fn record_label_param_subst(
    ctx: &TypeContext,
    lbl_res: TypeExprRef,
    record_ty: TypeExprRef,
) -> Option<LabelParamSubst> {
    let lbl_res = ctx.repr(lbl_res);
    let record_ty = ctx.repr(record_ty);
    let record_level = ctx.get_level(record_ty);
    // A `record_ty` above the current level would be lowered by unification.
    if lbl_res == record_ty || record_level > ctx.current_level() {
        return None;
    }
    let (params, args) = match (&*ctx.borrow_desc(lbl_res), &*ctx.borrow_desc(record_ty)) {
        (
            TypeDesc::Tconstr {
                path: lbl_path,
                args: params,
                ..
            },
            TypeDesc::Tconstr { path, args, .. },
        ) if lbl_path.same(path) && params.len() == args.len() => (*params, *args),
        _ => return None,
    };

    let params: smallvec::SmallVec<[TypeExprRef; 8]> =
        ctx.type_list(params).iter().map(|p| ctx.repr(p)).collect();
    for (index, param) in params.iter().enumerate() {
        if ctx.get_level(*param) != GENERIC_LEVEL
            || !matches!(&*ctx.borrow_desc(*param), TypeDesc::Tvar(_))
            || params[..index].contains(param)
        {
            return None;
        }
    }

    let mut budget = 64 + 8 * params.len() as u32;
    for arg in ctx.type_list(args).iter() {
        if ctx.get_level(ctx.repr(arg)) > record_level || !surely_univar_free(ctx, arg, &mut budget)
        {
            return None;
        }
    }

    Some(LabelParamSubst {
        lbl_res,
        record_ty,
        params,
        args,
    })
}

/// The argument type of a label instantiated at the record type `subst` was
/// made for: `lbl_arg` with fresh copies of its generic nodes, as
/// `instance_label` makes, except that each type parameter is replaced by
/// the record type's argument (see [`record_label_param_subst`]).
///
/// `lbl_arg` must not be a `Tpoly`: polymorphic fields go through
/// `instance_label`.
pub(crate) fn instance_label_arg_at(
    ctx: &TypeContext,
    lbl_arg: TypeExprRef,
    subst: &LabelParamSubst,
) -> TypeExprRef {
    if ctx.counts_this_call() {
        return counted_instance(ctx, [lbl_arg], || {
            instance_label_arg_at(ctx, lbl_arg, subst)
        });
    }
    let mut cache = CopyCache::new(ctx);
    cache.param_subst = Some(subst);
    copy_type_cached(ctx, lbl_arg, &mut cache)
}

/// Deep copy a type, creating fresh type variables regardless of level.
/// Used for label instantiation where types may not be at GENERIC_LEVEL
/// but still need fresh copies to avoid sharing across different uses.
/// NOTE: OCaml's `copy` checks `t.level <> generic_level` and returns
/// non-generic types directly. Adding that check here regresses parity
/// because other parts of the system are calibrated for copy-everything.
pub fn copy_type_deep(
    ctx: &TypeContext,
    ty: TypeExprRef,
    cache: &mut HashMap<TypeExprRef, TypeExprRef>,
) -> TypeExprRef {
    let ty = ctx.repr(ty);

    if let Some(&cached) = cache.get(&ty) {
        return cached;
    }

    let desc = ctx.get_desc(ty);
    match &*desc {
        TypeDesc::Tvar(_name) => {
            // OCaml's copy_type creates anonymous type variables (None name)
            // for fresh copies, matching the Tvar None in the sexp output
            let fresh = ctx.new_var(None);
            cache.insert(ty, fresh);
            fresh
        }
        TypeDesc::Tarrow { args, ret } => {
            // Create placeholder first to handle cycles
            let placeholder = ctx.new_var(None);
            cache.insert(ty, placeholder);
            let args = *args;
            let ret = *ret;
            let new_args =
                ctx.new_type_args_from(ctx.type_args(args).into_iter().map(|mut arg| {
                    arg.typ = copy_type_deep(ctx, arg.typ, cache);
                    arg
                }));
            let new_ret = copy_type_deep(ctx, ret, cache);
            let new_ty = ctx.new_type(TypeDesc::Tarrow {
                args: new_args,
                ret: new_ret,
            });
            // Update placeholder to point to the real type
            ctx.set_desc(placeholder, TypeDesc::Tlink(new_ty));
            cache.insert(ty, new_ty);
            new_ty
        }
        TypeDesc::Ttuple(types) => {
            let new_types: Vec<_> = ctx
                .type_list(types)
                .iter()
                .map(|t| copy_type_deep(ctx, t, cache))
                .collect();
            let result = ctx.new_tuple(new_types);
            cache.insert(ty, result);
            result
        }
        TypeDesc::Tconstr { path, args, .. } => {
            let new_args: Vec<_> = ctx
                .type_list(args)
                .iter()
                .map(|t| copy_type_deep(ctx, t, cache))
                .collect();
            let result = ctx.new_constr(*path, new_args);
            cache.insert(ty, result);
            result
        }
        TypeDesc::Tpoly { body, vars } => {
            let new_vars: Vec<_> = ctx
                .type_list(vars)
                .iter()
                .map(|t| copy_type_deep(ctx, t, cache))
                .collect();
            let new_body = copy_type_deep(ctx, *body, cache);
            let result = ctx.new_poly(new_body, new_vars);
            cache.insert(ty, result);
            result
        }
        TypeDesc::Tvariant(row) => {
            let placeholder = ctx.new_var(None);
            cache.insert(ty, placeholder);
            let row_desc = ctx.row_desc(row);
            let row = row_repr_ref(ctx, &row_desc);
            let row = row.as_ref();
            let new_row_more = copy_type_deep(ctx, row.row_more, cache);
            let new_row_fields: Vec<_> = row
                .row_fields
                .iter()
                .map(|(label, field)| {
                    let repr_field = super::btype::row_field_repr(ctx, field);
                    let new_field = match repr_field {
                        crate::types::type_expr::RowField::Rpresent(Some(ty)) => {
                            crate::types::type_expr::RowField::Rpresent(Some(copy_type_deep(
                                ctx, ty, cache,
                            )))
                        }
                        crate::types::type_expr::RowField::Rpresent(None) => {
                            crate::types::type_expr::RowField::Rpresent(None)
                        }
                        crate::types::type_expr::RowField::Reither {
                            constant,
                            types,
                            matched,
                            ..
                        } => crate::types::type_expr::RowField::Reither {
                            constant,
                            types: types
                                .iter()
                                .map(|t| copy_type_deep(ctx, *t, cache))
                                .collect(),
                            matched,
                            link: ctx.alloc_row_field(None),
                        },
                        crate::types::type_expr::RowField::Rabsent => {
                            crate::types::type_expr::RowField::Rabsent
                        }
                    };
                    (label.clone(), new_field)
                })
                .collect();
            let new_row_name = row.row_name.as_ref().map(|(path, args)| {
                let new_args: Vec<_> = args
                    .iter()
                    .map(|t| copy_type_deep(ctx, *t, cache))
                    .collect();
                (*path, new_args)
            });
            let new_row = crate::types::type_expr::RowDesc {
                row_fields: new_row_fields.into(),
                row_more: new_row_more,
                row_closed: row.row_closed,
                row_fixed: row.row_fixed,
                row_name: new_row_name,
            };
            let result = ctx.new_variant(new_row);
            ctx.set_desc(placeholder, TypeDesc::Tlink(result));
            cache.insert(ty, result);
            result
        }
        TypeDesc::Tobject { fields } => {
            let fields = *fields;
            let placeholder = ctx.new_var(None);
            cache.insert(ty, placeholder);
            let new_fields = copy_type_deep(ctx, fields, cache);
            let result = ctx.new_type(TypeDesc::Tobject { fields: new_fields });
            ctx.set_desc(placeholder, TypeDesc::Tlink(result));
            cache.insert(ty, result);
            result
        }
        TypeDesc::Tfield {
            name,
            mutability,
            typ,
            rest,
        } => {
            let (name, mutability, typ, rest) = (*name, *mutability, *typ, *rest);
            let placeholder = ctx.new_var(None);
            cache.insert(ty, placeholder);
            let mutability = {
                let nodes = &*cache;
                ctx.copy_field_mutability(mutability, rest, false, &|t| nodes.get(&t).copied())
            };
            let new_typ = copy_type_deep(ctx, typ, cache);
            let new_rest = copy_type_deep(ctx, rest, cache);
            let result = ctx.new_type(TypeDesc::Tfield {
                name,
                mutability,
                typ: new_typ,
                rest: new_rest,
            });
            ctx.set_desc(placeholder, TypeDesc::Tlink(result));
            cache.insert(ty, result);
            result
        }
        TypeDesc::Tsubst(target) => copy_type_deep(ctx, *target, cache),
        TypeDesc::Tlink(target) => copy_type_deep(ctx, *target, cache),
        TypeDesc::Tnil | TypeDesc::Tunivar(..) => ty, // Return as-is
        TypeDesc::Tpackage { path, lids, args } => {
            let new_args: Vec<_> = ctx
                .type_list(args)
                .iter()
                .map(|t| copy_type_deep(ctx, t, cache))
                .collect();
            let result = ctx.new_type(TypeDesc::Tpackage {
                path: *path,
                lids: *lids,
                args: ctx.new_type_list(&new_args),
            });
            cache.insert(ty, result);
            result
        }
    }
}

/// Cache for copy_type_cached: tracks node identity to preserve sharing.
///
/// A cache is one graph-copy operation and owns a copy session (btype.ml
/// `with_copy_session`), ended when the cache is dropped.
pub(crate) struct CopyCache<'c> {
    ctx: &'c TypeContext,

    /// Node identity cache: maps original TypeExprRef → copied TypeExprRef.
    /// Ensures that if the same node is visited twice, we reuse the copy.
    nodes: super::type_expr::TypeExprRefMap<TypeExprRef>,

    /// Scoped marker table for OCaml Ctype.copy variant recursion handling.
    /// Mirrors `more.desc <- Tsubst(Ttuple [more'; t])` without mutating
    /// shared type descriptors in-place.
    row_more_markers: RowMoreMarkers,

    /// Optional OCaml `Ctype.copy ~partial` mode.
    partial: Option<CopyPartial>,

    /// Type parameters to replace by given types instead of fresh variables
    /// (see [`instance_label_arg_at`]).
    param_subst: Option<&'c LabelParamSubst>,
}

/// The variant rows currently being copied (at most a few at once), with
/// their `Tsubst` markers. A small vector: creating a `CopyCache` for every
/// `instance` must not build a hash table.
#[derive(Default)]
struct RowMoreMarkers(Vec<(TypeExprRef, CopyRowMoreMarker)>);

impl RowMoreMarkers {
    #[inline]
    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    #[inline]
    fn get(&self, key: &TypeExprRef) -> Option<&CopyRowMoreMarker> {
        self.0.iter().rev().find(|(k, _)| k == key).map(|(_, v)| v)
    }

    fn insert(&mut self, key: TypeExprRef, value: CopyRowMoreMarker) -> Option<CopyRowMoreMarker> {
        if let Some(slot) = self.0.iter_mut().find(|(k, _)| *k == key) {
            return Some(std::mem::replace(&mut slot.1, value));
        }
        self.0.push((key, value));
        None
    }
}

struct CopyPartial {
    keep: bool,
    free_univars: HashMap<TypeExprRef, HashSet<TypeExprRef>>,
}

impl CopyPartial {
    /// `not (Type_set.is_empty (free_univars ty))` for a representative.
    fn holds_univar(&self, ty: TypeExprRef) -> bool {
        self.free_univars.get(&ty).is_some_and(|free| !free.is_empty())
    }
}

impl Drop for CopyCache<'_> {
    fn drop(&mut self) {
        self.ctx.end_copy_session();
    }
}

impl<'c> CopyCache<'c> {
    pub(crate) fn new(ctx: &'c TypeContext) -> Self {
        ctx.begin_copy_session();
        CopyCache {
            ctx,
            nodes: super::type_expr::TypeExprRefMap::new(),
            row_more_markers: RowMoreMarkers::default(),
            partial: None,
            param_subst: None,
        }
    }

    fn new_partial(ctx: &'c TypeContext, ty: TypeExprRef, keep: bool) -> Self {
        ctx.begin_copy_session();
        CopyCache {
            ctx,
            nodes: super::type_expr::TypeExprRefMap::new(),
            row_more_markers: RowMoreMarkers::default(),
            partial: Some(CopyPartial {
                keep,
                free_univars: compute_univars_per_node(ctx, ty),
            }),
            param_subst: None,
        }
    }
}

#[derive(Clone, Copy)]
struct CopyRowMoreMarker {
    tuple: TypeExprRef,
    variant: TypeExprRef,
}

/// Copy a type, creating fresh type variables for generic ones.
pub fn copy_type(ctx: &TypeContext, ty: TypeExprRef) -> TypeExprRef {
    if ctx.counts_this_call() {
        return counted_instance(ctx, [ty], || copy_type(ctx, ty));
    }
    let mut cache = CopyCache::new(ctx);
    copy_type_cached(ctx, ty, &mut cache)
}

/// Full structural copy of a type, copying ALL nodes regardless of level.
/// Matches OCaml's `Subst.type_expr Subst.identity` which creates fresh
/// nodes for everything except Tvars/Tunivar.
/// Used in type_newtype to ensure replace_newtype_path doesn't corrupt
/// shared pattern types.
pub fn subst_identity_copy(ctx: &TypeContext, ty: TypeExprRef) -> TypeExprRef {
    subst_identity_copy_with_mode(ctx, ty, SubstCopyMode::IDENTITY)
}

/// [`subst_identity_copy`] of several types in one copy session, so nodes
/// they share stay shared in the copies.
pub fn subst_identity_copy_many(ctx: &TypeContext, types: &[TypeExprRef]) -> Vec<TypeExprRef> {
    if ctx.counts_this_call() {
        return ctx.counted_copy(crate::perf_counters::CopyCause::SubstIdentity, || {
            subst_identity_copy_many(ctx, types)
        });
    }
    let mut seen = super::type_marks::ref_table();
    // OCaml compiler/ml/subst.ml:273-301 calls `typexp` for every type slot
    // in a declaration before the single `cleanup_types` call, so temporary
    // Tsubst markers preserve sharing between params, kind fields, and manifest.
    let mut row_more_markers = HashMap::new();
    ctx.with_copy_session(|| {
        types
            .iter()
            .map(|ty| {
                subst_identity_copy_rec(
                    ctx,
                    *ty,
                    SubstCopyMode::IDENTITY,
                    &mut seen,
                    &mut row_more_markers,
                )
            })
            .collect()
    })
}

/// OCaml `Subst.type_expr (Subst.for_saving Subst.identity) ty`, which
/// `type_cases` and `type_function` use to "copy variables too"
/// (typecore.ml:4877-4880, typecore.ml:4171-4174): unlike
/// [`subst_identity_copy`], type variables and row variables get fresh
/// generic copies (subst.ml:135-143, 196-206).
pub fn subst_for_saving_copy(ctx: &TypeContext, ty: TypeExprRef) -> TypeExprRef {
    subst_identity_copy_with_mode(
        ctx,
        ty,
        SubstCopyMode {
            for_saving: true,
        },
    )
}

/// `Subst.norm` preserves variable names. Descriptor allocation identity
/// has no consumer since removal of `Includemod.is_big`.
fn subst_norm(desc: &TypeDesc, _node: TypeExprRef) -> TypeDesc {
    match desc {
        TypeDesc::Tvar(_) | TypeDesc::Tunivar(_) => *desc,
        _ => unreachable!("Subst.norm on a non-variable"),
    }
}

/// How [`subst_identity_copy_rec`] copies: `for_saving` is `Subst.for_saving`.
#[derive(Clone, Copy)]
struct SubstCopyMode {
    for_saving: bool,
}

impl SubstCopyMode {
    const IDENTITY: Self = Self {
        for_saving: false,
    };
}

fn subst_identity_copy_with_mode(
    ctx: &TypeContext,
    ty: TypeExprRef,
    mode: SubstCopyMode,
) -> TypeExprRef {
    if ctx.counts_this_call() {
        return ctx.counted_copy(crate::perf_counters::CopyCause::SubstIdentity, || {
            subst_identity_copy_with_mode(ctx, ty, mode)
        });
    }
    let mut seen = super::type_marks::ref_table();
    // OCaml Subst.typexp uses a temporary `row_more.desc <- Tsubst(Ttuple [...])`
    // marker window to preserve recursive row sharing while copying.
    // Keep the same lifetime semantics in a scoped side table.
    let mut row_more_markers = HashMap::new();
    ctx.with_copy_session(|| {
        subst_identity_copy_rec(ctx, ty, mode, &mut seen, &mut row_more_markers)
    })
}

#[derive(Clone, Copy)]
struct SubstRowMoreMarker {
    tuple: TypeExprRef,
    variant: TypeExprRef,
}

fn subst_identity_copy_rec(
    ctx: &TypeContext,
    ty: TypeExprRef,
    mode: SubstCopyMode,
    seen: &mut super::type_marks::TypeNodeTable<TypeExprRef>,
    row_more_markers: &mut HashMap<TypeExprRef, SubstRowMoreMarker>,
) -> TypeExprRef {
    let ty = ctx.repr(ty);

    // OCaml Subst.typexp temporarily sets `more.desc <- Tsubst(Ttuple [more'; ty'])`.
    // During that scoped marker window, copying `more` returns the tuple target.
    if let Some(marker) = row_more_markers.get(&ty).copied() {
        return marker.tuple;
    }

    if let Some(cached) = seen.get(ty) {
        return cached;
    }

    let desc = ctx.borrow_desc(ty);
    match &*desc {
        // OCaml Subst.typexp returns identity for Tvar/Tunivar
        // (when not for_saving and id >= 0)
        TypeDesc::Tvar(..) | TypeDesc::Tunivar(..) if mode.for_saving => {
            // subst.ml:135-142: `newpersty (norm desc)`, then `Tsubst`.
            let copied = ctx.new_generic_type(subst_norm(&desc, ty));
            seen.insert(ty, copied);
            copied
        }
        TypeDesc::Tvar(..) | TypeDesc::Tunivar(..) | TypeDesc::Tnil => {
            ty
        }
        _ => {
            // OCaml Subst.typexp creates a generic-level stub (`newgenvar`) for
            // every non-variable node. Keeping this at current_level allows the
            // copied manifest to be reused and mutated by later unification.
            let placeholder = ctx.new_generic_type(TypeDesc::Tvar(None));
            seen.insert(ty, placeholder);

            let desc = ctx.borrow_desc(ty);
            let new_desc = match &*desc {
                TypeDesc::Tvar(..) | TypeDesc::Tunivar(..) | TypeDesc::Tnil => unreachable!(),
                TypeDesc::Tlink(target) | TypeDesc::Tsubst(target) => {
                    let target = *target;
                    return subst_identity_copy_rec(ctx, target, mode, seen, row_more_markers);
                }
                TypeDesc::Tarrow { args, ret } => {
                    let args = *args;
                    let ret = *ret;
                    // btype.ml:511-512: the result before the parameters
                    // (see the `Arrow` arm of `copy_type_cached`).
                    let ret = subst_identity_copy_rec(ctx, ret, mode, seen, row_more_markers);
                    let args = ctx.new_type_args_from(ctx.type_args(args).iter()
                        .map(|mut arg| {
                            arg.typ =
                                subst_identity_copy_rec(ctx, arg.typ, mode, seen, row_more_markers);
                            arg
                        },
                    ));
                    TypeDesc::Tarrow { args, ret }
                }
                TypeDesc::Ttuple(types) => {
                    let types = *types;
                    let types_copy: Vec<_> = ctx
                        .type_list(types)
                        .iter()
                        .map(|t| subst_identity_copy_rec(ctx, t, mode, seen, row_more_markers))
                        .collect();
                    TypeDesc::Ttuple(ctx.new_type_list(&types_copy))
                }
                TypeDesc::Tconstr { path, args, .. } => {
                    // `Subst.type_path` keeps a `Pident` and rebuilds a
                    // `Pdot` (subst.ml:87-94).
                    let path = *path;
                    let args = *args;
                    let args_copy: Vec<_> = ctx
                        .type_list(args)
                        .iter()
                        .map(|t| subst_identity_copy_rec(ctx, t, mode, seen, row_more_markers))
                        .collect();
                    TypeDesc::Tconstr {
                        path,
                        args: ctx.new_type_list(&args_copy),
                        abbrev: ctx.alloc_abbrev_nil(),
                    }
                }
                TypeDesc::Tobject { fields } => {
                    let fields = *fields;
                    TypeDesc::Tobject {
                        fields: subst_identity_copy_rec(ctx, fields, mode, seen, row_more_markers),
                    }
                }
                TypeDesc::Tfield {
                    name,
                    mutability,
                    typ,
                    rest,
                } => {
                    let name = *name;
                    let mutability = *mutability;
                    let typ = *typ;
                    let rest = *rest;
                    // btype.ml copy_type_desc (subst.ml typexp_rec, not
                    // for_saving): classify the row before copying either
                    // child.
                    let mutability = {
                        let seen = &*seen;
                        ctx.copy_field_mutability(mutability, rest, false, &|t| {
                            seen.get(t)
                        })
                    };
                    let rest_copy =
                        subst_identity_copy_rec(ctx, rest, mode, seen, row_more_markers);
                    let typ_copy = subst_identity_copy_rec(ctx, typ, mode, seen, row_more_markers);
                    TypeDesc::Tfield {
                        name,
                        mutability,
                        typ: typ_copy,
                        rest: rest_copy,
                    }
                }
                TypeDesc::Tpoly { body, vars } => {
                    let body = *body;
                    let vars = *vars;
                    if !vars.is_empty() {
                        ctx.note_bound_universal();
                    }
                    // btype.ml:537-539: the binders are copied before the body
                    // (see the `Poly` arm of `copy_type_cached`).
                    let vars_copy: Vec<_> = ctx
                        .type_list(vars)
                        .iter()
                        .map(|t| {
                            norm_univar(
                                ctx,
                                subst_identity_copy_rec(ctx, t, mode, seen, row_more_markers),
                            )
                        })
                        .collect();
                    let body_copy =
                        subst_identity_copy_rec(ctx, body, mode, seen, row_more_markers);
                    TypeDesc::Tpoly {
                        body: body_copy,
                        vars: ctx.new_type_list(&vars_copy),
                    }
                }
                TypeDesc::Tvariant(row) => {
                    let row = *row;
                    let row = row_repr(ctx, &ctx.row_desc(row));
                    let more = ctx.repr(row.row_more);
                    if let Some(marker) = row_more_markers.get(&more).copied() {
                        // OCaml Subst.typexp fast-path:
                        // more.desc = Tsubst(Ttuple [more'; ty']) => reuse ty'
                        // and remap future visits of this source node to ty'
                        // within the same copy window.
                        seen.insert(ty, marker.variant);
                        TypeDesc::Tlink(marker.variant)
                    } else {
                        let (dup, more_copy) = {
                            let more_desc = ctx.get_desc(more).into_desc();
                            let more_is_constr = matches!(&more_desc, TypeDesc::Tconstr { .. });
                            let dup = mode.for_saving
                                || ctx.get_level(more) == GENERIC_LEVEL
                                || super::btype::static_row(ctx, &row)
                                || more_is_constr;
                            let more_copy = match more_desc {
                                TypeDesc::Tsubst(target) => target,
                                TypeDesc::Tconstr { .. } | TypeDesc::Tnil => {
                                    subst_identity_copy_rec(ctx, more, mode, seen, row_more_markers)
                                }
                                // subst.ml:203-206: `newpersty (norm more.desc)`
                                // when saving.
                                ref more_desc @ (TypeDesc::Tvar(..) | TypeDesc::Tunivar(..))
                                    if mode.for_saving =>
                                {
                                    ctx.new_generic_type(subst_norm(more_desc, more))
                                }
                                TypeDesc::Tunivar(..) => more,
                                TypeDesc::Tvar(name) => {
                                    if dup {
                                        // subst.ml:198-206 `newgenty more.desc`.
                                        ctx.new_generic_type(TypeDesc::Tvar(
                                            name))
                                    } else {
                                        more
                                    }
                                }
                                TypeDesc::Tlink(target) => subst_identity_copy_rec(
                                    ctx,
                                    target,
                                    mode,
                                    seen,
                                    row_more_markers,
                                ),
                                _ => panic!("unexpected row_more in subst_identity_copy_rec"),
                            };
                            (dup, more_copy)
                        };
                        let marker_tuple = ctx.new_generic_type(TypeDesc::Ttuple(
                            ctx.new_type_list(&[more_copy, placeholder]),
                        ));
                        // OCaml Subst.typexp keeps `more.desc <- Tsubst(Ttuple [...])`
                        // alive until the outer cleanup window, not just this
                        // single variant-copy branch. Keep the marker for the
                        // entire subst_identity_copy traversal.
                        row_more_markers.insert(
                            more,
                            SubstRowMoreMarker {
                                tuple: marker_tuple,
                                variant: placeholder,
                            },
                        );
                        let keep_reither_link = !dup;
                        let fields_copy: Vec<_> = row
                            .row_fields
                            .iter()
                            .map(|(name, field)| {
                                let repr_field = super::btype::row_field_repr(ctx, field);
                                let field_copy = match repr_field {
                                    crate::types::type_expr::RowField::Rpresent(Some(ty)) => {
                                        crate::types::type_expr::RowField::Rpresent(Some(
                                            subst_identity_copy_rec(
                                                ctx,
                                                ty,
                                                mode,
                                                seen,
                                                row_more_markers,
                                            ),
                                        ))
                                    }
                                    crate::types::type_expr::RowField::Rpresent(None) => {
                                        crate::types::type_expr::RowField::Rpresent(None)
                                    }
                                    crate::types::type_expr::RowField::Reither {
                                        constant,
                                        types,
                                        matched,
                                        link,
                                    } => crate::types::type_expr::RowField::Reither {
                                        constant,
                                        types: types
                                            .iter()
                                            .map(|t| {
                                                subst_identity_copy_rec(
                                                    ctx,
                                                    *t,
                                                    mode,
                                                    seen,
                                                    row_more_markers,
                                                )
                                            })
                                            .collect(),
                                        matched: if row.row_fixed { true } else { matched },
                                        link: if keep_reither_link {
                                            link
                                        } else {
                                            ctx.alloc_row_field(None)
                                        },
                                    },
                                    crate::types::type_expr::RowField::Rabsent => {
                                        crate::types::type_expr::RowField::Rabsent
                                    }
                                };
                                (name.clone(), field_copy)
                            })
                            .collect();
                        let name_copy = row.row_name.map(|(path, args)| {
                            (
                                path,
                                args.iter()
                                    .map(|t| {
                                        subst_identity_copy_rec(
                                            ctx,
                                            *t,
                                            mode,
                                            seen,
                                            row_more_markers,
                                        )
                                    })
                                    .collect(),
                            )
                        });

                        TypeDesc::Tvariant(ctx.new_row_desc(RowDesc {
                            row_fields: fields_copy.into(),
                            row_more: more_copy,
                            row_closed: row.row_closed,
                            row_fixed: row.row_fixed,
                            row_name: name_copy,
                        }))
                    }
                }
                TypeDesc::Tpackage { path, lids, args } => {
                    let path = *path;
                    let lids = *lids;
                    let args = *args;
                    let args_copy: Vec<_> = ctx
                        .type_list(args)
                        .iter()
                        .map(|t| subst_identity_copy_rec(ctx, t, mode, seen, row_more_markers))
                        .collect();
                    TypeDesc::Tpackage {
                        path,
                        lids,
                        args: ctx.new_type_list(&args_copy),
                    }
                }
            };
            ctx.set_desc(placeholder, new_desc);
            placeholder
        }
    }
}

/// Copy a type for instantiation.
///
/// OCaml `Ctype.copy` only duplicates nodes at `generic_level` and returns
/// non-generic nodes unchanged (`partial = None` case used by `instance`).
/// For duplicated generic nodes, sharing is preserved across the copied graph.
/// OCaml `Btype.norm_univar` (compiler/ml/btype.ml:396-401): the copy of a
/// binder, which is the first element when the copy is the `Ttuple [more';
/// ty']` marker a row copy leaves on its tail. O(1) per link followed.
fn norm_univar(ctx: &TypeContext, ty: TypeExprRef) -> TypeExprRef {
    #[cfg(test)]
    crate::tc::steps::tick();
    let ty = ctx.repr(ty);
    let first = match &*ctx.get_desc(ty) {
        TypeDesc::Ttuple(items) => ctx.type_list(items).iter().next(),
        _ => None,
    };
    match first {
        Some(first) => norm_univar(ctx, first),
        None => ty,
    }
}

pub(crate) fn copy_type_cached(
    ctx: &TypeContext,
    ty: TypeExprRef,
    cache: &mut CopyCache<'_>,
) -> TypeExprRef {
    let ty = ctx.repr(ty);

    // OCaml Ctype.copy marker precedence:
    // if `more.desc` is temporarily `Tsubst(Ttuple [more'; t])`,
    // copying `more` itself must yield the tuple target.
    // (The marker table is almost always empty; skip hashing then.)
    if !cache.row_more_markers.is_empty()
        && let Some(marker) = cache.row_more_markers.get(&ty).copied()
    {
        return marker.tuple;
    }

    // Preserve sharing for already-copied nodes (OCaml Tsubst behavior).
    if let Some(&cached) = cache.nodes.get(ty) {
        return cached;
    }

    // A node that is not generic is itself (ctype.ml:751), unless the copy is
    // partial. An ordinary copy pays one level read and one branch here.
    if ctx.get_level(ty) != GENERIC_LEVEL {
        let substituted = match &*ctx.borrow_desc(ty) {
            TypeDesc::Tsubst(target) => Some(*target),
            _ => None,
        };
        if let Some(target) = substituted {
            return copy_type_cached(ctx, target, cache);
        }
        let Some(partial) = &cache.partial else {
            return ty;
        };
        // `forget` (753-766): it becomes a variable, unless a universal
        // variable is free in it; then it is copied as a generic one is
        // (`else generic_level`).
        if !partial.holds_univar(ty) {
            let level = if partial.keep { ctx.get_level(ty) } else { ctx.current_level() };
            return ctx.alloc_type_at_level(TypeDesc::Tvar(None), level);
        }
    }

    // Match OCaml ctype.ml copy marker handling for recursive variants:
    // if row_more currently carries a temporary marker, reuse the
    // already-registered variant copy directly.
    if !cache.row_more_markers.is_empty() {
        if let TypeDesc::Tvariant(row0) = &*ctx.borrow_desc(ty) {
            let row_desc = ctx.row_desc(row0);
            let row = row_repr_ref(ctx, &row_desc);
            let row = row.as_ref();
            let more = ctx.repr(row.row_more);
            if let Some(marker) = cache.row_more_markers.get(&more).copied() {
                cache.nodes.insert(ty, marker.variant);
                return marker.variant;
            }
        }
    }

    // Enum to hold what action to take, avoiding borrow issues.
    enum CopyAction {
        NewVar(Option<crate::name::Name>),
        NewUnivar(Option<crate::name::Name>),
        Arrow {
            args: super::type_expr::TypeArgList,
            ret: TypeExprRef,
        },
        Tuple(super::type_expr::TypeRefList),
        Constr {
            path: Path,
            args: super::type_expr::TypeRefList,
        },
        Object {
            fields: TypeExprRef,
        },
        Field {
            name: crate::name::Name,
            mutability: MutabilityRef,
            typ: TypeExprRef,
            rest: TypeExprRef,
        },
        Nil,
        Poly {
            body: TypeExprRef,
            vars: super::type_expr::TypeRefList,
        },
        Variant(RowDesc),
        Package {
            path: Path,
            lids: super::type_expr::PackageLidsRef,
            args: super::type_expr::TypeRefList,
        },
        Link(TypeExprRef),
    }

    // Determine action based on type level and descriptor.
    let action = {
        let desc = ctx.borrow_desc(ty);
        match &*desc {
            TypeDesc::Tvar(..) => CopyAction::NewVar(None),
            // btype.ml:508-516 `Tunivar _ as ty -> ty`: the copy keeps
            // the descriptor.
            TypeDesc::Tunivar(name) => {
                CopyAction::NewUnivar(*name)
            }
            TypeDesc::Tarrow { args, ret } => CopyAction::Arrow {
                args: *args,
                ret: *ret,
            },
            TypeDesc::Ttuple(types) => CopyAction::Tuple(*types),
            TypeDesc::Tconstr {
                path,
                args,

                ..
            } => CopyAction::Constr {
                path: *path,
                args: *args,
            },
            TypeDesc::Tobject { fields } => CopyAction::Object { fields: *fields },
            TypeDesc::Tfield {
                name,
                mutability,
                typ,
                rest,
            } => CopyAction::Field {
                name: *name,
                mutability: *mutability,
                typ: *typ,
                rest: *rest,
            },
            TypeDesc::Tnil => CopyAction::Nil,
            TypeDesc::Tpoly { body, vars } => CopyAction::Poly {
                body: *body,
                vars: *vars,
            },
            TypeDesc::Tvariant(row) => CopyAction::Variant(ctx.row_desc(row)),
            TypeDesc::Tpackage { path, lids, args } => CopyAction::Package {
                path: *path,
                lids: *lids,
                args: *args,
            },
            TypeDesc::Tlink(target) | TypeDesc::Tsubst(target) => CopyAction::Link(*target),
        }
    };

    // Execute the action without holding the borrow.
    match action {
        CopyAction::Link(target) => copy_type_cached(ctx, target, cache),
        CopyAction::NewVar(name) => {
            if let Some(arg) = cache.param_subst.and_then(|subst| subst.arg_for(ctx, ty)) {
                cache.nodes.insert(ty, arg);
                return arg;
            }
            // ctype.ml:775-829: a `newvar ()` stub whose descriptor becomes
            // `copy_type_desc copy desc`, the static `Tvar None`
            // (btype.ml:510).
            debug_assert!(name.is_none());
            let fresh = ctx.new_type(TypeDesc::Tvar(name));
            cache.nodes.insert(ty, fresh);
            fresh
        }
        CopyAction::NewUnivar(name) => {
            let fresh = ctx.new_type(TypeDesc::Tunivar(name));
            cache.nodes.insert(ty, fresh);
            fresh
        }
        // Generic structural nodes must be registered before recursion so
        // recursive references can reuse the same node.
        structural => {
            let placeholder = ctx.new_type(TypeDesc::Tvar(None));
            cache.nodes.insert(ty, placeholder);
            let copied_desc = match structural {
                CopyAction::Arrow { args, ret } => {
                    // btype.ml:511-512 `Tarrow (List.map .. params, f ret)`:
                    // OCaml evaluates constructor arguments right to left,
                    // so the result is copied before the parameters. Which
                    // variant a shared row variable keeps depends on it
                    // (ctype.ml:786-791).
                    let ret = copy_type_cached(ctx, ret, cache);
                    let args = ctx.new_type_args_from(ctx.type_args(args).iter().map(|arg| {
                        let mut arg = arg;
                        arg.typ = copy_type_cached(ctx, arg.typ, cache);
                        arg
                    }));
                    TypeDesc::Tarrow { args, ret }
                }
                CopyAction::Tuple(types) => {
                    let types_copy: super::type_expr::TypeRefList = ctx.new_type_list_from(
                        ctx.type_list(types)
                            .iter()
                            .map(|t| copy_type_cached(ctx, t, cache)),
                    );
                    TypeDesc::Ttuple(types_copy)
                }
                CopyAction::Constr {
                    path,
                    args,

                } => {
                    let abbrevs = ctx.current_abbreviations();
                    let lookup_abbrevs = proper_abbrevs(ctx, &path, ctx.type_list(args), abbrevs);

                    // `find_repr p !abbrevs` (ctype.ml:781-786): the type
                    // whose expansion is memorized is linked to, not copied,
                    // also when it is `ty` or another node of its own body:
                    // OCaml's `repr ty != t` does not follow the `Tsubst` of
                    // a visited node. The memo's lifetime is governed by its
                    // clearing points (`generalize*`, `check_abbrev_env`,
                    // `cleanup_abbrev`).
                    if let Some(found_ty) = ctx.find_abbrev_repr(lookup_abbrevs, &path) {
                        cache.nodes.insert(ty, found_ty);
                        ctx.set_desc(placeholder, TypeDesc::Tlink(found_ty));
                        return found_ty;
                    }

                    let args_copy: super::type_expr::TypeRefList = ctx.new_type_list_from(
                        ctx.type_list(args)
                            .iter()
                            .map(|t| copy_type_cached(ctx, t, cache)),
                    );

                    let copied_abbrev = match ctx.get_abbrev_memo(abbrevs) {
                        AbbrevMemo::Mcons { .. } => ctx.alloc_abbrev(AbbrevMemo::Mlink(abbrevs)),
                        memo => ctx.alloc_abbrev(memo),
                    };

                    TypeDesc::Tconstr {
                        path,
                        args: args_copy,
                        abbrev: copied_abbrev,
                    }
                }
                CopyAction::Object { fields } => TypeDesc::Tobject {
                    fields: copy_type_cached(ctx, fields, cache),
                },
                CopyAction::Field {
                    name,
                    mutability,
                    typ,
                    rest,
                } => {
                    // btype.ml copy_type_desc: classify the row before
                    // copying either child.
                    let mutability = {
                        let nodes = &cache.nodes;
                        ctx.copy_field_mutability(mutability, rest, false, &|t| {
                            nodes.get(t).copied()
                        })
                    };
                    // btype.ml:532 `{f_ with ..; typ = f f_.typ; rest = f
                    // f_.rest}`: record fields are evaluated right to left,
                    // the rest before the type.
                    let rest_copy = copy_type_cached(ctx, rest, cache);
                    let typ_copy = copy_type_cached(ctx, typ, cache);
                    TypeDesc::Tfield {
                        name,
                        mutability,
                        typ: typ_copy,
                        rest: rest_copy,
                    }
                }
                CopyAction::Nil => TypeDesc::Tnil,
                CopyAction::Poly { body, vars } => {
                    if !vars.is_empty() {
                        ctx.note_bound_universal();
                    }
                    // btype.ml:537-539 copies the binders before the body: a
                    // binder that is also the tail of a variant row in the
                    // body is then copied as itself, not as the marker the
                    // row copy leaves on it.
                    let vars_copy: super::type_expr::TypeRefList = ctx.new_type_list_from(
                        ctx.type_list(vars)
                            .iter()
                            .map(|v| norm_univar(ctx, copy_type_cached(ctx, v, cache))),
                    );
                    let body_copy = copy_type_cached(ctx, body, cache);
                    TypeDesc::Tpoly {
                        body: body_copy,
                        vars: vars_copy,
                    }
                }
                CopyAction::Variant(row) => {
                    // OCaml Ctype.copy uses copy_row with keep/fixed semantics
                    // derived from row_more, not a plain structural field copy.
                    let row = row_repr_ref(ctx, &row);
                    let row = row.as_ref();
                    let more = ctx.repr(row.row_more);
                    let more_level = ctx.get_level(more);
                    let keep = more_level != GENERIC_LEVEL;
                    // ctype.ml:816 `Tsubst ty -> ty`: a tail copied before
                    // the row (a binder of an enclosing `Tpoly`) keeps its
                    // copy.
                    let copied_more = cache.nodes.get(more).copied();
                    let more_desc = ctx.get_desc(more).into_desc();
                    let over_variable = copied_more.is_none()
                        && matches!(more_desc, TypeDesc::Tvar(_) | TypeDesc::Tunivar(_));
                    let mut more_copy = match more_desc {
                        _ if let Some(copied) = copied_more => copied,
                        TypeDesc::Tconstr { .. } | TypeDesc::Tnil => {
                            copy_type_cached(ctx, more, cache)
                        }
                        TypeDesc::Tvar(name) => {
                            if keep {
                                more
                            } else {
                                ctx.new_var(name)
                            }
                        }
                        TypeDesc::Tunivar(name) => {
                            if keep {
                                more
                            } else {
                                ctx.new_univar(name)
                            }
                        }
                        TypeDesc::Tsubst(target) | TypeDesc::Tlink(target) => {
                            copy_type_cached(ctx, target, cache)
                        }
                        _ => copy_type_cached(ctx, more, cache),
                    };
                    // PR#6163 (ctype.ml:825-830): a row over a constructor is
                    // fixed, before the test that opens a row. The copy of a
                    // variable is never one.
                    let fixed = row.row_fixed
                        || !over_variable
                            && matches!(&*ctx.get_desc(ctx.repr(more_copy)), TypeDesc::Tconstr { .. });
                    let mut opened_row = None;
                    if let Some(partial) = cache.partial.as_ref().filter(|partial| !partial.keep) {
                        opened_row = partial_row(ctx, partial, ty, row, fixed, more, &mut more_copy);
                    }
                    let marker_tuple = ctx.new_generic_type(TypeDesc::Ttuple(
                        ctx.new_type_list(&[more_copy, placeholder]),
                    ));
                    // OCaml ctype.ml:853 `more.desc <- Tsubst (Ttuple [more'; t])`:
                    // the marker stays until `cleanup_types` after the whole copy,
                    // so every later variant sharing this row variable reuses `t`
                    // (ctype.ml:786-791).
                    cache.row_more_markers.insert(
                        more,
                        CopyRowMoreMarker {
                            tuple: marker_tuple,
                            variant: placeholder,
                        },
                    );
                    let row_for_copy = opened_row.as_ref().unwrap_or(row);
                    let row_copy = copy_row_cached(ctx, row_for_copy, fixed, keep, more_copy, cache);
                    TypeDesc::Tvariant(ctx.new_row_desc(row_copy))
                }
                CopyAction::Package { path, lids, args } => {
                    let args_copy: Vec<_> = ctx
                        .type_list(args)
                        .iter()
                        .map(|t| copy_type_cached(ctx, t, cache))
                        .collect();
                    TypeDesc::Tpackage {
                        path,
                        lids,
                        args: ctx.new_type_list(&args_copy),
                    }
                }
                CopyAction::NewVar(_) | CopyAction::NewUnivar(..) | CopyAction::Link(_) => unreachable!(),
            };
            ctx.set_desc(placeholder, copied_desc);
            placeholder
        }
    }
}

/// What `partial = Some (_, false)` does to row `row` of variant `ty`
/// (ctype.ml:833-864), apart from the ordinary copy. `fixed` is its flag after
/// PR#6163, `more` its row variable and `more_copy` that one's copy.
///
/// EVERY row of the copy, opened or not, ends in a variable of its own (836-843):
/// a copy that kept the source's would let two matches on one value refine one
/// row. The answer is the row opened, or `None` when it is not (849-863).
#[cold]
#[inline(never)]
fn partial_row(
    ctx: &TypeContext,
    partial: &CopyPartial,
    ty: TypeExprRef,
    row: &RowDesc,
    fixed: bool,
    more: TypeExprRef,
    more_copy: &mut TypeExprRef,
) -> Option<RowDesc> {
    if more == *more_copy {
        *more_copy = ctx.new_var(None);
        ctx.set_level(*more_copy, ctx.get_level(more));
    }
    let is_either = |field: &RowField| matches!(super::btype::row_field_repr(ctx, field), RowField::Reither { .. });
    let opens = row.row_closed
        && !fixed
        && !partial.holds_univar(ty)
        && row.row_fields.iter().any(|(_, field)| is_either(field));
    opens.then(|| RowDesc {
        row_fields: row.row_fields.iter().filter(|(_, field)| !is_either(field)).cloned().collect(),
        row_more: *more_copy,
        row_closed: false,
        row_fixed: false,
        row_name: None,
    })
}

/// Copy a row descriptor (OCaml `Btype.copy_row`, compiler/ml/btype.ml:366-379).
/// `fixed` is the flag of the copy.
///
/// A field that `row_field_repr` resolves to `Rpresent None` or `Rabsent` is
/// copied as the row holds it (`| _ -> fi`): a resolved conjunctive field
/// stays conjunctive in the copy, which is what `variant_is_subtype` reads.
/// One call costs one step per field plus the copies of its types.
fn copy_row_cached(
    ctx: &TypeContext,
    row: &RowDesc,
    fixed: bool,
    keep: bool,
    more: TypeExprRef,
    cache: &mut CopyCache<'_>,
) -> RowDesc {
    RowDesc {
        row_fields: row
            .row_fields
            .iter()
            .map(|(label, stored)| {
                let field = match stored {
                    RowField::Rpresent(None) | RowField::Rabsent => {
                        return (label.clone(), stored.clone());
                    }
                    RowField::Rpresent(Some(_)) => stored.clone(),
                    RowField::Reither { .. } => super::btype::row_field_repr(ctx, stored),
                };
                let copied = match field {
                    RowField::Rpresent(Some(ty)) => {
                        RowField::Rpresent(Some(copy_type_cached(ctx, ty, cache)))
                    }
                    RowField::Reither {
                        constant,
                        types,
                        matched,
                        link,
                    } => RowField::Reither {
                        constant,
                        types: types
                            .iter()
                            .map(|t| copy_type_cached(ctx, *t, cache))
                            .collect(),
                        matched: fixed || matched,
                        link: if keep {
                            link
                        } else {
                            ctx.alloc_row_field(None)
                        },
                    },
                    RowField::Rpresent(None) | RowField::Rabsent => stored.clone(),
                };
                (label.clone(), copied)
            })
            .collect(),
        row_more: more,
        row_closed: row.row_closed,
        row_fixed: fixed,
        row_name: row.row_name.as_ref().map(|(path, types)| {
            (
                *path,
                types
                    .iter()
                    .map(|t| copy_type_cached(ctx, *t, cache))
                    .collect(),
            )
        }),
    }
}

// ============================================================================
// Type Checking Helpers
// ============================================================================

/// Check if a type is a function type.
pub fn is_function(ctx: &TypeContext, ty: TypeExprRef) -> bool {
    let ty = ctx.repr(ty);
    matches!(*ctx.borrow_desc(ty), TypeDesc::Tarrow { .. })
}

/// Get the arity of a function type (number of arguments).
pub fn function_arity(ctx: &TypeContext, ty: TypeExprRef) -> usize {
    let ty = ctx.repr(ty);
    let desc = ctx.borrow_desc(ty);
    match &*desc {
        TypeDesc::Tarrow { args, ret } => {
            let count = args.len();
            let ret = *ret;
            count + function_arity(ctx, ret)
        }
        _ => 0,
    }
}

/// Extract the argument and return types from an arrow type.
pub fn split_arrow(ctx: &TypeContext, ty: TypeExprRef) -> Option<(TypeExprRef, TypeExprRef)> {
    let ty = ctx.repr(ty);
    let desc = ctx.borrow_desc(ty);
    let (args, ret) = match &*desc {
        TypeDesc::Tarrow { args, ret } => (*args, *ret),
        _ => return None,
    };
    let arg = ctx.type_args(args).first()?;
    let remaining = if args.len() == 1 {
        ret
    } else {
        ctx.new_type(TypeDesc::Tarrow {
            args: ctx.new_type_args(&ctx.type_args(args).slice(1..).to_smallvec::<4>()),
            ret,
        })
    };
    Some((arg.typ, remaining))
}

/// Extract the argument type, label, and return type from an arrow type.
pub fn split_arrow_with_label(
    ctx: &TypeContext,
    ty: TypeExprRef,
) -> Option<(super::ArgLabel, TypeExprRef, TypeExprRef)> {
    let ty = ctx.repr(ty);
    let desc = ctx.borrow_desc(ty);
    let (args, ret) = match &*desc {
        TypeDesc::Tarrow { args, ret } => (*args, *ret),
        _ => return None,
    };
    let arg = ctx.type_args(args).first()?;
    let remaining = if args.len() == 1 {
        ret
    } else {
        ctx.new_type(TypeDesc::Tarrow {
            args: ctx.new_type_args(&ctx.type_args(args).slice(1..).to_smallvec::<4>()),
            ret,
        })
    };
    Some((arg.label().to_arg_label(), arg.typ, remaining))
}

/// Extract the inner type from `option<T>`, returning `T`.
/// Returns `None` if the type is not `option<T>`.
pub fn extract_option_type(ctx: &TypeContext, ty: TypeExprRef) -> Option<TypeExprRef> {
    let ty = ctx.repr(ty);
    let desc = ctx.borrow_desc(ty);
    match &*desc {
        TypeDesc::Tconstr { path, args, .. } => {
            if path.head_name() == "option" && args.len() == 1 {
                Some(ctx.type_list_at(args, 0))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Get the element types of a tuple.
pub fn tuple_elements(ctx: &TypeContext, ty: TypeExprRef) -> Option<Vec<TypeExprRef>> {
    let ty = ctx.repr(ty);
    let desc = ctx.borrow_desc(ty);
    match &*desc {
        TypeDesc::Ttuple(types) => Some(ctx.type_list(types).to_vec()),
        _ => None,
    }
}

// ============================================================================
// Type Normalization (before printing/saving)
// ============================================================================

/// Normalize a type before printing/saving, matching OCaml's `normalize_type_rec`.
///
/// For Tvariant: flattens row, filters Rabsent fields, sorts alphabetically, mutates desc.
/// For Tobject: flattens fields (sorts alphabetically), rebuilds chain, mutates desc.
/// Recursively visits all sub-types.
pub fn normalize_type(ctx: &TypeContext, env: &Env, ty: TypeExprRef) {
    let mut visited = super::type_marks::visit_set();
    normalize_type_rec(ctx, env, &mut visited, ty);
}

/// Sort ALL Tobject field chains alphabetically in the entire type context.
/// OCaml sorts object fields during type checking (flatten_fields/unify_fields),
/// so all Tobject types should have sorted fields. This function ensures that.
pub fn sort_all_object_fields(ctx: &TypeContext) {
    let count = ctx.type_expr_count();
    for i in 0..count {
        let ty = TypeExprRef::from_usize(i);
        let desc = ctx.get_desc(ty);
        if let TypeDesc::Tobject { fields: fi, .. } = &*desc {
            let fi = *fi;
            let fi_repr = ctx.repr(fi);
            let fi_level = ctx.get_level(fi_repr);
            if fi_level >= 0 {
                let (sorted_fields, rest) = flatten_fields(ctx, fi_repr);
                if !sorted_fields.is_empty() {
                    let new_fi = build_fields(ctx, fi_level, &sorted_fields, rest);
                    let new_desc = ctx.get_desc(new_fi).into_desc();
                    ctx.set_desc(fi_repr, new_desc);
                }
            }
        }
    }
}

/// Normalize ALL type nodes in the context (sort variant/object fields).
pub fn normalize_all_types(ctx: &TypeContext) {
    let count = ctx.type_expr_count();
    for i in 0..count {
        let ty = TypeExprRef::from_usize(i);
        let desc = ctx.get_desc(ty);
        match &*desc {
            TypeDesc::Tvariant(row) => {
                let row = row_repr(ctx, &ctx.row_desc(row));
                let mut fields: Vec<(Label, RowField)> = row
                    .row_fields
                    .iter()
                    .map(|(label, field)| {
                        let resolved = btype::row_field_repr(ctx, field);
                        (label.clone(), resolved)
                    })
                    .filter(|(_, field)| !matches!(field, RowField::Rabsent))
                    .collect();
                fields.sort_by(|(a, _), (b, _)| a.cmp(b));
                ctx.set_desc(
                    ty,
                    TypeDesc::Tvariant(ctx.new_row_desc(RowDesc {
                        row_fields: fields.into(),
                        row_more: row.row_more,
                        row_closed: row.row_closed,
                        row_fixed: row.row_fixed,
                        row_name: row.row_name.clone(),
                    })),
                );
            }
            TypeDesc::Tobject { fields: fi, .. } => {
                let fi = *fi;
                let fi_repr = ctx.repr(fi);
                let fi_level = ctx.get_level(fi_repr);
                if fi_level >= 0 {
                    let (sorted_fields, rest) = flatten_fields(ctx, fi_repr);
                    if !sorted_fields.is_empty() {
                        let new_fi = build_fields(ctx, fi_level, &sorted_fields, rest);
                        let new_desc = ctx.get_desc(new_fi).into_desc();
                        ctx.set_desc(fi_repr, new_desc);
                    }
                }
            }
            _ => {}
        }
    }
}

/// `Ctype.normalize_type_rec` (ctype.ml:4053-4110).
fn normalize_type_rec(
    ctx: &TypeContext,
    env: &Env,
    visited: &mut super::type_marks::TypeVisitSet,
    ty: TypeExprRef,
) {
    let ty = ctx.repr(ty);
    if !visited.visit(ty) {
        return;
    }

    let tm = btype::row_of_type(ctx, ty);
    if !btype::is_tconstr(ctx, ty) && btype::is_constr_row(ctx, tm, false) {
        // ctype.ml:4058-4065 (PR#7348): name the private row type by its
        // declaration instead of the `#row` type.
        let renamed = match &*ctx.get_desc(tm) {
            TypeDesc::Tconstr { path, args, .. } => {
                let PathView::Pdot(m, i, pos) = path.view() else {
                    unreachable!("is_constr_row implies a dotted Tconstr")
                };
                let i = i.as_str();
                let i_prime = &i[..i.len() - 4];
                // `String.sub` allocates a fresh suffix string (ctype.ml:4061);
                // keep the original prefix allocation, never a tracked carrier
                // reused for another suffix.
                let prefix = m;
                TypeDesc::Tconstr {
                    path: Path::pdot_pos(*prefix, crate::name::Name::new(i_prime), *pos),
                    args: *args,
                    abbrev: ctx.alloc_abbrev_nil(),
                }
            }
            _ => unreachable!("is_constr_row implies a dotted Tconstr"),
        };
        ctx.set_desc(ty, renamed);
    } else {
        let desc = ctx.get_desc(ty);
        match &*desc {
            TypeDesc::Tvariant(row) => {
                let row = row_repr(ctx, &ctx.row_desc(row));
                // ctype.ml:4069-4092: drop conjuncts `equal` to an earlier one.
                // `row_field_repr` always rebuilds a `Reither`, so OCaml's
                // `f != f0` holds and the deduplicated list is used.
                let mut fields: Vec<(Label, RowField)> =
                    row.row_fields
                        .iter()
                        .map(|(label, field)| {
                            let resolved = match btype::row_field_repr(ctx, field) {
                                RowField::Reither {
                                    constant,
                                    types,
                                    matched,
                                    link,
                                } if types.len() >= 2 => {
                                    let mut kept: Vec<TypeExprRef> = vec![types[0]];
                                    for t in types.iter().skip(1) {
                                        if !kept.iter().any(|t_prime| {
                                            equal(ctx, env, false, &[*t], &[*t_prime])
                                        }) {
                                            kept.push(*t);
                                        }
                                    }
                                    RowField::Reither {
                                        constant,
                                        types: kept,
                                        matched,
                                        link,
                                    }
                                }
                                resolved => resolved,
                            };
                            (label.clone(), resolved)
                        })
                        .filter(|(_, field)| !matches!(field, RowField::Rabsent))
                        .collect();
                fields.sort_by(|(a, _), (b, _)| a.cmp(b));
                ctx.set_desc(
                    ty,
                    TypeDesc::Tvariant(ctx.new_row_desc(RowDesc {
                        row_fields: fields.into(),
                        row_more: row.row_more,
                        row_closed: row.row_closed,
                        row_fixed: row.row_fixed,
                        row_name: row.row_name.clone(),
                    })),
                );
            }
            TypeDesc::Tobject { fields: fi, .. } => {
                let fi = *fi;
                let fi_repr = ctx.repr(fi);
                let fi_level = ctx.get_level(fi_repr);
                if fi_level >= 0 {
                    let (sorted_fields, rest) = flatten_fields(ctx, fi_repr);
                    if !sorted_fields.is_empty() {
                        let new_fi = build_fields(ctx, fi_level, &sorted_fields, rest);
                        let new_desc = *ctx.get_desc(new_fi);
                        ctx.set_desc(fi_repr, new_desc);
                    }
                }
            }
            _ => {}
        }
    }

    iter_type_expr(ctx, ty, |child| {
        normalize_type_rec(ctx, env, visited, child);
    });
}

// ---------------------------------------------------------------------------
// nondep_type — OCaml ctype.ml nondep_type_rec / nondep_type
//
// Copies a type, expanding any Tconstr whose path depends on `mid`.
// The expanded type is looked up through `env` (which should already contain
// the argument module under the functor-parameter ident).
// ---------------------------------------------------------------------------

/// Copy a type while eliminating dependencies on module ident `mid`.
/// Any `Tconstr(p, tl, _)` where `p.is_free(mid)` is expanded via `env`.
/// Returns `None` if the dependency cannot be removed.
pub fn nondep_type(
    ctx: &TypeContext,
    env: &Env,
    mid: &Ident,
    ty: TypeExprRef,
) -> Option<TypeExprRef> {
    if ctx.counts_this_call() {
        return ctx.counted_copy(crate::perf_counters::CopyCause::Nondep, || {
            nondep_type(ctx, env, mid, ty)
        });
    }
    let mut cache: HashMap<TypeExprRef, TypeExprRef> = HashMap::new();
    // ctype.ml `with_nondep_copy_session`.
    ctx.with_copy_session(|| nondep_type_rec(ctx, env, mid, ty, &mut cache))
}

fn nondep_type_rec(
    ctx: &TypeContext,
    env: &Env,
    mid: &Ident,
    ty: TypeExprRef,
    cache: &mut HashMap<TypeExprRef, TypeExprRef>,
) -> Option<TypeExprRef> {
    let ty = ctx.repr(ty);

    // OCaml: Tvar | Tunivar -> ty (identity)
    {
        let desc = ctx.get_desc(ty);
        match &*desc {
            TypeDesc::Tvar(..) | TypeDesc::Tunivar(..) => return Some(ty),
            _ => {}
        }
    }

    if let Some(&cached) = cache.get(&ty) {
        return Some(cached);
    }

    // Create a stub for recursion (OCaml: newgenvar ())
    let stub = ctx.new_generic_type(TypeDesc::Tvar(
        None));
    cache.insert(ty, stub);

    let desc = ctx.get_desc(ty).into_desc();
    let new_desc = match &desc {
        TypeDesc::Tconstr {
            path,
            args,
            abbrev,

        } => {
            if path.is_free(mid) {
                let normalized_path = env.normalize_path_prefix(ctx, path);
                if normalized_path != *path && !normalized_path.is_free(mid) {
                    // OCaml `nondep_type_rec` expands parameter-dependent
                    // constructors with `expand_abbrev` (compiler/ml/ctype.ml:4319-4324).
                    // When the dependency goes through a module alias, Env
                    // first normalizes that alias path (compiler/ml/env.ml:912-914),
                    // e.g. `C.Key.t` -> `DB__Section_Type.Key.t`.
                    let new_args: Option<Vec<_>> = ctx
                        .type_list(args)
                        .iter()
                        .map(|a| nondep_type_rec(ctx, env, mid, a, cache))
                        .collect();
                    let result = ctx.new_generic_constr(normalized_path, new_args?);
                    ctx.set_desc(stub, TypeDesc::Tlink(result));
                    cache.insert(ty, result);
                    return Some(result);
                }
                // Expand the abbreviation — this is the key operation.
                // OCaml: expand_abbrev env (newty2 ty.level ty.desc)
                //
                let expanded = {
                    // Prefer direct env lookup for types through the functor
                    // parameter. OCaml's expand_abbrev uses Env.find_type here;
                    // using the generic abbreviation cache first can preserve a
                    // stale self-manifest and fail to eliminate the dependency.
                    let decl = env.lookup_type(path).ok()?;
                    // `Env.find_type_expansion` (compiler/ml/env.ml:944-956):
                    // a private abstract abbreviation without a constructor
                    // row cannot be expanded, so the dependency stays.
                    if decl.type_manifest.is_some_and(|body| {
                        decl.type_private == PrivateFlag::Private
                            && matches!(decl.type_kind, super::TypeKind::TypeAbstract)
                            && !super::btype::has_constr_row(ctx, body)
                    }) {
                        return None;
                    }
                    if let Some(manifest) = decl.type_manifest {
                        let params = &decl.type_params;
                        if params.len() == args.len() {
                            // Substitute params -> args in manifest
                            let expanded = subst_with_memo(
                                ctx,
                                env,
                                ty,
                                proper_abbrevs(ctx, path, ctx.type_list(args), *abbrev),
                                PrivateFlag::Public,
                                AbbrevApplication {
                                    params: params.into(),
                                    body: manifest,
                                    args: ctx.type_list(args),
                                },
                                Clash::Undo,
                            );
                            // `Cannot_expand | Unify _ -> raise Not_found`
                            // (ctype.ml:4437).
                            expanded.ok()
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                }
                .or_else(|| {
                    // Fall back to the general expand_head machinery for
                    // aliases that are not directly represented in the local
                    // module signature.
                    let temp = ctx.new_generic_type(desc);
                    try_expand_head(ctx, env, temp)
                });
                match expanded {
                    Some(expanded) => {
                        let expanded = ctx.repr(expanded);
                        // Recurse on expansion (OCaml wraps in Tlink)
                        let result = nondep_type_rec(ctx, env, mid, expanded, cache)?;
                        ctx.set_desc(stub, TypeDesc::Tlink(result));
                        cache.insert(ty, result);
                        return Some(result);
                    }
                    None => {
                        // Cannot expand — dependency cannot be eliminated
                        return None;
                    }
                }
            } else {
                let new_args: Option<Vec<_>> = ctx
                    .type_list(args)
                    .iter()
                    .map(|a| nondep_type_rec(ctx, env, mid, a, cache))
                    .collect();
                let new_args = new_args?;
                TypeDesc::Tconstr {
                    path: *path,
                    args: ctx.new_type_list(&new_args),
                    abbrev: ctx.alloc_abbrev(AbbrevMemo::Mnil),
                }
            }
        }
        TypeDesc::Tarrow { args, ret } => {
            // btype.ml:511-512: the result before the parameters.
            let ret = nondep_type_rec(ctx, env, mid, *ret, cache)?;
            let args = ctx
                .type_args(args)
                .iter()
                .map(|arg| {
                    Some(super::type_expr::TypeArg::new(
                        arg.label().to_arg_label(),
                        nondep_type_rec(ctx, env, mid, arg.typ, cache)?,
                    ))
                })
                .collect::<Option<Vec<_>>>()?;
            TypeDesc::Tarrow {
                args: ctx.new_type_args(&args),
                ret,
            }
        }
        TypeDesc::Ttuple(types) => {
            let new_types: Option<Vec<_>> = ctx
                .type_list(types)
                .iter()
                .map(|t| nondep_type_rec(ctx, env, mid, t, cache))
                .collect();
            TypeDesc::Ttuple(ctx.new_type_list(&new_types?))
        }
        TypeDesc::Tpoly { body, vars } => {
            if !vars.is_empty() {
                ctx.note_bound_universal();
            }
            let new_vars: Option<Vec<_>> = ctx
                .type_list(vars)
                .iter()
                .map(|t| nondep_type_rec(ctx, env, mid, t, cache))
                .collect();
            let new_body = nondep_type_rec(ctx, env, mid, *body, cache)?;
            TypeDesc::Tpoly {
                body: new_body,
                vars: ctx.new_type_list(&new_vars?),
            }
        }
        TypeDesc::Tvariant(row) => {
            let row_desc = ctx.row_desc(row);
            let row = row_repr_ref(ctx, &row_desc);
            let row = row.as_ref();
            let new_more = nondep_type_rec(ctx, env, mid, row.row_more, cache)?;
            let new_fields: Option<Vec<_>> = row
                .row_fields
                .iter()
                .map(|(label, field)| {
                    // OCaml copies the row with `copy_row … true row true`
                    // (ctype.ml:4459, btype.ml:366-379): a field resolved to
                    // `Rpresent None` or `Rabsent` is kept as the row held
                    // it, and a conjunction keeps its reference.
                    let repr_field = match field {
                        super::type_expr::RowField::Rpresent(None)
                        | super::type_expr::RowField::Rabsent => {
                            return Some((label.clone(), field.clone()));
                        }
                        super::type_expr::RowField::Rpresent(Some(_)) => field.clone(),
                        super::type_expr::RowField::Reither { .. } => {
                            super::btype::row_field_repr(ctx, field)
                        }
                    };
                    let new_field = match repr_field {
                        super::type_expr::RowField::Rpresent(Some(ty)) => {
                            super::type_expr::RowField::Rpresent(Some(nondep_type_rec(
                                ctx, env, mid, ty, cache,
                            )?))
                        }
                        super::type_expr::RowField::Reither {
                            constant,
                            types,
                            matched,
                            link,
                        } => {
                            let new_types: Option<Vec<_>> = types
                                .iter()
                                .map(|a| nondep_type_rec(ctx, env, mid, *a, cache))
                                .collect();
                            super::type_expr::RowField::Reither {
                                constant,
                                types: new_types?,
                                matched: row.row_fixed || matched,
                                link,
                            }
                        }
                        super::type_expr::RowField::Rpresent(None)
                        | super::type_expr::RowField::Rabsent => field.clone(),
                    };
                    Some((label.clone(), new_field))
                })
                .collect();
            let new_name = match &row.row_name {
                Some((p, tl)) if !p.is_free(mid) => {
                    let new_tl: Option<Vec<_>> = tl
                        .iter()
                        .map(|t| nondep_type_rec(ctx, env, mid, *t, cache))
                        .collect();
                    new_tl.map(|tl| Some((*p, tl))).unwrap_or(None)
                }
                _ => None,
            };
            TypeDesc::Tvariant(ctx.new_row_desc(super::type_expr::RowDesc {
                row_fields: new_fields?.into(),
                row_more: new_more,
                row_closed: row.row_closed,
                row_fixed: row.row_fixed,
                row_name: new_name,
            }))
        }
        TypeDesc::Tobject { fields } => TypeDesc::Tobject {
            fields: nondep_type_rec(ctx, env, mid, *fields, cache)?,
        },
        TypeDesc::Tfield {
            name,
            mutability,
            typ,
            rest,
        } => {
            // btype.ml copy_type_desc: classify the row before copying either
            // child. nondep_type_rec cannot use `Tsubst` marks.
            let mutability = ctx.copy_field_mutability(*mutability, *rest, false, &|_| None);
            // btype.ml:532: the rest before the type.
            let new_rest = nondep_type_rec(ctx, env, mid, *rest, cache)?;
            let new_typ = nondep_type_rec(ctx, env, mid, *typ, cache)?;
            TypeDesc::Tfield {
                name: *name,
                mutability,
                typ: new_typ,
                rest: new_rest,
            }
        }
        TypeDesc::Tpackage { path, lids, args } => {
            // ctype.ml:4443-4446: a path that depends on `mid` is
            // normalized first, which follows `mid`'s module type
            // abbreviations to a path that may not.
            let path = if path.is_free(mid) {
                let normalized = normalize_package_path(ctx, env, path);
                if normalized.is_free(mid) {
                    return None;
                }
                normalized
            } else {
                *path
            };
            let new_args: Option<Vec<_>> = ctx
                .type_list(args)
                .iter()
                .map(|a| nondep_type_rec(ctx, env, mid, a, cache))
                .collect();
            TypeDesc::Tpackage {
                path,
                lids: *lids,
                args: ctx.new_type_list(&new_args?),
            }
        }
        // Tlink should have been resolved by repr(), Tsubst shouldn't appear
        TypeDesc::Tlink(inner) => {
            return nondep_type_rec(ctx, env, mid, *inner, cache);
        }
        TypeDesc::Tsubst(_) | TypeDesc::Tvar(..) | TypeDesc::Tunivar(..) | TypeDesc::Tnil => {
            return Some(ty);
        }
    };

    ctx.set_desc(stub, new_desc);
    ctx.set_level(stub, GENERIC_LEVEL);
    Some(stub)
}

/// Eliminate dependencies on functor parameter `mid` from a type declaration.
/// OCaml: Ctype.nondep_type_decl
fn unroll_abbrev(
    ctx: &TypeContext,
    id: &Ident,
    params: &[TypeExprRef],
    ty: TypeExprRef,
) -> TypeExprRef {
    let ty = ctx.repr(ty);
    {
        let desc = ctx.get_desc(ty);
        if matches!(&*desc, TypeDesc::Tvar(..) | TypeDesc::Tunivar(..))
            || params.iter().any(|param| deep_occur(ctx, ty, *param))
            || matches!(&*desc, TypeDesc::Tconstr { path, .. } if path.head_name().starts_with('#'))
        {
            return ty;
        }
    }

    let level = ctx.get_level(ty);
    let desc = ctx.get_desc(ty).into_desc();
    let unrolled = ctx.new_type(desc);
    ctx.set_level(unrolled, level);

    let constr = ctx.new_type(TypeDesc::Tconstr {
        path: Path::pident(*id),
        args: ctx.new_type_list(params),
        abbrev: ctx.alloc_abbrev(AbbrevMemo::Mnil),
    });
    ctx.set_level(constr, level);
    link_type(ctx, ty, constr);
    unrolled
}

/// OCaml `Ctype.nondep_type_decl`: rewrite `decl` so it no longer mentions
/// the module `mid`, or `None` when that is impossible.
pub fn nondep_type_decl(
    ctx: &TypeContext,
    env: &Env,
    mid: &Ident,
    _id: &Ident,
    is_covariant: bool,
    decl: &super::decl::TypeDeclaration,
) -> Option<super::decl::TypeDeclaration> {
    let params: Option<Vec<_>> = decl
        .type_params
        .iter()
        .map(|ty| nondep_type(ctx, env, mid, *ty))
        .collect();
    let params = params?;

    let type_kind = match nondep_type_kind(ctx, env, mid, &decl.type_kind) {
        Some(tk) => tk,
        None if is_covariant => super::decl::TypeKind::TypeAbstract,
        None => return None,
    };

    let type_manifest = match decl.type_manifest {
        Some(ty) => match nondep_type(ctx, env, mid, ty) {
            Some(ty) => Some(unroll_abbrev(ctx, _id, &params, ty)),
            None if is_covariant => None,
            None => return None,
        },
        None => None,
    };

    Some(super::decl::TypeDeclaration {
        type_params: params,
        type_arity: decl.type_arity,
        type_kind,
        type_private: decl.type_private,
        type_manifest,
        type_variance: decl.type_variance.clone(),
        type_newtype_level: None,
        type_loc: decl.type_loc,
        type_attributes: decl.type_attributes.clone(),
        type_immediate: decl.type_immediate,
        type_representation: decl.type_representation,
        // The path a declaration was read at names it no longer once the
        // parameter is gone; the item is then its own name.
        type_path: decl.type_path.filter(|path| !path.is_free(mid)),
        type_shape: decl.type_shape.clone(),
        type_inlined_types: decl.type_inlined_types.clone(),
    })
}

/// OCaml `Ctype.nondep_extension_constructor` (compiler/ml/ctype.ml:4521-4552):
/// the extended type's path and parameters, the arguments and the result type
/// of an extension constructor, made independent of `mid`. An extended type
/// of the parameter is replaced by the constructor its expansion names. All
/// of the constructor's types are copied in one session with one cache, as
/// OCaml's `with_nondep_copy_session` does, so a node two of them share stays
/// one node. Cost: one visit per node reachable from the constructor's
/// types, each node copied once.
pub(crate) fn nondep_extension_constructor(
    ctx: &TypeContext,
    env: &Env,
    mid: &Ident,
    ext: &super::decl::ExtensionConstructor,
) -> Option<super::decl::ExtensionConstructor> {
    use super::decl::ConstructorArguments;
    if ctx.counts_this_call() {
        return ctx.counted_copy(crate::perf_counters::CopyCause::Nondep, || {
            nondep_extension_constructor(ctx, env, mid, ext)
        });
    }
    let mut cache: HashMap<TypeExprRef, TypeExprRef> = HashMap::new();
    ctx.with_copy_session(|| {
        let mut nondep = |ty: TypeExprRef| nondep_type_rec(ctx, env, mid, ty, &mut cache);
        let (ext_type_path, ext_type_params) = if ext.ext_type_path.is_free(mid) {
            let ty = ctx.new_generic_type(TypeDesc::Tconstr {
                path: ext.ext_type_path,
                args: ctx.new_type_list(&ext.ext_type_params),
                abbrev: ctx.alloc_abbrev_nil(),
            });
            let ty = ctx.repr(nondep(ty)?);
            match &*ctx.get_desc(ty) {
                TypeDesc::Tconstr { path, args, .. } => (*path, ctx.type_list(args).to_vec()),
                _ => return None,
            }
        } else {
            let params: Option<Vec<_>> = ext.ext_type_params.iter().map(|ty| nondep(*ty)).collect();
            (ext.ext_type_path, params?)
        };
        let ext_args = match &ext.ext_args {
            ConstructorArguments::CstrTuple(args) => ConstructorArguments::CstrTuple(
                args.iter().map(|ty| nondep(*ty)).collect::<Option<_>>()?,
            ),
            ConstructorArguments::CstrRecord(labels) => ConstructorArguments::CstrRecord(
                labels
                    .iter()
                    .map(|label| {
                        Some(LabelDeclaration {
                            ld_type: nondep(label.ld_type)?,
                            ..label.clone()
                        })
                    })
                    .collect::<Option<_>>()?,
            ),
        };
        let ext_ret_type = match ext.ext_ret_type {
            Some(ty) => Some(nondep(ty)?),
            None => None,
        };
        Some(super::decl::ExtensionConstructor {
            ext_type_path,
            ext_type_params,
            ext_args,
            ext_ret_type,
            ext_private: ext.ext_private,
            ext_loc: ext.ext_loc,
            ext_attributes: ext.ext_attributes.clone(),
            ext_is_exception: ext.ext_is_exception,
        })
    })
}

fn nondep_type_kind(
    ctx: &TypeContext,
    env: &Env,
    mid: &Ident,
    kind: &super::decl::TypeKind,
) -> Option<super::decl::TypeKind> {
    match kind {
        super::decl::TypeKind::TypeAbstract => Some(super::decl::TypeKind::TypeAbstract),
        super::decl::TypeKind::TypeOpen => Some(super::decl::TypeKind::TypeOpen),
        super::decl::TypeKind::TypeRecord(labels, repr) => {
            let new_labels: Option<Vec<_>> = labels
                .iter()
                .map(|label| {
                    let new_type = nondep_type(ctx, env, mid, label.ld_type)?;
                    Some(super::decl::LabelDeclaration {
                        ld_type: new_type,
                        ..label.clone()
                    })
                })
                .collect();
            Some(super::decl::TypeKind::TypeRecord(
                crate::types::decl::SharedVec::from(new_labels?),
                repr.clone(),
            ))
        }
        super::decl::TypeKind::TypeVariant(constructors, layout) => {
            let new_constructors: Option<Vec<_>> = constructors
                .iter()
                .map(|cd| {
                    let new_args = match &cd.cd_args {
                        super::decl::ConstructorArguments::CstrTuple(args) => {
                            let new_args: Option<Vec<_>> = args
                                .iter()
                                .map(|a| nondep_type(ctx, env, mid, *a))
                                .collect();
                            super::decl::ConstructorArguments::CstrTuple(new_args?)
                        }
                        super::decl::ConstructorArguments::CstrRecord(labels) => {
                            let new_labels: Option<Vec<_>> = labels
                                .iter()
                                .map(|label| {
                                    let new_type = nondep_type(ctx, env, mid, label.ld_type)?;
                                    Some(super::decl::LabelDeclaration {
                                        ld_type: new_type,
                                        ..label.clone()
                                    })
                                })
                                .collect();
                            super::decl::ConstructorArguments::CstrRecord(new_labels?)
                        }
                    };
                    let new_res = match cd.cd_res {
                        Some(ty) => Some(nondep_type(ctx, env, mid, ty)?),
                        None => None,
                    };
                    Some(super::decl::ConstructorDeclaration {
                        cd_args: new_args,
                        cd_res: new_res,
                        ..cd.clone()
                    })
                })
                .collect();
            Some(super::decl::TypeKind::TypeVariant(
                crate::types::decl::SharedVec::from(new_constructors?),
                *layout,
            ))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::context::IdGenerator;
    use crate::ident::Ident;
    use crate::types::asttypes::PrivateFlag;
    use crate::types::decl::{
        ModuleDeclaration, ModuleType, RecStatus, SignatureItem, TypeDeclaration, TypeKind,
    };

    /// A node shared by a parameter and an argument of an extension
    /// constructor is copied once (compiler/ml/ctype.ml:4520-4522).
    #[test]
    fn nondep_extension_constructor_keeps_a_shared_node_shared() {
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let env = Env::empty();
        let mid = ctx.create_ident("X");
        let shared = ctx.new_tuple(vec![ctx.new_var(None), ctx.new_var(None)]);
        let ext = crate::types::decl::ExtensionConstructor {
            ext_type_path: Path::pident(ctx.create_ident("t")),
            ext_type_params: vec![shared],
            ext_args: crate::types::decl::ConstructorArguments::CstrTuple(vec![shared]),
            ext_ret_type: None,
            ext_private: PrivateFlag::Public,
            ext_loc: crate::types::DeclLoc::none(),
            ext_attributes: vec![],
            ext_is_exception: false,
        };
        let result = nondep_extension_constructor(&ctx, &env, &mid, &ext).unwrap();
        let crate::types::decl::ConstructorArguments::CstrTuple(args) = &result.ext_args else {
            panic!("tuple arguments expected");
        };
        assert_ne!(ctx.repr(result.ext_type_params[0]), ctx.repr(shared));
        assert_eq!(ctx.repr(result.ext_type_params[0]), ctx.repr(args[0]));
    }

    /// Pairs of types `subtype_list` compares.
    type TypePairs = Vec<(TypeExprRef, TypeExprRef)>;

    /// `check_record_fields` (record_coercion.ml:15-58) on records whose
    /// fields have the given mutability, each field typed by a fresh
    /// variable: the violations and the paired types, in the order the
    /// callers pass them to `subtype_list`.
    fn check_mutability(
        ctx: &TypeContext,
        fields: &[(&str, MutableFlag, MutableFlag)],
    ) -> (Vec<RecordFieldSubtypeViolation>, TypePairs, TypePairs) {
        let label = |name: &str, mutable: MutableFlag, ty: TypeExprRef| LabelDeclaration {
            ld_id: ctx.create_ident(name),
            ld_runtime_name: None,
            ld_mutable: mutable,
            ld_optional: false,
            ld_type: ty,
            ld_loc: crate::types::DeclLoc::none(),
            ld_attributes: vec![],
        };
        let mut fields1 = Vec::new();
        let mut fields2 = Vec::new();
        let mut types = Vec::new();
        for (name, mutable1, mutable2) in fields {
            let (ty1, ty2) = (ctx.new_var(None), ctx.new_var(None));
            fields1.push(label(name, *mutable1, ty1));
            fields2.push(label(name, *mutable2, ty2));
            types.push((ty1, ty2));
        }
        let (violations, mut tl1, mut tl2) = check_record_fields(&fields1, &fields2);
        tl1.reverse();
        tl2.reverse();
        let pairs = tl1.into_iter().zip(tl2).collect();
        (violations, pairs, types)
    }

    #[test]
    fn record_coercion_rejects_making_a_field_writable() {
        use MutableFlag::{Immutable, Mutable};
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let (violations, pairs, types) = check_mutability(&ctx, &[("x", Immutable, Mutable)]);
        assert!(matches!(
            violations.as_slice(),
            [RecordFieldSubtypeViolation::MutableMismatch { label }] if label == "x"
        ));
        assert_eq!(pairs, vec![types[0]]);
        // A read-only view of a mutable field is sound.
        let (violations, pairs, types) = check_mutability(&ctx, &[("x", Mutable, Immutable)]);
        assert!(violations.is_empty());
        assert_eq!(pairs, vec![types[0]]);
    }

    #[test]
    fn record_coercion_relates_a_field_mutable_in_both_records_both_ways() {
        use MutableFlag::{Immutable, Mutable};
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let (violations, pairs, types) = check_mutability(
            &ctx,
            &[("a", Mutable, Mutable), ("b", Immutable, Immutable)],
        );
        assert!(violations.is_empty());
        let ((a1, a2), (b1, b2)) = (types[0], types[1]);
        // OCaml's cons lists after the fold over `a` then `b`:
        // `b1 :: a1 :: a2` and `b2 :: a2 :: a1`.
        assert_eq!(pairs, vec![(b1, b2), (a1, a2), (a2, a1)]);
    }

    #[test]
    fn repeated_normalization_allocates_fresh_dots_from_cached_resolution() {
        use crate::types::decl::AliasPresence;
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let mut env = Env::empty();
        let m = ctx.create_ident("M");
        let a = ctx.create_ident("A");
        let b = ctx.create_ident("B");
        let module = |md_type| ModuleDeclaration {
            md_type,
            md_attributes: vec![],
            md_loc: crate::types::DeclLoc::none(),
            md_path: None,
        };
        let inner = module(ModuleType::MtySignature(std::sync::Arc::new(vec![])));
        env.add_module(
            m,
            module(ModuleType::MtySignature(std::sync::Arc::new(vec![
                SignatureItem::SigModule(a, inner, RecStatus::TrecNot),
            ]))),
        );
        // Two alias declarations with equal but separately allocated targets.
        let b_target = std::sync::Arc::new(Path::pident(m));
        let c = ctx.create_ident("C");
        let c_target = std::sync::Arc::new(Path::pident(m));
        env.add_module(
            b,
            module(ModuleType::MtyAlias(
                AliasPresence::MtaPresent,
                b_target.clone(),
            )),
        );
        env.add_module(
            c,
            module(ModuleType::MtyAlias(
                AliasPresence::MtaPresent,
                c_target.clone(),
            )),
        );

        // `M.A`: no alias, so each call returns its own fresh `Pdot` around
        // the caller's `Pident` block, keeping the suffix string.
        let root = std::sync::Arc::new(Path::pident(m));
        let source = ctx.dotted_from_ident(root.clone(), a, 0);
        let first = normalize_path_full(&ctx, &env, &source);
        assert!(
            ctx.find_normalized_path_full(env.scope_id(), &source)
                .is_some()
        );
        let second = normalize_path_full(&ctx, &env, &source);
        assert_eq!(first, source);
        assert_eq!(second, source);
        let other = Path::pdot_pos(Path::pident(m), a.name_atom(), 0);
        assert_eq!(normalize_path_full(&ctx, &env, &other), source);
        for alias in [b, c] {
            let through_alias = Path::pdot_pos(Path::pident(alias), a.name_atom(), 0);
            for _ in 0..2 {
                assert!(normalize_path_full(&ctx, &env, &through_alias).same(&source));
                assert!(env.normalize_path(&ctx, &through_alias).same(&source));
                assert!(
                    env.normalize_path_prefix(&ctx, &through_alias)
                        .same(&source)
                );
            }
            assert!(
                ctx.find_normalized_path_full(env.scope_id(), &through_alias)
                    .is_some()
            );
        }
        assert_eq!(env.normalize_path_prefix(&ctx, &source), source);
    }

    #[test]
    fn a_type_path_is_normalized_through_its_module_prefix() {
        use crate::types::decl::AliasPresence;
        assert!(may_name_module("M"));
        assert!(may_name_module("Belt_List"));
        // An exotic type name can start with anything else.
        assert!(may_name_module("0"));
        assert!(!may_name_module("t"));
        assert!(!may_name_module("_t"));

        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let mut env = Env::empty();
        let m = ctx.create_ident("M");
        let a = ctx.create_ident("A");
        let b = ctx.create_ident("B");
        let module = |md_type| ModuleDeclaration {
            md_type,
            md_attributes: vec![],
            md_loc: crate::types::DeclLoc::none(),
            md_path: None,
        };
        let inner = module(ModuleType::MtySignature(std::sync::Arc::new(vec![])));
        env.add_module(
            m,
            module(ModuleType::MtySignature(std::sync::Arc::new(vec![
                SignatureItem::SigModule(a, inner, RecStatus::TrecNot),
            ]))),
        );
        env.add_module(
            b,
            module(ModuleType::MtyAlias(
                AliasPresence::MtaPresent,
                std::sync::Arc::new(Path::pident(m)),
            )),
        );
        let t = crate::name::Name::new("t");
        let type_in = |module: Path| Path::pdot_pos(module, t, 0);
        let m_a = || Path::pdot_pos(Path::pident(m), a.name_atom(), 0);
        let b_a = || Path::pdot_pos(Path::pident(b), a.name_atom(), 0);

        // `M.t` and `M.A.t` name no alias anywhere.
        for path in [type_in(Path::pident(m)), type_in(m_a())] {
            assert_eq!(normalize_path_full(&ctx, &env, &path), path);
            assert_eq!(normalize_path_forward_only(&ctx, &env, &path), path);
        }
        // `B.t` and `B.A.t`: only the alias `B = M` in the prefix is followed.
        for (path, normalized) in [
            (type_in(Path::pident(b)), type_in(Path::pident(m))),
            (type_in(b_a()), type_in(m_a())),
        ] {
            for _ in 0..2 {
                assert!(normalize_path_full(&ctx, &env, &path).same(&normalized));
                assert!(normalize_path_forward_only(&ctx, &env, &path).same(&normalized));
                assert!(
                    force_normalize_path_full_side_effects(&ctx, &env, &path).same(&normalized)
                );
            }
        }
    }

    #[test]
    fn private_row_rename_keeps_prefix_without_reusing_a_tracked_carrier() {
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let root = std::sync::Arc::new(Path::pident(ctx.create_ident("M")));
        let row_id = ctx.create_ident("t#row");
        let row_path = ctx.dotted_from_ident(root.clone(), row_id, crate::types::path::NOPOS);
        let row_more = ctx.new_constr(row_path, vec![]);
        let ty = ctx.new_type(TypeDesc::Tvariant(ctx.new_row_desc(
            crate::types::type_expr::RowDesc {
                row_fields: Vec::new().into(),
                row_more,
                row_closed: false,
                row_fixed: false,
                row_name: None,
            },
        )));
        normalize_type(&ctx, &super::super::env::Env::empty(), ty);
        // ctype.ml:4065 renames the variant node itself.
        let desc = ctx.get_desc(ctx.repr(ty));
        let TypeDesc::Tconstr { path, .. } = &*desc else {
            panic!("renamed constructor")
        };
        assert_eq!(*path, Path::pdot(*root, "t"));
    }

    #[test]
    fn qualified_and_rebound_declarations_keep_binder_name_allocations() {
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let mut arena = crate::parse_arena::ParseArena::new();
        let text = arena.push_string("t");
        let first = ctx.create_ast_ident(&arena, text);
        let second = ctx.create_ast_ident(&arena, text);
        let root = std::sync::Arc::new(Path::pident(ctx.create_ident("Root")));
        let manifest = ctx.new_var(None);
        let decl = manifest_decl(manifest, None);
        let a = qualify_type_decl_for_module_access_path(&ctx, &root, &first, &decl);
        let b = qualify_type_decl_for_module_access_path(&ctx, &root, &second, &decl);
        let expected = Path::pdot(*root, first.name_atom());
        assert_eq!(a.type_path, Some(expected));
        assert_eq!(b.type_path, Some(expected));
        assert_eq!(a.type_manifest, Some(manifest));
        assert!(decl.type_path.is_none());

        let old = Path::pident(ctx.create_ident("Old"));
        let ty = ctx.new_generic_constr(old, vec![]);
        let mut sig = vec![SignatureItem::SigType(
            first,
            std::sync::Arc::new(manifest_decl(ty, Some(old))),
            RecStatus::TrecNot,
        )];
        super::super::typecore::rebind_direct_sig_type_family_to_access_path(&ctx, &root, &mut sig);
        let SignatureItem::SigType(_, rebound, _) = &sig[0] else {
            panic!("type")
        };
        assert_eq!(rebound.type_path, Some(expected));
        let desc = ctx.get_desc(ty);
        let TypeDesc::Tconstr { path, .. } = &*desc else {
            panic!("constructor")
        };
        assert_eq!(*path, expected);
    }

    fn manifest_decl(manifest: TypeExprRef, type_path: Option<Path>) -> TypeDeclaration {
        TypeDeclaration {
            type_params: vec![],
            type_arity: 0,
            type_kind: TypeKind::TypeAbstract,
            type_private: PrivateFlag::Public,
            type_manifest: Some(manifest),
            type_variance: vec![],
            type_newtype_level: None,
            type_loc: crate::types::DeclLoc::none(),
            type_attributes: vec![],
            type_immediate: false,
            type_representation: crate::types::TypeRepresentation::Boxed,
            type_shape: crate::types::ValueShape::Unstated,
            type_inlined_types: vec![],
            type_path,
        }
    }

    fn module_with_t(type_id: Ident, type_decl: TypeDeclaration) -> ModuleDeclaration {
        ModuleDeclaration {
            md_type: ModuleType::MtySignature(std::sync::Arc::new(vec![SignatureItem::SigType(
                type_id,
                std::sync::Arc::new(type_decl),
                RecStatus::TrecNot,
            )])),
            md_attributes: vec![],
            md_loc: crate::types::DeclLoc::none(),
            md_path: None,
        }
    }

    fn assert_type_path(ctx: &TypeContext, ty: TypeExprRef, expected: &Path) {
        let ty = ctx.repr(ty);
        assert!(matches!(
            &*ctx.get_desc(ty),
            TypeDesc::Tconstr { path, .. } if path.same(expected)
        ));
    }

    #[test]
    fn type_arg_nary_copy_preserves_labels_and_shared_type_identity() {
        use crate::intern::StrIdx;
        use crate::location::{Location, Position};
        use crate::types::ArgLabel;
        use crate::types::type_expr::TypeArg;
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let shared = ctx.new_generic_var(Some("a".into()));
        let loc = Location {
            loc_start: Position::new(StrIdx(31), 2, 10, 12),
            loc_end: Position::new(StrIdx(32), 4, 25, 29),
            loc_ghost: true,
            origin: Default::default(),
        };
        let labels = [
            ArgLabel::Nolabel,
            ArgLabel::labelled("x", ctx.intern_loc(loc)),
            ArgLabel::optional("y", ctx.intern_loc(loc)),
        ];
        let arrow = ctx.new_type(TypeDesc::Tarrow {
            args: ctx.new_type_args_from(labels.iter().map(|l| TypeArg::new(l.clone(), shared))),
            ret: shared,
        });
        let unused = ctx.new_generic_var(Some("unused".into()));
        let replacement = ctx.new_generic_var(Some("replacement".into()));
        assert_eq!(
            subst_type_params(&ctx, &[unused], &[replacement], arrow),
            arrow
        );
        let changed = subst_type_params(&ctx, &[shared], &[replacement], arrow);
        assert_ne!(changed, arrow);
        let changed_desc = ctx.get_desc(changed);
        let TypeDesc::Tarrow { args, ret } = &*changed_desc else {
            panic!("not arrow")
        };
        assert_eq!(*ret, replacement);
        for (arg, expected) in ctx.type_args(args).iter().zip(&labels) {
            assert_eq!(arg.typ, replacement);
            assert_eq!(arg.label().to_arg_label(), *expected);
            if let ArgLabel::Labelled(l) | ArgLabel::Optional(l) = arg.label().to_arg_label() {
                assert_eq!(ctx.resolve_loc(l.loc), loc);
            }
        }
        let copied = copy_type_deep(&ctx, arrow, &mut HashMap::new());
        let desc = ctx.get_desc(copied);
        let TypeDesc::Tarrow { args, ret } = &*desc else {
            panic!("not arrow")
        };
        assert_eq!(args.len(), 3);
        assert_ne!(*ret, shared);
        for (arg, expected) in ctx.type_args(args).iter().zip(&labels) {
            assert_eq!(arg.typ, *ret);
            assert_eq!(arg.label().to_arg_label(), *expected);
            if let ArgLabel::Labelled(l) | ArgLabel::Optional(l) = arg.label().to_arg_label() {
                assert_eq!(ctx.resolve_loc(l.loc), loc);
            }
        }
        let original = ctx.get_desc(arrow);
        let TypeDesc::Tarrow { args, ret } = &*original else {
            panic!("not arrow")
        };
        assert_eq!(*ret, shared);
        assert!(ctx.type_args(args).iter().all(|arg| arg.typ == shared));
    }

    #[test]
    fn test_unify_same_type() {
        let id_gen = IdGenerator::new();
        let ctx = TypeContext::new(std::sync::Arc::new(id_gen));
        let mut state = UnifyState::new();

        let t = ctx.new_var(None);
        assert!(unify(&ctx, &mut state, t, t).is_ok());
    }

    #[test]
    fn test_unify_var_with_type() {
        let id_gen = IdGenerator::new();
        let ctx = TypeContext::new(std::sync::Arc::new(id_gen));
        let mut state = UnifyState::new();

        let var = ctx.new_var(None);
        let int_id = Ident::create_persistent("int");
        let int_path = Path::pident(int_id);
        let int_type = ctx.new_constr(int_path, vec![]);

        assert!(unify(&ctx, &mut state, var, int_type).is_ok());

        // After unification, var should point to int_type
        assert_eq!(ctx.repr(var), int_type);
    }

    #[test]
    fn test_unify_tuples() {
        let id_gen = IdGenerator::new();
        let ctx = TypeContext::new(std::sync::Arc::new(id_gen));
        let mut state = UnifyState::new();

        let a = ctx.new_var(None);
        let b = ctx.new_var(None);
        let tuple1 = ctx.new_tuple(vec![a, b]);
        let tuple2 = ctx.new_tuple(vec![a, b]);

        assert!(unify(&ctx, &mut state, tuple1, tuple2).is_ok());
    }

    #[test]
    fn test_unify_tuple_length_mismatch() {
        let id_gen = IdGenerator::new();
        let ctx = TypeContext::new(std::sync::Arc::new(id_gen));
        let mut state = UnifyState::new();

        let a = ctx.new_var(None);
        let tuple1 = ctx.new_tuple(vec![a]);
        let tuple2 = ctx.new_tuple(vec![a, a]);

        assert!(unify(&ctx, &mut state, tuple1, tuple2).is_err());
    }

    #[test]
    fn failed_unification_backtracks_partial_type_mutations() {
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let mut state = UnifyState::new();
        let variable = ctx.new_var(Some(crate::name::Name::new("kept")));
        let left = ctx.new_tuple(vec![variable, ctx.predef_int()]);
        let right = ctx.new_tuple(vec![ctx.predef_string(), ctx.predef_bool()]);
        let type_snapshot = ctx.snapshot_type_state();
        let state_snapshot = state.snapshot_backtrack_state();

        assert!(unify(&ctx, &mut state, left, right).is_err());
        assert_eq!(ctx.repr(variable), ctx.predef_string());
        ctx.restore_type_state(type_snapshot);
        state.restore_backtrack_state(state_snapshot);

        assert!(
            matches!(&*ctx.borrow_desc(variable), TypeDesc::Tvar(Some(name)) if name == "kept")
        );
    }

    #[test]
    fn test_occurs_check() {
        let id_gen = IdGenerator::new();
        let ctx = TypeContext::new(std::sync::Arc::new(id_gen));

        let a = ctx.new_var(None);
        let b = ctx.new_var(None);
        let tuple = ctx.new_tuple(vec![a, b]);

        assert!(!occurs(&ctx, a, b));
        assert!(occurs(&ctx, a, a));
        assert!(occurs(&ctx, a, tuple));
    }

    #[test]
    fn variance_reaches_a_parameter_ten_thousand_constructors_deep() {
        // `option<...option<'a => unit>...>`, 10,000 options deep: the
        // contravariance of `'a` is found, each node entered once. The walk
        // recurses, so it runs on a 64 MB stack, a quarter of a build
        // worker's (rewatch/src/build/pools.rs:17, 256 MB) and an eighth of
        // `bsc`'s compiler thread (compiler-rust/src/cli/bsc.rs:156, 512 MB).
        std::thread::Builder::new()
            .stack_size(64 * 1024 * 1024)
            .spawn(|| {
                let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
                let env = crate::types::initial_env(&ctx);
                let param = ctx.new_var(None);
                let unit = ctx.new_constr(crate::types::predef::path_unit(), vec![]);
                let mut ty = ctx.new_arrow_simple(param, unit);
                for _ in 0..10_000 {
                    ty = ctx.new_constr(crate::types::predef::path_option(), vec![ty]);
                }
                let mut visited = HashMap::new();
                compute_variance_rec(&ctx, &env, &mut visited, Variance::covariant(), ty);
                assert_eq!(visited.len(), 10_000 + 3);
                let found = visited[&ctx.repr(param)];
                assert!(found.mem(VarianceFlag::Neg) && !found.mem(VarianceFlag::Pos));
            })
            .expect("spawn")
            .join()
            .expect("the walk ends");
    }

    #[test]
    fn two_types_three_thousand_constructors_deep_unify() {
        // `option<...option<int>...>` twice, 3,000 options deep, as distinct
        // nodes: they unify, as in OCaml, past the 2,048 levels the
        // recursion once stopped at. On a 64 MB stack, a quarter of a build
        // worker's.
        std::thread::Builder::new()
            .stack_size(64 * 1024 * 1024)
            .spawn(|| {
                let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
                let env = crate::types::initial_env(&ctx);
                let deep = || {
                    let mut ty = ctx.new_constr(crate::types::predef::path_int(), vec![]);
                    for _ in 0..3_000 {
                        ty = ctx.new_constr(crate::types::predef::path_option(), vec![ty]);
                    }
                    ty
                };
                let (left, right) = (deep(), deep());
                let mut state = UnifyState::new();
                state.set_env(&env);
                assert!(unify(&ctx, &mut state, left, right).is_ok());
            })
            .expect("spawn")
            .join()
            .expect("the unification ends");
    }

    #[test]
    fn occurs_checks_agree_beyond_the_quick_walk_budget() {
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let needle = ctx.new_var(None);
        let other = ctx.new_var(None);
        // Share each level twice so the walk without a visited set exceeds
        // its budget long before the full walk would finish.
        let mut with_needle = needle;
        let mut without_needle = other;
        for _ in 0..40 {
            with_needle = ctx.new_tuple(vec![with_needle, with_needle]);
            without_needle = ctx.new_tuple(vec![without_needle, without_needle]);
        }
        assert!(occurs(&ctx, needle, with_needle));
        assert!(deep_occur(&ctx, needle, with_needle));
        assert!(!occurs(&ctx, needle, without_needle));
        assert!(!deep_occur(&ctx, needle, without_needle));
        let mut budget = 256;
        assert!(!surely_univar_free(&ctx, without_needle, &mut budget));
    }

    #[test]
    fn complete_type_list_with_the_same_labels_is_one_step_per_label_at_ten_thousand() {
        use crate::parser::longident::Longident;
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let env = Env::empty();
        let int = Path::pident(crate::ident::Ident::create_persistent("int"));
        let mty = Path::pident(crate::ident::Ident::create_persistent("S"));
        let lids: Vec<_> = (0..10_000)
            .map(|i| Longident::Lident(crate::intern::StrIdx(i)))
            .collect();
        let args: Vec<_> = (0..10_000).map(|_| ctx.new_constr(int, vec![])).collect();
        let args = ctx.new_type_list(&args);
        let mut completed = None;
        let steps = crate::tc::steps::scope(|| {
            completed = complete_type_list(
                &ctx,
                &env,
                &lids,
                (0, mty, &lids, ctx.type_list(args)),
                false,
            )
        });
        // Every required label is an existing one: no lookup, one merge step each.
        assert_eq!(completed.map(|completed| completed.len()), Some(10_000));
        assert_eq!(steps, 10_000);
    }

    /// A closed row with one `Reither` tag, not fixed, at `level`.
    fn closed_either_row(ctx: &TypeContext, level: i32, more: TypeExprRef) -> TypeExprRef {
        let ty = ctx.new_generic_type(TypeDesc::Tvariant(ctx.new_row_desc(RowDesc {
            row_fields: vec![(
                "A".into(),
                RowField::Reither {
                    constant: true,
                    types: Default::default(),
                    matched: false,
                    link: ctx.alloc_row_field(None),
                },
            )]
            .into(),
            row_more: more,
            row_closed: true,
            row_fixed: false,
            row_name: None,
        })));
        ctx.set_level(ty, level);
        ty
    }

    fn row_of(ctx: &TypeContext, ty: TypeExprRef) -> RowDesc {
        let TypeDesc::Tvariant(row) = &*ctx.get_desc(ctx.repr(ty)) else {
            panic!("expected a variant");
        };
        ctx.row_desc(*row).clone()
    }

    /// `instance ~partial:false` (compiler/ml/ctype.ml:744-887): a node that
    /// is not generic but holds a universal variable is copied as a generic
    /// one (764), not shared; its row is not opened (851) and ends in a new
    /// variable at the level of the source's (836-843).
    #[test]
    fn a_partial_copy_copies_what_holds_a_universal_variable() {
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let univar = ctx.new_univar(None);
        ctx.set_level(univar, 1);
        let more = ctx.new_var(None);
        ctx.set_level(more, 1);
        let row = closed_either_row(&ctx, 1, more);
        let mut desc = row_of(&ctx, row);
        let mut fields = desc.row_fields.to_vec();
        fields.push(("B".into(), RowField::Rpresent(Some(univar))));
        desc.row_fields = fields.into();
        ctx.set_desc(row, TypeDesc::Tvariant(ctx.new_row_desc(desc)));
        let copy = instance_partial(&ctx, row, false);
        assert_ne!(ctx.repr(copy), row);
        let copied = row_of(&ctx, copy);
        assert!(copied.row_closed && copied.row_fields.len() == 2);
        let end = ctx.repr(copied.row_more);
        assert_ne!(end, more);
        assert_eq!(ctx.get_level(end), 1);
    }

    /// PR#6163 (compiler/ml/ctype.ml:825-830): a row over a constructor is
    /// fixed before the test that opens a row (849-852), so it keeps its
    /// `Reither` tags; over a variable the same row is opened.
    #[test]
    fn a_partial_copy_does_not_open_a_row_over_a_constructor() {
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let path = Path::pident(crate::ident::Ident::create_persistent("t"));
        for constructor in [true, false] {
            let more = ctx.new_generic_type(if constructor {
                TypeDesc::Tconstr {
                    path,
                    args: ctx.new_type_list(&[]),
                    abbrev: ctx.alloc_abbrev_nil(),
                }
            } else {
                TypeDesc::Tvar(None)
            });
            let row = closed_either_row(&ctx, GENERIC_LEVEL, more);
            let copied = row_of(&ctx, instance_partial(&ctx, row, false));
            assert_eq!(
                (copied.row_fields.len(), copied.row_closed, copied.row_fixed),
                if constructor { (1, true, true) } else { (0, false, false) }
            );
        }
    }

    #[test]
    fn instance_in_tests_each_copied_node_once_at_ten_thousand() {
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let mut env = Env::empty();
        let local = Path::pident(crate::ident::Ident::create_persistent("a"));
        env.add_local_constraint(local, reified_type_decl(7));
        env.add_gadt_instance_level(&ctx, 7);
        let member = ctx.new_generic_type(TypeDesc::Tvar(None));
        let mut items = vec![member];
        items.extend((1..9_999).map(|_| ctx.new_generic_type(TypeDesc::Tvar(None))));
        let tuple = ctx.new_generic_type(TypeDesc::Ttuple(ctx.new_type_list(&items)));
        ctx.add_gadt_instances(env.gadt_instance_scope(), 7, &[member]);
        let mut copy = tuple;
        // One lookup per copied node, one step per member: the member's
        // own lookup comes first and adds its copy, so each later lookup
        // scans two members.
        let steps = crate::tc::steps::scope(|| copy = instance_in(&ctx, &env, tuple));
        assert_eq!(steps, 1 + 2 * 9_999);
        let copied_member = match &*ctx.borrow_desc(copy) {
            TypeDesc::Ttuple(items) => ctx.type_list(items).get(0).expect("first item"),
            _ => unreachable!("a tuple copies to a tuple"),
        };
        assert_eq!(gadt_instance_level(&ctx, &env, copied_member), Some(7));
        // Outside local constraints the copy adds nothing and tests nothing.
        let steps = crate::tc::steps::scope(|| copy = instance_in(&ctx, &Env::empty(), tuple));
        assert_eq!(steps, 0);
    }

    /// `wrap_trace_gadt_instances` (ctype.ml:188-192) traces only under
    /// local constraints and turns tracing off only if it turned it on.
    #[test]
    fn wrap_trace_gadt_instances_traces_under_local_constraints_only() {
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let plain = Env::empty();
        let mut constrained = Env::empty();
        let local = Path::pident(crate::ident::Ident::create_persistent("a"));
        constrained.add_local_constraint(local, reified_type_decl(7));
        assert!(!wrap_trace_gadt_instances(&ctx, &plain, || ctx.trace_gadt_instances()));
        assert!(!ctx.trace_gadt_instances());
        assert!(wrap_trace_gadt_instances(&ctx, &constrained, || ctx.trace_gadt_instances()));
        assert!(!ctx.trace_gadt_instances());
        // Already on: the wrapper leaves it on, under constraints or not.
        let outer = ctx.check_trace_gadt_instances(true);
        assert!(wrap_trace_gadt_instances(&ctx, &constrained, || ctx.trace_gadt_instances()));
        assert!(wrap_trace_gadt_instances(&ctx, &plain, || ctx.trace_gadt_instances()));
        assert!(ctx.trace_gadt_instances());
        ctx.reset_trace_gadt_instances(outer);
        assert!(!ctx.trace_gadt_instances());
    }

    /// After an inclusion check of two packages the pairs of the open body
    /// are forgotten (ctype.ml:3089, 3358); a body entered then sees none
    /// and adds its own, and the exit of the body open at the forgetting
    /// puts its pairs back (ctype.ml:1675-1678). Forgetting is one store
    /// whatever the number of pairs.
    #[test]
    fn forgotten_univar_pairs_come_back_at_the_exit_of_their_body() {
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let env = Env::empty();
        let scope = |n: usize| {
            let left: Vec<_> = (0..n).map(|_| ctx.new_univar(None)).collect();
            let right: Vec<_> = (0..n).map(|_| ctx.new_univar(None)).collect();
            let bodies = (ctx.new_tuple(left.clone()), ctx.new_tuple(right.clone()));
            let vars = (ctx.new_type_list(&left), ctx.new_type_list(&right));
            (left, right, bodies, vars)
        };
        let enter = |univars: &mut UnivarPairs, (b1, b2): (TypeExprRef, TypeExprRef), (v1, v2)| {
            univars
                .enter(&ctx, &env, b1, ctx.type_list(v1), b2, ctx.type_list(v2))
                .expect("no binder escapes")
        };
        let (outer_l, outer_r, outer_bodies, outer_vars) = scope(10_000);
        let (inner_l, inner_r, inner_bodies, inner_vars) = scope(1);
        let mut univars = UnivarPairs::default();
        let outer = enter(&mut univars, outer_bodies, outer_vars);
        univars.forget();
        assert!(!univars.unify(&ctx, outer_l[0], outer_r[0]));
        let inner = enter(&mut univars, inner_bodies, inner_vars);
        assert!(univars.unify(&ctx, inner_l[0], inner_r[0]));
        assert!(!univars.unify(&ctx, outer_l[1], outer_r[1]));
        univars.leave(inner);
        assert!(!univars.unify(&ctx, outer_l[1], outer_r[1]));
        univars.leave(outer);
        assert!(univars.pairs.is_empty() && univars.floor == 0);
        let outer = enter(&mut univars, outer_bodies, outer_vars);
        assert!(univars.unify(&ctx, outer_l[2], outer_r[2]));
        univars.leave(outer);
    }

    /// What a `unify_univar` after a package check may read does not
    /// depend on how many pairs were forgotten: with 1,000 and with 10,000
    /// bodies forgotten, a variable of a forgotten body is refused after
    /// reading the two entries of the one body entered since.
    #[test]
    fn univar_lookup_after_forgetting_reads_only_later_bodies_at_ten_thousand() {
        let steps_after_forgetting = |bodies: usize| {
            let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
            let env = Env::empty();
            let mut univars = UnivarPairs::default();
            let enter = |univars: &mut UnivarPairs| {
                let (l, r) = (ctx.new_univar(None), ctx.new_univar(None));
                let (vl, vr) = (ctx.new_type_list(&[l]), ctx.new_type_list(&[r]));
                univars
                    .enter(&ctx, &env, l, ctx.type_list(vl), r, ctx.type_list(vr))
                    .expect("no binder escapes");
                (l, r)
            };
            let (first_l, first_r) = enter(&mut univars);
            for _ in 1..bodies {
                enter(&mut univars);
            }
            univars.forget();
            let (late_l, late_r) = enter(&mut univars);
            let mut paired = true;
            let steps = crate::tc::steps::scope(|| paired = univars.unify(&ctx, first_l, first_r));
            assert!(!paired);
            assert!(univars.unify(&ctx, late_l, late_r));
            assert_eq!(univars.pairs.len(), 2 * bodies + 2);
            steps
        };
        assert_eq!(steps_after_forgetting(1_000), 2);
        assert_eq!(steps_after_forgetting(10_000), 2);
    }

    #[test]
    fn univar_pair_state_sizes() {
        // The floor is one word in each state that holds universal pairs.
        // Returned in registers: nearly no expansion clashes.
        assert_eq!(std::mem::size_of::<Expansion>(), 16);
        assert_eq!(std::mem::size_of::<Result<TypeExprRef, HeadClash>>(), 16);
        assert_eq!(std::mem::size_of::<UnivarPairs>(), 56);
        assert_eq!(std::mem::size_of::<UnivarScopeMark>(), 24);
        // 128 and 72 bytes on trunk.
        assert_eq!(std::mem::size_of::<UnifyState>(), 136);
        assert_eq!(std::mem::size_of::<SubtypeAcc>(), 80);
    }

    #[test]
    fn univar_scope_pairs_ten_thousand_binders_in_one_step_each() {
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let env = Env::empty();
        let left: Vec<_> = (0..10_000).map(|_| ctx.new_univar(None)).collect();
        let right: Vec<_> = (0..10_000).map(|_| ctx.new_univar(None)).collect();
        let body1 = ctx.new_tuple(left.clone());
        let body2 = ctx.new_tuple(right.clone());
        let vars1 = ctx.new_type_list(&left);
        let vars2 = ctx.new_type_list(&right);
        let mut univars = UnivarPairs::default();
        let mut mark = None;
        // One slot per binder on each side.
        let steps = crate::tc::steps::scope(|| {
            mark = univars.enter(
                &ctx,
                &env,
                body1,
                ctx.type_list(vars1),
                body2,
                ctx.type_list(vars2),
            )
        });
        assert_eq!(steps, 20_000);
        // Binders pair by position: the first with the first, never with
        // another, whatever their names.
        assert!(univars.unify(&ctx, left[0], right[0]));
        assert!(univars.unify(&ctx, left[0], right[0]));
        assert!(!univars.unify(&ctx, left[0], right[1]));
        assert!(!univars.unify(&ctx, left[1], right[0]));
        univars.leave(mark.expect("no binder escapes"));
        assert!(univars.pairs.is_empty() && univars.slots.is_empty());
        assert!(!univars.unify(&ctx, left[1], right[1]));
    }

    #[test]
    fn residual_split_tests_each_of_ten_thousand_payloads_once() {
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let either = |types: Vec<TypeExprRef>| RowField::Reither {
            constant: false,
            types,
            matched: false,
            link: ctx.alloc_row_field(None),
        };
        let left = either((0..5_000).map(|_| ctx.new_var(None)).collect());
        let right = either((0..5_000).map(|_| ctx.new_var(None)).collect());
        let more = ctx.new_var(None);
        let mut state = UnifyState::new();
        let mut result = Ok(());
        // No payload holds a universal variable: one test each, no split.
        let steps = crate::tc::steps::scope(|| {
            result = unify_row_field(&ctx, &mut state, false, false, more, &left, &right)
        });
        assert!(result.is_ok());
        assert_eq!(steps, 10_000);
        let RowField::Reither { types, .. } = btype::row_field_repr(&ctx, &left) else {
            panic!("a conjunction");
        };
        // `row_field_repr` joins the conjunctions along the link
        // (btype.ml `row_field_repr_aux`): both sides' 5,000 payloads.
        assert_eq!(types.len(), 10_000);
    }

    /// The heads `0, 1, ..., tail - 1`, then the cycle of `cycle` heads after
    /// them: how many expansions [`HeadCycle`] looks at before it closes, or
    /// `None` within `most`.
    fn expansions_until_closed(tail: u32, cycle: u32, most: u32) -> Option<u32> {
        let head = |at: u32| {
            TypeExprRef(if at < tail { at } else { tail + (at - tail) % cycle })
        };
        let mut heads = HeadCycle::starting_at(head(0));
        (1..=most).find(|&at| heads.closes_at(head(at)))
    }

    #[test]
    fn a_cycle_of_heads_is_found_within_its_bound() {
        for tail in 0..40 {
            for cycle in 1..40 {
                let bound = 2 * (tail + 1).max(cycle) + cycle;
                let found = expansions_until_closed(tail, cycle, bound);
                assert!(found.is_some(), "tail {tail}, cycle {cycle}, bound {bound}");
                // Not before a head was met twice.
                assert!(found >= Some(tail + cycle));
            }
        }
        // Ten times the heads, ten times the expansions at most.
        for heads in [1_000, 10_000] {
            assert!(expansions_until_closed(0, heads, 3 * heads).is_some());
            assert!(expansions_until_closed(heads, 1, 2 * heads + 3).is_some());
        }
    }

    #[test]
    fn a_chain_of_heads_without_a_cycle_is_never_closed() {
        for heads in [1_000, 10_000] {
            let mut found = Some(0);
            let steps = crate::tc::steps::scope(|| {
                found = expansions_until_closed(heads + 1, 1, heads)
            });
            assert_eq!(found, None);
            assert_eq!(steps, u64::from(heads));
        }
    }

    #[test]
    fn norm_univar_follows_ten_thousand_markers_once_each() {
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let univar = ctx.new_univar(None);
        let other = ctx.new_var(None);
        let mut marker = univar;
        for _ in 0..10_000 {
            marker = ctx.new_tuple(vec![marker, other]);
        }
        let mut normalized = marker;
        let steps = crate::tc::steps::scope(|| normalized = norm_univar(&ctx, marker));
        assert_eq!(normalized, univar);
        assert_eq!(steps, 10_001);
    }

    #[test]
    fn closed_parameterized_type_visits_each_node_once_at_ten_thousand() {
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let int = Path::pident(crate::ident::Ident::create_persistent("int"));
        let vars: Vec<_> = (0..10_000).map(|_| ctx.new_var(None)).collect();
        let open = ctx.new_tuple(vars.clone());
        // The parameters mark 10,000 variables; the tuple is one more node.
        let mut closed = false;
        let steps = crate::tc::steps::scope(|| {
            closed = closed_parameterized_type(&ctx, vars.iter().copied(), open)
        });
        assert!(closed);
        assert_eq!(steps, 10_001);
        // Without parameters the first variable reached is free.
        let mut closed = false;
        let steps = crate::tc::steps::scope(|| {
            closed = closed_parameterized_type(&ctx, std::iter::empty(), open)
        });
        assert!(!closed);
        assert_eq!(steps, 2);
        let ints: Vec<_> = (0..10_000).map(|_| ctx.new_constr(int, vec![])).collect();
        let ground = ctx.new_tuple(ints);
        let mut closed = false;
        let steps = crate::tc::steps::scope(|| {
            closed = closed_parameterized_type(&ctx, std::iter::empty(), ground)
        });
        assert!(closed);
        assert_eq!(steps, 10_001);
    }

    #[test]
    fn forget_abbrev_walks_the_chain_once_at_ten_thousand() {
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let memo = ctx.alloc_abbrev_nil();
        let ty = ctx.new_var(None);
        let paths: Vec<_> = (0..10_000)
            .map(|i| Path::pident(crate::ident::Ident::create_persistent(format!("t{i}"))))
            .collect();
        for path in &paths {
            ctx.memorize_abbrev_expansion(memo, PrivateFlag::Public, *path, ty, ty);
        }
        // The oldest entry is the last of the chain: 10,000 cells.
        let steps = crate::tc::steps::scope(|| ctx.forget_abbrev(memo, &paths[0]));
        assert_eq!(steps, 10_000);
        // It is gone: the walk now reaches the end, 9,999 cells and `Mnil`.
        let steps = crate::tc::steps::scope(|| ctx.forget_abbrev(memo, &paths[0]));
        assert_eq!(steps, 10_000);
        // The newest is the head; forgetting it keeps the rest.
        let steps = crate::tc::steps::scope(|| ctx.forget_abbrev(memo, &paths[9_999]));
        assert_eq!(steps, 1);
        assert!(has_cached_expansion(&ctx, &paths[9_998], memo));
        assert!(!has_cached_expansion(&ctx, &paths[9_999], memo));
    }

    /// A lookup reaches the oldest entry of a chain of any length, one step a
    /// cell.
    #[test]
    fn memo_lookups_reach_the_end_of_a_chain_of_ten_thousand() {
        for length in [1_000usize, 10_000] {
            let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
            let memo = ctx.alloc_abbrev_nil();
            let path =
                |i| Path::pident(crate::ident::Ident::create_persistent(format!("t{i}")));
            let types: Vec<_> = (0..length).map(|_| ctx.new_var(None)).collect();
            for (i, &ty) in types.iter().enumerate() {
                ctx.memorize_abbrev_expansion(memo, PrivateFlag::Public, path(i), ty, ty);
            }
            let oldest = path(0);
            let steps = crate::tc::steps::scope(|| {
                assert_eq!(
                    ctx.find_abbrev_expansion(memo, PrivateFlag::Public, &oldest),
                    Some(types[0])
                );
            });
            assert_eq!(steps, length as u64);
            let steps =
                crate::tc::steps::scope(|| assert!(has_cached_expansion(&ctx, &oldest, memo)));
            assert_eq!(steps, length as u64);
        }
    }

    #[test]
    fn occurs_checks_terminate_on_cyclic_types() {
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let needle = ctx.new_var(None);
        let hole = ctx.new_var(None);
        let cycle = ctx.new_tuple(vec![hole, hole]);
        link_type(&ctx, hole, cycle);
        assert!(!occurs(&ctx, needle, cycle));
        assert!(!deep_occur(&ctx, needle, cycle));
        let mut budget = 256;
        assert!(!surely_univar_free(&ctx, cycle, &mut budget));
    }

    #[test]
    fn fresh_expected_only_links_preserves_structure_and_rejects_observable_work() {
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let env = crate::types::initial_env(&ctx);
        ctx.set_current_level(10);
        let child = ctx.new_var(None);
        let structure = ctx.new_tuple(vec![child, child]);
        assert!(fresh_expected_only_links(&ctx, structure, 10));
        assert!(!fresh_expected_only_links(&ctx, structure, 9));
        assert!(!fresh_expected_only_links(&ctx, child, 10));
        let universal = ctx.new_univar(None);
        let with_universal = ctx.new_tuple(vec![universal, child]);
        assert!(!fresh_expected_only_links(&ctx, with_universal, 10));
        let expected = ctx.new_var(None);
        let mut state = UnifyState::new();
        state.set_env(&env);
        unify(&ctx, &mut state, structure, expected).unwrap();
        assert_eq!(ctx.repr(expected), structure);
        assert_eq!(ctx.repr(structure), structure);
        assert_eq!(ctx.get_level(structure), 10);
        assert_eq!(ctx.get_level(child), 10);
    }

    #[test]
    fn occur_univar_quick_walk_stops_at_univars() {
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let plain = ctx.new_tuple(vec![ctx.new_var(None), ctx.new_var(None)]);
        let mut budget = 256;
        assert!(surely_univar_free(&ctx, plain, &mut budget));
        let with_univar = ctx.new_tuple(vec![ctx.new_var(None), ctx.new_univar(None)]);
        let mut budget = 256;
        assert!(!surely_univar_free(&ctx, with_univar, &mut budget));
    }

    /// `(int, 'a) => array<string>` at the current level, with its nodes.
    fn plain_type(ctx: &TypeContext) -> (TypeExprRef, Vec<TypeExprRef>) {
        let int = ctx.new_constr(super::super::predef::path_int(), vec![]);
        let var = ctx.new_var(None);
        let pair = ctx.new_tuple(vec![int, var]);
        let string = ctx.new_constr(super::super::predef::path_string(), vec![]);
        let array = ctx.new_constr(
            Path::pdot(Path::pident(Ident::create_persistent("Stdlib_Array")), "t"),
            vec![string],
        );
        let arrow = ctx.new_arrow_simple(pair, array);
        (arrow, vec![int, var, pair, string, array, arrow])
    }

    #[test]
    fn scoped_paths_are_those_a_level_update_must_look_up() {
        assert!(!path_is_scoped(&super::super::predef::path_int()));
        let unit = Path::pident(Ident::create_persistent("Unit"));
        assert!(!path_is_scoped(&Path::pdot(unit, "t")));
        assert!(!path_is_scoped(&Path::pdot(Path::pdot(unit, "Inner"), "t")));

        // A type of the unit being compiled, whatever its stamp: a stamp in
        // `Predef`'s range does not make an identifier predefined.
        let barrier = super::super::predef::PREDEF_STAMP_BARRIER;
        for stamp in [1, barrier, barrier + 1, 5000] {
            let local = Ident::new("t", stamp, crate::ident::IdentFlags::NONE);
            assert!(path_is_scoped(&Path::pident(local)));
        }
        assert!(path_is_scoped(&Path::pdot(
            Path::pident(Ident::create_local("M")),
            "t"
        )));
        assert!(path_is_scoped(&Path::papply(unit, unit)));
    }

    #[test]
    fn plain_level_update_writes_the_levels_of_the_general_update() {
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let env = Env::empty();
        ctx.init_def(5000);
        let (fast, fast_nodes) = plain_type(&ctx);
        let (general, general_nodes) = plain_type(&ctx);
        // One node of each is already at the target and stops the walk.
        ctx.set_level(fast_nodes[2], 2000);
        ctx.set_level(general_nodes[2], 2000);

        assert!(lower_plain_levels(&ctx, &env, 3000, fast));
        update_level_pass(&ctx, &env, 3000, false, general).expect("nothing escapes");

        let levels = |nodes: &[TypeExprRef]| -> Vec<i32> {
            nodes.iter().map(|node| ctx.get_level(*node)).collect()
        };
        assert_eq!(levels(&fast_nodes), levels(&general_nodes));
        assert_eq!(levels(&fast_nodes), [5000, 5000, 2000, 3000, 3000, 3000]);
    }

    #[test]
    fn plain_level_update_gives_up_and_leaves_no_trace() {
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let env = Env::empty();
        ctx.init_def(5000);
        let levels = |nodes: &[TypeExprRef]| -> Vec<i32> {
            nodes.iter().map(|node| ctx.get_level(*node)).collect()
        };

        // A type of the unit being compiled, met after other nodes were
        // lowered.
        let (plain, mut nodes) = plain_type(&ctx);
        let local = ctx.new_constr(Path::pident(Ident::create_local("t")), vec![]);
        let scoped = ctx.new_tuple(vec![plain, local]);
        nodes.extend([local, scoped]);
        assert!(!lower_plain_levels(&ctx, &env, 3000, scoped));
        assert_eq!(levels(&nodes), [5000; 8]);

        // Shapes the general update handles.
        let univar = ctx.new_univar(None);
        for other in [
            ctx.new_poly(ctx.new_tuple(vec![univar]), vec![univar]),
            ctx.new_type(TypeDesc::Tobject {
                fields: ctx.new_type(TypeDesc::Tnil),
            }),
        ] {
            let (plain, mut nodes) = plain_type(&ctx);
            let ty = ctx.new_tuple(vec![plain, other]);
            nodes.push(ty);
            assert!(!lower_plain_levels(&ctx, &env, 3000, ty));
            assert_eq!(levels(&nodes), [5000; 7]);
        }

        // A target level a predefined type's binding time may be above.
        let (plain, nodes) = plain_type(&ctx);
        let barrier = super::super::predef::PREDEF_STAMP_BARRIER;
        assert!(!lower_plain_levels(&ctx, &env, barrier, plain));
        assert_eq!(levels(&nodes), [5000; 6]);
        assert!(lower_plain_levels(&ctx, &env, barrier + 1, plain));
        assert_eq!(levels(&nodes), [barrier + 1; 6]);
    }

    #[test]
    fn plain_level_update_is_undone_with_an_enclosing_snapshot() {
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let env = Env::empty();
        ctx.init_def(5000);
        let (old, old_nodes) = plain_type(&ctx);
        let snapshot = ctx.snapshot_type_state();
        // Nodes younger than the snapshot: `set_level` alone would not
        // journal them, the general update's own snapshot does.
        let (young, young_nodes) = plain_type(&ctx);
        assert!(lower_plain_levels(&ctx, &env, 3000, old));
        assert!(lower_plain_levels(&ctx, &env, 3000, young));
        ctx.restore_type_state(snapshot);
        for node in old_nodes.into_iter().chain(young_nodes) {
            assert_eq!(ctx.get_level(node), 5000);
        }
    }

    #[test]
    fn binding_facts_settle_small_types_only() {
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let var = ctx.new_var(None);
        let other = ctx.new_var(None);

        let plain = ctx.new_tuple(vec![other, ctx.new_arrow_simple(other, other)]);
        let facts = binding_facts(&ctx, var, plain).expect("small type");
        assert!(facts.var_free && facts.univar_free);

        let with_var = ctx.new_tuple(vec![other, ctx.new_arrow_simple(var, other)]);
        let facts = binding_facts(&ctx, var, with_var).expect("small type");
        assert!(!facts.var_free && facts.univar_free);
        assert!(deep_occur(&ctx, var, with_var));

        let with_univar = ctx.new_tuple(vec![other, ctx.new_univar(None)]);
        let facts = binding_facts(&ctx, var, with_univar).expect("small type");
        assert!(facts.var_free && !facts.univar_free);

        let univar = ctx.new_univar(None);
        let with_poly = ctx.new_poly(ctx.new_tuple(vec![univar, other]), vec![univar]);
        let facts = binding_facts(&ctx, var, with_poly).expect("small type");
        assert!(facts.var_free && !facts.univar_free);

        // A cycle and a heavily shared type both run the budget out.
        let hole = ctx.new_var(None);
        let cycle = ctx.new_tuple(vec![hole, hole]);
        link_type(&ctx, hole, cycle);
        assert!(binding_facts(&ctx, var, cycle).is_none());
        let mut shared = other;
        for _ in 0..40 {
            shared = ctx.new_tuple(vec![shared, shared]);
        }
        assert!(binding_facts(&ctx, var, shared).is_none());
    }

    #[test]
    fn unifying_a_variable_checks_occurrence_and_universal_variables() {
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let env = Env::empty();
        let unify_in_env = |t1, t2| {
            let mut state = UnifyState::new();
            state.set_env(&env);
            unify(&ctx, &mut state, t1, t2)
        };

        // The variable inside the other side: the occurs check rejects it.
        let var = ctx.new_var(None);
        let recursive = ctx.new_tuple(vec![var, var]);
        assert!(unify_in_env(var, recursive).is_err());

        // A universal variable may not escape into a type variable.
        let var = ctx.new_var(None);
        let with_univar = ctx.new_tuple(vec![ctx.new_univar(None), ctx.new_var(None)]);
        assert!(unify_in_env(var, with_univar).is_err());

        // Neither: the variable is linked to the type.
        let var = ctx.new_var(None);
        let plain = ctx.new_tuple(vec![ctx.new_var(None), ctx.new_var(None)]);
        assert!(unify_in_env(var, plain).is_ok());
        assert_eq!(ctx.repr(var), ctx.repr(plain));
    }

    #[test]
    fn test_generalize_and_instance() {
        let id_gen = IdGenerator::new();
        let ctx = TypeContext::new(std::sync::Arc::new(id_gen));

        // Create a type at the current level
        ctx.begin_def();
        let a = ctx.new_var(Some(crate::name::Name::new("a")));
        ctx.end_def();

        // Generalize it
        generalize(&ctx, a);
        assert_eq!(ctx.get_level(a), GENERIC_LEVEL);

        // Create an instance
        let a_instance = instance(&ctx, a);
        assert_ne!(a, a_instance);
    }

    #[test]
    fn instance_returns_the_non_generic_representative() {
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let child = ctx.new_var(None);
        ctx.set_level(child, GENERIC_LEVEL);
        let root = ctx.new_tuple(vec![child, child]);
        let link = ctx.new_var(None);
        ctx.set_desc(link, TypeDesc::Tlink(root));

        // The root's level decides: do not copy even a generic child.
        assert_eq!(instance(&ctx, link), root);
        assert_eq!(instance(&ctx, root), root);
        // Partial copying still forgets a non-generic root without free univars.
        let partial = instance_partial(&ctx, link, false);
        assert_ne!(partial, root);
        assert!(matches!(&*ctx.borrow_desc(partial), TypeDesc::Tvar(_)));

        // Conversely, a generic root reached through a link must be copied.
        ctx.set_level(root, GENERIC_LEVEL);
        let copied = instance(&ctx, link);
        assert_ne!(copied, root);
        let TypeDesc::Ttuple(items) = &*ctx.borrow_desc(copied) else {
            panic!("expected an instantiated tuple");
        };
        assert_eq!(ctx.type_list_at(*items, 0), ctx.type_list_at(*items, 1));
        assert_ne!(ctx.type_list_at(*items, 0), child);
    }

    #[test]
    fn test_is_function() {
        let id_gen = IdGenerator::new();
        let ctx = TypeContext::new(std::sync::Arc::new(id_gen));

        let a = ctx.new_var(None);
        let b = ctx.new_var(None);
        let arrow = ctx.new_arrow_simple(a, b);

        assert!(!is_function(&ctx, a));
        assert!(is_function(&ctx, arrow));
    }

    #[test]
    fn test_function_arity() {
        let id_gen = IdGenerator::new();
        let ctx = TypeContext::new(std::sync::Arc::new(id_gen));

        let a = ctx.new_var(None);
        let b = ctx.new_var(None);
        let c = ctx.new_var(None);

        // a -> b
        let f1 = ctx.new_arrow_simple(a, b);
        assert_eq!(function_arity(&ctx, f1), 1);

        // a -> b -> c
        let f2 = ctx.new_arrow_simple(a, ctx.new_arrow_simple(b, c));
        assert_eq!(function_arity(&ctx, f2), 2);
    }

    #[test]
    fn simple_abbrev_cache_clears_when_module_env_changes() {
        let id_gen = IdGenerator::new();
        let ctx = TypeContext::new(std::sync::Arc::new(id_gen));
        let mut env = crate::types::Env::empty();

        let module_id = Ident::create_local("M");
        let type_id = Ident::create_local("t");
        let module_path = Path::pident(module_id);
        let type_path = Path::pdot(module_path, "t".to_string());

        let int_ty = ctx.new_predef_constr(crate::types::predef::path_int(), vec![]);
        env.add_module(
            module_id,
            module_with_t(type_id, manifest_decl(int_ty, Some(type_path))),
        );

        let first = ctx.new_constr(type_path, vec![]);
        let first_expanded = try_expand_head(&ctx, &env, first).expect("expand first M.t");
        assert_type_path(&ctx, first_expanded, &crate::types::predef::path_int());
        assert!(
            ctx.find_abbrev_expansion(ctx.simple_abbrevs_memo(), PrivateFlag::Public, &type_path,)
                .is_some()
        );

        let old_env_id = env.id();
        let string_ty = ctx.new_predef_constr(crate::types::predef::path_string(), vec![]);
        env.add_module(
            module_id,
            module_with_t(type_id, manifest_decl(string_ty, Some(type_path))),
        );
        assert_ne!(env.id(), old_env_id);

        let second = ctx.new_constr(type_path, vec![]);
        let second_expanded = try_expand_head(&ctx, &env, second).expect("expand rebound M.t");
        assert_type_path(&ctx, second_expanded, &crate::types::predef::path_string());
    }

    #[test]
    fn resolve_type_item_through_env_keeps_original_module_signature_unmodified() {
        let id_gen = IdGenerator::new();
        let ctx = TypeContext::new(std::sync::Arc::new(id_gen));
        let mut env = crate::types::Env::empty();

        let module_id = Ident::create_local("M");
        let sibling_id = Ident::create_local("u");
        let type_id = Ident::create_local("t");

        let int_ty = ctx.new_predef_constr(crate::types::predef::path_int(), vec![]);
        let sibling_decl = TypeDeclaration {
            type_params: vec![],
            type_arity: 0,
            type_kind: TypeKind::TypeAbstract,
            type_private: PrivateFlag::Public,
            type_manifest: Some(int_ty),
            type_variance: vec![],
            type_newtype_level: None,
            type_loc: crate::types::DeclLoc::none(),
            type_attributes: vec![],
            type_immediate: false,
            type_representation: crate::types::TypeRepresentation::Boxed,
            type_shape: crate::types::ValueShape::Unstated,
            type_inlined_types: vec![],
            type_path: None,
        };
        let type_decl = TypeDeclaration {
            type_params: vec![],
            type_arity: 0,
            type_kind: TypeKind::TypeAbstract,
            type_private: PrivateFlag::Public,
            type_manifest: Some(ctx.new_constr(crate::types::Path::pident(sibling_id), vec![])),
            type_variance: vec![],
            type_newtype_level: None,
            type_loc: crate::types::DeclLoc::none(),
            type_attributes: vec![],
            type_immediate: false,
            type_representation: crate::types::TypeRepresentation::Boxed,
            type_shape: crate::types::ValueShape::Unstated,
            type_inlined_types: vec![],
            type_path: None,
        };

        env.add_module(
            module_id,
            ModuleDeclaration {
                md_type: ModuleType::MtySignature(std::sync::Arc::new(vec![
                    SignatureItem::SigType(
                        sibling_id,
                        std::sync::Arc::new(sibling_decl),
                        RecStatus::TrecNot,
                    ),
                    SignatureItem::SigType(
                        type_id,
                        std::sync::Arc::new(type_decl),
                        RecStatus::TrecNot,
                    ),
                ])),
                md_attributes: vec![],
                md_loc: crate::types::DeclLoc::none(),
                md_path: None,
            },
        );

        let queried_path =
            crate::types::Path::pdot(crate::types::Path::pident(module_id), "t".to_string());
        let (_, resolved_decl) =
            resolve_type_item_through_env(&ctx, &env, &queried_path, true).expect("resolve M.t");

        let resolved_manifest = resolved_decl.type_manifest.expect("resolved manifest");
        let resolved_manifest = ctx.repr(resolved_manifest);
        assert!(matches!(
            &*ctx.get_desc(resolved_manifest),
            TypeDesc::Tconstr { path, .. } if path.name() == "M.u"
        ));

        let module_decl = env.find_module("M").expect("module M");
        let ModuleType::MtySignature(sig_items) = &module_decl.md_type else {
            panic!("expected M to keep its original signature");
        };
        let Some((_, original_decl, _)) = sig_items.iter().find_map(|item| match item {
            SignatureItem::SigType(id, decl, rec_status) if id.name() == "t" => {
                Some((id, decl, rec_status))
            }
            _ => None,
        }) else {
            panic!("expected original type declaration for M.t");
        };
        let original_manifest = original_decl.type_manifest.expect("original manifest");
        let original_manifest = ctx.repr(original_manifest);
        assert!(matches!(
            &*ctx.get_desc(original_manifest),
            TypeDesc::Tconstr { path, .. } if matches!(path.view(), crate::types::path::PathView::Pident(id) if id.name() == "u")
        ));
    }

    #[test]
    fn ownership_lookup_keeps_cached_identity_and_owned_mutation_is_private() {
        use crate::types::decl::TypeDeclarationRef;
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let env = Env::empty();
        let parent = Path::pident(Ident::create_persistent("Ownership"));
        let path = Path::pdot(parent, "t");
        let manifest = ctx.new_generic_var(None);
        ctx.register_raw_module_sig(
            "Ownership",
            std::sync::Arc::new(vec![SignatureItem::SigType(
                Ident::create_local("t"),
                std::sync::Arc::new(manifest_decl(manifest, Some(path))),
                RecStatus::TrecNot,
            )]),
        );
        let before = ctx.type_expr_count();
        let first = lookup_type_decl_for_path(&ctx, &env, &path).expect("cold lookup");
        let second = lookup_type_decl_for_path(&ctx, &env, &path).expect("warm lookup");
        match (&first, &second) {
            (TypeDeclarationRef::Shared(a), TypeDeclarationRef::Shared(b)) => {
                assert!(std::sync::Arc::ptr_eq(a, b))
            }
            _ => panic!("persistent lookup should retain its cached declaration"),
        }
        assert_eq!(first.type_manifest, Some(manifest));
        assert_eq!(ctx.type_expr_count(), before);
        let mut owned = second.into_owned();
        owned.type_private = PrivateFlag::Private;
        owned.type_params.push(manifest);
        owned.type_manifest = None;
        assert_eq!(first.type_private, PrivateFlag::Public);
        assert!(first.type_params.is_empty());
        assert_eq!(first.type_manifest, Some(manifest));
        // The previous shallow container clone also shared TypeExprRef nodes.
        // Keep that sharing while independently owning writable metadata.
        assert_eq!(owned.type_params[0], manifest);
        ctx.set_desc(
            manifest,
            TypeDesc::Tvar(Some(crate::name::Name::new("shared"))),
        );
        assert!(
            matches!(&*ctx.borrow_desc(first.type_manifest.unwrap()), TypeDesc::Tvar(Some(name)) if name == "shared")
        );
    }

    #[test]
    fn ownership_live_result_allows_recursive_lookup() {
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let env = Env::empty();
        let parent = Path::pident(Ident::create_persistent("ProbeOwnership"));
        let manifest = ctx.new_generic_var(None);
        ctx.register_raw_module_sig(
            "ProbeOwnership",
            std::sync::Arc::new(vec![SignatureItem::SigType(
                Ident::create_local("t"),
                std::sync::Arc::new(manifest_decl(manifest, None)),
                RecStatus::TrecNot,
            )]),
        );
        let mut pers = None;
        let probe = super::super::typecore::lookup_type_in_resolved_path(
            &parent, "t", &env, &mut pers, &ctx,
        )
        .expect("probe");
        let path = Path::pdot(parent, "t");
        let first = lookup_type_decl_for_path(&ctx, &env, &path).expect("real lookup");
        assert!(
            ctx.find_resolved_module_type(env.scope_id(), &parent, "t")
                .is_some()
        );
        let second = lookup_type_decl_for_path(&ctx, &env, &path)
            .expect("lookup while previous result is live");
        assert_eq!(first.type_manifest, second.type_manifest);
        assert_eq!(probe.2.type_manifest, first.type_manifest);
    }

    #[test]
    fn ownership_into_owned_moves_unique_storage_and_copies_shared_containers() {
        use crate::types::decl::TypeDeclarationRef;
        let ctx = TypeContext::new(std::sync::Arc::new(IdGenerator::new()));
        let manifest = ctx.new_generic_var(None);
        let mut decl = manifest_decl(manifest, None);
        decl.type_params.push(manifest);
        let data = decl.type_params.as_ptr();
        let unique = TypeDeclarationRef::Shared(std::sync::Arc::new(decl)).into_owned();
        assert_eq!(data, unique.type_params.as_ptr());
        let shared = std::sync::Arc::new(unique);
        let mut copied = TypeDeclarationRef::Shared(shared.clone()).into_owned();
        assert_ne!(shared.type_params.as_ptr(), copied.type_params.as_ptr());
        assert_eq!(shared.type_params, copied.type_params);
        copied.type_params.clear();
        assert_eq!(shared.type_params, vec![manifest]);
        let borrowed = TypeDeclarationRef::Borrowed(&shared).into_owned();
        assert_ne!(shared.type_params.as_ptr(), borrowed.type_params.as_ptr());
        let data = borrowed.type_params.as_ptr();
        let moved = TypeDeclarationRef::owned(borrowed).into_owned();
        assert_eq!(data, moved.type_params.as_ptr());
        assert!(std::mem::size_of::<TypeDeclarationRef<'_>>() <= 16);
    }
}
