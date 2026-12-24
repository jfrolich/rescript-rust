//! Per-thread persistent type store.
//!
//! OCaml's `persistent_structures` table (`compiler/ml/env.ml:669-678`)
//! shares loaded signatures within a compilation, but `Res_compmisc.init_path`
//! resets it between units (`compiler/core/res_compmisc.ml:35`). The units
//! themselves are internalized once per build into the world
//! (`types/world.rs`); this store keeps what one worker builds from them
//! (component views and their nodes). Each compilation isolates descriptor, level,
//! memo and row writes in `TypeContext` overlays; forced component binders and
//! substitution state remain unit-local, matching `initial_env`'s identifier
//! reset (`compiler/core/res_compmisc.ml:49`).
//!
//! References into the store carry `type_expr::STORE_REF_TAG`. The store is
//! `!Send` by construction and is only reached through the exclusive owned lease a
//! `TypeContext` takes at creation; no node or store is refcounted. Lazy
//! component caches and replay records use `Rc` to share ownership between
//! compilations on that worker; the process-wide type pool remains in `Arc`.
//!
//! Design: `projects/in-process-performance/THREAD_TYPE_STORE.md`.

use super::context::TypeNodes;
use super::type_expr::{AbbrevMemo, AbbrevMemoRef, RowField, RowFieldRef, TypeDesc, TypeExprRef};
use super::variant_runtime::{Layout, LayoutRef};
use crate::intern::StrIdx;
use std::cell::{Cell, RefCell};
use std::ops::Deref;
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicI32, AtomicU64, Ordering};

/// First node id handed out by a store. Compilation-local ids start at the
/// `IdGenerator` base and never reach this range in practice.
const STORE_TYPE_ID_BASE: i32 = 1 << 30;

/// Build generation. `begin_build` bumps it once per `rescript build`; a
/// worker whose store was filled during an earlier build (watch mode) drops
/// that store and starts empty, so no store outlives the build that published
/// the signatures it holds and long-running processes do not accumulate every
/// republished graph.
static BUILD_GENERATION: AtomicU64 = AtomicU64::new(0);

/// Start a new build: stores filled by earlier builds are discarded on their
/// next lease.
pub fn begin_build() {
    // It replaces the shared world under every other test of the process.
    #[cfg(test)]
    assert!(
        std::env::var_os(tests::OWN_PROCESS).is_some(),
        "a unit test begins a build in a process of its own"
    );
    BUILD_GENERATION.fetch_add(1, Ordering::SeqCst);
}

/// Drop what this thread keeps for later compilations: its type store, its
/// view-build scratch context and predefined environment (which hold the
/// shared world of the build that made them), its pooled arrays and tables,
/// its cache of interned names, its load paths and genType's path and
/// file-existence caches. The next compilation on the thread
/// starts as on a fresh one. A long-running process (`rescript watch`) runs
/// this on every worker once a build is done, so that idle workers do not
/// keep what the last build made; it must not run during a compilation.
pub fn release_worker_caches() {
    drop(THREAD_TYPE_STORE.with(|slot| slot.borrow_mut().take()));
    super::world::release_worker_state();
    super::context::release_first_node_arrays();
    super::type_expr::release_thread_pools();
    super::ctype::release_thread_pools();
    crate::name::release_thread_cache();
    super::type_marks::release_thread_pools();
    crate::gentype::main::release_thread_caches();
    crate::driver::release_thread_caches();
}

/// Drop the shared type world of the last build (its frozen type pool and
/// unit table) once no worker holds it (see [`release_worker_caches`]). The
/// next build creates its own anyway.
pub fn release_shared_world() {
    super::world::release_current();
}

/// Number of builds started with `begin_build` in this process (0 when none
/// has, e.g. a standalone `bsc` run).
pub fn build_generation() -> u64 {
    BUILD_GENERATION.load(Ordering::SeqCst)
}

/// First binder stamp handed out to identifiers created while building shared
/// store data. Compilation-local stamps restart per unit and stay far below
/// this range, so a shared binder can never be `Ident::same` as a local one.
const STORE_STAMP_BASE: i32 = crate::ident::STORE_STAMP_BASE;

/// Binder stamps of shared store data, unique across all workers of the
/// process (shared data never leaves its worker, but a unit's published
/// signature could mention one of these stamps).
static STORE_STAMP: AtomicI32 = AtomicI32::new(STORE_STAMP_BASE);

pub(crate) fn next_store_stamp() -> i32 {
    STORE_STAMP.fetch_add(1, Ordering::Relaxed) + 1
}

/// Shared dependency state for one worker thread.
pub(crate) struct ThreadTypeStore {
    /// The private store of a view build's scratch context: dropped with
    /// it, never kept as the worker's store.
    scratch: bool,
    types: TypeNodes,
    /// Initial memo values of store `Tconstr` nodes (always `Mnil` after
    /// internalization, like `compiler/ml/subst.ml:173-177` on save). Writes go
    /// to the reading compilation's overlay.
    abbrevs: RefCell<Vec<AbbrevMemo>>,
    row_fields: RefCell<Vec<Option<RowField>>>,
    type_lists: super::type_expr::TypePayloadPool,
    variant_layouts: RefCell<Vec<Layout>>,
    next_type_id: Cell<i32>,
    /// The `lbl_all` arrays built during store builds (`LabelArrayRef::store`).
    label_families: RefCell<Vec<Arc<Vec<crate::types::decl::LabelDescription>>>>,
    /// What this worker derived from each world view, by view id.
    view_tables: RefCell<Vec<Option<Rc<crate::types::env_lazy::ViewTables>>>>,
    generation: u64,
    /// The build's world; holding it keeps every frozen node this store's
    /// data refers to alive.
    world: Arc<super::world::World>,
    /// Locations of store-owned declarations and type labels
    /// (`DeclLocKind::Store` handles; see `types::decl_loc`).
    decl_locs: super::decl_loc::OwnedDeclLocs,
    decl_loc_owner: u32,
}

impl ThreadTypeStore {


    fn new() -> Self {
        Self::with_storage(
            TypeNodes::new(),
            super::type_expr::TypePayloadPool::with_tag(super::type_expr::STORE_REF_TAG),
            false,
        )
    }

    fn with_storage(
        types: TypeNodes,
        type_lists: super::type_expr::TypePayloadPool,
        scratch: bool,
    ) -> Self {
        let generation = BUILD_GENERATION.load(Ordering::SeqCst);
        ThreadTypeStore {
            scratch,
            types,
            abbrevs: RefCell::new(Vec::new()),
            row_fields: RefCell::new(Vec::new()),
            type_lists,
            variant_layouts: RefCell::new(Vec::new()),
            next_type_id: Cell::new(STORE_TYPE_ID_BASE),
            label_families: RefCell::new(Vec::new()),
            view_tables: RefCell::new(Vec::new()),
            generation,
            world: super::world::World::current(),
            decl_locs: Default::default(),
            decl_loc_owner: super::decl_loc::next_table_owner(),
        }
    }











    /// Store handle for a declaration location built into the store.
    pub(crate) fn intern_decl_loc(&self, loc: crate::location::Location) -> super::DeclLoc {
        if let Some(source) = super::DeclLoc::source(&loc) {
            return source;
        }
        super::DeclLoc::table(
            super::decl_loc::DeclLocKind::Store,
            self.decl_loc_owner,
            self.decl_locs.intern(loc),
        )
    }

    pub(crate) fn intern_decl_loc_with_identity(
        &self,
        loc: crate::location::Location,
        identity: super::decl_loc::LocationIdentity,
    ) -> super::DeclLoc {
        super::DeclLoc::table(
            super::decl_loc::DeclLocKind::Store,
            self.decl_loc_owner,
            self.decl_locs.intern_with_identity(loc, identity),
        )
    }

    /// Allocation identity of a location owned by this store.
    pub(crate) fn decl_loc_identity(
        &self,
        loc: super::DeclLoc,
    ) -> Option<super::decl_loc::LocationIdentity> {
        assert_eq!(loc.owner(), self.decl_loc_owner);
        self.decl_locs.identity(loc.index())
    }

    /// Import coordinates and allocation identities into a fresh namespace.
    pub(crate) fn import_portable_decl_locs<'a>(
        &self,
        table: &super::decl_loc::DeclLocTable,
        files: &'a dyn Fn(crate::intern::StrIdx) -> crate::intern::StrIdx,
        namespace: Option<u64>,
    ) -> super::decl_loc::DeclLocImport<'a> {
        let mut table = table.clone();
        let scopes = match namespace {
            Some(namespace) => table.remap_for_import_with(files, |scope| {
                super::variant_runtime::identity_in_namespace(namespace, scope)
            }),
            None => table.remap_for_import(files),
        };
        let (base, instances) = self.decl_locs.append_portable(&table);
        super::decl_loc::DeclLocImport {
            kind: super::decl_loc::DeclLocKind::Store,
            owner: self.decl_loc_owner,
            base,
            instances,
            files,
            scopes,
            namespace,
        }
    }

    /// The location of a store handle.
    pub(crate) fn decl_loc(&self, loc: super::DeclLoc) -> crate::location::Location {
        assert_eq!(
            loc.owner(),
            self.decl_loc_owner,
            "store declaration location resolved by another worker store"
        );
        self.decl_locs.get(loc.index())
    }

    /// The world of this store's build.
    #[inline]
    pub(crate) fn world(&self) -> &Arc<super::world::World> {
        &self.world
    }

    /// The frozen pool of this store's build.
    #[inline]
    pub(crate) fn shared_pool(&self) -> &super::shared_store::SharedTypePool {
        self.world.pool()
    }

    /// This worker's tables for `view`, created on first use. One read of
    /// a table indexed by the view's id.
    pub(crate) fn view_tables(
        &self,
        view: &crate::types::module_view::ModuleView,
    ) -> Rc<crate::types::env_lazy::ViewTables> {
        let index = view.id().index();
        let mut tables = self.view_tables.borrow_mut();
        if tables.len() <= index {
            tables.resize(index + 1, None);
        }
        tables[index]
            .get_or_insert_with(|| Rc::new(crate::types::env_lazy::ViewTables::new(view)))
            .clone()
    }

    /// Store a label array built during a store build; its index for
    /// `LabelArrayRef::store`.
    pub(crate) fn push_label_family(
        &self,
        labels: Arc<Vec<crate::types::decl::LabelDescription>>,
    ) -> usize {
        let mut families = self.label_families.borrow_mut();
        families.push(labels);
        families.len() - 1
    }

    pub(crate) fn label_family(
        &self,
        idx: usize,
    ) -> Option<Arc<Vec<crate::types::decl::LabelDescription>>> {
        self.label_families.borrow().get(idx).cloned()
    }

    pub(crate) fn label_family_count(&self) -> usize {
        self.label_families.borrow().len()
    }

    /// Intern a longident component name for a store node. Names live in
    /// the process-wide pool, so every compilation resolves them without
    /// copying the table into each exported signature.
    pub(crate) fn intern_longident_name(&self, name: &str) -> StrIdx {
        self.shared_pool().intern_longident_name(name)
    }

    /// The descriptor of store node `r` as written in the store.
    #[inline]
    pub(crate) fn desc(&self, r: TypeExprRef) -> TypeDesc {
        self.types.desc(r.store_index())
    }

    #[inline]
    pub(crate) fn level(&self, r: TypeExprRef) -> i32 {
        self.types.level(r.store_index())
    }

    /// Allocate a type list in the worker store.
    pub(crate) fn alloc_type_list(&self, items: &[TypeExprRef]) -> super::type_expr::TypeRefList {
        self.type_lists.alloc(items)
    }

    /// Store a `Tvariant` row in the worker store.
    pub(crate) fn alloc_row_desc(
        &self,
        row: super::type_expr::RowDesc,
    ) -> super::type_expr::RowDescRef {
        self.type_lists.alloc_row(row)
    }

    /// A copy of a worker-store row.
    pub(crate) fn row_desc(&self, row: super::type_expr::RowDescRef) -> super::type_expr::RowDesc {
        self.type_lists.get_row(row).clone()
    }

    /// Store `Tpackage` constraint names in the worker store.
    pub(crate) fn alloc_package_lids(
        &self,
        lids: Vec<crate::parser::longident::Longident>,
    ) -> super::type_expr::PackageLidsRef {
        self.type_lists.alloc_lids(lids)
    }

    /// A copy of worker-store `Tpackage` constraint names.
    pub(crate) fn package_lids(
        &self,
        lids: super::type_expr::PackageLidsRef,
    ) -> Vec<crate::parser::longident::Longident> {
        self.type_lists.get_lids(lids).to_vec()
    }

    /// Allocate an arrow parameter list in the worker store.
    pub(crate) fn alloc_type_args(
        &self,
        args: &[super::type_expr::TypeArg],
    ) -> super::type_expr::TypeArgList {
        self.type_lists.alloc_args(args)
    }

    /// The parameters of a worker-store arrow parameter list.
    pub(crate) fn type_args(
        &self,
        list: super::type_expr::TypeArgList,
    ) -> super::type_expr::TypeArgSlice<'_> {
        self.type_lists.get_args(list)
    }

    /// The elements of a worker-store type list.
    pub(crate) fn type_list(
        &self,
        list: super::type_expr::TypeRefList,
    ) -> super::type_expr::TypeSlice<'_> {
        self.type_lists.get(list)
    }

    pub(crate) fn type_count(&self) -> usize {
        self.types.len()
    }

    pub(crate) fn alloc_type(&self, desc: TypeDesc, level: i32) -> TypeExprRef {
        let id = self.next_type_id.get();
        self.next_type_id
            .set(id.checked_add(1).expect("thread store type id exhausted"));
        TypeExprRef::from_store_index(self.types.push(desc, level, id))
    }

    /// Write the descriptor of a store node that is still being built by the
    /// current compilation (see `TypeContext::build_in_store`).
    pub(crate) fn set_desc_backing(&self, r: TypeExprRef, desc: TypeDesc) {
        self.types.set_desc(r.store_index(), desc);
    }

    /// Write the level of a store node that is still being built.
    pub(crate) fn set_level_backing(&self, r: TypeExprRef, level: i32) {
        self.types.set_level(r.store_index(), level);
    }

    pub(crate) fn abbrev_count(&self) -> usize {
        self.abbrevs.borrow().len()
    }

    pub(crate) fn row_field_count(&self) -> usize {
        self.row_fields.borrow().len()
    }

    /// Write a store row-field cell that is still being built.
    pub(crate) fn set_row_field_backing(&self, rf: RowFieldRef, field: Option<RowField>) {
        self.row_fields.borrow_mut()[rf.store_index()] = field;
    }

    /// Write a memo cell owned by the active store build.
    pub(crate) fn set_abbrev_backing(&self, memo: AbbrevMemoRef, value: AbbrevMemo) {
        self.abbrevs.borrow_mut()[memo.store_index()] = value;
    }

    /// Apply `f` to a store memo cell without copying it.
    pub(crate) fn with_abbrev<R>(
        &self,
        memo: AbbrevMemoRef,
        f: impl FnOnce(&AbbrevMemo) -> R,
    ) -> R {
        match self.abbrevs.borrow().get(memo.store_index()) {
            Some(value) => f(value),
            None => f(&AbbrevMemo::Mnil),
        }
    }

    pub(crate) fn abbrev(&self, memo: AbbrevMemoRef) -> AbbrevMemo {
        self.abbrevs
            .borrow()
            .get(memo.store_index())
            .cloned()
            .unwrap_or(AbbrevMemo::Mnil)
    }

    pub(crate) fn alloc_abbrev(&self, memo: AbbrevMemo) -> AbbrevMemoRef {
        let mut abbrevs = self.abbrevs.borrow_mut();
        let idx = abbrevs.len();
        abbrevs.push(memo);
        AbbrevMemoRef::from_store_index(idx)
    }

    pub(crate) fn row_field(&self, rf: RowFieldRef) -> Option<RowField> {
        self.row_fields
            .borrow()
            .get(rf.store_index())
            .cloned()
            .flatten()
    }

    pub(crate) fn alloc_row_field(&self, field: Option<RowField>) -> RowFieldRef {
        let mut row_fields = self.row_fields.borrow_mut();
        let idx = row_fields.len();
        row_fields.push(field);
        RowFieldRef::from_store_index(idx)
    }

    pub(crate) fn with_variant_layout<R>(
        &self,
        layout_ref: LayoutRef,
        read: impl FnOnce(&Layout) -> R,
    ) -> R {
        let layouts = self.variant_layouts.borrow();
        let Some(layout) = layouts.get(layout_ref.store_index()) else {
            panic!("variant layout reference belongs to another thread store")
        };
        read(layout)
    }

    pub(crate) fn alloc_complete_variant_layout(&self, layout: Layout) -> LayoutRef {
        let mut layouts = self.variant_layouts.borrow_mut();
        let idx = layouts.len();
        layouts.push(layout);
        LayoutRef::from_store_index(idx)
    }
}

thread_local! {
    /// Depth of `TypeContext::build_in_store` on this thread, so lazily built
    /// structures can record at construction whether they are store-resident.
    static STORE_BUILD_ACTIVE: Cell<u32> = const { Cell::new(0) };
}

pub(crate) fn store_build_active() -> bool {
    STORE_BUILD_ACTIVE.with(|depth| depth.get() != 0)
}

pub(crate) fn set_store_build_depth(depth: u32) {
    STORE_BUILD_ACTIVE.with(|active| active.set(depth));
}

thread_local! {
    static THREAD_TYPE_STORE: RefCell<Option<Box<ThreadTypeStore>>> = const { RefCell::new(None) };
}

/// Exclusive ownership during a compilation. Nested contexts get a separate
/// store, so level marking cannot leak into another live compilation. Returning
/// the store to the worker slot avoids reference counting and arena teardown.
pub(crate) struct StoreLease(Option<Box<ThreadTypeStore>>);

impl Deref for StoreLease {
    type Target = ThreadTypeStore;

    fn deref(&self) -> &ThreadTypeStore {
        self.0.as_deref().expect("live store lease")
    }
}

impl Drop for StoreLease {
    fn drop(&mut self) {
        // A panic may leave a mark traversal unfinished. Do not reuse its graph.
        if !std::thread::panicking() && !self.scratch {
            let store = self.0.take();
            // TLS may already be gone during thread shutdown.
            let _returned = THREAD_TYPE_STORE.try_with(|slot| slot.replace(store));
        }
    }
}

/// `RESCRIPT_FRESH_STORE=1` gives every compilation an empty store, so the
/// store caches nothing across compilations: a build's output must not change
/// with it (checks that store builds are independent of compilation state).
fn fresh_store_per_compilation() -> bool {
    static FRESH: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FRESH.get_or_init(|| std::env::var_os("RESCRIPT_FRESH_STORE").is_some())
}

/// The private store of a view build's scratch context: empty, ladder-only
/// (no first array is initialised) and dropped with the context, so the
/// worker's own store, leased by the compilation that started the build,
/// is not replaced. One store is created per view build.
pub(crate) fn scratch() -> StoreLease {
    StoreLease(Some(Box::new(ThreadTypeStore::with_storage(
        TypeNodes::ladder_only(),
        super::type_expr::TypePayloadPool::ladder_only(super::type_expr::STORE_REF_TAG),
        true,
    ))))
}

pub(crate) fn current() -> StoreLease {
    let generation = BUILD_GENERATION.load(Ordering::SeqCst);
    let fresh = fresh_store_per_compilation();
    StoreLease(Some(THREAD_TYPE_STORE.with(
        |slot| match slot.borrow_mut().take() {
            Some(store) if store.generation == generation && !fresh => store,
            _ => Box::new(ThreadTypeStore::new()),
        },
    )))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::type_expr::GENERIC_LEVEL;

    /// Set in the process [`in_own_process`] starts.
    pub(super) const OWN_PROCESS: &str = "RESCRIPT_TEST_OWN_PROCESS";

    /// Run `body`, the body of the test `name`, in a process that runs no
    /// other test: the test starts this executable again with only itself.
    fn in_own_process(name: &str, body: impl FnOnce()) {
        if std::env::var_os(OWN_PROCESS).is_some() {
            return body();
        }
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", name, "--nocapture"])
            .env(OWN_PROCESS, "1")
            .output()
            .unwrap();
        let text = String::from_utf8_lossy(&output.stdout);
        let errors = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{text}{errors}");
        assert!(text.contains("1 passed"), "no test is named {name}: {text}");
    }

    #[test]
    fn store_lease_is_exclusive_and_reused() {
        // Isolate the worker slot from other unit tests on the harness thread.
        std::thread::spawn(|| {
            let outer = current();
            let outer_ty = outer.alloc_type(TypeDesc::Tnil, GENERIC_LEVEL);
            let nested = current();
            assert_eq!(nested.type_count(), 0);
            nested.alloc_type(TypeDesc::Tvar(None), GENERIC_LEVEL);
            assert!(matches!(outer.desc(outer_ty), TypeDesc::Tnil));
            drop(nested);
            drop(outer);
            let reused = current();
            assert_eq!(reused.type_count(), 1);
            assert!(matches!(reused.desc(outer_ty), TypeDesc::Tnil));
        })
        .join()
        .unwrap();
    }

    #[test]
    fn new_build_generation_discards_the_worker_store() {
        let name = concat!(
            "types::thread_store::tests::",
            "new_build_generation_discards_the_worker_store"
        );
        in_own_process(name, || {
            let lease = current();
            lease.alloc_type(TypeDesc::Tnil, GENERIC_LEVEL);
            drop(lease);
            assert_eq!(current().type_count(), 1);
            begin_build();
            assert_eq!(current().type_count(), 0);
        });
    }

    #[test]
    fn panicking_compilation_does_not_recycle_store() {
        std::thread::spawn(|| {
            let result = std::panic::catch_unwind(|| {
                let lease = current();
                lease.alloc_type(TypeDesc::Tnil, GENERIC_LEVEL);
                panic!("unfinished traversal");
            });
            assert!(result.is_err());
            assert_eq!(current().type_count(), 0);
        })
        .join()
        .unwrap();
    }
}
