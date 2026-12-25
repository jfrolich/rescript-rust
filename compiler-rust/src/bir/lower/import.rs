//! Dynamic imports and the awaited-unit fact used by flat make reads.
use super::*;
use crate::bir::{ImportId, VarSpan};
use crate::lambda::{
    LamLoc,
    lam_primitive::{ImportSource, Primitive},
};
use crate::types::external_ffi_types::{ExternalModuleName, ModuleBindName};

#[derive(Default)]
pub(super) struct Storage {
    /// Full serialized module identity has no handle until interning assigns one.
    index: hashbrown::HashTable<(u64, ImportId, u32, u32)>,
    keys: Vec<u8>,
    key: Vec<u8>,
    binding: String,
    flat: String,
    export: String,
    /// Persistent Ident stamps are external identities, not dense unit-local handles.
    resolved: std::collections::HashMap<Ident, Option<crate::bir::StrId>>,
    /// By import, whether the module was asked for (`State::note_asked`).
    asked: Vec<bool>,
    /// The same modules by name: a dynamic import has an import of its own.
    asked_names: std::collections::HashSet<Ident>,
    /// The entries of the module list that a runtime module and a module the
    /// source names share, both referenced: the kept one and the other
    /// (`State::modules`, `State::keep_first_named`).
    pub(super) shared: Vec<[ImportId; 2]>,
    /// The nodes `State::keep_first_named` has yet to pass.
    pending: Vec<crate::bir::NodeId>,
    /// Steps of `State::register` and `State::note_asked`.
    #[cfg(test)]
    steps: usize,
}

impl<B: super::js_stmt::JsStmt> State<'_, B> {
    /// M: is_awaited_unit / awaited_units. O(1), inspect two primitive headers
    /// at the binding on the existing walk; no second unit traversal.
    pub(super) fn record_awaited_unit(&mut self, var: VarId, value: NodeId) {
        let View::Prim {
            primitive,
            args: [import],
        } = self.source.view(value)
        else {
            return;
        };
        if !matches!(self.arena.primitive(primitive).primitive, Primitive::Pawait) {
            return;
        }
        let View::Prim { primitive, .. } = self.source.view(*import) else {
            return;
        };
        if matches!(&self.arena.primitive(primitive).primitive, Primitive::Pimport(source)
            if matches!(source.as_ref(), ImportSource::ImportModule { path, .. } if path.is_empty()))
        {
            self.awaited_units[var.index()] = true;
        }
    }

    /// X: static_index. O(name bytes): the name is interned;
    /// one plain member node.
    pub(super) fn member(&mut self, object: B::E, name: &str) -> B::E {
        let property = self.arena.intern_text(name);
        self.js.dot(&mut self.arena, object, property, crate::js_ir::arena::FieldPos::new(None), false)
    }

    /// X: import_of_path. O(path bytes), one global and one call.
    fn import_of_path(&mut self, text: crate::bir::StrId) -> B::E {
        let var = self.fresh_variable("import");
        self.arena.mark_js_global(var);
        self.idents[var.index()] = Ident::create_persistent("import");
        let callee = self.js.var(&mut self.arena, var);
        let path = self.js.str(&mut self.arena, text);
        let info = self.arena.js_info(crate::bir::JsPayload::Call(Default::default()));
        let mark = self.js.mark();
        self.js.push(path);
        self.js.call(&mut self.arena, callee, mark, info)
    }

    /// X: wrap_then_path. O(path segments + spelling bytes). The callback
    /// owns one parameter and a linear member chain, with no subtree copy.
    fn wrap_then_path<'a>(&mut self, import: B::E, path: impl IntoIterator<Item = &'a str>) -> B::E {
        // `import` stays outside the callback: nothing is adopted.
        super::names::open(&mut self.arena);
        let param = self.fresh_variable("m");
        let mut value = self.js.var(&mut self.arena, param);
        for segment in path {
            self.primitive_steps += 1;
            value = self.member(value, segment);
        }
        let ret = self.js.return_(&mut self.arena, value);
        let body = self.js.list(&mut self.arena, 1, std::iter::once(ret));
        let header = self.arena.function_header(
            VarSpan {
                start: param.0,
                len: 1,
            },
            Default::default(),
            LamLoc::NONE,
        );
        let callback = self.js.function(&mut self.arena, header, body);
        super::names::close(&mut self.arena, header);
        let then = self.member(import, "then");
        let info = self.arena.js_info(crate::bir::JsPayload::Call(Default::default()));
        let mark = self.js.mark();
        self.js.push(callback);
        self.js.call(&mut self.arena, then, mark, info)
    }

    /// X:581 external_module_id. O(bundle/hint bytes) on first encounter,
    /// then a dense lookup by interned bundle and default-import bit. All
    /// static and dynamic references share this binding table.
    pub(super) fn external_module(
        &mut self,
        external: &ExternalModuleName,
        default: bool,
        dynamic: bool,
    ) -> ImportId {
        self.external_module_parts(
            &external.bundle,
            &external.module_bind_name,
            external.import_attributes.as_deref(),
            default,
            dynamic,
        )
    }

    /// O(bundle/hint/attribute bytes) for new module metadata; spelling is borrowed.
    pub(super) fn external_module_parts(
        &mut self,
        bundle: &str,
        hint: &ModuleBindName,
        attributes: Option<&[(String, String)]>,
        default: bool,
        dynamic: bool,
    ) -> ImportId {
        let bundle_id = self.arena.intern_text(bundle);

        if self.external_bindings.len() <= bundle_id.index() {
            self.external_bindings
                .resize(bundle_id.index() + 1, [None; 2]);
        }
        let known = self.external_bindings[bundle_id.index()][usize::from(default)];
        let var = match known {
            Some(var) => var,
            None => {
                let mut name = std::mem::take(&mut self.import_storage.binding);
                external_binding_name_into(bundle, hint, &mut name);
                let var = self.fresh_variable(&name);
                name.clear(); self.import_storage.binding = name;
                self.external_bindings[bundle_id.index()][usize::from(default)] = Some(var);
                var
            }
        };
        let id = self.idents[var.index()];
        let mut key = std::mem::take(&mut self.import_storage.key);
        crate::binser::to_vec_reuse(&(id, bundle, attributes, default, dynamic), &mut key).expect("external module key");
        let hash = std::hash::BuildHasher::hash_one(&self.arena.pools.hash_builder, &key);
        let result = if let Some(&(_, module, _, _)) = self.import_storage.index.find(hash, |&(_, _, start, len)| {
            self.import_storage.keys[start as usize..(start + len) as usize] == key
        }) { module } else {
            let module = crate::js_ir::ModuleId {
                id,
                kind: crate::js_ir::Kind::External {
                    name: bundle.to_owned(), default,
                    import_attributes: attributes.map(|entries| crate::js_ir::op::ImportAttributes { entries: entries.to_vec() }),
                },
                dynamic_import: dynamic,
            };
            let module = self.add_import_module(module);
            let start = self.import_storage.keys.len() as u32;
            self.import_storage.keys.extend_from_slice(&key);
            self.import_storage.index.insert_unique(hash, (hash, module, start, key.len() as u32), |entry| entry.0);
            module
        };
        key.clear(); self.import_storage.key = key;
        if known.is_none() {
            // compiler/core/lam_compile_env.ml:65-95: the first reference
            // registers the module, which is imported also when unused.
            self.registered_modules.push(result);
        }
        result
    }

    /// `cmj_table_of_module_id ~dynamic_import:false` (lam_compile_env.ml:
    /// 91-100): the exports of `module` are read. The first time registers it,
    /// unless a dynamic import did before. O(1), with a hash of the name only
    /// the first time.
    pub(super) fn note_asked(&mut self, module: ImportId) {
        #[cfg(test)]
        {
            self.import_storage.steps += 1;
        }
        let asked = &mut self.import_storage.asked;
        if asked.len() <= module.index() {
            asked.resize(self.arena.pools.j_modules.len(), false);
        }
        if !std::mem::replace(&mut asked[module.index()], true) {
            let id = self.arena.pools.j_modules[module.index()].id;
            self.import_storage.asked_names.insert(id);
            if !self.import_storage.resolved.contains_key(&id) {
                self.registered_modules.push(module);
            }
        }
    }

    /// Register `modules` that something else than the lowering asked for: the
    /// passes, before it, and the source, after it. An earlier entry of a
    /// module stays the one that counts. One step per module and one per
    /// module the unit has so far; nothing without `modules`.
    pub(super) fn register<'m>(&mut self, modules: impl IntoIterator<Item = &'m crate::js_ir::ModuleId>) {
        let mut modules = modules.into_iter().peekable();
        if modules.peek().is_none() {
            return;
        }
        // By name and by whether the compiler asks for it: a module of the
        // unit's own can have the name of a runtime module.
        let key = |module: &crate::js_ir::ModuleId| (module.id, matches!(module.kind, crate::js_ir::Kind::Runtime));
        let mut known: std::collections::HashMap<(Ident, bool), ImportId> = self.arena.pools.j_modules.iter()
            .enumerate()
            .map(|(at, module)| (key(module), ImportId(at as u32)))
            .collect();
        #[cfg(test)]
        {
            self.import_storage.steps += known.len();
        }
        for module in modules {
            let import = *known.entry(key(module)).or_insert_with(|| self.add_import_module(module.clone()));
            self.note_asked(import);
        }
    }

    /// Of two entries that are one file, the module as the source names it and
    /// as the compiler asks for it, the one the program refers to first stays
    /// in the list `modules` (js_fold_basic.ml:31-49 adds to a set that keeps
    /// the first). They print alike, under the name the replay gave, but a
    /// runtime module counts as pure and any other as its `.cmj` says
    /// (lam_compile_env.ml:131-145); the ones the compiler asks for are pure.
    ///
    /// Cost: nothing in a unit without such a pair (`Storage::shared`); per
    /// pair, one step per node of the finished program up to the first
    /// reference, and one per imported module when the entry changes.
    pub(super) fn keep_first_named(&mut self, root: crate::bir::NodeId, modules: &mut [ImportId], printed: &mut crate::emit::Printed) {
        for at in 0..self.import_storage.shared.len() {
            let [kept, other] = self.import_storage.shared[at];
            if self.first_named(root, kept) == self.arena.pools.j_modules[kept.index()].kind {
                continue;
            }
            *modules.iter_mut().find(|import| **import == kept).expect("the kept entry is in the list") = other;
            printed.modules[other.index()] = printed.modules[kept.index()];
            for import in &mut self.arena.js_scope.as_mut().expect("lowering scope").printed_import {
                if *import == kept {
                    *import = other;
                }
            }
        }
        self.import_storage.shared.clear();
    }

    /// The kind of the first static reference in the program `root` to a module
    /// of the name of `import`, itself no external module, in the order it is
    /// printed in; `Some(value)` is one to `Primitive_option`
    /// (js_fold_basic.ml:44). Cost: one step per node up to it.
    fn first_named(&mut self, root: crate::bir::NodeId, import: ImportId) -> crate::js_ir::Kind {
        use crate::js_ir::Kind;
        let id = self.arena.pools.j_modules[import.index()].id;
        let is_option = id.name() == "Primitive_option";
        let mut pending = std::mem::take(&mut self.import_storage.pending);
        pending.push(root);
        let found = loop {
            let node = pending.pop().expect("both entries are referenced");
            #[cfg(test)]
            {
                self.import_storage.steps += 1;
            }
            let view = self.arena.view(node);
            match view {
                crate::bir::View::JQualified { module, .. } => {
                    let module = &self.arena.pools.j_modules[module.index()];
                    if module.id == id && !module.dynamic_import && !matches!(module.kind, Kind::External { .. }) {
                        break module.kind.clone();
                    }
                }
                crate::bir::View::JOptional { .. } if is_option && self.arena.nodes[node.index()].aux() == 0 => break Kind::Runtime,
                _ => {}
            }
            pending.extend((0..view.child_count()).rev().map(|child| view.child_at(child)));
        };
        pending.clear();
        self.import_storage.pending = pending;
        found
    }

    /// Register the modules that the source names, after every module that was
    /// asked for. Cost: `register`'s.
    pub(super) fn register_mentioned(&mut self, modules: Option<&ahash::AHashSet<crate::js_ir::ModuleId>>) {
        self.asked_modules = self.registered_modules.len();
        self.register(modules.into_iter().flatten());
    }

    /// X: external_module_id / compile_import. O(1) amortized plus module
    /// spelling bytes; source imports and J module metadata stay index-aligned.
    pub(super) fn add_import_module(&mut self, module: crate::js_ir::ModuleId) -> ImportId {
        let id = ImportId(self.arena.pools.imports.len() as u32);
        let path = self.arena.intern_text(module.id.name());
        self.arena.pools.imports.push(crate::bir::Import {
            name: module.id.name_atom(),
            path,
        });
        self.arena.pools.j_modules.push(module);
        self.module_constants.push(ModuleConstants::Unread);
        id
    }

    /// X: compile_import. O(module inventory + path segments + spelling bytes).
    /// Invalid paths yield undefined as in the legacy emitter; diagnostics are
    /// still emitted by the legacy side of the shared check-mode pipeline.
    pub(super) fn compile_import(&mut self, source: &ImportSource) -> B::E {
        match source {
            ImportSource::ImportModule { module_, path } => {
                let resolved = if let Some(&cached) = self.import_storage.resolved.get(module_) { cached } else {
                    let module = crate::js_ir::ModuleId { id: *module_, kind: crate::js_ir::Kind::Ml, dynamic_import: true };
                    let resolved = self.resolver.and_then(|r| r.resolve_module_path(&module));
                    let resolved = resolved.map(|path| self.arena.intern_text(&path));
                    let module = self.add_import_module(module);
                    if !self.import_storage.asked_names.contains(module_) {
                        self.registered_modules.push(module);
                    }
                    self.import_storage.resolved.insert(*module_, resolved);
                    resolved
                };
                let Some(resolved) = resolved else { return self.js.undefined(&mut self.arena, false) };
                let import = self.import_of_path(resolved);
                if path.is_empty() { return import; }
                let mut flat = std::mem::take(&mut self.import_storage.flat);
                let mut export = std::mem::take(&mut self.import_storage.export);
                let name = match path.as_slice() {
                    [name] => Some(name.as_str()),
                    [_, _, ..] if path.last().is_some_and(|last| last == "make") => {
                        super::flat_export_name_into(path.iter().map(String::as_str), &mut flat);
                        Some(flat.as_str())
                    }
                    _ => None,
                };
                let result = if let Some(name) = name {
                    if name == "default" { export.push_str(name); }
                    else { crate::js_ir::printer::convert_ident_into(name, &mut export); }
                    self.wrap_then_path(import, std::iter::once(export.as_str()))
                } else {
                    self.js.release(&mut self.arena, import);
                    self.js.undefined(&mut self.arena, false)
                };
                flat.clear(); export.clear(); self.import_storage.flat = flat; self.import_storage.export = export;
                result
            }
            ImportSource::ImportExternal { module_, path } => {
                self.external_module(module_, path.as_slice() == ["default"], true);
                let bundle = self.arena.intern_text(&module_.bundle);
                let import = self.import_of_path(bundle);
                if path.is_empty() {
                    import
                } else {
                    self.wrap_then_path(import, path.iter().map(String::as_str))
                }
            }
        }
    }
}

/// X: external_module_ident_name / js_id_name_of_hint_name / collect_start /
/// collect_next. O(hint bytes); one output string per distinct module binding.
fn external_binding_name_into(name: &str, hint: &ModuleBindName, result: &mut String) {
    /// Cost: O(B): decodes the first character, appends its ASCII uppercase form and copies
    /// the remaining B bytes to the caller buffer.
    fn capitalize(s: &str, result: &mut String) {
        let mut chars = s.chars();
        if let Some(c) = chars.next() { result.push(c.to_ascii_uppercase()); result.push_str(chars.as_str()); }
    }
    result.clear();
    if let ModuleBindName::PhintName(hint) = hint { capitalize(hint, result); return; }
    let offset = name.rfind('/').map_or(0, |i| i + 1);
    let suffix = &name[offset..];
    if suffix.as_bytes().first().is_some_and(u8::is_ascii_alphabetic)
        && suffix.bytes().skip(1).all(|c| c.is_ascii_alphanumeric() || c == b'_') {
        capitalize(suffix, result); return;
    }
    let mut start = true;
    for c in suffix.bytes() {
        if start {
            if c.is_ascii_alphabetic() { result.push((c as char).to_ascii_uppercase()); start = false; }
        } else if c.is_ascii_alphanumeric() || c == b'_' { result.push(c as char); }
        else if c == b'.' || c == b'-' { start = true; }
    }
    if result.is_empty() { if offset == 0 { result.push_str(name); } else { capitalize(name, result); } }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ident::IdentFlags;
    use crate::lambda::{FieldDbgInfo, arena::LamArena};

    #[test]
    fn import_module_and_value_paths_all_continuations() {
        for path in [
            vec![],
            vec!["value".into()],
            vec!["A".into(), "make".into()],
        ] {
            let mut a = LamArena::new();
            let source = ImportSource::ImportExternal {
                module_: ExternalModuleName {
                    bundle: "example".into(),
                    module_bind_name: ModuleBindName::PhintNothing,
                    import_attributes: None,
                },
                path,
            };
            let root = a.prim_raw(Primitive::Pimport(Box::new(source)), &[], LamLoc::NONE);
            super::super::oracle_tests::compare(a, root);
        }
    }

    #[test]
    fn resolved_module_and_flat_value_imports_match_legacy() {
        let resolver = crate::js_ir::ModulePathResolver::from_compile_options(
            None, None, None, None, None, None, false,
        );
        for path in [
            vec![],
            vec!["default".into()],
            vec!["A".into(), "make".into()],
            vec!["A".into(), "invalid".into()],
        ] {
            let mut a = LamArena::new();
            let source = ImportSource::ImportModule {
                module_: Ident::create_persistent("Other"),
                path,
            };
            let root = a.prim_raw(Primitive::Pimport(Box::new(source)), &[], LamLoc::NONE);
            super::super::oracle_tests::compare_with_resolver(a, root, Some(&resolver));
        }
    }

    #[test]
    fn external_metadata_identity_includes_attributes_and_import_flags() {
        let mut a = LamArena::new(); let root = a.const_(crate::lambda::lam_constant::Constant::JsNull);
        let mut state = State::new(crate::bir::bridge::import_lambda(&a, root).unwrap());
        let attrs = [("type".into(), "json".into())];
        let first = state.external_module_parts("example", &ModuleBindName::PhintNothing, Some(&attrs), false, true);
        let repeated = state.external_module_parts("example", &ModuleBindName::PhintName("ignoredLaterHint".into()), Some(&attrs), false, true);
        assert_eq!(first, repeated);
        for (attributes, default, dynamic) in [(None, false, true), (Some(&attrs[..]), true, true), (Some(&attrs[..]), false, false)] {
            let other = state.external_module_parts("example", &ModuleBindName::PhintNothing, attributes, default, dynamic);
            assert_ne!(first, other);
        }
    }

    #[test]
    fn unusual_external_binding_spellings_match_legacy() {
        for bundle in ["foo-bar.js", "@scope/123", "123", "é"] {
            for hint in [ModuleBindName::PhintNothing, ModuleBindName::PhintName("éxample".into())] {
                let mut a = LamArena::new();
                let root = a.prim_raw(Primitive::Pimport(Box::new(ImportSource::ImportExternal {
                    module_: ExternalModuleName { bundle: bundle.into(), module_bind_name: hint, import_attributes: None }, path: vec![],
                })), &[], LamLoc::NONE);
                super::super::oracle_tests::compare(a, root);
            }
        }
    }

    #[test]
    fn ten_thousand_imports_share_metadata_without_allocations() {
        for external in [true, false] {
            let mut resolver = crate::js_ir::ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
            resolver.set_module_path_override("Other", "./Other.res.js".into());
            let source = if external { ImportSource::ImportExternal {
                module_: ExternalModuleName { bundle: "@scope/strange-module.json".into(), module_bind_name: ModuleBindName::PhintNothing,
                    import_attributes: Some(vec![("type".into(), "json".into())]) }, path: vec!["one".into(), "two".into()],
            } } else { ImportSource::ImportModule { module_: Ident::create_persistent("Other"), path: vec!["Inner-Name".into(), "make".into()] } };
            let mut a = LamArena::new();
            let imports: Vec<_> = (0..10_000).map(|_| a.prim_raw(Primitive::Pimport(Box::new(source.clone())), &[], LamLoc::NONE)).collect();
            let root = a.prim_raw(Primitive::Pmakearray, &imports, LamLoc::NONE);
            let input = crate::bir::bridge::import_lambda(&a, root).unwrap(); let root = input.root;
            let mut state = State::new(input); state.resolver = Some(&resolver);
            let run = |s: &mut State<'_>| {
                let out = s.probe(Cx::returning(), root).unwrap(); let out = s.realize(Cx::returning(), out);
                for node in s.statements.statements(out.stmts) { s.arena.release(node); }
                if let Some(value) = out.value { s.arena.release(crate::bir::lower::out::row(value)); }
                s.statements.kill(out.stmts);
            };
            let lists = state.arena.lists.storage_shape().0; let funcs = state.arena.vars.funcs.len();
            let attrs = state.arena.pools.attrs.len(); let infos = state.arena.pools.js.len();
            run(&mut state);
            // A module is registered once, at its first reference.
            assert_eq!(state.registered_modules.len(), 1);
            state.arena.lists.reserve_test_growth(state.arena.lists.storage_shape().0 - lists);
            state.arena.vars.funcs.reserve(state.arena.vars.funcs.len() - funcs);
            state.arena.func_owners.reserve(state.arena.vars.funcs.len() - funcs);
            state.arena.pools.attrs.reserve(state.arena.pools.attrs.len() - attrs);
            state.arena.pools.js.reserve(state.arena.pools.js.len() - infos);
            state.arena.vars.j_origin.reserve(20_000); state.arena.vars.name.reserve(20_000);
            state.arena.vars.order.reserve(20_000); state.arena.vars.flags.reserve(20_000);
            state.arena.vars.uses.reserve(20_000); state.arena.vars.binder.reserve(20_000);
            state.arena.vars.fact.reserve(20_000); state.arena.vars.printed.reserve(20_000);
            state.arena.capture_binders.reserve(20_000); state.arena.bulk_binders.reserve(20_000);
            state.arena.js_scope.as_mut().unwrap().uses.reserve(20_000); state.idents.reserve(20_000);
            state.free.reserve_repeat();
        state.arena.js_scope.as_mut().unwrap().reserve_repeat();
            let capacities = |s: &State<'_>| [s.arena.nodes.capacity(), s.arena.parents.capacity(), s.arena.free_nodes.capacity(),
                s.arena.release_stack.capacity(), s.arena.lists.storage_shape().1, s.arena.vars.funcs.capacity(),
                s.arena.func_owners.capacity(), s.arena.pools.attrs.capacity(), s.arena.pools.js.capacity(),
                s.arena.pools.j_modules.capacity(), s.arena.pools.imports.capacity(), s.external_bindings.capacity(),
                s.import_storage.index.capacity(), s.import_storage.keys.capacity(), s.import_storage.key.capacity(),
                s.import_storage.binding.capacity(), s.import_storage.flat.capacity(), s.import_storage.export.capacity(), s.import_storage.resolved.capacity(),
                s.registered_modules.capacity(), s.idents.capacity(), s.arena.js_scope.as_ref().unwrap().uses.capacity(),
                s.arena.vars.j_origin.capacity(), s.arena.vars.name.capacity(), s.arena.vars.order.capacity(), s.arena.vars.flags.capacity(),
                s.arena.vars.uses.capacity(), s.arena.vars.binder.capacity(), s.arena.vars.fact.capacity(), s.arena.vars.printed.capacity(),
                s.arena.capture_binders.capacity(), s.arena.bulk_binders.capacity(), s.argument_outputs.capacity(), s.argument_values.capacity(),
                s.traversal.work.capacity(), s.traversal.values.capacity(), s.traversal.children.capacity()];
            let before = capacities(&state); let free = state.free.capacities(); let stmts = state.statements.capacities();
            let visits = state.source_steps; let primitives = state.primitive_steps;
            let scope_before = state.arena.js_scope.as_ref().unwrap().capacities();
        let allocations = allocation_counter::measure(|| run(&mut state));
        assert_eq!(state.arena.js_scope.as_ref().unwrap().capacities(), scope_before);
            assert_eq!(allocations.count_total, 0, "external={external} {allocations:?}");
            assert_eq!(capacities(&state), before); assert_eq!(state.free.capacities(), free); assert_eq!(state.statements.capacities(), stmts);
            assert_eq!(state.source_steps - visits, 10_001);
            assert_eq!(state.primitive_steps - primitives, if external { 40_001 } else { 30_001 });
            assert_eq!(state.registered_modules.len(), 1);
            assert!(state.import_storage.key.is_empty() && state.import_storage.binding.is_empty() && state.import_storage.flat.is_empty() && state.import_storage.export.is_empty());
        }
    }

    /// The first to ask for a module decides whether its import is static
    /// (compiler/core/lam_compile_env.ml:86-100), a pass before the lowering
    /// included. The module is `M`, and `x` a member of it whose value is
    /// dropped, or the function of a call in a function that is dropped.
    #[test]
    fn the_first_to_ask_for_a_module_decides_how_it_is_imported() {
        use crate::lambda::lam_compat::FieldDbgInfo;
        let id = Ident::create_persistent("M");
        let of_passes = [crate::js_ir::ModuleId { id, kind: crate::js_ir::Kind::Ml, dynamic_import: false }];
        let orders = [(true, &[][..], false), (false, &[], true), (false, &of_passes, false), (true, &of_passes, false)];
        for (called, (member_first, registered, dynamic)) in [false, true].into_iter().flat_map(|called| orders.map(|order| (called, order))) {
            let mut resolver = crate::js_ir::ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
            resolver.set_module_path_override("M", "./M.res.js".into());
            let mut a = LamArena::new();
            let module = a.global_module(id);
            let mut member = a.prim_raw(Primitive::Pfield(0, FieldDbgInfo::Module { name: "x".into() }), &[module], LamLoc::NONE);
            if called {
                let argument = a.unit();
                let call = a.apply_raw(member, &[argument], crate::lambda::ApInfo { loc: LamLoc::NONE, status: crate::lambda::ApplyStatus::Na });
                member = a.function_(1, &[Ident::new("p", 7, crate::ident::IdentFlags::NONE)], call, Default::default(), LamLoc::NONE);
            }
            let import = a.prim_raw(Primitive::Pimport(Box::new(ImportSource::ImportModule { module_: id, path: vec!["y".into()] })), &[], LamLoc::NONE);
            let (first, second) = if member_first { (member, import) } else { (import, member) };
            let (again, end) = (a.prim_raw(Primitive::Pimport(Box::new(ImportSource::ImportModule { module_: id, path: vec![] })), &[], LamLoc::NONE), a.unit());
            let rest = a.seq_raw(again, end);
            let rest = a.seq_raw(second, rest);
            let root = a.seq_raw(first, rest);
            let input = crate::bir::bridge::import_for_lowering(&a, root).0.unwrap();
            let lowered = crate::bir::lower::lower_with(input, crate::bir::lower::Options { resolver: Some(&resolver), registered, ..Default::default() }).unwrap();
            let found: Vec<_> = lowered.modules.iter().map(|import| &lowered.program.arena.pools.j_modules[import.index()]).map(|module| (module.id.name().to_owned(), module.dynamic_import)).collect();
            assert_eq!(found, [("M".to_owned(), dynamic)], "called={called} member_first={member_first} registered={}", registered.len());
        }
    }

    #[test]
    fn registering_a_module_takes_a_constant_number_of_steps() {
        let steps = |n: usize| {
            let mut a = LamArena::new();
            let root = a.unit();
            let input = crate::bir::bridge::import_for_lowering(&a, root).0.unwrap();
            let mut state: State<'_> = State::new(input.into_imported());
            let modules: Vec<_> = (0..n).map(|i| crate::js_ir::ModuleId {
                id: Ident::create_persistent(format!("M{i}")), kind: crate::js_ir::Kind::Ml, dynamic_import: false,
            }).collect();
            state.register(&modules);
            state.register(&modules);
            assert_eq!(state.registered_modules.len(), n);
            state.import_storage.steps
        };
        // Twice one step per module, and one per module known at the second.
        assert_eq!((steps(1_000), steps(10_000)), (3_000, 30_000));
    }

    /// A program ten thousand deep, to the left and to the right, with the
    /// first reference at the start (few steps) or at the end (one per node).
    #[test]
    fn the_first_reference_to_a_module_is_found_in_one_step_per_node_before_it() {
        use super::super::js::Js;
        use crate::js_ir::{Kind, ModuleId};
        let steps = |depth: usize, left: bool, early: bool| {
            let mut a = LamArena::new();
            let root = a.unit();
            let input = crate::bir::bridge::import_for_lowering(&a, root).0.unwrap();
            let mut state: State<'_> = State::new(input.into_imported());
            let id = Ident::create_persistent("M");
            let [own, runtime] = [Kind::Ml, Kind::Runtime].map(|kind| state.add_import_module(ModuleId { id, kind, dynamic_import: false }));
            let (first, last) = if early { (own, runtime) } else { (runtime, own) };
            let node = |state: &mut State<'_>, at: usize| {
                if at == 0 && early { state.js.qualified(&mut state.arena, first, None) }
                else if at + 1 == depth { state.js.qualified(&mut state.arena, if early { last } else { first }, None) }
                else { state.js.undefined(&mut state.arena, false) }
            };
            let order: Vec<usize> = if left { (0..depth).collect() } else { (0..depth).rev().collect() };
            let mut whole = node(&mut state, order[0]);
            for &at in &order[1..] {
                let next = node(&mut state, at);
                whole = if left { state.js.seq(&mut state.arena, whole, next) } else { state.js.seq(&mut state.arena, next, whole) };
            }
            let root = crate::bir::NodeId(state.js.id(&state.arena, crate::bir::j::rows::Rows::of(&whole)));
            let found = state.first_named(root, own);
            assert_eq!(found, if early { Kind::Ml } else { Kind::Runtime });
            state.js.release(&mut state.arena, whole);
            state.import_storage.steps
        };
        for depth in [1_000, 10_000] {
            assert_eq!(steps(depth, false, true), 2);
            assert_eq!(steps(depth, true, true), depth);
            assert_eq!(steps(depth, false, false), 2 * depth - 1);
            assert_eq!(steps(depth, true, false), 2 * depth - 1);
        }
    }

    /// `let _ = module(M: T)`: the source names `M` and nothing asks for it, so
    /// it is imported and its name is taken: a toplevel `M` is `M$1`. The
    /// lowering is asked with nothing of `M` left, with an `import` of `M`,
    /// whose entry comes first and is dynamic, and with a member of `M` that
    /// is read, which must not import it twice. A module without an effect is not
    /// imported.
    #[test]
    fn a_module_that_only_the_source_names_is_imported_once_and_takes_its_name() {
        use crate::lambda::lam_compat::{FieldDbgInfo, LetKind};
        let id = Ident::create_persistent("M");
        let mentioned = ahash::AHashSet::from([crate::js_ir::ModuleId { id, kind: crate::js_ir::Kind::Ml, dynamic_import: false }]);
        for (form, name) in [("nothing", "M$1"), ("import", "M"), ("member", "M$1"), ("pure", "M")] {
            let mut env = crate::cmi::PersistentEnv::new();
            env.register_in_memory_module("M", crate::cmi::persistent_env::InMemoryModuleInfo::new("M.res".into(), form == "pure", Default::default(), false));
            let mut resolver = crate::js_ir::ModulePathResolver::from_compile_options(None, None, None, None, None, Some(env), false);
            resolver.set_module_path_override("M", "./M.res.js".into());
            let mut a = LamArena::new();
            let value = match form {
                "nothing" | "pure" => a.unit(),
                "import" => a.prim_raw(Primitive::Pimport(Box::new(ImportSource::ImportModule { module_: id, path: vec![] })), &[], LamLoc::NONE),
                _ => {
                    let module = a.global_module(id);
                    a.prim_raw(Primitive::Pfield(0, FieldDbgInfo::Module { name: "x".into() }), &[module], LamLoc::NONE)
                }
            };
            let local = Ident::new("M", 1, crate::ident::IdentFlags::NONE);
            let read = a.var(local);
            let exports = a.prim_raw(Primitive::Pmakeblock(crate::lambda::lam_tag_info::TagInfo::ModuleExport(vec![local]), crate::lambda::lam_primitive::Mutable::Immutable), &[read], LamLoc::NONE);
            let root = a.let_(LetKind::Strict, local, value, exports);
            let input = crate::bir::bridge::import_for_lowering(&a, root).0.unwrap();
            let lowered = crate::bir::lower::lower_with(input, crate::bir::lower::Options { resolver: Some(&resolver), mentioned: Some(&mentioned), ..Default::default() }).unwrap();
            let modules = &lowered.program.arena.pools.j_modules;
            let named = |dynamic| lowered.modules.iter().filter(|import| modules[import.index()].id == id && modules[import.index()].dynamic_import == dynamic).count();
            assert_eq!((named(true), named(false)), match form { "pure" => (0, 0), "import" => (1, 0), _ => (0, 1) }, "{form}");
            let names: Vec<_> = lowered.program.arena.vars.printed.iter().flatten().map(|name| name.to_string()).collect();
            assert!(names.contains(&name.to_owned()), "{form}: {names:?}");
        }
    }

    #[test]
    fn ten_thousand_import_path_segments_are_linear() {
        let mut a = LamArena::new();
        let source = ImportSource::ImportExternal {
            module_: ExternalModuleName {
                bundle: "example".into(),
                module_bind_name: ModuleBindName::PhintNothing,
                import_attributes: None,
            },
            path: vec!["field".into(); 10_000],
        };
        let root = a.prim_raw(Primitive::Pimport(Box::new(source)), &[], LamLoc::NONE);
        let input = crate::bir::bridge::import_lambda(&a, root).unwrap();
        let root = input.root;
        let mut state = State::new(input);
        let out = state.probe(Cx::value(), root).unwrap();
        assert_eq!(state.source_steps, 1);
        assert_eq!(state.primitive_steps, 10_001);
        let lowered = state.complete(Cx::value(), out);
        assert_eq!(lowered.modules.len(), 1);
        lowered
            .program
            .arena
            .validate(Some(lowered.program.root))
            .unwrap();
    }

    #[test]
    fn awaited_unit_flat_make_and_invalid_import_match_legacy() {
        // No resolver: both lowerings emit undefined and the legacy side owns
        // the diagnostic. The syntactic awaited-unit fact still holds.
        for field in ["make", "other"] {
            let mut a = LamArena::new();
            let id = Ident::new("unit", 10, IdentFlags::NONE);
            let source = ImportSource::ImportModule {
                module_: Ident::create_persistent("Other"),
                path: vec![],
            };
            let import = a.prim_raw(Primitive::Pimport(Box::new(source)), &[], LamLoc::NONE);
            let value = a.prim_raw(Primitive::Pawait, &[import], LamLoc::NONE);
            let base = a.var(id);
            let inner = a.prim_raw(
                Primitive::Pfield(
                    0,
                    FieldDbgInfo::Module {
                        name: crate::name::Name::new("Inner"),
                    },
                ),
                &[base],
                LamLoc::NONE,
            );
            let body = a.prim_raw(
                Primitive::Pfield(
                    0,
                    FieldDbgInfo::Module {
                        name: crate::name::Name::new(field),
                    },
                ),
                &[inner],
                LamLoc::NONE,
            );
            let root = a.let_(LetKind::Strict, id, value, body);
            super::super::oracle_tests::compare(a, root);
        }
    }
}
