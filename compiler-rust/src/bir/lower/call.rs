//! H1: C:1144 compile_apply_call_inner, local application lowering.
use super::*;
use crate::bir::{ApplyId, Op};

/// C:1144 compile_apply_call_inner: operands saved before their single visit.
#[derive(Clone, Copy)]
pub(super) struct Call(pub u32);

/// One imported immutable body and its closed-parameter statistics.
#[derive(Clone, Copy)]
pub(super) struct InlineTemplate { function: NodeId, stats_start: u32, stats_len: u32 }

/// Cold call metadata; the source walk carries only its four-byte handle.
pub(super) struct Plan {
    pub tail: Option<LoopRef>,
    pub operands: crate::bir::ListId,
    pub inline: bool,
    pub loc: crate::lambda::LamLoc,
    /// The member that is called, and its call information.
    pub external: Option<(
        crate::bir::ImportId,
        crate::bir::StrId,
        crate::js_ir::CallKind,
    )>,
}

/// The storage of [`State::copy_source`], kept between calls.
#[derive(Default)]
pub(super) struct SourceCopy {
    vars: Vec<(VarId, VarId)>,
    labels: Vec<(u32, u32)>,
    nodes: crate::bir::edit::CopyScratch,
}

impl<B: super::js_stmt::JsStmt> State<'_, B> {
    /// O(1): inspect cold call metadata without copying it down the walk.
    pub(super) fn call_plan(&self, call: Call) -> &Plan {
        self.calls[call.0 as usize].as_ref().expect("live call plan")
    }
    /// Amortized O(1): append a call plan to the retained unit pool.
    fn save_call(&mut self, plan: Plan) -> Call {
        let call = Call(u32::try_from(self.calls.len()).expect("call plan capacity"));
        self.calls.push(Some(plan));
        call
    }
    /// C:1144 compile_apply_call_inner: the callee and the arguments as written.
    /// Cost: one push per argument, plus resolver lookup/decoding and any
    /// inline_external_function work. Each argument enters the reversed buffer once.
    pub(super) fn application(
        &mut self,
        cx: Cx,
        callee: NodeId,
        args: crate::bir::ListId,
        info: ApplyId,
    ) -> Result<Call, Unsupported> {
        let loc = self.arena.pools.apply[info.index()].loc;
        let mut reversed = std::mem::take(&mut self.call_reversed);
        reversed.extend(self.source.lists.get(args).iter().rev().copied());
        let mut operands = self.source.lists.push_iter(1 + reversed.len(),
            std::iter::once(callee).chain(reversed.drain(..).rev()));
        self.call_reversed = reversed;
        let external = self.module_field_apply_target(callee);
        let external = if let Some((module, member)) = external {
            self.note_asked(module);
            let name = self.arena.text(member);
            let module_name = self.arena.pools.j_modules[module.index()].id.name();
            if self.cross_module_inline {
                if let Some(exports) = self
                    .resolver
                    .and_then(|r| r.module_cmj_export_lambdas(module_name))
                {
                    if let Some(crate::lambda::Lambda::Lfunction(function)) = exports.to_inline(name) {
                        if function.params.len() == self.source.lists.get(operands).len() - 1
                            && crate::lambda::lam_analysis::attr_can_be_inlined(&function.attr)
                        {
                            let mut args = std::mem::take(&mut self.call_reversed);
                            args.extend_from_slice(&self.source.lists.get(operands)[1..]);
                            let reduced = self.inline_external_function(
                                cx,
                                (module, member),
                                function,
                                exports.locs(),
                                &args,
                            );
                            args.clear();
                            self.call_reversed = args;
                            let reduced = reduced?;
                            let operands = self.source.lists.push(&[reduced]);
                            return Ok(self.save_call(Plan { tail: None, operands, inline: true, loc, external: None }));
                        }
                    }
                }
            }
            let arity = self.resolve_cmj_module_field_arity(module, member);
            let kind = Self::call_kind(arity, self.source.lists.get(operands).len() - 1);
            operands = self.source.lists.slice(operands, 1, self.source.lists.get(operands).len() - 1);
            self.source_steps += 2; // recognized field and global callee
            Some((module, member, kind))
        } else {
            None
        };
        Ok(self.save_call(Plan {
            tail: None,
            operands,
            inline: false,
            loc,
            external,
        }))
    }

    /// Exchange, between the source and the lowering's arena, the tables an
    /// imported fragment appends to: the cold pools, and the function headers
    /// with their parameter runs (they live in the variable table). A header
    /// made while a fragment is imported or reduced must get the next
    /// identity of the arena the lowering reads headers from. O(1).
    fn swap_fragment_tables(&mut self) {
        std::mem::swap(&mut self.source.pools, &mut self.arena.pools);
        std::mem::swap(&mut self.source.vars.funcs, &mut self.arena.vars.funcs);
        std::mem::swap(&mut self.source.vars.function_params, &mut self.arena.vars.function_params);
    }

    /// The variables the lowering made, in the source too: what is bound there
    /// next has one number in both arenas. O(variables made since the last call).
    fn align_source_variables(&mut self) {
        while self.source.vars.len() < self.arena.vars.len() {
            let var = VarId(self.source.vars.len() as u32);
            self.source.new_var_id(self.arena.vars.name(var), self.arena.vars.order(var));
            self.source.vars.flags[var.index()] = self.arena.vars.flags[var.index()];
        }
    }

    /// The variables of the source from `first` on, in the lowering's arena, and
    /// the tables with a row for each source node or variable. O(variables and
    /// nodes that are new).
    fn adopt_source(&mut self, first: usize) {
        for i in first..self.source.vars.len() {
            let var = VarId(i as u32);
            let made = self.arena.new_var_id(self.source.vars.name(var), self.source.vars.order(var));
            assert_eq!(made, var);
            self.arena.vars.flags[i] = self.source.vars.flags[i];
            self.arena.vars.j_origin[i] = self.source.vars.origin(var);
        }
        self.arena.cover_headers();
        self.awaited_units.resize(self.arena.vars.len(), false);
        self.invalid_module_paths.resize(self.source.nodes.len(), false);
        self.switch_facts.resize(self.source.nodes.len(), super::switch::Facts::default());
    }

    /// The source `root` for a second place it is lowered in: a copy whose
    /// binders and labels are its own and whose variables print as the first
    /// ones; `root` itself when it has no child, as it binds nothing. OCaml
    /// compiles the one tree twice, where scopes keep the two apart. One step per
    /// node copied, and the variables made since the last copy.
    pub(super) fn copy_source(&mut self, root: NodeId) -> NodeId {
        if self.source.view(root).child_count() == 0 {
            return root;
        }
        self.align_source_variables();
        let first = self.source.vars.len();
        let mut fresh = std::mem::take(&mut self.source_copy.vars);
        self.swap_fragment_tables();
        self.source.cover_headers();
        let copy = self.source.copy_subtree_with_scratch(root, &[], &mut fresh, &mut self.source_copy.labels, &mut self.source_copy.nodes);
        self.swap_fragment_tables();
        for (label, origin) in self.source_copy.labels.drain(..) {
            let source = self.source_labels.get(&origin).copied().unwrap_or(origin);
            self.source_labels.insert(label, source);
        }
        for (new, old) in fresh.drain(..) {
            assert_eq!(new.index(), self.idents.len());
            self.idents.push(self.idents[old.index()]);
            self.source.vars.order[new.index()] = self.source.vars.order(old);
            self.source.vars.j_origin[new.index()] = self.source.vars.origin(old);
        }
        self.source_copy.vars = fresh;
        self.adopt_source(first);
        copy
    }

    /// C:1377 compile_external_field_apply; reuses immutable imported templates.
    /// Cost: O(F + A + V + G + R): F template nodes imported/analysed on first use, A
    /// arguments detached, V newly synchronized/renamed variables, G newly seen globals, R
    /// beta-copy and normalization node visits. Rewrites may revisit nodes; R is not claimed
    /// linear in the original body.
    fn inline_external_function(
        &mut self,
        _cx: Cx,
        key: (crate::bir::ImportId, crate::bir::StrId),
        function: &crate::lambda::LFunction,
        locs: &crate::lambda::LamLocTable,
        args: &[NodeId],
    ) -> Result<NodeId, Unsupported> {
        use crate::bir::{bridge, engine::Engine, l::beta};
        // Align source identities with temporaries already allocated by J.
        self.align_source_variables();
        let first_var = self.source.vars.len();
        self.inline_globals.extend(self.arena.pools.j_modules[self.inline_globals.len()..].iter().map(|module| module.id));
        let mut globals = std::mem::take(&mut self.inline_globals);
        let mut foreign = std::mem::take(&mut self.inline_foreign);
        debug_assert!(foreign.is_empty());
        self.swap_fragment_tables();
        // J lowering can append function headers before another L fragment is
        // imported. Its dense owner table must cover those header identities.
        self.source.cover_headers();
        let result = (|| {
            let template = if let Some(&template) = self.inline_templates.get(&key) { template } else {
                // Import only once per immutable export. Beta reduction copies
                // the body; it does not consume this detached source template.
                let mut lambda = crate::lambda::arena::LamArena::new();
                // Its locations are handles of the exporting module's table
                // (`CmjExportLambdas::import`): with a source map they become
                // handles of this unit's, on a copy of the function.
                let own = self.locations.as_deref_mut().map(|table| {
                    let mut function = crate::lambda::Lambda::Lfunction(Box::new(function.clone()));
                    table.import_lambda(locs, &mut function);
                    function
                });
                let function = match &own {
                    Some(crate::lambda::Lambda::Lfunction(function)) => function,
                    _ => function,
                };
                let body = lambda.import(&function.body);
                let root = lambda.function_(function.arity, &function.params, body, function.attr.clone(), function.loc);
                let function = bridge::import_fragment(&mut self.source, &mut globals, &mut foreign, &mut self.source_labels, &lambda, root)?;
                let View::Fun { body, header } = self.source.view(function) else { unreachable!("imported external function") };
                let params = self.source.function(header).params;
                let engine = Engine::new(&mut self.source);
                let (_, stats) = beta::closed_with_stats(&engine, &mut self.inline_scratch, params, body);
                let stats_start = crate::bir::index(self.inline_param_stats.len());
                self.inline_param_stats.extend_from_slice(&stats);
                let template = InlineTemplate { function, stats_start, stats_len: crate::bir::index(stats.len()) };
                self.inline_templates.insert(key, template);
                self.inline_imports += 1;
                template
            };
            let function = template.function;
            let View::Fun { body, header } = self.source.view(function) else { unreachable!("imported external function") };
            let params = self.source.function(header).params;
            for &arg in args { self.source.detach(arg); }
            let mut engine = Engine::new(&mut self.source);
            engine.exchange_reuse(&mut self.inline_engine);
            engine.stats.unsupported = None;
            engine.set_current_stamp(self.next_order - 1);
            let stats = &self.inline_param_stats[template.stats_start as usize..(template.stats_start + template.stats_len) as usize];
            let reduced = beta::reduce(&mut engine, &mut self.inline_scratch, params, body, args, Some(stats), 1, &mut |_, _, _| {});
            self.next_order = engine.current_stamp() + 1;
            engine.exchange_reuse(&mut self.inline_engine);
            self.inline_reductions += 1;
            reduced
        })();
        self.swap_fragment_tables();
        self.idents.append(&mut foreign);
        self.inline_foreign = foreign;
        self.inline_globals = globals;
        let reduced = result?;
        for (var, origin) in self.inline_engine.stats.renames.drain(..) {
            assert_eq!(var.index(), self.idents.len());
            let old = self.idents[origin.index()];
            self.idents.push(Ident::new(old.name_atom(), self.source.vars.order(var) as i32, old.flags()));
        }
        // In the order they were made, so that a copy of a copy finds its source.
        for (label, origin) in self.inline_engine.stats.labels.drain(..) {
            let source = self.source_labels.get(&origin).copied().unwrap_or(origin);
            self.source_labels.insert(label, source);
        }
        for &id in &self.inline_globals[self.arena.pools.j_modules.len()..] {
            self.arena.pools.j_modules.push(crate::js_ir::ModuleId { id, kind: crate::js_ir::Kind::Ml, dynamic_import: false });
            self.module_constants.push(ModuleConstants::Unread);
        }
        self.adopt_source(first_var);
        // A copy shares the switch header; only imports and the lowering add
        // rows. O(1) without a new header, else one step for each and the
        // import of its keys.
        super::untagged::import_switches(&mut self.arena, &mut self.untagged_storage, &mut self.untagged_dispatch);
        super::variant::import_switches(&mut self.arena, &mut self.named_metadata);
        Ok(reduced)
    }

    /// Whether a callee with `first` parameters takes all of `args` arguments
    /// (`call_info_of_apply`, compiler/core/lam_compile.ml:97-109). O(1).
    fn call_kind(first: Option<i32>, args: usize) -> crate::js_ir::CallKind {
        if first.is_some_and(|first| usize::try_from(first) == Ok(args)) {
            crate::js_ir::CallKind::MlCall
        } else {
            crate::js_ir::CallKind::Na
        }
    }

    /// C:1129 compile_apply_call, C:6648 declare_compiled, C:6667
    /// assign_compiled, C:6658 return_compiled: one call, then continuation.
    /// Cost: O(A + H + S + J): consumes A child outputs, pops H dead call slots, sequences S
    /// held/statement slots, then call/tail construction and J JS-normalizer/release
    /// visits. Each argument is appended to retained buffers, not cloned as a subtree.
    /// The values are moved out of the retained vector once, in order.
    pub(super) fn finish_application(
        &mut self,
        cx: Cx,
        call: Call,
        children: impl Iterator<Item = Probed<B>>,
    ) -> Probed<B> {
        let call = self.calls[call.0 as usize].take().expect("live call plan");
        while self.calls.last().is_some_and(Option::is_none) { self.calls.pop(); }
        let mut outputs = std::mem::take(&mut self.argument_outputs);
        outputs.extend(children.map(|child| match child {
            Probed::Out(out) => out,
            Probed::Free(_) => unreachable!("argument realized before its next sibling"),
        }));
        let mut values = std::mem::take(&mut self.argument_values);
        let method_callee = !call.inline && call.external.is_none()
            && matches!(self.source.view(self.source.lists.get(call.operands)[0]), View::Prim { primitive, .. }
                if matches!(self.arena.primitive(primitive).primitive, crate::lambda::lam_primitive::Primitive::PjsObjectGet(_)));
        let statements = self.sequence_arguments(method_callee, &mut outputs, &mut values);
        let kind = if let Some((_, _, kind)) = call.external {
            kind
        } else if call.inline || call.tail.is_some() {
            crate::js_ir::CallKind::Na
        } else {
            let &[callee, ref args @ ..] = self.source.lists.get(call.operands) else {
                unreachable!("a call has a callee")
            };
            let args = args.len();
            Self::call_kind(self.callee_arity(callee), args)
        };
        let info = crate::js_ir::CallInfo { kind, ..Default::default() };
        outputs.clear();
        self.argument_outputs = outputs;
        let result = (|| {
        // An inlined call is never a self call, so the order of the two
        // tests decides nothing: `tail` needs the callee to be the
        // enclosing function's variable (`self_call`), `inline` a module
        // field of a global (`module_field_apply_target`).
        debug_assert!(!(call.inline && call.tail.is_some()));
        if call.inline {
            let value = values.drain(..).next().expect("inlined value");
            return self.primitive_result(cx, statements, value);
        }
        if let Some(frame) = call.tail {
            return self.finish_self_call(frame, statements, values.drain(..));
        }
        let mut values = values.drain(..);
        let callee = if let Some((module, member, _)) = call.external {
            let mut callee = self.js.qualified(&mut self.arena, module, Some(member));
            self.js.assume_strict(&mut self.arena, &mut callee);
            callee
        } else {
            values.next().expect("callee")
        };
        let mut value = self.call_values(callee, values, info);
        // C:1129 compile_apply_call: attach only a real, non-ghost location.
        if self.is_located(call.loc) {
            self.js.locate(&mut self.arena, &mut value, call.loc);
        }
        if !self.statements.has_statements(statements) {
            // Holes carry no effects; pop them before returning a free value.
            self.statements.remove_empty(statements);
            self.probe_leaf(cx, value)
        } else {
            let out = self.leaf(cx, value);
            Probed::Out(Out {
                stmts: self.statements.since(Span {
                    start: statements.start,
                    len: 0,
                }),
                ..out
            })
        }
        })();
        values.clear();
        self.argument_values = values;
        result
    }
    /// How many arguments `callee` takes first, if that is known: `get_arity` of
    /// `call_info_of_apply` (compiler/core/lam_compile.ml:97-109), which asks for
    /// the modules in the callee once the arguments are compiled. Cost: one
    /// lookup for a variable, else `arity::get_arity`'s; a call inside the callee
    /// takes the arity found for its own callee, so no node is read for two
    /// callees.
    fn callee_arity(&mut self, callee: NodeId) -> Option<i32> {
        use crate::lambda::{lam_arity::Arity, lam_stats::IdKind};
        let recorded = |var: VarId| match self.ident_tbl?.get(&self.idents[var.index()]) {
            Some(IdKind::FunctionId { arity, .. }) => Some(arity),
            _ => None,
        };
        if let View::Var { var } = self.source.view(callee) {
            return recorded(var).and_then(first_group);
        }
        let mut asked = std::mem::take(&mut self.callee_modules);
        let known = crate::bir::l::arity::Known {
            var: &|var| recorded(var).cloned().unwrap_or(Arity::Na),
            callee: &|callee| self.callee_arities.get(&callee).cloned(),
        };
        let arity = crate::bir::l::arity::get_arity(&self.source, &self.arena, callee, known, &mut |module, field| {
            asked.push(module);
            let name = self.arena.pools.j_modules[module.index()].id.name();
            let table = self.resolver?.module_cmj_export_arities(name)?;
            table.get(field).cloned().map(crate::lambda::lam_compile::cmj_export_arity_to_external)
        });
        let first = first_group(&arity);
        // A member is one step again.
        if self.source.node(callee).op() != Op::Prim {
            self.callee_arities.insert(callee, arity);
        }
        for module in asked.drain(..) {
            self.note_asked(module);
        }
        self.callee_modules = asked;
        first
    }

    /// C:1243 module_field_apply_target: only named module exports of globals.
    fn module_field_apply_target(
        &mut self,
        callee: NodeId,
    ) -> Option<(crate::bir::ImportId, crate::bir::StrId)> {
        let View::Prim { args, primitive } = self.source.view(callee) else {
            return None;
        };
        let crate::lambda::lam_primitive::Primitive::Pfield(
            _,
            crate::lambda::FieldDbgInfo::Module { name },
        ) = self.arena.primitive(primitive).primitive
        else {
            return None;
        };
        let [global] = args else {
            return None;
        };
        let View::Global { module } = self.source.view(*global) else {
            return None;
        };
        Some((module, self.arena.intern_text(name.as_str())))
    }

    /// C:1222 resolve_cmj_module_field_arity: how many arguments the export takes
    /// first. Missing and submodule entries are unknown.
    /// Cost: Expected O(1) identity-cache probe; on a miss adds field-name hashing
    /// and the resolver's module lookup/decoding. Cache iteration never determines output.
    fn resolve_cmj_module_field_arity(
        &mut self,
        module: crate::bir::ImportId,
        field: crate::bir::StrId,
    ) -> Option<i32> {
        if let Some(arity) = self.call_arity_index.get(&(module, field)) { return *arity; }
        let name = self.arena.pools.j_modules[module.index()].id.name();
        let table = self.resolver.and_then(|resolver| resolver.module_cmj_export_arities(name));
        let arity = match table.as_ref().and_then(|table| table.get(self.arena.text(field))) {
            Some(crate::cmi::persistent_env::CmjExportArity::Single(arity)) => first_group(arity),
            _ => None,
        };
        self.call_arity_index.insert((module, field), arity);
        arity
    }

    /// C:1144 compile_apply_call_inner: `callee(args)`; the constructor
    /// performs no rewrite. O(A): one move and one step per argument; allocates
    /// nothing in a warm unit.
    pub(super) fn call_values(
        &mut self,
        callee: B::E,
        args: impl Iterator<Item = B::E>,
        info: crate::js_ir::CallInfo,
    ) -> B::E {
        let info = self.arena.js_info(crate::bir::JsPayload::Call(info));
        let mark = self.js.mark();
        for arg in args {
            self.js.push(arg);
        }
        self.js.call(&mut self.arena, callee, mark, info)
    }
}

/// The first of the numbers of arguments a function takes. O(1).
fn first_group(arity: &crate::lambda::lam_arity::Arity) -> Option<i32> {
    match arity {
        crate::lambda::lam_arity::Arity::Info { arities, .. } => arities.first().copied(),
        crate::lambda::lam_arity::Arity::Na => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::js_ir::CallKind;

    #[test]
    fn a_call_is_full_when_it_takes_the_first_group() {
        for (first, args, kind) in [
            (Some(2), 2, CallKind::MlCall),
            (Some(0), 0, CallKind::MlCall),
            (Some(1), 0, CallKind::Na),
            (Some(1), 2, CallKind::Na),
            (Some(3), 2, CallKind::Na),
            (None, 0, CallKind::Na),
        ] {
            assert_eq!(State::<crate::bir::j::rows::Rows>::call_kind(first, args), kind, "{first:?} {args}");
        }
    }
}

#[cfg(test)]
mod inline_allocation_tests {
    use super::*;
    use crate::lambda::{ApInfo, LamLoc, Lambda, LetKind, FieldDbgInfo, arena::LamArena, lam_constant::Constant, lam_primitive::Primitive, lam_arity::Arity};

    #[test]
    fn ten_thousand_copied_external_bodies_reuse_storage() {
        for width in [1, 16] {
            let params: Vec<_> = (0..width).map(|i| Ident::new("arg", 100 + i, crate::ident::IdentFlags::NONE)).collect();
            let local = Ident::new("local", 200, crate::ident::IdentFlags::NONE);
            let mut body = LamArena::new(); let arg = body.var(params[0]);
            let init = body.prim_raw(Primitive::PinitMod, &[arg], LamLoc::NONE);
            let mut values = vec![body.var(local), body.var(local)];
            values.extend(params[1..].iter().map(|&p| body.var(p)));
            let result = body.prim_raw(Primitive::Pmakearray, &values, LamLoc::NONE);
            let root = body.let_(LetKind::Strict, local, init, result);
            let resolver = crate::js_ir::ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
            resolver.set_bir_test_export("Other", "run", crate::cmi::persistent_env::CmjExportArity::Single(Arity::info(vec![width], false)),
                Some(Lambda::function_(width, params, body.export(root), Default::default(), LamLoc::NONE)));
            let mut a = LamArena::new();
            // Inlining consumes argument nodes. Import two independent units
            // before warming; never rerun a source whose arguments were consumed.
            let mut roots = Vec::new();
            for _ in 0..2 {
                let calls: Vec<_> = (0..10_000).map(|_| {
                    let global = a.global_module(Ident::create_persistent("Other"));
                    let callee = a.prim_raw(Primitive::Pfield(0, FieldDbgInfo::Module { name: "run".into() }), &[global], LamLoc::NONE);
                    let args: Vec<_> = (0..width).map(|i| {
                        let value = a.const_(Constant::JsNull);
                        if width > 1 && i % 3 == 0 { a.prim_raw(Primitive::PinitMod, &[value], LamLoc::NONE) } else { value }
                    }).collect();
                    a.apply_raw(callee, &args, ApInfo { loc: LamLoc::NONE })
                }).collect();
                roots.push(a.prim_raw(Primitive::Pmakearray, &calls, LamLoc::NONE));
            }
            let root = a.prim_raw(Primitive::Pmakearray, &roots, LamLoc::NONE);
            let input = crate::bir::bridge::import_lambda(&a, root).unwrap(); let root = input.root;
            let mut state = State::new(input); state.resolver = Some(&resolver); state.cross_module_inline = true;
            let View::Prim { args: [warm, measured], .. } = state.source.view(root) else { unreachable!() };
            let (warm, measured) = (*warm, *measured);
            let run = |s: &mut State<'_>, root| {
                let out = s.probe(Cx::returning(), root).unwrap(); let out = s.realize(Cx::returning(), out);
                for n in s.statements.statements(out.stmts) { s.arena.release(n); }
                if let Some(n) = out.value { s.arena.release(crate::bir::lower::out::row(n)); } s.statements.kill(out.stmts);
            };
            macro_rules! stores { ($m:ident, $s:ident) => {
                $m!($s, arena.nodes); $m!($s, arena.parents); $m!($s, arena.free_nodes); $m!($s, arena.release_stack);
                $m!($s, source.nodes); $m!($s, source.parents); $m!($s, source.free_nodes); $m!($s, source.release_stack);
                $m!($s, arena.cold); $m!($s, arena.j_duplicable); $m!($s, arena.death_candidates); $m!($s, arena.tail_candidates); $m!($s, arena.tail_calls); $m!($s, arena.self_tail); $m!($s, arena.loop_facts); $m!($s, arena.weights); $m!($s, arena.weight_path); $m!($s, arena.count_stack); $m!($s, arena.capture_chain); $m!($s, arena.capture_stack); $m!($s, arena.capture_uses);
                $m!($s, source.cold); $m!($s, source.j_duplicable); $m!($s, source.death_candidates); $m!($s, source.tail_candidates); $m!($s, source.tail_calls); $m!($s, source.self_tail); $m!($s, source.loop_facts); $m!($s, source.weights); $m!($s, source.weight_path); $m!($s, source.count_stack); $m!($s, source.capture_chain); $m!($s, source.capture_stack); $m!($s, source.capture_uses);
                $m!($s, arena.vars.funcs); $m!($s, arena.func_owners); $m!($s, source.func_owners); $m!($s, arena.pools.attrs); $m!($s, arena.pools.js);
                $m!($s, arena.vars.j_origin); $m!($s, arena.vars.name); $m!($s, arena.vars.order); $m!($s, arena.vars.flags);
                $m!($s, arena.vars.uses); $m!($s, arena.vars.binder); $m!($s, arena.vars.fact); $m!($s, arena.vars.printed);
                $m!($s, source.vars.j_origin); $m!($s, source.vars.name); $m!($s, source.vars.order); $m!($s, source.vars.flags);
                $m!($s, source.vars.uses); $m!($s, source.vars.binder); $m!($s, source.vars.fact); $m!($s, source.vars.printed);
                $m!($s, arena.capture_binders); $m!($s, arena.bulk_binders); $m!($s, source.capture_binders); $m!($s, source.bulk_binders);
                $m!($s, idents); $m!($s, awaited_units); $m!($s, invalid_module_paths); $m!($s, switch_facts);
                $m!($s, argument_outputs); $m!($s, argument_values); $m!($s, traversal.work); $m!($s, traversal.values); $m!($s, traversal.children);
                #[cfg(debug_assertions)] { $m!($s, arena.checked_children); $m!($s, source.checked_children); }
            }; }
            let mut lengths = std::collections::HashMap::new();
            macro_rules! length { ($s:ident, $($p:ident).+) => { lengths.insert(stringify!($($p).+), $s.$($p).+.len()); }; }
            stores!(length, state);
            let lists = state.arena.lists.storage_shape().0; let source_lists = state.source.lists.storage_shape().0;
            let nodes = state.source.nodes.len();
            run(&mut state, warm);
            macro_rules! reserve { ($s:ident, $($p:ident).+) => { $s.$($p).+.reserve($s.$($p).+.len().saturating_sub(lengths[stringify!($($p).+)])); }; }
            stores!(reserve, state);
            state.arena.lists.reserve_test_growth(state.arena.lists.storage_shape().0 - lists);
            state.source.lists.reserve_test_growth(state.source.lists.storage_shape().0 - source_lists);
            state.inline_engine.reserve_node_growth(state.source.nodes.len() - nodes);
            state.free.reserve_repeat(); state.arena.js_scope.as_mut().unwrap().reserve_repeat();
            let capacities = |s: &State<'_>| {
                let mut out = Vec::new();
                macro_rules! capacity { ($s:ident, $($p:ident).+) => { out.push((stringify!($($p).+), $s.$($p).+.capacity())); }; }
                stores!(capacity, s); out
            };
            let before = capacities(&state); let source_before = state.source_steps;
            let sequence_before = state.sequence_steps; let primitive_before = state.primitive_steps;
            let inline_capacities = |s: &State<'_>| [s.inline_templates.capacity(), s.inline_param_stats.capacity(), s.inline_foreign.capacity(),
                s.inline_globals.capacity(), s.inline_engine.stats.rules.len(), s.arena.lists.storage_shape().1, s.source.lists.storage_shape().1];
            let inline_before = inline_capacities(&state); let beta_before = state.inline_scratch.capacities(); let engine_before = state.inline_engine.capacities();
            let scope_before = state.arena.js_scope.as_ref().unwrap().capacities(); let free_before = state.free.capacities(); let statements_before = state.statements.capacities();
            let allocations = allocation_counter::measure(|| run(&mut state, measured));
            let costs = (state.source_steps-source_before, state.sequence_steps-sequence_before, state.primitive_steps-primitive_before);
            println!("inline width={width}: {allocations:?}, costs={costs:?}");
            assert_eq!(costs, if width == 1 { (70_001, 59_999, 60_001) } else { (400_001, 269_999, 330_001) });
            assert_eq!(inline_capacities(&state), inline_before); assert_eq!(state.inline_scratch.capacities(), beta_before);
            assert_eq!(state.inline_engine.capacities(), engine_before); assert!(state.inline_scratch.is_clear());
            assert!(state.inline_foreign.is_empty() && state.inline_engine.stats.renames.is_empty() && state.inline_engine.stats.labels.is_empty());
            assert_eq!(state.inline_param_stats.len(), width as usize); assert_eq!(state.inline_templates.len(), 1);
            assert_eq!(std::mem::size_of::<InlineTemplate>(), 12);
            assert_eq!(capacities(&state), before); assert_eq!(state.arena.js_scope.as_ref().unwrap().capacities(), scope_before);
            assert_eq!(state.free.capacities(), free_before); assert_eq!(state.statements.capacities(), statements_before);
            assert_eq!(state.inline_imports, 1); assert_eq!(state.inline_reductions, 20_000); assert_eq!(allocations.count_total, 0);
        }
    }
}
