//! X: external calls, scoped targets, and indexed module references.
use super::*;
use super::js::Mark;
use crate::bir::{ImportId, PrimId};
use crate::emit::row::Kind;
use crate::lambda::lam_primitive::{
    DeclKind, ExternalModuleName, JsCall, ModuleBindName, ModuleSource,
};

impl<B: super::js_stmt::JsStmt> State<'_, B> {
    /// P:84 compile_js_object_get. O(receiver field spine), holding only
    /// receivers with a prelude that cannot be safely read in place. A
    /// reference is read with `var_of` before the kind (THREE_TREES 11.4,
    /// "For T6v: a dotted global").
    pub(super) fn hold_external_receiver(&mut self, _cx: Cx, mut arg: Out<B>) -> Out<B> {
        if !self.statements.has_statements(arg.stmts) {
            return arg;
        }
        let mut root = B::of(arg.value.as_ref().expect("receiver value"));
        let duplicable = loop {
            if self.js.var_of(&self.arena, root).is_some() {
                break true;
            }
            match self.js.kind(&self.arena, root) {
                // A field. The tag of a block (js_analyzer.ml:378) is held.
                Kind::Dot if self.js.aux(&self.arena, root) == 0 => {
                    root = self.js.operand(&self.arena, root, 0)
                }
                Kind::Qualified
                | Kind::Bool
                | Kind::Str
                | Kind::Template
                | Kind::Number => break true,
                _ => break false,
            }
        };
        if !duplicable {
            let var = self.fresh_variable("tmp");
            let value = arg.value.take().expect("receiver value");
            let statement =
                self.js.declare(&mut self.arena, LetKind::Strict, var, Some(value));
            self.statements.fill_held(
                arg.stmts.start + arg.stmts.len - 1,
                [statement],
            );
            arg.value = Some(self.js.var(&mut self.arena, var));
        }
        arg
    }

    /// X:762 lower_object_external_arg_value_and_effect. O(conversion work).
    fn lower_object_external_arg_value_and_effect(
        &mut self,
        cx: Cx,
        arg: B::E,
        label: crate::lambda::lam_primitive::LabelNoname,
        attr: &crate::lambda::lam_primitive::Attr,
    ) -> (B::E, Option<B::E>) {
        let (values, effect) = self.lower_external_arg_values_and_effect(cx, arg, label, attr);
        let [Some(value), None] = values else {
            panic!("object argument must produce exactly one value")
        };
        (value, effect)
    }

    /// X:972 compile_js_object_create. O(specs + argument conversion work).
    /// Pending fields retain only their spec index and owned value handle.
    /// The values of the object are pushed as operands as they are
    /// converted; nothing is allocated once `State::external_pending` has
    /// its capacity.
    pub(super) fn compile_js_object_create(
        &mut self,
        cx: Cx,
        specs: &[crate::lambda::lam_primitive::ObjParam],
        args: &mut std::vec::Drain<'_, B::E>,
    ) -> B::E {
        use crate::lambda::lam_primitive::{Attr, Label, LabelNoname};
        let argc = args.len();
        let mut at = 0;
        let mut keys = crate::bir::PropertySpan {
            start: u32::try_from(self.arena.pools.property_keys.len())
                .expect("property pool capacity"),
            len: 0,
        };
        self.arena.pools.property_keys.resize(
            keys.start as usize + specs.len(),
            crate::bir::PropertyKey::Symbol,
        );
        let mark = self.js.mark();
        let mut effect = None;
        let mut pending = std::mem::take(&mut self.external_pending);
        debug_assert!(pending.is_empty());
        for (i, spec) in specs.iter().enumerate() {
            self.primitive_steps += 1;
            match &spec.obj_arg_label {
                Label::ObjEmpty => {
                    if !matches!(spec.obj_arg_type, Attr::ArgCst(_)) {
                        let arg = if at < argc {
                            let value = args.next().expect("an argument");
                            at += 1;
                            value
                        } else {
                            self.js.undefined(&mut self.arena, false)
                        };
                        let next = self.external_arg_effect(cx, arg);
                        if let Some(next) = next {
                            effect = Some(self.add_external_effect(cx, effect, next));
                        }
                    }
                }
                Label::ObjLabel { name } => {
                    let value = if let Attr::ArgCst(cst) = &spec.obj_arg_type {
                        self.compile_external_arg_const(cx, cst)
                    } else {
                        let arg = if at < argc {
                            let value = args.next().expect("an argument");
                            at += 1;
                            value
                        } else {
                            self.js.undefined(&mut self.arena, false)
                        };
                        let (value, next_effect) = self.lower_object_external_arg_value_and_effect(
                            cx,
                            arg,
                            LabelNoname::ArgLabel,
                            &spec.obj_arg_type,
                        );
                        if let Some(next) = next_effect {
                            effect = Some(self.add_external_effect(cx, effect, next));
                        }
                        value
                    };
                    let key = crate::bir::PropertyKey::Literal(self.arena.intern_text(name));
                    self.arena.pools.property_keys[(keys.start + keys.len) as usize] = key;
                    self.js.push(value);
                    keys.len += 1;
                }
                Label::ObjOptional { name, .. } => {
                    let arg = if at < argc {
                        let value = args.next().expect("an argument");
                        at += 1;
                        value
                    } else {
                        self.js.undefined(&mut self.arena, false)
                    };
                    match self.js.kind(&self.arena, B::of(&arg)) {
                        Kind::Undefined => {
                            self.js.release(&mut self.arena, arg);
                        }
                        Kind::Optional => {
                            let value = self.js.keep_operand(&mut self.arena, arg, 0);
                            let (value, next_effect) = self
                                .lower_object_external_arg_value_and_effect(
                                    cx,
                                    value,
                                    LabelNoname::ArgLabel,
                                    &spec.obj_arg_type,
                                );
                            if let Some(next) = next_effect {
                                effect = Some(self.add_external_effect(cx, effect, next));
                            }
                            let key =
                                crate::bir::PropertyKey::Literal(self.arena.intern_text(name));
                            self.arena.pools.property_keys[(keys.start + keys.len) as usize] = key;
                            self.js.push(value);
                            keys.len += 1;
                        }
                        _ => pending.push((u32::try_from(i).expect("object spec capacity"), arg)),
                    }
                }
            }
        }
        debug_assert_eq!(at, argc);
        let info = self.arena.js_info(crate::bir::JsPayload::Object(keys));
        let object = self.js.object(&mut self.arena, mark, info);
        let object = self.add_external_effect(cx, effect, object);
        if pending.is_empty() {
            self.external_pending = pending;
            return object;
        }
        let obj = self.fresh_variable("tmp");
        let declaration =
            self.js.declare(&mut self.arena, LetKind::Variable, obj, Some(object));
        self.statements.push(declaration);
        for (i, mut arg) in pending.drain(..) {
            self.primitive_steps += 1;
            let spec = &specs[i as usize];
            let Label::ObjOptional {
                name,
                for_sure_no_nested_option,
            } = &spec.obj_arg_label
            else {
                unreachable!()
            };
            if !self.optional_duplicable(cx, &arg) {
                let tmp = self.fresh_variable("tmp");
                let declaration =
                    self.js.declare(&mut self.arena, LetKind::Strict, tmp, Some(arg));
                self.statements.push(declaration);
                arg = self.js.var(&mut self.arena, tmp);
            }
            let test_arg = self.js.copy(&mut self.arena, B::of(&arg));
            let value_arg = if *for_sure_no_nested_option {
                arg
            } else {
                let mark = self.js.mark();
                self.js.push(arg);
                self.runtime_call("Primitive_option", "valFromOption", mark)
            };
            let (value, next_effect) = self.lower_object_external_arg_value_and_effect(
                cx,
                value_arg,
                LabelNoname::ArgEmpty,
                &spec.obj_arg_type,
            );
            let undefined = self.js.undefined(&mut self.arena, false);
            let test =
                self.js.bin(&mut self.arena, crate::js_ir::BinOp::NotEqEq, test_arg, undefined);
            let receiver = self.js.var(&mut self.arena, obj);
            let target = self.member(receiver, name);
            let value = self.add_external_effect(cx, next_effect, value);
            let assign = self.js.bin_plain(
                &mut self.arena,
                crate::js_ir::BinOp::Eq,
                target,
                value,
            );
            let statement = self.js.exp_rule(&mut self.arena, assign);
            let yes = self.js.list(&mut self.arena, 1, std::iter::once(statement));
            let no = self.js.list(&mut self.arena, 0, std::iter::empty());
            let branch = self.js.if_(&mut self.arena, test, yes, no);
            self.statements.push(branch);
        }
        self.external_pending = pending;
        self.js.var(&mut self.arena, obj)
    }

    /// X:581 external_module_id. O(1) for a previously seen primitive; the
    /// first reference interns its bundle and constructs import metadata.
    pub(super) fn external_module_cached(
        &mut self,
        _cx: Cx,
        primitive: PrimId,
        external: &ExternalModuleName,
        default: bool,
        dynamic: bool,
    ) -> ImportId {
        if self.external_references.len() <= primitive.index() {
            self.external_references.resize(primitive.index() + 1, None);
        }
        if let Some(module) = self.external_references[primitive.index()] {
            return module;
        }
        let module = self.external_module(external, default, dynamic);
        self.external_references[primitive.index()] = Some(module);
        module
    }

    /// js_exp_make.ml:530 `array_index`: `object[index]`, or the element when
    /// an array literal without effect has one at the literal `index`. A later
    /// rule reads the element: `[1, 2][0] + 1` is `2`. Cost: O(1), plus one
    /// step per node of the literal released.
    pub(super) fn array_index(&mut self, object: B::E, index: B::E) -> B::E {
        let position = match self.js.kind(&self.arena, B::of(&object)) {
            Kind::Array => self.js.int(&self.arena, B::of(&index)),
            _ => None,
        };
        let object = match position {
            Some(position) => match self.js.project(&mut self.arena, object, crate::lambda::lam_compat::FieldRef::at(position)) {
                Ok(element) => {
                    self.js.release(&mut self.arena, index);
                    return element;
                }
                Err(object) => object,
            },
            None => object,
        };
        self.js.index(&mut self.arena, object, index)
    }

    /// X:1434 apply_scoped_access. O(scope segments + spelling bytes).
    fn apply_scoped_access(&mut self, _cx: Cx, mut value: B::E, scopes: &[String]) -> B::E {
        for scope in scopes {
            self.primitive_steps += 1;
            value = self.member(value, scope);
        }
        value
    }

    /// X:1417 translate_scoped_global_value. O(scope segments + spelling bytes).
    fn translate_scoped_global_value(&mut self, cx: Cx, name: &str, scopes: &[String]) -> B::E {
        let head = scopes.first().map_or(name, String::as_str);
        let value = self.global_value(head);
        if scopes.is_empty() {
            value
        } else {
            let value = self.apply_scoped_access(cx, value, &scopes[1..]);
            self.member(value, name)
        }
    }

    /// X:1420 `JE.var (Ident.create_persistent head)`: a read of the
    /// JavaScript global `head`, one variable per name in the unit. One
    /// interning of `head` (O(head bytes)) and one dense read of the table
    /// by its text; the first read of a name adds its variable.
    pub(super) fn global_value(&mut self, head: &str) -> B::E {
        let var = self.global_variable(head);
        self.js.var(&mut self.arena, var)
    }

    /// The variable of the JavaScript global `head`. Cost: that of
    /// `global_value` without the read.
    pub(super) fn global_variable(&mut self, head: &str) -> VarId {
        let text = self.arena.intern_text(head);
        if self.external_globals.len() <= text.index() {
            self.external_globals.resize(text.index() + 1, None);
        }
        match self.external_globals[text.index()] {
            Some(var) => var,
            None => {
                let var = self.fresh_variable(head);
                self.arena.mark_js_global(var);
                self.idents[var.index()] = Ident::create_persistent(head);
                self.external_globals[text.index()] = Some(var);
                var
            }
        }
    }

    /// X:621 translate_scoped_module_value. O(scope segments + spelling bytes)
    /// after the first primitive's module binding has been registered.
    fn translate_scoped_module_value(
        &mut self,
        cx: Cx,
        primitive: PrimId,
        module: Option<&ExternalModuleName>,
        name: &str,
        scopes: &[String],
    ) -> B::E {
        let Some(module) = module else {
            return self.translate_scoped_global_value(cx, name, scopes);
        };
        let head = scopes.first().map_or(name, String::as_str);
        let module = self.external_module_cached(cx, primitive, module, head == "default", false);
        let member = Some(self.arena.intern_text(head));
        let value = self.js.qualified(&mut self.arena, module, member);
        if scopes.is_empty() {
            value
        } else {
            let value = self.apply_scoped_access(cx, value, &scopes[1..]);
            self.member(value, name)
        }
    }

    /// X:609 external_module_binding. O(1) after first primitive registration.
    fn external_module_binding(&mut self, _cx: Cx, primitive: PrimId, name: &str) -> B::E {
        let module = if let Some(Some(module)) = self.external_references.get(primitive.index()) {
            *module
        } else {
            let module =
                self.external_module_parts(name, &ModuleBindName::PhintNothing, None, false, false);
            if self.external_references.len() <= primitive.index() {
                self.external_references.resize(primitive.index() + 1, None);
            }
            self.external_references[primitive.index()] = Some(module);
            module
        };
        self.js.qualified(&mut self.arena, module, None)
    }

    /// O(arguments): the operands pushed since `mark` built into a call;
    /// one step per argument.
    fn external_call(&mut self, callee: B::E, mark: Mark) -> B::E {
        let info = self
            .arena
            .js_info(crate::bir::JsPayload::Call(Default::default()));
        self.js.call(&mut self.arena, callee, mark, info)
    }

    /// X:1202 compile_js_call. O(arguments + conversions + scope spelling).
    /// All operands are already held and sequenced; this consumes their roots.
    pub(super) fn compile_js_call(
        &mut self,
        cx: Cx,
        primitive: PrimId,
        call: &JsCall,
        args: &mut std::vec::Drain<'_, B::E>,
    ) -> B::E {
        let decl = &call.ffi;
        let specs = &call.arg_types;
        let itself = matches!(decl.module_, Some(ModuleSource::ModuleItself));
        let module = match &decl.module_ {
            Some(ModuleSource::ModuleNamed(module)) => Some(module),
            _ => None,
        };
        match &decl.kind {
            DeclKind::DeclVal { .. } if itself && decl.effective_arity == 0 => {
                for value in args.by_ref() {
                    self.js.release(&mut self.arena, value);
                }
                self.external_module_binding(cx, primitive, &call.prim_name)
            }
            DeclKind::DeclVal { .. } if itself => {
                let target = self.external_module_binding(cx, primitive, &call.prim_name);
                let mark = self.js.mark();
                let (_, effect) = self.assemble_external_args(cx, specs, args, decl.variadic);
                let value = self.external_call(target, mark);
                self.add_external_effect(cx, effect, value)
            }
            DeclKind::DeclNew { .. } if itself => {
                let target = self.external_module_binding(cx, primitive, &call.prim_name);
                let mark = self.js.mark();
                let (_, effect) = self.assemble_external_args_no_splice(cx, specs, args);
                let value = self.js.new_(&mut self.arena, target, mark);
                self.add_external_effect(cx, effect, value)
            }
            _ if itself => unreachable!("invalid module-itself declaration"),
            DeclKind::DeclVal { name } if decl.effective_arity == 0 => {
                let target =
                    self.translate_scoped_module_value(cx, primitive, module, name, &decl.scopes);
                if args.len() == 0 {
                    target
                } else {
                    let mark = self.js.mark();
                    for value in args.by_ref() {
                        self.js.push(value);
                    }
                    self.external_call(target, mark)
                }
            }
            DeclKind::DeclVal { name } => {
                let target =
                    self.translate_scoped_module_value(cx, primitive, module, name, &decl.scopes);
                let mark = self.js.mark();
                let (_, effect) = self.assemble_external_args(cx, specs, args, decl.variadic);
                let value = self.external_call(target, mark);
                self.add_external_effect(cx, effect, value)
            }
            DeclKind::DeclNew { name } => {
                let mark = self.js.mark();
                let (_, effect) = self.assemble_external_args(cx, specs, args, decl.variadic);
                let target =
                    self.translate_scoped_module_value(cx, primitive, module, name, &decl.scopes);
                let value = self.js.new_(&mut self.arena, target, mark);
                self.add_external_effect(cx, effect, value)
            }
            DeclKind::DeclSend { name } => {
                let receiver = args.next().expect("a receiver");
                let mark = self.js.mark();
                let (_, effect) = self.assemble_external_args(
                    cx,
                    specs.get(1..).unwrap_or(&[]),
                    args,
                    decl.variadic,
                );
                let receiver = self.apply_scoped_access(cx, receiver, &decl.scopes);
                let target = self.member(receiver, name);
                let value = self.external_call(target, mark);
                self.add_external_effect(cx, effect, value)
            }
            DeclKind::DeclGet { name } | DeclKind::DeclSet { name } => {
                let (count, effect) = self.assemble_external_args_no_splice(cx, specs, args);
                let value = if matches!(decl.kind, DeclKind::DeclSet { .. }) {
                    assert_eq!(count, 2);
                    Some(self.js.pop())
                } else {
                    assert_eq!(count, 1);
                    None
                };
                let receiver = self.js.pop();
                let receiver = self.apply_scoped_access(cx, receiver, &decl.scopes);
                let target = self.member(receiver, name);
                let value = match value {
                    Some(value) => {
                        self.js.bin_plain(&mut self.arena, crate::js_ir::BinOp::Eq, target, value)
                    }
                    None => target,
                };
                self.add_external_effect(cx, effect, value)
            }
            DeclKind::DeclGetIndex | DeclKind::DeclSetIndex => {
                let (count, effect) = self.assemble_external_args_no_splice(cx, specs, args);
                let value = if matches!(decl.kind, DeclKind::DeclSetIndex) {
                    assert_eq!(count, 3);
                    Some(self.js.pop())
                } else {
                    assert_eq!(count, 2);
                    None
                };
                let index = self.js.pop();
                let receiver = self.js.pop();
                let receiver = self.apply_scoped_access(cx, receiver, &decl.scopes);
                let value = match value {
                    // The place and not the element, which OCaml reads
                    // (js_of_lam_array.ml:30).
                    Some(value) => {
                        let target = self.js.index(&mut self.arena, receiver, index);
                        self.js.bin_plain(&mut self.arena, crate::js_ir::BinOp::Eq, target, value)
                    }
                    None => self.array_index(receiver, index),
                };
                self.add_external_effect(cx, effect, value)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lambda::{
        LamLoc,
        arena::LamArena,
        lam_constant::Constant,
        lam_primitive::{ExternalDecl, Param, Primitive},
    };

    #[test]
    fn pooled_external_payload_sizes() {
        assert_eq!(std::mem::size_of::<crate::bir::PropertySpan>(), 8);
        assert_eq!(std::mem::size_of::<crate::bir::ListId>(), 4);
        assert_eq!(std::mem::size_of::<(u32, NodeId)>(), 8);
        assert_eq!(std::mem::size_of::<crate::bir::JsPayload>(), 40);
    }

    /// Import once, then lower the complete source node twice. The measured
    /// pass includes source traversal, constant lowering, holding, sequencing,
    /// conversion, emission, realization and release of the resulting J tree.
    fn allocation_fixture(object: bool) {
        use crate::lambda::lam_primitive::{Attr, Label, ObjParam};
        let mut source = LamArena::new();
        let count = if object { 1 } else { 10_000 };
        let width = if object { 10_000 } else { 8 };
        let primitive = if object {
            Primitive::PjsObjectCreate(
                (0..width)
                    .map(|i| ObjParam {
                        obj_arg_type: Attr::Nothing,
                        obj_arg_label: Label::ObjLabel {
                            name: format!("field{i}"),
                        },
                    })
                    .collect(),
            )
        } else {
            Primitive::PjsCall(Box::new(JsCall {
                prim_name: "invoke".into(),
                arg_types: vec![Param::dummy(); width],
                ffi: ExternalDecl {
                    kind: DeclKind::DeclVal {
                        name: "invoke".into(),
                    },
                    module_: None,
                    scopes: vec![],
                    variadic: false,
                    effective_arity: width as i64,
                },
            }))
        };
        let mut root = None;
        for _ in 0..count {
            let args: Vec<_> = (0..width)
                .map(|_| source.const_(Constant::JsUndefined { is_unit: false }))
                .collect();
            let call = source.prim_raw(primitive.clone(), &args, LamLoc::NONE);
            root = Some(root.map_or(call, |previous| source.seq(previous, call)));
        }
        let input = crate::bir::bridge::import_lambda(&source, root.unwrap()).unwrap();
        let root = input.root;
        let mut state = State::new(input);
        let run = |state: &mut State<'_>| {
            let result = state.probe(Cx::value(), root).unwrap();
            let result = state.realize(Cx::value(), result);
            for statement in state.statements.statements(result.stmts) {
                state.arena.release(statement);
            }
            if let Some(value) = result.value {
                state.arena.release(crate::bir::lower::out::row(value));
            }
            state.statements.kill(result.stmts);
        };
        let initial_lists = state.arena.lists.storage_shape().0;
        let initial_js = state.arena.pools.js.len();
        run(&mut state);
        // Append-only output pools retain the warm pass. Reserve the measured
        // growth of that pass again; stack/scratch buffers already retain theirs.
        state
            .arena
            .lists
            .reserve_test_growth(state.arena.lists.storage_shape().0 - initial_lists);
        state
            .arena
            .pools
            .js
            .reserve(state.arena.pools.js.len() - initial_js);
        state
            .arena
            .pools
            .property_keys
            .reserve(state.arena.pools.property_keys.len());
        state.free.reserve_repeat();
        state.arena.js_scope.as_mut().unwrap().reserve_repeat();
        let capacities = |s: &State<'_>| {
            vec![
                s.arena.nodes.capacity(),
                s.arena.parents.capacity(),
                s.arena.free_nodes.capacity(),
                s.arena.release_stack.capacity(),
                s.arena.lists.storage_shape().1,
                s.arena.pools.js.capacity(),
                s.arena.pools.property_keys.capacity(),
                s.external_values.capacity(),
                s.external_pending.capacity(),
                s.traversal.work.capacity(),
                s.traversal.values.capacity(),
                s.traversal.children.capacity(),
                s.constant_work.capacity(),
                s.constant_values.capacity(),
                s.argument_outputs.capacity(),
                s.argument_values.capacity(),
                s.ffi_params.capacity(),
                s.ffi_suffix.capacity(),
            ]
        };
        let before = capacities(&state);
        let free_before = state.free.capacities();
        let visits = state.source_steps;
        let steps = state.primitive_steps;
        let scope_before = state.arena.js_scope.as_ref().unwrap().capacities();
        let allocations = allocation_counter::measure(|| run(&mut state));
        assert_eq!(state.arena.js_scope.as_ref().unwrap().capacities(), scope_before);
        println!("whole external object={object}: {allocations:?}");
        assert_eq!(allocations.count_total, 0);
        assert_eq!(capacities(&state), before);
        assert_eq!(state.free.capacities(), free_before);
        assert_eq!(state.source_steps - visits, count * (width + 2) - 1);
        assert_eq!(
            state.primitive_steps - steps,
            count * (width * if object { 4 } else { 3 } + 1)
        );
    }

    #[test]
    fn ten_thousand_external_calls_do_not_allocate() {
        allocation_fixture(false);
    }

    #[test]
    fn ten_thousand_external_object_fields_do_not_allocate() {
        allocation_fixture(true);
    }

    #[test]
    fn constant_polyvariant_test_inside_external_argument() {
        let mut a = LamArena::new();
        let value = a.const_(Constant::String("a".into()));
        let test = a.prim_raw(Primitive::PisPolyVarBlock, &[value], LamLoc::NONE);
        let three = a.const_(Constant::Int {
            i: 3,
            comment: None,
        });
        let two = a.const_(Constant::Int {
            i: 2,
            comment: None,
        });
        let arg = a.if_(test, three, two);
        let root = a.prim_raw(
            Primitive::PjsCall(Box::new(JsCall {
                prim_name: "consume".into(),
                arg_types: vec![Param::dummy()],
                ffi: ExternalDecl {
                    kind: DeclKind::DeclVal {
                        name: "consume".into(),
                    },
                    module_: None,
                    scopes: vec![],
                    variadic: false,
                    effective_arity: 1,
                },
            })),
            &[arg],
            LamLoc::NONE,
        );
        oracle_tests::compare(a, root);
    }

    #[test]
    fn module_bindings_scopes_and_attributes_match_legacy() {
        for module_itself in [false, true] {
            for default in [false, true] {
                for attributes in [false, true] {
                    let mut a = LamArena::new();
                    let arg = a.const_(Constant::Int {
                        i: 1,
                        comment: None,
                    });
                    let module_ = if module_itself {
                        ModuleSource::ModuleItself
                    } else {
                        ModuleSource::ModuleNamed(ExternalModuleName {
                            bundle: "example-module".into(),
                            module_bind_name: ModuleBindName::PhintName("hint".into()),
                            import_attributes: attributes
                                .then(|| vec![("type".into(), "json".into())]),
                        })
                    };
                    let root = a.prim_raw(
                        Primitive::PjsCall(Box::new(JsCall {
                            prim_name: "example-module".into(),
                            arg_types: vec![Param::dummy()],
                            ffi: ExternalDecl {
                                kind: DeclKind::DeclVal {
                                    name: "invoke".into(),
                                },
                                module_: Some(module_),
                                scopes: if default {
                                    vec!["default".into(), "nested".into()]
                                } else {
                                    vec![]
                                },
                                variadic: false,
                                effective_arity: 1,
                            },
                        })),
                        &[arg],
                        LamLoc::NONE,
                    );
                    oracle_tests::compare(a, root);
                }
            }
        }
    }

    #[test]
    fn ten_thousand_calls_and_object_fields_have_linear_counts() {
        use crate::lambda::lam_primitive::{Attr, Label, ObjParam};
        assert_eq!(std::mem::size_of::<[Option<VarId>; 2]>(), 16);
        for object in [false, true] {
            let mut a = LamArena::new();
            let args: Vec<_> = (0..10_000)
                .map(|i| a.const_(Constant::Int { i, comment: None }))
                .collect();
            let primitive = if object {
                Primitive::PjsObjectCreate(
                    (0..10_000)
                        .map(|i| ObjParam {
                            obj_arg_type: Attr::Nothing,
                            obj_arg_label: Label::ObjLabel {
                                name: format!("field{i}"),
                            },
                        })
                        .collect(),
                )
            } else {
                Primitive::PjsCall(Box::new(JsCall {
                    prim_name: "invoke".into(),
                    arg_types: vec![Param::dummy(); 10_000],
                    ffi: ExternalDecl {
                        kind: DeclKind::DeclVal {
                            name: "invoke".into(),
                        },
                        module_: None,
                        scopes: vec![],
                        variadic: false,
                        effective_arity: 10_000,
                    },
                }))
            };
            let root = a.prim_raw(primitive, &args, LamLoc::NONE);
            let input = crate::bir::bridge::import_lambda(&a, root).unwrap();
            let root = input.root;
            let mut state = State::new(input);
            let output = state.probe(Cx::value(), root).unwrap();
            assert_eq!(state.source_steps, 10_001);
            assert_eq!(state.primitive_steps, if object { 40_001 } else { 30_001 });
            assert_eq!(state.sequence_steps, 10_000);
            assert_eq!(state.statements.pushed, 0);
            let lowered = state.complete(Cx::value(), output);
            lowered
                .program
                .arena
                .validate(Some(lowered.program.root))
                .unwrap();
        }
    }

    #[test]
    fn objects_and_methods_match_legacy_in_all_continuations() {
        use crate::lambda::lam_primitive::{Attr, Label, ObjParam};
        assert_eq!(std::mem::size_of::<(u32, NodeId)>(), 8);
        for shape in 0..4 {
            for nested in [false, true] {
                let mut a = LamArena::new();
                let arg = match shape {
                    0 => a.const_(Constant::JsUndefined { is_unit: false }),
                    1 => {
                        let value = a.const_(Constant::Int {
                            i: 42,
                            comment: None,
                        });
                        a.prim_raw(Primitive::Psome, &[value], LamLoc::NONE)
                    }
                    2 => a.var(Ident::new("opt", 10, crate::ident::IdentFlags::NONE)),
                    _ => a.prim_raw(Primitive::PinitMod, &[], LamLoc::NONE),
                };
                let later = a.prim_raw(Primitive::PinitMod, &[], LamLoc::NONE);
                let root = a.prim_raw(
                    Primitive::PjsObjectCreate(vec![
                        ObjParam {
                            obj_arg_type: Attr::Nothing,
                            obj_arg_label: Label::ObjOptional {
                                name: "optional".into(),
                                for_sure_no_nested_option: nested,
                            },
                        },
                        ObjParam {
                            obj_arg_type: Attr::Nothing,
                            obj_arg_label: Label::ObjLabel {
                                name: "required".into(),
                            },
                        },
                    ]),
                    &[arg, later],
                    LamLoc::NONE,
                );
                oracle_tests::compare(a, root);
            }
        }
        for primitive in [
            Primitive::PjsObjectGet("field".into()),
            Primitive::PjsObjectSet("field".into()),
            Primitive::PjsFnMethod,
        ] {
            let mut a = LamArena::new();
            let receiver = a.var(Ident::new("obj", 10, crate::ident::IdentFlags::NONE));
            let args = if matches!(primitive, Primitive::PjsObjectSet(_)) {
                vec![
                    receiver,
                    a.const_(Constant::Int {
                        i: 1,
                        comment: None,
                    }),
                ]
            } else {
                vec![receiver]
            };
            let root = a.prim_raw(primitive, &args, LamLoc::NONE);
            oracle_tests::compare(a, root);
        }
    }

    /// The counts of one external call over `width` values: the source
    /// nodes visited, the primitive's steps, the steps of the interface
    /// and the statements pushed. `spliced` gives a variadic external one
    /// array literal of `width` elements (`ffi_args.rs`,
    /// `assemble_external_args_with_splice`); otherwise a named external
    /// without arity is given `width` arguments (`compile_js_call`, the
    /// push loop of that arm).
    fn wide_external_counts(width: usize, spliced: bool) -> [u64; 4] {
        use crate::bir::lower::js::Js;
        let mut a = LamArena::new();
        let values: Vec<_> = (0..width as i32).map(|i| a.const_(Constant::Int { i, comment: None })).collect();
        let (args, specs, arity) = if spliced {
            (vec![a.prim_raw(Primitive::Pmakearray, &values, LamLoc::NONE)], vec![Param::dummy()], 1)
        } else {
            (values, vec![], 0)
        };
        let root = a.prim_raw(
            Primitive::PjsCall(Box::new(JsCall {
                prim_name: "invoke".into(),
                arg_types: specs,
                ffi: ExternalDecl {
                    kind: DeclKind::DeclVal { name: "invoke".into() },
                    module_: None,
                    scopes: vec![],
                    variadic: spliced,
                    effective_arity: arity,
                },
            })),
            &args,
            LamLoc::NONE,
        );
        let input = crate::bir::bridge::import_lambda(&a, root).unwrap();
        let root = input.root;
        let mut state = State::new(input);
        let output = state.probe(Cx::value(), root).unwrap();
        let out = state.realize(Cx::value(), output);
        let counts = [
            state.source_steps as u64,
            state.primitive_steps as u64,
            state.js.steps(),
            state.statements.pushed as u64,
        ];
        // The call has the callee and one operand a value.
        let call = <crate::bir::j::rows::Rows as Js>::of(out.value.as_ref().expect("the call"));
        assert_eq!(state.js.arity(&state.arena, call) as usize, width + 1);
        let lowered = state.complete(Cx::value(), Probed::Out(out));
        lowered.program.arena.validate(Some(lowered.program.root)).unwrap();
        counts
    }

    /// A spliced array literal of 10,000 elements and 10,000 arguments of
    /// a named external without arity: every count grows by the same
    /// amount an element from 1,000 to 2,000 as from 2,000 to 10,000, and
    /// no statement is made.
    #[test]
    fn ten_thousand_spliced_elements_and_pushed_arguments_have_linear_counts() {
        for spliced in [true, false] {
            let [one, two, ten] = [1_000, 2_000, 10_000].map(|width| wide_external_counts(width, spliced));
            for count in 0..3 {
                let per_thousand = two[count] - one[count];
                assert!(per_thousand >= 1_000, "spliced {spliced}, count {count}: {one:?} {two:?}");
                assert_eq!(ten[count] - two[count], 8 * per_thousand, "spliced {spliced}, count {count}");
            }
            assert_eq!([one[3], two[3], ten[3]], [0; 3]);
        }
    }

    #[test]
    fn variadic_arguments_match_legacy() {
        use crate::lambda::lam_primitive::{Attr, LabelNoname};
        use crate::types::external_ffi_types::Cst;
        for literal in [false, true] {
            for trailing_constant in [false, true] {
                let mut a = LamArena::new();
                let arg = if literal {
                    let values: Vec<_> = (0..3)
                        .map(|i| a.const_(Constant::Int { i, comment: None }))
                        .collect();
                    a.prim_raw(Primitive::Pmakearray, &values, LamLoc::NONE)
                } else {
                    a.var(Ident::new("args", 10, crate::ident::IdentFlags::NONE))
                };
                let mut specs = vec![Param::dummy()];
                if trailing_constant {
                    specs.push(Param {
                        arg_label: LabelNoname::ArgEmpty,
                        arg_type: Attr::ArgCst(Cst::ArgIntLit(7)),
                    });
                }
                let root = a.prim_raw(
                    Primitive::PjsCall(Box::new(JsCall {
                        prim_name: "invoke".into(),
                        arg_types: specs,
                        ffi: ExternalDecl {
                            kind: DeclKind::DeclVal {
                                name: "invoke".into(),
                            },
                            module_: None,
                            scopes: vec![],
                            variadic: true,
                            effective_arity: 1,
                        },
                    })),
                    &[arg],
                    LamLoc::NONE,
                );
                oracle_tests::compare(a, root);
            }
        }
    }

    /// js_analyzer.ml:378 `is_okay_to_duplicate`: a field is, the tag of a
    /// block is not. With statements before it, the tag gets a variable.
    #[test]
    fn a_receiver_that_reads_a_tag_is_held() {
        for tag in [true, false] {
            let mut a = LamArena::new();
            let unit = a.const_(Constant::Int { i: 0, comment: None });
            let condition = a.const_(Constant::JsTrue);
            let head = a.while_(condition, unit);
            let value = a.var(Ident::new("v", 10, crate::ident::IdentFlags::NONE));
            let read = if tag {
                Primitive::Pobjtag
            } else {
                Primitive::Pfield(0, crate::lambda::FieldDbgInfo::Module { name: "x".into() })
            };
            let read = a.prim_raw(read, &[value], LamLoc::NONE);
            let receiver = a.seq_raw(head, read);
            let root = a.prim_raw(Primitive::PjsObjectGet("len".into()), &[receiver], LamLoc::NONE);
            oracle_tests::compare(a, root);
        }
    }

    #[test]
    fn calls_and_access_match_legacy_in_all_continuations() {
        for (kind, count) in [
            (
                DeclKind::DeclVal {
                    name: "invoke".into(),
                },
                0,
            ),
            (
                DeclKind::DeclVal {
                    name: "invoke".into(),
                },
                2,
            ),
            (
                DeclKind::DeclNew {
                    name: "Class".into(),
                },
                2,
            ),
            (
                DeclKind::DeclSend {
                    name: "method".into(),
                },
                2,
            ),
            (
                DeclKind::DeclGet {
                    name: "field".into(),
                },
                1,
            ),
            (
                DeclKind::DeclSet {
                    name: "field".into(),
                },
                2,
            ),
            (DeclKind::DeclGetIndex, 2),
            (DeclKind::DeclSetIndex, 3),
        ] {
            for scoped in [false, true] {
                let mut a = LamArena::new();
                let args: Vec<_> = (0..count)
                    .map(|i| a.const_(Constant::Int { i, comment: None }))
                    .collect();
                let root = a.prim_raw(
                    Primitive::PjsCall(Box::new(JsCall {
                        prim_name: "invoke".into(),
                        arg_types: vec![Param::dummy(); count as usize],
                        ffi: ExternalDecl {
                            kind: kind.clone(),
                            module_: None,
                            scopes: if scoped { vec!["scope".into()] } else { vec![] },
                            variadic: false,
                            effective_arity: i64::from(count),
                        },
                    })),
                    &args,
                    LamLoc::NONE,
                );
                oracle_tests::compare(a, root);
            }
        }
        let mut a = LamArena::new();
        let func = a.var(Ident::new("f", 10, crate::ident::IdentFlags::NONE));
        let arg = a.const_(Constant::Int {
            i: 1,
            comment: None,
        });
        let root = a.prim_raw(Primitive::PjsApply, &[func, arg], LamLoc::NONE);
        oracle_tests::compare(a, root);
    }
}
