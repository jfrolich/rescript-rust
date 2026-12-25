//! Direct switch lowering: C: compile_switch_assignment_block_inner,
//! compile_switch_effect_block_inner and compile_switch_return_block_inner.
//! Group bodies are scheduled once by SourceProbe, never recursively lowered.
use super::*;
use crate::bir::{CaseKey, ClauseMeta, SwitchId};

/// A source-traversal frame is a handle into the switch-plan pool.
#[derive(Clone, Copy)]
pub(super) struct Switch(pub u32);

/// Legacy small string cases are selected before grouping.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Form {
    General,
    Body,
    If,
}

/// Runtime dispatch representation; named sides share the general string code.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    Integer,
    String,
    Named,
}

/// Runs in the lowering state's case-index and body pools. Not a traversal frame.
#[derive(Clone, Copy, Default)]
pub(super) struct Groups {
    pub heads: Span,
    pub next: Span,
    pub bodies: Span,
}

/// Cold per-switch data, not copied down the source walk. `E` is the
/// interface's expression: the lowered scrutinee is held as a handle.
pub(super) struct Plan<E> {
    pub(super) scrutinee: NodeId,
    operands: crate::bir::ListId,
    pub(super) header: SwitchId,
    pub(super) groups: Groups,
    pub(super) default: Option<NodeId>,
    output: Span,
    pub(super) start: Span,
    pub(super) value: Option<E>,
    target: Option<VarId>,
    runs: [Span; 2],
    declaration: Option<u32>,
    pub(super) head: u32,
    pub(super) form: Form,
    kind: Kind,
    /// The declaration waits for the scrutinee, whose statements precede it
    /// (compiler/core/lam_compile.ml:1100-1111).
    pending_declaration: bool,
    /// The result of an `if` on a constant, which `S.if_` leaves out of the
    /// declaration (compiler/core/js_stmt_make.ml:255).
    constant_test: bool,
}

impl<B: super::js_stmt::JsStmt> State<'_, B> {
    /// C: compile_switch_*_block_inner. O(c + compared nodes), apart from
    /// fingerprint indexing. The children come in the order of `switch_bodies`.
    pub(super) fn integer_switch(
        &mut self,
        cx: Cx,
        scrutinee: NodeId,
        operands: crate::bir::ListId,
        header: SwitchId,
    ) -> Result<Switch, Unsupported> {
        let h = self.arena.switch(header);
        let n = h.constants as usize;
        assert!(matches!(h.dispatch, crate::lambda::SwitchDispatch::Direct));
        assert!(
            h.keys[..n]
                .iter()
                .all(|k| matches!(k, CaseKey::Lambda(crate::lambda::SwitchKey::Int(_))))
        );
        // C: direct dispatch consumes constant arms only, even when a raw
        // synthetic switch carries an unused block partition.
        let (operands, header) = if n != h.keys.len() {
            let has_default = h.has_default;
            let consts_full = h.consts_full;
            let default = has_default.then(|| self.source.lists.get(operands)[h.keys.len()]);
            let keys = self.arena.pools.switches[header.index()].keys;
            let operands = self
                .source
                .lists
                .slice(operands, 0, n + usize::from(has_default));
            if let Some(default) = default {
                self.source.lists.set(operands, n, default);
            }
            let header = self.arena.switch_record(crate::bir::SwitchRecord {
                keys: crate::bir::KeySpan {
                    start: keys.start,
                    len: n as u32,
                },
                clauses: crate::bir::ClauseSpan { start: 0, len: 0 },
                constants: n as u32,
                consts_full,
                blocks_full: false,
                has_default,
                dispatch: crate::lambda::SwitchDispatch::Direct,
            });
            (operands, header)
        } else {
            (operands, header)
        };
        self.plan_switch(cx, scrutinee, operands, header, Kind::Integer)
    }

    /// V: compile_string_switch_inner and C: compile_string_switch_*_block_inner.
    /// O(c + compared nodes + new payload bytes); no branch is probed.
    pub(super) fn string_switch(
        &mut self,
        cx: Cx,
        scrutinee: NodeId,
        operands: crate::bir::ListId,
        header: SwitchId,
    ) -> Result<Switch, Unsupported> {
        self.plan_switch(cx, scrutinee, operands, header, Kind::String)
    }

    /// Select the legacy form and prepare its single child schedule.
    /// O(c + compared nodes), with amortized payload fingerprinting.
    pub(super) fn plan_switch(
        &mut self,
        cx: Cx,
        scrutinee: NodeId,
        operands: crate::bir::ListId,
        header: SwitchId,
        kind: Kind,
    ) -> Result<Switch, Unsupported> {
        let h = self.arena.switch(header);
        let count = h.keys.len();
        let default = h
            .has_default
            .then(|| self.source.lists.get(operands)[count]);
        let string = kind != Kind::Integer;
        let complete = default.is_none()
            && (kind == Kind::Named || !matches!(cx.cont, Cont::Effect(Tail::No)));
        let form = if !string {
            Form::General
        } else if count == 0 || count == 1 && complete {
            Form::Body
        } else if count == 1 || count == 2 && complete {
            Form::If
        } else {
            Form::General
        };
        let groups = if form == Form::General {
            self.prepare_switch_hashes();
            self.group_switch_cases(operands, count, default)
        } else {
            self.ungrouped_cases(operands, count)
        };
        let output = self.reserve_switch_outputs(groups.bodies.len as usize + usize::from(default.is_some()));
        let start = self.statements.mark();
        let binding = match cx.cont {
            Cont::Value(_) if !string => Some((LetKind::Strict, self.fresh_variable("tmp"))),
            Cont::Declare(kind, var) => Some((kind, var)),
            _ => None,
        };
        if let Some((kind, var)) = binding.filter(|_| !string) {
            let declaration = self.js.declare(&mut self.arena, kind, var, None);
            self.statements.push(declaration);
        }
        let frame = Switch(self.switches.len() as u32);
        self.switches.push(Some(Plan {
            scrutinee,
            operands,
            header,
            groups,
            default,
            output,
            start,
            value: None,
            target: binding.map(|(_, var)| var),
            runs: [Span::default(); 2],
            declaration: None,
            head: 0,
            form,
            kind,
            pending_declaration: string && matches!(cx.cont, Cont::Value(_) | Cont::Declare(..)),
            constant_test: false,
        }));
        Ok(frame)
    }
}

pub(super) const NONE: usize = usize::MAX;

/// Cached by source node, shared by enclosing switches. Sixteen bytes per node.
#[derive(Clone, Copy, Default)]
pub(super) struct Facts {
    hash: u64,
    ready: bool,
    comparable: bool,
}

impl Facts {
    /// O(1): incomparable source bodies must not acquire an equality alias.
    pub(super) fn comparable(&self) -> bool { self.comparable }
}

/// The hash of `primitive` for the grouping of equal cases: two that
/// `Primitive::eq_approx` calls equal have one hash. `bytes` is reused. Cost:
/// one step per byte of the encoding.
fn primitive_hash(primitive: &crate::lambda::lam_primitive::Primitive, bytes: &mut Vec<u8>) -> u64 {
    use crate::lambda::lam_primitive::Primitive;
    use std::hash::{Hash, Hasher};
    match primitive {
        Primitive::PjsCall(call) => crate::binser::to_vec_reuse(&(&call.prim_name, &call.arg_types, &call.ffi), bytes),
        p => crate::binser::to_vec_reuse(p.compared().as_ref().unwrap_or(p), bytes),
    }
    .expect("the encoding of a primitive");
    let mut hash = std::collections::hash_map::DefaultHasher::new();
    bytes.hash(&mut hash);
    hash.finish()
}

impl<B: super::js_stmt::JsStmt> State<'_, B> {
    /// V: stable_group_switch_cases, C: filtered_switch_case_refs. Expected
    /// O(c + reachable nodes + confirmed equal nodes); collision candidates
    /// are confirmed by eq_approx. Dense case-indexed links preserve the head
    /// and last-member order without allocating one list per group.
    pub(super) fn group_switch_cases(
        &mut self,
        operands: crate::bir::ListId,
        count: usize,
        default: Option<NodeId>,
    ) -> Groups {
        for i in 0..count {
            self.switch_facts(self.source.lists.get(operands)[i]);
        }
        if let Some(default) = default {
            self.switch_facts(default);
        }
        let next = Span {
            start: self.group_indices.len() as u32,
            len: count as u32,
        };
        self.group_indices
            .resize(self.group_indices.len() + count, NONE);
        let mut table = std::mem::take(&mut self.group_table);
        let mut order = std::mem::take(&mut self.group_order);
        let mut heads = std::mem::take(&mut self.group_heads);
        heads.extend(0..count);
        for i in (0..count).rev() {
            self.switch_group_steps += 1;
            let node = self.source.lists.get(operands)[i];
            let facts = self.switch_facts[node.index()];
            if let Some(default) = default {
                let d = self.switch_facts[default.index()];
                if facts.comparable
                    && d.comparable
                    && facts.hash == d.hash
                    && self.switch_equal(node, default)
                {
                    continue;
                }
            }
            let matching = if facts.comparable {
                table
                    .find(facts.hash, |&j| {
                        let candidate = self.source.lists.get(operands)[j];
                        self.switch_facts[candidate.index()].hash == facts.hash
                            && self.switch_equal(node, self.source.lists.get(operands)[heads[j]])
                    })
                    .copied()
            } else {
                None
            };
            if let Some(j) = matching {
                self.group_indices[next.start as usize + i] = heads[j];
                heads[j] = i;
            } else {
                order.push(i);
                if facts.comparable {
                    table.insert_unique(facts.hash, i, |&j| {
                        self.switch_facts[self.source.lists.get(operands)[j].index()].hash
                    });
                }
            }
        }
        order.reverse();
        let groups = Groups {
            heads: Span {
                start: self.group_indices.len() as u32,
                len: order.len() as u32,
            },
            next,
            bodies: Span {
                start: self.group_nodes.len() as u32,
                len: order.len() as u32,
            },
        };
        for &i in &order {
            self.switch_group_steps += 1;
            self.group_nodes.push(self.source.lists.get(operands)[i]);
            self.group_indices.push(heads[i]);
        }
        table.clear();
        order.clear();
        heads.clear();
        self.group_table = table;
        self.group_order = order;
        self.group_heads = heads;
        groups
    }

    /// O(count): record the original case order for small-switch lowering.
    fn ungrouped_cases(&mut self, operands: crate::bir::ListId, count: usize) -> Groups {
        let heads = Span {
            start: self.group_indices.len() as u32,
            len: count as u32,
        };
        self.group_indices.extend(0..count);
        let next = Span {
            start: self.group_indices.len() as u32,
            len: count as u32,
        };
        self.group_indices
            .resize(self.group_indices.len() + count, NONE);
        let bodies = Span {
            start: self.group_nodes.len() as u32,
            len: count as u32,
        };
        self.group_nodes
            .extend_from_slice(&self.source.lists.get(operands)[..count]);
        self.switch_group_steps += count;
        Groups {
            heads,
            next,
            bodies,
        }
    }

    /// O(1): borrow a group's representative bodies from their typed pool.
    pub(super) fn grouped_bodies(&self, groups: &Groups) -> &[NodeId] {
        &self.group_nodes
            [groups.bodies.start as usize..(groups.bodies.start + groups.bodies.len) as usize]
    }

    /// O(count): reserve one output slot per group, plus an optional default.
    pub(super) fn reserve_switch_outputs(&mut self, count: usize) -> Span {
        let run = Span {
            start: self.switch_output_nodes.len() as u32,
            len: count as u32,
        };
        self.switch_output_nodes
            .resize_with(self.switch_output_nodes.len() + count, || None);
        self.switch_output_clauses.resize(
            self.switch_output_clauses.len() + count,
            ClauseMeta {
                should_break: false,
                comment: None,
                loc: None,
            },
        );
        run
    }

    /// One iterative bottom-up visit per source node, memoized across switches.
    /// O(new reachable nodes + edges + immediate payload bytes). No recursion
    /// or allocation per node: traversal and operand scratch are reused.
    pub(super) fn switch_facts(&mut self, root: NodeId) {
        use std::hash::{Hash, Hasher};
        let mut work = std::mem::take(&mut self.switch_work);
        work.push((root, false));
        while let Some((node, done)) = work.pop() {
            if self.switch_facts[node.index()].ready {
                continue;
            }
            let view = self.source.view(node);
            let comparable = matches!(
                view,
                View::Var { .. }
                    | View::Global { .. }
                    | View::Const { .. }
                    | View::Apply { .. }
                    | View::If { .. }
                    | View::Seq { .. }
                    | View::While { .. }
                    | View::Assign { .. }
                    | View::Exit { .. }
                    | View::Prim { .. }
                    | View::StrSwitch { .. }
                    | View::Break
                    | View::Continue
            );
            if !done {
                work.push((node, true));
                Self::switch_operands(view, |child| work.push((child, false)));
                continue;
            }
            self.switch_visits += 1;
            let mut hash = std::collections::hash_map::DefaultHasher::new();
            (self.source.node(node).op() as u8).hash(&mut hash);
            let mut facts = Facts {
                hash: 0,
                ready: true,
                comparable,
            };
            match view {
                View::Var { var } | View::Assign { var, .. } => var.hash(&mut hash),
                View::Global { module } => module.hash(&mut hash),
                View::Const { value } => self.switch_constant_hashes[value.index()].hash(&mut hash),
                View::Exit { label, .. } => label.hash(&mut hash),
                View::Prim { primitive, .. } => {
                    let p = &self.arena.primitive(primitive).primitive;
                    // PrawJsCode is deliberately not reflexive in eq_approx.
                    facts.comparable &=
                        !matches!(p, crate::lambda::lam_primitive::Primitive::PrawJsCode(_));
                    self.switch_primitive_hashes[primitive.index()].hash(&mut hash);
                }
                View::StrSwitch { header, .. } => {
                    let h = self.arena.switch(header);
                    h.has_default.hash(&mut hash);
                    for key in h.keys {
                        let CaseKey::String(key) = key else {
                            unreachable!()
                        };
                        key.hash(&mut hash);
                    }
                }
                _ => {}
            }
            Self::switch_operands(view, |child| {
                let child = self.switch_facts[child.index()];
                child.hash.hash(&mut hash);
                facts.comparable &= child.comparable;
            });
            facts.hash = hash.finish();
            self.switch_facts[node.index()] = facts;
        }
        self.switch_work = work;
    }

    /// Children relevant to eq_approx, in order. O(arity), with borrowed lists.
    fn switch_operands(view: View<'_>, mut visit: impl FnMut(NodeId)) {
        match view {
            View::Apply { callee, args, .. } => {
                visit(callee);
                for &n in args {
                    visit(n);
                }
            }
            View::Prim { args, .. } | View::Exit { args, .. } => {
                for &n in args {
                    visit(n);
                }
            }
            View::If {
                condition,
                then_,
                else_,
            } => {
                visit(condition);
                visit(then_);
                visit(else_);
            }
            View::Seq { first, second } => {
                visit(first);
                visit(second);
            }
            View::While { condition, body } => {
                visit(condition);
                visit(body);
            }
            View::Assign { value, .. } => visit(value),
            View::StrSwitch {
                scrutinee, actions, ..
            } => {
                visit(scrutinee);
                for &n in actions {
                    visit(n);
                }
            }
            _ => {}
        }
    }

    /// `return_case_needs_break` (C:6643) asks `lambda_has_exit` of a case
    /// body: the `HAS_EXIT` flag recorded when the body was built. One read.
    pub(super) fn switch_has_exit(&self, body: NodeId) -> bool {
        self.source.node(body).flags().contains(crate::bir::NodeFlags::HAS_EXIT)
    }

    /// LamArena::eq_approx, confirmed on L nodes after the hash prefilter.
    /// O(compared nodes + payload equality); the work vector is reused.
    fn switch_equal(&mut self, left: NodeId, right: NodeId) -> bool {
        self.switch_comparisons += 1;
        let mut work = std::mem::take(&mut self.switch_pairs);
        work.push((left, right));
        let mut same = true;
        while let Some((left, right)) = work.pop() {
            self.switch_compared += 1;
            let l = self.source.view(left);
            let r = self.source.view(right);
            same = match (l, r) {
                (View::Var { var: a }, View::Var { var: b }) => a == b,
                (View::Global { module: a }, View::Global { module: b }) => a == b,
                (View::Const { value: a }, View::Const { value: b }) => {
                    Self::switch_constants_equal(&self.arena, &mut self.switch_constant_work, a, b)
                }
                (
                    View::Apply {
                        callee: a,
                        args: aa,
                        ..
                    },
                    View::Apply {
                        callee: b,
                        args: bb,
                        ..
                    },
                ) => {
                    work.push((a, b));
                    aa.len() == bb.len()
                }
                (
                    View::Prim {
                        primitive: a,
                        args: aa,
                    },
                    View::Prim {
                        primitive: b,
                        args: bb,
                    },
                ) => {
                    aa.len() == bb.len()
                        && self
                            .arena
                            .primitive(a)
                            .primitive
                            .eq_approx(&self.arena.primitive(b).primitive)
                }
                (View::Exit { label: a, args: aa }, View::Exit { label: b, args: bb }) => {
                    a == b && aa.len() == bb.len()
                }
                (View::Assign { var: a, value: av }, View::Assign { var: b, value: bv }) => {
                    work.push((av, bv));
                    a == b
                }
                (
                    View::If {
                        condition: a,
                        then_: b,
                        else_: c,
                    },
                    View::If {
                        condition: x,
                        then_: y,
                        else_: z,
                    },
                ) => {
                    work.extend([(a, x), (b, y), (c, z)]);
                    true
                }
                (
                    View::Seq {
                        first: a,
                        second: b,
                    },
                    View::Seq {
                        first: x,
                        second: y,
                    },
                )
                | (
                    View::While {
                        condition: a,
                        body: b,
                    },
                    View::While {
                        condition: x,
                        body: y,
                    },
                ) => {
                    work.extend([(a, x), (b, y)]);
                    true
                }
                (
                    View::StrSwitch {
                        scrutinee: a,
                        header: ah,
                        actions: aa,
                    },
                    View::StrSwitch {
                        scrutinee: b,
                        header: bh,
                        actions: bb,
                    },
                ) => {
                    work.push((a, b));
                    let (a, b) = (self.arena.switch(ah), self.arena.switch(bh));
                    aa.len() == bb.len() && a.has_default == b.has_default && a.keys.len() == b.keys.len()
                        && a.keys.iter().zip(b.keys).all(|(a,b)| matches!((a,b), (CaseKey::String(a), CaseKey::String(b)) if a == b))
                }
                (View::Break, View::Break) | (View::Continue, View::Continue) => true,
                _ => false,
            };
            if !same {
                break;
            }
            match (l, r) {
                (View::Apply { args: a, .. }, View::Apply { args: b, .. })
                | (View::Prim { args: a, .. }, View::Prim { args: b, .. })
                | (View::Exit { args: a, .. }, View::Exit { args: b, .. })
                | (View::StrSwitch { actions: a, .. }, View::StrSwitch { actions: b, .. }) => {
                    work.extend(a.iter().copied().zip(b.iter().copied()))
                }
                _ => {}
            }
        }
        work.clear();
        self.switch_pairs = work;
        same
    }

    /// Read a live cold switch plan by its dense handle. O(1).
    pub(super) fn switch_plan(&self, frame: Switch) -> &Plan<B::E> {
        self.switches[frame.0 as usize].as_ref().unwrap()
    }

    /// Resolve the result allocated after a string scrutinee. O(1).
    pub(super) fn switch_child_context(&self, cx: Cx, frame: Switch, index: usize) -> Cx {
        if index == 0 {
            cx
        } else {
            Cx {
                cont: self.switch_plan(frame).target.map_or(cx.cont, Cont::Assign),
                ..cx
            }
        }
    }

    /// The place of the body that is child `index` of the walk among the cases
    /// from 1 on, the default after them: `switch_bodies` turned round. O(1).
    fn switch_place(plan: &Plan<B::E>, index: usize) -> usize {
        let cases = plan.groups.bodies.len as usize;
        let at = match (plan.default, index) {
            (Some(_), 1) => return cases + 1,
            (Some(_), _) => index - 1,
            (None, _) => index,
        };
        if plan.form == Form::General { at } else { cases + 1 - at }
    }

    /// C: compile_switch_*_block_inner: scrutinee V, then `switch_bodies`.
    /// O(number of groups); no body is offered to the traversal twice.
    pub(super) fn switch_children(&self, cx: Cx, frame: Switch, into: &mut Vec<(Cx, NodeId)>) {
        let plan = self.switch_plan(frame);
        into.push((
            Cx {
                cont: Cont::Value(Tail::No),
                ..cx
            },
            plan.scrutinee,
        ));
        let body_cx = Cx {
            cont: plan.target.map_or(cx.cont, Cont::Assign),
            switch_depth: cx.switch_depth + u32::from(plan.form == Form::General),
            asked: cx.asked.part(),
            ..cx
        };
        self.switch_bodies(plan, body_cx, into);
    }

    /// The bodies in the order OCaml compiles them, which numbers loop labels
    /// and decides which question for a module is the first: the default, then
    /// the groups, in an `if` from the last (compiler/core/lam_compile.ml:747,
    /// 756, 793-796). Only a printed `switch` is a switch context. O(number of
    /// groups).
    pub(super) fn switch_bodies(&self, plan: &Plan<B::E>, body_cx: Cx, into: &mut Vec<(Cx, NodeId)>) {
        let bodies = self.grouped_bodies(&plan.groups);
        into.extend(plan.default.map(|n| (body_cx, n)));
        if plan.form == Form::General {
            into.extend(bodies.iter().map(|&n| (body_cx, n)));
        } else {
            into.extend(bodies.iter().rev().map(|&n| (body_cx, n)));
        }
    }

    /// C: compile_switch_value_block / return_case_needs_break. O(statements)
    /// to transfer a completed group's run once to its final child list.
    pub(super) fn switch_child(
        &mut self,
        cx: Cx,
        frame: Switch,
        index: usize,
        child: Probed<B>,
    ) -> Probed<B> {
        let mut out = self.realize(cx, child);
        let plan = self.switches[frame.0 as usize].as_mut().unwrap();
        if index == 0 {
            plan.value = out.value.take();
            if plan.pending_declaration {
                let target = match plan.target {
                    Some(target) => target,
                    None => self.fresh_variable("tmp"),
                };
                let declaration = self.statements.reserve();
                let plan = self.switches[frame.0 as usize].as_mut().unwrap();
                plan.target = Some(target);
                plan.declaration = Some(declaration);
            }
            if self.switch_plan(frame).form != Form::General {
                self.switches[frame.0 as usize].as_mut().unwrap().head = self.statements.reserve();
            }
        } else {
            let start = out.stmts.start;
            if let Some(value) = out.value.take() {
                self.push_effect_value(value);
            }
            let p = self.switch_plan(frame);
            let index = Self::switch_place(p, index);
            let is_default = index > p.groups.bodies.len as usize;
            let source = if is_default {
                p.default.unwrap()
            } else {
                self.grouped_bodies(&p.groups)[index - 1]
            };
            // Js_output.output_as_block opens a branch that is one block.
            self.unnest(start);
            // One rule for every branch, the default included
            // (compiler/core/lam_compile.ml:719-722 output_block_with_source_loc).
            self.locate_switch_run(source, self.statements.since(Span { start, len: 0 }));
            if self.switch_plan(frame).form != Form::General {
                let run = self.statements.trim(Span { start, len: 0 });
                self.switches[frame.0 as usize].as_mut().unwrap().runs[index - 1] = run;
                return Probed::Out(Out {
                    stmts: self.statements.mark(),
                    value: None,
                    finished: out.finished,
                });
            }
            let plan = self.switch_plan(frame);
            let is_default = index > plan.groups.bodies.len as usize;
            let should_break = !is_default
                && out.finished != Finished::True
                && match cx.cont {
                    Cont::Effect(Tail::Return(_)) => {
                        self.switch_has_exit(self.grouped_bodies(&plan.groups)[index - 1])
                    }
                    _ => true,
                };
            // A emits an explicit break inside the body; E and R carry clause
            // metadata. This distinction matters to the legacy JS printer.
            let explicit = should_break && matches!(cx.cont, Cont::Assign(_));
            if explicit {
                let statement = self.js.break_(&mut self.arena, None);
                self.statements.push(statement);
            }
            let run = self.statements.since(Span { start, len: 0 });
            let list = self.statements.take_list(&mut self.js, &mut self.arena, run);
            let block = self.js.block_of(&mut self.arena, list);
            let loc = self.switch_location(source);
            let plan = self.switches[frame.0 as usize].as_mut().unwrap();
            let slot = plan.output.start as usize + index - 1;
            self.switch_output_nodes[slot] = Some(block);
            self.switch_output_clauses[slot] = ClauseMeta {
                should_break: should_break && !explicit,
                comment: None,
                loc,
            };
        }
        // All child statements now belong to their group, except the scrutinee
        // prelude, which stays on the outer statement run.
        Probed::Out(Out {
            stmts: self.statements.mark(),
            value: None,
            finished: out.finished,
        })
    }

    /// C: compile_switch_assignment/effect/return_block_inner. O(case count).
    /// Direct integers retain switch syntax, including zero/one/two cases.
    pub(super) fn finish_switch(&mut self, cx: Cx, frame: Switch) -> Probed<B> {
        let mut plan = self.switches[frame.0 as usize]
            .take()
            .expect("live switch frame");
        // switch_child writes the slot of each case, whatever the order of the walk.
        while self.switches.last().is_some_and(Option::is_none) {
            self.switches.pop();
        }
        if plan.form != Form::General {
            return self.finish_small_switch(cx, &mut plan);
        }
        let scrutinee = plan.value.take().expect("lowered scrutinee");
        let body_cont = plan.target.map_or(cx.cont, Cont::Assign);
        let source_keys = self.arena.pools.switches[plan.header.index()].keys;
        let mut keys = crate::bir::KeySpan {
            start: self.arena.pools.switch_keys.len() as u32,
            len: 0,
        };
        let mut clauses = crate::bir::ClauseSpan {
            start: self.arena.pools.switch_clauses.len() as u32,
            len: 0,
        };
        let mark = self.statements.mark();
        for group in 0..plan.groups.heads.len as usize {
            let mut case = self.group_indices[plan.groups.heads.start as usize + group];
            loop {
                self.append_switch_key(source_keys.start as usize + case);
                keys.len += 1;
                let next = self.group_indices[plan.groups.next.start as usize + case];
                let (action, clause) = if next == NONE {
                    (
                        self.switch_output_nodes[plan.output.start as usize + group].take().expect("lowered switch body"),
                        self.switch_output_clauses[plan.output.start as usize + group],
                    )
                } else {
                    let empty = self.js.list(&mut self.arena, 0, std::iter::empty());
                    let action = self.js.block_of(&mut self.arena, empty);
                    let source = self.source.lists.get(plan.operands)[case];
                    let loc = self.switch_location(source);
                    (
                        action,
                        ClauseMeta {
                            should_break: false,
                            comment: None,
                            loc,
                        },
                    )
                };
                self.statements.push(action);
                self.arena.pools.switch_clauses.push(clause);
                clauses.len += 1;
                if next == NONE {
                    break;
                }
                case = next;
            }
        }
        let mut has_default = plan.default.is_some();
        if has_default {
            let body = self.switch_output_nodes
                [(plan.output.start + plan.output.len - 1) as usize]
                .take()
                .expect("lowered default body");
            if !matches!(body_cont, Cont::Assign(_)) && self.js.is_empty_block(&self.arena, &body) {
                self.js.release_stmt(&mut self.arena, body);
                has_default = false;
            } else {
                self.statements.push(body);
                self.arena.pools.switch_clauses.push(
                    self.switch_output_clauses
                        [(plan.output.start + plan.output.len - 1) as usize],
                );
                clauses.len += 1;
            }
        }
        let actions = self.statements.take_list(&mut self.js, &mut self.arena, self.statements.since(mark));
        let header = self.arena.switch_record(crate::bir::SwitchRecord {
            constants: keys.len,
            keys,
            clauses,
            has_default,
            consts_full: false,
            blocks_full: false,
            dispatch: crate::lambda::SwitchDispatch::Direct,
        });
        let statement = self.js.switch(
            &mut self.arena,
            scrutinee,
            actions,
            header,
            plan.kind != Kind::Integer,
        );
        self.statements.push(statement);
        self.switch_result(cx, &plan)
    }

    /// The result of a string switch: its declaration takes the value when
    /// the dispatch ends in one assignment.
    /// O(trailing holes), amortized linear: trim pops each hole once.
    fn switch_result(&mut self, cx: Cx, plan: &Plan<B::E>) -> Probed<B> {
        if let Some(slot) = plan.declaration {
            let target = plan.target.unwrap();
            let kind = match cx.cont {
                Cont::Declare(kind, _) => kind,
                _ => LetKind::Strict,
            };
            // The declaration hole must survive even when the body is empty.
            let floor = Span {
                start: slot + 1,
                len: 0,
            };
            let run = self.statements.trim(floor);
            let candidate = (run.len > 0 && !plan.constant_test).then(|| Span {
                start: run.start + run.len - 1,
                len: 1,
            });
            if let Some(slot) =
                candidate.and_then(|run| self.single_assignment(run, target))
            {
                let statement = self.statements.take(slot);
                let assignment = self.js.take_value(&mut self.arena, statement);
                let value = self.js.keep_operand(&mut self.arena, assignment, 1);
                self.statements.kill(candidate.unwrap());
                let statement = self.js.declare(&mut self.arena, kind, target, Some(value));
                self.statements.push(statement);
            } else {
                let declaration = self.js.declare(&mut self.arena, kind, target, None);
                self.statements.fill(slot, declaration);
            }
        }
        // `append_output` opens an output that is one block
        // (compiler/core/js_output.ml:131-137).
        if plan.kind != Kind::Named && matches!(cx.cont, Cont::Effect(_)) {
            self.unnest(plan.start.start);
        }
        let value = match cx.cont {
            Cont::Value(_) => Some(self.js.var(&mut self.arena, plan.target.unwrap())),
            _ => None,
        };
        Probed::Out(Out {
            stmts: self.statements.since(plan.start),
            value,
            finished: Finished::False,
        })
    }
}

impl<B: super::js_stmt::JsStmt> State<'_, B> {
    /// O(spelling bytes): append one J case key, interning borrowed spellings.
    /// Scalar tags are copied; source constructor metadata is never cloned.
    fn append_switch_key(&mut self, index: usize) {
        use crate::lambda::{SwitchCaseTag as Tag, SwitchKey};
        let mut keys = std::mem::take(&mut self.arena.pools.switch_keys);
        let key = match &keys[index] {
            CaseKey::String(s) => CaseKey::String(*s),
            CaseKey::Float(s) => CaseKey::Float(*s),
            CaseKey::BigInt(s) => CaseKey::BigInt(*s),
            CaseKey::Lambda(SwitchKey::Int(i)) => CaseKey::Lambda(SwitchKey::Int(*i)),
            CaseKey::Lambda(SwitchKey::Constructor(_)) => {
                unreachable!("named source keys are decoded before J emission")
            }
            CaseKey::JavaScript(tag) => match tag {
                Tag::String(s) => CaseKey::String(self.arena.intern_text(s)),
                Tag::Float(s) => CaseKey::Float(self.arena.intern_text(s)),
                Tag::BigInt(s) => CaseKey::BigInt(self.arena.intern_text(s)),
                Tag::Int(i) => CaseKey::JavaScript(Tag::Int(*i)),
                Tag::Bool(b) => CaseKey::JavaScript(Tag::Bool(*b)),
                Tag::Null => CaseKey::JavaScript(Tag::Null),
                Tag::Undefined => CaseKey::JavaScript(Tag::Undefined),
            },
        };
        keys.push(key);
        self.arena.pools.switch_keys = keys;
    }

    /// Prepare dense payload-indexed hashes once, at the first switch.
    /// O(payload bytes + constant edges); a single serialization buffer is
    /// reused, not allocated per payload or per source occurrence.
    pub(super) fn prepare_switch_hashes(&mut self) {
        use crate::bir::Constant as C;
        use std::hash::{Hash, Hasher};
        let mut bytes = std::mem::take(&mut self.switch_hash_bytes);
        for p in &self.arena.pools.prims[self.switch_primitive_hashes.len()..] {
            self.switch_primitive_hashes.push(primitive_hash(&p.primitive, &mut bytes));
        }
        for c in &self.arena.pools.consts[self.switch_constant_hashes.len()..] {
            let mut h = std::collections::hash_map::DefaultHasher::new();
            match c {
                C::Int(value)
                | C::DecoratedInt {
                    value,
                    native: false,
                    ..
                } => {
                    0u8.hash(&mut h);
                    value.hash(&mut h);
                }
                C::NativeInt(value)
                | C::DecoratedInt {
                    value,
                    native: true,
                    ..
                } => {
                    1u8.hash(&mut h);
                    value.hash(&mut h);
                }
                C::Some(value) => {
                    2u8.hash(&mut h);
                    self.switch_constant_hashes[value.index()].hash(&mut h);
                }
                C::Block { tag, fields } => {
                    3u8.hash(&mut h);
                    crate::binser::to_vec_reuse(tag, &mut bytes).unwrap();
                    bytes.hash(&mut h);
                    for field in self.arena.constant_fields(*fields) {
                        self.switch_constant_hashes[field.index()].hash(&mut h);
                    }
                }
                c => {
                    4u8.hash(&mut h);
                    crate::binser::to_vec_reuse(c, &mut bytes).unwrap();
                    bytes.hash(&mut h);
                }
            }
            self.switch_constant_hashes.push(h.finish());
        }
        bytes.clear();
        self.switch_hash_bytes = bytes;
    }

    /// Lam constant eq_approx. O(compared constant nodes), with an iterative
    /// small work stack, never materializing legacy constant trees.
    fn switch_constants_equal(
        arena: &Bir,
        work: &mut Vec<(crate::bir::ConstId, crate::bir::ConstId)>,
        a: crate::bir::ConstId,
        b: crate::bir::ConstId,
    ) -> bool {
        use crate::bir::Constant as C;
        debug_assert!(work.is_empty());
        work.push((a, b));
        let mut equal = true;
        while let Some((a, b)) = work.pop() {
            if a == b {
                continue;
            }
            let same = match (arena.constant(a), arena.constant(b)) {
                (
                    C::Int(a)
                    | C::DecoratedInt {
                        value: a,
                        native: false,
                        ..
                    },
                    C::Int(b)
                    | C::DecoratedInt {
                        value: b,
                        native: false,
                        ..
                    },
                )
                | (
                    C::NativeInt(a)
                    | C::DecoratedInt {
                        value: a,
                        native: true,
                        ..
                    },
                    C::NativeInt(b)
                    | C::DecoratedInt {
                        value: b,
                        native: true,
                        ..
                    },
                ) => a == b,
                (C::Block { tag: a, fields: af }, C::Block { tag: b, fields: bf }) => {
                    let (af, bf) = (arena.constant_fields(*af), arena.constant_fields(*bf));
                    if a != b || af.len() != bf.len() {
                        false
                    } else {
                        work.extend(af.iter().copied().zip(bf.iter().copied()));
                        true
                    }
                }
                (C::Some(a), C::Some(b)) => {
                    work.push((*a, *b));
                    true
                }
                // All other constants are canonically interned by full payload.
                _ => false,
            };
            if !same {
                equal = false;
                break;
            }
        }

        work.clear();
        equal
    }
}

impl<B: super::js_stmt::JsStmt> State<'_, B> {
    /// V: compile_small_string_switch_assignment/return/effect, one Cx path.
    /// O(statements consumed by J-S3); the direct-body form copies no run.
    fn finish_small_switch(&mut self, cx: Cx, plan: &mut Plan<B::E>) -> Probed<B> {
        let scrutinee = plan.value.take().unwrap();
        if plan.form == Form::Body {
            self.js.release(&mut self.arena, scrutinee);
        } else {
            let index = self.arena.pools.switches[plan.header.index()].keys.start as usize;
            let keys = std::mem::take(&mut self.arena.pools.switch_keys);
            let key = self.switch_key_expression(&keys[index]);
            self.arena.pools.switch_keys = keys;
            let test = self.primitive_literal_comparison(crate::lambda::Comparison::Eq, scrutinee, key, false);
            let yes = plan.runs[0];
            let no = if plan.groups.bodies.len as usize + usize::from(plan.default.is_some()) == 2 {
                plan.runs[1]
            } else {
                self.statements.mark()
            };
            let statement = match plan.target.map_or(cx.cont, Cont::Assign) {
                Cont::Assign(target) => {
                    plan.constant_test = self.is_constant_test(&test);
                    let merged = self.merge_assignments(test, target, yes, no);
                    self.assignment_statement(target, merged)
                }
                Cont::Effect(_) => self.if_statement(test, yes, no),
                _ => unreachable!("small switch branches assign their result"),
            };
            if matches!(cx.cont, Cont::Effect(Tail::No)) && self.js.is_empty_block(&self.arena, &statement) {
                self.js.release_stmt(&mut self.arena, statement);
            } else {
                self.place(plan.head, statement);
            }
        }
        self.switch_result(cx, plan)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lambda::lam_primitive::Primitive as P;
    use crate::lambda::{
        LamLoc, SwitchDispatch, SwitchKey, arena::LamArena, lam_constant::Constant as C,
    };

    fn check(
        keys: &[i32],
        values: &[i32],
        default: Option<i32>,
        complete: bool,
        effect: bool,
        throwing: bool,
        contexts: &[u8],
    ) {
        let mut a = LamArena::new();
        let x = a.var(Ident::new("x", 10, crate::ident::IdentFlags::NONE));
        let actions: Vec<_> = values
            .iter()
            .copied()
            .chain(default)
            .map(|i| {
                let n = a.const_(C::Int { i, comment: None });
                if throwing {
                    a.prim_raw(P::Praise, &[n], LamLoc::NONE)
                } else if effect {
                    a.prim_raw(P::PinitMod, &[n], LamLoc::NONE)
                } else {
                    n
                }
            })
            .collect();
        let actions = a.add_list(&actions);
        let info = a.add_switch(
            complete,
            keys.iter().copied().map(SwitchKey::Int),
            false,
            std::iter::empty(),
            default.is_some(),
            SwitchDispatch::Direct,
        );
        let root = a.switch_raw(x, actions, info);
        super::super::oracle_tests::compare_in_contexts(a, root, None, true, contexts);
    }

    fn string_case(
        count: usize,
        default: bool,
        shared: bool,
        effect: bool,
        throwing: bool,
        nested_scrutinee: bool,
    ) {
        let mut a = LamArena::new();
        let mut x = a.var(Ident::new("x", 10, crate::ident::IdentFlags::NONE));
        if nested_scrutinee {
            let y = a.const_(C::String("a".into()));
            let z = a.const_(C::String("b".into()));
            let actions = a.add_list(&[y, z]);
            let info = a.add_switch(
                true,
                [SwitchKey::Int(0), SwitchKey::Int(1)],
                false,
                std::iter::empty(),
                false,
                SwitchDispatch::Direct,
            );
            x = a.switch_raw(x, actions, info);
        }
        let actions: Vec<_> = (0..count + usize::from(default))
            .map(|i| {
                let n = a.const_(C::Int {
                    i: if shared { 42 } else { i as i32 },
                    comment: None,
                });
                if throwing {
                    a.prim_raw(P::Praise, &[n], LamLoc::NONE)
                } else if effect {
                    a.prim_raw(P::PinitMod, &[n], LamLoc::NONE)
                } else {
                    n
                }
            })
            .collect();
        let actions = a.add_list(&actions);
        let keys: Vec<_> = (0..count).map(|i| format!("case{i}")).collect();
        let info = a.add_str_switch(keys.iter().map(String::as_str), default);
        let root = a.string_switch_raw(x, actions, info);
        super::super::oracle_tests::compare(a, root);
    }

    /// Accesses that are equal have one hash, so that the cases that hold them
    /// are compared: the constructor of the arm is in neither. Interning keeps
    /// two reads apart that differ in it, as each reads its own.
    #[test]
    fn equal_field_accesses_have_one_hash() {
        use crate::bir::{Bir, PrimPayload};
        use crate::lambda::lam_compat::{ArmConstructor, FieldDbgInfo as Read, SetFieldDbgInfo as Write};
        let constructors = [ArmConstructor::UNKNOWN, ArmConstructor::new("Aa"), ArmConstructor::new("Bb")];
        let name = |name: &str| crate::name::Name::new(name);
        let mut accesses = Vec::new();
        for position in [0, 1] {
            for field in ["a", "b"] {
                for constructor in constructors {
                    accesses.push(P::Pfield(position, Read::RecordInline { name: name(field), constructor }));
                    accesses.push(P::Psetfield(position, Write::RecordInlineSet(name(field), constructor)));
                }
                accesses.push(P::Pfield(position, Read::Record { name: name(field) }));
                accesses.push(P::Psetfield(position, Write::RecordSet(name(field))));
            }
        }
        let mut bytes = Vec::new();
        let mut equal = 0;
        for left in &accesses {
            for right in &accesses {
                let same = left.eq_approx(right);
                assert_eq!(same, super::primitive_hash(left, &mut bytes) == super::primitive_hash(right, &mut bytes), "{left:?} and {right:?}");
                equal += usize::from(same);
            }
        }
        // Eight groups of three constructors, eight accesses of a plain record.
        assert_eq!(equal, 8 * 9 + 8);
        let mut bir = Bir::default();
        let ids: std::collections::HashSet<_> =
            accesses.iter().map(|p| bir.intern_prim(PrimPayload { primitive: p.clone(), loc: LamLoc::NONE })).collect();
        assert_eq!(ids.len(), accesses.len());
    }

    #[test]
    fn string_forms_in_all_continuations() {
        for count in 0..=5 {
            for default in [false, true] {
                for shared in [false, true] {
                    for effect in [false, true] {
                        for throwing in [false, true] {
                            string_case(count, default, shared, effect, throwing, false);
                        }
                    }
                }
            }
        }
    }
    #[test]
    fn string_scrutinee_precedes_value_temporary_and_declaration_fold() {
        for count in [0, 1, 2, 3] {
            for default in [false, true] {
                string_case(count, default, false, false, false, true);
            }
        }
    }

    #[test]
    fn loop_children_match_legacy() {
        for string in [false, true] {
            let mut a = LamArena::new();
            let x = a.var(Ident::new("x", 10, crate::ident::IdentFlags::NONE));
            let body = a.while_(x, x);
            let root = if string {
                a.string_switch(x, &[("case", body)], None)
            } else {
                let info = a.add_switch(
                    true,
                    [SwitchKey::Int(0)],
                    true,
                    [],
                    false,
                    SwitchDispatch::Direct,
                );
                let actions = a.add_list(&[body]);
                a.switch_raw(x, actions, info)
            };
            super::super::oracle_tests::compare(a, root);
        }
    }

    #[test]
    fn direct_dispatch_ignores_its_unused_block_partition() {
        let mut a = LamArena::new();
        let x = a.var(Ident::new("x", 10, crate::ident::IdentFlags::NONE));
        let body = a.const_(C::Int {
            i: 42,
            comment: None,
        });
        let ignored = a.prim_raw(
            crate::lambda::lam_primitive::Primitive::PjsApply,
            &[x],
            crate::lambda::LamLoc::NONE,
        );
        let info = a.add_switch(
            true,
            [SwitchKey::Int(0)],
            false,
            [SwitchKey::Int(1)],
            false,
            SwitchDispatch::Direct,
        );
        let actions = a.add_list(&[body, ignored]);
        let root = a.switch_raw(x, actions, info);
        oracle_tests::compare(a, root);
    }

    #[test]
    fn frames_and_facts_are_small() {
        assert_eq!(std::mem::size_of::<Switch>(), 4);
        assert_eq!(std::mem::size_of::<Facts>(), 16);
        assert_eq!(std::mem::size_of::<Plan<<crate::bir::j::rows::Rows as crate::bir::lower::js::Js>::E>>(), 108);
    }
    #[test]
    fn ten_thousand_switch_cases_lower_without_allocations() {
        let mut source = LamArena::new();
        let scrutinee = source.var(Ident::new("tag", 1, crate::ident::IdentFlags::NONE));
        let actions: Vec<_> = (0..10_000)
            .map(|i| source.const_(C::String(format!("value{i}"))))
            .collect();
        let actions = source.add_list(&actions);
        let header = source.add_switch(
            true,
            (0..10_000).map(SwitchKey::Int),
            false,
            std::iter::empty(),
            false,
            SwitchDispatch::Direct,
        );
        let root = source.switch_raw(scrutinee, actions, header);
        let input = crate::bir::bridge::import_lambda(&source, root).unwrap();
        let root = input.root;
        let mut state = State::new(input);
        let run = |state: &mut State<'_>| {
            let out = state.probe(Cx::returning(), root).unwrap();
            let out = state.realize(Cx::returning(), out);
            for node in state.statements.statements(out.stmts) {
                state.arena.release(node);
            }
            if let Some(value) = out.value {
                state.arena.release(crate::bir::lower::out::row(value));
            }
            state.statements.kill(out.stmts);
        };
        let lists = state.arena.lists.storage_shape().0;
        let keys = state.arena.pools.switch_keys.len();
        run(&mut state);
        state
            .arena
            .lists
            .reserve_test_growth(state.arena.lists.storage_shape().0 - lists);
        state
            .arena
            .pools
            .switch_keys
            .reserve(state.arena.pools.switch_keys.len() - keys);
        state
            .arena
            .pools
            .switch_clauses
            .reserve(state.arena.pools.switch_clauses.len());
        state.group_indices.reserve(state.group_indices.len());
        state.group_nodes.reserve(state.group_nodes.len());
        state
            .switch_output_nodes
            .reserve(state.switch_output_nodes.len());
        state
            .switch_output_clauses
            .reserve(state.switch_output_clauses.len());
        state.free.reserve_repeat();
        state.arena.js_scope.as_mut().unwrap().reserve_repeat();
        let capacities = |s: &State<'_>| {
            [
                s.arena.nodes.capacity(),
                s.arena.lists.storage_shape().1,
                s.arena.pools.switch_keys.capacity(),
                s.arena.pools.switch_clauses.capacity(),
                s.group_indices.capacity(),
                s.group_nodes.capacity(),
                s.group_heads.capacity(),
                s.group_order.capacity(),
                s.group_table.capacity(),
                s.switch_output_nodes.capacity(),
                s.switch_output_clauses.capacity(),
                s.switches.capacity(),
                s.switch_hash_bytes.capacity(),
                s.arena.free_nodes.capacity(),
                s.arena.release_stack.capacity(),
            ]
        };
        let before = capacities(&state);
        let visits = state.source_steps;
        let grouping = state.switch_group_steps;
        let scope_before = state.arena.js_scope.as_ref().unwrap().capacities();
        let allocations = allocation_counter::measure(|| run(&mut state));
        assert_eq!(state.arena.js_scope.as_ref().unwrap().capacities(), scope_before);
        println!("whole switch: {allocations:?}");
        assert_eq!(allocations.count_total, 0);
        assert_eq!(capacities(&state), before);
        assert_eq!(state.source_steps - visits, 10_002);
        assert_eq!(state.switch_group_steps - grouping, 20_000);
        assert_eq!(std::mem::size_of::<Groups>(), 24);
    }

    #[test]
    fn ten_thousand_cases_have_linear_comparison_counts() {
        for mode in 0..3 {
            let mut a = LamArena::new();
            let x = a.var(Ident::new("x", 10, crate::ident::IdentFlags::NONE));
            let actions: Vec<_> = (0..10_000)
                .map(|i| {
                    a.const_(C::Int {
                        i: match mode {
                            0 => i,
                            1 => i / 2,
                            _ => 0,
                        },
                        comment: None,
                    })
                })
                .collect();
            let actions = a.add_list(&actions);
            let info = a.add_switch(
                true,
                (0..10_000).map(SwitchKey::Int),
                false,
                std::iter::empty(),
                false,
                SwitchDispatch::Direct,
            );
            let root = a.switch_raw(x, actions, info);
            let input = crate::bir::bridge::import_lambda(&a, root).unwrap();
            let root = input.root;
            let mut state = State::new(input);
            let out = state.probe(Cx::returning(), root).unwrap();
            assert_eq!(state.switch_visits, 10_000);
            let comparisons = [0, 5_000, 9_999][mode];
            assert_eq!(state.switch_comparisons, comparisons);
            assert_eq!(state.switch_compared, comparisons);
            assert_eq!(state.source_steps, [10_002, 5_002, 3][mode]);
            let result = state.complete(Cx::returning(), out);
            result
                .program
                .arena
                .validate(Some(result.program.root))
                .unwrap();
        }
    }

    #[test]
    fn ten_thousand_nested_switches_use_the_explicit_traversal() {
        for context in 0..5 {
            let mut a = LamArena::new();
            let mut body = a.const_(C::Int {
                i: 42,
                comment: None,
            });
            let info = a.add_switch(
                true,
                [SwitchKey::Int(0)],
                false,
                std::iter::empty(),
                false,
                SwitchDispatch::Direct,
            );
            for _ in 0..10_000 {
                let scrutinee = a.var(Ident::new("x", 10, crate::ident::IdentFlags::NONE));
                let actions = a.add_list(&[body]);
                body = a.switch_raw(scrutinee, actions, info);
            }
            let mut input = crate::bir::bridge::import_lambda(&a, body).unwrap();
            let var = input.arena.new_var_id(crate::name::Name::new("result"), 11);
            input
                .idents
                .push(Ident::new("result", 11, crate::ident::IdentFlags::NONE));
            let cx = match context {
                0 => Cx::value(),
                1 => Cx::declare(LetKind::Strict, var),
                2 => Cx::assign(var),
                3 => Cx::effect(),
                _ => Cx::returning(),
            };
            let root = input.root;
            let mut state = State::new(input);
            let out = state.probe(cx, root).unwrap();
            assert_eq!(state.source_steps, 20_001);
            assert_eq!(state.switch_visits, 10_000);
            assert_eq!(state.switch_comparisons, 0);
            let result = state.complete(cx, out);
            result
                .program
                .arena
                .validate(Some(result.program.root))
                .unwrap();
        }
    }

    #[test]
    fn scrutinee_statements_follow_the_declaration() {
        let mut a = LamArena::new();
        let arg = a.var(Ident::new("x", 10, crate::ident::IdentFlags::NONE));
        let effect = a.prim_raw(P::PinitMod, &[arg], LamLoc::NONE);
        let scrutinee = a.seq_raw(effect, arg);
        let body = a.const_(C::Int {
            i: 42,
            comment: None,
        });
        let actions = a.add_list(&[body]);
        let info = a.add_switch(
            true,
            [SwitchKey::Int(0)],
            false,
            std::iter::empty(),
            false,
            SwitchDispatch::Direct,
        );
        let root = a.switch_raw(scrutinee, actions, info);
        super::super::oracle_tests::compare(a, root);
    }

    #[test]
    fn value_matches_legacy() {
        check(
            &[0, 1, 2],
            &[10, 20, 30],
            Some(40),
            false,
            false,
            false,
            &[0],
        );
    }
    #[test]
    fn declaration_matches_legacy() {
        check(
            &[0, 1, 2],
            &[10, 20, 30],
            Some(40),
            false,
            false,
            false,
            &[2],
        );
    }
    #[test]
    fn assignment_matches_legacy() {
        check(
            &[0, 1, 2],
            &[10, 20, 30],
            Some(40),
            false,
            false,
            false,
            &[3],
        );
    }
    #[test]
    fn effect_matches_legacy() {
        check(
            &[0, 1, 2],
            &[10, 20, 30],
            Some(40),
            false,
            true,
            false,
            &[1],
        );
    }
    #[test]
    fn return_matches_legacy() {
        check(
            &[0, 1, 2],
            &[10, 20, 30],
            Some(40),
            false,
            false,
            false,
            &[4],
        );
    }
    #[test]
    fn step1_drops_equal_default() {
        check(
            &[0, 1, 2],
            &[40, 20, 40],
            Some(40),
            false,
            true,
            false,
            &[0, 1, 2, 3, 4],
        );
    }
    #[test]
    fn step2_two_interleaved_groups() {
        check(
            &[0, 1, 2, 3],
            &[10, 20, 10, 20],
            Some(40),
            false,
            true,
            false,
            &[0, 1, 2, 3, 4],
        );
    }
    #[test]
    fn step3_direct_integer_small_forms_remain_switches() {
        for count in 0..=2 {
            let keys: Vec<_> = (0..count).collect();
            let values: Vec<_> = (10..10 + count).collect();
            check(
                &keys,
                &values,
                Some(40),
                false,
                false,
                false,
                &[0, 1, 2, 3, 4],
            );
            check(&keys, &values, None, true, false, false, &[0, 1, 2, 3, 4]);
        }
    }
    #[test]
    fn step4_finished_clauses_do_not_break() {
        check(
            &[0, 1, 2],
            &[10, 20, 30],
            Some(40),
            false,
            false,
            true,
            &[0, 1, 2, 3, 4],
        );
    }
    #[test]
    fn step5_empty_effect_switch_is_scrutinee() {
        check(
            &[0, 1, 2],
            &[10, 20, 30],
            Some(40),
            false,
            false,
            false,
            &[1],
        );
    }
}
