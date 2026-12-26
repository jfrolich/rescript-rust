//! Named constructor dispatch (V: compile_named_variant_switch_*_statements).
//! Each side uses the common switch planner; source bodies are scheduled once.
use super::switch::{Form, Kind, Switch};
use super::*;
use crate::bir::{CaseKey, SwitchHeader, SwitchId};
use crate::lambda::{SwitchCaseTag as Tag, SwitchDispatch, SwitchKey};
use crate::types::{VariantConstructorCase as Case, VariantLiteralTag as Literal};

/// Handle passed through SourceProbe; cold dispatch state stays in a pool.
#[derive(Clone, Copy)]
pub(super) struct Variant(pub u32);

/// A named side and the run emitted when its scheduled bodies finish.
struct Side {
    frame: Switch,
    count: usize,
    run: Span,
    block: bool,
}

#[derive(Clone, Copy)]
struct Imported { keys: crate::bir::KeySpan, tag_name: crate::bir::StrId }
#[derive(Default)]
pub(super) struct Metadata {
    switches: Vec<Option<Imported>>,
    numbers: Vec<[Option<crate::bir::ConstId>; 2]>,
}
#[cfg(test)]
impl Metadata {
    /// How many switch headers have a row.
    pub(super) fn rows(&self) -> usize {
        self.switches.len()
    }
}
/// Import immutable spelling/number descriptors into unit pools, never plans:
/// a row for each switch header `metadata` has none for. Called for the unit, and
/// again after the body of another module's function was imported into it.
/// Cost: Expected O(H + K + B + U): scans H new switch headers and K keys, normalizes/interns B
/// literal/name bytes, initializes U new dense numeric rows, and appends one converted key
/// per named case. Hash collision comparisons add their byte cost.
pub(super) fn import_switches(arena: &mut Bir, metadata: &mut Metadata) {
    let switches = std::mem::take(&mut arena.pools.switches);
    let mut keys = std::mem::take(&mut arena.pools.switch_keys);
    let mut bigint = String::new();
    for h in &switches[metadata.switches.len()..] {
        let SwitchDispatch::Variant(facts) = &h.dispatch else { metadata.switches.push(None); continue };
        let view = SwitchHeader { keys: &keys[h.keys.start as usize..(h.keys.start + h.keys.len) as usize],
            clauses: &[], constants: h.constants, consts_full: h.consts_full, blocks_full: h.blocks_full,
            has_default: h.has_default, dispatch: &h.dispatch };
        if is_untagged(&view) { metadata.switches.push(None); continue; }
        let tag_name = arena.intern_text(facts.tag_name.as_deref().unwrap_or("TAG"));
        let start = keys.len() as u32;
        for i in 0..h.keys.len as usize {
            let key = &keys[h.keys.start as usize + i];
            let literal = match key {
                CaseKey::Lambda(SwitchKey::Constructor(Case::Constant(tag))) => &tag.literal,
                CaseKey::Lambda(SwitchKey::Constructor(Case::Block(block))) => &block.tag().literal,
                _ => unreachable!("variant constructor key"),
            };
            let key = match literal {
                Literal::String(s) => CaseKey::String(arena.intern_text(s)),
                Literal::Float(s) => {
                    let text = arena.intern_text(s);
                    let value = arena.intern_float(s);
                    metadata.numbers.resize(arena.pools.strings.len(), [None; 2]);
                    metadata.numbers[text.index()][0] = Some(value);
                    CaseKey::Float(text)
                }
                Literal::BigInt(s) => {
                    let text = arena.intern_text(s);
                    let positive = crate::types::typecore::parse_bigint_literal_into(s, &mut bigint);
                    bigint.insert(0, if positive { '+' } else { '-' });
                    let canonical = arena.intern_text(&bigint);
                    let value = arena.intern_const(crate::bir::Constant::BigInt(canonical));
                    bigint.clear();
                    metadata.numbers.resize(arena.pools.strings.len(), [None; 2]);
                    metadata.numbers[text.index()][1] = Some(value);
                    CaseKey::BigInt(text)
                }
                Literal::Int(i) => CaseKey::JavaScript(Tag::Int(i64::from(*i as i32))),
                Literal::Bool(b) => CaseKey::JavaScript(Tag::Bool(*b)),
                Literal::Null => CaseKey::JavaScript(Tag::Null),
                Literal::Undefined => CaseKey::JavaScript(Tag::Undefined),
            };
            keys.push(key);
        }
        metadata.switches.push(Some(Imported { keys: crate::bir::KeySpan { start, len: h.keys.len }, tag_name }));
    }
    arena.pools.switches = switches;
    arena.pools.switch_keys = keys;
}

#[derive(Default)]
struct Sides([Option<Side>; 2]);
impl Sides {
    /// Cost: O(1): inspects at most the two fixed side slots and writes the first empty one.
    fn push(&mut self, side: Side) {
        let slot = self.0.iter_mut().find(|side| side.is_none()).expect("at most two named sides");
        *slot = Some(side);
    }
    /// Cost: O(1): tests the two fixed side slots.
    fn len(&self) -> usize { usize::from(self.0[0].is_some()) + usize::from(self.0[1].is_some()) }
    /// Cost: O(1): constructs an iterator over at most two optional side slots; consuming it
    /// inspects at most two slots.
    fn iter(&self) -> impl Iterator<Item = &Side> { self.0.iter().flatten() }
}
impl std::ops::Index<usize> for Sides {
    type Output = Side;
    /// Cost: O(1): indexes and unwraps one of the two fixed side slots.
    fn index(&self, index: usize) -> &Side { self.0[index].as_ref().expect("initialized named side") }
}
impl std::ops::IndexMut<usize> for Sides {
    /// Cost: O(1): mutably indexes and unwraps one of the two fixed side slots.
    fn index_mut(&mut self, index: usize) -> &mut Side { self.0[index].as_mut().expect("initialized named side") }
}

/// One named dispatch, never copied down a walk. `E` is the interface's
/// expression: the bound scrutinee is held as a handle.
pub(super) struct Plan<E> {
    scrutinee: NodeId,
    cont: Cont,
    start: Span,
    target: Option<VarId>,
    value: Option<E>,
    sides: Sides,
    active: usize,
    mixed: bool,
    head: u32,
    tag_name: crate::bir::StrId,
    literals: u8,
}

/// V: untagged_switch precondition. O(keys), borrowed metadata only.
pub(super) fn is_untagged(h: &SwitchHeader<'_>) -> bool {
    let SwitchDispatch::Variant(facts) = &h.dispatch else {
        return false;
    };
    let n = h.constants as usize;
    !facts.block_types.is_empty()
        && ((h.consts_full && n == 0) || !(h.blocks_full && n == h.keys.len()))
        && h.keys[..n].iter().all(|k| {
            matches!(
                k,
                CaseKey::Lambda(SwitchKey::Constructor(Case::Constant(_)))
            )
        })
        && h.keys[n..].iter().all(|k| {
            matches!(
                k,
                CaseKey::Lambda(SwitchKey::Constructor(Case::Block(
                    crate::types::VariantBlock::Untagged { .. }
                )))
            )
        })
}

impl<B: super::js_stmt::JsStmt> State<'_, B> {
    /// V: compile_named_variant_switch_*_statements / uses_named_variant_switch.
    /// O(keys + fingerprint/grouping work), with two bounded side plans, and one
    /// step per node of a default that both sides have: the second gets a copy.
    pub(super) fn named_variant(
        &mut self,
        cx: Cx,
        scrutinee: NodeId,
        operands: crate::bir::ListId,
        header: SwitchId,
    ) -> Result<Variant, Unsupported> {
        let h = self.arena.switch(header);
        let n = h.constants as usize;
        let total = h.keys.len();
        let const_full = h.consts_full;
        let block_full = h.blocks_full;
        let default = h
            .has_default
            .then(|| self.source.lists.get(operands)[total]);
        let SwitchDispatch::Variant(facts) = &h.dispatch else {
            unreachable!("named representation")
        };
        let literals = facts.literal_tags.iter().fold(0, |bits, tag| {
            bits | match tag {
                Literal::Null => 1,
                Literal::Undefined => 2,
                _ => 4,
            }
        });
        let imported = self.named_metadata.switches[header.index()].expect("imported named metadata");
        let tag_name = imported.tag_name;
        let start = self.statements.mark();
        let binding = match cx.cont {
            Cont::Value(_) => Some((LetKind::Strict, self.fresh_variable("tmp"))),
            Cont::Declare(kind, var) => Some((kind, var)),
            _ => None,
        };
        if let Some((kind, var)) = binding {
            let statement = self.js.declare(&mut self.arena, kind, var, None);
            self.statements.push(statement);
        }
        let target = binding.map(|(_, var)| var);
        let body_cx = Cx {
            cont: target.map_or(cx.cont, Cont::Assign),
            ..cx
        };
        let selected = if total == 0 || n == total && block_full {
            Some(false)
        } else if n == 0 && const_full {
            Some(true)
        } else {
            None
        };
        let mut sides = Sides::default();
        for block in [false, true] {
            if selected.is_some_and(|selected| selected != block) {
                continue;
            }
            let range = if block { n..total } else { 0..n };
            let full = if block { block_full } else { const_full };
            let mut fallback = if full { None } else { default };
            // compiler/core/lam_compile.ml:884-890: the default is compiled for
            // the constants and again for the blocks.
            if block && !const_full && selected.is_none() {
                fallback = fallback.map(|default| self.copy_source(default));
            }
            let actions = self.source.lists.slice_append(operands, range.start, range.len(), fallback);
            let side_header = self.arena.switch_record(crate::bir::SwitchRecord {
                keys: crate::bir::KeySpan { start: imported.keys.start + range.start as u32, len: range.len() as u32 },
                clauses: crate::bir::ClauseSpan { start: 0, len: 0 },
                constants: range.len() as u32,
                consts_full: full,
                blocks_full: false,
                has_default: fallback.is_some(),
                dispatch: SwitchDispatch::Direct,
            });
            let frame = self.plan_switch(body_cx, scrutinee, actions, side_header, Kind::Named)?;
            let side = self.switch_plan(frame);
            sides.push(Side {
                frame,
                count: side.groups.bodies.len as usize + usize::from(side.default.is_some()),
                run: Span::default(),
                block,
            });
        }
        let frame = Variant(self.variants.len() as u32);
        self.variants.push(Some(Plan {
            scrutinee,
            cont: cx.cont,
            start,
            target,
            value: None,
            sides,
            active: 0,
            mixed: selected.is_none(),
            head: 0,
            tag_name,
            literals,
        }));
        Ok(frame)
    }

    /// V: switch_case_expr. O(literal spelling), one owned J literal.
    pub(super) fn switch_key_expression(&mut self, key: &CaseKey) -> B::E {
        match key {
            CaseKey::String(text) => self.js.str(&mut self.arena, *text),
            CaseKey::Float(text) | CaseKey::BigInt(text) => {
                let slot = usize::from(matches!(key, CaseKey::BigInt(_)));
                let value = self.named_metadata.numbers[text.index()][slot].expect("imported numeric constructor");
                self.js.number(&mut self.arena, value)
            }
            CaseKey::Lambda(SwitchKey::Int(i)) => self.js.int_literal(&mut self.arena, *i),
            CaseKey::JavaScript(tag) => match tag {
                Tag::String(s) => self.js.string(&mut self.arena, s),
                Tag::Int(i) if i32::try_from(*i).is_ok() => self.js.int_literal(&mut self.arena, *i as i32),
                Tag::Int(i) => {
                    use std::fmt::Write;
                    let mut spelling = std::mem::take(&mut self.switch_spelling);
                    debug_assert!(spelling.is_empty());
                    write!(&mut spelling, "{i}").unwrap();
                    let value = self.arena.intern_float(&spelling);
                    spelling.clear(); self.switch_spelling = spelling;
                    self.js.number(&mut self.arena, value)
                }
                Tag::Float(s) => {
                    let value = self.arena.intern_float(s);
                    self.js.number(&mut self.arena, value)
                }
                Tag::BigInt(s) => {
                    let mut spelling = std::mem::take(&mut self.switch_spelling);
                    debug_assert!(spelling.is_empty());
                    let positive = crate::types::typecore::parse_bigint_literal_into(s, &mut spelling);
                    spelling.insert(0, if positive { '+' } else { '-' });
                    let text = self.arena.intern_text(&spelling);
                    spelling.clear(); self.switch_spelling = spelling;
                    let value = self.arena.intern_const(crate::bir::Constant::BigInt(text));
                    self.js.number(&mut self.arena, value)
                }
                Tag::Bool(b) => self.js.boolean(&mut self.arena, *b),
                Tag::Null => self.js.null(&mut self.arena),
                Tag::Undefined => self.js.undefined(&mut self.arena, false),
            },
            _ => unreachable!("lowered switch key"),
        }
    }

    /// V: named_variant_switch_needs_bound_scrutinee. O(1): the mixed shape
    /// selected at entry needs at most one binding, even for a pure expression.
    fn bind_named_scrutinee(&mut self, plan: &mut Plan<B::E>, value: B::E) {
        plan.value = Some(
            if plan.mixed && !matches!(self.js.kind(&self.arena, B::of(&value)), row::Kind::Var | row::Kind::Qualified) {
                let var = self.fresh_variable("tmp");
                let statement =
                    self.js.declare(&mut self.arena, LetKind::Strict, var, Some(value));
                self.statements.push(statement);
                self.js.var(&mut self.arena, var)
            } else {
                value
            },
        );
    }

    /// Read the shared scrutinee, a variable or one of another module. O(1).
    fn named_scrutinee(&mut self, plan: &mut Plan<B::E>) -> B::E {
        if plan.mixed {
            let value = plan.value.as_ref().unwrap();
            match self.js.var_of(&self.arena, B::of(value)) {
                Some(var) => self.js.var(&mut self.arena, var),
                None => self.js.copy_leaf(&mut self.arena, B::of(value)),
            }
        } else {
            plan.value.take().unwrap()
        }
    }

    /// C: source child order, constants then blocks. O(number of groups).
    pub(super) fn variant_children(&self, cx: Cx, frame: Variant, into: &mut Vec<(Cx, NodeId)>) {
        let plan = self.variants[frame.0 as usize].as_ref().unwrap();
        into.push((
            Cx {
                cont: Cont::Value(Tail::No),
                ..cx
            },
            plan.scrutinee,
        ));
        for side in plan.sides.iter() {
            let p = self.switch_plan(side.frame);
            let body_cx = Cx {
                cont: plan.target.map_or(cx.cont, Cont::Assign),
                switch_depth: cx.switch_depth + u32::from(p.form == Form::General),
                ..cx
            };
            self.switch_bodies(p, body_cx, into);
        }
    }

    /// Finish a side and activate the next before its first source child.
    /// O(1) side transitions (at most two), plus the common switch costs.
    fn advance_variant(&mut self, cx: Cx, plan: &mut Plan<B::E>, finish: bool) {
        let cx = Cx {
            cont: plan.target.map_or(plan.cont, Cont::Assign),
            ..cx
        };
        if finish {
            let side = &mut plan.sides[plan.active];
            let Probed::Out(out) = self.finish_switch(cx, side.frame) else {
                unreachable!("switch never probes")
            };
            if let Some(value) = out.value {
                self.js.release(&mut self.arena, value);
            }
            side.run = out.stmts;
            plan.active += 1;
        }
        while plan.active < plan.sides.len() {
            let side = &plan.sides[plan.active];
            let frame = side.frame;
            let block = side.block;
            let has_keys = !self
                .arena
                .switch(self.switch_plan(frame).header)
                .keys
                .is_empty();
            let value = if has_keys {
                let value = self.named_scrutinee(plan);
                if block {
                    self.js.dot(&mut self.arena, value, plan.tag_name, crate::js_ir::arena::FieldPos::NONE, true)
                } else {
                    value
                }
            } else {
                self.js.undefined(&mut self.arena, false)
            };
            let start = self.statements.mark();
            let head = if self.switch_plan(frame).form != Form::General {
                self.statements.reserve()
            } else {
                0
            };
            let p = self.switches[frame.0 as usize].as_mut().unwrap();
            p.start = start;
            p.head = head;
            p.value = Some(value);
            if plan.sides[plan.active].count > 0 {
                break;
            }
            let Probed::Out(out) = self.finish_switch(cx, frame) else {
                unreachable!()
            };
            if let Some(value) = out.value {
                self.js.release(&mut self.arena, value);
            }
            plan.sides[plan.active].run = out.stmts;
            plan.active += 1;
        }
    }

    /// Consume one source child in its scheduled continuation. O(1), plus
    /// the common group's statement transfer at its last child.
    pub(super) fn variant_child(
        &mut self,
        cx: Cx,
        frame: Variant,
        index: usize,
        child: Probed<B>,
    ) -> Probed<B> {
        let mut plan = self.variants[frame.0 as usize].take().unwrap();
        if index == 0 {
            let out = self.realize(cx, child);
            self.bind_named_scrutinee(&mut plan, out.value.unwrap());
            if plan.mixed {
                plan.head = self.statements.reserve();
            }
            self.advance_variant(cx, &mut plan, false);
        } else {
            let before: usize = plan.sides.iter().take(plan.active).map(|s| s.count).sum();
            let local = index - before;
            let side = &plan.sides[plan.active];
            self.switch_child(cx, side.frame, local, child);
            if local == side.count {
                self.advance_variant(cx, &mut plan, true);
            }
        }
        self.variants[frame.0 as usize] = Some(plan);
        Probed::Out(Out {
            stmts: self.statements.mark(),
            value: None,
            finished: Finished::False,
        })
    }

    /// V: is_int_tag. O(1), using literal-kind facts recorded at entry.
    fn named_literal_test(&mut self, plan: &mut Plan<B::E>) -> B::E {
        let flags = plan.literals;
        let eq = |state: &mut Self, plan: &mut Plan<B::E>, null| {
            let left = state.named_scrutinee(plan);
            let right = if null { state.js.null(&mut state.arena) } else { state.js.undefined(&mut state.arena, false) };
            state.js.bin(&mut state.arena, crate::js_ir::BinOp::EqEqEq, left, right)
        };
        if flags & 4 == 0 && flags & 3 != 0 {
            if flags & 3 == 3 {
                let a = eq(self, plan, true);
                let b = eq(self, plan, false);
                return self.js.bin(&mut self.arena, crate::js_ir::BinOp::Or, a, b);
            }
            return eq(self, plan, flags & 1 != 0);
        }
        let null = (flags & 1 != 0).then(|| eq(self, plan, true));
        let value = self.named_scrutinee(plan);
        let typeof_ = self.js.typeof_plain(&mut self.arena, value);
        let object = self.js.string(&mut self.arena, "object");
        let test = self.js.bin(
            &mut self.arena,
            crate::js_ir::BinOp::NotEqEq,
            typeof_,
            object,
        );
        if let Some(null) = null {
            self.js.bin(&mut self.arena, crate::js_ir::BinOp::Or, null, test)
        } else {
            test
        }
    }

    /// V: dispatch_named_variant_branches / compile_effect_if. O(statements
    /// consumed by J-S3); the two branch runs enter child lists once.
    pub(super) fn finish_variant(&mut self, cx: Cx, frame: Variant) -> Probed<B> {
        let mut plan = self.variants[frame.0 as usize].take().unwrap();
        while self.variants.last().is_some_and(Option::is_none) {
            self.variants.pop();
        }
        if plan.mixed {
            let test = self.named_literal_test(&mut plan);
            let statement = self.if_statement(test, plan.sides[0].run, plan.sides[1].run);
            if matches!(cx.cont, Cont::Effect(Tail::No)) && self.js.is_empty_block(&self.arena, &statement) {
                self.js.release_stmt(&mut self.arena, statement);
            } else {
                self.place(plan.head, statement);
            }
        }
        if let Some(value) = plan.value.take() {
            self.js.release(&mut self.arena, value);
        }
        // `append_output` opens an output that is one block, whatever the
        // continuation (compiler/core/js_output.ml:131-137).
        self.unnest(plan.start.start);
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lambda::{
        LamLoc, arena::LamArena, lam_constant::Constant as C, lam_primitive::Primitive as P,
    };

    fn check(
        counts: [usize; 2],
        full: [bool; 2],
        default: bool,
        effect: bool,
        shared: bool,
        literal: Literal,
        scrutinee_call: bool,
    ) {
        let [constants, blocks] = counts;
        let mut a = LamArena::new();
        let mut x = a.var(Ident::new("x", 10, crate::ident::IdentFlags::NONE));
        if scrutinee_call {
            x = a.prim_raw(P::PinitMod, &[x], LamLoc::NONE);
        }
        let make_keys = |count, block| {
            (0..count)
                .map(|i| {
                    let tag = crate::types::VariantTag {
                        name: crate::name::Name::new(&format!("C{i}")),
                        literal: if i == 0 {
                            literal.clone()
                        } else {
                            Literal::String(format!("C{i}"))
                        },
                    };
                    SwitchKey::Constructor(if block {
                        Case::Block(crate::types::VariantBlock::Tagged(
                            crate::types::variant_runtime::TaggedBlock {
                                tag,
                                tag_name: Some("kind".into()),
                            },
                        ))
                    } else {
                        Case::Constant(tag)
                    })
                })
                .collect::<Vec<_>>()
        };
        let const_keys = make_keys(constants, false);
        let block_keys = make_keys(blocks, true);
        let actions: Vec<_> = (0..constants + blocks + usize::from(default))
            .map(|i| {
                let value = a.const_(C::Int {
                    i: if shared { 42 } else { i as i32 },
                    comment: None,
                });
                if effect {
                    a.prim_raw(P::PinitMod, &[value], LamLoc::NONE)
                } else {
                    value
                }
            })
            .collect();
        let actions = a.add_list(&actions);
        let info = a.add_switch(
            full[0],
            const_keys,
            full[1],
            block_keys,
            default,
            SwitchDispatch::Variant(crate::types::VariantMatchingFacts {
                tag_name: Some("kind".into()),
                literal_tags: vec![literal, Literal::String("other".into())],
                block_types: vec![],
            }),
        );
        let root = a.switch_raw(x, actions, info);
        super::super::oracle_tests::compare(a, root);
    }

    #[test]
    fn named_forms_in_every_continuation() {
        for constants in 0..=3 {
            for blocks in 0..=3 {
                for full in [[false, false], [true, false], [false, true], [true, true]] {
                    for default in [false, true] {
                        for shared in [false, true] {
                            for effect in [false, true] {
                                check(
                                    [constants, blocks],
                                    full,
                                    default,
                                    effect,
                                    shared,
                                    Literal::String("C0".into()),
                                    false,
                                );
                            }
                        }
                    }
                }
            }
        }
    }
    /// `switch x { | C => 0 | K(_) => 1 | _ => default }`, both sides incomplete.
    fn with_default(a: &mut LamArena, default: crate::lambda::arena::Lam) -> crate::lambda::arena::Lam {
        let tag = crate::types::VariantTag { name: crate::name::Name::new("C"), literal: Literal::String("C".into()) };
        let block = SwitchKey::Constructor(Case::Block(crate::types::VariantBlock::Tagged(
            crate::types::variant_runtime::TaggedBlock { tag: tag.clone(), tag_name: Some("kind".into()) },
        )));
        let [zero, one] = [0, 1].map(|i| a.const_(C::Int { i, comment: None }));
        let actions = a.add_list(&[zero, one, default]);
        let info = a.add_switch(false, [SwitchKey::Constructor(Case::Constant(tag))], false, [block], true,
            SwitchDispatch::Variant(crate::types::VariantMatchingFacts {
                tag_name: Some("kind".into()), literal_tags: vec![Literal::String("C".into())], block_types: vec![],
            }));
        let x = a.var(Ident::new("x", 10, crate::ident::IdentFlags::NONE));
        a.switch_raw(x, actions, info)
    }

    /// The default is lowered for the constants and again for the blocks. Each
    /// time it has variables, a label and a function of its own, and the text is
    /// that of the backend in use, which compiles it twice.
    #[test]
    fn a_default_of_both_sides_binds_in_each() {
        use crate::lambda::lam_compat::LetKind;
        let id = |name: &str, stamp| Ident::new(name, stamp, crate::ident::IdentFlags::NONE);
        let effect = |a: &mut LamArena, name: &str| {
            let x = a.var(id(name, 10));
            a.prim_raw(P::PinitMod, &[x], LamLoc::NONE)
        };
        let bound = |a: &mut LamArena| {
            let (value, y) = (effect(a, "x"), a.var(id("y", 11)));
            let body = a.prim_raw(P::PinitMod, &[y], LamLoc::NONE);
            let body = a.seq_raw(body, y);
            a.let_(LetKind::Strict, id("y", 11), value, body)
        };
        let caught = |a: &mut LamArena| {
            let (test, value, z) = (a.var(id("t", 14)), effect(a, "x"), a.var(id("z", 12)));
            let (exit, other) = (a.static_raise(3, &[value]), effect(a, "x"));
            let body = a.if_raw(test, exit, other);
            a.static_catch(body, 3, &[id("z", 12)], z)
        };
        let function = |a: &mut LamArena| {
            let body = bound(a);
            a.function_(1, &[id("p", 13)], body, Default::default(), LamLoc::NONE)
        };
        for make in [&bound as &dyn Fn(&mut LamArena) -> crate::lambda::arena::Lam, &caught, &function] {
            for depth in 1..=3 {
                let mut a = LamArena::new();
                let mut root = make(&mut a);
                for _ in 0..depth {
                    root = with_default(&mut a, root);
                }
                super::super::oracle_tests::compare(a, root);
            }
        }
    }

    /// A default inside a default doubles at each level, as in the text; the
    /// copies add steps for the nodes they make and no more.
    #[test]
    fn defaults_in_defaults_cost_the_nodes_they_become() {
        let mut made = Vec::new();
        for depth in [4u32, 8, 12] {
            let mut a = LamArena::new();
            let y = Ident::new("y", 11, crate::ident::IdentFlags::NONE);
            let x = a.var(Ident::new("x", 10, crate::ident::IdentFlags::NONE));
            let (value, body) = (a.prim_raw(P::PinitMod, &[x], LamLoc::NONE), a.var(y));
            let mut root = a.let_(crate::lambda::lam_compat::LetKind::Strict, y, value, body);
            for _ in 0..depth {
                root = with_default(&mut a, root);
            }
            let input = crate::bir::bridge::import_lambda(&a, root).unwrap();
            let root = input.root;
            let mut state = State::new(input);
            let before = state.source.nodes.len();
            let out = state.probe(Cx::returning(), root).unwrap();
            state.realize(Cx::returning(), out);
            made.push(((state.source.nodes.len() - before) as u32, 1 << depth));
            // What is known of a variable is kept with the first of its copies.
            let origins: std::collections::HashSet<_> = (0..state.idents.len())
                .filter(|&var| state.idents[var] == y)
                .map(|var| state.arena.vars.j_origin[var])
                .collect();
            assert_eq!(origins.len(), 1);
        }
        println!("source nodes copied, places of the innermost default: {made:?}");
        for (nodes, places) in made {
            assert!(nodes < 16 * places, "{nodes} nodes for {places} places");
        }
    }

    #[test]
    fn named_literal_tags_and_bound_scrutinees() {
        for literal in [
            Literal::Null,
            Literal::Undefined,
            Literal::Int(42),
            Literal::Bool(false),
            Literal::Float("1.5".into()),
            Literal::BigInt("123n".into()),
        ] {
            check([2, 2], [false, false], true, true, false, literal, true);
        }
    }
    #[test]
    fn ten_thousand_named_cases_and_nested_sides_are_linear() {
        for nested in [false, true] {
            let mut a = LamArena::new();
            let tag = crate::types::VariantTag {
                name: crate::name::Name::new("C"),
                literal: Literal::String("C".into()),
            };
            let key = SwitchKey::Constructor(Case::Constant(tag));
            let facts = crate::types::VariantMatchingFacts {
                tag_name: None,
                literal_tags: vec![Literal::String("C".into())],
                block_types: vec![],
            };
            let mut root = a.const_(C::Int {
                i: 42,
                comment: None,
            });
            if nested {
                let info = a.add_switch(
                    true,
                    [key],
                    true,
                    std::iter::empty(),
                    false,
                    SwitchDispatch::Variant(facts),
                );
                for _ in 0..10_000 {
                    let x = a.var(Ident::new("x", 10, crate::ident::IdentFlags::NONE));
                    let actions = a.add_list(&[root]);
                    root = a.switch_raw(x, actions, info);
                }
            } else {
                let actions: Vec<_> = (0..10_000)
                    .map(|i| a.const_(C::Int { i, comment: None }))
                    .collect();
                let actions = a.add_list(&actions);
                let info = a.add_switch(
                    true,
                    (0..10_000).map(|_| key.clone()),
                    true,
                    std::iter::empty(),
                    false,
                    SwitchDispatch::Variant(facts),
                );
                let x = a.var(Ident::new("x", 10, crate::ident::IdentFlags::NONE));
                root = a.switch_raw(x, actions, info);
            }
            let input = crate::bir::bridge::import_lambda(&a, root).unwrap();
            let root = input.root;
            let mut state = State::new(input);
            let out = state.probe(Cx::returning(), root).unwrap();
            assert_eq!(state.source_steps, if nested { 20_001 } else { 10_002 });
            assert_eq!(state.switch_visits, if nested { 0 } else { 10_000 });
            assert_eq!(state.switch_comparisons, 0);
            state.complete(Cx::returning(), out);
        }
    }

    fn named_fixture(per_side: usize, numeric: bool) -> (LamArena, crate::lambda::arena::Lam) {
        let mut a = LamArena::new();
        let mut constants = Vec::new(); let mut blocks = Vec::new(); let mut literals = Vec::new();
        for i in 0..per_side {
            let literal = if numeric { Literal::Float("1".into()) } else { Literal::String(format!("C{i}")) };
            literals.push(literal.clone());
            constants.push(SwitchKey::Constructor(Case::Constant(crate::types::VariantTag {
                name: crate::name::Name::new(&format!("C{i}")), literal,
            })));
            blocks.push(SwitchKey::Constructor(Case::Block(crate::types::VariantBlock::Tagged(
                crate::types::variant_runtime::TaggedBlock {
                    tag: crate::types::VariantTag { name: crate::name::Name::new(&format!("B{i}")),
                        literal: if numeric { Literal::BigInt("1".into()) } else { Literal::String(format!("B{i}")) } },
                    tag_name: Some("kind".into()),
                }))));
        }
        let actions: Vec<_> = (0..2*per_side+1).map(|i| a.const_(C::String(format!("body{i}")))).collect();
        let actions = a.add_list(&actions);
        let info = a.add_switch(false, constants, false, blocks, true,
            SwitchDispatch::Variant(crate::types::VariantMatchingFacts {
                tag_name: Some("kind".into()), literal_tags: literals, block_types: vec![],
            }));
        let x = a.var(Ident::new("x", 10, crate::ident::IdentFlags::NONE));
        let root = a.switch_raw(x, actions, info);
        (a, root)
    }

    /// The scrutinee of the tag switch is a read of the tag
    /// (`Caml_block_tag`), not of a field with that name.
    #[test]
    fn the_scrutinee_of_a_block_switch_is_a_tag_read() {
        let (a, root) = named_fixture(2, false);
        let input = crate::bir::bridge::import_lambda(&a, root).unwrap();
        let root = input.root;
        let mut state = State::new(input);
        let out = state.probe(Cx::returning(), root).unwrap();
        state.realize(Cx::returning(), out);
        let reads: Vec<_> = state
            .arena
            .nodes
            .iter()
            .filter(|node| node.op() == crate::bir::Op::JDot)
            .map(|node| node.aux())
            .collect();
        assert_eq!(reads, [1], "one read, with the tag bit");
    }

    #[test]
    fn numeric_constructor_spelling_does_not_merge_float_and_bigint_values() {
        let (a, root) = named_fixture(1, true);
        super::super::oracle_tests::compare(a, root);
    }

    #[test]
    fn ten_thousand_named_cases_lower_without_allocations() {
        for (count, numeric) in [(5_000, false), (1, true)] {
        let (a, root) = named_fixture(count, numeric);
        let input = crate::bir::bridge::import_lambda(&a, root).unwrap();
        let root = input.root;
        let mut state = State::new(input);
        let run = |s: &mut State<'_>| {
            let out = s.probe(Cx::returning(), root).unwrap();
            let out = s.realize(Cx::returning(), out);
            for node in s.statements.statements(out.stmts) { s.arena.release(node); }
            if let Some(value) = out.value { s.arena.release(crate::bir::lower::out::row(value)); }
            s.statements.kill(out.stmts);
        };
        let lists = state.arena.lists.storage_shape().0;
        let source_lists = state.source.lists.storage_shape().0;
        let keys = state.arena.pools.switch_keys.len();
        let headers = state.arena.pools.switches.len();
        run(&mut state);
        state.arena.lists.reserve_test_growth(state.arena.lists.storage_shape().0 - lists);
        state.source.lists.reserve_test_growth(state.source.lists.storage_shape().0 - source_lists);
        state.arena.pools.switch_keys.reserve(state.arena.pools.switch_keys.len() - keys);
        state.arena.pools.switches.reserve(state.arena.pools.switches.len() - headers);
        state.arena.pools.switch_clauses.reserve(state.arena.pools.switch_clauses.len());
        state.group_indices.reserve(state.group_indices.len()); state.group_nodes.reserve(state.group_nodes.len());
        state.switch_output_nodes.reserve(state.switch_output_nodes.len());
        state.switch_output_clauses.reserve(state.switch_output_clauses.len());
        state.free.reserve_repeat();
        state.arena.js_scope.as_mut().unwrap().reserve_repeat();
        let capacities = |s: &State<'_>| [s.arena.nodes.capacity(), s.arena.parents.capacity(), s.arena.free_nodes.capacity(),
            s.arena.release_stack.capacity(), s.arena.lists.storage_shape().1, s.source.lists.storage_shape().1,
            s.arena.pools.switch_keys.capacity(), s.arena.pools.switch_clauses.capacity(), s.arena.pools.switches.capacity(),
            s.group_indices.capacity(), s.group_nodes.capacity(), s.group_heads.capacity(), s.group_order.capacity(), s.group_table.capacity(),
            s.switch_output_nodes.capacity(), s.switch_output_clauses.capacity(), s.switches.capacity(), s.variants.capacity(),
            s.named_metadata.switches.capacity(), s.named_metadata.numbers.capacity(), s.switch_spelling.capacity(),
            s.traversal.work.capacity(), s.traversal.values.capacity(), s.traversal.children.capacity()];
        let before = capacities(&state);
        let free_before = state.free.capacities(); let statements_before = state.statements.capacities();
        let visits = state.source_steps; let groups = state.switch_group_steps;
        let scope_before = state.arena.js_scope.as_ref().unwrap().capacities();
        let allocations = allocation_counter::measure(|| run(&mut state));
        assert_eq!(state.arena.js_scope.as_ref().unwrap().capacities(), scope_before);
        println!("named whole Lambda: {allocations:?}; visits={}, grouping={}", state.source_steps-visits, state.switch_group_steps-groups);
        assert_eq!(allocations.count_total, 0);
        assert_eq!(capacities(&state), before); assert_eq!(state.free.capacities(), free_before);
        assert_eq!(state.statements.capacities(), statements_before);
        assert_eq!(state.source_steps - visits, count * 2 + 4);
        assert_eq!(state.switch_group_steps - groups, if numeric { 2 } else { count * 4 });
        }
    }

    #[test]
    fn named_pool_sizes() {
        assert_eq!(std::mem::size_of::<Variant>(), 4);
        assert_eq!(std::mem::size_of::<Side>(), 24);
        assert_eq!(std::mem::size_of::<Sides>(), 48);
        assert_eq!(std::mem::size_of::<Imported>(), 12);
        assert_eq!(std::mem::size_of::<Plan<<crate::bir::j::rows::Rows as crate::bir::lower::js::Js>::E>>(), 112);
    }
}
