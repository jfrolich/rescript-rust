//! Migration bridges. Source nodes are decoded once, with explicit postorder
//! stacks rather than recursive arena exports. The identity side tables preserve
//! legacy identifier flags/stamps without allocating from the legacy counter.
use super::*;
use crate::fast_hash::AHashMap;
use crate::ident::Ident;
use crate::lambda::arena::{Lam, LamArena, LamProgram, Node as L};
use crate::lambda::lam_compat::LetKind;
use crate::lambda::lam_constant::Constant as C;
use crate::lambda::{DirectionFlag, SwitchDispatch};
use smallvec::{SmallVec, smallvec};

/// An ordinary migration fallback, never a compiler error.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Unsupported(pub &'static str);
impl std::fmt::Display for Unsupported {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.0)
    }
}

impl std::error::Error for Unsupported {}

/// Imported tree and the legacy identities required by the temporary exporter.
/// This is bridge metadata, not a second copy of the source tree.
pub struct Imported {
    /// New arena.
    pub arena: Bir,
    /// The unit's root.
    pub root: NodeId,
    pub(super) idents: Vec<Ident>,
    pub(super) globals: Vec<Ident>,
    /// The variables the unit's export block names, in export order. Filled
    /// for the lowering only (T4a).
    pub(super) exports: Vec<VarId>,
    /// `LamArena::joined_statements`.
    pub(super) joined_statements: u32,
    /// `LamArena::has_loop_jumps`: without a jump no loop has a label.
    pub(super) loop_jumps: bool,
    /// The legacy name of each static label a round created.
    labels: std::collections::BTreeMap<u32, u32>,
    #[cfg(test)]
    identifier_lookups: usize,
}

#[derive(Default)]
pub(super) struct Importer {
    pub(super) bir: Bir,
    vars: AHashMap<Ident, VarId>,
    idents: Vec<Ident>,
    globals: Vec<Ident>,
    /// `Some` for the lowering: see `Imported::exports`.
    exports: Option<Vec<VarId>>,
    /// The import is for the lowering, which does not read the arity a function
    /// node carries; the rounds do (`l/arity.rs`).
    for_lowering: bool,
    /// Experiment: rows without upkeep, the facts of `plain_tree`.
    plain: bool,
    /// Experiment: how many functions and loops are around the binder that is
    /// entered, and around that of each variable.
    binder_depth: u32,
    depths: Vec<u32>,
    /// The first variable of this import, and whether a binder has been met for
    /// each from there on.
    first_var: usize,
    bound: Vec<bool>,
    /// What each legacy label is where the walk stands, for the labels whose own
    /// number an earlier catch has.
    renamed: AHashMap<i32, u32>,
    /// What an identifier stood for outside the binders the walk is in.
    outer: Vec<(Ident, Option<VarId>)>,
    /// The binders the walk is in ([`Importer::enter`]).
    open: Vec<Open>,
    /// `Imported::labels`.
    labels: std::collections::BTreeMap<u32, u32>,
    #[cfg(test)]
    identifier_lookups: usize,
}

/// A binder the walk is in: the length of `Importer::outer` before it, and of a
/// catch its header and what its label was outside.
struct Open {
    outer: usize,
    catch: Option<(CatchId, Option<u32>)>,
}

impl Importer {
    /// The number of the legacy label where the walk stands. O(1).
    fn label(&self, label: i32) -> u32 {
        self.renamed.get(&label).copied().unwrap_or_else(|| label_in(label))
    }

    /// A run of binders. An identifier that is bound a second time gets a
    /// variable of its own, which prints as the first (`VarTable::j_origin`), up
    /// to [`Importer::leave`]. O(ids).
    fn bind(&mut self, ids: &[Ident]) -> Result<VarSpan, Unsupported> {
        let first = self.first_var;
        let is_bound = |s: &Self, id| s.vars.get(id).is_some_and(|var| s.bound.get(var.index() - first) == Some(&true));
        let again = !ids.is_empty() && ids.iter().any(|id| is_bound(self, id));
        let span = if again {
            let start = index(self.bir.vars.len());
            for &id in ids {
                let var = self.bir.new_var_id(id.name_atom(), id.stamp() as u32);
                self.idents.push(id);
                let old = self.vars.insert(id, var);
                if let Some(old) = old {
                    self.bir.vars.j_origin[var.index()] = self.bir.vars.origin(old);
                }
                self.outer.push((id, old));
            }
            VarSpan { start, len: index(ids.len()) }
        } else {
            self.span(ids)?
        };
        let end = (span.start + span.len) as usize;
        if end > first {
            self.bound.resize(self.bound.len().max(end - first), false);
            self.bound[span.start as usize - first..end - first].fill(true);
        }
        if self.plain {
            self.depths.resize(self.depths.len().max(end), 0);
            self.depths[span.start as usize..end].fill(self.binder_depth);
        }
        Ok(span)
    }

    /// The walk goes into `node`: what it binds is bound from here to
    /// [`Importer::leave`], and its variables and its label are its own, also
    /// where `node` is reached a second time or another binds the same. OCaml's
    /// inlining renames the variables of a copy and not its labels
    /// (`lam_bounded_vars.ml`, `rewrite`), which are scoped there. O(what it
    /// binds).
    fn enter(&mut self, arena: &LamArena, node: L) -> Result<(), Unsupported> {
        let outer = self.outer.len();
        let mut catch = None;
        match node {
            L::Function { info, .. } => {
                self.bind(arena.params(info))?;
            }
            L::LetRec { ids, values, .. } => {
                self.bind(arena.ident_run(ids, arena.list_len(values)))?;
            }
            L::StaticCatch { info, .. } => {
                let h = arena.catch_payload(info);
                let params = self.bind(arena.idents(h.params))?;
                let mut label = label_in(h.label);
                let outside = self.renamed.get(&h.label).copied();
                if self.bir.pools.catch_labels.contains_key(&label) {
                    let source = label;
                    label = self.bir.fresh_label(source);
                    self.labels.insert(label, source);
                    self.renamed.insert(h.label, label);
                }
                catch = Some((self.bir.catch_header(label, params), outside));
            }
            L::Let { id, .. }
            | L::TryWith { id, .. }
            | L::For { id, .. }
            | L::ForOf { id, .. }
            | L::ForAwaitOf { id, .. } => {
                self.bind(&[arena.ident(id)])?;
            }
            _ => return Ok(()),
        }
        self.open.push(Open { outer, catch });
        Ok(())
    }

    /// The body of the catch `label` is done: in its handler the label is that
    /// of a catch around it. O(1).
    fn enter_handler(&mut self, label: i32) {
        let Some(Open { catch: Some((_, outside)), .. }) = self.open.last() else { unreachable!("a catch") };
        match *outside {
            Some(outside) => self.renamed.insert(label, outside),
            None => self.renamed.remove(&label),
        };
    }

    /// `node` is built. O(what it binds).
    fn leave(&mut self, node: L) {
        if !matches!(
            node,
            L::Function { .. } | L::LetRec { .. } | L::StaticCatch { .. } | L::Let { .. } | L::TryWith { .. }
                | L::For { .. } | L::ForOf { .. } | L::ForAwaitOf { .. }
        ) {
            return;
        }
        let open = self.open.pop().expect("an open binder");
        for (id, var) in self.outer.drain(open.outer..).rev() {
            match var {
                Some(var) => self.vars.insert(id, var),
                None => self.vars.remove(&id),
            };
        }
    }

    /// Every node under `root`, once for each place it is reached from, as the
    /// lowering in use visits them. One step per node made; no recursion.
    fn tree(&mut self, arena: &LamArena, root: Lam) -> Result<NodeId, Unsupported> {
        enum Work {
            Enter(Lam),
            Handler(i32),
            Finish(L, usize),
        }
        let mut work = vec![Work::Enter(root)];
        let mut values = Vec::new();
        while let Some(task) = work.pop() {
            match task {
                Work::Enter(id) => {
                    let node = arena.node(id);
                    self.enter(arena, node)?;
                    let children = children(arena, node);
                    work.push(Work::Finish(node, children.len()));
                    if let L::StaticCatch { info, body, handler } = node {
                        let label = arena.catch_payload(info).label;
                        work.extend([Work::Enter(handler), Work::Handler(label), Work::Enter(body)]);
                    } else {
                        work.extend(children.into_iter().rev().map(Work::Enter));
                    }
                }
                Work::Handler(label) => self.enter_handler(label),
                Work::Finish(node, count) => {
                    let start = values.len() - count;
                    let built = self.node(arena, node, &values[start..])?;
                    self.leave(node);
                    values.truncate(start);
                    values.push(built);
                }
            }
        }
        Ok(values[0])
    }

    /// Experiment: [`Importer::tree`] with rows and operand lists only. The facts
    /// the lowering reads are set on the way: an exit inside, a self tail call,
    /// which loops need a label, what is assigned, captured, a parameter, used.
    /// One step per node made; no recursion.
    fn plain_tree(&mut self, arena: &LamArena, root: Lam) -> Result<NodeId, Unsupported> {
        use crate::lambda::lam_primitive::Primitive;
        const NONE: u32 = u32::MAX;
        /// The node is the function of the frame, and not in its tail position.
        const OWN: u32 = 1 << 31;
        #[derive(Clone, Copy)]
        enum Work {
            /// The node, the functions and loops around it, and the frame of the
            /// recursive function in whose tail position it is.
            Enter(Lam, u32, u32),
            Handler(i32),
            Finish(L, u32, u32),
        }
        let jumps = arena.has_loop_jumps();
        let mut exits = false;
        let mut frames: Vec<(VarId, bool)> = Vec::new();
        let mut work = vec![Work::Enter(root, 0, NONE)];
        let mut values: Vec<NodeId> = Vec::new();
        while let Some(task) = work.pop() {
            match task {
                Work::Enter(id, depth, tail) => {
                    let node = arena.node(id);
                    if matches!(node, L::Var(_) | L::GlobalModule(_) | L::Const(_) | L::Break | L::Continue) {
                        let built = self.node(arena, node, &[])?;
                        if let L::Var(_) = node {
                            let View::Var { var } = self.bir.nodes[built.index()].view(&self.bir.lists) else { unreachable!() };
                            self.bir.vars.uses[var.index()] += 1;
                            if depth != 0 && self.depths.get(var.index()).copied().unwrap_or(0) < depth {
                                self.bir.vars.flags[var.index()].0 |= VarFlags::CAPTURED;
                            }
                        }
                        if jumps { self.plain_loop_facts(built); }
                        values.push(built);
                        continue;
                    }
                    self.binder_depth = depth + u32::from(matches!(node, L::Function { .. } | L::While(..) | L::For { .. }));
                    self.enter(arena, node)?;
                    let at = work.len();
                    work.push(Work::Finish(node, 0, tail));
                    let own = tail;
                    let tail = if tail != NONE && tail & OWN != 0 { NONE } else { tail };
                    let enter = |child: Lam, tail: u32| Work::Enter(child, depth, tail);
                    match node {
                        L::Function { body, .. } => {
                            let inside = if own != NONE && own & OWN != 0 { own & !OWN } else { NONE };
                            work.push(Work::Enter(body, depth + 1, inside));
                        }
                        L::Apply { func, args, .. } => {
                            work.extend(arena.list(args).iter().rev().map(|&arg| enter(arg, NONE)));
                            work.push(enter(func, NONE));
                        }
                        L::Let { value, body, .. } => work.extend([enter(body, tail), enter(value, NONE)]),
                        L::LetRec { ids, values, body } => {
                            work.push(enter(body, tail));
                            let bound = arena.ident_run(ids, arena.list_len(values));
                            for (&id, &value) in bound.iter().zip(arena.list(values)).rev() {
                                let mut frame = NONE;
                                if let L::Function { .. } = arena.node(value) {
                                    frame = index(frames.len()) | OWN;
                                    let var = self.var(id);
                                    frames.push((var, false));
                                }
                                work.push(enter(value, frame));
                            }
                        }
                        L::Prim { info, args } => {
                            let short = matches!(arena.prim_payload(info).primitive, Primitive::Psequand | Primitive::Psequor);
                            work.extend(arena.list(args).iter().rev().map(|&arg| enter(arg, if short { tail } else { NONE })));
                        }
                        L::StaticRaise { args, .. } => work.extend(arena.list(args).iter().rev().map(|&arg| enter(arg, NONE))),
                        L::Switch { scrut, actions, .. } | L::StringSwitch { scrut, actions, .. } => {
                            work.extend(arena.list(actions).iter().rev().map(|&action| enter(action, tail)));
                            work.push(enter(scrut, NONE));
                        }
                        L::StaticCatch { info, body, handler } => {
                            let label = arena.catch_payload(info).label;
                            work.extend([enter(handler, tail), Work::Handler(label), enter(body, tail)]);
                        }
                        L::TryWith { body, handler, .. } => work.extend([enter(handler, tail), enter(body, NONE)]),
                        L::TryFinally { body, finally } => work.extend([enter(finally, NONE), enter(body, NONE)]),
                        L::If { cond, then_, else_ } => work.extend([enter(else_, tail), enter(then_, tail), enter(cond, NONE)]),
                        L::Sequence(first, second) => work.extend([enter(second, tail), enter(first, NONE)]),
                        L::While(cond, body) => work.extend([Work::Enter(body, depth + 1, NONE), Work::Enter(cond, depth + 1, NONE)]),
                        L::For { kids, .. } => {
                            let kids = arena.list(kids);
                            for (at, &kid) in kids.iter().enumerate().rev() {
                                work.push(Work::Enter(kid, depth + u32::from(at + 1 == kids.len()), NONE));
                            }
                        }
                        L::ForOf { iter, body, .. } | L::ForAwaitOf { iter, body, .. } => work.extend([enter(body, NONE), enter(iter, NONE)]),
                        L::Assign { value, .. } => work.push(enter(value, NONE)),
                        L::Var(_) | L::GlobalModule(_) | L::Const(_) | L::Break | L::Continue => unreachable!("a leaf"),
                    }
                    let handler = usize::from(matches!(node, L::StaticCatch { .. }));
                    let count = index(work.len() - at - 1 - handler);
                    work[at] = Work::Finish(node, count, own);
                }
                Work::Handler(label) => self.enter_handler(label),
                Work::Finish(node, count, tail) => {
                    let start = values.len() - count as usize;
                    let built = self.node(arena, node, &values[start..])?;
                    self.leave(node);
                    let has_exit = match node {
                        L::StaticRaise { .. } => {
                            exits = true;
                            true
                        }
                        L::Function { .. } => false,
                        _ => exits && values[start..].iter().any(|child| {
                            let child = self.bir.nodes[child.index()];
                            child.op() != Op::Var && child.flags().contains(NodeFlags::HAS_EXIT)
                        }),
                    };
                    if has_exit { self.bir.nodes[built.index()].set_flags(NodeFlags(NodeFlags::HAS_EXIT)); }
                    if jumps { self.plain_loop_facts(built); }
                    if tail != NONE {
                        if tail & OWN != 0 {
                            if frames[(tail & !OWN) as usize].1 {
                                self.bir.self_tail.resize(self.bir.nodes.len(), false);
                                self.bir.self_tail[built.index()] = true;
                            }
                        } else if let L::Apply { .. } = node
                            && let View::Var { var } = self.bir.nodes[values[start].index()].view(&self.bir.lists)
                        {
                            let frame = &mut frames[tail as usize];
                            frame.1 |= frame.0 == var;
                        }
                    }
                    values.truncate(start);
                    values.push(built);
                }
            }
        }
        Ok(values[0])
    }

    /// The loop facts of a node just made, in a unit with a jump. One step per
    /// child.
    fn plain_loop_facts(&mut self, id: NodeId) {
        let facts = self.bir.control_facts(self.bir.nodes[id.index()], |child| (NodeFlags::default(), self.bir.loop_facts[child.index()])).1;
        self.bir.loop_facts.resize(self.bir.nodes.len(), Default::default());
        self.bir.loop_facts[id.index()] = facts;
    }

    /// The lowering takes the exports of the unit from here (T4a): the
    /// variable of every identifier of its export block. A unit has one, at
    /// the end of its top level. One lookup per export in the identifier
    /// table.
    fn export_block(&mut self, tag: &crate::lambda::TagInfo) {
        let crate::lambda::TagInfo::ModuleExport(ids) = tag else {
            return;
        };
        if self.exports.is_some() {
            self.exports = Some(ids.iter().map(|&id| self.var(id)).collect());
        }
    }
    fn var(&mut self, ident: Ident) -> VarId {
        #[cfg(test)]
        {
            self.identifier_lookups += 1;
        }
        *self.vars.entry(ident).or_insert_with(|| {
            let v = self.bir.new_var_id(ident.name_atom(), ident.stamp() as u32);
            self.idents.push(ident);
            v
        })
    }
    fn span(&mut self, ids: &[Ident]) -> Result<VarSpan, Unsupported> {
        if ids.is_empty() {
            return Ok(VarSpan::default());
        }
        let first = self.var(ids[0]);
        for (offset, &ident) in ids.iter().enumerate().skip(1) {
            if self.var(ident).index() != first.index() + offset {
                return Err(Unsupported("non-contiguous binder run"));
            }
        }
        Ok(VarSpan {
            start: first.0,
            len: index(ids.len()),
        })
    }
    /// The imported program once `root` is complete.
    pub(super) fn finish(self, root: NodeId) -> Imported {
        Imported {
            arena: self.bir,
            root,
            idents: self.idents,
            globals: self.globals,
            exports: self.exports.unwrap_or_default(),
            joined_statements: 0,
            loop_jumps: true,
            labels: self.labels,
            #[cfg(test)]
            identifier_lookups: self.identifier_lookups,
        }
    }
    pub(super) fn binders(&mut self, arena: &LamArena, node: L) -> Result<(), Unsupported> {
        match node {
            L::Function { info, .. } => {
                self.span(arena.params(info))?;
            }
            L::LetRec { ids, values, .. } => {
                self.span(arena.ident_run(ids, arena.list_len(values)))?;
            }
            L::StaticCatch { info, .. } => {
                let h = arena.catch_payload(info);
                if self.bir.pools.catch_labels.contains_key(&label_in(h.label)) {
                    return Err(Unsupported("reused static catch label"));
                }
                let params = self.span(arena.idents(h.params))?;
                self.bir.catch_header(label_in(h.label), params);
            }
            L::Let { id, .. }
            | L::TryWith { id, .. }
            | L::For { id, .. }
            | L::ForOf { id, .. }
            | L::ForAwaitOf { id, .. } => {
                self.var(arena.ident(id));
            }
            _ => {}
        }
        Ok(())
    }
    fn constant(&mut self, value: &C) -> Result<ConstId, Unsupported> {
        enum Work<'a> {
            Enter(&'a C),
            Finish(&'a C, usize),
        }
        let mut work = SmallVec::<[Work<'_>; 8]>::new();
        work.push(Work::Enter(value));
        let mut values = SmallVec::<[ConstId; 8]>::new();
        while let Some(task) = work.pop() {
            let (c, count) = match task {
                Work::Enter(c) => {
                    let children: &[C] = match c {
                        C::Block { elements, .. } => elements,
                        C::Some(value) => std::slice::from_ref(value.as_ref()),
                        _ => &[],
                    };
                    work.push(Work::Finish(c, children.len()));
                    work.extend(children.iter().rev().map(Work::Enter));
                    continue;
                }
                Work::Finish(c, count) => (c, count),
            };
            let start = values.len() - count;
            let c = match c {
                C::JsNull => Constant::Null,
                C::JsUndefined { is_unit } => Constant::Undefined(*is_unit),
                C::JsTrue => Constant::Bool(true),
                C::JsFalse => Constant::Bool(false),
                C::Int { i, comment: None } => Constant::Int(i64::from(*i)),
                C::NativeInt { i, comment: None } => Constant::NativeInt(*i),
                C::Int {
                    i,
                    comment: Some(comment),
                } => Constant::DecoratedInt {
                    value: i64::from(*i),
                    native: false,
                    comment: *comment.clone(),
                },
                C::NativeInt {
                    i,
                    comment: Some(comment),
                } => Constant::DecoratedInt {
                    value: *i,
                    native: true,
                    comment: *comment.clone(),
                },
                C::Constructor(tag) => Constant::Constructor(tag.clone()),
                C::Char(c) => Constant::Char(*c as u32),
                C::String(s) => Constant::String(self.bir.intern_text(s)),
                C::ImmString(s) => Constant::ImmString(self.bir.intern_text(s)),
                C::Pointer(s) => Constant::Pointer(self.bir.intern_text(s)),
                C::Float(spelling) => {
                    let id = self.bir.intern_float(spelling);
                    values.truncate(start);
                    values.push(id);
                    continue;
                }
                C::BigInt { negative, value } => Constant::BigInt(self.bir.intern_text(&format!(
                    "{}{}",
                    if *negative { "-" } else { "+" },
                    value
                ))),
                C::Block { tag_info, .. } => {
                    self.export_block(tag_info);
                    Constant::Block {
                    tag: *tag_info.clone(),
                    fields: self.bir.const_fields(&values[start..]),
                    }
                }
                C::Some(_) => Constant::Some(values[start]),
                C::ModuleAlias => Constant::ModuleAlias,
            };
            values.truncate(start);
            values.push(self.bir.intern_const(c));
        }
        Ok(values[0])
    }
    pub(super) fn node(
        &mut self,
        a: &LamArena,
        node: L,
        c: &[NodeId],
    ) -> Result<NodeId, Unsupported> {
        let mut aux = 0;
        let view = match node {
            L::Var(id) => View::Var {
                var: self.var(a.ident(id)),
            },
            L::GlobalModule(id) => {
                let ident = a.ident(id);
                let path = self.bir.intern_text(ident.name());
                let module = self.bir.import(Import {
                    name: ident.name_atom(),
                    path,
                });
                if module.index() == self.globals.len() {
                    self.globals.push(ident);
                } else if self.globals[module.index()] != ident {
                    return Err(Unsupported("distinct global identities with one name"));
                }
                View::Global { module }
            }
            L::Const(id) => View::Const {
                value: self.constant(a.constant(id))?,
            },
            L::Apply { info, .. } => View::Apply {
                callee: c[0],
                args: &c[1..],
                info: self.bir.apply_info(a.apply_payload(info).info.clone()),
            },
            L::Function { info, .. } => {
                let h = a.func_payload(info);
                aux = match u16::try_from(h.arity) {
                    Ok(arity) => arity,
                    // The lowering counts the parameters of the header.
                    Err(_) if self.for_lowering => u16::MAX,
                    Err(_) => return Err(Unsupported("function arity outside u16")),
                };
                let params = self.span(a.params(info))?;
                let header = self.bir.function_header(params, h.attr.clone(), h.loc);
                View::Fun { body: c[0], header }
            }
            L::Let { kind, id, .. } => {
                aux = kind as u16;
                View::Let {
                    var: self.var(a.ident(id)),
                    value: Some(c[0]),
                    body: c[1],
                }
            }
            L::LetRec { ids, values, .. } => {
                let span = self.span(a.ident_run(ids, a.list_len(values)))?;
                View::LetRec {
                    first: VarId(span.start),
                    values: &c[..c.len() - 1],
                    body: c[c.len() - 1],
                }
            }
            L::Prim { info, .. } => {
                let p = a.prim_payload(info);
                if let crate::lambda::lam_primitive::Primitive::Pmakeblock(tag, _) = &p.primitive {
                    self.export_block(tag);
                }
                let primitive = self.bir.intern_prim(PrimPayload {
                    primitive: p.primitive.clone(),
                    loc: p.loc,
                });
                View::Prim { args: c, primitive }
            }
            L::Switch { info, .. } => {
                let h = a.switch_payload(info);
                let keys = a
                    .switch_const_keys(info)
                    .iter()
                    .chain(a.switch_block_keys(info))
                    .cloned()
                    .map(CaseKey::Lambda)
                    .collect();
                let header = self.bir.switch_header(SwitchInput {
                    keys,
                    clauses: vec![],
                    constants: index(h.n_consts()),
                    consts_full: h.consts_full,
                    blocks_full: h.blocks_full,
                    has_default: h.has_fail,
                    dispatch: h.dispatch.clone(),
                });
                View::Switch {
                    scrutinee: c[0],
                    actions: &c[1..],
                    header,
                }
            }
            L::StringSwitch { info, .. } => {
                let h = a.str_switch_payload(info);
                let keys = (0..h.n_cases())
                    .map(|i| CaseKey::String(self.bir.intern_text(a.str_switch_key(info, i))))
                    .collect();
                let header = self.bir.switch_header(SwitchInput {
                    keys,
                    clauses: vec![],
                    constants: index(h.n_cases()),
                    consts_full: false,
                    blocks_full: false,
                    has_default: h.has_default,
                    dispatch: SwitchDispatch::Direct,
                });
                View::StrSwitch {
                    scrutinee: c[0],
                    actions: &c[1..],
                    header,
                }
            }
            L::StaticRaise { label, .. } => {
                let label = self.label(label);
                if !self.bir.pools.catch_labels.contains_key(&label) {
                    return Err(Unsupported("unbound static exit label"));
                }
                View::Exit {
                    label,
                    args: c,
                }
            }
            L::StaticCatch { info, .. } => {
                // `replay.rs` enters no node: there a label is one catch's.
                let header = match self.open.last() {
                    Some(open) => open.catch.expect("the catch the walk is in").0,
                    None => self.bir.pools.catch_labels[&label_in(a.catch_payload(info).label)],
                };
                View::Catch {
                    body: c[0],
                    handler: c[1],
                    header,
                }
            }
            L::TryWith { id, .. } => View::Try {
                body: c[0],
                exception: self.var(a.ident(id)),
                handler: c[1],
            },
            L::TryFinally { .. } => View::TryFinally {
                body: c[0],
                finaliser: c[1],
            },
            L::If { .. } => View::If {
                condition: c[0],
                then_: c[1],
                else_: c[2],
            },
            L::Sequence(..) => View::Seq {
                first: c[0],
                second: c[1],
            },
            L::Break => View::Break,
            L::Continue => View::Continue,
            L::While(..) => View::While {
                condition: c[0],
                body: c[1],
            },
            L::For { id, dir, .. } => {
                aux = dir as u16;
                View::For {
                    var: self.var(a.ident(id)),
                    parts: c,
                }
            }
            L::ForOf { id, .. } => View::ForOf {
                var: self.var(a.ident(id)),
                iterable: c[0],
                body: c[1],
            },
            L::ForAwaitOf { id, .. } => View::ForAwaitOf {
                var: self.var(a.ident(id)),
                iterable: c[0],
                body: c[1],
            },
            L::Assign { id, .. } => View::Assign {
                var: self.var(a.ident(id)),
                value: c[0],
            },
        };
        if self.plain {
            return Ok(self.bir.plain_node(view, aux));
        }
        // A legacy DAG can bind an identifier in more than one branch. Bir has
        // one binder per variable; do not turn that representational gap into a panic.
        let bound: SmallVec<[VarId; 4]> = match view {
            View::Let { var, .. }
            | View::Try { exception: var, .. }
            | View::For { var, .. }
            | View::ForOf { var, .. }
            | View::ForAwaitOf { var, .. } => smallvec![var],
            View::Fun { header, .. } => self.bir.function(header).params.iter().collect(),
            View::Catch { header, .. } => self.bir.catch(header).params.iter().collect(),
            View::LetRec { first, values, .. } => (0..values.len())
                .map(|i| VarId(first.0 + index(i)))
                .collect(),
            _ => SmallVec::new(),
        };
        if bound.iter().any(|v| self.bir.vars.binder(*v).is_some()) {
            return Err(Unsupported("multiply bound identifier"));
        }
        Ok(self.bir.new_node(view, aux))
    }
}

pub(super) fn children(a: &LamArena, node: L) -> SmallVec<[Lam; 4]> {
    match node {
        L::Var(_) | L::GlobalModule(_) | L::Const(_) | L::Break | L::Continue => SmallVec::new(),
        L::Apply { func, args, .. } => std::iter::once(func)
            .chain(a.list(args).iter().copied())
            .collect(),
        L::Function { body, .. } => smallvec![body],
        L::Let { value, body, .. } => smallvec![value, body],
        L::LetRec { values, body, .. } => a
            .list(values)
            .iter()
            .copied()
            .chain(std::iter::once(body))
            .collect(),
        L::Prim { args, .. } | L::StaticRaise { args, .. } => SmallVec::from_slice(a.list(args)),
        L::Switch { scrut, actions, .. } | L::StringSwitch { scrut, actions, .. } => {
            std::iter::once(scrut)
                .chain(a.list(actions).iter().copied())
                .collect()
        }
        L::StaticCatch { body, handler, .. } | L::TryWith { body, handler, .. } => {
            smallvec![body, handler]
        }
        L::TryFinally { body, finally } => smallvec![body, finally],
        L::If { cond, then_, else_ } => smallvec![cond, then_, else_],
        L::Sequence(a, b) | L::While(a, b) => smallvec![a, b],
        L::For { kids, .. } => SmallVec::from_slice(a.list(kids)),
        L::ForOf { iter, body, .. } | L::ForAwaitOf { iter, body, .. } => smallvec![iter, body],
        L::Assign { value, .. } => smallvec![value],
    }
}

/// An import that recorded the variables of the export block: what the
/// unit lowering (`lower::lower_with`) reads its exports from. Only
/// `import_for_lowering` makes one, so a unit imported without the records
/// cannot lose its exports without a word.
pub(crate) struct ForLowering(Imported);
impl ForLowering {
    #[cfg(test)]
    pub(crate) fn storage_counts(&self) -> (usize, usize) {
        (self.0.arena.nodes.len(), self.0.arena.lists.slot_count())
    }

    /// The import, for the lowering's state. Constant.
    pub(crate) fn into_imported(self) -> Imported {
        self.0
    }
}

/// Import a unit. A node reached from two places is two nodes, each with binders
/// of its own (`Importer::enter`). Cost: one step per node made, as many as the
/// lowering in use visits.
pub fn import_lambda(arena: &LamArena, root: Lam) -> Result<Imported, Unsupported> {
    import_unit(arena, root, Importer::default())
}

/// Experiment: the import for a unit without inlining between modules, see
/// [`Importer::plain_tree`]. Cost: one step per node made.
#[inline(never)]
pub(crate) fn import_plain(arena: &LamArena, root: Lam) -> Result<ForLowering, Unsupported> {
    let mut importer = Importer { exports: Some(Vec::new()), for_lowering: true, plain: true, ..Importer::default() };
    let root = importer.plain_tree(arena, root)?;
    Ok(ForLowering(Imported {
        joined_statements: arena.joined_statements(),
        loop_jumps: arena.has_loop_jumps(),
        ..importer.finish(root)
    }))
}

/// Experiment: whether the plain import says of each node and variable what the
/// import in use says, as far as the lowering reads it. Check mode only.
pub(crate) fn compare_plain(arena: &LamArena, root: Lam) -> Result<(), String> {
    let error = |why: Unsupported| why.to_string();
    let (full, plain) = (import_for_lowering(arena, root).map_err(error)?.0, import_plain(arena, root).map_err(error)?.0);
    let (a, b) = (&full.arena, &plain.arena);
    let same = |what: &str, same: bool| if same { Ok(()) } else { Err(format!("facts: {what}")) };
    same("root", full.root == plain.root)?;
    same("node count", a.nodes.len() == b.nodes.len())?;
    same("identifiers", full.idents == plain.idents && full.globals == plain.globals && full.exports == plain.exports)?;
    same("pools", [a.pools.consts.len(), a.pools.prims.len(), a.pools.switches.len(), a.pools.catches.len(), a.vars.funcs.len()]
        == [b.pools.consts.len(), b.pools.prims.len(), b.pools.switches.len(), b.pools.catches.len(), b.vars.funcs.len()])?;
    for at in 0..a.nodes.len() {
        let id = NodeId(index(at));
        let (x, y) = (a.nodes[at], b.nodes[at]);
        same(&format!("row {at}"), x.op() == y.op() && x.aux() == y.aux() && format!("{:?}", x.view(&a.lists)) == format!("{:?}", y.view(&b.lists)))?;
        let exit = |node: Node| node.op() != Op::Var && node.flags().contains(NodeFlags::HAS_EXIT);
        same(&format!("exit in {at} {:?}", x.op()), exit(x) == exit(y))?;
        same(&format!("self tail call of {at}"), a.has_self_tail_call(id) == b.has_self_tail_call(id))?;
        for inside in [false, true] {
            same(&format!("label of loop {at}"), a.loop_needs_label_in_context(id, inside) == b.loop_needs_label_in_context(id, inside))?;
        }
    }
    let read = VarFlags::ASSIGNED | VarFlags::CAPTURED | VarFlags::PARAM | VarFlags::JS_GLOBAL | VarFlags::JS_IDENT;
    same("variable count", a.vars.len() == b.vars.len())?;
    for at in 0..a.vars.len() {
        let var = VarId(index(at));
        same(&format!("flags of variable {at}: {} {}", a.vars.flags(var).0, b.vars.flags(var).0), a.vars.flags(var).0 & read == b.vars.flags(var).0 & read)?;
        same(&format!("use of variable {at}"), (a.vars.uses(var) == 0) == (b.vars.uses(var) == 0))?;
        same(&format!("origin of variable {at}"), a.vars.origin(var) == b.vars.origin(var) && a.vars.order(var) == b.vars.order(var))?;
    }
    Ok(())
}

/// The same import with the variables of the export blocks.
pub(crate) fn import_for_lowering(arena: &LamArena, root: Lam) -> Result<ForLowering, Unsupported> {
    let importer = Importer { exports: Some(Vec::new()), for_lowering: true, ..Importer::default() };
    import_unit(arena, root, importer).map(ForLowering)
}

fn import_unit(arena: &LamArena, root: Lam, mut importer: Importer) -> Result<Imported, Unsupported> {
    importer.bir.begin_bulk();
    let root = importer.tree(arena, root)?;
    importer.bir.try_finish_bulk(root)?;
    Ok(Imported {
        joined_statements: arena.joined_statements(),
        loop_jumps: arena.has_loop_jumps(),
        ..importer.finish(root)
    })
}

/// Import a Lambda fragment (a function inlined from another module) into an
/// arena that already holds a unit. Its identifiers get fresh variables,
/// appended to `foreign` in allocation order; `globals` is the unit's module
/// table, extended in step with the arena's imports. The fragment is a
/// detached tree, its labels are its own ([`Importer::enter`]). Cost: one step per
/// node made.
pub(super) fn import_fragment(
    bir: &mut Bir,
    globals: &mut Vec<Ident>,
    foreign: &mut Vec<Ident>,
    arena: &LamArena,
    root: Lam,
) -> Result<NodeId, Unsupported> {
    let first_var = bir.vars.len();
    let mut importer = Importer {
        bir: std::mem::take(bir),
        globals: std::mem::take(globals),
        first_var,
        for_lowering: true,
        ..Importer::default()
    };
    let result = importer.tree(arena, root);
    *bir = importer.bir;
    *globals = importer.globals;
    foreign.extend(importer.idents);
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn imports_a_hundred_thousand_nodes_linearly() {
        let mut a = LamArena::new();
        let mut root = a.const_(C::JsNull);
        for _ in 0..49_999 {
            let value = a.const_(C::JsNull);
            root = a.seq_raw(value, root);
        }
        root = a.prim_raw(
            crate::lambda::lam_primitive::Primitive::Pignore,
            &[root],
            crate::lambda::LamLoc::NONE,
        );
        assert_eq!(a.node_count(), 100_000);
        let imported = import_lambda(&a, root).unwrap();
        let steps = imported.arena.steps.get();
        println!("import 100000 nodes: {steps} steps");
        assert!(steps < 40 * 100_000, "{steps}");
        imported.arena.validate(Some(imported.root)).unwrap();
    }

    #[test]
    fn hundred_thousand_variable_uses_need_only_identifier_lookups() {
        let mut a = LamArena::new();
        let x = Ident::create_local("x");
        let mut root = a.var(x);
        for _ in 1..100_000 {
            let value = a.var(x);
            root = a.seq_raw(value, root);
        }
        let imported = import_lambda(&a, root).unwrap();
        assert_eq!(imported.identifier_lookups, 100_000);
        assert_eq!(imported.arena.vars.uses(VarId(0)), 100_000);
        assert!(imported.arena.steps.get() < 40 * a.node_count() as u64);
        // Count accumulation is indexed by VarId in try_adjust_direct; the
        // only importer hash table touched per use is Importer::vars.
    }

    #[test]
    fn simplify_lets_creates_shared_constant_occurrences() {
        let mut a = LamArena::new();
        let id = Ident::new("x", 1, crate::ident::IdentFlags::NONE);
        let f = Ident::new("f", 2, crate::ident::IdentFlags::NONE);
        let value = a.const_(C::Int { i: 42, comment: None });
        let callee = a.var(f);
        let x = a.var(id);
        let y = a.var(id);
        let call = a.apply_raw(callee, &[x, y], crate::lambda::ApInfo { loc: crate::lambda::LamLoc::NONE });
        let root = a.let_(LetKind::Alias, id, value, call);
        import_lambda(&a, root).unwrap();
        let root = crate::lambda::lam_pass_lets_dce::simplify_lets(&mut a, root);
        let L::Apply { args, .. } = a.node(root) else { panic!("expected call") };
        assert_eq!(a.list(args)[0], a.list(args)[1]);
        import_lambda(&a, root).unwrap();
    }

    #[test]
    fn shared_constant_occurrences_round_trip() {
        let mut a = LamArena::new();
        let c = a.const_(C::JsNull);
        let root = a.seq_raw(c, c);
        let imported = import_lambda(&a, root).unwrap();
        let exported = export_lambda(&imported).unwrap();
        let mut before = Vec::new();
        let mut after = Vec::new();
        crate::lambda::sexp_lambda::print_lambda(&a.export(root), &mut before).unwrap();
        crate::lambda::sexp_lambda::print_lambda(&exported.to_tree(), &mut after).unwrap();
        assert_eq!(before, after);
    }

    #[test]
    fn constant_shared_by_ten_thousand_parents_is_linear() {
        let mut a = LamArena::new();
        let c = a.const_(C::JsNull);
        let mut root = a.const_(C::JsNull);
        for _ in 0..10_000 { root = a.seq_raw(c, root); }
        let imported = import_lambda(&a, root).unwrap();
        assert_eq!(imported.arena.nodes.len(), 20_001);
        assert!(imported.arena.steps.get() < 40 * 20_001);
        imported.arena.validate(Some(imported.root)).unwrap();
    }

    #[test]
    fn import_records_has_exit_on_every_node_above_an_exit() {
        let mut a = LamArena::new();
        let exit = a.static_raise(1, &[]);
        let head = a.const_(C::JsNull);
        let body = a.seq_raw(head, exit);
        let handler = a.const_(C::JsNull);
        let root = a.static_catch(body, 1, &[], handler);
        let imported = import_lambda(&a, root).unwrap();
        let bir = &imported.arena;
        let flagged = |id| bir.node(id).flags().contains(crate::bir::NodeFlags::HAS_EXIT);
        let View::Catch { body, handler, .. } = bir.view(imported.root) else { panic!() };
        let View::Seq { first, second } = bir.view(body) else { panic!() };
        assert!(flagged(imported.root) && flagged(body) && flagged(second));
        assert!(!flagged(first) && !flagged(handler));
        bir.validate(Some(imported.root)).unwrap();
    }

    #[test]
    fn every_label_has_a_number_of_its_own_and_comes_back() {
        let labels = [0, 1, 2, 500_000_000, i32::MAX, -1, -2, -500_000_000, i32::MIN];
        let mut numbers: Vec<_> = labels.iter().map(|&label| label_in(label)).collect();
        assert_eq!(numbers.iter().map(|&number| label_out(number)).collect::<Vec<_>>(), labels);
        numbers.sort_unstable();
        numbers.dedup();
        assert_eq!(numbers.len(), labels.len());
        // The label of an exception arm leaves room for the copies of a catch,
        // and a copy is an exception arm's when its source is.
        let mut b = Bir::default();
        b.catch_header(label_in(-1), VarSpan::default());
        for source in [-1, 1] {
            let copy = b.fresh_label(label_in(source));
            assert_eq!(is_exception_label(copy), source < 0);
            b.catch_header(copy, VarSpan::default());
        }
    }

    /// `let x = null in catch (exit 1 x) with (1 y) -> y`.
    fn bound(a: &mut LamArena) -> Lam {
        let id = |name: &str, stamp| Ident::new(name, stamp, crate::ident::IdentFlags::NONE);
        let (x, y) = (id("x", 1), id("y", 2));
        let (value, use_, handler) = (a.const_(C::JsNull), a.var(x), a.var(y));
        let exit = a.static_raise(1, &[use_]);
        let catch = a.static_catch(exit, 1, &[y], handler);
        a.let_(LetKind::Strict, x, value, catch)
    }

    fn assert_comes_back(a: &LamArena, root: Lam) -> Imported {
        let imported = import_lambda(a, root).unwrap();
        imported.arena.validate(Some(imported.root)).unwrap();
        let text = |tree: &crate::lambda::Lambda| {
            let mut text = Vec::new();
            crate::lambda::sexp_lambda::print_lambda(tree, &mut text).unwrap();
            String::from_utf8(text).unwrap()
        };
        assert_eq!(text(&a.export(root)), text(&export_lambda(&imported).unwrap().to_tree()));
        imported
    }

    /// Each place has variables and a label of its own, the variables with the
    /// first ones as their origin; the export gives the names back.
    #[test]
    fn a_binder_reached_from_two_places_is_two_binders() {
        let mut a = LamArena::new();
        let (one, other) = (bound(&mut a), bound(&mut a));
        for places in [[one, one], [one, other]] {
            let root = a.seq_raw(places[0], places[1]);
            let b = assert_comes_back(&a, root).arena;
            assert_eq!((b.vars.len(), b.pools.catches.len()), (4, 2));
            assert_eq!((0..4).map(|var| b.vars.origin(VarId(var)).0).collect::<Vec<_>>(), [0, 1, 0, 1]);
            assert!((0..4).all(|var| b.vars.uses(VarId(var)) == 1 && b.vars.binder(VarId(var)).is_some()));
            assert!(b.pools.catches.iter().all(|catch| catch.uses == 1));
        }
    }

    /// A label is bound in the body of its catch, not in its handler, and is the
    /// outer one again behind the inner catch.
    #[test]
    fn a_label_is_that_of_the_nearest_catch_whose_body_it_is_in() {
        let mut a = LamArena::new();
        let [in_body, in_handler, behind] = [(); 3].map(|()| a.static_raise(1, &[]));
        let inner = a.static_catch(in_body, 1, &[], in_handler);
        let both = a.seq_raw(inner, behind);
        let null = a.const_(C::JsNull);
        let root = a.static_catch(both, 1, &[], null);
        let imported = assert_comes_back(&a, root);
        let uses: Vec<_> = imported.arena.pools.catches.iter().map(|catch| catch.uses).collect();
        assert_eq!(uses, [2, 1], "the outer catch, then the inner one");
    }

    /// The import costs the nodes it makes, however deep binders are shared in
    /// shared binders. They double at each level, as the text does that the
    /// lowering in use prints of them; no level is walked again for another.
    #[test]
    fn binders_shared_in_shared_binders_cost_the_nodes_they_become() {
        let mut a = LamArena::new();
        let (mut root, mut nodes) = (bound(&mut a), 6);
        for depth in 1..=12 {
            root = a.seq_raw(root, root);
            nodes = 2 * nodes + 1;
            let imported = import_lambda(&a, root).unwrap();
            assert_eq!(imported.arena.nodes.len(), nodes);
            let steps = imported.arena.steps.get();
            println!("shared {depth} deep: {nodes} nodes, {steps} steps");
            assert!(steps < 40 * nodes as u64, "{depth}: {steps}");
        }
    }

    #[test]
    fn a_float_that_is_no_number_keeps_its_spelling() {
        let mut b = Bir::default();
        let id = b.intern_float("0b1.5");
        let Constant::Float(f) = b.constant(id) else { panic!("not a float") };
        assert!(f.value().is_nan());
        assert_eq!(b.text(f.spelling()), "0b1.5");
        assert_eq!(id, b.intern_float("0b1.5"));
    }
}

pub(super) fn export_constant(b: &Bir, root: ConstId) -> Result<C, Unsupported> {
    enum Work {
        Enter(ConstId),
        Finish(ConstId, usize),
    }
    let mut work = vec![Work::Enter(root)];
    let mut values = Vec::new();
    while let Some(task) = work.pop() {
        let (id, count) = match task {
            Work::Enter(id) => {
                let children = match b.constant(id) {
                    Constant::Block { fields, .. } => b.constant_fields(*fields),
                    Constant::Some(inner) => std::slice::from_ref(inner),
                    _ => &[],
                };
                work.push(Work::Finish(id, children.len()));
                work.extend(children.iter().rev().copied().map(Work::Enter));
                continue;
            }
            Work::Finish(id, count) => (id, count),
        };
        let start = values.len() - count;
        let c = match b.constant(id) {
            Constant::Null => C::JsNull,
            Constant::Undefined(is_unit) => C::JsUndefined { is_unit: *is_unit },
            Constant::Bool(true) => C::JsTrue,
            Constant::Bool(false) => C::JsFalse,
            Constant::Int(i) => C::Int {
                i: i32::try_from(*i).map_err(|_| Unsupported("integer outside i32"))?,
                comment: None,
            },
            Constant::NativeInt(i) => C::NativeInt {
                i: *i,
                comment: None,
            },
            Constant::DecoratedInt {
                value,
                native,
                comment,
            } => {
                let comment = Some(Box::new(comment.clone()));
                if *native {
                    C::NativeInt { i: *value, comment }
                } else {
                    C::Int {
                        i: i32::try_from(*value).map_err(|_| Unsupported("integer outside i32"))?,
                        comment,
                    }
                }
            }
            Constant::Constructor(tag) => C::Constructor(tag.clone()),
            Constant::Char(c) => C::Char(*c as i32),
            Constant::String(s) => C::String(b.text(*s).to_owned()),
            Constant::ImmString(s) => C::ImmString(b.text(*s).to_owned()),
            Constant::Pointer(s) => C::Pointer(b.text(*s).to_owned()),
            Constant::Float(f) => C::Float(b.text(f.spelling()).to_owned()),
            Constant::BigInt(s) => {
                let s = b.text(*s);
                let (sign, value) = s.split_at_checked(1).ok_or(Unsupported("bigint sign"))?;
                if !matches!(sign, "+" | "-") {
                    return Err(Unsupported("bigint sign"));
                }
                C::BigInt {
                    negative: sign == "-",
                    value: value.to_owned(),
                }
            }
            Constant::Block { tag, .. } => C::Block {
                tag_info: Box::new(tag.clone()),
                elements: values.drain(start..).collect(),
            },
            Constant::Some(_) => C::Some(Box::new(values.pop().unwrap())),
            Constant::ModuleAlias => C::ModuleAlias,
        };
        values.truncate(start);
        values.push(c);
    }
    Ok(values.pop().unwrap())
}

impl Imported {
    /// Register a round-created rename, in creation order. The variable's
    /// explicit order is the stamp allocated from the round's private counter;
    /// the imported source supplies its name and flags. Amortized O(1), with
    /// no access to the legacy counter and no change to imported identities.
    pub fn register_rename(&mut self, var: VarId, source: VarId) -> Result<(), Unsupported> {
        if var.index() != self.idents.len() {
            return Err(Unsupported("fresh identities registered out of order"));
        }
        let source = self.ident(source)?;
        if self.arena.vars().name(var) != source.name_atom() {
            return Err(Unsupported("fresh identity is not a rename"));
        }
        self.idents.push(Ident::new(
            source.name_atom(),
            self.arena.vars().order(var) as i32,
            source.flags(),
        ));
        Ok(())
    }

    /// Register a variable the host imported with a fragment, in creation
    /// order, under the identity it has in the module it came from.
    pub(super) fn register_foreign(&mut self, var: VarId, ident: Ident) -> Result<(), Unsupported> {
        if var.index() != self.idents.len() {
            return Err(Unsupported("fresh identities registered out of order"));
        }
        self.idents.push(ident);
        Ok(())
    }

    /// Register a static label a round created as a copy of `source`: the
    /// legacy passes keep the label of a handler they copy, so the export
    /// prints the copy under the label of its origin.
    pub fn register_label(&mut self, fresh: u32, source: u32) {
        let legacy = self.labels.get(&source).copied().unwrap_or(source);
        self.labels.insert(fresh, legacy);
    }

    /// The legacy label of `label`, a copy's that of its origin. O(log n) in
    /// the copies registered.
    fn label(&self, label: u32) -> i32 {
        label_out(self.labels.get(&label).copied().unwrap_or(label))
    }

    /// The unit's module table, for a host that imports fragments.
    pub(super) fn globals(&self) -> &[Ident] {
        &self.globals
    }

    /// Replace the module table by the one a host extended.
    pub(super) fn set_globals(&mut self, globals: Vec<Ident>) {
        debug_assert!(globals.starts_with(&self.globals));
        self.globals = globals;
    }

    /// The legacy identity of every variable, by variable.
    pub(super) fn idents(&self) -> &[Ident] {
        &self.idents
    }

    pub(super) fn ident(&self, var: VarId) -> Result<Ident, Unsupported> {
        self.idents
            .get(var.index())
            .copied()
            .ok_or(Unsupported("variable without legacy identity"))
    }
    fn export_node(
        &self,
        a: &mut LamArena,
        view: View<'_>,
        aux: u16,
        c: &[Lam],
    ) -> Result<Lam, Unsupported> {
        let b = &self.arena;
        Ok(match view {
            View::Var { var } => a.var(self.ident(var)?),
            View::Global { module } => a.global_module(
                *self
                    .globals
                    .get(module.index())
                    .ok_or(Unsupported("module without legacy identity"))?,
            ),
            View::Const { value } => a.const_(export_constant(b, value)?),
            View::Apply { info, .. } => a.apply_raw(c[0], &c[1..], b.application(info).clone()),
            View::Fun { header, .. } => {
                let h = b.function(header);
                let params: Vec<_> = h
                    .params
                    .iter()
                    .map(|v| self.ident(v))
                    .collect::<Result<_, _>>()?;
                let params = a.add_idents(&params);
                let info = a.add_func(
                    i32::from(aux),
                    params,
                    b.function_attributes(header).clone(),
                    h.loc,
                );
                a.function_with(info, c[0])
            }
            View::Let { var, value, .. } => {
                if value.is_none() {
                    return Err(Unsupported("released let value"));
                }
                let kind = match aux {
                    0 => LetKind::Strict,
                    1 => LetKind::Alias,
                    2 => LetKind::StrictOpt,
                    3 => LetKind::Variable,
                    _ => return Err(Unsupported("unknown let kind")),
                };
                a.let_(kind, self.ident(var)?, c[0], c[1])
            }
            View::LetRec { first, values, .. } => {
                let pairs: Vec<_> = c[..values.len()]
                    .iter()
                    .enumerate()
                    .map(|(i, &value)| self.ident(VarId(first.0 + index(i))).map(|id| (id, value)))
                    .collect::<Result<_, _>>()?;
                a.letrec(&pairs, c[values.len()])
            }
            View::Prim { primitive, .. } => {
                let p = b.primitive(primitive);
                a.prim_raw(p.primitive.clone(), c, p.loc)
            }
            View::Switch { header, .. } => {
                let h = b.switch(header);
                let keys: Vec<_> = h
                    .keys
                    .iter()
                    .map(|key| match key {
                        CaseKey::Lambda(key) => Ok(key.clone()),
                        _ => Err(Unsupported("non-Lambda switch key")),
                    })
                    .collect::<Result<_, _>>()?;
                let info = a.add_switch(
                    h.consts_full,
                    keys[..h.constants as usize].iter().cloned(),
                    h.blocks_full,
                    keys[h.constants as usize..].iter().cloned(),
                    h.has_default,
                    h.dispatch.clone(),
                );
                let actions = a.add_list(&c[1..]);
                a.switch_raw(c[0], actions, info)
            }
            View::StrSwitch { header, .. } => {
                let h = b.switch(header);
                let keys: Vec<_> = h
                    .keys
                    .iter()
                    .map(|key| match key {
                        CaseKey::String(key) => Ok(b.text(*key)),
                        _ => Err(Unsupported("non-string switch key")),
                    })
                    .collect::<Result<_, _>>()?;
                let info = a.add_str_switch(keys, h.has_default);
                let actions = a.add_list(&c[1..]);
                a.string_switch_raw(c[0], actions, info)
            }
            View::Exit { label, .. } => a.static_raise(self.label(label), c),
            View::Catch { header, .. } => {
                let h = b.catch(header);
                let params: Vec<_> = h
                    .params
                    .iter()
                    .map(|v| self.ident(v))
                    .collect::<Result<_, _>>()?;
                a.static_catch(c[0], self.label(h.label), &params, c[1])
            }
            View::Try { exception, .. } => a.try_(c[0], self.ident(exception)?, c[1]),
            View::TryFinally { .. } => a.try_finally(c[0], c[1]),
            View::If { .. } => a.if_raw(c[0], c[1], c[2]),
            View::Seq { .. } => a.seq_raw(c[0], c[1]),
            View::While { .. } => a.while_(c[0], c[1]),
            View::For { var, .. } => a.for_(
                self.ident(var)?,
                c[0],
                c[1],
                match aux {
                    0 => DirectionFlag::Upto,
                    1 => DirectionFlag::Downto,
                    _ => return Err(Unsupported("unknown for direction")),
                },
                c[2],
            ),
            View::ForOf { var, .. } => a.for_of(self.ident(var)?, c[0], c[1]),
            View::ForAwaitOf { var, .. } => a.for_await_of(self.ident(var)?, c[0], c[1]),
            View::Assign { var, .. } => a.assign(self.ident(var)?, c[0]),
            View::Break => a.break_(),
            View::Continue => a.continue_(),
            _ => return Err(Unsupported("JS-level node in Lambda export")),
        })
    }
}

/// Export without running Lambda smart-constructor rewrites or changing the
/// legacy identifier counter. Each Bir node is decoded once.
pub fn export_lambda(program: &Imported) -> Result<LamProgram, Unsupported> {
    enum Work<'a> {
        Enter(NodeId),
        Finish(View<'a>, u16, usize),
    }
    let b = &program.arena;
    let mut a = LamArena::new();
    let mut work = vec![Work::Enter(program.root)];
    let mut values = Vec::new();
    while let Some(task) = work.pop() {
        match task {
            Work::Enter(id) => {
                let node = b.node(id);
                let view = node.view(&b.lists);
                let children = view.children();
                work.push(Work::Finish(view, node.aux(), children.len()));
                work.extend(children.into_iter().rev().map(Work::Enter));
            }
            Work::Finish(view, aux, count) => {
                let start = values.len() - count;
                let result = program.export_node(&mut a, view, aux, &values[start..])?;
                values.truncate(start);
                values.push(result);
            }
        }
    }
    Ok(LamProgram {
        arena: a,
        root: values[0],
    })
}

#[cfg(test)]
mod roundtrip_tests {
    use super::*;

    fn identity(a: &LamArena, root: Lam) {
        let imported = import_lambda(a, root).unwrap();
        imported.arena.validate(Some(imported.root)).unwrap();
        let exported = export_lambda(&imported).unwrap();
        let mut before = Vec::new();
        let mut after = Vec::new();
        crate::lambda::sexp_lambda::print_lambda(&a.export(root), &mut before).unwrap();
        crate::lambda::sexp_lambda::print_lambda(&exported.to_tree(), &mut after).unwrap();
        assert_eq!(
            String::from_utf8(before).unwrap(),
            String::from_utf8(after).unwrap()
        );
    }

    #[test]
    fn round_created_renames_preserve_names_flags_and_stamp_order() {
        let source = Ident::new("temporary", 40, crate::ident::IdentFlags::NONE);
        let mut a = LamArena::new();
        let root = a.var(source);
        let mut imported = import_lambda(&a, root).unwrap();
        let View::Var { var: original } = imported.arena.view(imported.root) else {
            panic!("expected variable");
        };
        let generator = crate::context::IdGenerator::new();
        generator.set_current_stamp(100);
        for stamp in [101, 102] {
            let fresh = imported.arena.new_var_id(source.name_atom(), stamp);
            assert!(imported.ident(fresh).is_err());
            imported.register_rename(fresh, original).unwrap();
            assert_eq!(imported.ident(fresh).unwrap(), source.rename(&generator));
            assert_eq!(imported.ident(original).unwrap(), source);
        }
    }

    #[test]
    fn float_spellings_round_trip_including_nested_blocks() {
        for spelling in [
            "1.",
            "1.0",
            "1e0",
            "0x1p0",
            "1.00",
            "-0.",
            "-0.0",
            "infinity",
            "-infinity",
            "nan",
            "-nan",
            "Infinity",
            "-Infinity",
            "NaN",
            "1e999",
            "-1e999",
        ] {
            let mut a = LamArena::new();
            let root = a.const_(C::Float(spelling.into()));
            identity(&a, root);
            let nested = C::Block {
                tag_info: Box::new(crate::lambda::lam_tag_info::TagInfo::Tuple),
                elements: vec![C::Some(Box::new(C::Block {
                    tag_info: Box::new(crate::lambda::lam_tag_info::TagInfo::Tuple),
                    elements: vec![C::Float(spelling.into())],
                }))],
            };
            let root = a.const_(nested);
            identity(&a, root);
        }
    }

    #[test]
    fn equal_float_values_keep_distinct_pool_entries() {
        let mut b = Bir::default();
        let mut ids = Vec::new();
        for spelling in ["1.", "1.0", "1e0", "0x1p0", "1.00"] {
            let id = b.intern_float(spelling);
            assert!(!ids.contains(&id));
            assert_eq!(id, b.intern_float(spelling));
            let Constant::Float(f) = b.constant(id) else {
                panic!("not a float")
            };
            assert_eq!(f.value(), 1.0);
            assert_eq!(b.text(f.spelling()), spelling);
            ids.push(id);
        }
        let id = b.intern_float("-0.");
        let Constant::Float(f) = b.constant(id) else {
            panic!("not a float")
        };
        assert_eq!(f.value().to_bits(), (-0.0f64).to_bits());
    }

    #[test]
    fn identity_retains_constants_and_binder_metadata() {
        for value in [
            C::JsNull,
            C::JsUndefined { is_unit: true },
            C::JsTrue,
            C::JsFalse,
            C::Int {
                i: -3,
                comment: Some(Box::new(
                    crate::lambda::lam_constant::PointerInfo::ShapeNone,
                )),
            },
            C::NativeInt {
                i: i64::MIN,
                comment: None,
            },
            C::Char(97),
            C::String("a\0b".into()),
            C::ImmString("immutable".into()),
            C::BigInt {
                negative: true,
                value: "000".into(),
            },
            C::Some(Box::new(C::JsNull)),
            C::Pointer("tag".into()),
            C::ModuleAlias,
        ] {
            let mut a = LamArena::new();
            let root = a.const_(value);
            identity(&a, root);
        }
        let mut a = LamArena::new();
        let p = Ident::create_local("param");
        let f = Ident::create_local("f");
        let body = a.var(p);
        let params = a.add_idents(&[p]);
        let h = a.add_func(
            1,
            params,
            crate::lambda::FunctionAttribute::default(),
            crate::lambda::LamLoc::NONE,
        );
        let fun = a.function_with(h, body);
        let body = a.var(f);
        let root = a.letrec(&[(f, fun)], body);
        identity(&a, root);
    }

    #[test]
    fn import_records_loop_label_fact() {
        let mut a = LamArena::new();
        let jump = a.break_();
        let scrutinee = a.const_(C::int(0));
        let info = a.add_switch(false, [], false, [], true, SwitchDispatch::Direct);
        let actions = a.add_list(&[jump]);
        let body = a.switch_raw(scrutinee, actions, info);
        let condition = a.const_(C::JsTrue);
        let root = a.while_(condition, body);
        let imported = import_lambda(&a, root).unwrap();
        assert!(imported.arena.loop_needs_label(imported.root));
        imported.arena.validate(Some(imported.root)).unwrap();
    }

    #[test]
    fn identity_retains_static_catches_loops_and_switches() {
        let mut a = LamArena::new();
        let p = Ident::create_local("caught");
        let arg = a.const_(C::int(42));
        let body = a.static_raise(7, &[arg]);
        let handler = a.var(p);
        let caught = a.static_catch(body, 7, &[p], handler);
        let scrutinee = a.const_(C::int(0));
        let info = a.add_switch(false, [], false, [], true, SwitchDispatch::Direct);
        let actions = a.add_list(&[caught]);
        let switch = a.switch_raw(scrutinee, actions, info);
        let cond = a.const_(C::JsFalse);
        let root = a.while_(cond, switch);
        identity(&a, root);

        let mut a = LamArena::new();
        let i = Ident::create_local("i");
        let start = a.const_(C::int(10));
        let end = a.const_(C::int(0));
        let body = a.var(i);
        let root = a.for_(i, start, end, DirectionFlag::Downto, body);
        identity(&a, root);
    }
}

/// The JS-level bridge is explicitly unfinished. No opaque legacy tree is
/// smuggled into Bir, and callers must keep using the legacy JS arena.
pub fn import_js(_program: &crate::js_ir::arena::JsProgram) -> Result<Imported, Unsupported> {
    Err(Unsupported("JS arena import not implemented"))
}

#[cfg(test)]
mod fallback_tests {
    use super::*;

    #[test]
    fn excessive_default_weight_is_unsupported_not_a_panic() {
        let mut a = LamArena::new();
        let mut root = a.const_(C::JsNull);
        for _ in 0..32 {
            let scrut = a.const_(C::int(0));
            let info = a.add_switch(false, [], false, [], true, SwitchDispatch::Direct);
            let actions = a.add_list(&[root]);
            root = a.switch_raw(scrut, actions, info);
        }
        assert!(matches!(
            import_lambda(&a, root),
            Err(Unsupported("use weight outside u32"))
        ));
    }

    #[test]
    fn excessive_weighted_variable_count_is_unsupported_not_a_panic() {
        let mut a = LamArena::new();
        let x = Ident::create_local("x");
        let left = a.var(x);
        let right = a.var(x);
        let mut root = a.seq_raw(left, right);
        // Each use fits u32 (2^31), but their sum does not.
        for _ in 0..31 {
            let scrut = a.const_(C::int(0));
            let info = a.add_switch(false, [], false, [], true, SwitchDispatch::Direct);
            let actions = a.add_list(&[root]);
            root = a.switch_raw(scrut, actions, info);
        }
        assert!(matches!(
            import_lambda(&a, root),
            Err(Unsupported("use count outside u32"))
        ));
    }

    #[test]
    fn excessive_weighted_exit_count_is_unsupported_not_a_panic() {
        let mut a = LamArena::new();
        let left = a.static_raise(7, &[]);
        let right = a.static_raise(7, &[]);
        let mut body = a.seq_raw(left, right);
        for _ in 0..31 {
            let scrut = a.const_(C::int(0));
            let info = a.add_switch(false, [], false, [], true, SwitchDispatch::Direct);
            let actions = a.add_list(&[body]);
            body = a.switch_raw(scrut, actions, info);
        }
        let handler = a.const_(C::JsNull);
        let root = a.static_catch(body, 7, &[], handler);
        assert!(matches!(
            import_lambda(&a, root),
            Err(Unsupported("use count outside u32"))
        ));
    }

    #[test]
    fn js_import_is_an_explicit_fallback() {
        let program = crate::js_ir::arena::JsProgram::new_in(
            vec![],
            vec![],
            crate::js_ir::arena::JsArena::new(),
        );
        assert!(matches!(
            import_js(&program),
            Err(Unsupported("JS arena import not implemented"))
        ));
    }
}
