//! `lam_pass_deep_flatten.rs`: the first diagnostic-only level L round.
//! The explicit continuations below are the `aux`/`flatten` call stack;
//! groups belong to one invocation of `flatten`, not to the whole sweep.
use crate::bir::engine::{Changed, Engine, Facts, OpMask, Order, Round};
use crate::bir::*;
use crate::lambda::LamLoc;
use crate::lambda::lam_compat::FieldDbgInfo;
use crate::lambda::rec_groups::{Groups, RecGroups};
use crate::lambda::lam_primitive::{Mutable, Primitive};
use crate::lambda::lam_tag_info::FieldAt;
use crate::bir::dense::DenseTable;

/// `aux` matches lets and recursive groups (legacy lines 222-252); sequences
/// are candidates only while `flatten` threads groups through them (198-210).
/// The stateful order preserves body-before-value in ordinary lets (230-231),
/// value-before-body while regrouping (164), and left-to-right shallow_map.
/// Rebuilds use shallow_map's constructors, including if/seq in today's code.
/// No ident_tbl is read and no old subtree is read after an edit: current
/// facts, no snapshots. `rule` is unused by the stateful driver.
pub static FLATTEN: Round = Round {
    name: "deep_flatten",
    mask: OpMask::LET.or(OpMask::LETREC),
    order: Order::Stateful(run),
    renorm: OpMask::SHALLOW_MAP.or(OpMask::IF).or(OpMask::SEQ),
    facts: Facts::Current,
    guard: None,
    rule: |_, _| Changed::No,
};

// Release the old binding shell only after its kept children were detached.
// The placeholder owns no variables; the final fill retains the root handle.
fn vacate(e: &mut Engine<'_>, n: NodeId) {
    let value = e.intern_const(Constant::Undefined(true));
    e.put(n, View::Const { value }, 0);
}

fn fired(e: &mut Engine<'_>, name: &'static str) {
    *e.stats.rules.entry(name).or_default() += 1;
}
fn immutable(b: &Bir, n: NodeId) -> bool {
    matches!(b.view(n), View::Prim { primitive, .. }
        if matches!(b.primitive(primitive).primitive, Primitive::Pmakeblock(_, Mutable::Immutable)))
}
fn variable(b: &Bir, n: NodeId, var: VarId) -> bool {
    matches!(b.view(n), View::Var { var: v } if v == var)
}

/// Legacy `rhs_is_beta_residue`, lines 75-94 (OCaml's beta residue guard).
/// Compute once, bottom-up: testing each suffix of a 10,000-let residue by
/// walking it would be quadratic. The decisions concern untouched inputs.
fn beta_table(e: &Engine<'_>, root: NodeId) -> Vec<bool> {
    let mut out = Vec::new();
    let mut work = vec![(root, false)];
    while let Some((n, done)) = work.pop() {
        if !done && !e.summary(n).intersects(OpMask::LET) {
            out.resize(out.len().max(n.index() + 1), false);
            out[n.index()] = e.bir().node(n).op() == Op::Apply;
            continue;
        }
        if !done {
            work.push((n, true));
            work.extend(e.bir().view(n).children().into_iter().map(|c| (c, false)));
            continue;
        }
        out.resize(out.len().max(n.index() + 1), false);
        out[n.index()] = match e.bir().view(n) {
            View::Apply { .. } => true,
            View::Let {
                value: Some(v),
                body,
                ..
            } => {
                e.bir().node(n).aux() <= 2
                    && (immutable(e.bir(), v) || e.bir().node(v).op() == Op::Var)
                    && out[body.index()]
            }
            _ => false,
        };
    }
    out
}

/// Legacy `regroups_binding`, lines 98-120; OCaml regroups_binding.
fn regroups(e: &Engine<'_>, n: NodeId, beta: &[bool]) -> bool {
    let View::Let {
        var,
        value: Some(v),
        ..
    } = e.bir().view(n)
    else {
        return false;
    };
    if beta.get(v.index()).copied().unwrap_or(false) {
        return false;
    }
    match e.bir().view(v) {
        View::Let { .. } | View::LetRec { .. } | View::Seq { .. } => true,
        View::Prim { args, primitive } => match &e.bir().primitive(primitive).primitive {
            Primitive::PnullToOpt | Primitive::PnullUndefinedToOpt => {
                !matches!(args, [x] if e.bir().node(*x).op() == Op::Var)
            }
            Primitive::Pmakeblock(_, Mutable::Immutable) => named(e, e.bir().node(n).aux(), var),
            _ => false,
        },
        _ => false,
    }
}
fn named(e: &Engine<'_>, kind: u16, var: VarId) -> bool {
    kind <= 2
        && matches!(
            e.bir().vars().name(var).as_str(),
            "match" | "include" | "param"
        )
}

/// Legacy `Lam_hit.hit_variable`, used by eliminate_tuple (lines 62-66)
/// and refine_let (lam_util.rs:110-115). A candidate scan, not a whole-unit
/// fact. Assignment targets count as occurrences too.
pub(crate) fn hit(e: &Engine<'_>, root: NodeId, var: VarId) -> bool {
    hit_with_work(e, root, var, &mut Vec::new())
}

pub(crate) fn hit_with_work(e: &Engine<'_>, root: NodeId, var: VarId, work: &mut Vec<NodeId>) -> bool {
    work.clear(); work.push(root);
    let mut found = false;
    while let Some(n) = work.pop() {
        match e.bir().view(n) {
            View::Var { var: v } | View::Assign { var: v, .. } if v == var => { found = true; break; }
            view => work.extend((0..view.child_count()).map(|at| view.child_at(at))),
        }
    }
    work.clear(); found
}

/// The variables of the projections [`eliminate_tuple`] found.
struct Projected {
    /// By element of the block, with the position the read names.
    elements: DenseTable<(i32, VarId)>,
    /// The fields a sparse record does not write, ascending by position, with
    /// what the read says of the field.
    unwritten: Vec<(i32, FieldDbgInfo, VarId)>,
    /// The earlier variables of the written fields that are read again, with
    /// the element.
    again: Vec<(VarId, usize)>,
    /// All the earlier variables, each with the last one, which the field is
    /// bound to.
    earlier: Vec<(VarId, VarId)>,
}

/// Legacy `eliminate_tuple` (lam_pass_deep_flatten.rs;
/// lam_pass_deep_flatten.ml:31-34) of a block `block` of `len` elements.
/// Dense lookup by element; duplicate positions retain the last projection, and
/// the variables of the others are aliases of its variable.
/// O(projection spine + hit scan), and that of `TagInfo::field_at` per
/// projection; scratch entries are cleared only when touched. A sort of the
/// unwritten fields that are read.
fn eliminate_tuple(
    e: &Engine<'_>,
    var: VarId,
    mut body: NodeId,
    block: PrimId,
    len: usize,
    projected: &mut Projected,
) -> Option<NodeId> {
    let Primitive::Pmakeblock(tag, _) = &e.bir().primitive(block).primitive else {
        unreachable!("an immutable block")
    };
    projected.elements.clear();
    projected.unwritten.clear();
    projected.again.clear();
    projected.earlier.clear();
    loop {
        if let View::Let {
            var: field,
            value: Some(value),
            body: next,
        } = e.bir().view(body)
            && e.bir().node(body).aux() == 1
            && let View::Prim {
                args: [tuple],
                primitive,
            } = e.bir().view(value)
            && let Primitive::Pfield(index, info) = &e.bir().primitive(primitive).primitive
            && variable(e.bir(), *tuple, var)
        {
            match tag.field_at(*index, info.name(), len) {
                FieldAt::Written(element) => {
                    if let Some((before, first)) = projected.elements.get(element) {
                        if before != *index {
                            return None;
                        }
                        projected.again.push((first, element));
                    }
                    projected.elements.insert(element, (*index, field));
                }
                FieldAt::NotWritten => projected.unwritten.push((*index, *info, field)),
                FieldAt::Missing => return None,
            }
            body = next;
            continue;
        }
        break;
    }
    // The last projection of a position is the one that counts.
    let unwritten = &mut projected.unwritten;
    unwritten.reverse();
    unwritten.sort_by_key(|(at, ..)| *at);
    if unwritten.windows(2).any(|pair| pair[0].0 == pair[1].0 && pair[0].1.name() != pair[1].1.name()) {
        return None;
    }
    let earlier = &mut projected.earlier;
    for &(first, element) in &projected.again {
        earlier.push((first, projected.elements.get(element).expect("an element that was read").1));
    }
    unwritten.dedup_by(|(at, _, first), (kept, _, last)| {
        if at == kept {
            earlier.push((*first, *last));
        }
        at == kept
    });
    (!hit(e, body, var)).then_some(body)
}

/// Legacy is_safe_to_alias (lam_util.rs:15-32; lam_util.ml:79-98).
pub(crate) fn safe_alias(e: &Engine<'_>, mut n: NodeId) -> bool {
    loop {
        match e.bir().view(n) {
            View::Var { .. } | View::Const { .. } => return true,
            View::Prim { args, primitive } => match (&e.bir().primitive(primitive).primitive, args)
            {
                (Primitive::Ptemplate(segments), []) => return segments.len() == 1,
                (Primitive::Pfield(_, FieldDbgInfo::Module { .. }), [x]) => {
                    return matches!(e.bir().node(*x).op(), Op::Global | Op::Var);
                }
                (Primitive::PsomeNotNest, [x]) => n = *x,
                _ => return false,
            },
            _ => return false,
        }
    }
}

/// Legacy no_side_effects, lam_analysis.rs:215-265. Bir PURE is deliberately
/// more conservative; using it here would retain Strict instead of StrictOpt.
pub(crate) fn pure(e: &Engine<'_>, root: NodeId) -> bool {
    pure_with_work(e, root, &mut Vec::new())
}

pub(crate) fn pure_with_work(e: &Engine<'_>, root: NodeId, work: &mut Vec<NodeId>) -> bool {
    work.clear(); work.push(root);
    let result = (|| {
    while let Some(n) = work.pop() {
        match e.bir().view(n) {
            View::Var { .. } | View::Const { .. } | View::Fun { .. } | View::Global { .. } => {
                continue;
            }
            View::Prim { args, primitive } => {
                use crate::lambda::lam_analysis::ConstantProperties;
                let (nonzero, nonnegative_bigint) = args.get(1).map_or((false, false), |n| match e.bir().view(*n) {
                    View::Const { value } => match e.bir().constant(value) {
                        Constant::Int(i) | Constant::DecoratedInt { value: i, native: false, .. } => (*i as i32 != 0, false),
                        Constant::NativeInt(i) | Constant::DecoratedInt { value: i, native: true, .. } => (*i != 0, false),
                        Constant::BigInt(s) => { let text = e.bir().text(*s); (text.trim_start_matches(['-', '+']) != "0", !text.starts_with('-')) }
                        _ => (false, false),
                    },
                    _ => (false, false),
                });
                if !crate::lambda::lam_analysis::is_pure_primitive_with_properties(
                    &e.bir().primitive(primitive).primitive,
                    ConstantProperties { nonzero, nonnegative_bigint },
                ) {
                    return false;
                }
            }
            View::Let { .. }
            | View::LetRec { .. }
            | View::Try { .. }
            | View::TryFinally { .. }
            | View::If { .. }
            | View::Seq { .. } => {}
            _ => return false,
        }
        let view = e.bir().view(n);
        work.extend((0..view.child_count()).map(|at| view.child_at(at)));
    }
    true
    })();
    work.clear(); result
}

/// Legacy refine_let_parts, lam_util.rs:66-140 (lam_util.ml:68-138).
pub(crate) fn refine(e: &mut Engine<'_>, n: NodeId) -> Changed {
    let View::Let {
        var,
        value: Some(value),
        body,
    } = e.bir().view(n)
    else {
        return Changed::No;
    };
    if variable(e.bir(), body, var) {
        e.promote(n, value);
        fired(e, "refine-return");
        return Changed::Yes;
    }
    match e.bir().view(body) {
        View::Prim {
            args: [arg],
            primitive,
        } if variable(e.bir(), *arg, var)
            && !matches!(
                e.bir().primitive(primitive).primitive,
                Primitive::Pmakeblock(..) | Primitive::Pjsx(_)
            ) =>
        {
            e.detach(value);
            e.put(
                n,
                View::Prim {
                    args: &[value],
                    primitive,
                },
                0,
            );
            e.normalise(n);
            fired(e, "refine-prim");
            return Changed::Yes;
        }
        View::Apply {
            callee,
            args: [arg],
            info,
        } if variable(e.bir(), *arg, var) && !hit(e, callee, var) => {
            e.detach(value);
            e.detach(callee);
            e.put(
                n,
                View::Apply {
                    callee,
                    args: &[value],
                    info,
                },
                0,
            );
            fired(e, "refine-call");
            return Changed::Yes;
        }
        _ => {}
    }
    let kind = e.bir().node(n).aux();
    let next = if matches!(kind, 0 | 2) && safe_alias(e, value) {
        1
    } else if kind == 0 && e.pure(value) {
        2
    } else {
        kind
    };
    if next == kind {
        return Changed::No;
    }
    e.detach(value);
    e.detach(body);
    vacate(e, n);
    e.put(
        n,
        View::Let {
            var,
            value: Some(value),
            body,
        },
        next,
    );
    fired(e, "refine-kind");
    Changed::Yes
}

enum Group {
    Single(u16, VarId, NodeId),
    Recursive(VarId, Vec<NodeId>),
    Nop(NodeId),
}
enum Work {
    Aux(NodeId),
    Finish(NodeId, u64, bool),
    /// The values of a `let rec` are rewritten.
    Extract(NodeId),
    /// Its body is too: the leading members that leave the group, and the
    /// enclosing groups that its values mention.
    Regroup(NodeId, usize, Groups),
    // These belong to the innermost spine.
    Flat(NodeId),
    Return(NodeId),
    Binding(Binding, bool),
    Sequence(NodeId),
    Fold,
}
/// An ordinary let taken apart, without its value.
struct Binding {
    kind: u16,
    var: VarId,
    body: NodeId,
}
/// One invocation of `flatten`: the let whose slot the folded groups fill,
/// and the groups so far.
struct Spine {
    root: NodeId,
    groups: Vec<Group>,
}

/// Free the shell of `n`, whose kept children are detached: `flatten` goes on
/// below it, and an edit there repairs the facts of every parent it finds, so
/// no parent may keep a child that is gone. The root of the spine has no
/// child that names it as its parent either, and keeps its slot for `fold`.
/// One step per node freed.
fn leave(e: &mut Engine<'_>, spine: &Spine, n: NodeId) {
    if n != spine.root {
        e.release(n);
    }
}

/// Null conversion arm, legacy lines 142-162; OCaml:126-141. Allocate the
/// rename before entering its argument, and keep the shared counter order.
fn null_binding(e: &mut Engine<'_>, n: NodeId, beta: &mut Vec<bool>) -> bool {
    let View::Let {
        var,
        value: Some(value),
        body,
    } = e.bir().view(n)
    else {
        return false;
    };
    let View::Prim {
        args: [arg],
        primitive,
    } = e.bir().view(value)
    else {
        return false;
    };
    let arg = *arg;
    let p = &e.bir().primitive(primitive).primitive;
    if !matches!(p, Primitive::PnullToOpt | Primitive::PnullUndefinedToOpt)
        || e.bir().node(arg).op() == Op::Var
    {
        return false;
    }
    let primitive = e.intern_prim(p.clone(), LamLoc::NONE);
    let kind = e.bir().node(n).aux();
    let weight = e.weight(n);
    let fresh = e.rename_var(var);
    e.detach(arg);
    e.detach(body);
    vacate(e, n);
    let v = e.node(View::Var { var: fresh }, 0, weight);
    let wrapped = e.node(
        View::Prim {
            args: &[v],
            primitive,
        },
        0,
        weight,
    );
    let inner = e.node(
        View::Let {
            var,
            value: Some(wrapped),
            body,
        },
        1,
        weight,
    );
    // Allocation reuses freed slots. Never interpret a new primitive's slot
    // as the beta-residue decision of its previous occupant.
    for created in [v, wrapped, inner] {
        beta.resize(beta.len().max(created.index() + 1), false);
        beta[created.index()] = false;
    }
    e.put(
        n,
        View::Let {
            var: fresh,
            value: Some(arg),
            body: inner,
        },
        kind,
    );
    fired(e, "null-binding");
    true
}

/// `Lam_group.nop_cons` (lam_group.ml:36-39): a term whose value nobody reads,
/// kept only for its effects. One read of its node.
fn nop_cons(e: &mut Engine<'_>, groups: &mut Vec<Group>, n: NodeId) {
    if matches!(e.bir().node(n).op(), Op::Var | Op::Const | Op::Fun) {
        e.release(n);
        fired(e, "pure-sequence-head");
    } else {
        groups.push(Group::Nop(n));
        fired(e, "sequence-head");
    }
}

/// Flatten's named block arm, legacy lines 165-187 (OCaml:142-213).
fn block_binding(
    e: &mut Engine<'_>,
    &Binding { kind, var, body }: &Binding,
    value: NodeId,
    groups: &mut Vec<Group>,
    projected: &mut Projected,
) -> Option<NodeId> {
    if !named(e, kind, var) || !immutable(e.bir(), value) {
        return None;
    }
    let View::Prim { args, primitive } = e.bir().view(value) else {
        unreachable!()
    };
    let stripped = eliminate_tuple(e, var, body, primitive, args.len(), projected)?;
    let Primitive::Pmakeblock(tag, _) = &e.bir().primitive(primitive).primitive else {
        unreachable!("an immutable block")
    };
    let fields: Vec<_> = args.iter().enumerate().map(|(at, arg)| (tag.position_of(at), *arg)).collect();
    let weight = e.weight(value);
    let none = |e: &mut Engine<'_>, groups: &mut Vec<Group>, var| {
        let value = e.intern_const(Constant::Undefined(false));
        let value = e.node(View::Const { value }, 0, weight);
        groups.push(Group::Single(kind, var, value));
    };
    let mut unwritten = projected.unwritten.iter().peekable();
    for (element, (position, arg)) in fields.into_iter().enumerate() {
        while let Some((.., var)) = unwritten.next_if(|(at, ..)| *at < position) {
            none(e, groups, *var);
        }
        e.detach(arg);
        match projected.elements.get(element) {
            Some((_, var)) => groups.push(Group::Single(kind, var, arg)),
            None => nop_cons(e, groups, arg),
        }
    }
    for (.., var) in unwritten {
        none(e, groups, *var);
    }
    for &(first, last) in &projected.earlier {
        let last = e.node(View::Var { var: last }, 0, weight);
        groups.push(Group::Single(1, first, last));
    }
    e.release(value);
    if stripped != body {
        // The projections: their variables are the groups' now.
        e.detach(stripped);
        e.release(body);
    }
    fired(e, "named-block");
    Some(stripped)
}

/// Legacy lambda_of_groups, lines 32-41 (OCaml:108). Each group is folded
/// once. Detached children retain their original use weight.
fn fold(e: &mut Engine<'_>, Spine { root, groups }: Spine, mut result: NodeId) {
    let weight = e.weight(root);
    vacate(e, root);
    for group in groups.into_iter().rev() {
        result = match group {
            Group::Single(kind, var, value) => {
                let n = e.node(
                    View::Let {
                        var,
                        value: Some(value),
                        body: result,
                    },
                    kind,
                    weight,
                );
                refine(e, n);
                n
            }
            Group::Recursive(first, values) => e.node(
                View::LetRec {
                    first,
                    values: &values,
                    body: result,
                },
                0,
                weight,
            ),
            Group::Nop(first) => {
                let n = e.node(
                    View::Seq {
                        first,
                        second: result,
                    },
                    0,
                    weight,
                );
                e.normalise(n);
                n
            }
        };
    }
    e.fill(root, result);
}

/// aux's non-regrouping let arm, legacy:222-234; OCaml:96-266.
fn aux_binding(work: &mut Vec<Work>, n: NodeId, value: NodeId, body: NodeId, revision: u64) {
    work.push(Work::Finish(n, revision, true));
    work.push(Work::Aux(value));
    work.push(Work::Aux(body));
}

/// aux's regrouping let arm, legacy:235-239; OCaml:96-266.
fn aux_regroup(work: &mut Vec<Work>, spines: &mut Vec<Spine>, n: NodeId) {
    spines.push(Spine { root: n, groups: Vec::new() });
    work.push(Work::Fold);
    work.push(Work::Flat(n));
}

/// The variables of a `let rec`: one run. O(1).
fn members(first: VarId, count: usize) -> impl Iterator<Item = VarId> {
    (first.0..first.0 + count as u32).map(VarId)
}

/// aux's let-rec arm, OCaml:228-262: the values in order, `extract`, then the
/// body. One step per member.
fn aux_recursive(e: &Engine<'_>, work: &mut Vec<Work>, groups: &mut RecGroups<VarId, NodeId>, n: NodeId) {
    let View::LetRec { first, values, .. } = e.bir().view(n) else { unreachable!() };
    groups.open(members(first, values.len()));
    work.push(Work::Extract(n));
    work.extend(values.iter().rev().copied().map(Work::Aux));
}

/// The variable that `n` reads or assigns (`Lam_hit.hit_variables`), with the
/// children of `n` pushed. One step per child.
fn read(b: &Bir, n: NodeId, work: &mut Vec<NodeId>) -> Option<VarId> {
    let view = b.view(n);
    work.extend((0..view.child_count()).map(|at| view.child_at(at)));
    match view {
        View::Var { var } | View::Assign { var, .. } => Some(var),
        _ => None,
    }
}

/// `extract` found `leading` members that leave the group of `n`: strict lets
/// in front of what is left of it (OCaml:249-262). One step per member, and
/// the cost of `fold`.
fn extract(e: &mut Engine<'_>, n: NodeId, leading: usize) {
    let View::LetRec { first, values, body } = e.bir().view(n) else { unreachable!() };
    let mut values = values.to_vec();
    for &value in &values {
        e.detach(value);
    }
    e.detach(body);
    let recursive = values.split_off(leading);
    let mut groups: Vec<Group> = values
        .into_iter()
        .zip(members(first, leading))
        .map(|(value, var)| Group::Single(0, var, value))
        .collect();
    // An empty group stays, as in the legacy pass.
    let rest = if recursive.is_empty() { first } else { VarId(first.0 + leading as u32) };
    groups.push(Group::Recursive(rest, recursive));
    fired(e, "extracted-group");
    fold(e, Spine { root: n, groups }, body);
}

/// aux's shallow_map arm, legacy:250; OCaml:96-266.
fn aux_shallow(e: &Engine<'_>, work: &mut Vec<Work>, n: NodeId, revision: u64) {
    work.push(Work::Finish(n, revision, false));
    work.extend(e.bir().view(n).children().into_iter().rev().map(Work::Aux));
}

/// flatten's beta-residue arm, legacy:127-138; OCaml beta residue guard.
fn flatten_residue(e: &mut Engine<'_>, work: &mut Vec<Work>, value: NodeId) {
    fired(e, "beta-residue");
    work.push(Work::Return(value));
    work.push(Work::Aux(value));
}

/// flatten's ordinary let arm, legacy:139-190; OCaml:126-213.
fn flatten_binding(work: &mut Vec<Work>, value: NodeId) {
    work.push(Work::Flat(value));
}

/// flatten's recursive arm, legacy:192-197; OCaml:96-266. The group is
/// complete already: a value keeps its slot while it is rewritten.
fn flatten_recursive(work: &mut Vec<Work>, spine: &mut Spine, first: VarId, values: Vec<NodeId>, body: NodeId) {
    work.push(Work::Flat(body));
    work.extend(values.iter().rev().copied().map(Work::Aux));
    spine.groups.push(Group::Recursive(first, values));
}

/// flatten's sequence arm, legacy:198-210; lam_group.ml:36-39.
fn flatten_sequence(work: &mut Vec<Work>, first: NodeId, second: NodeId) {
    work.push(Work::Sequence(second));
    work.push(Work::Flat(first));
}

/// flatten's terminal arm, legacy:211; OCaml:96-266.
fn flatten_terminal(work: &mut Vec<Work>, n: NodeId) {
    work.push(Work::Return(n));
    work.push(Work::Aux(n));
}

/// Stateful, nonrecursive translation of aux (legacy lines 219-255;
/// OCaml:96-266). Ordinary lets visit body then value; flatten visits value
/// then body while carrying groups; recursive values and shallow-map children
/// retain their source order. No two whole-tree Pre/Post sweeps can reproduce
/// both orders and the time at which a null conversion allocates its rename.
fn run(e: &mut Engine<'_>, root: NodeId) -> Changed {
    let mut beta = beta_table(e, root);
    // A block's arity is bounded by the original unit's node count. This
    // scratch table is reused for every candidate, clearing touched fields.
    let mut projected = Projected { elements: DenseTable::new(e.bir().nodes.len()), unwritten: Vec::new(), again: Vec::new(), earlier: Vec::new() };
    let mut work = vec![Work::Aux(root)];
    let mut spines: Vec<Spine> = Vec::new();
    let mut groups = RecGroups::new();
    let mut result = root;
    let mut revision = 0;
    while let Some(task) = work.pop() {
        match task {
            Work::Aux(n) => {
                if !e.enter_candidate(n, FLATTEN.mask) {
                    continue;
                }
                match e.bir().view(n) {
                    View::Let {
                        value: Some(value),
                        body,
                        ..
                    } if !regroups(e, n, &beta) => {
                        aux_binding(&mut work, n, value, body, revision);
                    }
                    View::Let { .. } => {
                        aux_regroup(&mut work, &mut spines, n);
                    }
                    View::LetRec { .. } => aux_recursive(e, &mut work, &mut groups, n),
                    _ => aux_shallow(e, &mut work, n, revision),
                }
            }
            Work::Finish(n, before, is_let) => {
                if is_let {
                    if refine(e, n) == Changed::Yes {
                        revision += 1;
                    }
                } else if before != revision
                    && FLATTEN.renorm.intersects(OpMask::of(e.bir().node(n).op()))
                    && e.normalise(n) == Changed::Yes
                {
                    revision += 1;
                }
                e.finish_candidate(n);
            }
            Work::Extract(n) => {
                let (bir, finished) = e.finished_groups();
                let View::LetRec { first, values, body } = bir.view(n) else { unreachable!() };
                let (leading, outer) =
                    groups.close(members(first, values.len()), values, finished, |n, work| read(bir, n, work));
                work.push(Work::Regroup(n, leading, outer));
                work.push(Work::Aux(body));
            }
            Work::Regroup(n, leading, outer) => {
                let (bir, finished) = e.finished_groups();
                let View::LetRec { body, .. } = bir.view(n) else { unreachable!() };
                let outer = groups.finish(outer, body, finished, |n, work| read(bir, n, work));
                if leading > 0 {
                    extract(e, n, leading);
                    revision += 1;
                }
                e.finish_candidate(n);
                if let Some(outer) = outer {
                    e.finished_groups().1.insert(n, outer);
                }
            }
            Work::Flat(n) => {
                let spine = spines.last_mut().expect("an open spine");
                e.stats.entered += 1;
                match e.bir().view(n) {
                    View::Let {
                        value: Some(value),
                        body,
                        ..
                    } => {
                        let residue = beta.get(value.index()).copied().unwrap_or(false);
                        if !residue && null_binding(e, n, &mut beta) {
                            revision += 1;
                            work.push(Work::Flat(n));
                            continue;
                        }
                        let View::Let { var, .. } = e.bir().view(n) else { unreachable!() };
                        let kind = e.bir().node(n).aux();
                        e.detach(value);
                        e.detach(body);
                        leave(e, spine, n);
                        work.push(Work::Binding(Binding { kind, var, body }, residue));
                        if residue {
                            flatten_residue(e, &mut work, value);
                        } else {
                            flatten_binding(&mut work, value);
                        }
                    }
                    View::LetRec { first, values, body } => {
                        let values = values.to_vec();
                        for &value in &values {
                            e.detach(value);
                        }
                        e.detach(body);
                        leave(e, spine, n);
                        fired(e, "recursive-group");
                        flatten_recursive(&mut work, spine, first, values, body);
                    }
                    View::Seq { first, second } => {
                        e.detach(first);
                        e.detach(second);
                        leave(e, spine, n);
                        flatten_sequence(&mut work, first, second);
                    }
                    _ => flatten_terminal(&mut work, n),
                }
            }
            Work::Return(n) => result = n,
            Work::Binding(binding, residue) => {
                let groups = &mut spines.last_mut().expect("an open spine").groups;
                if !residue && let Some(stripped) = block_binding(e, &binding, result, groups, &mut projected)
                {
                    work.push(Work::Flat(stripped));
                } else {
                    groups.push(Group::Single(binding.kind, binding.var, result));
                    fired(e, "binding");
                    work.push(Work::Flat(binding.body));
                }
            }
            Work::Sequence(second) => {
                let groups = &mut spines.last_mut().expect("an open spine").groups;
                nop_cons(e, groups, result);
                work.push(Work::Flat(second));
            }
            Work::Fold => {
                let spine = spines.pop().expect("an open spine");
                let n = spine.root;
                fold(e, spine, result);
                revision += 1;
                e.finish_candidate(n);
            }
        }
    }
    if revision == 0 {
        Changed::No
    } else {
        Changed::Yes
    }
}

/// The s-expression printer intentionally omits stamps. The round's
/// diagnostic comparison additionally checks every identity, including
/// imported binders, by name, stamp and flags in deterministic tree order.
pub(crate) fn identities(
    a: &crate::lambda::arena::LamArena,
    root: crate::lambda::arena::Lam,
) -> Vec<(crate::name::Name, i32, crate::ident::IdentFlags)> {
    use crate::lambda::arena::Node as L;
    let mut result = Vec::new();
    let mut work = vec![root];
    while let Some(n) = work.pop() {
        let mut add =
            |id: crate::ident::Ident| result.push((id.name_atom(), id.stamp(), id.flags()));
        match a.node(n) {
            L::Var(id)
            | L::GlobalModule(id)
            | L::Let { id, .. }
            | L::TryWith { id, .. }
            | L::For { id, .. }
            | L::ForOf { id, .. }
            | L::ForAwaitOf { id, .. }
            | L::Assign { id, .. } => add(a.ident(id)),
            L::Function { info, .. } => {
                for &id in a.params(info) {
                    add(id);
                }
            }
            L::LetRec { ids, values, .. } => {
                for &id in a.ident_run(ids, a.list_len(values)) {
                    add(id);
                }
            }
            L::StaticCatch { info, .. } => {
                for &id in a.idents(a.catch_payload(info).params) {
                    add(id);
                }
            }
            L::Const(_)
            | L::Apply { .. }
            | L::Prim { .. }
            | L::Switch { .. }
            | L::StringSwitch { .. }
            | L::StaticRaise { .. }
            | L::TryFinally { .. }
            | L::If { .. }
            | L::Sequence(..)
            | L::While(..)
            | L::Break
            | L::Continue => {}
        }
        work.extend(crate::bir::bridge::children(a, a.node(n)).into_iter().rev());
    }
    result
}

/// The first identity of `expected` that `actual` does not have in its place,
/// with what it has there. Two walks (`identities`); check mode only.
pub(crate) fn identity_difference(
    expected: (&crate::lambda::arena::LamArena, crate::lambda::arena::Lam),
    actual: (&crate::lambda::arena::LamArena, crate::lambda::arena::Lam),
) -> Option<String> {
    let (expected, actual) = (identities(expected.0, expected.1), identities(actual.0, actual.1));
    let at = (0..expected.len().max(actual.len())).find(|&at| expected.get(at) != actual.get(at))?;
    Some(format!("expected {:?}, got {:?} at {at}", expected.get(at), actual.get(at)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bir::bridge::{export_lambda, import_lambda};
    use crate::bir::engine::testing::{id, prim};
    use crate::lambda::arena::{Lam, LamArena};
    use crate::lambda::lam_compat::LetKind;
    use crate::lambda::lam_constant::Constant as C;

    fn compare(mut a: LamArena, root: Lam) -> crate::bir::engine::Stats {
        let mut imported = import_lambda(&a, root).unwrap();
        let gen_ = crate::context::IdGenerator::new();
        let stamp = a.ident_stamp_bound();
        gen_.set_current_stamp(stamp);
        let expected = crate::lambda::lam_pass_deep_flatten::deep_flatten(&mut a, root, &gen_);
        let stats = {
            let mut e = Engine::new(&mut imported.arena);
            e.set_current_stamp(stamp as u32);
            e.run(&FLATTEN, imported.root);
            e.stats
        };
        for &(var, source) in &stats.renames {
            imported.register_rename(var, source).unwrap();
        }
        imported.arena.validate(Some(imported.root)).unwrap();
        let actual = export_lambda(&imported).unwrap();
        assert_eq!(
            identities(&actual.arena, actual.root),
            identities(&a, expected)
        );
        let mut before = Vec::new();
        let mut after = Vec::new();
        crate::lambda::sexp_lambda::print_lambda(&a.export(expected), &mut before).unwrap();
        crate::lambda::sexp_lambda::print_lambda(&actual.to_tree(), &mut after).unwrap();
        assert_eq!(
            String::from_utf8(after).unwrap(),
            String::from_utf8(before).unwrap()
        );
        stats
    }

    /// The refined let changes the facts of the `if` around it. Above the
    /// `if` are the parts of the spine that `flatten` has left, one of them
    /// without the pure head that was dropped.
    #[test]
    fn an_edit_below_a_dropped_part_of_the_spine_reads_no_freed_node() {
        for shape in 0..3 {
            let mut a = LamArena::new();
            let x = id("x", 1);
            let module = a.global_module(id("M", 0));
            let member = prim(&mut a, Primitive::Pfield(0, FieldDbgInfo::Module { name: "v".into() }), &[module]);
            let (left, right) = (a.var(x), a.var(x));
            let sum = prim(&mut a, Primitive::Paddint, &[left, right]);
            let refined = a.let_(LetKind::Strict, x, member, sum);
            let (test, other) = (a.var(id("c", 2)), a.unit());
            let branch = a.if_raw(test, refined, other);
            let (head, end) = (a.unit(), a.unit());
            let root = match shape {
                // In the rest of a sequence whose head is dropped.
                0 => {
                    let value = a.seq_raw(head, branch);
                    a.let_(LetKind::Strict, id("outer", 3), value, end)
                }
                // In the body of a let whose value lost its head.
                1 => {
                    let one = crate::bir::engine::testing::call(&mut a, "f", 10);
                    let value = a.seq_raw(head, one);
                    a.let_(LetKind::Strict, id("outer", 3), value, branch)
                }
                // Below the projections of a block that is taken apart.
                _ => {
                    use crate::lambda::lam_tag_info::TagInfo;
                    let (tuple, projected) = (id("match", 4), id("projected", 5));
                    let (one, two) = (a.unit(), a.unit());
                    let block = prim(&mut a, Primitive::Pmakeblock(TagInfo::Tuple, Mutable::Immutable), &[one, two]);
                    let v = a.var(tuple);
                    let field = prim(&mut a, Primitive::Pfield(0, FieldDbgInfo::Tuple), &[v]);
                    let body = a.let_(LetKind::Alias, projected, field, branch);
                    a.let_(LetKind::Strict, tuple, block, body)
                }
            };
            assert!(compare(a, root).rules.contains_key("refine-kind"), "shape={shape}");
        }
    }

    #[test]
    fn named_block_eliminates_projections_and_keeps_unprojected_effects() {
        use crate::lambda::lam_tag_info::TagInfo;
        for escapes in [false, true] {
            let mut a = LamArena::new();
            let tuple = id("match", 1);
            let projected = id("projected", 2);
            let left = crate::bir::engine::testing::call(&mut a, "left", 10);
            let right = crate::bir::engine::testing::call(&mut a, "right", 11);
            let block = prim(
                &mut a,
                Primitive::Pmakeblock(TagInfo::Tuple, Mutable::Immutable),
                &[left, right],
            );
            let v = a.var(tuple);
            let field = prim(&mut a, Primitive::Pfield(0, FieldDbgInfo::Tuple), &[v]);
            let result = a.var(if escapes { tuple } else { projected });
            let body = a.let_(LetKind::Alias, projected, field, result);
            let root = a.let_(LetKind::Strict, tuple, block, body);
            let stats = compare(a, root);
            assert_eq!(
                stats.rules.get("named-block").copied().unwrap_or(0),
                u64::from(!escapes)
            );
        }
    }

    /// `let param = {b: call(), d: 7}`, a record of five fields that writes those
    /// at 1 and 3. The fields are bound in the order of the type, `None` for one
    /// that is not written. Two reads that give one variable to two fields leave
    /// the block as it is. A field that is read twice is bound once, whether or
    /// not the first variable is `used`.
    #[test]
    fn named_block_of_a_sparse_record_binds_the_fields_by_name() {
        use crate::lambda::lam_tag_info::{SparseFields, TagInfo};
        for (reads, used, eliminated) in [
            (vec![(3, "d"), (4, "e"), (0, "a"), (1, "b")], true, true),
            // Through another type: `d` at 0.
            (vec![(0, "d"), (1, "b")], true, true),
            // One field twice, not written and written.
            (vec![(0, "a"), (0, "a")], false, true),
            (vec![(0, "a"), (0, "a")], true, true),
            (vec![(1, "b"), (3, "d"), (1, "b")], false, true),
            (vec![(1, "b"), (3, "d"), (1, "b"), (1, "b")], true, true),
            // One element, and one unwritten position, under two types.
            (vec![(3, "d"), (0, "d")], true, false),
            (vec![(0, "a"), (2, "c"), (0, "e")], true, false),
        ] {
            let mut a = LamArena::new();
            let param = id("param", 1);
            let mut tag = TagInfo::record(vec![("b".into(), false), ("d".into(), false)], crate::parser::ast::MutableFlag::Immutable);
            let TagInfo::Record(record) = &mut tag else { unreachable!() };
            record.sparse = Some(SparseFields { count: 5, positions: vec![1, 3], list: 1 });
            let first = crate::bir::engine::testing::call(&mut a, "call", 20);
            let second = a.const_(C::int(7));
            let block = prim(&mut a, Primitive::Pmakeblock(tag, Mutable::Immutable), &[first, second]);
            let vars: Vec<_> = (usize::from(!used)..reads.len()).map(|at| a.var(id("field", 30 + at as i32))).collect();
            let mut root = prim(&mut a, Primitive::Pmakeblock(TagInfo::Tuple, Mutable::Immutable), &vars);
            for (at, &(position, name)) in reads.iter().enumerate().rev() {
                let of = a.var(param);
                let info = FieldDbgInfo::Record { name: crate::name::Name::new(name) };
                let field = prim(&mut a, Primitive::Pfield(position, info), &[of]);
                root = a.let_(LetKind::Alias, id("field", 30 + at as i32), field, root);
            }
            let root = a.let_(LetKind::Strict, param, block, root);
            let stats = compare(a, root);
            let fired = stats.rules.iter().any(|(rule, count)| *rule == "named-block" && *count != 0);
            assert_eq!(fired, eliminated, "{reads:?}, the first used: {used}");
        }
    }

    #[test]
    fn beta_residue_stays_local_and_recursive_values_are_visited() {
        let mut a = LamArena::new();
        let x = id("x", 1);
        let y = id("y", 2);
        let source = a.var(id("source", 10));
        let call = crate::bir::engine::testing::call(&mut a, "callee", 11);
        let residue = a.let_(LetKind::Strict, y, source, call);
        let body = a.unit();
        let value = a.let_(LetKind::Strict, x, residue, body);
        let result = a.unit();
        let root = a.letrec(&[(id("recursive", 3), value)], result);
        compare(a, root);
    }

    #[test]
    fn three_nested_values_and_effectful_sequence_heads() {
        let mut a = LamArena::new();
        let mut value = crate::bir::engine::testing::call(&mut a, "call", 20);
        for stamp in 1..=3 {
            let head = crate::bir::engine::testing::call(&mut a, "head", 21);
            let seq = a.seq_raw(head, value);
            let body = a.unit();
            value = a.let_(LetKind::Strict, id("bound", stamp), seq, body);
        }
        compare(a, value);
    }

    #[test]
    fn ordinary_let_allocates_in_body_before_value() {
        let mut a = LamArena::new();
        let make = |a: &mut LamArena, stamp| {
            let call = crate::bir::engine::testing::call(a, "f", 30);
            let value = prim(a, Primitive::PnullUndefinedToOpt, &[call]);
            let body = a.var(id("temporary", stamp));
            a.let_(LetKind::Strict, id("temporary", stamp), value, body)
        };
        let left = make(&mut a, 1);
        let value = prim(&mut a, Primitive::PsomeNotNest, &[left]);
        let body = make(&mut a, 2);
        let root = a.let_(LetKind::Strict, id("outer", 3), value, body);
        let stats = compare(a, root);
        assert_eq!(stats.renames.len(), 2);
    }

    #[test]
    fn nullable_variable_and_refine_primitive_and_call() {
        for shape in 0..3 {
            let mut a = LamArena::new();
            let x = id("x", 1);
            let v = a.var(id("source", 2));
            let value = prim(&mut a, Primitive::PnullToOpt, &[v]);
            let use_ = a.var(x);
            let body = match shape {
                0 => prim(&mut a, Primitive::Pnot, &[use_]),
                1 => {
                    let f = a.var(id("f", 3));
                    a.apply_raw(
                        f,
                        &[use_],
                        crate::lambda::ApInfo {
                            loc: LamLoc::NONE,
                        },
                    )
                }
                _ => use_,
            };
            let root = a.let_(LetKind::Strict, x, value, body);
            assert!(compare(a, root).renames.is_empty());
        }
    }

    #[test]
    fn linear_steps_on_ten_thousand_deep_and_wide_nodes() {
        use crate::lambda::lam_tag_info::TagInfo;
        for wide in [false, true] {
            let mut a = LamArena::new();
            let mut root = a.unit();
            let mut args = Vec::new();
            for stamp in 1..=10_000 {
                let body = a.unit();
                let value = if wide { a.unit() } else { root };
                let n = a.let_(LetKind::Strict, id("x", stamp), value, body);
                if wide {
                    args.push(n);
                } else {
                    root = n;
                }
            }
            if wide {
                root = prim(
                    &mut a,
                    Primitive::Pmakeblock(TagInfo::Tuple, Mutable::Immutable),
                    &args,
                );
            }
            let mut imported = crate::bir::engine::testing::import(&a, root);
            let steps = {
                let mut e = Engine::new(&mut imported.arena);
                e.run(&FLATTEN, imported.root);
                e.steps()
            };
            let nodes = if wide { 30_001 } else { 20_001 };
            assert!(steps <= 90 * nodes, "wide={wide}, steps={steps}");
            imported.arena.validate(Some(imported.root)).unwrap();
            eprintln!("flatten wide={wide}: {steps} steps");
        }
    }

    use crate::lambda::lam_pass_deep_flatten::shapes;

    /// Every group of up to three members, and one nested in its values,
    /// becomes what the legacy pass makes of it, identities included.
    #[test]
    fn the_leading_members_of_a_group_leave_it_as_in_legacy() {
        let mut extracted = 0;
        for shape in 0..shapes::COUNT {
            let (a, root) = shapes::nested(shape);
            extracted += compare(a, root).rules.get("extracted-group").copied().unwrap_or(0);
        }
        assert!(extracted > 100, "{extracted}");
    }

    #[test]
    fn linear_steps_on_ten_thousand_members_and_levels() {
        for shape in shapes::GROWING {
            let steps = |size: usize| {
                let (a, root) = shapes::growing(shape, size);
                let mut imported = crate::bir::engine::testing::import(&a, root);
                let mut e = Engine::new(&mut imported.arena);
                e.run(&FLATTEN, imported.root);
                assert!(e.stats.rules.contains_key("extracted-group"), "{shape:?}");
                e.steps()
            };
            let (one, ten) = (steps(1_000), steps(10_000));
            eprintln!("{shape:?}: {one} {ten}");
            assert!(ten <= 11 * one, "{shape:?}: {one} {ten}");
        }
    }

    #[test]
    fn summary_miss_is_not_entered() {
        let mut a = LamArena::new();
        let call = crate::bir::engine::testing::call(&mut a, "f", 1);
        let mut imported = import_lambda(&a, call).unwrap();
        let mut e = Engine::new(&mut imported.arena);
        assert_eq!(e.run(&FLATTEN, imported.root), Changed::No);
        assert_eq!(e.stats.entered, 0);
        assert_eq!(e.stats.pruned, 1);
    }

    #[test]
    fn ordinary_let_refinement() {
        for kind in [
            LetKind::Strict,
            LetKind::Alias,
            LetKind::StrictOpt,
            LetKind::Variable,
        ] {
            let mut a = LamArena::new();
            let x = id("x", 1);
            let value = a.const_(C::int(3));
            let body = a.var(x);
            let root = a.let_(kind, x, value, body);
            compare(a, root);
        }
    }

    #[test]
    fn nested_let_sequence_and_recursive_value() {
        for shape in 0..3 {
            let mut a = LamArena::new();
            let x = id("x", 1);
            let y = id("y", 2);
            let one = a.const_(C::int(1));
            let two = a.const_(C::int(2));
            let value = match shape {
                0 => a.let_(LetKind::Strict, y, one, two),
                1 => a.seq_raw(one, two),
                _ => a.letrec(&[(y, one)], two),
            };
            let body = a.var(x);
            let root = a.let_(LetKind::Strict, x, value, body);
            compare(a, root);
        }
    }

    #[test]
    fn fresh_identifiers_follow_body_before_value_under_a_function() {
        let mut a = LamArena::new();
        let x = id("x", 1);
        let y = id("y", 2);
        let make = |a: &mut LamArena, id_| {
            let call = crate::bir::engine::testing::call(a, "f", 10);
            let value = prim(a, Primitive::PnullToOpt, &[call]);
            let body = a.var(id_);
            a.let_(LetKind::Strict, id_, value, body)
        };
        let left = make(&mut a, x);
        let right = make(&mut a, y);
        let pair = prim(&mut a, Primitive::Paddint, &[left, right]);
        let root = a.function_(
            0,
            &[],
            pair,
            crate::lambda::FunctionAttribute::default(),
            LamLoc::NONE,
        );
        let stats = compare(a, root);
        assert_eq!(stats.renames.len(), 2);
    }
}
