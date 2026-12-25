//! `Lam_pass_deep_flatten.deep_flatten` over the Lambda arena.
//!
//! Flattens nested `let` chains and pulls the fields of named immutable
//! blocks out into single bindings.

use ahash::AHashMap as HashMap;

use crate::context::IdGenerator;
use crate::ident::Ident;
use crate::lambda::LamLoc;
use crate::lambda::arena::{IdentId, Lam, LamArena, LamList, Node};
use crate::lambda::lam_compat::{FieldDbgInfo, LetKind};
use crate::lambda::lam_constant::Constant;
use crate::lambda::lam_hit::hit_variable;
use crate::lambda::lam_primitive::{Mutable, Primitive};
use crate::lambda::lam_tag_info::{FieldAt, TagInfo};
use crate::lambda::rec_groups::{Finished, RecGroups};
use crate::lambda::lam_util::{refine_let, refine_let_original};

/// What the pass carries along.
struct Pass<'a> {
    id_gen: &'a IdGenerator,
    groups: RecGroups<Ident, Lam>,
    finished: Finished<Lam>,
}

impl<'a> Pass<'a> {
    /// Allocates nothing. O(1).
    fn new(id_gen: &'a IdGenerator) -> Self {
        Self { id_gen, groups: RecGroups::new(), finished: Finished::new() }
    }
}

enum Group {
    Single(LetKind, Ident, Lam),
    Recursive(IdentId, LamList),
    Nop(Lam),
}

/// `Lam_pass_deep_flatten.deep_flatten`
/// (compiler/core/lam_pass_deep_flatten.ml:96-266), with the caller's
/// `Ident.currentstamp`.
pub fn deep_flatten(a: &mut LamArena, lam: Lam, id_gen: &IdGenerator) -> Lam {
    aux(a, lam, &mut Pass::new(id_gen))
}

/// lam_pass_deep_flatten.ml:108: fold the groups back through
/// `Lam_util.refine_let`, last group innermost.
fn lambda_of_groups(a: &mut LamArena, groups: Vec<Group>, result: Lam) -> Lam {
    groups
        .into_iter()
        .rev()
        .fold(result, |acc, group| match group {
            Group::Single(kind, id, lam) => refine_let(a, kind, id, lam, acc),
            Group::Recursive(ids, values) => a.letrec_with(ids, values, acc),
            Group::Nop(lam) => a.seq(lam, acc),
        })
}

/// `Lam_group.nop_cons` (lam_group.ml:36-39): a term whose value nobody reads,
/// kept only for its effects. One read of its node.
fn nop_cons(a: &LamArena, acc: &mut Vec<Group>, lam: Lam) {
    if !matches!(
        a.node(lam),
        Node::Var(_) | Node::Const(_) | Node::Function { .. }
    ) {
        acc.push(Group::Nop(lam));
    }
}

/// What [`eliminate_tuple`] found: which variable each field of a block has.
struct Projected {
    /// By element of the block, with the position the read names.
    elements: HashMap<usize, (i32, Ident)>,
    /// The fields a sparse record does not write, ascending by position, with
    /// what the read says of the field.
    unwritten: Vec<(i32, FieldDbgInfo, Ident)>,
    /// The earlier variables of the fields that are read again, each with the
    /// last one, which the field is bound to.
    earlier: Vec<(Ident, Ident)>,
    /// The term after the projections.
    rest: Lam,
}

/// `let projected = Pfield(i, tuple)` chains at the head of `lam`, if `id`,
/// bound to a block of `len` elements with the tag `tag`, occurs nowhere after
/// them (lam_pass_deep_flatten.ml:31-34). `None` too for a read of no field, and
/// for reads through different types that name one element from two positions,
/// or two unwritten fields at one position: each has one variable here.
///
/// A field that is read twice is bound to the last variable, and the earlier
/// ones are aliases of it. OCaml drops their declarations and stops when one is
/// used (lam_pass_deep_flatten.ml:35, lam_dce.ml:33); an alias that is not used
/// leaves nothing in the output.
///
/// Cost: that of [`TagInfo::field_at`] per projection, a sort of the unwritten
/// fields that are read, and one walk of the term after the projections.
fn eliminate_tuple(a: &LamArena, id: &Ident, tag: &TagInfo, len: usize, mut lam: Lam) -> Option<Projected> {
    let (mut elements, mut unwritten) = (HashMap::new(), Vec::new());
    let mut again = Vec::new();
    loop {
        if let Node::Let {
            kind: LetKind::Alias,
            id: projected,
            value,
            body,
        } = a.node(lam)
            && let Some((Primitive::Pfield(index, info), [tuple], _)) = a.as_prim(value)
            && a.as_var(*tuple).is_some_and(|t| t.same(id))
        {
            let projected = a.ident(projected);
            match tag.field_at(*index, info.name(), len) {
                FieldAt::Written(element) => {
                    if let Some((before, first)) = elements.insert(element, (*index, projected)) {
                        if before != *index {
                            return None;
                        }
                        again.push((first, element));
                    }
                }
                FieldAt::NotWritten => unwritten.push((*index, *info, projected)),
                FieldAt::Missing => return None,
            }
            lam = body;
            continue;
        }
        break;
    }
    // The last projection of a position is the one that counts.
    unwritten.reverse();
    unwritten.sort_by_key(|(at, ..)| *at);
    if unwritten.windows(2).any(|pair| pair[0].0 == pair[1].0 && pair[0].1.name() != pair[1].1.name()) {
        return None;
    }
    let mut earlier: Vec<_> = again.into_iter().map(|(first, element)| (first, elements[&element].1)).collect();
    unwritten.dedup_by(|(at, _, first), (kept, _, last)| {
        if at == kept {
            earlier.push((*first, *last));
        }
        at == kept
    });
    (!hit_variable(a, id, lam)).then_some(Projected { elements, unwritten, earlier, rest: lam })
}

/// `let x = <immutable block or variable> in ... in apply f args`: the
/// residue of beta-reducing an immediately applied function.
fn rhs_is_beta_residue(a: &LamArena, lam: Lam) -> bool {
    match a.node(lam) {
        Node::Let {
            kind: LetKind::Alias | LetKind::Strict | LetKind::StrictOpt,
            value,
            body,
            ..
        } if matches!(
            a.as_prim(value),
            Some((Primitive::Pmakeblock(_, Mutable::Immutable), _, _))
        ) || matches!(a.node(value), Node::Var(_)) =>
        {
            rhs_is_beta_residue(a, body)
        }
        Node::Apply { .. } => true,
        _ => false,
    }
}

/// lam_pass_deep_flatten.ml `regroups_binding`: whether `flatten`
/// restructures this binding.
fn regroups_binding(a: &LamArena, kind: LetKind, id: &Ident, arg: Lam) -> bool {
    if rhs_is_beta_residue(a, arg) {
        return false;
    }
    match a.node(arg) {
        Node::Let { .. } | Node::Sequence(..) | Node::LetRec { .. } => true,
        Node::Prim { .. } => match a.as_prim(arg).expect("checked primitive") {
            (Primitive::PnullToOpt | Primitive::PnullUndefinedToOpt, args, _) => {
                !matches!(args, [x] if matches!(a.node(*x), Node::Var(_)))
            }
            (Primitive::Pmakeblock(_, Mutable::Immutable), _, _) => {
                matches!(id.name(), "match" | "include" | "param")
                    && matches!(kind, LetKind::Alias | LetKind::Strict | LetKind::StrictOpt)
            }
            _ => false,
        },
        _ => false,
    }
}

fn flatten(a: &mut LamArena, acc: &mut Vec<Group>, mut lam: Lam, pass: &mut Pass<'_>) -> Lam {
    loop {
        match a.node(lam) {
            Node::Let {
                kind,
                id,
                value,
                body,
            } if rhs_is_beta_residue(a, value) => {
                // Keep beta-reduction residue local so `Lam_pass_lets_dce`
                // can substitute its single-use arguments back into the call.
                let value = aux(a, value, pass);
                acc.push(Group::Single(kind, a.ident(id), value));
                lam = body;
            }
            Node::Let {
                kind,
                id: id_ref,
                value,
                body,
            } => {
                let id = a.ident(id_ref);
                if let Node::Prim { args, info } = a.node(value)
                    && matches!(
                        a.prim_payload(info).primitive,
                        Primitive::PnullToOpt | Primitive::PnullUndefinedToOpt
                    )
                    && let [arg] = a.list(args)
                {
                    let arg = *arg;
                    if matches!(a.node(arg), Node::Var(_)) {
                        let res = aux(a, value, pass);
                        acc.push(Group::Single(kind, id, res));
                        lam = body;
                        continue;
                    }
                    // lam_pass_deep_flatten.ml:126-141 uses `Ident.rename id`
                    // from the shared stamp source.
                    let new_id = id.rename(pass.id_gen);
                    let primitive = a.prim_payload(info).primitive.clone();
                    let v = a.var(new_id);
                    let wrapped = a.prim(primitive, &[v], LamLoc::NONE);
                    let inner = a.let_(LetKind::Alias, id, wrapped, body);
                    lam = a.let_(kind, new_id, arg, inner);
                    continue;
                }
                let res = flatten(a, acc, value, pass);
                let named_module_block = matches!(id.name(), "match" | "include" | "param")
                    && matches!(kind, LetKind::Alias | LetKind::Strict | LetKind::StrictOpt)
                    && matches!(
                        a.as_prim(res),
                        Some((Primitive::Pmakeblock(_, Mutable::Immutable), _, _))
                    );
                if named_module_block
                    && let Some((Primitive::Pmakeblock(tag, _), args, _)) = a.as_prim(res)
                    && let Some(Projected { elements, unwritten, earlier, rest }) = eliminate_tuple(a, &id, tag, args.len(), body)
                {
                    // The fields in the order of the type, as in OCaml's block:
                    // `None` stands where a sparse record writes nothing.
                    let fields: Vec<_> = args.iter().enumerate().map(|(at, arg)| (tag.position_of(at), *arg)).collect();
                    let mut unwritten = unwritten.into_iter().peekable();
                    for (element, (position, arg)) in fields.into_iter().enumerate() {
                        while let Some((.., projected)) = unwritten.next_if(|(at, ..)| *at < position) {
                            acc.push(Group::Single(kind, projected, a.const_(Constant::none())));
                        }
                        match elements.get(&element) {
                            Some((_, projected)) => {
                                acc.push(Group::Single(kind, *projected, arg));
                            }
                            None => nop_cons(a, acc, arg),
                        }
                    }
                    for (.., projected) in unwritten {
                        acc.push(Group::Single(kind, projected, a.const_(Constant::none())));
                    }
                    for (first, last) in earlier {
                        let last = a.var(last);
                        acc.push(Group::Single(LetKind::Alias, first, last));
                    }
                    lam = rest;
                    continue;
                }
                acc.push(Group::Single(kind, id, res));
                lam = body;
            }
            Node::LetRec { ids, values, body } => {
                let (values, _) = a.map_list(values, &mut |a, x| aux(a, x, pass));
                acc.push(Group::Recursive(ids, values));
                lam = body;
            }
            Node::Sequence(first, second) => {
                let res = flatten(a, acc, first, pass);
                nop_cons(a, acc, res);
                lam = second;
            }
            _ => return aux(a, lam, pass),
        }
    }
}

/// The variable that `lam` reads or assigns (`Lam_hit.hit_variables`), with
/// the children of `lam` pushed. One step per child.
fn read(a: &LamArena, lam: Lam, work: &mut Vec<Lam>) -> Option<Ident> {
    a.iter_children(lam, |child| work.push(child));
    match a.node(lam) {
        Node::Var(id) | Node::Assign { id, .. } => Some(a.ident(id)),
        _ => None,
    }
}

/// The `leading` members of a group as strict lets in front of the others
/// (lam_pass_deep_flatten.ml:249-262). Without others an empty group is left,
/// as in OCaml: it keeps `refine_let` from folding the last binding into the
/// body in a later pass, which shows in the JavaScript.
/// Cost: one step per member, and that of `refine_let` for each let.
fn extract(a: &mut LamArena, ids: IdentId, values: LamList, leading: usize, body: Lam) -> Lam {
    let members: Vec<(Ident, Lam)> = a
        .ident_run(ids, a.list_len(values))
        .iter()
        .copied()
        .zip(a.list(values).iter().copied())
        .collect();
    let (leading, recursive) = members.split_at(leading);
    let result = a.letrec(recursive, body);
    let groups = leading
        .iter()
        .map(|&(id, value)| Group::Single(LetKind::Strict, id, value))
        .collect();
    lambda_of_groups(a, groups, result)
}

/// lam_pass_deep_flatten.ml `aux`: `let`/`let rec` are regrouped, every other
/// node goes through `shallow_map_sharing`.
fn aux(a: &mut LamArena, lam: Lam, pass: &mut Pass<'_>) -> Lam {
    match a.node(lam) {
        // `Lam_util.refine_let ~original:lam ~kind:str id (aux arg) (aux body)`;
        // OCaml evaluates the arguments right to left.
        Node::Let {
            kind,
            id,
            value,
            body,
        } if !regroups_binding(a, kind, &a.ident(id), value) => {
            let body = aux(a, body, pass);
            let value = aux(a, value, pass);
            let id = a.ident(id);
            refine_let_original(a, lam, kind, id, value, body)
        }
        Node::Let { .. } => {
            let mut groups = Vec::new();
            let result = flatten(a, &mut groups, lam, pass);
            lambda_of_groups(a, groups, result)
        }
        Node::LetRec { ids, values, body } => {
            let members = a.list_len(values);
            pass.groups.open(a.ident_run(ids, members).iter().copied());
            let (nvalues, changed) = a.map_list(values, &mut |a, x| aux(a, x, pass));
            let (leading, outer) = pass.groups.close(
                a.ident_run(ids, members).iter().copied(),
                a.list(nvalues),
                &mut pass.finished,
                |lam, work| read(a, lam, work),
            );
            let nbody = aux(a, body, pass);
            let outer = pass.groups.finish(outer, nbody, &mut pass.finished, |lam, work| {
                read(a, lam, work)
            });
            let result = if leading > 0 {
                extract(a, ids, nvalues, leading, nbody)
            } else if !changed && nbody == body {
                lam
            } else {
                a.letrec_with(ids, nvalues, nbody)
            };
            if let Some(outer) = outer {
                pass.finished.insert(result, outer);
            }
            result
        }
        _ => a.shallow_map(lam, &mut |a, x| aux(a, x, pass)),
    }
}

/// Groups for the tests of this pass and of `bir::l::flatten`.
#[cfg(test)]
pub(crate) mod shapes {
    use super::*;
    use crate::lambda::lam_constant::Constant;
    use crate::lambda::{ApInfo, FunctionAttribute};

    /// What a value of a group may mention: nothing, itself, a sibling, the
    /// member of the enclosing group, or that member as the head of a
    /// sequence, which the pass drops in a `let`.
    const MENTIONS: usize = 6;
    pub(crate) const COUNT: usize = MENTIONS * MENTIONS * MENTIONS * 2;

    fn id(name: &str, stamp: i32) -> Ident {
        Ident::new(name, stamp, crate::ident::IdentFlags::NONE)
    }

    fn call(a: &mut LamArena, function: Ident) -> Lam {
        let function = a.var(function);
        let info = ApInfo { loc: LamLoc::NONE };
        a.apply_raw(function, &[], info)
    }

    fn function(a: &mut LamArena, body: Lam) -> Lam {
        a.function_(0, &[], body, FunctionAttribute::default(), LamLoc::NONE)
    }

    fn value(a: &mut LamArena, kind: usize, own: Ident, sibling: Ident, outer: Ident) -> Lam {
        let body = match kind {
            0 => return a.const_(Constant::int(7)),
            1 => call(a, id("free", 90)),
            2 => call(a, own),
            3 => call(a, sibling),
            4 => call(a, outer),
            _ => {
                let (head, end) = (a.var(outer), a.const_(Constant::int(1)));
                let rest = a.seq_raw(head, end);
                let (first, used) = (call(a, id("free", 90)), id("used", own.stamp() + 40));
                let last = a.var(used);
                let last = a.seq_raw(rest, last);
                a.let_(LetKind::Strict, used, first, last)
            }
        };
        function(a, body)
    }

    /// `let rec outer = () => { let rec one = .. and two = .. and three = ..;
    /// one() } and last = ..; outer()`, or the inner group alone.
    pub(crate) fn nested(shape: usize) -> (LamArena, Lam) {
        let mut a = LamArena::new();
        let digit = |place: u32| shape / MENTIONS.pow(place) % MENTIONS;
        let (outer, last) = (id("outer", 1), id("last", 2));
        let inner = [id("one", 3), id("two", 4), id("three", 5)];
        let mut bindings = Vec::new();
        for at in 0..3 {
            let value = value(&mut a, digit(at as u32), inner[at], inner[(at + 1) % 3], outer);
            bindings.push((inner[at], value));
        }
        let body = call(&mut a, inner[0]);
        let group = a.letrec(&bindings, body);
        if shape >= COUNT / 2 {
            return (a, group);
        }
        let first = function(&mut a, group);
        let second = call(&mut a, last);
        let second = function(&mut a, second);
        let body = call(&mut a, outer);
        let root = a.letrec(&[(outer, first), (last, second)], body);
        (a, root)
    }

    #[derive(Clone, Copy, Debug)]
    pub(crate) enum Growing {
        /// One group; only its last member mentions one.
        Members,
        /// Groups in the values of groups, none of which mentions a member.
        Levels,
        /// The innermost value mentions the member of every tenth level.
        LevelsMentioned,
    }
    pub(crate) const GROWING: [Growing; 3] =
        [Growing::Members, Growing::Levels, Growing::LevelsMentioned];

    pub(crate) fn growing(shape: Growing, size: usize) -> (LamArena, Lam) {
        let mut a = LamArena::new();
        let member = |at: usize| id("member", at as i32 + 1);
        if matches!(shape, Growing::Members) {
            let mut bindings = Vec::new();
            for at in 0..size {
                let callee = if at + 1 == size { member(at) } else { id("free", size as i32 + 9) };
                let body = call(&mut a, callee);
                bindings.push((member(at), function(&mut a, body)));
            }
            let body = call(&mut a, member(0));
            let root = a.letrec(&bindings, body);
            return (a, root);
        }
        let mut inner = call(&mut a, id("free", size as i32 + 9));
        if matches!(shape, Growing::LevelsMentioned) {
            for at in (0..size).step_by(10) {
                let mention = call(&mut a, member(at));
                inner = a.seq_raw(mention, inner);
            }
        }
        for at in 0..size {
            let value = function(&mut a, inner);
            let body = a.var(member(at));
            inner = a.letrec(&[(member(at), value)], body);
        }
        (a, inner)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Runs `f` with room for the native recursion of this pass.
    fn deep<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
        std::thread::Builder::new().stack_size(1 << 30).spawn(f).unwrap().join().unwrap()
    }

    #[test]
    fn a_node_is_read_once_for_all_groups_around_it() {
        for shape in shapes::GROWING {
            let visits = |size: usize| {
                deep(move || {
                    let (mut a, root) = shapes::growing(shape, size);
                    let id_gen = IdGenerator::with_start_stamp(1 << 20);
                    let mut pass = Pass::new(&id_gen);
                    aux(&mut a, root, &mut pass);
                    pass.groups.visits
                })
            };
            let (one, ten) = (visits(1_000), visits(10_000));
            println!("{shape:?}: {one} {ten}");
            assert!(one >= 1_000 && ten <= 11 * one, "{shape:?}: {one} {ten}");
        }
    }

    /// Of a block taken apart, a part nobody reads stays when it has effects
    /// (lam_pass_deep_flatten.ml:180-184). The new lowering's `flatten.rs`
    /// compares itself with this pass on such a block.
    #[test]
    fn an_unread_part_of_a_block_keeps_its_effects() {
        use crate::lambda::lam_compat::FieldDbgInfo;
        use crate::lambda::lam_tag_info::TagInfo;
        let mut a = LamArena::new();
        let id = |name, stamp| Ident::new(name, stamp, crate::ident::IdentFlags::NONE);
        let (tuple, projected) = (id("match", 1), id("projected", 2));
        let read = crate::bir::engine::testing::call(&mut a, "read", 10);
        let effect = crate::bir::engine::testing::call(&mut a, "effect", 11);
        let pure_part = a.var(id("pure", 12));
        let block = a.prim(
            Primitive::Pmakeblock(TagInfo::Tuple, Mutable::Immutable),
            &[read, effect, pure_part],
            LamLoc::NONE,
        );
        let whole = a.var(tuple);
        let field = a.prim(Primitive::Pfield(0, FieldDbgInfo::Tuple), &[whole], LamLoc::NONE);
        let result = a.var(projected);
        let body = a.let_(LetKind::Alias, projected, field, result);
        let root = a.let_(LetKind::Strict, tuple, block, body);
        let flat = deep_flatten(&mut a, root, &IdGenerator::with_start_stamp(100));
        let Node::Let { id, value, body, .. } = a.node(flat) else {
            panic!("{:?}", a.node(flat));
        };
        assert_eq!((a.ident(id), value), (projected, read));
        let Node::Sequence(head, rest) = a.node(body) else {
            panic!("the effect is lost: {:?}", a.node(body));
        };
        assert_eq!((head, rest), (effect, result));
    }

    /// The mention is dropped with the head of the sequence, so the member
    /// leaves the group: `extract` looks at the rewritten values.
    #[test]
    fn a_group_is_judged_by_its_rewritten_values() {
        let mut a = LamArena::new();
        let own = Ident::new("own", 1, crate::ident::IdentFlags::NONE);
        let used = Ident::new("used", 2, crate::ident::IdentFlags::NONE);
        let (head, end) = (a.var(own), a.unit());
        let rest = a.seq_raw(head, end);
        let source = a.global_module(Ident::create_persistent("M"));
        let body = a.let_(LetKind::Strict, used, source, rest);
        let value = a.function_(0, &[], body, Default::default(), LamLoc::NONE);
        let result = a.var(own);
        let pair = a.seq_raw(result, result);
        let root = a.letrec(&[(own, value)], pair);
        // An ordinary let is not regrouped: the head stays, and so does the group.
        let id_gen = IdGenerator::with_start_stamp(100);
        let kept = deep_flatten(&mut a, root, &id_gen);
        assert!(matches!(a.node(kept), Node::LetRec { .. }));
        // The value of a let is: its head is dropped.
        let outer = Ident::new("outer", 3, crate::ident::IdentFlags::NONE);
        let after = a.var(outer);
        let body = a.let_(LetKind::Strict, outer, body, after);
        let value = a.function_(0, &[], body, Default::default(), LamLoc::NONE);
        let root = a.letrec(&[(own, value)], pair);
        let left = deep_flatten(&mut a, root, &id_gen);
        assert!(matches!(a.node(left), Node::Let { .. }), "{:?}", a.node(left));
    }
}
