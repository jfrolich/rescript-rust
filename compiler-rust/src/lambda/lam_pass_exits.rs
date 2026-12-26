//! `Lam_pass_exits.simplify_exits` and `Lam_exit_count` over the Lambda
//! arena.

use ahash::AHashMap as HashMap;

use crate::context::IdGenerator;
use crate::ident::Ident;
use crate::lambda::arena::{IdentSpan, Lam, LamArena, Node};
use crate::lambda::lam_analysis::EXIT_INLINE_SIZE;
use crate::lambda::lam_analysis::size_upto;
use crate::lambda::lam_compat::LetKind;
use crate::lambda::lam_subst::{Subst, subst_lambda};

/// `Lam_exit_count.collection`: occurrence count per exit label
/// (lam_exit_count.ml:25).
pub type Collection = HashMap<i32, u32>;

/// `Lam_exit_count.count_exit` (lam_exit_count.ml:28).
pub fn count_exit(exits: &Collection, i: i32) -> u32 {
    *exits.get(&i).unwrap_or(&0)
}

struct CountResult {
    exits: Collection,
    has_static_catch: bool,
}

/// `Lam_exit_count.count_helper` (lam_exit_count.ml:51-110).
pub fn count_helper(a: &LamArena, lam: Lam) -> Collection {
    let mut result = CountResult {
        exits: HashMap::new(),
        has_static_catch: false,
    };
    count(a, &mut result, lam);
    result.exits
}

fn count(a: &LamArena, r: &mut CountResult, lam: Lam) {
    match a.node(lam) {
        // lam_exit_count.ml:55-57
        Node::StaticRaise { label, args } => {
            *r.exits.entry(label).or_insert(0) += 1;
            for x in a.list(args) {
                count(a, r, *x);
            }
        }
        // lam_exit_count.ml:58-60
        Node::StaticCatch {
            body,
            handler,
            info,
        } => {
            r.has_static_catch = true;
            count(a, r, body);
            if count_exit(&r.exits, a.catch_payload(info).label) > 0 {
                count(a, r, handler);
            }
        }
        // lam_exit_count.ml:70-72: body before value.
        Node::Let { value, body, .. } => {
            count(a, r, body);
            count(a, r, value);
        }
        // lam_exit_count.ml:77-81, 100-107: the default first, twice when
        // neither table is full.
        Node::Switch {
            scrut,
            actions,
            info,
        } => {
            let acts = a.switch_actions(info, actions);
            if let Some(fail) = acts.fail {
                let p = a.switch_payload(info);
                count(a, r, fail);
                if !p.consts_full && !p.blocks_full {
                    count(a, r, fail);
                }
            }
            count(a, r, scrut);
            for x in acts.consts.iter().chain(acts.blocks) {
                count(a, r, *x);
            }
        }
        _ => a.iter_children(lam, |x| count(a, r, x)),
    }
}

/// `Lam_pass_exits.no_bounded_variables` (lam_pass_exits.ml:32-58).
pub fn no_bounded_variables(a: &LamArena, lam: Lam) -> bool {
    let all = |xs: &[Lam]| xs.iter().all(|x| no_bounded_variables(a, *x));
    match a.node(lam) {
        Node::Var(_) | Node::Const(_) | Node::GlobalModule(_) | Node::Break | Node::Continue => {
            true
        }
        Node::Assign { value, .. } => no_bounded_variables(a, value),
        Node::Apply { func, args, .. } => no_bounded_variables(a, func) && all(a.list(args)),
        Node::Prim { args, .. } | Node::StaticRaise { args, .. } => all(a.list(args)),
        Node::Switch { scrut, actions, .. } | Node::StringSwitch { scrut, actions, .. } => {
            no_bounded_variables(a, scrut) && all(a.list(actions))
        }
        Node::If { cond, then_, else_ } => {
            no_bounded_variables(a, cond)
                && no_bounded_variables(a, then_)
                && no_bounded_variables(a, else_)
        }
        Node::Sequence(x, y) | Node::While(x, y) => {
            no_bounded_variables(a, x) && no_bounded_variables(a, y)
        }
        Node::StaticCatch {
            body,
            handler,
            info,
        } => {
            a.catch_payload(info).params.is_empty()
                && no_bounded_variables(a, body)
                && no_bounded_variables(a, handler)
        }
        Node::Function { body, info } => a.params(info).is_empty() && no_bounded_variables(a, body),
        Node::For { .. }
        | Node::ForOf { .. }
        | Node::ForAwaitOf { .. }
        | Node::TryWith { .. }
        | Node::TryFinally { .. }
        | Node::Let { .. } => false,
        Node::LetRec { values, body, .. } => {
            a.list_len(values) == 0 && no_bounded_variables(a, body)
        }
    }
}

/// `subst_tbl = (Ident.t list * lam_subst) Hash_int.t` (lam_pass_exits.ml:86):
/// the handlers to inline of the catches around the term being simplified.
/// [`catch_body`] keeps it to those.
#[derive(Default)]
struct SubstTbl {
    handlers: HashMap<i32, (IdentSpan, Lam)>,
    #[cfg(debug_assertions)]
    around: Around,
}

/// What stands around the term being simplified, for the checks of debug
/// builds: that no exit in an inlined handler is captured, and that an exit is
/// dropped in dead code only.
#[cfg(debug_assertions)]
#[derive(Default)]
struct Around {
    /// The catches around the term as labels, outermost first, with the term in
    /// their bodies.
    labels: Vec<i32>,
    /// The catches with the term in their handlers.
    handlers: Vec<Lam>,
    times: HashMap<i32, u32>,
    /// How many labels stand in `labels` again: 0 without a copy in a copy.
    repeated: usize,
}

#[cfg(debug_assertions)]
impl Around {
    fn enter(&mut self, label: i32) {
        self.labels.push(label);
        let times = self.times.entry(label).or_insert(0);
        *times += 1;
        self.repeated += usize::from(*times > 1);
    }

    fn leave(&mut self) {
        let label = self.labels.pop().expect("a catch that was entered");
        let times = self.times.get_mut(&label).expect("its label");
        self.repeated -= usize::from(*times > 1);
        *times -= 1;
    }

    /// No catch between an exit of `label` and its own catch has the label of
    /// an exit in `handler`, which would then stop there. Only a label that is
    /// repeated can do that.
    fn check(&self, a: &LamArena, label: i32, handler: Lam) {
        if self.repeated == 0 {
            return;
        }
        let own = self.labels.iter().rposition(|&l| l == label).expect("the catch of an exit");
        for &between in &self.labels[own + 1..] {
            assert!(
                !live_exits(a, handler).contains(&between),
                "an exit of {label} is captured by a catch of {between}"
            );
        }
    }

    /// An exit of `label` without a catch is in the handler of a catch whose
    /// own body has no live exit to it.
    fn check_dead(&self, a: &LamArena, label: i32) {
        let is_dead = |&catch: &Lam| match a.node(catch) {
            Node::StaticCatch { body, info, .. } => !live_exits(a, body).contains(&a.catch_payload(info).label),
            _ => unreachable!("a catch"),
        };
        assert!(self.handlers.iter().any(is_dead), "a live exit of {label} has lost its catch");
    }
}

/// The labels to which `lam` has a live exit that leaves it: one that is not in
/// the handler of a catch without live exits. One step per node, for each copy
/// apart, where `count` has one total for all.
#[cfg(debug_assertions)]
fn live_exits(a: &LamArena, lam: Lam) -> std::collections::BTreeSet<i32> {
    if let Node::StaticCatch { body, handler, info } = a.node(lam) {
        let mut labels = live_exits(a, body);
        if labels.remove(&a.catch_payload(info).label) {
            labels.append(&mut live_exits(a, handler));
        }
        return labels;
    }
    let mut labels = std::collections::BTreeSet::new();
    if let Node::StaticRaise { label, .. } = a.node(lam) {
        labels.insert(label);
    }
    a.iter_children(lam, |x| labels.append(&mut live_exits(a, x)));
    labels
}

/// Simplifies the body of a catch of `label`: its exits take `handler`, or
/// stay when it is `None`.
///
/// Inlining a function copies a catch with its label, so several catches of
/// one unit can have the same label. OCaml never removes an entry
/// (lam_pass_exits.ml:161-180), and an exit can take the handler of another
/// copy, with variables that are not in scope. Here the entry holds for the
/// body alone. Two table operations per catch, beside the walk of the body.
///
/// `counts` stays one number per label for all copies, as in OCaml, so that a
/// program without mixed copies keeps its text: a total is at least the count
/// of one copy, so it can keep a catch that one copy would lose, never the
/// reverse. At 0 no copy has an exit that is reached, and each catch is its
/// body. A copy without exits beside one with exits keeps a dead handler; an
/// exit in it can be one that was not counted (`subst_helper`).
///
/// An exit in an inlined handler is not captured by a catch at its new place:
/// every exit is in tail position of its own catch, so between the two stand
/// only catches of the same copy of the function, whose labels differ. An
/// inlined body is closed in its labels, no exit leaves a function, and a value
/// moved out of a `let` takes its catches along. Debug builds check it.
fn catch_body(
    a: &mut LamArena,
    subst: &mut SubstTbl,
    counts: &Collection,
    id_gen: &IdGenerator,
    label: i32,
    handler: Option<(IdentSpan, Lam)>,
    body: Lam,
) -> Lam {
    let outer = match handler {
        Some(handler) => subst.handlers.insert(label, handler),
        None => subst.handlers.remove(&label),
    };
    #[cfg(debug_assertions)]
    subst.around.enter(label);
    let body = subst_helper(a, subst, counts, id_gen, body);
    #[cfg(debug_assertions)]
    subst.around.leave();
    match outer {
        Some(outer) => subst.handlers.insert(label, outer),
        None => subst.handlers.remove(&label),
    };
    body
}

/// Simplifies `handler`, that of `catch`, which is outside the body of it.
fn catch_handler(
    a: &mut LamArena,
    subst: &mut SubstTbl,
    counts: &Collection,
    id_gen: &IdGenerator,
    #[cfg_attr(not(debug_assertions), allow(unused_variables))] catch: Lam,
    handler: Lam,
) -> Lam {
    #[cfg(debug_assertions)]
    subst.around.handlers.push(catch);
    let handler = subst_helper(a, subst, counts, id_gen, handler);
    #[cfg(debug_assertions)]
    subst.around.handlers.pop();
    handler
}

/// `Lam_pass_exits.subst_helper` (lam_pass_exits.ml:153-205).
fn subst_helper(
    a: &mut LamArena,
    subst: &mut SubstTbl,
    counts: &Collection,
    id_gen: &IdGenerator,
    lam: Lam,
) -> Lam {
    match a.node(lam) {
        // lam_pass_exits.ml:157-183
        Node::StaticCatch {
            body,
            handler,
            info,
        } => {
            let p = a.catch_payload(info);
            let i = p.label;
            let i_occur = count_exit(counts, i);
            if i_occur == 0 {
                return subst_helper(a, subst, counts, id_gen, body);
            }
            if matches!(a.node(handler), Node::Var(_) | Node::Const(_)) || (i_occur == 1 && i >= 0)
            {
                let handler = catch_handler(a, subst, counts, id_gen, lam, handler);
                return catch_body(a, subst, counts, id_gen, i, Some((p.params, handler)), body);
            }
            let handler2 = catch_handler(a, subst, counts, id_gen, lam, handler);
            // ok_to_inline (lam_pass_exits.ml:173-179)
            let ok_to_inline = i >= 0 && no_bounded_variables(a, handler2) && {
                let lam_size = size_upto(a, EXIT_INLINE_SIZE, handler2);
                (i_occur <= 2 && lam_size < EXIT_INLINE_SIZE) || lam_size < 5
            };
            if ok_to_inline {
                catch_body(a, subst, counts, id_gen, i, Some((p.params, handler2)), body)
            } else {
                let body2 = catch_body(a, subst, counts, id_gen, i, None, body);
                if body2 == body && handler2 == handler {
                    lam
                } else {
                    a.static_catch_with(body2, info, handler2)
                }
            }
        }
        // lam_pass_exits.ml:184-203
        Node::StaticRaise { label, args } => {
            // Its catch is removed, so the exit is never reached. It stands in
            // the handler of a copy that has no exit to it, which `count` did
            // not enter, and which is kept for the exits of another copy.
            // OCaml leaves the exit and stops ("Not_found",
            // lam_compile_context.ml:133).
            if count_exit(counts, label) == 0 {
                #[cfg(debug_assertions)]
                subst.around.check_dead(a, label);
                return a.unit();
            }
            #[cfg(debug_assertions)]
            if let Some(&(_, handler)) = subst.handlers.get(&label) {
                subst.around.check(a, label, handler);
            }
            if a.list_len(args) == 0 {
                return match subst.handlers.get(&label) {
                    Some((_, handler)) => *handler,
                    None => lam,
                };
            }
            let (nargs, changed) =
                a.map_list(args, &mut |a, x| subst_helper(a, subst, counts, id_gen, x));
            let Some(&(xs, handler)) = subst.handlers.get(&label) else {
                return if changed {
                    a.static_raise_with(label, nargs)
                } else {
                    lam
                };
            };
            // Rename xs to fresh ys (lam_pass_exits.ml:193-197).
            let xs: smallvec::SmallVec<[Ident; 4]> = a.idents(xs).iter().copied().collect();
            let ys: smallvec::SmallVec<[Ident; 4]> = xs.iter().map(|x| x.rename(id_gen)).collect();
            let mut env: Subst = HashMap::new();
            for (x, y) in xs.iter().zip(&ys) {
                let v = a.var(*y);
                env.insert(*x, v);
            }
            let mut result = subst_lambda(a, &env, handler);
            let ls = a.list_vec(nargs);
            // fold_right2 ys ls' body (fun y l r -> Lambda.let_ Strict y l r)
            for (y, l) in ys.into_iter().zip(ls).rev() {
                result = a.let_(LetKind::Strict, y, l, result);
            }
            result
        }
        // lam_pass_exits.ml:204
        _ => a.shallow_map(lam, &mut |a, x| subst_helper(a, subst, counts, id_gen, x)),
    }
}

/// `Lam_pass_exits.simplify_exits` (lam_pass_exits.ml:241-243). Without a
/// static catch, `subst_helper` cannot record a substitution and rebuilds
/// nothing, so the input is the result.
pub fn simplify_exits(a: &mut LamArena, lam: Lam, id_gen: &IdGenerator) -> Lam {
    let mut result = CountResult {
        exits: HashMap::new(),
        has_static_catch: false,
    };
    count(a, &mut result, lam);
    if !result.has_static_catch {
        return lam;
    }
    let mut subst = SubstTbl::default();
    subst_helper(a, &mut subst, &result.exits, id_gen, lam)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lambda::lam_constant::Constant;

    /// Runs the pass and returns the dump of the result.
    fn simplified(a: &mut LamArena, root: Lam) -> String {
        let ids = IdGenerator::new();
        ids.set_current_stamp(a.ident_stamp_bound());
        let root = simplify_exits(a, root, &ids);
        let mut text = Vec::new();
        crate::lambda::sexp_lambda::print_lambda(&a.export(root), &mut text).unwrap();
        String::from_utf8(text).unwrap()
    }

    /// A handler too large to inline at three exits.
    fn large(a: &mut LamArena, name: &str) -> Lam {
        let f = a.var(Ident::create_local(name));
        let mut call = a.unit();
        for _ in 0..2 * EXIT_INLINE_SIZE {
            call = a.apply(f, &[call], crate::lambda::ApInfo { loc: crate::lambda::LamLoc::NONE });
        }
        call
    }

    /// Two copies of a catch side by side: a small handler, and a large one
    /// that stays. The exit of the second copy keeps its own handler, in
    /// either order (OCaml gives it the small one).
    #[test]
    fn an_exit_does_not_take_the_handler_of_a_copy_beside_it() {
        for small_first in [true, false] {
            let mut a = LamArena::new();
            let raise = a.static_raise(1, &[]);
            let twice = a.seq_raw(raise, raise);
            let small = a.const_(Constant::int(4711));
            let small = a.static_catch(raise, 1, &[], small);
            let handler = large(&mut a, "big");
            let big = a.static_catch(twice, 1, &[], handler);
            let root = if small_first { a.seq_raw(small, big) } else { a.seq_raw(big, small) };
            let text = simplified(&mut a, root);
            assert_eq!(text.matches("4711").count(), 1, "{text}");
            assert_eq!(text.matches("Lstaticcatch").count(), 1, "{text}");
        }
    }

    /// The same, one copy in the body of the other: the exit after the inner
    /// copy belongs to the outer one again.
    #[test]
    fn an_exit_after_a_nested_copy_takes_the_outer_handler() {
        let mut a = LamArena::new();
        let raise = a.static_raise(1, &[]);
        let inner = a.const_(Constant::int(4711));
        let inner = a.static_catch(raise, 1, &[], inner);
        let body = a.seq_raw(inner, raise);
        let outer = a.const_(Constant::int(4712));
        let root = a.static_catch(body, 1, &[], outer);
        let text = simplified(&mut a, root);
        assert_eq!((text.matches("4711").count(), text.matches("4712").count()), (1, 1), "{text}");
    }

    /// The copy that is counted first has no exit to its large handler, so the
    /// exit in that handler is not counted and its catch goes; another copy
    /// keeps the handler. OCaml stops on the exit that stays behind.
    #[test]
    fn an_exit_in_a_dead_handler_goes_with_its_catch() {
        let mut a = LamArena::new();
        let (large, exit, other) = (large(&mut a, "big"), a.static_raise(1, &[]), a.static_raise(2, &[]));
        let twice = a.seq_raw(exit, exit);
        let value = a.static_catch(twice, 1, &[], large);
        let dead = a.seq_raw(large, other);
        let three = a.const_(Constant::int(3));
        let body = a.static_catch(three, 1, &[], dead);
        let body = a.static_catch(body, 2, &[], large);
        let root = a.let_(LetKind::Strict, Ident::create_local("u"), value, body);
        let text = simplified(&mut a, root);
        assert_eq!(text.matches("Lstaticcatch").count(), 2, "{text}");
        assert_eq!(text.matches("Lstaticraise").count(), 2, "{text}");
    }

    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "an exit of 1 is captured by a catch of 2")]
    fn a_captured_exit_is_found() {
        // `catch (catch (catch (exit 1) with (2) 4) with (1) (exit 2)) with (2) <large>`,
        // which no copy of a function gives: 2 stands inside 1.
        let mut a = LamArena::new();
        let (exit, out) = (a.static_raise(1, &[]), a.static_raise(2, &[]));
        let large = large(&mut a, "big");
        let (test, more) = (a.var(Ident::create_local("t")), a.seq_raw(out, out));
        let body = a.if_(test, exit, more);
        let body = a.static_catch(body, 2, &[], large);
        let body = a.static_catch(body, 1, &[], out);
        let root = a.static_catch(body, 2, &[], large);
        simplified(&mut a, root);
    }

    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "a live exit of 2 has lost its catch")]
    fn a_live_exit_without_a_catch_is_found() {
        // `catch (seq (exit 1) (exit 1)) with (1) (seq <large> (exit 2))`, as if
        // the exit to 2 had not been counted.
        let mut a = LamArena::new();
        let (large, exit, out) = (large(&mut a, "big"), a.static_raise(1, &[]), a.static_raise(2, &[]));
        let (twice, handler) = (a.seq_raw(exit, exit), a.seq_raw(large, out));
        let root = a.static_catch(twice, 1, &[], handler);
        let counts = Collection::from_iter([(1, 2)]);
        subst_helper(&mut a, &mut SubstTbl::default(), &counts, &IdGenerator::new(), root);
    }
}
