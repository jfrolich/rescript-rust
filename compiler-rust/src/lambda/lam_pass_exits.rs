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
type SubstTbl = HashMap<i32, (IdentSpan, Lam)>;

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
/// body. A copy without exits beside one with exits keeps a dead handler.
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
        Some(handler) => subst.insert(label, handler),
        None => subst.remove(&label),
    };
    let body = subst_helper(a, subst, counts, id_gen, body);
    match outer {
        Some(outer) => subst.insert(label, outer),
        None => subst.remove(&label),
    };
    body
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
                let handler = subst_helper(a, subst, counts, id_gen, handler);
                return catch_body(a, subst, counts, id_gen, i, Some((p.params, handler)), body);
            }
            let handler2 = subst_helper(a, subst, counts, id_gen, handler);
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
            if a.list_len(args) == 0 {
                return match subst.get(&label) {
                    Some((_, handler)) => *handler,
                    None => lam,
                };
            }
            let (nargs, changed) =
                a.map_list(args, &mut |a, x| subst_helper(a, subst, counts, id_gen, x));
            let Some(&(xs, handler)) = subst.get(&label) else {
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
    let mut subst = SubstTbl::new();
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
}
