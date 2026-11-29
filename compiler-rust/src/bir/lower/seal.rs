//! PROBE (T6u, not to merge): the flatten rules F1 to F8 of THREE_TREES
//! 11.4, "T6 design" (e), applied by the naming replay's walk to each
//! statement it takes out of a list, before the statement is named.
//!
//! The rules are those of the legacy pass (`Flatten::statement` in
//! `lambda/js_pass_flatten_and_mark_dead.rs`), written over the
//! interface. The replay calls [`step`] with a statement in hand; what a
//! rule makes is pushed on [`Work::pending`], the work stack of the
//! replay's scratch, and offered to the rules again when the replay pops
//! it. A statement no rule applies to is final: the replay names and
//! stages it. Nothing recurses, and nothing is allocated once the work
//! stack has its capacity.
//!
//! Where a rule reads further than the statement in hand, it reads the
//! kind and the flags of the value's node and of its operands
//! ([`Js::kind`], [`Js::has`], [`Js::operand`]): O(1) each.
use super::js::{Js, Pools};
use super::js_stmt::JsStmt;
use crate::emit::row::{Kind, flag};

/// What the walk does to the statements of a list (and of the lists and
/// literals below it). One byte.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Mode {
    /// The rules are not applied: the body of a function literal that
    /// stands in the test of an `if` F3 or F5 wrote, which the pass does
    /// not enter.
    Off,
    /// The rules are applied once.
    Seal,
    /// The rules are applied, and the test of an `if` F3 or F5 writes is
    /// entered: the heads of an F6, which the pass maps a second time
    /// (`map_statement_children` of its block, js_pass_flatten.ml:88-96),
    /// and everything below them.
    Entered,
}

/// A statement the rules made, waiting to be offered to them again.
/// `group`: it is a part of a sequence or an element of a block literal
/// in a list sealed once, so what a rule makes of it stays one block
/// statement (the pass's F1, F2 and F4 splice their results one level
/// only, and the printer writes a block's statements without the empty
/// lines it puts between those of the top level).
pub(crate) struct Pending<S> {
    pub(crate) statement: S,
    pub(crate) mode: Mode,
    pub(crate) group: bool,
}

/// The seal's part of one open list of the replay: where its pending
/// statements and its staged statements start, its mode, and whether a
/// rule rewrote one of its statements (the list is then put back with
/// `JsStmt::set_body_adopting`). Kept beside the replay's frame, one per
/// frame. `group`: the frame is no list but the statements a rule made
/// of a grouped part ([`Pending::group`]), which become one block when it
/// closes. 12 bytes.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Marks {
    pub(crate) pending: u32,
    pub(crate) staged: u32,
    pub(crate) mode: Mode,
    pub(crate) changed: bool,
    pub(crate) group: bool,
}

/// What the seal did in one unit, per rule. Check mode reads it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::Serialize)]
pub(crate) struct Sealed {
    /// Statements offered to the rules: taken out of a list, or popped
    /// from the work stack. One step each.
    pub seal_offered: usize,
    pub seal_f1: usize,
    pub seal_f2: usize,
    pub seal_f3: usize,
    pub seal_f4: usize,
    pub seal_f5: usize,
    pub seal_f6: usize,
    pub seal_f78: usize,
    /// Statements the rules dropped: a part without effect, an `Exp` of a
    /// conditional with nothing left.
    pub seal_dropped: usize,
    /// Grouped parts a rule rewrote, each made one block statement
    /// ([`Pending::group`]).
    pub seal_groups: usize,
}

/// The seal's storage in the replay's scratch, reused between units.
pub(crate) struct Work<S> {
    pub(crate) pending: Vec<Pending<S>>,
    pub(crate) marks: Vec<Marks>,
    pub(crate) sealed: Sealed,
}
impl<S> Default for Work<S> {
    /// Empty vectors. O(1), no allocation.
    fn default() -> Self {
        Self { pending: Vec::new(), marks: Vec::new(), sealed: Sealed::default() }
    }
}

/// What [`step`] did with the statement it was given.
pub(crate) enum Outcome<S> {
    /// No rule applies: the statement is named and staged. `literals` is
    /// the mode of the bodies of its function literals, `bodies` that of
    /// its lists.
    Final { statement: S, literals: Mode, bodies: Mode },
    /// A rule replaced the statement by what it pushed on the work stack
    /// (nothing, for a dropped statement).
    Replaced,
}

/// Offer `statement`, in a list of `mode`, to the rules F1 to F8. A rule
/// that applies takes the statement apart and pushes what replaces it on
/// `work.pending`, the statement to be offered first on top. Cost: one
/// step, the reads of the statement's value and of its operands' kinds
/// and flags (O(1) each), and the interface functions of the rule that
/// applies: O(1) and one per operand taken apart.
pub(crate) fn step<B: JsStmt>(js: &mut B, a: &mut Pools, statement: B::S, mode: Mode, work: &mut Work<B::S>) -> Outcome<B::S> {
    work.sealed.seal_offered += 1;
    if mode == Mode::Off {
        return Outcome::Final { statement, literals: Mode::Off, bodies: Mode::Off };
    }
    let kind = js.stmt_kind(a, &statement);
    let value = js.value_of(a, &statement).map(|value| js.kind(a, value));
    match (kind, value) {
        // F5 `Return(Cond)`: `if (test) { return yes } else { return no }`;
        // each `return` is sealed where the walk reaches the `if`'s lists,
        // the test is not entered (js_pass_flatten.ml:79-86).
        (Kind::Return, Some(Kind::Cond)) => {
            work.sealed.seal_f5 += 1;
            let value = take(js, a, statement, work);
            let (test, yes, no) = conditional(js, a, value);
            let yes = js.return_(a, yes);
            let no = js.return_(a, no);
            let yes = js.list(a, 1, std::iter::once(yes));
            let no = js.list(a, 1, std::iter::once(no));
            let written = js.if_plain(a, test, yes, no);
            Outcome::Final { statement: written, literals: unentered(mode), bodies: mode }
        }
        // F6 `Return(Seq)`: the head as a statement, then `return` of the
        // rest, each offered again (js_pass_flatten.ml:88-96). The pass
        // maps its result once more, so the heads are sealed with their
        // tests entered.
        (Kind::Return, Some(Kind::Seq)) => {
            work.sealed.seal_f6 += 1;
            let value = take(js, a, statement, work);
            let (head, rest) = sequence(js, a, value);
            let rest = js.return_(a, rest);
            work.pending.push(Pending { statement: rest, mode, group: false });
            part(js, a, head, Mode::Entered, work);
            Outcome::Replaced
        }
        // F1 `Exp(Seq)`: one statement per part, in order, each offered
        // again (js_pass_flatten.ml:43-47); a chain is split one operand a
        // step.
        (Kind::Exp, Some(Kind::Seq)) => {
            work.sealed.seal_f1 += 1;
            let value = take(js, a, statement, work);
            let (first, second) = sequence(js, a, value);
            part(js, a, second, mode, work);
            part(js, a, first, mode, work);
            Outcome::Replaced
        }
        // F2 `Exp` of a block literal: one statement per element, in order
        // (js_pass_flatten.ml:48-53), each as the pass's constructor makes
        // it; a trivial element is the pass's empty block, which stays
        // when the literal has two elements or more and the list is sealed
        // once (its `S::block` of one statement splices it away).
        (Kind::Exp, Some(Kind::BlockLit)) => {
            work.sealed.seal_f2 += 1;
            let value = take(js, a, statement, work);
            let elements = js.unpack_rev(a, value);
            let start = work.pending.len();
            for _ in 0..elements {
                let element = js.pop();
                let element = strip(js, a, element);
                if !trivial(js, a, &element) {
                    work.pending.push(Pending { statement: js.exp(a, element), mode, group: mode == Mode::Seal });
                    continue;
                }
                js.release(a, element);
                if elements < 2 || mode == Mode::Entered {
                    work.sealed.seal_dropped += 1;
                    continue;
                }
                let empty = js.list(a, 0, std::iter::empty());
                work.pending.push(Pending { statement: js.explicit_block(a, empty), mode: Mode::Off, group: false });
            }
            work.pending[start..].reverse();
            Outcome::Replaced
        }
        // F4 `Exp(target = Seq)`: the head as a statement, then the
        // assignment of the rest, each offered again
        // (js_pass_flatten.ml:63-77).
        (Kind::Exp, Some(Kind::Bin)) if assigns_sequence(js, a, &statement) => {
            work.sealed.seal_f4 += 1;
            let value = take(js, a, statement, work);
            let operands = js.unpack_rev(a, value);
            debug_assert_eq!(operands, 2, "an assignment has two operands");
            let target = js.pop();
            let value = js.pop();
            let (head, rest) = sequence(js, a, value);
            let assignment = js.bin_plain(a, crate::js_ir::BinOp::Eq, target, rest);
            let assignment = js.exp(a, assignment);
            work.pending.push(Pending { statement: assignment, mode, group: false });
            part(js, a, head, mode, work);
            Outcome::Replaced
        }
        // F3 `Exp(Cond)`: an `if`; a branch without effect (the lowering's
        // `PURE`) is dropped and released, the test negated when only the
        // else-branch is left; the test alone, or nothing, when both go
        // (js_pass_flatten.ml:54-61). The test is not entered.
        (Kind::Exp, Some(Kind::Cond)) => {
            work.sealed.seal_f3 += 1;
            let value = take(js, a, statement, work);
            let (test, yes, no) = conditional(js, a, value);
            let keep_yes = !pure(js, a, &yes);
            let keep_no = !pure(js, a, &no);
            for (kept, branch) in [(keep_yes, yes), (keep_no, no)] {
                if kept {
                    let statement = exp_of(js, a, branch);
                    work.pending.push(Pending { statement, mode, group: false });
                } else {
                    js.release(a, branch);
                }
            }
            // The kept branches wait on the work stack, the else-branch on
            // top: they become the lists of the `if`.
            let no = if keep_no { Some(work.pending.pop().expect("the else-branch").statement) } else { None };
            let yes = if keep_yes { Some(work.pending.pop().expect("the then-branch").statement) } else { None };
            let written = match (yes, no) {
                (None, None) if pure(js, a, &test) => {
                    work.sealed.seal_dropped += 1;
                    js.release(a, test);
                    return Outcome::Replaced;
                }
                (None, None) => {
                    let statement = js.exp(a, test);
                    // Mapped as a statement when the pass maps the result
                    // again (F6's heads).
                    if mode == Mode::Entered {
                        work.pending.push(Pending { statement, mode, group: false });
                        return Outcome::Replaced;
                    }
                    return Outcome::Final { statement, literals: Mode::Off, bodies: mode };
                }
                (None, Some(no)) => {
                    let test = js.not(a, test);
                    let yes = js.list(a, 1, std::iter::once(no));
                    let no = js.list(a, 0, std::iter::empty());
                    js.if_plain(a, test, yes, no)
                }
                (Some(yes), no) => {
                    let yes = js.list(a, 1, std::iter::once(yes));
                    let no = match no {
                        Some(no) => js.list(a, 1, std::iter::once(no)),
                        None => js.list(a, 0, std::iter::empty()),
                    };
                    js.if_plain(a, test, yes, no)
                }
            };
            Outcome::Final { statement: written, literals: unentered(mode), bodies: mode }
        }
        // F7 and F8: a block statement in a list is spliced into it; its
        // statements are offered to the rules again, in order (a block of
        // one is that statement, js_pass_flatten.ml:97-98; the others
        // `block_items`).
        (Kind::Block, _) => {
            work.sealed.seal_f78 += 1;
            work.marks.last_mut().expect("an open list").changed = true;
            let mut statement = statement;
            js.own(a, &mut statement);
            let start = work.pending.len();
            let pending = &mut work.pending;
            js.unblock(a, statement, |inner| pending.push(Pending { statement: inner, mode, group: false }));
            work.pending[start..].reverse();
            Outcome::Replaced
        }
        _ => Outcome::Final { statement, literals: mode, bodies: mode },
    }
}

/// The value of the statement in hand, which a rule rewrites: the
/// statement is owned (`JsStmt::own`), taken apart and released, and the
/// open list is marked changed. One step.
fn take<B: JsStmt>(js: &mut B, a: &mut Pools, mut statement: B::S, work: &mut Work<B::S>) -> B::E {
    work.marks.last_mut().expect("an open list").changed = true;
    js.own(a, &mut statement);
    js.take_value(a, statement)
}

/// Whether `e` is what the pass's statement constructor makes an empty
/// block of (`js_ir::build::stmt::exp`, `expression_stmt_is_trivial`): a
/// number or `undefined`. O(1).
fn trivial<B: Js>(js: &B, a: &Pools, e: &B::E) -> bool {
    matches!(js.kind(a, B::of(e)), Kind::Number | Kind::Undefined)
}

/// A part of a sequence (F1, F4, F6) as an expression statement offered
/// to the rules in `mode`, pushed on the work stack. A trivial part is the
/// empty block of the pass's constructor: in a list sealed once it stays
/// (F1 splices its result one level only, and the printer writes the
/// block as an empty line), so it is pushed as final (`Mode::Off`); where
/// the pass maps the result again (`Mode::Entered`) that map splices it
/// away, so it is released. One step.
fn part<B: JsStmt>(js: &mut B, a: &mut Pools, value: B::E, mode: Mode, work: &mut Work<B::S>) {
    if trivial(js, a, &value) {
        js.release(a, value);
        if mode == Mode::Entered {
            work.sealed.seal_dropped += 1;
            return;
        }
        let empty = js.list(a, 0, std::iter::empty());
        let statement = js.explicit_block(a, empty);
        work.pending.push(Pending { statement, mode: Mode::Off, group: false });
        return;
    }
    // A sequence is the rest of the same split (the pass splits a chain
    // whole); any other part is one the pass makes a statement of.
    let group = mode == Mode::Seal && js.kind(a, B::of(&value)) != Kind::Seq;
    let statement = js.exp(a, value);
    work.pending.push(Pending { statement, mode, group });
}

/// `value` as the pass's statement constructor writes it
/// (`js_ir::build::stmt::exp`): of a sequence with a trivial side, the
/// other side, again while there is one. O(1) a side dropped
/// (`Js::keep_operand`).
fn exp_of<B: JsStmt>(js: &mut B, a: &mut Pools, value: B::E) -> B::S {
    let value = strip(js, a, value);
    js.exp(a, value)
}

/// What [`exp_of`] keeps of `value`: of a sequence with a trivial side,
/// the other side, while there is one. O(1) a side dropped.
fn strip<B: JsStmt>(js: &mut B, a: &mut Pools, mut value: B::E) -> B::E {
    while js.kind(a, B::of(&value)) == Kind::Seq {
        let (first, second) = (js.operand(a, B::of(&value), 0), js.operand(a, B::of(&value), 1));
        let keep = if matches!(js.kind(a, first), Kind::Number | Kind::Undefined) {
            1
        } else if matches!(js.kind(a, second), Kind::Number | Kind::Undefined) {
            0
        } else {
            break;
        };
        value = js.keep_operand(a, value, keep);
    }
    value
}

/// The two operands of a sequence, taken apart. One step and two
/// operands.
fn sequence<B: Js>(js: &mut B, a: &mut Pools, value: B::E) -> (B::E, B::E) {
    let operands = js.unpack_rev(a, value);
    debug_assert_eq!(operands, 2, "a sequence has two operands");
    let first = js.pop();
    let second = js.pop();
    (first, second)
}

/// Whether the expression statement `statement` is an assignment whose
/// value is a sequence (F4). O(1): the kind and `aux` of the value and the
/// kind of its second operand.
fn assigns_sequence<B: JsStmt>(js: &B, a: &Pools, statement: &B::S) -> bool {
    let Some(value) = js.value_of(a, statement) else { return false };
    js.aux(a, value) == crate::js_ir::BinOp::Eq as u8 && js.kind(a, js.operand(a, value, 1)) == Kind::Seq
}

/// Whether `e` has no effect: the lowering's `PURE` flag (the pass asks
/// `expression_has_no_side_effects`). O(1).
fn pure<B: Js>(js: &B, a: &Pools, e: &B::E) -> bool {
    js.has(a, B::of(e), flag::PURE)
}

/// The mode of the literals in the test of an `if` that F3 or F5 wrote in
/// a list of `mode`: not entered, unless the pass maps the `if` again.
/// O(1).
fn unentered(mode: Mode) -> Mode {
    if mode == Mode::Entered { Mode::Entered } else { Mode::Off }
}

/// The test and the two branches of a conditional, taken apart. One step
/// and three operands.
fn conditional<B: Js>(js: &mut B, a: &mut Pools, value: B::E) -> (B::E, B::E, B::E) {
    let operands = js.unpack_rev(a, value);
    debug_assert_eq!(operands, 3, "a conditional has three operands");
    let test = js.pop();
    let yes = js.pop();
    let no = js.pop();
    (test, yes, no)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// PROBE (T6u): the size of every type the seal adds, with the
    /// statement of rows (4 bytes).
    #[test]
    fn sizes() {
        type S = crate::bir::j::rows_stmt::S;
        assert_eq!(std::mem::size_of::<Mode>(), 1);
        assert_eq!(std::mem::size_of::<Pending<S>>(), 8);
        assert_eq!(std::mem::size_of::<Marks>(), 12);
        assert_eq!(std::mem::size_of::<Outcome<S>>(), 8);
        assert_eq!(std::mem::size_of::<Sealed>(), 80);
        assert_eq!(std::mem::size_of::<Work<S>>(), 128);
    }
}
