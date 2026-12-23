//! One walk over every statement list of a tree of statements: the list
//! given, the bodies of the function literals of its statements and the
//! lists of its statements, in the order they print (THREE_TREES 11.4,
//! "T4g: the splice"). Two walks of a unit's end use it: the seal and what
//! it records (`seal.rs`, `splice::Record`), over the whole unit, and the
//! substitution, over the bodies that are spliced (`splice::Substitute`).
//! What is done to a statement is [`Rules`].
//!
//! Nothing recurses, and nothing is allocated once the stacks have their
//! capacity.
use super::js::Pools;
use super::js_stmt::{Below, JsStmt};
use crate::bir::FuncId;
use crate::emit::row::flag;

/// What the walk does to the statements of a list (and of the lists and
/// literals below it). One byte.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Mode {
    /// The rules are not applied: the body of a function literal that
    /// stands in the test of an `if` F3 or F5 wrote, which the pass does
    /// not enter, and a statement that is final as a rule made it.
    Off,
    /// The rules are applied once.
    Seal,
    /// The rules are applied, and the test of an `if` F3 or F5 writes is
    /// entered: the heads of an F6, which the pass maps a second time
    /// (`map_statement_children` of its block), and everything below
    /// them.
    Entered,
}

/// A statement the rules made, waiting to be offered to them again.
/// `group`: it is a part of a sequence or an element of a block literal
/// in a list sealed once, so what a rule makes of it stays one block
/// statement (the pass's F1, F2 and F4 splice their results one level
/// only, and the printer writes a block's statements without the empty
/// lines it puts between those of the top level). 8 bytes with the
/// statement of rows.
pub(crate) struct Pending<S> {
    pub(crate) statement: S,
    pub(crate) mode: Mode,
    pub(crate) group: bool,
}

/// The state of one open list of the walk beside the list: where its pending and its staged statements start, its mode,
/// and whether a rule replaced one of its statements (the list is then
/// put back with [`JsStmt::set_body_adopting`]). `group`: the frame is no
/// list but the statements a rule made of a grouped part
/// ([`Pending::group`]), which become one block when it closes. 12
/// bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Marks {
    pub(crate) pending: u32,
    pub(crate) staged: u32,
    pub(crate) mode: Mode,
    pub(crate) changed: bool,
    pub(crate) group: bool,
}

/// The stacks of the walk, reused between units.
pub(crate) struct Stacks<B: JsStmt> {
    /// Statements the rules made, waiting to be offered to them again.
    pub(crate) pending: Vec<Pending<B::S>>,
    /// The open lists, innermost last.
    frames: Vec<Frame<B::L>>,
    /// The statements whose literals and lists are being walked.
    held: Vec<Held<B::S>>,
    /// The function literals of the held statements, in operand order.
    pub(super) literals: Vec<FuncId>,
    /// Nodes the descents of the last [`run`] read ([`JsStmt::below`]).
    pub(super) descended: usize,
}
impl<B: JsStmt> Default for Stacks<B> {
    /// Empty stacks. Cost: O(1), no allocation.
    fn default() -> Self {
        Self { pending: Vec::new(), frames: Vec::new(), held: Vec::new(), literals: Vec::new(), descended: 0 }
    }
}

/// What a walk does. A list is prepared when it is opened, each statement
/// is offered to `step` until it is final, a final statement is entered
/// before its literals and lists are walked and left after them, and a
/// list is closed over its final statements.
pub(crate) trait Rules<B: JsStmt> {
    /// The list to walk in place of `list`, and whether it is another one.
    /// Cost: O(1) unless the rules put another in its place.
    fn open(&mut self, _js: &mut B, _a: &mut Pools, list: B::L) -> (B::L, bool) {
        (list, false)
    }
    /// How many more function literals than the count [`run`] was given
    /// stand below the lists the rules put in place since the last call.
    /// Cost: O(1), called once per list opened and per statement offered.
    fn literals(&mut self) -> isize {
        0
    }
    /// Rewrite the statement in hand, or replace it by what is pushed on
    /// `pending`, the statement to be offered first on top.
    fn step(&mut self, js: &mut B, a: &mut Pools, statement: B::S, mode: Mode, pending: &mut Vec<Pending<B::S>>) -> Outcome<B::S>;
    /// The final `statement`, before its literals and lists.
    /// Cost: O(1), called once per final statement.
    fn enter(&mut self, _js: &mut B, _a: &mut Pools, _statement: &B::S) {}
    /// The statement entered last that is not left is done.
    /// Cost: O(1), called once per final statement.
    fn leave(&mut self) {}
    /// The walk goes into the body of the literal `header`.
    /// Cost: O(1), called once per literal.
    fn enter_literal(&mut self, _a: &Pools, _header: FuncId) {}
    /// The body of the literal entered last is done.
    /// Cost: O(1), called once per literal.
    fn leave_literal(&mut self) {}
    /// What a rule made of a grouped part becomes one block
    /// ([`Pending::group`]).
    /// Cost: O(1), called once per group.
    fn group(&mut self) {}
    /// A list is done: its final statements. Returns whether it changed one:
    /// one it owned ([`JsStmt::own`]).
    /// Cost: one step per statement at most, called once per list.
    fn close(&mut self, _js: &mut B, _a: &mut Pools, _statements: &mut [B::S]) -> bool {
        false
    }
}

/// One open list of the walk.
#[derive(Clone, Copy)]
struct Frame<L> {
    /// The list, taken out of its statement or literal.
    list: L,
    /// The next statement of the list to take.
    at: u32,
    marks: Marks,
}

/// A final statement whose function literals (`literals` of them, from
/// `first` in [`Work::literals`]) and then lists (`bodies`) are walked.
struct Held<S> {
    statement: S,
    literal_mode: Mode,
    body_mode: Mode,
    /// Literals and lists opened so far.
    next: u32,
    first: u32,
    literals: u32,
    bodies: u32,
}

/// Walk `list`, whose statements are offered to `rules` in `mode`, and
/// everything below it. Returns the list to put back in its place and
/// whether a statement of it was replaced (it is then put back with
/// [`JsStmt::set_body_adopting`] or
/// [`JsStmt::set_literal_body_adopting`]). `literals` is the number of the
/// function literals below `list`, or more ([`Rules::literals`] corrects
/// it): the descents for literals stop when as many were found.
///
/// Cost: one step per statement taken out of a list or made by a rule
/// (`Rules::step`), one move per statement staged, one per list and literal
/// opened, and the nodes the descents read ([`JsStmt::below`]), counted in
/// `Stacks::descended`. Nothing is
/// allocated once `stacks` and `staged` have held as much.
pub(crate) fn run<B: JsStmt, R: Rules<B>>(
    js: &mut B,
    a: &mut Pools,
    rules: &mut R,
    list: B::L,
    mode: Mode,
    literals: usize,
    (stacks, staged): (&mut Stacks<B>, &mut Vec<B::S>),
) -> (B::L, bool) {
    stacks.pending.clear();
    stacks.frames.clear();
    stacks.held.clear();
    stacks.literals.clear();
    stacks.descended = 0;
    staged.clear();
    let mut walk = Walk { js, a, rules, stacks, staged, unfound: literals };
    walk.open_list(list, mode);
    walk.lists()
}

/// The state of one [`run`].
struct Walk<'a, B: JsStmt, R> {
    js: &'a mut B,
    a: &'a mut Pools,
    rules: &'a mut R,
    stacks: &'a mut Stacks<B>,
    /// The final statements of the open lists, waiting for their list to
    /// be rebuilt.
    staged: &'a mut Vec<B::S>,
    /// Live literals no descent has found yet. A literal a rule drops
    /// before it is found keeps this above zero: the descents then go on
    /// to the end of the unit.
    unfound: usize,
}

impl<B: JsStmt, R: Rules<B>> Walk<'_, B, R> {
    /// Open `list` as the rules prepare it (`Rules::open`).
    /// Cost: that of `Rules::open`, one push.
    fn open_list(&mut self, list: B::L, mode: Mode) {
        let (list, changed) = self.rules.open(self.js, self.a, list);
        self.recount();
        self.open(list, 0, mode);
        self.stacks.frames.last_mut().expect("the frame opened").marks.changed = changed;
    }

    /// Take the count of [`Rules::literals`] over.
    /// Cost: O(1).
    fn recount(&mut self) {
        self.unfound = self.unfound.checked_add_signed(self.rules.literals()).expect("a function literal found twice");
    }

    /// Open the frame of `list`, read from statement `at`. One push.
    /// Cost: O(1).
    fn open(&mut self, list: B::L, at: u32, mode: Mode) {
        let marks = Marks {
            pending: self.stacks.pending.len() as u32,
            staged: self.staged.len() as u32,
            mode,
            changed: false,
            group: false,
        };
        self.stacks.frames.push(Frame { list, at, marks });
    }

    /// The walk, one frame per open list, until the first list is rebuilt.
    /// Cost: that of [`run`].
    fn lists(&mut self) -> (B::L, bool) {
        loop {
            let &frame = self.stacks.frames.last().expect("an open list");
            // What the rules made of the frame's last statement is offered
            // before the next statement of the list.
            if self.stacks.pending.len() > frame.marks.pending as usize {
                let Pending { statement, mode, group } = self.stacks.pending.pop().expect("a pending statement");
                let base = self.stacks.pending.len() as u32;
                if self.offer(statement, mode) && group {
                    // What the rule made of a grouped part becomes one
                    // block ([`Pending::group`]): a frame of its own over
                    // the statements the rule pushed, with no list.
                    self.rules.group();
                    let len = self.js.len(self.a, frame.list);
                    self.open(frame.list, len, mode);
                    let marks = &mut self.stacks.frames.last_mut().expect("the group's frame").marks;
                    (marks.pending, marks.group) = (base, true);
                }
                continue;
            }
            let len = self.js.len(self.a, frame.list);
            if frame.at < len {
                self.stacks.frames.last_mut().expect("the frame read").at += 1;
                let statement = self.js.take_at(self.a, frame.list, frame.at);
                self.offer(statement, frame.marks.mode);
                continue;
            }
            self.stacks.frames.pop();
            if frame.marks.group {
                self.close_group(frame.marks);
                continue;
            }
            let start = frame.marks.staged as usize;
            let changed = self.rules.close(self.js, self.a, &mut self.staged[start..]) | frame.marks.changed;
            let len = (self.staged.len() - start) as u32;
            let rebuilt = self.js.list(self.a, len, self.staged.drain(start..));
            if self.stacks.frames.is_empty() {
                return (rebuilt, changed);
            }
            self.give(rebuilt, changed);
        }
    }

    /// Offer `statement`, of a list of `mode`, to the rules (`Rules::step`);
    /// one that is final is entered ([`Walk::enter`]). Returns whether a
    /// rule replaced it by what it pushed. A statement a rule wrote or
    /// replaced marks the innermost frame changed.
    /// Cost: that of `Rules::step` and of [`Walk::enter`].
    fn offer(&mut self, statement: B::S, mode: Mode) -> bool {
        let outcome = self.rules.step(self.js, self.a, statement, mode, &mut self.stacks.pending);
        self.recount();
        let marks = &mut self.stacks.frames.last_mut().expect("an open list").marks;
        match outcome {
            Outcome::Final { statement, literals, bodies, written } => {
                marks.changed |= written;
                self.enter(statement, literals, bodies);
                false
            }
            Outcome::Replaced => {
                marks.changed = true;
                true
            }
        }
    }

    /// Hold the final `statement` while its function literals and its
    /// lists are walked, or stage it when it has none. Cost: one descent
    /// of its own expressions while a literal is to be found, one push.
    fn enter(&mut self, mut statement: B::S, literal_mode: Mode, body_mode: Mode) {
        self.rules.enter(self.js, self.a, &statement);
        let first = self.stacks.literals.len();
        if self.unfound != 0 {
            let found = &mut self.stacks.literals;
            let read = self.js.below(self.a, &mut statement, flag::HAS_FUN, |below| {
                if let Below::Function(header) = below {
                    found.push(header);
                }
                false
            });
            self.stacks.descended += read as usize;
        }
        let literals = self.stacks.literals.len() - first;
        self.unfound = self.unfound.checked_sub(literals).expect("a function literal found twice");
        let bodies = self.js.bodies(self.a, &statement);
        if literals == 0 && bodies == 0 {
            self.rules.leave();
            self.staged.push(statement);
            return;
        }
        self.stacks.held.push(Held { statement, literal_mode, body_mode, next: 0, first: first as u32, literals: literals as u32, bodies });
        self.advance();
    }

    /// Open the next literal or list of the innermost held statement; when
    /// it has none left, it is staged. Cost: O(1).
    fn advance(&mut self) {
        let held = self.stacks.held.last_mut().expect("a held statement");
        let at = held.next;
        held.next += 1;
        if at < held.literals {
            let (header, mode) = (self.stacks.literals[(held.first + at) as usize], held.literal_mode);
            self.rules.enter_literal(self.a, header);
            let list = self.js.literal_body(self.a, header);
            self.open_list(list, mode);
        } else if at - held.literals < held.bodies {
            let mode = held.body_mode;
            let list = self.js.body(self.a, &mut held.statement, at - held.literals);
            self.open_list(list, mode);
        } else {
            let Held { statement, first, .. } = self.stacks.held.pop().expect("a held statement");
            self.stacks.literals.truncate(first as usize);
            self.rules.leave();
            self.staged.push(statement);
        }
    }

    /// The rebuilt list of a frame, given back to the literal or the
    /// statement it was taken from, as a changed list when a rule replaced
    /// one of its statements; then [`Walk::advance`]. Cost: one write, and
    /// for a changed list one read per statement of it.
    fn give(&mut self, rebuilt: B::L, changed: bool) {
        let held = self.stacks.held.last_mut().expect("a frame's statement");
        let slot = held.next - 1;
        if slot < held.literals {
            let header = self.stacks.literals[(held.first + slot) as usize];
            if changed {
                self.js.set_literal_body_adopting(self.a, header, rebuilt);
            } else {
                self.js.set_literal_body(self.a, header, rebuilt);
            }
            self.rules.leave_literal();
        } else if changed {
            self.js.set_body_adopting(self.a, &mut held.statement, slot - held.literals, rebuilt);
        } else {
            self.js.set_body(self.a, &mut held.statement, slot - held.literals, rebuilt);
        }
        self.advance();
    }

    /// The statements a group frame staged become one statement of the
    /// list below it, as the pass's `S::block` makes one of a rule's
    /// results: one is itself, none an empty block, more a block over them
    /// (it keeps its braces on rows, so no later walk splices it). Cost:
    /// one move per statement.
    fn close_group(&mut self, marks: Marks) {
        let start = marks.staged as usize;
        let len = (self.staged.len() - start) as u32;
        if len == 1 {
            return;
        }
        let list = self.js.list(self.a, len, self.staged.drain(start..));
        let block = self.js.explicit_block(self.a, list);
        self.staged.push(block);
    }
}

/// What `Rules::step` did with the statement it was given.
pub(crate) enum Outcome<S> {
    /// The statement is final: it is named and staged. `literals` is the
    /// mode of the bodies of its function literals, `bodies` that of its
    /// lists; `written` says a rule wrote it in place of the one given.
    Final { statement: S, literals: Mode, bodies: Mode, written: bool },
    /// A rule replaced the statement by what it pushed on the work stack
    /// (nothing, for a dropped statement).
    Replaced,
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The size of every type of the walk, with the statement of rows (4
    /// bytes).
    #[test]
    fn sizes() {
        type S = crate::bir::j::rows_stmt::S;
        assert_eq!(std::mem::size_of::<Mode>(), 1);
        assert_eq!(std::mem::size_of::<Pending<S>>(), 8);
        assert_eq!(std::mem::size_of::<Marks>(), 12);
        assert_eq!(std::mem::size_of::<Outcome<S>>(), 8);
        assert_eq!(std::mem::size_of::<Frame<crate::bir::ListId>>(), 20);
        assert_eq!(std::mem::size_of::<Held<S>>(), 24);
    }
}
