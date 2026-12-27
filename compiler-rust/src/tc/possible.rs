//! `partial_pred` (compiler/ml/typecore.ml:1925-1941): a pattern of the pool typed
//! again against a type, to tell whether a value can match it
//! (CHECKER_REWRITE.md 10.22, decision 94 and "The counterexample"). What each kind
//! of pattern asks of its type is `pattern.rs`'s. (R5b-2)
//!
//! OCaml's `type_pat` calls a continuation, and the second part of an or-pattern
//! that is split is tried when the first fails or anything typed after it does.
//! So what is still to be typed is a chain of [`Goal`]s and what is typed a chain
//! too, and a [`Choice`] keeps the heads of both.

use super::outside::Declines;
use super::decl::{
    MEMBER_ARGS_SHIFT, MEMBER_LITERAL, MEMBER_OPTIONAL, MEMBER_RESULT, MEMBER_WARNS, RECORD,
    VARIANT, predefined_index, variable,
};
use super::exhaust::matrix::SOME_OTHER_TAG;
use super::graph::{CONSTR, GENERIC, NONE, Speculation, TUPLE, Ty, VAR};
use super::pattern::{
    FIELD_OPTIONAL, LONG, Pat, PatConstant, PatKind, PossibleMode, REST, TAGGED, constant_index,
    constructor,
};
use super::scope::WarningKind;
use super::unify::{CaseMark, Clash};
use super::walk::Walker;
use super::walk::cases::copied_type;
use super::{Declined, Stop};

const ARRAY: u32 = predefined_index("array");
const DICT: u32 = predefined_index("dict");
const OPTION: u32 = predefined_index("option");

/// `mode` of `type_pat` (compiler/ml/typecore.ml:1295-1300).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
enum Mode {
    Normal,
    /// This or-pattern is split, those below it are not.
    SplittingOr,
    /// Inside an or-pattern that is typed whole.
    InsideOr,
    /// Every or-pattern is split.
    SplitOr,
}

/// What a [`Goal`] is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
enum Step {
    /// Type the pattern `a` against `ty`.
    Type,
    /// The parts of the pattern `a` are typed: take them and push its row.
    Row,
    /// The pattern of a label is typed. `a`: the first of its variables in
    /// `Possible::vars`; `b`: how many.
    Label,
    /// The label at `a` of `Pats::lists`, two words: its record against `b`, a type,
    /// then its pattern.
    Field,
    /// The record or dict `b`, a type, against `ty`: after its parts.
    Whole,
    /// A part of the or-pattern was typed whole: its [`Part`] is closed.
    Leave,
    /// The first part of the or-pattern `a` is done: type the second.
    Second,
    /// Both parts of the or-pattern `a` are done.
    Or,
}

/// One step still to be made, and those after it: 20 bytes.
#[derive(Clone, Copy, Debug)]
#[repr(C)]
struct Goal {
    step: Step,
    mode: Mode,
    /// How deep `_` is still split. It can pass zero: an or-pattern takes five.
    explode: i16,
    a: u32,
    b: u32,
    ty: Ty,
    /// [`NONE`]: the last.
    next: u32,
}

/// A typed pattern, or [`NONE`] for a part of an or-pattern that was dropped,
/// and those typed before it: 8 bytes.
#[derive(Clone, Copy, Debug)]
#[repr(C)]
struct Typed {
    pat: u32,
    before: u32,
}

/// Where typing goes on when a part of an or-pattern typed whole must be dropped
/// (`Need_backtrack`, 1788-1798). Inside such a part nothing is split, so these are
/// a plain stack: no [`Choice`] is made while one is open.
#[derive(Clone, Copy, Debug)]
struct Part {
    goal: u32,
    typed: u32,
}

/// A speculation to be undone when typing fails, and what is tried then.
#[derive(Debug)]
struct Choice {
    token: Speculation,
    /// The goal to go on with, or [`NONE`]: the failure goes on to the choice before.
    goal: u32,
    typed: u32,
    level: u32,
    /// The equations and existentials of the attempt, [`Checker::case_mark`]; `None`
    /// when it had no arm. (R6c)
    arm: Option<CaseMark>,
    /// The lengths of the pools.
    goals: u32,
    done: u32,
    vars: u32,
    rows: u32,
    lists: u32,
}

/// Scratch of [`Walker::possible`], empty between two calls.
#[derive(Default)]
pub struct Possible {
    goals: Vec<Goal>,
    done: Vec<Typed>,
    vars: Vec<Ty>,
    parts: Vec<Part>,
    choices: Vec<Choice>,
}

impl Possible {
    /// The length of every pool.
    #[cfg(test)]
    pub fn lengths(&self) -> [usize; 5] {
        [
            self.goals.len(),
            self.done.len(),
            self.vars.len(),
            self.parts.len(),
            self.choices.len(),
        ]
    }

    /// Forget everything. O(1) a pool. The pattern names every field.
    pub fn reset(&mut self) {
        let Possible {
            goals,
            done,
            vars,
            parts,
            choices,
        } = self;
        goals.clear();
        done.clear();
        vars.clear();
        parts.clear();
        debug_assert!(choices.is_empty(), "every speculation is closed");
        choices.clear();
    }

    /// O(1).
    fn goal(&mut self, goal: Goal) -> u32 {
        self.goals.push(goal);
        self.goals.len() as u32 - 1
    }

    /// O(1): a typed pattern before the chain `before`.
    fn typed(&mut self, pat: u32, before: u32) -> u32 {
        self.done.push(Typed { pat, before });
        self.done.len() as u32 - 1
    }
}

/// How a step ended.
enum Outcome {
    /// Go on with the next goal.
    On,
    /// `Error _`: no value of this shape.
    Fail,
    /// `Need_backtrack`: the part typed whole must be dropped.
    Drop,
}

impl From<Result<(), Clash>> for Outcome {
    fn from(result: Result<(), Clash>) -> Outcome {
        match result {
            Ok(()) => Outcome::On,
            Err(_clash) => Outcome::Fail,
        }
    }
}

/// Where the walk is: the next goal and the last typed pattern.
struct At {
    goal: u32,
    typed: u32,
    /// The pattern of the case that is checked, [`NONE`] for a missing case.
    case: u32,
    /// The level of the match.
    level: u32,
    /// The type matched.
    matched: Ty,
    /// The attempt has to begin again with a copy of it: it is of a level around the
    /// match, where no equation of the match may be used, and a constructor states its
    /// result.
    again: bool,
}

impl<'a> Walker<'a> {
    /// `partial_pred` (compiler/ml/typecore.ml:1925-1941): the pool index of
    /// pattern `pat` typed again against `expected`, or `None` when no value of
    /// the type matches it. The unifications are undone: the rows it pushes, which
    /// the caller cuts off when it has read them, have types that no longer mean
    /// anything. `explode` is how deep `_` is split into the constructors of
    /// its type. A variable is a `_`, and `P as x` is `P` (`Conv.conv`,
    /// compiler/ml/parmatch.ml:2005-2011).
    ///
    /// A deprecated constructor is reported again each time it is typed, and so is
    /// a literal of an exception (1559, 1580), also when the pattern then does not
    /// match, and without a place, as `Conv.conv` gives a pattern none. OCaml puts
    /// the pattern of a case where the case is, and so says the same twice of its
    /// constructor: that one is not reported (CHECKER_DEPARTURES.md, N-4). No constructor is used by it:
    /// `Conv.conv` makes up a name, and `mark_constructor` knows it by that.
    ///
    /// Cost: 1 step a goal, two or three goals a pattern, and what a pattern asks
    /// of its type; as many times as OCaml tries the parts of the or-patterns it
    /// splits, which is at most the product of those side by side. No function
    /// here calls itself.
    ///
    /// OCaml checks a copy of the type matched (4908-4913). `expected` can be the type
    /// itself, when it has no variable; it becomes a copy when that matters. (R6c)
    pub fn possible(
        &mut self,
        pat: u32,
        expected: &mut Ty,
        level: u32,
        explode: u32,
        mode: PossibleMode,
    ) -> Result<Option<u32>, Stop> {
        let warnings = self.annot.scopes.warnings.len();
        let (found, again) = self.attempt(pat, *expected, level, explode, mode)?;
        if again {
            return self.attempt_with_a_copy(pat, expected, level, explode, mode, warnings);
        }
        Ok(found)
    }

    #[cold]
    #[inline(never)]
    fn attempt_with_a_copy(
        &mut self,
        pat: u32,
        expected: &mut Ty,
        level: u32,
        explode: u32,
        mode: PossibleMode,
        warnings: usize,
    ) -> Result<Option<u32>, Stop> {
        self.annot.scopes.warnings.truncate(warnings);
        *expected = copied_type(self.annot.c, *expected);
        let (found, _) = self.attempt(pat, *expected, level, explode, mode)?;
        Ok(found)
    }

    /// One attempt of [`Walker::possible`], and whether it has to be made again.
    #[inline]
    fn attempt(
        &mut self,
        pat: u32,
        expected: Ty,
        level_of_match: u32,
        explode: u32,
        mode: PossibleMode,
    ) -> Result<(Option<u32>, bool), Stop> {
        let passive = std::mem::replace(&mut self.annot.c.extras.passive_variants, true);
        let level = self.annot.c.g.level;
        let mut at = At {
            goal: NONE,
            typed: NONE,
            case: match mode {
                PossibleMode::Normal => NONE,
                PossibleMode::SplitOr => pat,
            },
            level: level_of_match,
            matched: expected,
            again: false,
        };
        // What the whole call unifies is undone (1938, 1940).
        self.choose(NONE, &at);
        at.goal = self.w.possible.goal(Goal {
            step: Step::Type,
            mode: match mode {
                PossibleMode::Normal => Mode::Normal,
                PossibleMode::SplitOr => Mode::SplitOr,
            },
            explode: explode as i16,
            a: pat,
            b: NONE,
            ty: expected,
            next: NONE,
        });
        let result = self.reach(&mut at);
        // The speculation began in the arm around it.
        if self.annot.c.in_arm() {
            self.annot.c.drop_arm();
        }
        while let Some(choice) = self.w.possible.choices.pop() {
            self.annot.c.restore(choice.token);
        }
        self.annot.c.g.level = level;
        self.annot.c.extras.passive_variants = passive;
        self.w.possible.reset();
        Ok((result?.then_some(at.typed), at.again))
    }

    /// The loop of [`Walker::possible`]: whether the last goal was reached; then
    /// `at.typed` is the root's pool index.
    fn reach(&mut self, at: &mut At) -> Result<bool, Stop> {
        while at.goal != NONE {
            #[cfg(test)]
            super::steps::tick();
            let goal = self.w.possible.goals[at.goal as usize];
            at.goal = goal.next;
            match self.step(goal, at)? {
                Outcome::On => {}
                Outcome::Fail => {
                    if at.again || !self.go_back(at) {
                        return Ok(false);
                    }
                }
                Outcome::Drop => {
                    let part = self.w.possible.parts.pop();
                    let part = part.expect("only inside an or-pattern typed whole");
                    at.goal = part.goal;
                    at.typed = self.w.possible.typed(NONE, part.typed);
                }
            }
        }
        at.typed = self.w.possible.done[at.typed as usize].pat;
        Ok(true)
    }

    /// Open a speculation; when typing fails, go on with `goal` from `at.typed`.
    fn choose(&mut self, goal: u32, at: &At) {
        let choice = Choice {
            token: self.annot.c.g.speculate(),
            goal,
            typed: at.typed,
            level: self.annot.c.g.level,
            arm: self.annot.c.in_arm().then(|| self.annot.c.case_mark()),
            goals: self.w.possible.goals.len() as u32,
            done: self.w.possible.done.len() as u32,
            vars: self.w.possible.vars.len() as u32,
            rows: self.w.pats.rows.len() as u32,
            lists: self.w.pats.lists.len() as u32,
        };
        self.w.possible.choices.push(choice);
    }

    /// Undo the newest choice: pools cut back, types restored. O(what is undone).
    fn undo(&mut self) -> Option<(u32, u32)> {
        let choice = self.w.possible.choices.pop()?;
        // `set_state` (1303-1305) before `backtrack`.
        if self.annot.c.in_arm() {
            match choice.arm {
                Some(mark) => self.annot.c.leave_case(mark),
                None => self.annot.c.drop_arm(),
            }
        }
        self.annot.c.restore(choice.token);
        self.annot.c.g.level = choice.level;
        let possible = &mut self.w.possible;
        possible.goals.truncate(choice.goals as usize);
        possible.done.truncate(choice.done as usize);
        possible.vars.truncate(choice.vars as usize);
        possible.parts.clear();
        let pats = &mut self.w.pats;
        pats.rows.truncate(choice.rows as usize);
        pats.locs.truncate(choice.rows as usize);
        pats.lists.truncate(choice.lists as usize);
        Some((choice.goal, choice.typed))
    }

    /// Typing failed: the newest choice that has something left to try is taken
    /// (`with Error _`, 1816-1818). `false` when none has. Amortized over the
    /// choices made.
    fn go_back(&mut self, at: &mut At) -> bool {
        while let Some((goal, typed)) = self.undo() {
            if goal != NONE {
                at.goal = goal;
                at.typed = typed;
                return true;
            }
        }
        false
    }

    /// One goal.
    fn step(&mut self, goal: Goal, at: &mut At) -> Result<Outcome, Stop> {
        match goal.step {
            Step::Type => self.type_again(goal, at),
            Step::Row => {
                self.take_parts(goal.a, goal.ty, at);
                Ok(Outcome::On)
            }
            Step::Field => {
                let word = self.w.pats.lists[goal.a as usize];
                let part = self.w.pats.lists[goal.a as usize + 1];
                let part = self.optional_part(word, part);
                let slots = self.w.values.len();
                let typed = self.label_types(false, word & !FIELD_OPTIONAL, Ty(goal.b));
                let first = self.w.possible.vars.len() as u32;
                let vars = self.w.values[slots..].iter().map(|&var| Ty(var));
                self.w.possible.vars.extend(vars);
                self.w.values.truncate(slots);
                let Ok(ty) = typed else {
                    return Ok(Outcome::Fail);
                };
                let count = self.w.possible.vars.len() as u32 - first;
                if count != 0 {
                    at.goal = self.w.possible.goal(Goal {
                        step: Step::Label,
                        a: first,
                        b: count,
                        ty,
                        next: at.goal,
                        ..goal
                    });
                }
                self.type_next(part, ty, goal, at);
                Ok(Outcome::On)
            }
            Step::Label => Ok(self.label_done(goal)),
            Step::Whole => Ok(self.unify(Ty(goal.b), goal.ty).into()),
            Step::Leave => {
                self.w.possible.parts.pop();
                Ok(Outcome::On)
            }
            Step::Second => {
                let (first, _) = self.w.pats.children(self.w.pats.rows[goal.a as usize]);
                let second = self.w.pats.lists[first + 1];
                self.type_whole(second, goal, at);
                Ok(Outcome::On)
            }
            Step::Or => Ok(self.or_done(goal, at)),
        }
    }

    /// `process_optional_label` (1714-1723): the pattern of an optional field
    /// written without `?` stands for `Some` of it, but a constructor of a
    /// counterexample is taken as it is (`is_from_parmatch`, 1332). O(1).
    fn optional_part(&mut self, word: u32, part: u32) -> u32 {
        let member = self.decls.members[(word & !FIELD_OPTIONAL) as usize];
        if member.flags & MEMBER_OPTIONAL == 0
            || word & FIELD_OPTIONAL != 0
            || self.w.pats.rows[part as usize].kind == PatKind::Construct
        {
            return part;
        }
        self.implicit_some(part, Ty(NONE), NONE)
    }

    /// Put the goal of typing `pat` against `ty` first, with `goal`'s mode and
    /// depth. O(1).
    fn type_next(&mut self, pat: u32, ty: Ty, goal: Goal, at: &mut At) {
        at.goal = self.w.possible.goal(Goal {
            step: Step::Type,
            a: pat,
            b: NONE,
            ty,
            next: at.goal,
            ..goal
        });
    }

    /// A part of an or-pattern typed whole, before the goal `at.goal`. O(1).
    fn type_whole(&mut self, part: u32, goal: Goal, at: &mut At) {
        self.w.possible.parts.push(Part {
            goal: at.goal,
            typed: at.typed,
        });
        at.goal = self.w.possible.goal(Goal {
            step: Step::Leave,
            next: at.goal,
            ..goal
        });
        let goal = Goal {
            mode: Mode::InsideOr,
            ..goal
        };
        self.type_next(part, goal.ty, goal, at);
    }

    /// The parts of row `pat` are typed: their pool indices are the last of the
    /// chain, the last part first. A row like it is pushed with them. O(parts),
    /// no step.
    fn take_parts(&mut self, pat: u32, ty: Ty, at: &mut At) {
        let pats = &mut self.w.pats;
        let row = pats.rows[pat as usize];
        let (first, len) = pats.children(row);
        let words = match row.kind {
            PatKind::Record => 2,
            PatKind::Dict => 3,
            _ => 1,
        };
        if row.len == LONG {
            pats.lists.push(len as u32);
        }
        let start = pats.lists.len();
        // The variable of `...rest` is behind the fields.
        let rest = usize::from(row.flags & REST != 0);
        pats.lists
            .extend_from_within(first..first + len * words + rest);
        for part in (0..len).rev() {
            let done = self.w.possible.done[at.typed as usize];
            pats.lists[start + part * words + words - 1] = done.pat;
            at.typed = done.before;
        }
        let row = Pat {
            // Its row is a new one, which no tag is taken from (1651-1654).
            flags: row.flags & !TAGGED,
            first: if len + rest == 0 { NONE } else { start as u32 },
            ty,
            ..row
        };
        self.push_typed(row, at);
    }

    /// O(1): a row without a place, typed.
    fn push_typed(&mut self, row: Pat, at: &mut At) {
        let pat = self.w.pats.push(row, NONE);
        at.typed = self.w.possible.typed(pat, at.typed);
    }

    /// `type_pat_aux` of a pattern as `Conv.conv` gives it (1353-1922).
    fn type_again(&mut self, goal: Goal, at: &mut At) -> Result<Outcome, Stop> {
        let row = self.w.pats.rows[goal.a as usize];
        let (first, len) = self.w.pats.children(row);
        let ty = goal.ty;
        // `mode'` (1358).
        let below = Goal {
            mode: match goal.mode {
                Mode::SplittingOr => Mode::Normal,
                mode => mode,
            },
            ..goal
        };
        match row.kind {
            PatKind::Alias => {
                // The same pattern, not one below it.
                if at.case == goal.a {
                    at.case = row.first;
                }
                self.type_next(row.first, ty, goal, at);
                Ok(Outcome::On)
            }
            PatKind::Any | PatKind::Var => {
                if goal.explode > 0
                    && let Some((pat, parts)) = self.pattern_of_type(ty)?
                {
                    if goal.mode == Mode::InsideOr {
                        return Ok(Outcome::Drop);
                    }
                    // 1378-1382.
                    let below = Goal {
                        explode: goal.explode - if parts { 5 } else { 1 },
                        ..below
                    };
                    self.type_next(pat, ty, below, at);
                    return Ok(Outcome::On);
                }
                let row = Pat {
                    kind: PatKind::Any,
                    a: NONE,
                    ty,
                    ..row
                };
                self.push_typed(row, at);
                Ok(Outcome::On)
            }
            PatKind::Constant | PatKind::Interval => {
                let low = self.w.pats.constants[row.a as usize];
                let type_index = match row.kind {
                    PatKind::Constant => constant_index(low),
                    _ => match (low, self.w.pats.constants[row.first as usize]) {
                        (PatConstant::Char(_), PatConstant::Char(_)) => constant_index(low),
                        _ => constant_index(PatConstant::Int(0)),
                    },
                };
                if self.constant_type(type_index, ty).is_err() {
                    return Ok(Outcome::Fail);
                }
                self.push_typed(Pat { ty, ..row }, at);
                Ok(Outcome::On)
            }
            PatKind::Tuple | PatKind::Array | PatKind::Construct => {
                let slots = self.w.values.len();
                let level = self.annot.c.g.level;
                let stated = row.kind == PatKind::Construct
                    && self.decls.members[row.a as usize].flags & MEMBER_RESULT != 0;
                // 1553: an or-pattern with one is split.
                if stated && goal.mode == Mode::InsideOr {
                    return Ok(Outcome::Drop);
                }
                if stated && self.node_of(at.matched).level < at.level {
                    at.again = true;
                    return Ok(Outcome::Fail);
                }
                let typed = match row.kind {
                    PatKind::Tuple => self.tuple_types(len, ty, level),
                    PatKind::Array => match self.element_type(ARRAY, ty, level) {
                        Ok(element) => {
                            self.w.values.resize(slots + len, element.0);
                            Ok(())
                        }
                        Err(clash) => Err(clash),
                    },
                    _ => {
                        self.warn_again(row.a, &[first, len], at.case == goal.a);
                        if stated {
                            self.stated_again(row.a, ty, at.level)
                        } else {
                            self.construct_types(row.a, ty).map(|_ty| ())
                        }
                    }
                };
                if typed.is_ok() {
                    at.goal = self.w.possible.goal(Goal {
                        step: Step::Row,
                        next: at.goal,
                        ..goal
                    });
                    // The first part is typed first, so it is put in front last.
                    for part in (0..len).rev() {
                        let pat = self.w.pats.lists[first + part];
                        let ty = Ty(self.w.values[slots + part]);
                        self.type_next(pat, ty, below, at);
                    }
                }
                self.w.values.truncate(slots);
                Ok(typed.into())
            }
            PatKind::Record => {
                // 1704-1710.
                let known = match self.concrete(ty) {
                    Some(known) => self.members_of(known.declaration).kind == RECORD,
                    None => false,
                };
                let record = match known {
                    true => ty,
                    false => variable(&mut self.annot.c.g),
                };
                at.goal = self.w.possible.goal(Goal {
                    step: Step::Row,
                    next: at.goal,
                    ..goal
                });
                at.goal = self.w.possible.goal(Goal {
                    step: Step::Whole,
                    b: record.0,
                    next: at.goal,
                    ..goal
                });
                for field in (0..len).rev() {
                    at.goal = self.w.possible.goal(Goal {
                        step: Step::Field,
                        a: (first + 2 * field) as u32,
                        b: record.0,
                        next: at.goal,
                        ..below
                    });
                }
                Ok(Outcome::On)
            }
            PatKind::Or => {
                self.or_again(goal, first, at);
                Ok(Outcome::On)
            }
            PatKind::Variant => {
                let mut payload = match len {
                    0 => Ty(NONE),
                    _ => variable(&mut self.annot.c.g),
                };
                let indexes = &mut self.w.pats.indexes;
                // `Parmatch.some_other_tag` is of every row (1645).
                if row.a == SOME_OTHER_TAG {
                } else if let Some(known) =
                    self.annot
                        .c
                        .known_tag(&mut Declines, indexes, (row.a, payload), ty)
                {
                    payload = known;
                } else {
                    let tag = self.annot.c.matched_tag_row(row.a, payload);
                    if self.unify(tag, ty).is_err() {
                        return Ok(Outcome::Fail);
                    }
                }
                at.goal = self.w.possible.goal(Goal {
                    step: Step::Row,
                    next: at.goal,
                    ..goal
                });
                if len != 0 {
                    let part = self.w.pats.lists[first];
                    self.type_next(part, payload, below, at);
                }
                Ok(Outcome::On)
            }
            PatKind::Dict => {
                // 1677-1692. The keys differ: those of a counterexample are the
                // labels of the match.
                let value = variable(&mut self.annot.c.g);
                let option = constructor(&mut self.annot.c.g, OPTION, &[value]);
                let dict = constructor(&mut self.annot.c.g, DICT, &[value]);
                for (step, b) in [(Step::Row, NONE), (Step::Whole, dict.0)] {
                    at.goal = self.w.possible.goal(Goal {
                        step,
                        b,
                        next: at.goal,
                        ..goal
                    });
                }
                for entry in (0..len).rev() {
                    let word = first + 3 * entry;
                    let [optional, part] =
                        [self.w.pats.lists[word + 1], self.w.pats.lists[word + 2]];
                    // `is_from_parmatch` (1326): only a constructor is known to
                    // be the option itself.
                    let kind = self.w.pats.rows[self.converted(part) as usize].kind;
                    let part = match optional == 0 && kind != PatKind::Construct {
                        true => self.implicit_some(part, option, NONE),
                        false => part,
                    };
                    self.type_next(part, option, below, at);
                }
                Ok(Outcome::On)
            }
        }
    }

    /// A constructor that states its result (1561-1599), in the arm of the attempt, which
    /// begins with the first one. OCaml gives every match that is checked the scope of one
    /// (`init_env`, 4817-4825); a match on a GADT has it already. (R6c)
    #[inline(never)]
    fn stated_again(&mut self, member: u32, ty: Ty, level: u32) -> Result<(), Clash> {
        let c = &mut *self.annot.c;
        if !c.in_arm() {
            c.begin_arm();
            if !c.in_scope_of(level) {
                c.enter_instance_scope(level);
            }
        }
        self.stated_head(member, ty)?;
        self.stated_types(member, ty, false)
    }

    /// The pattern `Conv.conv` makes of `pat`: the one under any `as`. 1 step an
    /// `as`.
    fn converted(&self, mut pat: u32) -> u32 {
        loop {
            let row = self.w.pats.rows[pat as usize];
            if row.kind != PatKind::Alias {
                return pat;
            }
            #[cfg(test)]
            super::steps::tick();
            pat = row.first;
        }
    }

    /// What constructor `member` with the parts `[first, len]` reports each time it is
    /// typed (1559, 1579-1583); of the `case` itself only its literal. O(1), and the `as` around a part.
    fn warn_again(&mut self, member: u32, &[first, len]: &[usize; 2], case: bool) {
        let flags = self.decls.members[member as usize].flags;
        if flags & (MEMBER_WARNS | MEMBER_LITERAL) == 0 {
            return;
        }
        if !case {
            let owner = self.owner(member).0;
            self.warn_deprecated(member, owner, NONE);
        }
        if flags & MEMBER_LITERAL != 0 && len == 1 {
            let pats = &self.w.pats;
            let mut part = pats.rows[pats.lists[first] as usize];
            while part.kind == PatKind::Alias {
                part = pats.rows[part.first as usize];
            }
            if part.kind == PatKind::Constant {
                self.annot
                    .scopes
                    .warn(WarningKind::FragileLiteral, NONE, NONE, 0);
            }
        }
    }

    /// `Ppat_or` (1783-1818). Split when the mode says so; else typed whole, under a
    /// speculation when it can still be split.
    fn or_again(&mut self, goal: Goal, first: usize, at: &mut At) {
        match goal.mode {
            Mode::SplitOr | Mode::SplittingOr => self.split(goal, first, at),
            Mode::Normal | Mode::InsideOr => {
                if goal.mode == Mode::Normal {
                    // `save_state`, for `Need_backtrack`; an error goes on to
                    // the choice before.
                    self.choose(NONE, at);
                }
                for step in [Step::Or, Step::Second] {
                    at.goal = self.w.possible.goal(Goal {
                        step,
                        next: at.goal,
                        ..goal
                    });
                }
                let part = self.w.pats.lists[first];
                self.type_whole(part, goal, at);
            }
        }
    }

    /// 1812-1818: the first part, and when it or anything after it fails the
    /// second.
    fn split(&mut self, goal: Goal, first: usize, at: &mut At) {
        let [left, right] = [self.w.pats.lists[first], self.w.pats.lists[first + 1]];
        let goal = Goal {
            mode: match goal.mode {
                Mode::SplitOr => Mode::SplitOr,
                _ => Mode::SplittingOr,
            },
            ..goal
        };
        let after = at.goal;
        self.type_next(right, goal.ty, goal, at);
        self.choose(at.goal, at);
        at.goal = after;
        self.type_next(left, goal.ty, goal, at);
    }

    /// Both parts of an or-pattern were typed whole (1786-1809). A part that was
    /// dropped leaves the other alone, and what it unified stays; with both
    /// dropped the or-pattern is split, or the part it stands in is dropped.
    fn or_done(&mut self, goal: Goal, at: &mut At) -> Outcome {
        let right = self.w.possible.done[at.typed as usize];
        let left = self.w.possible.done[right.before as usize];
        let split = goal.mode == Mode::Normal;
        let pat = match (left.pat, right.pat) {
            (NONE, NONE) if !split => return Outcome::Drop,
            (NONE, NONE) => {
                // `goal` and those after it were made before the choice, or right
                // after it.
                let (first, _) = self.w.pats.children(self.w.pats.rows[goal.a as usize]);
                let (_, typed) = self.undo().expect("the or-pattern's");
                at.goal = goal.next;
                at.typed = typed;
                self.split(goal, first, at);
                return Outcome::On;
            }
            (only, NONE) | (NONE, only) => only,
            (left, right) => {
                let first = self.w.pats.lists.len() as u32;
                self.w.pats.lists.extend_from_slice(&[left, right]);
                let row = self.w.pats.rows[goal.a as usize];
                let row = Pat {
                    first,
                    ty: goal.ty,
                    ..row
                };
                self.w.pats.push(row, NONE)
            }
        };
        if split {
            // Nothing is split in a part typed whole: the newest is its own.
            let own = self.w.possible.choices.pop().expect("the or-pattern's");
            self.annot.c.g.keep(own.token);
        }
        at.typed = self.w.possible.typed(pat, left.before);
        Outcome::On
    }

    /// 1734-1743, for the pattern of a polymorphic label.
    fn label_done(&mut self, goal: Goal) -> Outcome {
        let c = &mut *self.annot.c;
        c.g.end_def();
        c.generalize(goal.ty);
        let vars = goal.a as usize..(goal.a + goal.b) as usize;
        for &var in &self.w.possible.vars[vars.clone()] {
            c.generalize(var);
        }
        for at in vars {
            let node = self.head_of(self.w.possible.vars[at]);
            if node.tag() != VAR || node.level != GENERIC {
                return Outcome::Fail;
            }
        }
        Outcome::On
    }

    /// `ppat_of_type` (compiler/ml/parmatch.ml:1000-1030, 2074): what `_` is split
    /// into, a row for the caller, and whether that is an or-pattern: the
    /// constructors of a variant with one, the labels of a record, the parts of
    /// a tuple. `None` leaves it as it is.
    ///
    /// A variant of which every constructor says its result (2 or more) is an
    /// or-pattern of them (`orify_many`). (R6c)
    ///
    /// O(members) and no step; the members of a type of another unit are
    /// translated.
    fn pattern_of_type(&mut self, ty: Ty) -> Result<Option<(u32, bool)>, Stop> {
        let node = self.head_of(ty);
        let any = Pat {
            kind: PatKind::Any,
            flags: 0,
            len: 0,
            a: NONE,
            first: NONE,
            ty: Ty(NONE),
        };
        let (kind, a, count) = match node.tag() {
            TUPLE if node.head & super::segment::EXTENDED == 0 => {
                (PatKind::Tuple, NONE, node.arity())
            }
            CONSTR => {
                let run = self.members_of(node.a);
                match run.kind {
                    VARIANT if run.len == 0 => return Ok(None),
                    VARIANT if run.len == 1 => {
                        let member = self.member(node.a, 0)?;
                        let flags = self.decls.members[member as usize].flags;
                        (PatKind::Construct, member, flags >> MEMBER_ARGS_SHIFT)
                    }
                    VARIANT => {
                        // `List.for_all (cd_res <> None)`.
                        for position in 0..run.len {
                            let member = match self.member(node.a, position) {
                                Err(Stop::Declined(Declined::InlineRecord))
                                    if !self.decls.row_of(node.a).states_results() =>
                                {
                                    return Ok(None);
                                }
                                member => member?,
                            };
                            if self.decls.members[member as usize].flags & MEMBER_RESULT == 0 {
                                return Ok(None);
                            }
                        }
                        return self.any_of(node.a, run.len).map(Some);
                    }
                    RECORD => (PatKind::Record, NONE, run.len),
                    _ => return Ok(None),
                }
            }
            _ => return Ok(None),
        };
        let part = match count {
            0 => NONE,
            _ => self.w.pats.push(any, NONE),
        };
        let slots = self.w.values.len();
        for position in 0..count {
            if kind == PatKind::Record {
                let member = self.member(node.a, position)?;
                self.w.values.push(member);
            }
            self.w.values.push(part);
        }
        let lists = &mut self.w.pats.lists;
        if count >= u32::from(LONG) {
            lists.push(count);
        }
        let first = lists.len() as u32;
        lists.extend_from_slice(&self.w.values[slots..]);
        self.w.values.truncate(slots);
        let row = Pat {
            kind,
            len: count.min(u32::from(LONG)) as u16,
            a,
            first: if count == 0 { NONE } else { first },
            ..any
        };
        Ok(Some((self.w.pats.push(row, NONE), false)))
    }

    /// The or-pattern of the `count` constructors of the type `owner`, each of `_`s, the
    /// first outermost. `count` members, no step.
    fn any_of(&mut self, owner: u32, count: u32) -> Result<(u32, bool), Stop> {
        let row = |kind, len, a, first| Pat {
            kind,
            flags: 0,
            len,
            a,
            first,
            ty: Ty(NONE),
        };
        let any = self.w.pats.push(row(PatKind::Any, 0, NONE, NONE), NONE);
        let mut whole = NONE;
        for position in (0..count).rev() {
            let member = self.member(owner, position)?;
            let arity = self.decls.members[member as usize].flags >> MEMBER_ARGS_SHIFT;
            let lists = &mut self.w.pats.lists;
            if arity >= u32::from(LONG) {
                lists.push(arity);
            }
            let first = if arity == 0 { NONE } else { lists.len() as u32 };
            lists.extend(std::iter::repeat_n(any, arity as usize));
            let len = arity.min(u32::from(LONG)) as u16;
            let one = row(PatKind::Construct, len, member, first);
            let one = self.w.pats.push(one, NONE);
            whole = match whole {
                NONE => one,
                others => {
                    let first = self.w.pats.lists.len() as u32;
                    self.w.pats.lists.extend_from_slice(&[one, others]);
                    self.w.pats.push(row(PatKind::Or, 2, NONE, first), NONE)
                }
            };
        }
        Ok((whole, true))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<Goal>(), 20);
        assert_eq!(std::mem::size_of::<Typed>(), 8);
        assert_eq!(std::mem::size_of::<Part>(), 8);
    }
}
