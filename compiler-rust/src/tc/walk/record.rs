//! Records: built, copied with changes, read and assigned (CHECKER_REWRITE.md
//! 10.22, decisions 96, 99 and 100). (R5b-2)

use super::super::decl::{MEMBER_MUTABLE, MEMBER_OPTIONAL, RECORD, predefined_index, variable};
use super::super::expand::ExpandMode;
use super::super::graph::{CONSTR, GENERIC, NONE, Node, Speculation, TUPLE, Ty, VAR};
use super::super::members::Concrete;
use super::super::pattern::{FIELD_OPTIONAL, constructor};
use super::super::scope::{
    ARMED_IGNORED, ARMED_MATCH, ARMED_OPEN, Binder, BinderKind, WarningKind,
};
use super::super::segment::EXTENDED;
use super::super::unify::{Clash, GADT_LOCAL};
use super::super::{Declined, Stop};
use super::{
    ErrorKind, Flow, FrameKind, NONEXPANSIVE, RECORD_ALLOWED, RECORD_REQUIRED, Typed, Walk, Walker,
};
use crate::parse_arena::{ExprIdx, LidentIdx};
use crate::parser::ast::{ExpressionDesc, ExpressionRecordField, Loc};

const DICT: u32 = predefined_index("dict");
const UNIT: u32 = predefined_index("unit");

// The slots of the frame of a record and of an assignment.
/// The flags of the answer so far.
const FLAGS: usize = 0;
/// The bit of [`FLAGS`]: what is spread is expansive. A spread whose every field is
/// written too is dropped (compiler/ml/typecore.ml:3172-3177), and then it is not.
const SPREAD_EXPANSIVE: u32 = 2;
/// The type of the record.
const RECORD_TYPE: usize = 1;
/// The type of the field being typed.
const FIELD: usize = 2;
/// The type of the record that is spread, or of the one assigned; else
/// [`NONE`].
const SOURCE: usize = 3;
/// [`Attempt`].
const ATTEMPT: usize = 4;
/// `WalkState::again_at` as it was before the field's second attempt.
const AGAIN: usize = 5;
/// Two a field, in the order of the declaration: the member with
/// [`FIELD_OPTIONAL`], and its place among the fields written.
const FIELDS: usize = 6;

/// How often the value of a field is being typed (compiler/ml/typecore.ml:
/// 4327-4357), kept in slot [`ATTEMPT`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
enum Attempt {
    /// Once: the field's type is not polymorphic.
    Only,
    /// A speculation is open, which [`Attempt::Second`] begins by undoing.
    First,
    /// Without its type.
    Second,
}

impl Attempt {
    fn of(slot: u32) -> Attempt {
        match slot {
            0 => Attempt::Only,
            1 => Attempt::First,
            _ => Attempt::Second,
        }
    }
}

/// The first attempt at the value of a polymorphic field: what takes it back,
/// and what tells whether another would answer the same.
pub struct FirstAttempt {
    token: Speculation,
    /// The lengths of `Scopes::{binders, warnings, armed}` when it began.
    binders: u32,
    warnings: u32,
    armed: u32,
    /// `WalkState::outside` then.
    outside: u32,
}

/// The values of polymorphic fields whose first attempt failed inside the first
/// attempt of an outer one, so that they are typed again (decision 100).
///
/// A field in a field, d deep, would be typed 2^d times, as OCaml does: each first
/// attempt that fails is made again in both attempts of the one around it. The
/// second time a value is met here its first attempt is not made: what it
/// reported is reported again, and the second begins. That is right when the first
/// read nothing that can have changed since: the field's type is closed, for the
/// record has no parameters, and each value from outside it that was used has a type
/// that is settled (`Checker::settled`) and was when the outermost attempt began: a
/// type that an outer attempt gave a parameter is gone with that attempt. So is
/// that of a value the outer attempt bound. The type variables of an annotation count as values from outside. Any other
/// value is typed again, at most [`REPEATS`] times.
#[derive(Default)]
pub struct Repeats {
    /// By `ExprIdx`: a row, or [`NONE`]. Only as long as such a value needs.
    by_value: Vec<u32>,
    rows: Vec<Repeat>,
    /// The rows of warnings reported again.
    reported: u32,
    /// By node: the outermost attempt, by number, in which it was written, as far as
    /// `Graph::trail` was read. Kept for the worker.
    changed: Vec<u32>,
    outermost: u32,
    read: usize,
}

#[derive(Clone, Copy)]
struct Repeat {
    member: u32,
    /// Its answer stands.
    alone: bool,
    count: u32,
    /// What the first attempt left in `Scopes::warnings` and `Scopes::armed`.
    warnings: [u32; 2],
    armed: [u32; 2],
}

/// How often one value is typed again. OCaml has no limit, and takes twice the time
/// for one field more; a unit past it declines.
const REPEATS: u32 = 64;
/// How many warnings are reported again in a unit: OCaml reports each 2^d times.
const REPORTED: u32 = 1 << 16;

impl Repeats {
    /// O(1) a pool.
    pub fn reset(&mut self) {
        let Repeats {
            by_value,
            rows,
            reported,
            changed: _,
            outermost: _,
            read,
        } = self;
        by_value.clear();
        rows.clear();
        *reported = 0;
        *read = 0;
    }
}

impl<'a> Walker<'a> {
    // ----- `{l: e, ..}` and `{...e, l: e, ..}` -----

    /// `Pexp_record` (compiler/ml/typecore.ml:3017-3105) up to its first field, or
    /// to the record that is spread.
    pub(super) fn enter_record(
        &mut self,
        node: ExprIdx,
        spread: Option<ExprIdx>,
        walk: Walk,
    ) -> Result<Flow, Stop> {
        let (fields, _) = self.record_of(node);
        let loc = self.location(node);
        if !fields.is_empty() && walk.expected.0 != NONE {
            self.no_record_on_dict(walk.expected, loc)?;
        }
        self.push_frame(node, FrameKind::Record, walk);
        self.w.values.extend_from_slice(&[
            NONEXPANSIVE,
            NONE,
            NONE,
            NONE,
            Attempt::Only as u32,
            NONE,
        ]);
        match spread {
            Some(source) => {
                let record = walk.flags & (RECORD_ALLOWED | RECORD_REQUIRED);
                Ok(self.child(source, walk.infer().with(record)))
            }
            None => self.choose_labels(node, true),
        }
    }

    /// The fields of a record expression and what it spreads. O(1).
    fn record_of(&self, node: ExprIdx) -> (&'a [ExpressionRecordField], Option<ExprIdx>) {
        let arena = self.annot.arena;
        match &arena.get_expanded_expr(node).pexp_desc {
            ExpressionDesc::Pexp_record((fields, spread)) => {
                (arena.expr_field_list(*fields), *spread)
            }
            _ => unreachable!("a record"),
        }
    }

    /// `extract_concrete_record` (420-424). [`Walker::concrete`].
    fn record_type(&mut self, ty: Ty) -> Option<Concrete> {
        if ty.0 == NONE {
            return None;
        }
        let known = self.concrete(ty)?;
        (self.members_of(known.declaration).kind == RECORD).then_some(known)
    }

    /// The record's type and labels (3019-3024, 3108-3130), then the first field.
    /// [`Walker::labels`] and a sort.
    fn choose_labels(&mut self, node: ExprIdx, closed: bool) -> Result<Flow, Stop> {
        let (fields, _) = self.record_of(node);
        let loc = self.location(node);
        let frame = *self.w.frames.last().expect("a frame is open");
        let base = frame.base as usize;
        let source = Ty(self.w.values[base + SOURCE]);
        let mut known = self.record_type(frame.walk.expected);
        let mut record = frame.walk.expected;
        if known.is_none() {
            known = self.record_type(source);
            record = match known {
                // A new instance of the type: a field may change its
                // parameters (3123-3129).
                Some(known) => self.unknown_instance(known.declaration),
                None => variable(&mut self.annot.c.g),
            };
        }
        self.w.values[base + RECORD_TYPE] = record.0;
        if fields.is_empty() {
            return self.empty_record(node, known);
        }
        self.labels(fields.iter().map(|field| field.lid), known, closed, loc)?;
        self.sort_labels();
        for at in (base + FIELDS..self.w.values.len()).step_by(2) {
            if fields[self.w.values[at + 1] as usize].opt {
                self.w.values[at] |= FIELD_OPTIONAL;
            }
        }
        self.next_written(fields)
    }

    /// The type `type_index` of new variables at the current level, generic but for
    /// those (`generalize_structure`, 3127), so that each field meets a copy: one
    /// written as `M.l` does not give the record the spelling of `M`. O(arity).
    fn unknown_instance(&mut self, type_index: u32) -> Ty {
        let c = &mut *self.annot.c;
        let arity = c.types.info(type_index).arity as usize;
        let mut arguments = std::mem::take(&mut self.decls.uses.copies);
        arguments.clear();
        for _ in 0..arity {
            arguments.push(variable(&mut c.g));
        }
        let ty = constructor(&mut c.g, type_index, &arguments);
        c.g.nodes[ty.0 as usize].level = GENERIC;
        self.decls.uses.copies = arguments;
        ty
    }

    /// `{}` (3049-3068): of a known record without a mandatory label.
    fn empty_record(&mut self, node: ExprIdx, known: Option<Concrete>) -> Result<Flow, Stop> {
        let loc = self.location(node);
        let Some(known) = known else {
            return Err(self.refuse(ErrorKind::EmptyRecordLiteral, loc, NONE));
        };
        let labels = self.all_labels(known.declaration);
        if labels.mandatory != 0 {
            return Err(self.refuse(ErrorKind::LabelsMissing, loc, NONE));
        }
        let frame = self.pop_frame();
        let ty = self.instance_of(frame.walk.expected);
        let flags = if labels.mutable { 0 } else { NONEXPANSIVE };
        Ok(self.done(node, Typed { ty, flags }, known.declaration))
    }

    /// The field of the innermost frame's state, a record's, or its end.
    fn next_written(&mut self, fields: &'a [ExpressionRecordField]) -> Result<Flow, Stop> {
        let frame = *self.w.frames.last().expect("a frame is open");
        let slot = frame.base as usize + FIELDS + 2 * frame.state as usize;
        let Some(&written) = self.w.values.get(slot + 1) else {
            return self.leave_record(frame.node, fields);
        };
        let field = &fields[written as usize];
        // `process_optional_label` (2609-2623).
        let member = self.w.values[slot] & !FIELD_OPTIONAL;
        let optional = self.decls.members[member as usize].flags & MEMBER_OPTIONAL != 0;
        if field.opt && !optional {
            let loc = self.location(field.expr);
            return Err(self.refuse(ErrorKind::FieldNotOptional, loc, member));
        }
        let some = optional && !field.opt;
        self.enter_value(member, &field.lid, field.expr, true, some)
    }

    /// `type_label_exp` (4304-4342) up to the value: `create` is false for an
    /// assignment, `some` when the value stands in a `Some` nobody wrote.
    ///
    /// The value of a polymorphic field is typed under a speculation, one level
    /// up. One instance of the label and one unification.
    fn enter_value(
        &mut self,
        member: u32,
        lid: &Loc<LidentIdx>,
        value: ExprIdx,
        create: bool,
        some: bool,
    ) -> Result<Flow, Stop> {
        let frame = *self.w.frames.last().expect("a frame is open");
        let base = frame.base as usize;
        let vars = self.w.values.len();
        let record = Ty(self.w.values[base + RECORD_TYPE]);
        let name = self.decls.members[member as usize].name;
        let typed = if self.annot.c.gadt & GADT_LOCAL != 0 {
            self.separate_label_types(member, record)
        } else {
            let record = self.instance_of(record);
            self.label_types(true, member, record)
        };
        let ty =
            typed.map_err(|_clash| self.refuse(ErrorKind::LabelMismatch, lid.loc.0, name.0))?;
        let (owner, _) = self.owner(member);
        if create && self.members_of(owner).private {
            let loc = self.location(frame.node);
            return Err(self.refuse(ErrorKind::PrivateType, loc, NONE));
        }
        let expected = match some {
            true => {
                let loc = self.location(value);
                let ty = self.instance_of(ty);
                self.option_payload(ty, ErrorKind::ExprTypeClash, loc)?
            }
            false => ty,
        };
        self.w.values[base + FIELD] = expected.0;
        if self.w.values.len() == vars {
            self.w.values[base + ATTEMPT] = Attempt::Only as u32;
        } else if self.repeats(member, value)? {
            return Ok(self.second_attempt(base, value));
        } else {
            self.w.values[base + ATTEMPT] = Attempt::First as u32;
            let token = self.annot.c.g.speculate();
            if self.w.speculations.is_empty() {
                self.w.repeats.outermost += 1;
                self.w.repeats.read = token.mark as usize;
            }
            let scopes = &*self.annot.scopes;
            self.w.speculations.push(FirstAttempt {
                token,
                binders: scopes.binders.len(),
                warnings: scopes.warnings.len() as u32,
                armed: scopes.armed.len() as u32,
                outside: std::mem::replace(&mut self.w.outside, NONE),
            });
        }
        Ok(self.child(value, frame.walk.expect(expected)))
    }

    /// [`Walker::label_types`] for a value under the equations of a match (`separate`,
    /// 4305-4323): the label's type is generic but for its variables, so that the value
    /// meets a copy. As `Walker::separate_construct_types`. (R6c)
    fn separate_label_types(&mut self, member: u32, record: Ty) -> Result<Ty, Clash> {
        let row = self.decls.members[member as usize];
        let argument = self.decls.types[row.types as usize];
        let mut vars = std::mem::take(&mut self.decls.uses.copies);
        vars.clear();
        let c = &mut *self.annot.c;
        for _ in 0..3 {
            c.g.begin_def();
        }
        let (argument, result) = c.instance_label(true, argument, row.result, &mut vars);
        c.g.end_def();
        c.generalize_structure(argument, c.g.level);
        c.generalize_structure(result, c.g.level);
        let own = c.copy(result);
        let record = c.copy_in(record);
        let unified = self.unify(own, record);
        let c = &mut *self.annot.c;
        let argument = c.copy(argument);
        c.g.end_def();
        c.generalize_structure(argument, c.g.level);
        if vars.is_empty() {
            c.g.end_def();
        }
        self.w.values.extend(vars.iter().map(|ty| ty.0));
        self.decls.uses.copies = vars;
        unified.map(|()| argument)
    }

    /// A use of `binder`, whose type is `ty`, in a first attempt inside another
    /// ([`Repeats`]).
    /// `Checker::settled` of its type when it is older than those before, and 1 step
    /// a node written since the last such use.
    pub fn used_in_first_attempt(&mut self, binder: Binder, ty: Ty) {
        if binder.0 >= self.w.outside {
            return;
        }
        if binder.0 >= self.w.speculations[0].binders {
            // Made in the outermost attempt: its type can be a copy of one that
            // the attempt gave, which no link tells.
            self.w.outside = binder.0;
            return;
        }
        let c = &mut *self.annot.c;
        let Repeats {
            changed,
            outermost,
            read,
            ..
        } = &mut self.w.repeats;
        changed.resize(changed.len().max(c.g.nodes.len()), 0);
        for change in &c.g.trail[*read..] {
            #[cfg(test)]
            super::super::steps::tick();
            changed[change.ty.0 as usize] = *outermost;
        }
        *read = c.g.trail.len();
        if !c.settled(ty, |ty| changed[ty.0 as usize] == *outermost) {
            self.w.outside = binder.0;
        }
    }

    /// The writes of an attempt are undone. O(1) and the undoing.
    fn take_back(&mut self, attempt: FirstAttempt) {
        self.annot.c.restore(attempt.token);
        let written = self.annot.c.g.trail.len();
        self.w.repeats.read = self.w.repeats.read.min(written);
    }

    /// The value of the field is typed without its type, one level up. O(1).
    fn second_attempt(&mut self, base: usize, value: ExprIdx) -> Flow {
        self.w.values[base + ATTEMPT] = Attempt::Second as u32;
        self.w.values[base + AGAIN] = self.w.again_at;
        self.w.again_at = self.location(value);
        let walk = self.w.frames.last().expect("a frame is open").walk;
        self.child(value, walk.infer())
    }

    /// Whether the first attempt at `value` for the label `member` failed before and
    /// would again ([`Repeats`]): then what it reported is reported again. 1 step a
    /// row reported.
    fn repeats(&mut self, member: u32, value: ExprIdx) -> Result<bool, Stop> {
        let row = self.w.repeats.by_value.get(value.0 as usize).copied();
        let Some(row) = row.filter(|&row| row != NONE) else {
            return Ok(false);
        };
        let row = &mut self.w.repeats.rows[row as usize];
        if !row.alone || row.member != member {
            row.count += 1;
            return match row.count > REPEATS {
                true => Err(Stop::Declined(Declined::RepeatedField)),
                false => Ok(false),
            };
        }
        let Repeat {
            warnings, armed, ..
        } = *row;
        self.w.repeats.reported += warnings[1] - warnings[0] + armed[1] - armed[0];
        if self.w.repeats.reported > REPORTED {
            return Err(Stop::Declined(Declined::RepeatedField));
        }
        let scopes = &mut *self.annot.scopes;
        for at in warnings[0]..warnings[1] {
            #[cfg(test)]
            super::super::steps::tick();
            let warning = scopes.warnings[at as usize];
            scopes.warnings.push(warning);
        }
        for at in armed[0]..armed[1] {
            #[cfg(test)]
            super::super::steps::tick();
            let entry = scopes.armed[at as usize];
            // A pattern typed again arms nothing (`Walker::arm_variables`).
            if entry & (ARMED_OPEN | ARMED_MATCH | ARMED_IGNORED) != 0
                || scopes.binders.kind[entry as usize] == BinderKind::Let
            {
                scopes.warning_sets.arm(scopes.armed.len() as u32);
                scopes.armed.push(entry);
            }
        }
        Ok(true)
    }

    /// The first attempt at `value` failed with `attempt` taken off the list. When
    /// an outer first attempt is open, `value` can be met again. Amortized O(1).
    fn failed_once(&mut self, attempt: &FirstAttempt, member: u32, value: ExprIdx) {
        if self.w.speculations.is_empty() {
            return;
        }
        #[cfg(test)]
        if self.w.always_again {
            return;
        }
        let (owner, _) = self.owner(member);
        let closed = self.annot.c.types.info(owner).arity == 0;
        let scopes = &*self.annot.scopes;
        let Repeats { by_value, rows, .. } = &mut self.w.repeats;
        let at = value.0 as usize;
        if at >= by_value.len() {
            by_value.resize(at + 1, NONE);
        }
        if by_value[at] != NONE {
            return;
        }
        by_value[at] = rows.len() as u32;
        rows.push(Repeat {
            member,
            alone: closed && self.w.outside >= attempt.binders,
            count: 0,
            warnings: [attempt.warnings, scopes.warnings.len() as u32],
            armed: [attempt.armed, scopes.armed.len() as u32],
        });
    }

    /// `type_label_exp` of `member` after the value (4342-4359). `None` when the
    /// field is done; else the value is typed again without its type, which only
    /// a polymorphic field given an expansive value asks for (decision 100).
    /// `vars` is the slot of the first of its variables.
    ///
    /// O(1) for a field that is not polymorphic, else the walks over the value's
    /// type.
    fn leave_value(
        &mut self,
        base: usize,
        vars: usize,
        member: u32,
        value: ExprIdx,
        typed: Typed,
    ) -> Result<Option<Flow>, Stop> {
        self.w.values[base + FLAGS] &= typed.flags | SPREAD_EXPANSIVE;
        let attempt = Attempt::of(self.w.values[base + ATTEMPT]);
        if attempt == Attempt::Only {
            return Ok(None);
        }
        let loc = self.location(value);
        let expansive = typed.flags & NONEXPANSIVE == 0;
        self.annot.c.g.end_def();
        if expansive {
            self.annot.c.generalize_expansive(typed.ty);
        }
        if attempt == Attempt::Second {
            let ty = self.instance_of(Ty(self.w.values[base + FIELD]));
            // A clash is reported as the first attempt's error, which has the
            // place and the kind of this one.
            if self.unify(typed.ty, ty).is_err() || !self.stay_general(vars) {
                return Err(self.refuse(ErrorKind::LessGeneral, loc, NONE));
            }
            self.w.again_at = self.w.values[base + AGAIN];
        } else {
            let general = self.stay_general(vars);
            let attempt = self.w.speculations.pop().expect("the first attempt's");
            if !general {
                self.failed_once(&attempt, member, value);
            }
            self.w.outside = self.w.outside.min(attempt.outside);
            if general {
                self.annot.c.g.keep(attempt.token);
            } else {
                self.take_back(attempt);
                self.w.values[base + ATTEMPT] = Attempt::Second as u32;
                if !expansive {
                    return Err(self.refuse(ErrorKind::LessGeneral, loc, NONE));
                }
                self.annot.c.g.begin_def();
                return Ok(Some(self.second_attempt(base, value)));
            }
        }
        self.w.values[base + ATTEMPT] = Attempt::Only as u32;
        self.w.values.truncate(vars);
        Ok(None)
    }

    /// `check_univars` (2249-2275) of the variables from slot `vars` on: each is
    /// still a variable of its own, and is universal from now on. One head
    /// expansion and one generalization each.
    pub(super) fn stay_general(&mut self, vars: usize) -> bool {
        let c = &mut *self.annot.c;
        for at in vars..self.w.values.len() {
            let var = Ty(self.w.values[at]);
            let head = c.expand_head(var, ExpandMode::Safe).unwrap_or(var);
            self.w.values[at] = c.g.repr(head).0;
        }
        let mut general = true;
        for &var in &self.w.values[vars..] {
            let var = Ty(var);
            c.generalize(var);
            let node = c.g.nodes[var.0 as usize];
            if node.tag() != VAR || node.level != GENERIC {
                general = false;
                continue;
            }
            let a = c.extras.univar(node.a);
            c.g.write(
                var,
                Node {
                    head: TUPLE | EXTENDED,
                    level: GENERIC,
                    a,
                    b: 0,
                },
            );
        }
        general
    }

    /// What is spread or the value of a field is typed.
    pub(super) fn resume_record(&mut self, frame: usize, child: Typed) -> Result<Flow, Stop> {
        let open = self.w.frames[frame];
        let base = open.base as usize;
        let (fields, spread) = self.record_of(open.node);
        if let Some(source) = spread
            && self.w.values[base + SOURCE] == NONE
        {
            self.w.values[base + SOURCE] = child.ty.0;
            self.w.values[base + FLAGS] = match child.flags & NONEXPANSIVE {
                0 => NONEXPANSIVE | SPREAD_EXPANSIVE,
                _ => NONEXPANSIVE,
            };
            let loc = self.location(open.node);
            // 3111, with the place of the whole.
            self.no_record_on_dict(child.ty, loc)?;
            debug_assert!(!self.record_of(open.node).0.is_empty(), "{source:?}");
            return self.choose_labels(open.node, false);
        }
        let slot = base + FIELDS + 2 * open.state as usize;
        let member = self.w.values[slot] & !FIELD_OPTIONAL;
        let value = fields[self.w.values[slot + 1] as usize].expr;
        let vars = base + FIELDS + 2 * fields.len();
        if let Some(again) = self.leave_value(base, vars, member, value, child)? {
            return Ok(again);
        }
        self.w.frames[frame].state += 1;
        self.next_written(fields)
    }

    /// The fields are typed (3035-3102, 3146-3190). O(fields) and no step, but for
    /// a spread [`Walker::unify_kept`].
    fn leave_record(
        &mut self,
        node: ExprIdx,
        fields: &'a [ExpressionRecordField],
    ) -> Result<Flow, Stop> {
        let frame = *self.w.frames.last().expect("a frame is open");
        let base = frame.base as usize;
        let loc = self.location(node);
        let record = Ty(self.w.values[base + RECORD_TYPE]);
        let whole = match frame.walk.expected.0 {
            NONE => self.instance_of(record),
            _ => self.instance_of(frame.walk.expected),
        };
        self.unify_exp(node, record, whole)?;
        // `check_duplicates` (2433-2446): at the second of them.
        let first = base + FIELDS;
        let mut mandatory = 0;
        let mut before = NONE;
        for at in 0..fields.len() {
            let slot = first + 2 * at;
            let member = self.w.values[slot] & !FIELD_OPTIONAL;
            let position = self.label_position(member);
            if std::mem::replace(&mut before, position) == position {
                let label = &fields[self.w.values[slot + 1] as usize];
                let name = self.decls.members[member as usize].name;
                return Err(self.refuse(ErrorKind::LabelMultiplyDefined, label.lid.loc.0, name.0));
            }
            let optional = self.decls.members[member as usize].flags & MEMBER_OPTIONAL != 0;
            mandatory += u32::from(!optional);
        }
        let (owner, _) = self.owner(self.w.values[first] & !FIELD_OPTIONAL);
        let labels = self.all_labels(owner);
        let (_, spread) = self.record_of(node);
        match spread {
            None if mandatory != labels.mandatory => {
                return Err(self.refuse(ErrorKind::LabelsMissing, loc, NONE));
            }
            None => {}
            Some(source) => {
                self.unify_kept(node, source, owner, whole)?;
                if fields.len() as u32 == self.members_of(owner).len {
                    self.warn(WarningKind::UselessSpread, loc, NONE);
                    self.w.values[base + FLAGS] &= !SPREAD_EXPANSIVE;
                }
            }
        }
        let mut flags = self.w.values[base + FLAGS];
        if labels.mutable || flags & SPREAD_EXPANSIVE != 0 {
            flags = 0;
        }
        let row = self.w.rows.fields.len() as u32;
        let written = self.w.values[first..first + 2 * fields.len()].iter();
        let written = written.map(|word| word & !FIELD_OPTIONAL);
        self.w.rows.fields.extend(written);
        self.pop_frame();
        Ok(self.done(node, Typed { ty: whole, flags }, row))
    }

    /// `unify_kept` (3150-3161) for each label of the type: the record spread has
    /// it, and a label that is not written has one type in both records.
    ///
    /// 1 step a label and one instance or two of it; a type without parameters
    /// has the same instance for every label, whose parts have no variable, so the
    /// first label that is not written says it all.
    fn unify_kept(
        &mut self,
        node: ExprIdx,
        source: ExprIdx,
        owner: u32,
        whole: Ty,
    ) -> Result<(), Stop> {
        let base = self.w.frames.last().expect("a frame is open").base as usize;
        let from = self.instance_of(Ty(self.w.values[base + SOURCE]));
        let same_instance = self.annot.c.types.info(owner).arity == 0;
        let mut slot = base + FIELDS;
        for position in 0..self.members_of(owner).len {
            #[cfg(test)]
            super::super::steps::tick();
            let member = self.member(owner, position)?;
            let (argument, record) = self.plain_label(member);
            if self.unify(from, record).is_err() {
                // `exp.exp_loc` (3156): not that of an annotation around it.
                let loc = self.typed_location(source);
                return Err(self.refuse(ErrorKind::ExprTypeClash, loc, NONE));
            }
            let written = self.w.values.get(slot).copied().unwrap_or(NONE);
            if written != NONE && self.label_position(written) == position {
                slot += 2;
                continue;
            }
            let (kept, record) = self.plain_label(member);
            self.unify_exp(node, argument, kept)?;
            self.unify_exp(node, whole, record)?;
            if same_instance {
                break;
            }
        }
        Ok(())
    }

    // ----- `e.l` and `e.l = e` -----

    /// `Pexp_field` (3196-3208) and `Pexp_setfield` (3209-3228): the record first,
    /// which may be an inline one (`recarg`, 4247).
    pub(super) fn enter_access(
        &mut self,
        node: ExprIdx,
        kind: FrameKind,
        record: ExprIdx,
        walk: Walk,
    ) -> Flow {
        self.push_frame(node, kind, walk);
        self.child(record, walk.infer().with(RECORD_ALLOWED))
    }

    /// `type_label_access` (4246-4274) after the record. [`Walker::label`].
    pub fn accessed(&mut self, lid: &Loc<LidentIdx>, record: Ty) -> Result<(u32, bool), Stop> {
        let node = self.head_of(record);
        if node.tag() == CONSTR && node.a == DICT {
            return Err(self.refuse(ErrorKind::FieldAccessOnDict, lid.loc.0, NONE));
        }
        self.label(lid, record)
    }

    /// The record of `e.l` is typed. One instance of the label and one
    /// unification.
    pub(super) fn resume_field(&mut self, record: Typed) -> Result<Flow, Stop> {
        let frame = self.pop_frame();
        let arena = self.annot.arena;
        let ExpressionDesc::Pexp_field(source, lid) =
            &arena.get_expanded_expr(frame.node).pexp_desc
        else {
            unreachable!("a field");
        };
        let (member, _) = self.accessed(lid, record.ty)?;
        let (ty, own) = self.plain_label(member);
        self.unify_exp(*source, record.ty, own)?;
        let flags = record.flags & NONEXPANSIVE;
        self.result(frame.node, frame.walk, Typed { ty, flags }, member)
    }

    /// The record of `e.l = e` is typed, or its value. It is a frame of one
    /// field.
    pub(super) fn resume_set_field(&mut self, frame: usize, child: Typed) -> Result<Flow, Stop> {
        let open = self.w.frames[frame];
        let base = open.base as usize;
        let arena = self.annot.arena;
        let ExpressionDesc::Pexp_setfield(set) = &arena.get_expanded_expr(open.node).pexp_desc
        else {
            unreachable!("an assignment");
        };
        let (source, lid, value) = &**set;
        if open.state == 0 {
            self.w.frames[frame].state = 1;
            let (member, known) = self.accessed(lid, child.ty)?;
            let record = match known {
                true => child.ty,
                false => variable(&mut self.annot.c.g),
            };
            let only = Attempt::Only as u32;
            self.w
                .values
                .extend_from_slice(&[0, record.0, NONE, child.ty.0, only, NONE, member, 0]);
            return self.enter_value(member, lid, *value, false, false);
        }
        let member = self.w.values[base + FIELDS];
        if let Some(again) = self.leave_value(base, base + FIELDS + 2, member, *value, child)? {
            return Ok(again);
        }
        let source_type = Ty(self.w.values[base + SOURCE]);
        let record = Ty(self.w.values[base + RECORD_TYPE]);
        self.unify_exp(*source, source_type, record)?;
        let row = self.decls.members[member as usize];
        if row.flags & MEMBER_MUTABLE == 0 {
            let loc = self.location(open.node);
            return Err(self.refuse(ErrorKind::LabelNotMutable, loc, row.name.0));
        }
        let (owner, _) = self.owner(member);
        if self.members_of(owner).private {
            self.warn(WarningKind::PrivateMutation, lid.loc.0, row.name.0);
        }
        self.pop_frame();
        let ty = constructor(&mut self.annot.c.g, UNIT, &[]);
        self.result(open.node, open.walk, Typed { ty, flags: 0 }, member)
    }

    /// The frame of a record or an assignment is given up: the speculation of its
    /// first attempt is undone (decision 92). O(1) and the undoing.
    #[cold]
    pub(super) fn give_back_value(&mut self, base: usize) {
        let attempt = self.w.values.get(base + ATTEMPT).copied();
        if attempt.map(Attempt::of) == Some(Attempt::First) {
            let attempt = self.w.speculations.pop().expect("the first attempt's");
            self.take_back(attempt);
        }
    }
}
