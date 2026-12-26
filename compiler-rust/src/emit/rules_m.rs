//! The rules of the primitives, J-M0 and J-M2 to J-M13 of BACKEND_LOWERING 6,
//! over the builder's handles (THREE_TREES 11.4, "T6j: the rules of the
//! primitives"). J-M1 is in `emit/rules_logic.rs`, J-M14 in `emit/rules_s.rs`.
//!
//! A rule consumes its operands, as in `emit/rules_e.rs`. A loop takes a node
//! away on each turn, and what is dropped is released: a rule costs one step
//! per turn, and one per node released. Nothing here recurses. A rule reads the
//! rows of its operands where those are, so an operand a substitution brought
//! decides as one the node was built with.
use super::builder::{Builder, J, Kind, Mark, Row, flag, num, recycle};
use super::builder_copy::Named;
use super::builder_program::Imported;
use super::rules_e::{Ground, is_op};
use crate::js_ir::Kind as Module;
use crate::js_ir::op::BinOp;
use crate::lambda::js_exp_make::ocaml_int32_pow;
use crate::lambda::lam_compat::FieldRef;
use crate::lambda::lam_tag_info::FieldAt;
use crate::string_literal::TemplateSegment;
use oxc_ast::ast::*;

/// `null` or `undefined`.
fn is_nothing(row: Row) -> bool {
    matches!(row.kind, Kind::Null | Kind::Undefined)
}

/// A strictly pure value that is neither `null` nor `undefined`.
fn is_something(row: Row) -> bool {
    let kinds = matches!(row.kind, Kind::Bool | Kind::Number | Kind::Typeof | Kind::Fun | Kind::Array | Kind::BlockLit);
    kinds && row.has(flag::STRICT)
}

fn is_int(row: Row, value: i32) -> bool {
    row.int() == Some(value)
}

impl<'a> Builder<'a> {
    /// J-M0 (`js_exp_make.ml:36`, `remove_pure_sub_exp`): `value` without the
    /// parts of its commas that say nothing, or nothing. A comma that keeps both
    /// parts stays the node it was. One step per comma, one per node read of the
    /// parts, and those of the releases.
    pub fn without_pure_rule(&mut self, value: J<'a>, ground: &mut impl Ground) -> Option<J<'a>> {
        let from = self.operands.len();
        let mut work = std::mem::take(&mut self.commas);
        work.push(Part::Value(value));
        // What stays of the parts read is on the operand stack.
        while let Some(part) = work.pop() {
            match part {
                Part::Value(J { expr: Expression::SequenceExpression(mut node), row }) if row.kind == Kind::Seq => {
                    self.steps += 1;
                    let [second, first] = std::array::from_fn(|_| node.expressions.pop().expect("two parts"));
                    let (first, second) = (self.held(first), self.held(second));
                    let comma = J { expr: Expression::SequenceExpression(node), row };
                    work.extend([Part::Comma(comma, self.operands.len() as u32), Part::Value(second), Part::Value(first)]);
                }
                Part::Value(value) if self.says_nothing(&value.expr) => self.drop_value(value, ground),
                Part::Value(value) => self.operands.push(value),
                Part::Comma(mut comma, mark) => {
                    if self.operands.len() as u32 - mark == 2 {
                        let Expression::SequenceExpression(node) = &mut comma.expr else { unreachable!("a sequence") };
                        node.expressions.extend(self.operands.drain(mark as usize..).map(|part| part.expr));
                        self.operands.push(comma);
                    }
                }
            }
        }
        self.commas = work;
        (self.operands.len() > from).then(|| self.pop())
    }

    /// `is_pure_sub_exp` (`js_exp_make.ml:56`). It reads the parts and no flag of
    /// `expr`: `null`, `undefined` and a boolean say something to OCaml, a
    /// variable does not, and a substitution can put the first where the second
    /// was. One step per node read.
    fn says_nothing(&mut self, expr: &Expression<'a>) -> bool {
        let mut work: Vec<&Expression<'a>> = recycle(std::mem::take(&mut self.spare));
        work.push(expr);
        let mut nothing = true;
        while nothing && let Some(expr) = work.pop() {
            self.steps += 1;
            let row = self.row(expr);
            match row.kind {
                Kind::Var | Kind::Named | Kind::Qualified | Kind::Str | Kind::Json | Kind::Number => {}
                Kind::Template if row.aux == 1 => {}
                Kind::Index | Kind::Array | Kind::Seq => Self::each_operand(expr, |part| work.push(part)),
                _ => nothing = false,
            }
        }
        self.spare = recycle(work);
        nothing
    }

    /// J-M2 (`js_exp_make.ml:1797` and `:1813`, `eq_null_undefined_boolean` and
    /// `neq_null_undefined_boolean`): `left === right`, or `!==` with `differ`,
    /// one of which is `null` or `undefined`. O(1), and the releases.
    pub fn nullish_eq_rule(&mut self, differ: bool, left: J<'a>, right: J<'a>, ground: &mut impl Ground) -> J<'a> {
        let (l, r) = (left.row, right.row);
        let equal = if is_nothing(l) && is_nothing(r) {
            Some(l.kind == r.kind)
        } else {
            (is_nothing(l) && is_something(r) || is_nothing(r) && is_something(l)).then_some(false)
        };
        match equal {
            Some(equal) => self.decided_pair(left, right, equal != differ, ground),
            None => self.bin(if differ { BinOp::NotEqEq } else { BinOp::EqEqEq }, left, right),
        }
    }

    /// J-M2 (`js_exp_make.ml:1407`, `int_equal`): `left === right` of integers
    /// and tags. Two float literals are equal when they are spelled alike. O(1),
    /// and the releases.
    pub fn int_eq_rule(&mut self, mut left: J<'a>, right: J<'a>, ground: &mut impl Ground) -> J<'a> {
        let (l, r) = (left.row, right.row);
        let is_float = |row: Row| row.kind == Kind::Number && row.aux & num::CLASS == num::FLOAT;
        let equal = match (l.int(), r.int()) {
            (Some(l), Some(r)) => Some(l == r),
            _ if l.kind == Kind::Undefined && r.kind == Kind::Undefined => Some(true),
            _ => (is_float(l) && is_float(r) && self.float_text(l) == self.float_text(r)).then_some(true),
        };
        if let Some(equal) = equal {
            return self.decided_pair(left, right, equal, ground);
        }
        // `tag | 0` compared with a number is `tag` (`js_exp_make.ml:1383`).
        if r.kind == Kind::Number
            && let Some([x, y]) = self.sides(&left, BinOp::Bor)
        {
            let is_tag = |row: Row| row.kind == Kind::Dot && row.aux == 1;
            if is_tag(x) && is_int(y, 0) {
                left = self.keep_operand(left, 0, ground);
            } else if is_int(x, 0) && is_tag(y) {
                left = self.keep_operand(left, 1, ground);
            }
        }
        self.bin(BinOp::EqEqEq, left, right)
    }

    /// J-M3 (`js_exp_make.ml:1492`, `to_int32`): `value | 0`.
    pub fn int32_rule(&mut self, value: J<'a>, ground: &mut impl Ground) -> J<'a> {
        let zero = self.int(0);
        self.int_or_rule(value, zero, ground)
    }

    /// J-M3 (`js_exp_make.ml:1475`, `int32_bor`): `left | right`, which makes a
    /// `>>> 0` and a second `| 0` below it needless. One turn for each taken away.
    pub fn int_or_rule(&mut self, mut left: J<'a>, mut right: J<'a>, ground: &mut impl Ground) -> J<'a> {
        loop {
            self.steps += 1;
            if let (Some(l), Some(r)) = (left.row.int(), right.row.int()) {
                return self.folded(left, right, l | r, ground);
            }
            if self.is_shifted(&right, |by| by == 0) {
                right = self.keep_operand(right, 0, ground);
            } else if self.is_shifted(&left, |by| by == 0) {
                left = self.keep_operand(left, 0, ground);
            } else if is_int(right.row, 0) && self.is_shifted(&left, |by| by > 0) {
                self.drop_value(right, ground);
                return left;
            } else if is_int(right.row, 0) && self.is_truncated(&left) {
                left = self.keep_operand(left, 0, ground);
            } else {
                return self.bin_rule(BinOp::Bor, left, right, ground);
            }
        }
    }

    /// J-M4 (`js_exp_make.ml:1620` and `:1622`, `int32_add` and `int32_minus`).
    pub fn int_add_rule(&mut self, subtract: bool, left: J<'a>, right: J<'a>, ground: &mut impl Ground) -> J<'a> {
        if let (Some(l), Some(r)) = (left.row.int(), right.row.int()) {
            let value = if subtract { l.wrapping_sub(r) } else { l.wrapping_add(r) };
            return self.folded(left, right, value, ground);
        }
        let value = self.bin_rule(if subtract { BinOp::Minus } else { BinOp::Plus }, left, right, ground);
        self.int32_rule(value, ground)
    }

    /// J-M5 (`js_exp_make.ml:1671`, `int32_mul`): by a power of two it is a shift.
    pub fn int_mul_rule(&mut self, left: J<'a>, right: J<'a>, ground: &mut impl Ground) -> J<'a> {
        let (l, r) = (left.row.int(), right.row.int());
        if l == Some(0) && right.row.has(flag::PURE) || r == Some(0) && left.row.has(flag::PURE) {
            return self.folded(left, right, 0, ground);
        }
        if let (Some(l), Some(r)) = (l, r) {
            return self.folded(left, right, l.wrapping_mul(r), ground);
        }
        let Some(by) = r.or(l).filter(|by| *by > 0 && by.count_ones() == 1) else {
            let value = self.bin_rule(BinOp::Mul, left, right, ground);
            return self.int32_rule(value, ground);
        };
        let (value, literal) = if r.is_some() { (left, right) } else { (right, left) };
        self.drop_value(literal, ground);
        let by = self.int(by.trailing_zeros() as i32);
        self.int_lsl_rule(value, by, ground)
    }

    /// J-M6 (`js_exp_make.ml:1691`, `int32_pow`).
    pub fn int_pow_rule(&mut self, left: J<'a>, right: J<'a>, ground: &mut impl Ground) -> J<'a> {
        if let (Some(l), Some(r)) = (left.row.int(), right.row.int()) {
            return self.folded(left, right, ocaml_int32_pow(l, r), ground);
        }
        let value = self.bin_rule(BinOp::Pow, left, right, ground);
        self.int32_rule(value, ground)
    }

    /// J-M7 (`js_exp_make.ml:1653`, `int32_lsl`). A count is taken modulo 32, as
    /// JavaScript does and OCaml's constants do not (THREE_TREES 11.4, accepted
    /// departures, 11).
    pub fn int_lsl_rule(&mut self, left: J<'a>, right: J<'a>, ground: &mut impl Ground) -> J<'a> {
        match (left.row.int(), right.row.int()) {
            (Some(l), Some(r)) => self.folded(left, right, l.wrapping_shl(r as u32), ground),
            _ => self.bin_rule(BinOp::Lsl, left, right, ground),
        }
    }

    /// J-M8 (`js_exp_make.ml:1582`, `int32_lsr`): `left >>> right`, whose `>>> 0`
    /// makes a `| 0` below it needless. One turn for each taken away; a count as
    /// in [`Builder::int_lsl_rule`].
    pub fn int_lsr_rule(&mut self, mut left: J<'a>, right: J<'a>, ground: &mut impl Ground) -> J<'a> {
        loop {
            self.steps += 1;
            if let (Some(l), Some(r)) = (left.row.int(), right.row.int()) {
                return self.folded(left, right, (l as u32).wrapping_shr(r as u32) as i32, ground);
            }
            if is_int(right.row, 0) && is_op(left.row, BinOp::Lsr) {
                self.drop_value(right, ground);
                return left;
            }
            if !(is_int(right.row, 0) && self.is_truncated(&left)) {
                return self.bin_rule(BinOp::Lsr, left, right, ground);
            }
            left = self.keep_operand(left, 0, ground);
        }
    }

    /// J-M8 (`js_exp_make.ml:1697`, `int32_bxor`). One turn for each `>>> 0` taken
    /// away.
    pub fn int_xor_rule(&mut self, mut left: J<'a>, mut right: J<'a>, ground: &mut impl Ground) -> J<'a> {
        loop {
            self.steps += 1;
            if let (Some(l), Some(r)) = (left.row.int(), right.row.int()) {
                return self.folded(left, right, l ^ r, ground);
            }
            if self.is_shifted(&right, |by| by == 0) {
                right = self.keep_operand(right, 0, ground);
            } else if self.is_shifted(&left, |by| by == 0) {
                left = self.keep_operand(left, 0, ground);
            } else {
                return self.bin_rule(BinOp::Bxor, left, right, ground);
            }
        }
    }

    /// J-M8 (`js_exp_make.ml:1707`, `int32_band`): two literals stay. One turn for
    /// each `| 0` taken away.
    pub fn int_and_rule(&mut self, mut left: J<'a>, right: J<'a>, ground: &mut impl Ground) -> J<'a> {
        while self.is_truncated(&left) {
            self.steps += 1;
            left = self.keep_operand(left, 0, ground);
        }
        self.bin_rule(BinOp::Band, left, right, ground)
    }

    /// J-M9 (`js_exp_make.ml:291`, `typeof`): the type of a literal and of a
    /// length, whatever effect is in it. O(1), and the release.
    pub fn typeof_rule(&mut self, value: J<'a>, ground: &mut impl Ground) -> J<'a> {
        let name = match value.row.kind {
            Kind::Number | Kind::Length => "number",
            Kind::Str => "string",
            Kind::Template if value.row.aux == 1 => "string",
            Kind::Array => "object",
            Kind::Bool => "boolean",
            _ => return self.typeof_(value),
        };
        self.drop_value(value, ground);
        let id = ground.intern(name);
        self.string(name, id)
    }

    /// J-M10 (`js_exp_make.ml:1686`, `int_bnot`). O(1).
    pub fn int_bnot_rule(&mut self, value: J<'a>, ground: &mut impl Ground) -> J<'a> {
        let Some(literal) = value.row.int() else { return self.bnot(value) };
        self.drop_value(value, ground);
        self.int(!literal)
    }

    /// J-M11 (`js_exp_make.ml:530`, `:546` and `:565`, `array_index`,
    /// `array_index_by_int` and `record_access`): the element `field` names in a
    /// literal without effect, or `value` back. In a record it is the one
    /// `TagInfo::field_at` finds, `undefined` for a field the
    /// literal does not write. The cost of `field_at`, one step per operand, and
    /// the releases.
    pub fn project_rule(&mut self, value: J<'a>, field: FieldRef<'_>, ground: &mut impl Ground) -> Result<J<'a>, J<'a>> {
        if !matches!(value.row.kind, Kind::Array | Kind::BlockLit) || !value.row.has(flag::STRICT) {
            return Err(value);
        }
        let count = self.arity(&value.expr);
        let found = if value.row.kind == Kind::BlockLit {
            ground.tag(self.shape(value.row).info).field_at(field, count)
        } else {
            usize::try_from(field.position).ok().filter(|at| *at < count).map_or(FieldAt::Missing, FieldAt::Written)
        };
        match found {
            FieldAt::Written(at) => Ok(self.keep_operand(value, at, ground)),
            FieldAt::NotWritten => {
                self.drop_value(value, ground);
                Ok(self.undefined(false))
            }
            FieldAt::Missing => Err(value),
        }
    }

    /// J-M11 (`js_exp_make.ml:598` and `:611`, `poly_var_tag_access` and
    /// `poly_var_value_access`): the name of a polymorphic variant, or its payload.
    /// O(1) for a value; for a literal one step per operand and the releases.
    pub fn poly_var_rule(&mut self, value: J<'a>, payload: bool, ground: &mut impl Ground) -> J<'a> {
        if value.row.kind == Kind::BlockLit && value.row.has(flag::STRICT) {
            return self.keep_operand(value, usize::from(payload), ground);
        }
        let name = if payload { "VAL" } else { "NAME" };
        let id = ground.intern(name);
        self.dot_of(value, name, id, Some(u32::from(payload)), false)
    }

    /// J-M12 (`js_exp_make.ml:87`, `interpolated_template`): the template of
    /// `segments` and the operands since `mark`, a literal string or template
    /// among them written into the text around it. One step per operand, the bytes
    /// of the texts, and the releases. The operands that stay move at most once.
    pub fn template_rule(&mut self, segments: &[TemplateSegment], mark: Mark, ground: &mut impl Ground) -> J<'a> {
        let start = mark.0 as usize;
        assert_eq!(segments.len(), self.operands.len() - start + 1, "the segments of a template stand around its values");
        let mut text = std::mem::take(&mut self.template);
        text.push(segments[0].source(), segments[0].semantic());
        let mut kept = start;
        for (index, next) in (start..).zip(&segments[1..]) {
            self.steps += 1;
            let row = self.operands[index].row;
            match row.kind {
                Kind::Str => text.push_semantic(ground.text(row.payload)),
                Kind::Template if row.aux == 1 => text.push(ground.source(row.payload), ground.cooked(row.payload)),
                _ => {
                    let (source, semantic) = text.finish();
                    ground.segment(source, semantic);
                    text.clear();
                    // What is written into the text goes to the end.
                    self.operands.swap(kept, index);
                    kept += 1;
                }
            }
            text.push(next.source(), next.semantic());
        }
        let (source, semantic) = text.finish();
        ground.segment(source, semantic);
        text.clear();
        self.template = text;
        while self.operands.len() > kept {
            let written = self.pop();
            self.drop_value(written, ground);
        }
        let id = ground.end_template();
        self.template(ground.sources(id), mark, id)
    }

    /// J-M13 (`js_exp_make.ml:1631`, `int32_div`); `check`: a divisor that is no
    /// literal but zero is given to the runtime, which throws for zero.
    pub fn int_div_rule(&mut self, check: bool, left: J<'a>, right: J<'a>, ground: &mut impl Ground) -> J<'a> {
        if left.row.kind == Kind::Length && is_int(right.row, 2) {
            self.drop_value(right, ground);
            let one = self.int(1);
            return self.bin_rule(BinOp::Asr, left, one, ground);
        }
        match (left.row.int(), right.row.int().filter(|by| *by != 0)) {
            (Some(l), Some(r)) => return self.folded(left, right, l.wrapping_div(r), ground),
            (_, None) if check => return self.int_call(false, left, right, ground),
            _ => {}
        }
        let value = self.bin_rule(BinOp::Div, left, right, ground);
        self.int32_rule(value, ground)
    }

    /// J-M13 (`js_exp_make.ml:1642`, `int32_mod`): two literals stay.
    pub fn int_mod_rule(&mut self, check: bool, left: J<'a>, right: J<'a>, ground: &mut impl Ground) -> J<'a> {
        if check && right.row.int().is_none_or(|by| by == 0) {
            return self.int_call(true, left, right, ground);
        }
        self.bin_rule(BinOp::Mod, left, right, ground)
    }

    /// `Primitive_int.div(left, right)`, or `mod_` with `modulo`.
    fn int_call(&mut self, modulo: bool, left: J<'a>, right: J<'a>, ground: &mut impl Ground) -> J<'a> {
        let RuntimeCall { module, import, info } = ground.int_call(modulo);
        let site = ground.site(Named::Import(import.import), self.next_id());
        let callee = self.qualified(module, &Module::Runtime, Some(if modulo { "mod_" } else { "div" }), import, site);
        let mark = self.mark();
        self.push(left);
        self.push(right);
        self.call(callee, mark, info, false)
    }

    /// The literal two literals come to.
    fn folded(&mut self, left: J<'a>, right: J<'a>, value: i32, ground: &mut impl Ground) -> J<'a> {
        self.drop_value(left, ground);
        self.drop_value(right, ground);
        self.int(value)
    }

    fn decided_pair(&mut self, left: J<'a>, right: J<'a>, value: bool, ground: &mut impl Ground) -> J<'a> {
        self.drop_value(left, ground);
        self.drop_value(right, ground);
        self.boolean(value)
    }

    /// The rows of the operands of `value`, when its operator is `op`. O(1).
    fn sides(&self, value: &J<'a>, op: BinOp) -> Option<[Row; 2]> {
        match &value.expr {
            Expression::BinaryExpression(node) if is_op(value.row, op) => Some([self.row(&node.left), self.row(&node.right)]),
            _ => None,
        }
    }

    /// Whether `value` is `x >>> by` for a literal that `is_by` holds of. O(1).
    fn is_shifted(&self, value: &J<'a>, is_by: impl FnOnce(i32) -> bool) -> bool {
        self.sides(value, BinOp::Lsr).and_then(|[_, by]| by.int()).is_some_and(is_by)
    }

    /// Whether `value` is `x | 0`. O(1).
    fn is_truncated(&self, value: &J<'a>) -> bool {
        self.sides(value, BinOp::Bor).is_some_and(|[_, by]| is_int(by, 0))
    }
}

/// What [`Ground::int_call`] gives for a call of the runtime's integers. 16
/// bytes.
pub(crate) struct RuntimeCall {
    /// The variable the module `Primitive_int` is imported as.
    pub module: u32,
    /// Its import and the member that is called.
    pub import: Imported,
    /// The id of the call's information ([`Builder::call`]).
    pub info: u32,
}

/// What [`Builder::without_pure_rule`] has still to do: a part to read, or a
/// comma whose parts were taken out, with the length of the operand stack before
/// them. 32 bytes.
pub(super) enum Part<'a> {
    Value(J<'a>),
    Comma(J<'a>, u32),
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<Part<'_>>() == 32);
