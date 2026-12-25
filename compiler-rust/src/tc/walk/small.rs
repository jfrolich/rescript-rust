//! Statements, sequences, templates and `assert` (CHECKER_REWRITE.md 10.22,
//! decisions 126, 128 and 138). (R5b-6)

use super::super::Stop;
use super::super::decl::{predefined_index, variable};
use super::super::graph::{CONSTR, NONE, Ty, VAR};
use super::super::pattern::constructor;
use super::super::scope::WarningKind;
use super::expr::{BOOL, UNIT};
use super::{CALLEE, ErrorKind, Flow, FrameKind, NONEXPANSIVE, Typed, Walk, Walker};
use crate::parse_arena::ExprIdx;
use crate::parser::ast::{ExpressionDesc, PexpTaggedTemplate, PexpTemplate};
use crate::parser::longident::Longident;
use crate::parser::parsetree_viewer::boolean_match_arms;
use crate::string_literal::decode_js_template_escapes;

const STRING: u32 = predefined_index("string");
const TAGGED_TEMPLATE: u32 = predefined_index("taggedTemplate");

impl<'a> Walker<'a> {
    // ----- Statements -----

    /// `type_statement` (compiler/ml/typecore.ml:4779-4793): an expression whose
    /// value is dropped, typed a level up. [`Walker::leave_statement`] ends it.
    /// O(1).
    pub(super) fn statement(&mut self, node: ExprIdx, walk: Walk) -> Flow {
        self.annot.c.g.begin_def();
        self.child(node, walk.infer())
    }

    /// The statement `node` is typed: its type is to be `unit`. One that can be
    /// anything does not return, which with `warns` is warning 21 at its last
    /// expression.
    ///
    /// O(1) for `unit` itself; else a head expansion, one node and one
    /// unification, and for the warning [`Walker::last_expression`].
    pub(super) fn leave_statement(
        &mut self,
        node: ExprIdx,
        typed: Typed,
        warns: bool,
    ) -> Result<(), Stop> {
        self.annot.c.g.end_def();
        let known = self.node_of(typed.ty);
        if known.tag() == CONSTR && known.a == UNIT {
            return Ok(());
        }
        if warns {
            let head = self.head_of(typed.ty);
            if head.tag() == VAR && head.level > self.annot.c.g.level {
                self.does_not_return(node);
            }
        }
        let unit = self.nullary(UNIT);
        self.unify_exp(node, typed.ty, unit)
    }

    /// Warning 21 for the statement `node`.
    #[cold]
    fn does_not_return(&mut self, node: ExprIdx) {
        let last = self.last_expression(node);
        let loc = self.location(last);
        self.warn(WarningKind::NonreturningStatement, loc, NONE);
    }

    /// `final_subexpression` (2004-2016). 1 step a node on the way; no node is on
    /// the way from two statements. A `switch` on `true` and `false` is an `if`,
    /// in either order (compiler/frontend/bs_builtin_ppx.ml:210-243).
    fn last_expression(&self, mut node: ExprIdx) -> ExprIdx {
        let arena = self.annot.arena;
        loop {
            #[cfg(test)]
            super::super::steps::tick();
            node = match &arena.get_expanded_expr(node).pexp_desc {
                ExpressionDesc::Pexp_braces(braces) => braces.expr,
                ExpressionDesc::Pexp_let((_, _, below)) => *below,
                ExpressionDesc::Pexp_sequence(_, second) => *second,
                ExpressionDesc::Pexp_try((body, _, _)) => *body,
                ExpressionDesc::Pexp_ifthenelse(parts) => parts.1,
                ExpressionDesc::Pexp_ternary(parts) => parts.1,
                ExpressionDesc::Pexp_match((_, cases)) => match boolean_match_arms(arena, *cases) {
                    Some((yes, _)) => yes,
                    None => match arena.case_list(*cases) {
                        [first, ..] => first.pc_rhs,
                        [] => return node,
                    },
                },
                _ => return node,
            };
        }
    }

    /// The expression whose own `exp_desc` the typed tree has for `node`:
    /// braces, an annotation and a local `open` are extras of it there
    /// (compiler/ml/typecore.ml:2627, 3556, 3815). 1 step each.
    fn described(&self, mut node: ExprIdx) -> &'a ExpressionDesc {
        let arena = self.annot.arena;
        loop {
            #[cfg(test)]
            super::super::steps::tick();
            node = match &arena.get_expanded_expr(node).pexp_desc {
                ExpressionDesc::Pexp_braces(braces) => braces.expr,
                ExpressionDesc::Pexp_constraint(parts) => parts.0,
                ExpressionDesc::Pexp_open(parts) => parts.2,
                described => return described,
            };
        }
    }

    /// `Pexp_sequence` (3331-3353). State 0 is the statement, 1 the rest.
    pub(super) fn enter_sequence(&mut self, node: ExprIdx, first: ExprIdx, walk: Walk) -> Flow {
        self.w.rows.unbridged = true;
        self.push_frame(node, FrameKind::Sequence, walk);
        self.statement(first, walk)
    }

    /// The statement or the rest is typed. A `break` or `continue` with more code
    /// after it is warning 21 too. The answer is that of the rest (2114).
    pub(super) fn resume_sequence(&mut self, frame: usize, child: Typed) -> Result<Flow, Stop> {
        let open = self.w.frames[frame];
        let expression = self.annot.arena.get_expanded_expr(open.node);
        let ExpressionDesc::Pexp_sequence(first, rest) = &expression.pexp_desc else {
            unreachable!("the frame of a sequence");
        };
        if open.state != 0 {
            self.pop_frame();
            return Ok(self.done(open.node, child, NONE));
        }
        self.leave_statement(*first, child, true)?;
        if matches!(
            self.described(*first),
            ExpressionDesc::Pexp_break | ExpressionDesc::Pexp_continue
        ) {
            self.does_not_return(*first);
        }
        self.w.frames[frame].state = 1;
        Ok(self.child(*rest, open.walk.expect(open.walk.expected)))
    }

    // ----- Templates -----

    /// `Pexp_template` (2745-2772): the text between the values must mean
    /// something (`Invalid_string_escape_sequence`), then each value is a
    /// `string`. State `n` is value `n`.
    ///
    /// Cost: O(bytes of the text) and a node a value. A template without a
    /// value is a constant (2046).
    pub(super) fn enter_template(
        &mut self,
        node: ExprIdx,
        template: &'a PexpTemplate,
        walk: Walk,
    ) -> Result<Flow, Stop> {
        self.w.rows.unbridged = true;
        for segment in &template.source_segments {
            if !has_meaning(self.annot.arena.get_string(segment.txt)) {
                let kind = ErrorKind::InvalidStringEscape;
                return Err(self.refuse(kind, segment.loc.0, NONE));
            }
        }
        let Some(&first) = template.values.first() else {
            return self.predefined(node, STRING, NONEXPANSIVE, walk);
        };
        self.push_frame(node, FrameKind::Template, walk);
        self.annot.c.g.begin_def();
        let string = self.nullary(STRING);
        Ok(self.child(first, walk.expect(string)))
    }

    /// A value of a template is typed.
    pub(super) fn resume_template(&mut self, frame: usize) -> Result<Flow, Stop> {
        let open = &mut self.w.frames[frame];
        open.state += 1;
        let open = *open;
        let expression = self.annot.arena.get_expanded_expr(open.node);
        let ExpressionDesc::Pexp_template(template) = &expression.pexp_desc else {
            unreachable!("the frame of a template");
        };
        if let Some(&next) = template.values.get(open.state as usize) {
            let string = self.nullary(STRING);
            return Ok(self.child(next, open.walk.expect(string)));
        }
        self.annot.c.g.end_def();
        self.pop_frame();
        self.predefined(open.node, STRING, 0, open.walk)
    }

    /// `Pexp_tagged_template` (2773-2807). State 0 is the tag, state `n` the `n`th
    /// value. Slots, from state 1 on: the type of the tag, that of the values and
    /// that of the answer.
    pub(super) fn enter_tagged(
        &mut self,
        node: ExprIdx,
        template: &'a PexpTaggedTemplate,
        walk: Walk,
    ) -> Flow {
        self.w.rows.unbridged = true;
        self.push_frame(node, FrameKind::Tagged, walk);
        self.annot.c.g.begin_def();
        self.child(template.tag, walk.infer().with(CALLEE))
    }

    /// The tag or a value is typed. The tag is a `taggedTemplate`, else
    /// `Tagged_template_non_tag`, before any value is looked at: 3 nodes and one
    /// unification.
    pub(super) fn resume_tagged(&mut self, frame: usize, child: Typed) -> Result<Flow, Stop> {
        let open = self.w.frames[frame];
        let expression = self.annot.arena.get_expanded_expr(open.node);
        let ExpressionDesc::Pexp_tagged_template(template) = &expression.pexp_desc else {
            unreachable!("the frame of a tagged template");
        };
        let base = open.base as usize;
        if open.state == 0 {
            let tag = self.instance_of(child.ty);
            let g = &mut self.annot.c.g;
            let (value, answer) = (variable(g), variable(g));
            let wanted = constructor(g, TAGGED_TEMPLATE, &[value, answer]);
            if self.annot.c.unify(tag, wanted).is_err() {
                let loc = self.typed_location(template.tag);
                return Err(self.refuse(ErrorKind::TaggedTemplateNonTag, loc, NONE));
            }
            self.w.values.extend([child.ty.0, value.0, answer.0]);
        }
        self.w.frames[frame].state += 1;
        if let Some(&value) = template.values.get(open.state as usize) {
            let expected = Ty(self.w.values[base + 1]);
            return Ok(self.child(value, open.walk.expect(expected)));
        }
        let (tag, ty) = (Ty(self.w.values[base]), Ty(self.w.values[base + 2]));
        // `unify_var env (newvar ()) tag.exp_type` (2791): the variable is new,
        // so what remains is the lowering.
        self.lower(template.tag, tag)?;
        self.annot.c.g.end_def();
        self.pop_frame();
        self.lower(open.node, ty)?;
        self.result(open.node, open.walk, Typed { ty, flags: 0 }, NONE)
    }

    // ----- `assert` -----

    /// `Pexp_assert` (3774-3792). One node.
    pub(super) fn enter_assert(&mut self, node: ExprIdx, condition: ExprIdx, walk: Walk) -> Flow {
        self.w.rows.unbridged = true;
        self.push_frame(node, FrameKind::Assert, walk);
        let bool = self.nullary(BOOL);
        self.child(condition, walk.expect(bool))
    }

    /// The condition is typed. `assert(false)` has any type; it is told by the
    /// literal, not by its value. As expansive as the condition (2121).
    pub(super) fn resume_assert(&mut self, condition: Typed) -> Result<Flow, Stop> {
        let open = self.pop_frame();
        let arena = self.annot.arena;
        let ExpressionDesc::Pexp_assert(written) = &arena.get_expanded_expr(open.node).pexp_desc
        else {
            unreachable!("the frame of an assert");
        };
        let flags = condition.flags & NONEXPANSIVE;
        let never = match self.described(*written) {
            ExpressionDesc::Pexp_construct(lid, _) => {
                matches!(arena.get_longident(lid.txt), Longident::Lident(name) if arena.get_string(*name) == "false")
            }
            _ => false,
        };
        if !never {
            return self.predefined(open.node, UNIT, flags, open.walk);
        }
        let ty = match open.walk.expected {
            Ty(NONE) => variable(&mut self.annot.c.g),
            expected => self.instance_of(expected),
        };
        Ok(self.done(open.node, Typed { ty, flags }, NONE))
    }
}

/// `String_literal.template_from_source` gives a value: no escape of the text is
/// one JavaScript refuses in a template. O(bytes); what has no backslash and is
/// ASCII is not decoded, and nothing is allocated for it. The parser ends a
/// segment at a `${`, the one other text without a meaning.
fn has_meaning(source: &str) -> bool {
    source.bytes().all(|byte| byte.is_ascii() && byte != b'\\')
        || decode_js_template_escapes(source).is_some()
}
