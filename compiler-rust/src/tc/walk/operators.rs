//! Calls of the unified operators (CHECKER_REWRITE.md 10.22, decision 107).

use super::super::decl::predefined_index;
use super::super::expand::ExpandMode;
use super::super::graph::{CONSTR, NONE, Node, Ty, VAR};
use super::super::{Declined, Stop};
use super::{ErrorKind, Flow, FrameKind, NONEXPANSIVE, Typed, Walker, rules};
use crate::parser::ast::ExpressionDesc;

const INT: u32 = predefined_index("int");
const FLOAT: u32 = predefined_index("float");
const BIGINT: u32 = predefined_index("bigint");
const STRING: u32 = predefined_index("string");

/// The state in which an operand is typed again for the place of its error.
const AGAIN: u32 = 3;

impl<'a> Walker<'a> {
    /// The callee of the call at `frame` is the operator `rule`, with as many
    /// arguments as it takes: its frame becomes an operator's, and the left
    /// operand is next. The declared type of the operator says nothing.
    ///
    /// Slots: the callee's type, the rule, the flags of the operands, and the type
    /// of the left one. States 1 and 2 are the operands, [`AGAIN`] one of them a
    /// second time. O(1).
    pub(super) fn enter_operator(&mut self, frame: usize, callee: Ty, rule: u8) -> Flow {
        let frame = &mut self.w.frames[frame];
        frame.kind = FrameKind::Operator;
        frame.state = 1;
        let (node, walk) = (frame.node, frame.walk);
        self.w
            .values
            .extend([callee.0, u32::from(rule), NONEXPANSIVE]);
        let left = self.operand(node, 0);
        self.child(left, walk.infer())
    }

    /// `translate_unified_ops` (compiler/ml/typecore.ml:4366-4487): the first
    /// operand whose type is one the operator takes decides, else `int`; an
    /// abbreviation of such a type is one. The other operand has that type, and
    /// so has the result.
    ///
    /// OCaml types an operand again to give it the type, so `n` operators nested to
    /// the right cost 2^n there, and what is warned of in them is warned of
    /// as often. Here an operand is typed once and its type unified. Only when that
    /// is a clash is it typed again, with the type expected, which finds the
    /// place OCaml reports: the end of a block, a branch. Such a walk ends in the
    /// error, so there is one a unit.
    ///
    /// Both types are looked at after both operands are typed. OCaml looks at
    /// the left one as it was before the right one was typed, unless a node was
    /// changed in place (CHECKER_DEPARTURES.md, N-2).
    ///
    /// Cost: at most four head expansions, two unifications of a variable, and [`Walker::predefined`].
    pub(super) fn resume_operator(&mut self, frame: usize, child: Typed) -> Result<Flow, Stop> {
        let open = self.w.frames[frame];
        let base = open.base as usize;
        let ExpressionDesc::Pexp_apply(apply) =
            &self.annot.arena.get_expanded_expr(open.node).pexp_desc
        else {
            unreachable!("the frame of an application");
        };
        let rule = self.w.values[base + 1] as u8;
        self.w.values[base + 2] &= child.flags;
        let mut operands = [child.ty; 2];
        let count = if rule <= rules::UNARY { 1 } else { 2 };
        match open.state {
            1 if count == 2 => {
                self.w.values.push(child.ty.0);
                self.w.frames[frame].state = 2;
                let right = self.operand(open.node, 1);
                return Ok(self.child(right, open.walk.infer()));
            }
            1 => {}
            2 => operands[0] = Ty(self.w.values[base + 3]),
            // What does not unify with a base type cannot be typed as one: no
            // constructor or label is chosen by it. If it ever is, OCaml goes
            // on, and so does today's checker.
            _ => return Err(Stop::Declined(Declined::CalleeRule)),
        }
        let operands = &operands[..count];
        let taken = [operands[0], child.ty].map(|ty| self.taken(ty, rule));
        let ty = taken[0].or(taken[1]).unwrap_or(INT);
        for (at, &operand) in operands.iter().enumerate() {
            if taken[at] == Some(ty) {
                continue;
            }
            let expected = self.nullary(ty);
            let argument = self.operand(open.node, at);
            // The left operand can be what the right one is a variable of. A clash
            // is told by the head: a unification that fails leaves its operand
            // changed, and it is to be typed again.
            let head = self.head(operand);
            if head.tag() == VAR {
                self.unify_exp(argument, operand, expected)?;
            } else if head.tag() != CONSTR || head.a != ty {
                if count == 1 {
                    // 4401: the operand is not typed again.
                    let loc = self.typed_location(argument);
                    return Err(self.refuse(ErrorKind::ExprTypeClash, loc, NONE));
                }
                self.w.frames[frame].state = AGAIN;
                return Ok(self.child(argument, open.walk.expect(expected)));
            }
        }
        let callee = Ty(self.w.values[base]);
        // As of any application (2072): all operands are given.
        let flags = if apply.partial {
            self.w.values[base + 2] & NONEXPANSIVE
        } else {
            0
        };
        let funct = apply.funct;
        self.pop_frame();
        self.annot.c.g.end_def();
        self.lower(funct, callee)?;
        Ok(match self.predefined(open.node, ty, open.walk)? {
            Flow::Done(typed) => Flow::Done(Typed { flags, ..typed }),
            Flow::Child => unreachable!("a type is no child"),
        })
    }

    /// The operand `at` of the call `node`. O(1).
    fn operand(&self, node: crate::parse_arena::ExprIdx, at: usize) -> crate::parse_arena::ExprIdx {
        let arena = self.annot.arena;
        let ExpressionDesc::Pexp_apply(apply) = &arena.get_expanded_expr(node).pexp_desc else {
            unreachable!("the frame of an application");
        };
        arena.apply_args(apply.args)[at].1
    }

    /// The node of the head of `ty`. A head expansion.
    fn head(&mut self, ty: Ty) -> Node {
        let head = self.annot.c.expand_head(ty, ExpandMode::Safe);
        self.annot.c.g.nodes[head.unwrap_or(ty).0 as usize]
    }

    /// The base type that `ty` is, when the operator `rule` takes it. A head
    /// expansion.
    fn taken(&mut self, ty: Ty, rule: u8) -> Option<u32> {
        let head = self.head(ty);
        let taken = head.tag() == CONSTR
            && match head.a {
                INT => true,
                FLOAT => rules::takes(rule) & rules::FLOAT != 0,
                BIGINT => rules::takes(rule) & rules::BIGINT != 0,
                STRING => rules::takes(rule) & rules::STRING != 0,
                _ => false,
            };
        taken.then_some(head.a)
    }
}
