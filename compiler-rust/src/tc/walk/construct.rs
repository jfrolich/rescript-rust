//! Tuples, arrays and constructors (CHECKER_REWRITE.md 10.22, decisions 82 and
//! 94). What each asks of its type is shared with the patterns
//! (`super::super::pattern`). (R5b-2)

use super::super::decl::{MEMBER_ARGS_SHIFT, MEMBER_RESULT, predefined_index};
use super::super::graph::{GENERIC, NONE, Node, TUPLE, Ty};
use super::super::pattern::constructor;
use super::super::scope::POSITIVE;
use super::super::{Declined, Stop};
use super::{ErrorKind, Flow, FrameKind, NONEXPANSIVE, Typed, Walk, Walker};
use crate::parse_arena::ExprIdx;
use crate::parser::ast::ExpressionDesc;

const ARRAY: u32 = predefined_index("array");

/// The slots of a frame before those of its parts: the flags of the answer so
/// far; the member of a constructor; the node's type, or [`NONE`] when it is
/// made of those of its parts; the type of the tuple nobody wrote around the
/// parts, or [`NONE`]; for a polymorphic variant its tag, a `Name`.
pub(super) const PARTS: usize = 4;

impl<'a> Walker<'a> {
    /// `Pexp_tuple` (compiler/ml/typecore.ml:2940-2959). Cost:
    /// `Walker::tuple_types`, or one node when no type is expected.
    pub(super) fn enter_tuple(
        &mut self,
        node: ExprIdx,
        parts: &'a [ExprIdx],
        walk: Walk,
    ) -> Result<Flow, Stop> {
        self.push_frame(node, FrameKind::Parts, walk);
        let ty = walk.expected.0;
        self.w
            .values
            .extend_from_slice(&[NONEXPANSIVE, NONE, ty, NONE]);
        if ty == NONE {
            let slots = self.w.values.len();
            self.w.values.resize(slots + parts.len(), NONE);
        } else {
            self.tuple_types(parts.len(), walk.expected, GENERIC)
                .map_err(|_clash| self.clash(node))?;
        }
        self.next_expression()
    }

    /// `Pexp_array` (3228-3246). The elements are typed in order, each against the
    /// type of all. An array is expansive, an empty one too (2112). Cost:
    /// `Walker::element_type`, or two nodes when no type is expected.
    pub(super) fn enter_array(
        &mut self,
        node: ExprIdx,
        parts: &'a [ExprIdx],
        walk: Walk,
    ) -> Result<Flow, Stop> {
        self.push_frame(node, FrameKind::Parts, walk);
        let (ty, element) = if walk.expected.0 == NONE {
            let g = &mut self.annot.c.g;
            let element = super::super::decl::variable(g);
            (constructor(g, ARRAY, &[element]), element)
        } else {
            let element = self
                .element_type(walk.expected, GENERIC)
                .map_err(|_clash| self.clash(node))?;
            (walk.expected, element)
        };
        self.w.values.extend_from_slice(&[0, NONE, ty.0, NONE]);
        let slots = self.w.values.len();
        self.w.values.resize(slots + parts.len(), element.0);
        self.next_expression()
    }

    /// `type_construct` (4675-4775), up to its first argument. Cost:
    /// `Walker::constructor` and `Walker::construct_types`.
    pub(super) fn enter_construct(&mut self, node: ExprIdx, walk: Walk) -> Result<Flow, Stop> {
        let arena = self.annot.arena;
        let expression = arena.get_expanded_expr(node);
        let ExpressionDesc::Pexp_construct(lid, arguments) = &expression.pexp_desc else {
            unreachable!("a constructor");
        };
        let loc = expression.pexp_loc.0;
        let member = self.constructor(lid, walk.expected, POSITIVE, loc)?;
        let flags = self.decls.members[member as usize].flags;
        if flags & MEMBER_RESULT != 0 {
            return Err(Stop::Declined(Declined::GadtConstructor));
        }
        let arity = (flags >> MEMBER_ARGS_SHIFT) as usize;
        let written = arena.expr_list(arguments.txt);
        // `normalize_constructor_expr_args` (1311-1315).
        let provided = match written {
            [one] if arity > 1 => match &arena.get_expanded_expr(*one).pexp_desc {
                ExpressionDesc::Pexp_tuple(parts) => arena.expr_list(*parts).len(),
                _ => 1,
            },
            written => written.len(),
        };
        let tuple = provided > 1 && arity == 1;
        if provided != arity && !tuple {
            let count = provided as u32;
            return Err(self.refuse(ErrorKind::ConstructorArityMismatch, loc, count));
        }
        self.push_frame(node, FrameKind::Parts, walk);
        let slot = self.w.values.len();
        self.w
            .values
            .extend_from_slice(&[NONEXPANSIVE, member, NONE, NONE]);
        let expected = match walk.expected.0 {
            NONE => walk.expected,
            _ => self.instance_of(walk.expected),
        };
        let ty = self
            .construct_types(member, expected)
            .map_err(|_clash| self.clash(node))?;
        self.w.values[slot + 2] = ty.0;
        if tuple {
            let ty = self.w.values.pop().expect("one argument");
            self.w.values[slot + 3] = ty;
            self.tuple_types(provided, Ty(ty), GENERIC)
                .map_err(|_clash| self.refuse(ErrorKind::ExprTypeClash, arguments.loc.0, NONE))?;
        }
        self.next_expression()
    }

    /// The next part of the innermost frame, or its answer when there is none
    /// left. O(1); the last time O(parts) for a tuple of which no type was
    /// expected, no step.
    pub(super) fn next_expression(&mut self) -> Result<Flow, Stop> {
        let arena = self.annot.arena;
        let frame = *self.w.frames.last().expect("a frame is open");
        let (base, state) = (frame.base as usize, frame.state as usize);
        let slots = base + PARTS;
        let count = self.w.values.len() - slots;
        if state < count {
            let written = match &arena.get_expanded_expr(frame.node).pexp_desc {
                ExpressionDesc::Pexp_tuple(parts) | ExpressionDesc::Pexp_array(parts) => {
                    arena.expr_list(*parts)
                }
                ExpressionDesc::Pexp_construct(_, parts) => arena.expr_list(parts.txt),
                ExpressionDesc::Pexp_variant(tag) => arena.expr_list(tag.1.txt),
                _ => unreachable!("an expression with a list of parts"),
            };
            let part = match written {
                [one] if count > 1 => match &arena.get_expanded_expr(*one).pexp_desc {
                    ExpressionDesc::Pexp_tuple(parts) => arena.expr_list(*parts)[state],
                    _ => unreachable!("the arguments were counted"),
                },
                written => written[state],
            };
            let ty = Ty(self.w.values[slots + state]);
            return Ok(self.child(part, frame.walk.expect(ty)));
        }
        let &[flags, member, ty, tag] = &self.w.values[base..slots] else {
            unreachable!("{PARTS} slots");
        };
        if member != NONE {
            let (owner, _) = self.owner(member);
            if self.members_of(owner).private {
                let loc = self.location(frame.node);
                return Err(self.refuse(ErrorKind::PrivateType, loc, NONE));
            }
        }
        if ty == NONE
            && let ExpressionDesc::Pexp_variant(_) = &arena.get_expanded_expr(frame.node).pexp_desc
        {
            return self.leave_variant(flags, tag);
        }
        let ty = if ty == NONE {
            self.tuple_of_parts(slots)
        } else {
            self.instance_of(Ty(ty))
        };
        self.pop_frame();
        Ok(self.done(frame.node, Typed { ty, flags }, member))
    }

    /// The tuple of the types in the slots from `slots` on. O(parts), no step.
    pub(super) fn tuple_of_parts(&mut self, slots: usize) -> Ty {
        let g = &mut self.annot.c.g;
        let b = g.lists.len() as u32;
        let parts = &self.w.values[slots..];
        let head = TUPLE | (parts.len() as u32) << 8;
        g.lists.extend(parts.iter().map(|&part| Ty(part)));
        let level = g.level;
        g.push(Node { head, level, a: NONE, b })
    }

    /// A part is typed. O(1).
    pub(super) fn resume_parts(&mut self, frame: usize, part: Typed) -> Result<Flow, Stop> {
        let open = self.w.frames[frame];
        let base = open.base as usize;
        self.w.values[base] &= part.flags;
        self.w.values[base + PARTS + open.state as usize] = part.ty.0;
        self.w.frames[frame].state += 1;
        self.next_expression()
    }
}
