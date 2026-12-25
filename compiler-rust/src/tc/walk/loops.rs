//! Loops, `break` and `continue` (CHECKER_REWRITE.md 10.22, decisions 125 to
//! 127). (R5b-6)

use super::super::Stop;
use super::super::decl::{predefined_index, variable};
use super::super::expand::ExpandMode;
use super::super::graph::{CONSTR, NONE, Ty, VAR};
use super::super::pattern::constructor;
use super::super::scope::BinderKind;
use super::expr::{BOOL, UNIT};
use super::{ErrorKind, Flow, Frame, FrameKind, IN_FINALLY, IN_LOOP, Typed, Walk, Walker};
use crate::parse_arena::{ExprIdx, PatIdx};
use crate::parser::ast::{ExpressionDesc, PatternDesc};

const INT: u32 = predefined_index("int");
const ARRAY: u32 = predefined_index("array");
const ITERABLE: u32 = predefined_index("iterable");
const ASYNC_ITERABLE: u32 = predefined_index("asyncIterable");

impl<'a> Walker<'a> {
    /// `Pexp_break` and `Pexp_continue` (compiler/ml/typecore.ml:3354-3395): the
    /// error `outside` when no loop is around the node, and `finally` when one is,
    /// but outside of the `finally` it is in. O(1).
    pub(super) fn enter_jump(
        &mut self,
        node: ExprIdx,
        outside: ErrorKind,
        finally: ErrorKind,
        walk: Walk,
    ) -> Result<Flow, Stop> {
        self.w.rows.unbridged = true;
        if walk.flags & IN_LOOP == 0 {
            let loc = self.location(node);
            let kind = if walk.flags & IN_FINALLY == 0 {
                outside
            } else {
                finally
            };
            return Err(self.refuse(kind, loc, NONE));
        }
        self.predefined(node, UNIT, 0, walk)
    }

    /// `Pexp_while` (3396-3415). State 0 is the condition, 1 the body. One node
    /// and [`Walker::statement`].
    pub(super) fn enter_while(&mut self, node: ExprIdx, condition: ExprIdx, walk: Walk) -> Flow {
        self.w.rows.unbridged = true;
        self.push_frame(node, FrameKind::While, walk);
        let bool = self.nullary(BOOL);
        self.child(condition, walk.expect(bool))
    }

    /// The condition or the body is typed.
    pub(super) fn resume_while(&mut self, frame: usize, child: Typed) -> Result<Flow, Stop> {
        let open = self.w.frames[frame];
        let expression = self.annot.arena.get_expanded_expr(open.node);
        let ExpressionDesc::Pexp_while(_, body) = &expression.pexp_desc else {
            unreachable!("the frame of a while");
        };
        if open.state == 0 {
            self.w.frames[frame].state = 1;
            return Ok(self.statement(*body, open.walk.in_loop()));
        }
        self.leave_loop(open, *body, child)
    }

    /// The body of a loop is typed: the loop is `unit`, and it is expansive.
    fn leave_loop(&mut self, open: Frame, body: ExprIdx, child: Typed) -> Result<Flow, Stop> {
        self.leave_statement(body, child, true)?;
        if open.kind != FrameKind::While {
            self.leave_scope();
        }
        self.pop_frame();
        self.predefined(open.node, UNIT, 0, open.walk)
    }

    /// `Pexp_for` (3416-3454). State 0 is the low bound, 1 the high one, 2 the
    /// body. A node a bound, one for the index, [`Walker::index`] and
    /// [`Walker::statement`].
    pub(super) fn enter_for(&mut self, node: ExprIdx, low: ExprIdx, walk: Walk) -> Flow {
        self.w.rows.unbridged = true;
        self.push_frame(node, FrameKind::For, walk);
        let int = self.nullary(INT);
        self.child(low, walk.expect(int))
    }

    /// A bound or the body is typed.
    pub(super) fn resume_for(&mut self, frame: usize, child: Typed) -> Result<Flow, Stop> {
        let open = self.w.frames[frame];
        let expression = self.annot.arena.get_expanded_expr(open.node);
        let ExpressionDesc::Pexp_for(parts) = &expression.pexp_desc else {
            unreachable!("the frame of a for");
        };
        let (index, _, high, _, body) = **parts;
        self.w.frames[frame].state += 1;
        match open.state {
            0 => {
                let int = self.nullary(INT);
                Ok(self.child(high, open.walk.expect(int)))
            }
            1 => {
                let int = self.nullary(INT);
                self.loop_index(open.node, index, int)?;
                Ok(self.statement(body, open.walk.in_loop()))
            }
            _ => self.leave_loop(open, body, child),
        }
    }

    /// `Pexp_for_of` and `Pexp_for_await_of` (3455-3542). State 0 is the
    /// collection, 1 the body. [`Walker::element_of`], [`Walker::index`] and
    /// [`Walker::statement`].
    pub(super) fn enter_for_of(&mut self, node: ExprIdx, collection: ExprIdx, walk: Walk) -> Flow {
        self.w.rows.unbridged = true;
        self.push_frame(node, FrameKind::ForOf, walk);
        self.child(collection, walk.infer())
    }

    /// The collection or the body is typed.
    pub(super) fn resume_for_of(&mut self, frame: usize, child: Typed) -> Result<Flow, Stop> {
        let open = self.w.frames[frame];
        let expression = self.annot.arena.get_expanded_expr(open.node);
        let (parts, awaits) = match &expression.pexp_desc {
            ExpressionDesc::Pexp_for_of(parts) => (parts, false),
            ExpressionDesc::Pexp_for_await_of(parts) => (parts, true),
            _ => unreachable!("the frame of a for .. of"),
        };
        let (index, collection, body) = **parts;
        if open.state == 0 {
            self.w.frames[frame].state = 1;
            let element = self.element_of(collection, child.ty, awaits)?;
            self.loop_index(open.node, index, element)?;
            return Ok(self.statement(body, open.walk.in_loop()));
        }
        self.leave_loop(open, body, child)
    }

    /// The type of the elements of a collection of type `ty`, which is an
    /// `iterable` or becomes one, or an `asyncIterable` with `awaits`. Without it an
    /// `array` will do (3462-3482), but not a private abbreviation of one; one of
    /// an `iterable` will (`unify_exp_types_through_private`, 464-480).
    ///
    /// OCaml tries the unifications one after another and undoes each that
    /// fails. The argument is a new variable, so which of them passes is decided
    /// by the head: one or two head expansions, 2 nodes and one unification.
    fn element_of(&mut self, collection: ExprIdx, ty: Ty, awaits: bool) -> Result<Ty, Stop> {
        let wanted = if awaits { ASYNC_ITERABLE } else { ITERABLE };
        let head = self.head_of(ty);
        let (ty, container) = match head.tag() {
            VAR => (ty, wanted),
            CONSTR if head.a == wanted => (ty, wanted),
            CONSTR if head.a == ARRAY && !awaits => (ty, ARRAY),
            _ => {
                let opened = self.annot.c.expand_head(ty, ExpandMode::Opt).unwrap_or(ty);
                let node = self.node_of(opened);
                if node.tag() != CONSTR || node.a != wanted {
                    return Err(self.clash(collection));
                }
                (opened, wanted)
            }
        };
        let g = &mut self.annot.c.g;
        let element = variable(g);
        let expected = constructor(g, container, &[element]);
        self.unify_exp(collection, ty, expected)?;
        Ok(element)
    }

    /// The scope of the body of the loop `node`, with its index of type `ty`
    /// (3427-3440): a name or `_`, else `Invalid_for_loop_index`. An index that is
    /// not used is warning 35, at the whole loop (3436).
    ///
    /// Cost: [`Walker::pattern`] of one node, and 2 steps for a name: bound and
    /// taken back.
    fn loop_index(&mut self, node: ExprIdx, index: PatIdx, ty: Ty) -> Result<(), Stop> {
        let pattern = self.annot.arena.get_pat(index);
        if !matches!(
            pattern.ppat_desc,
            PatternDesc::Ppat_any | PatternDesc::Ppat_var(_)
        ) {
            let loc = pattern.ppat_loc.0;
            return Err(self.refuse(ErrorKind::InvalidForLoopIndex, loc, NONE));
        }
        self.begin_patterns();
        let mark = self.w.variables.len();
        self.pattern(index, ty, BinderKind::Index)?;
        if let Some(&binder) = self.w.variables.get(mark) {
            let loc = self.location(node);
            self.annot.scopes.binders.loc[binder.0 as usize] = loc;
        }
        self.arm_variables(mark as u32);
        self.annot.scopes.enter();
        self.bind_variables(mark as u32);
        Ok(())
    }
}
