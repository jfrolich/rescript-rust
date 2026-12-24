//! Applications (CHECKER_REWRITE.md 10.22). R5b-3 owns the file from the
//! skeleton on, which has the call without labels.

use super::super::decl::variable;
use super::super::expand::ExpandMode;
use super::super::graph::{ARROW, NONE, Ty, VAR};
use super::super::scope::{Warning, WarningKind};
use super::super::{Declined, Stop};
use super::{CALLEE, ErrorKind, Flow, FrameKind, Typed, Walk, Walker};
use crate::parse_arena::ExprIdx;
use crate::parser::ast::{ExpressionDesc, PexpApply};

impl<'a> Walker<'a> {
    /// `Pexp_apply` (compiler/ml/typecore.ml:2808-2901) of a function to all its
    /// arguments, none with a label.
    ///
    /// Slots: the callee's type, the result, then the type of each parameter: a
    /// unification may link the arrow to an abbreviation of it, so its parts are
    /// kept and not the arrow. State 0 is the callee, state `i` argument `i - 1`.
    ///
    /// Cost: O(arguments); of the children's answers, [`Walker::commit_callee`]
    /// once, and at the end the lowering of the callee's type and one unification.
    pub(super) fn enter_apply(
        &mut self,
        node: ExprIdx,
        apply: PexpApply,
        walk: Walk,
    ) -> Result<Flow, Stop> {
        if apply.transformed_jsx {
            return Err(Stop::Declined(Declined::Jsx));
        }
        let args = self.annot.arena.apply_args(apply.args);
        if apply.partial || args.iter().any(|(label, _)| !label.is_nolabel()) {
            return Err(Stop::Declined(Declined::Labels));
        }
        self.push_frame(node, FrameKind::Apply, walk);
        // 2811: one more level, for a function that does not return.
        self.annot.c.g.begin_def();
        let callee = Walk {
            flags: CALLEE,
            ..walk.infer()
        };
        Ok(self.child(apply.funct, callee))
    }

    /// The callee or an argument is typed: the next argument, or the result.
    pub(super) fn resume_apply(&mut self, frame: usize, child: Typed) -> Result<Flow, Stop> {
        let arena = self.annot.arena;
        let open = self.w.frames[frame];
        let ExpressionDesc::Pexp_apply(apply) = &arena.get_expanded_expr(open.node).pexp_desc
        else {
            unreachable!("the frame of an application");
        };
        let args = arena.apply_args(apply.args);
        let base = open.base as usize;
        if open.state == 0 {
            self.commit_callee(
                apply.funct,
                child.ty,
                args.iter().map(|&(_, argument)| argument),
            )?;
        }
        if let Some(&(_, argument)) = args.get(open.state as usize) {
            self.w.frames[frame].state += 1;
            let expected = Ty(self.w.values[base + 2 + open.state as usize]);
            return Ok(self.child(argument, open.walk.expect(expected)));
        }
        // 4629-4631: known only now to be too few, after the arguments' errors.
        if self.w.values.len() - (base + 2) != args.len() {
            return Err(self.wrong_count(apply.funct, args.len()));
        }
        let callee = Ty(self.w.values[base]);
        let result = Ty(self.w.values[base + 1]);
        self.pop_frame();
        self.annot.c.g.end_def();
        // `unify_var env (newvar ()) funct.exp_type` (2842): the variable is
        // new, so what remains is the lowering.
        self.lower(apply.funct, callee)?;
        let typed = Typed {
            ty: result,
            flags: 0,
        };
        self.result(open.node, open.walk, typed, NONE)
    }

    /// The type of the callee, committed to a call with `args`
    /// (compiler/ml/typecore.ml:2826-2829, 4498-4540): a variable becomes an arrow of
    /// new variables, with warning 20 for each argument when the function
    /// returns anything at all, so nothing. Then the slots of the frame are
    /// pushed. A type that is no arrow, and more arguments than parameters, are
    /// `Stop::Error` (`Apply_non_function`, `Uncurried_arity_mismatch`).
    ///
    /// Cost: `Checker::lower_args`, a head expansion or two, and for a
    /// variable `args + 2` nodes and one unification; no step of its own.
    fn commit_callee(
        &mut self,
        function: ExprIdx,
        callee: Ty,
        args: impl ExactSizeIterator<Item = ExprIdx>,
    ) -> Result<(), Stop> {
        // 2827-2829.
        self.annot.c.g.end_def();
        self.annot.c.lower_args(callee);
        self.annot.c.g.begin_def();
        self.w.values.push(callee.0);
        let slot = self.w.values.len();
        self.w.values.push(NONE);
        let count = args.len() as u32;
        let head = self
            .annot
            .c
            .expand_head(callee, ExpandMode::Safe)
            .map_err(|_clash| self.clash(function))?;
        let node = self.annot.c.g.nodes[head.0 as usize];
        if node.tag() == VAR {
            if node.level >= self.annot.c.g.level {
                for argument in args {
                    let loc = self.annot.arena.get_expr(argument).pexp_loc.0;
                    self.annot.scopes.warnings.push(Warning {
                        kind: WarningKind::UnusedArgument,
                        loc,
                        a: 0,
                        b: 0,
                    });
                }
            }
            for _ in 0..count {
                let ty = variable(&mut self.annot.c.g);
                self.w.values.push(ty.0);
            }
            let result = variable(&mut self.annot.c.g);
            self.w.values[slot] = result.0;
            let arrow = self.arrow(slot + 1, result);
            return self.unify_exp(function, head, arrow);
        }
        if node.tag() != ARROW {
            let loc = self.location(function);
            return Err(self.refuse(ErrorKind::ApplyNonFunction, loc, NONE));
        }
        let params = node.b as usize..(node.b + node.arity()) as usize;
        let params = &self.annot.c.g.params[params];
        if params.iter().any(|param| param.label != NONE) {
            return Err(Stop::Declined(Declined::Labels));
        }
        // 4531: too many are found before an argument is typed.
        if count > node.arity() {
            return Err(self.wrong_count(function, count as usize));
        }
        self.w.values[slot] = node.a;
        self.w.values.extend(params.iter().map(|param| param.ty.0));
        Ok(())
    }

    /// `Uncurried_arity_mismatch` at the function of a call with `count`
    /// arguments. O(1).
    #[cold]
    fn wrong_count(&mut self, function: ExprIdx, count: usize) -> Stop {
        let loc = self.location(function);
        self.refuse(ErrorKind::UncurriedArityMismatch, loc, count as u32)
    }
}
