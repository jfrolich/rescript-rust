//! Loops, `break` and `continue` as today's lowering reads them (CHECKER_REWRITE.md
//! 10.24, decision 166).

use super::super::super::scope::Binder;
use super::super::forms::{self, Loop, PatForm, asked};
use super::builder::Builder;
use crate::ident::Ident;
use crate::types::typedtree::{ExpressionDesc, TExprIdx};

impl<'b, 'a: 'b> Builder<'b, 'a> {
    /// The bounds, the condition or the collection, then the body. O(1).
    pub(super) fn open_loop(&mut self, form: Loop) {
        match form {
            Loop::Break | Loop::Continue => {}
            Loop::While(first, body) | Loop::Of(_, first, body, _) => {
                self.children([first, body]);
            }
            Loop::For(_, [low, high], _, body) => self.children([low, high, body]),
        }
    }

    /// `form`, whose children are `made` (compiler/ml/typecore.ml:3354-3542). O(1) and
    /// [`Builder::pattern`] of an index.
    pub(super) fn a_loop(&mut self, form: Loop, made: &[TExprIdx]) -> ExpressionDesc {
        match form {
            Loop::Break => ExpressionDesc::Texp_break,
            Loop::Continue => ExpressionDesc::Texp_continue,
            Loop::While(..) => ExpressionDesc::Texp_while(made[0], made[1]),
            Loop::For(index, _, direction, _) => {
                let root = self.root(index);
                let ident = self.loop_variable(root, "_for");
                let index = self.pattern(root);
                ExpressionDesc::Texp_for(ident, index, made[0], made[1], direction, made[2])
            }
            Loop::Of(variable, _, _, awaits) => {
                let written = Box::new(self.parsed.get_pat(variable).clone());
                let root = self.root(variable);
                if awaits {
                    let ident = self.loop_variable(root, "_for_await_of");
                    ExpressionDesc::Texp_for_await_of(ident, written, made[0], made[1])
                } else {
                    let ident = self.loop_variable(root, "_for_of");
                    ExpressionDesc::Texp_for_of(ident, written, made[0], made[1])
                }
            }
        }
    }

    /// The variable of a loop, at `root` of the pool; `_` is a new one named `unnamed`
    /// (compiler/ml/typecore.ml:3441, 3506). O(1).
    fn loop_variable(&self, root: u32, unnamed: &str) -> Ident {
        let pat = self.held.w.pats.rows[root as usize];
        match asked(forms::pattern(pat)) {
            PatForm::Variable => self.types.ident(Binder(pat.a)),
            _ => self.ctx.create_ident(unnamed),
        }
    }
}
