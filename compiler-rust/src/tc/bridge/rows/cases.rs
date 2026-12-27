//! The cases of a `switch` and the handlers of a `try` as today's lowering reads them
//! (CHECKER_REWRITE.md 10.24, decision 166).

use super::builder::Builder;
use crate::parse_arena::CaseList;
use crate::parser::ast::PatternDesc;
use crate::types::tast_arena::TCaseList;
use crate::types::type_expr::TypeExprRef;
use crate::types::typedtree::{Case, TExprIdx};

impl<'b, 'a: 'b> Builder<'b, 'a> {
    /// The guard and the body of each case, in their order. O(cases).
    pub(super) fn open_cases(&mut self, cases: CaseList) {
        for case in self.parsed.case_list(cases) {
            self.children(case.pc_guard);
            self.child(case.pc_rhs);
        }
    }

    /// The cases, whose guards and bodies `made` starts with: those of the values and those
    /// of the exceptions (`split_cases`, compiler/ml/typecore.ml:2870-2876). 1 step a case
    /// and [`Builder::pattern`].
    ///
    /// Each body gets the type of the whole, `ty`, not its own: `M.t` in one case and `u` in
    /// another can be equal (compiler/ml/typecore.ml:4169).
    pub(super) fn cases(
        &mut self,
        cases: CaseList,
        made: &[TExprIdx],
        ty: TypeExprRef,
    ) -> [TCaseList; 2] {
        let written = self.parsed.case_list(cases);
        let mut values = Vec::with_capacity(written.len());
        let mut exceptions = Vec::new();
        let mut made = made.iter().copied();
        for case in written {
            #[cfg(test)]
            crate::tc::steps::tick();
            let (pattern, list) = match self.parsed.get_pat(case.pc_lhs).ppat_desc {
                PatternDesc::Ppat_exception(below) => (below, &mut exceptions),
                _ => (case.pc_lhs, &mut values),
            };
            let root = self.root(pattern);
            let guard = case.pc_guard.map(|_| made.next().expect("a guard"));
            let body = made.next().expect("a body");
            self.typed.expr_mut(body).exp_type = ty;
            list.push(Case {
                c_lhs: self.pattern(root),
                c_guard: guard,
                c_rhs: body,
            });
        }
        [values, exceptions].map(|cases| self.typed.push_cases(cases))
    }
}
