//! The cases of a `switch` and the handlers of a `try` as today's lowering reads them
//! (CHECKER_REWRITE.md 10.24, decision 166).

use super::builder::Builder;
use crate::parse_arena::CaseList;
use crate::types::tast_arena::TCaseList;
use crate::types::typedtree::{Case, TExprIdx};

impl<'b, 'a: 'b> Builder<'b, 'a> {
    /// The guard and the body of each case, in their order. O(cases).
    pub(super) fn open_cases(&mut self, cases: CaseList) {
        for case in self.parsed.case_list(cases) {
            self.children(case.pc_guard);
            self.child(case.pc_rhs);
        }
    }

    /// The cases, whose guards and bodies `made` starts with. 1 step a case and
    /// [`Builder::pattern`].
    pub(super) fn cases(&mut self, cases: CaseList, made: &[TExprIdx]) -> TCaseList {
        let written = self.parsed.case_list(cases);
        let mut cases = Vec::with_capacity(written.len());
        let mut made = made.iter().copied();
        for case in written {
            #[cfg(test)]
            crate::tc::steps::tick();
            let root = self.root(case.pc_lhs);
            cases.push(Case {
                c_lhs: self.pattern(root),
                c_guard: case.pc_guard.map(|_| made.next().expect("a guard")),
                c_rhs: made.next().expect("a body"),
            });
        }
        self.typed.push_cases(cases)
    }
}
