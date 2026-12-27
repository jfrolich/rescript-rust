//! Arrays and lists with spreads, `[1, ...x]` and `list{1, ...x, 2}` (CHECKER_REWRITE.md
//! 10.24).

use super::super::super::decl::predefined_index;
use super::builder::Builder;
use crate::parse_arena::{LidentIdx, LocIdx, Located, PosIdx};
use crate::parser::ast::{SpreadElement, SpreadKind};
use crate::types::type_expr::TypeExprRef;
use crate::types::typedtree::{ExpressionDesc, TExprIdx};

const LIST: u32 = predefined_index("list");

impl<'b, 'a: 'b> Builder<'b, 'a> {
    /// The arrays or lists of type `ty` that a literal with spreads concatenates
    /// (`Ast_spread.parts`, compiler/ml/ast_spread.ml:47): what is spread, and between
    /// them a literal of the items, which a list puts before the next spread. `made` are the
    /// elements. The walk typed those and none of these literals, whose places are
    /// ghosts. 1 step an element.
    pub(super) fn spread_parts(
        &mut self,
        kind: SpreadKind,
        elements: &[SpreadElement],
        made: &[TExprIdx],
        ty: TypeExprRef,
    ) -> Vec<TExprIdx> {
        let parsed = self.parsed;
        let place = |element: &SpreadElement| parsed.get_expr(element.expr()).pexp_loc;
        let mut parts = Vec::new();
        // The first item since the last spread.
        let mut from = 0;
        for (at, element) in elements.iter().enumerate() {
            #[cfg(test)]
            crate::tc::steps::tick();
            let spread = matches!(element, SpreadElement::Pspread(_));
            if !spread && at + 1 < elements.len() {
                continue;
            }
            let end = if spread { at } else { at + 1 };
            let items = &made[from..end];
            match kind {
                SpreadKind::Spread_array => {
                    if let ([first, ..], [.., last]) = (&elements[from..end], &elements[from..end])
                    {
                        let (start, _) = self.span(place(first));
                        let (_, stop) = self.span(place(last));
                        let desc = ExpressionDesc::Texp_array(self.typed.push_expr_list(items));
                        let loc = parsed.push_typecheck_ghost_span(start, stop);
                        parts.push(self.node(desc, loc, ty));
                    }
                    if spread {
                        parts.push(made[at]);
                    }
                }
                SpreadKind::Spread_list => {
                    let (_, stop) = self.span(place(element));
                    let mut tail = if spread {
                        made[at]
                    } else {
                        let loc = parsed.push_typecheck_ghost_span(stop, stop);
                        self.list_part(parsed.expr_nil(), 0, &[], loc, ty)
                    };
                    for (item, &value) in elements[from..end].iter().zip(items).rev() {
                        let (start, _) = self.span(place(item));
                        let loc = parsed.push_typecheck_ghost_span(start, stop);
                        tail = self.list_part(parsed.expr_cons(), 1, &[value, tail], loc, ty);
                    }
                    parts.push(tail);
                }
            }
            from = at + 1;
        }
        parts
    }

    /// Where a location starts and ends. O(1).
    fn span(&self, loc: LocIdx) -> (PosIdx, PosIdx) {
        (self.parsed.loc_start_idx(loc), self.parsed.loc_end_idx(loc))
    }

    /// `[]` or `::`, the constructor at `position` of a list, of `parts`. O(1).
    fn list_part(
        &mut self,
        lid: LidentIdx,
        position: u32,
        parts: &[TExprIdx],
        loc: LocIdx,
        ty: TypeExprRef,
    ) -> TExprIdx {
        let constructor = self.constructor_of(LIST, position);
        let parts = self.typed.push_expr_list(parts);
        let desc = ExpressionDesc::Texp_construct(Located { txt: lid, loc }, constructor, parts);
        self.node(desc, loc, ty)
    }
}
