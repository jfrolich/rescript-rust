//! Templates, `` `a${x}` `` and `` tag`a${x}` `` (CHECKER_REWRITE.md 10.24).

use super::builder::Builder;
use crate::parser::ast::{PexpTaggedTemplate, PexpTemplate};
use crate::string_literal::template_from_source;
use crate::types::typedtree::{ExpressionDesc, TExprIdx};

impl Builder<'_, '_> {
    /// `Pexp_template` (compiler/ml/typecore.ml:2745) with its values made. A template
    /// without one is a template too. O(bytes of its text and values).
    pub(super) fn template(
        &mut self,
        template: &PexpTemplate,
        values: &[TExprIdx],
    ) -> ExpressionDesc {
        let segments = template.source_segments.iter().map(|source| {
            template_from_source(self.parsed.get_string(source.txt))
                .expect("the walk refused the text")
        });
        ExpressionDesc::Texp_template {
            segments: segments.collect(),
            values: self.typed.push_expr_list(values),
        }
    }

    /// `Pexp_tagged_template` (compiler/ml/typecore.ml:2773), whose text may mean nothing:
    /// `made` are the tag and the values. O(bytes of its text and values).
    pub(super) fn tagged_template(
        &mut self,
        template: &PexpTaggedTemplate,
        made: &[TExprIdx],
    ) -> ExpressionDesc {
        let sources = template.raw_sources.iter();
        ExpressionDesc::Texp_tagged_template {
            tag: made[0],
            raw_sources: sources
                .map(|source| self.parsed.get_string(source.txt).to_string())
                .collect(),
            values: self.typed.push_expr_list(&made[1..]),
        }
    }
}
