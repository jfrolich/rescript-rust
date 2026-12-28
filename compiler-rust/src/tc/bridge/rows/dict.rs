//! `dict{..}` as today's lowering reads it (CHECKER_REWRITE.md 10.24, decision 166).

use super::builder::Builder;
use crate::parse_arena::Located;
use crate::parser::ast::DictEntry;
use crate::types::typedtree::{DictEntry as TypedDictEntry, ExpressionDesc, TExprIdx};

impl<'b, 'a: 'b> Builder<'b, 'a> {
    /// The values and the spreads, in the order written. O(entries).
    pub(super) fn open_dict(&mut self, entries: &[DictEntry]) {
        self.children(entries.iter().map(|entry| match entry {
            DictEntry::Pdict_entry(_, value) | DictEntry::Pdict_spread(value) => *value,
        }));
    }

    /// `Pexp_dict` (compiler/ml/typecore.ml:3246-3267), whose entries are `made`.
    /// O(entries) and their keys.
    pub(super) fn dict(&mut self, entries: &[DictEntry], made: &[TExprIdx]) -> ExpressionDesc {
        let parsed = self.parsed;
        let entries = entries.iter().zip(made).map(|(entry, &value)| {
            #[cfg(test)]
            crate::tc::steps::tick();
            match entry {
                DictEntry::Pdict_entry(key, _) => {
                    let key = Located {
                        txt: parsed.get_string(key.txt).to_string(),
                        loc: key.loc,
                    };
                    TypedDictEntry::Tdict_entry(key, value)
                }
                DictEntry::Pdict_spread(_) => TypedDictEntry::Tdict_spread(value),
            }
        });
        ExpressionDesc::Texp_dict(self.typed.push_dict_entries(entries))
    }
}
