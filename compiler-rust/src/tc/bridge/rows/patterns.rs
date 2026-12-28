//! The patterns of a unit as today's lowering reads them (R5c, CHECKER_REWRITE.md 10.24,
//! decision 166), from the pool of the walk: it has the splits, the `Some` of an optional
//! field and the binders, which the parse tree has not.

use super::super::super::graph::NONE;
use super::super::super::name_table::Name;
use super::super::super::pattern::{FIELD_OPTIONAL, Pat, PatConstant, PatKind, REST, TYPE_SPREAD};
use super::super::super::scope::Binder;
use super::super::forms::{self, PatForm, asked};
use super::builder::{Builder, noloc};
use crate::parse_arena::{LidentIdx, LocIdx, Located};
use crate::parser::ast::ClosedFlag;
use crate::types::LabelDescription;
use crate::types::typecore::{parse_bigint_literal, record_rest_excluded_labels};
use crate::types::typedtree::RowDescRef;
use crate::types::typedtree::{
    Constant, DictPatternEntry, IntervalBound, Pattern, PatternDesc, RecordPatternRest, TPatIdx,
};
use std::sync::Arc;

/// A row to enter, or one whose children are made.
pub(super) enum PatTask {
    Enter(u32),
    Leave(u32),
}

impl<'b, 'a: 'b> Builder<'b, 'a> {
    /// The pattern at `root` of the pool. A loop: 1 step a row and 1 a child.
    pub(super) fn pattern(&mut self, root: u32) -> TPatIdx {
        debug_assert!(self.pat_tasks.is_empty() && self.pats.is_empty());
        self.pat_tasks.push(PatTask::Enter(root));
        while let Some(task) = self.pat_tasks.pop() {
            match task {
                PatTask::Enter(row) => {
                    #[cfg(test)]
                    crate::tc::steps::tick();
                    self.pat_tasks.push(PatTask::Leave(row));
                    let pat = self.held.w.pats.rows[row as usize];
                    if pat.kind == PatKind::Or && pat.flags & TYPE_SPREAD != 0 {
                        let loc = LocIdx(self.held.w.pats.locs[row as usize]);
                        self.type_pattern = self.parsed.ghost_location(loc);
                    }
                    let (count, _) = self.parts(pat);
                    for at in (0..count).rev() {
                        let part = self.part(pat, at);
                        self.pat_tasks.push(PatTask::Enter(part));
                    }
                }
                PatTask::Leave(row) => {
                    let pat = self.held.w.pats.rows[row as usize];
                    let made = std::mem::take(&mut self.pats);
                    let first = made.len() - self.parts(pat).0;
                    let desc = self.pattern_desc(pat, &made[first..]);
                    let ty = self.types.convert(pat.ty);
                    // Nobody wrote what is in `#...t`: its tags and the or-patterns of
                    // them stand where it does, the arguments nowhere (`build_or_pat`,
                    // compiler/ml/typecore.ml:687, 708-737). No `#...t` is in another.
                    let loc = match self.held.w.pats.locs[row as usize] {
                        NONE if pat.kind == PatKind::Any => LocIdx(0),
                        NONE => self.type_pattern,
                        loc => LocIdx(loc),
                    };
                    let pattern = Pattern::new(desc, loc, ty, self.env);
                    self.pats = made;
                    self.pats.truncate(first);
                    self.pats.push(self.typed.push_pattern(pattern));
                }
            }
        }
        self.pats.pop().expect("the root")
    }

    /// How many patterns are below one, and the words each has in the list. O(1).
    fn parts(&self, pat: Pat) -> (usize, usize) {
        match asked(forms::pattern(pat)) {
            PatForm::Any | PatForm::Variable | PatForm::Constant | PatForm::Interval => (0, 1),
            PatForm::Alias => (1, 1),
            PatForm::Variant
            | PatForm::Tuple
            | PatForm::Construct
            | PatForm::Array
            | PatForm::Or => (self.held.w.pats.children(pat).1, 1),
            PatForm::Record => (self.held.w.pats.children(pat).1, 2),
            PatForm::Dict => (self.held.w.pats.children(pat).1, 3),
        }
    }

    /// The pool row of child `at`. O(1).
    fn part(&self, pat: Pat, at: usize) -> u32 {
        if matches!(asked(forms::pattern(pat)), PatForm::Alias) {
            return pat.first;
        }
        let (_, words) = self.parts(pat);
        let (first, _) = self.held.w.pats.children(pat);
        self.held.w.pats.lists[first + words * at + words - 1]
    }

    /// 1 step a child.
    fn pattern_desc(&mut self, pat: Pat, children: &[TPatIdx]) -> PatternDesc {
        #[cfg(test)]
        children.iter().for_each(|_| crate::tc::steps::tick());
        match asked(forms::pattern(pat)) {
            PatForm::Any => PatternDesc::Tpat_any,
            PatForm::Variable | PatForm::Alias => {
                let ident = self.types.ident(Binder(pat.a));
                let name = Located {
                    txt: ident.name().to_string(),
                    loc: LocIdx(self.held.scopes.binders.loc[pat.a as usize]),
                };
                match children {
                    [] => PatternDesc::Tpat_var(ident, name),
                    children => PatternDesc::Tpat_alias(children[0], ident, name),
                }
            }
            PatForm::Constant => PatternDesc::Tpat_constant(self.pattern_constant(pat.a)),
            PatForm::Interval => {
                let bound = |at| IntervalBound::from_constant(self.pattern_constant(at));
                PatternDesc::Tpat_interval(bound(pat.a), bound(pat.first))
            }
            PatForm::Tuple => PatternDesc::Tpat_tuple(self.typed.push_pattern_list(children)),
            PatForm::Array => PatternDesc::Tpat_array(self.typed.push_pattern_list(children)),
            PatForm::Construct => {
                let constructor = self.constructor(pat.a);
                let list = self.typed.push_pattern_list(children);
                // The lowering copies the name written and reads nothing of it.
                PatternDesc::Tpat_construct(noloc(self.parsed.none_lid()), constructor, list)
            }
            PatForm::Record => {
                let (first, _) = self.held.w.pats.children(pat);
                let mut fields = Vec::with_capacity(children.len());
                for (at, &child) in children.iter().enumerate() {
                    let word = self.held.w.pats.lists[first + 2 * at];
                    let label = self.label(word & !FIELD_OPTIONAL);
                    let written = word & FIELD_OPTIONAL != 0;
                    fields.push((noloc(self.parsed.none_lid()), label, child, written));
                }
                let rest =
                    (pat.flags & REST != 0).then(|| Box::new(self.record_rest(pat, &fields)));
                PatternDesc::Tpat_record(fields, ClosedFlag::Open, rest)
            }
            PatForm::Dict => {
                let (first, _) = self.held.w.pats.children(pat);
                let mut entries = Vec::with_capacity(children.len());
                for (at, &child) in children.iter().enumerate() {
                    let key = self.held.w.pats.lists[first + 3 * at];
                    let key = crate::intern::StrIdx::from_raw(key);
                    entries.push(DictPatternEntry {
                        tdp_key: noloc(self.parsed.get_string(key).to_string()),
                        tdp_pattern: child,
                        tdp_optional: self.held.w.pats.lists[first + 3 * at + 1] != 0,
                    });
                }
                PatternDesc::Tpat_dict(entries)
            }
            PatForm::Variant => {
                let tag = self.held.scopes.names.text(Name(pat.a)).to_string();
                PatternDesc::Tpat_variant(tag, children.first().copied(), RowDescRef(0))
            }
            PatForm::Or => PatternDesc::Tpat_or(children[0], children[1], None),
        }
    }

    /// The `...rest` of a record. The names left out are those of the fields written, and
    /// the tag's of an inline record. O(fields), and a binary search.
    fn record_rest(
        &mut self,
        pat: Pat,
        fields: &[(Located<LidentIdx>, Arc<LabelDescription>, TPatIdx, bool)],
    ) -> RecordPatternRest {
        let constructor = self
            .types
            .constructor(pat.ty)
            .and_then(|record| self.inline(record));
        let tag = constructor.and_then(|constructor| self.descriptions.tag_field(&constructor));
        let written = fields
            .iter()
            .map(|(_, label, _, _)| label.lbl_runtime_name.to_string())
            .collect();
        let binder = Binder(pat.a);
        let rest_ident = self.types.ident(binder);
        let rest_loc = LocIdx(self.held.scopes.binders.loc[pat.a as usize]);
        let scheme = self.held.scopes.binders.payload[pat.a as usize];
        let ty = self.held.w.schemes[scheme as usize].ty;
        RecordPatternRest {
            rest_loc,
            rest_name: Located {
                txt: rest_ident.name().to_string(),
                loc: rest_loc,
            },
            rest_ident,
            rest_type: self.types.convert(ty),
            excluded_runtime_labels: record_rest_excluded_labels(written, tag),
        }
    }

    fn pattern_constant(&self, row: u32) -> Constant {
        self.constant(self.held.w.pats.constants[row as usize])
    }

    /// The value of a literal of either kind of node. O(its text).
    pub(super) fn constant(&self, constant: PatConstant) -> Constant {
        let text = |at: u32| match at {
            NONE => "",
            at => self.parsed.get_string(crate::intern::StrIdx::from_raw(at)),
        };
        match constant {
            PatConstant::Int(value) => Constant::Int(i64::from(value)),
            PatConstant::Char(value) => Constant::Char(value),
            PatConstant::String(at) => Constant::String(text(at).to_string()),
            PatConstant::Float(at) => Constant::Float(text(at).to_string()),
            PatConstant::Bigint(at) => {
                let (positive, digits) = parse_bigint_literal(text(at));
                Constant::BigInt(positive, digits)
            }
        }
    }
}
