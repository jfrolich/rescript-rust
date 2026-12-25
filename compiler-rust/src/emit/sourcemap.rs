//! Token coordinates for the opt-in printer. Synthetic rows identify mapping
//! events, not JavaScript source: column zero is a start, columns one and two
//! are end markers. This makes end-token exclusion unambiguous even when two
//! original source locations overlap. Original positions are resolved by the
//! legacy builder, including UTF-16 columns and imported source files.
use crate::intern::StrIdx;
use crate::js_ir::source_map::{SourceMapBuilder, SourceMapMode, inline_comment, linked_comment};
use crate::lambda::{LamLoc, LamLocTable};
use oxc_span::{SPAN, Span};
use std::{
    collections::HashMap,
    num::NonZeroU32,
    path::{Path, PathBuf},
    sync::Arc,
};

/// Output metadata shared with the legacy source-map writer.
pub struct Options<'a> {
    /// Generated output file.
    pub target: &'a Path,
    /// Default ReScript source file.
    pub source: &'a Path,
    /// Linked, hidden or inline attachment.
    pub mode: SourceMapMode,
    /// Include original source text in JSON.
    pub sources_content: bool,
    /// Optional sourceRoot URL.
    pub source_root: &'a str,
    /// Location table of the emitted JS arena.
    pub locations: Arc<LamLocTable>,
}

/// The span by which a node of the builder holds the position `loc` until
/// [`super::start::place`] gives it to a token: the number of the handle, with
/// an end no row has. [`SPAN`] for none. Two nodes have one position when their
/// spans are equal, since the table keeps an equal location once. This and
/// [`held`] are all that knows the form. O(1).
pub(super) fn holding(loc: LamLoc) -> Span {
    loc.number()
        .map_or(SPAN, |number| Span::new(number.get(), u32::MAX))
}

/// The position a node with the span `span` holds. O(1).
pub(super) fn held(span: Span) -> Option<LamLoc> {
    NonZeroU32::new(span.start)
        .filter(|_| span.end == u32::MAX)
        .map(LamLoc::from_number)
}

/// `loc` when it is a place in a source: a ghost is no mark
/// (js_source_map.ml:180). O(1).
pub(super) fn real(locations: &LamLocTable, loc: Option<LamLoc>) -> Option<LamLoc> {
    loc.filter(|loc| {
        locations
            .get(*loc)
            .is_some_and(|l| !l.loc_ghost && l.loc_start.cnum >= 0)
    })
}

/// The rows of the synthetic source of one file, one per token that has a
/// position. A node has one for each place it is printed in, so a node that
/// was copied is marked in both.
pub(super) struct Spans {
    locations: Arc<LamLocTable>,
    /// Where the marks of a row end; they begin where those before it end.
    ends: Vec<u32>,
    /// A position, and the columns from it to the token, below zero when it is
    /// behind the start of the token.
    marks: Vec<(LamLoc, i32)>,
    /// Which rows have their token: `oxc_codegen` maps the `{` of a `switch`
    /// with the span of its keyword again.
    given: Vec<bool>,
    default_source: PathBuf,
    columns: HashMap<StrIdx, Option<Vec<usize>>>,
    /// Nodes placed, rows made and tokens read.
    #[cfg(test)]
    pub steps: usize,
}
impl Spans {
    pub fn new(locations: Arc<LamLocTable>, default_source: &Path) -> Self {
        Self {
            locations,
            ends: Vec::new(),
            marks: Vec::new(),
            given: Vec::new(),
            default_source: default_source.into(),
            columns: HashMap::new(),
            #[cfg(test)]
            steps: 0,
        }
    }
    /// The span of one more token, which the nodes at `marks` begin with, from
    /// the outermost: the position of each, and the columns from it to the
    /// token. `oxc_codegen` leaves out a mapping whose span is that of the one
    /// before, so no two tokens share a row. O(marks).
    pub fn row(&mut self, marks: impl IntoIterator<Item = (LamLoc, i32)>) -> Span {
        #[cfg(test)]
        {
            self.steps += 1;
        }
        // Past the capacity a row is no longer right, which `fits` tells.
        let start = u32::try_from(self.ends.len() * 3)
            .unwrap_or(u32::MAX)
            .min(u32::MAX - 3);
        self.marks.extend(marks);
        self.ends.push(self.marks.len() as u32);
        Span::new(start, start + 2)
    }
    /// Whether every row has numbers of its own: up to 1.4 billion.
    pub fn fits(&self) -> bool {
        u32::try_from(self.ends.len() * 3 + 3).is_ok() && u32::try_from(self.marks.len()).is_ok()
    }
    pub fn source_text(&self) -> String {
        "  \n".repeat(self.ends.len())
    }
    /// The mappings of the first token of a span, at its generated position.
    /// O(its nodes).
    pub fn add_token(
        &mut self,
        builder: &mut SourceMapBuilder,
        line: u32,
        column: u32,
        generated_line: usize,
        generated_column: usize,
    ) {
        #[cfg(test)]
        {
            self.steps += 1;
        }
        if column != 0 {
            return;
        }
        let row = line as usize;
        // The source text ends in a line of its own.
        let Some(&end) = self.ends.get(row) else {
            return;
        };
        // All at once: the rows are made before the text is printed.
        self.given.resize(self.ends.len(), false);
        if std::mem::replace(&mut self.given[row], true) {
            return;
        }
        let start = row.checked_sub(1).map_or(0, |before| self.ends[before]);
        for at in start as usize..end as usize {
            let (handle, columns) = self.marks[at];
            let column = generated_column as i64 - i64::from(columns);
            self.add_mark(builder, handle, generated_line, usize::try_from(column).expect("a node begins on the line of its first token"));
        }
    }
    fn add_mark(
        &mut self,
        builder: &mut SourceMapBuilder,
        handle: LamLoc,
        generated_line: usize,
        generated_column: usize,
    ) {
        let Self {
            locations,
            default_source,
            columns,
            ..
        } = self;
        let loc = locations.get(handle).expect("located span").loc_start;
        let index = columns.entry(loc.file_name).or_insert_with(|| {
            let file = locations
                .file_name(loc.file_name)
                .filter(|s| !s.is_empty() && *s != "_none_")
                .map(Path::new)
                .unwrap_or(default_source);
            std::fs::read_to_string(crate::js_ir::source_map::absolute_path(file))
                .ok()
                .map(|text| utf16_columns(&text))
        });
        let original_column = match index {
            Some(columns) => columns
                .get(loc.cnum.max(0) as usize)
                .copied()
                .unwrap_or_else(|| *columns.last().unwrap()),
            None => loc.column().max(0) as usize,
        };
        builder.add_resolved_mapping(
            generated_line,
            generated_column,
            loc.file_name,
            loc.line.saturating_sub(1).max(0) as usize,
            original_column,
        );
    }
}

// One source-sized allocation, no allocations per token. Indexing by byte
// offset also permits arbitrary order from inlining, not just monotone offsets.
fn utf16_columns(text: &str) -> Vec<usize> {
    let mut columns = vec![0; text.len() + 1];
    let mut column = 0;
    for (offset, ch) in text.char_indices() {
        columns[offset] = column;
        column = if ch == '\n' {
            0
        } else {
            column + ch.len_utf16()
        };
        columns[offset + ch.len_utf8()] = column;
    }
    columns
}

impl Options<'_> {
    pub(super) fn builder(&self) -> SourceMapBuilder {
        SourceMapBuilder::new(
            self.target,
            self.source,
            self.source_root.into(),
            self.sources_content,
        )
        .with_lam_locs(self.locations.clone())
    }
    pub(super) fn attach(
        &self,
        mut code: String,
        builder: SourceMapBuilder,
    ) -> (String, Option<String>) {
        let json = builder.json();
        match self.mode {
            SourceMapMode::Linked => {
                code.push_str(&linked_comment(Path::new(&format!(
                    "{}.map",
                    self.target.display()
                ))));
                (code, Some(json))
            }
            SourceMapMode::Hidden => (code, Some(json)),
            SourceMapMode::Inline => {
                code.push_str(&inline_comment(&json));
                (code, None)
            }
            SourceMapMode::None => (code, None),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        intern::StrIdx,
        location::{Location, Position},
    };
    use std::collections::HashMap;

    #[test]
    fn utf16_columns_index_unicode_and_newlines() {
        let text = "a😀z\n界x";
        let columns = utf16_columns(text);
        assert_eq!(columns[5], 3);
        assert_eq!(columns[7], 0);
        assert_eq!(columns[10], 1);
    }

    #[test]
    fn large_synthetic_file_uses_one_start_token_per_located_literal() {
        use oxc_allocator::Allocator;
        use oxc_ast::{ast::*, builder::AstBuilder};
        use oxc_codegen::{Codegen, CodegenOptions};
        use oxc_span::SourceType;
        use oxc_syntax::number::NumberBase;

        const N: usize = 100_000;
        let temp = tempfile::tempdir().unwrap();
        let source = temp.path().join("Large.res");
        std::fs::write(&source, "0\n".repeat(N)).unwrap();
        let mut locations = LamLocTable::located(Arc::new(HashMap::new()));
        let handles: Vec<_> = (0..N)
            .map(|n| {
                locations.intern(Location::from_positions(
                    Position::new(StrIdx(0), n as i32 + 1, n as i32 * 2, n as i32 * 2),
                    Position::new(StrIdx(0), n as i32 + 1, n as i32 * 2, n as i32 * 2 + 1),
                ))
            })
            .collect();
        let locations = Arc::new(locations);
        let mut spans = Spans::new(locations.clone(), &source);
        let alloc = Allocator::default();
        let b = AstBuilder::new(&alloc);
        let mut body = oxc_allocator::Vec::new_in(&b);
        for loc in handles {
            let value = Expression::new_numeric_literal(
                spans.row([(loc, 0)]),
                0.0,
                None,
                NumberBase::Decimal,
                &b,
            );
            body.push(Statement::new_expression_statement(SPAN, value, &b));
        }
        let text = spans.source_text();
        let ast = Program::new(
            SPAN,
            SourceType::mjs(),
            &text,
            oxc_allocator::Vec::new_in(&b),
            None,
            oxc_allocator::Vec::new_in(&b),
            body,
            &b,
        );
        let output = Codegen::new()
            .with_options(CodegenOptions {
                source_map_path: Some(source.clone()),
                ..crate::emit::program::codegen_options()
            })
            .build(&ast);
        assert_eq!(output.code.lines().count(), N);
        let mut builder =
            SourceMapBuilder::new(&temp.path().join("Large.js"), &source, String::new(), false)
                .with_lam_locs(locations);
        let map = output.map.unwrap();
        assert_eq!(map.get_tokens().count(), N);
        for token in map.get_tokens() {
            spans.add_token(
                &mut builder,
                token.get_src_line(),
                token.get_src_col(),
                token.get_dst_line() as usize,
                token.get_dst_col() as usize,
            );
        }
        assert_eq!(spans.steps, 2 * N);
        assert_eq!(spans.columns.len(), 1);
        let json: serde_json::Value = serde_json::from_str(&builder.json()).unwrap();
        assert_eq!(json["mappings"].as_str().unwrap().split(';').count(), N);
    }

    #[test]
    fn spans_and_token_rebasing_are_one_row_per_located_node() {
        let mut locations = LamLocTable::located(Arc::new(HashMap::new()));
        let mut handles = Vec::new();
        const N: usize = 100_000;
        for n in 0..N {
            handles.push(locations.intern(Location::from_positions(
                Position::new(StrIdx(0), n as i32 + 1, n as i32 * 3, n as i32 * 3),
                Position::new(StrIdx(0), n as i32 + 1, n as i32 * 3, n as i32 * 3 + 1),
            )));
        }
        let locations = Arc::new(locations);
        let mut spans = Spans::new(locations.clone(), Path::new("missing.res"));
        let mut builder = SourceMapBuilder::new(
            Path::new("out.js"),
            Path::new("missing.res"),
            String::new(),
            false,
        )
        .with_lam_locs(locations);
        let mut visited = 0;
        for (n, loc) in handles.into_iter().enumerate() {
            let span = spans.row([(loc, 0)]);
            assert_eq!(span.start as usize, n * 3);
            // Start, closing delimiter, postfix: exactly three constant-time
            // dispatches per node, only the first enters the output builder.
            for column in 0..3 {
                spans.add_token(&mut builder, n as u32, column, n, column as usize);
                visited += 1;
            }
        }
        assert_eq!(visited, N * 3);
        assert_eq!(spans.steps, N * 4);
        assert_eq!(spans.ends.len(), N);
        assert_eq!(spans.source_text().len(), N * 3);
        let json: serde_json::Value = serde_json::from_str(&builder.json()).unwrap();
        assert_eq!(json["mappings"].as_str().unwrap().split(';').count(), N);
        assert!(!json["mappings"].as_str().unwrap().contains(','));
        assert!(spans.fits());
        assert_eq!(holding(LamLoc::NONE), SPAN);
        assert_eq!((held(SPAN), held(spans.row([]))), (None, None));
        let loc = LamLoc::for_test(0);
        assert_eq!(held(holding(loc)), Some(loc));
    }
}
