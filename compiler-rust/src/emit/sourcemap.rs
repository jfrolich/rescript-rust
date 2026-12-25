//! Token coordinates for the opt-in printer. Synthetic rows identify mapping
//! events, not JavaScript source: column zero is a start, columns one and two
//! are end markers. This makes end-token exclusion unambiguous even when two
//! original source locations overlap. Original positions are resolved by the
//! legacy builder, including UTF-16 columns and imported source files.
use super::Unsupported;
use crate::intern::StrIdx;
use crate::js_ir::source_map::{SourceMapBuilder, SourceMapMode, inline_comment, linked_comment};
use crate::lambda::{LamLoc, LamLocTable};
use oxc_span::{SPAN, Span};
use std::{
    cell::RefCell,
    collections::HashMap,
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

/// The tokens that several located nodes begin with, or whose node begins
/// before them. Their synthetic rows follow those of `Spans::rows`.
#[derive(Default)]
struct Joined {
    /// Where the marks of a token end; they begin where those before it end.
    ends: Vec<u32>,
    /// A position, and the columns from it to the token, below zero when it is
    /// behind the start of the token.
    marks: Vec<(LamLoc, i32)>,
}

pub(super) struct Spans {
    locations: Arc<LamLocTable>,
    rows: RefCell<Vec<LamLoc>>,
    joined: RefCell<Joined>,
    /// Which synthetic rows have their token: `oxc_codegen` maps the `{` of a
    /// `switch` with the span of its keyword again.
    given: RefCell<Vec<bool>>,
    default_source: PathBuf,
    columns: RefCell<HashMap<StrIdx, Option<Vec<usize>>>>,
    #[cfg(test)]
    operations: std::cell::Cell<usize>,
}
impl Spans {
    pub fn new(locations: Arc<LamLocTable>, default_source: &Path) -> Self {
        Self {
            locations,
            rows: RefCell::new(Vec::new()),
            joined: RefCell::default(),
            given: RefCell::default(),
            default_source: default_source.into(),
            columns: RefCell::new(HashMap::new()),
            #[cfg(test)]
            operations: std::cell::Cell::new(0),
        }
    }
    pub fn is_located(&self, loc: Option<LamLoc>) -> bool {
        loc.and_then(|l| self.locations.get(l))
            .is_some_and(|l| !l.loc_ghost && l.loc_start.cnum >= 0)
    }
    pub fn span(&self, loc: Option<LamLoc>) -> Result<Span, Unsupported> {
        #[cfg(test)]
        self.operations.set(self.operations.get() + 1);
        if !self.is_located(loc) {
            return Ok(SPAN);
        }
        let mut rows = self.rows.borrow_mut();
        let start = u32::try_from(rows.len())
            .ok()
            .and_then(|n| n.checked_mul(3))
            .filter(|n| *n <= u32::MAX / 3 - 3)
            .ok_or(Unsupported("source map: span capacity"))?;
        rows.push(loc.expect("located mapping"));
        Ok(Span::new(start, start + 2))
    }
    /// The span of a token that is `at` columns behind the start of what
    /// begins with it, for the nodes `chain` that do, from the outermost: the
    /// span of each and its own column from that start. A span is in at most one
    /// chain, so with [`Spans::again`] there are at most three rows a node,
    /// which [`Spans::span`] leaves room for. O(nodes).
    pub fn join(&self, chain: &[(Span, i32)], at: i32) -> Span {
        if let [(span, start)] = *chain
            && start == at
        {
            return span;
        }
        let rows = self.rows.borrow();
        let mut joined = self.joined.borrow_mut();
        joined.marks.extend(chain.iter().map(|(span, start)| (rows[span.start as usize / 3], at - start)));
        let end = joined.marks.len() as u32;
        joined.ends.push(end);
        let start = (rows.len() + joined.ends.len() - 1) as u32 * 3;
        Span::new(start, start + 2)
    }
    /// Whether two spans of [`Spans::span`] have one position. O(1).
    pub fn is_one(&self, left: Span, right: Span) -> bool {
        let rows = self.rows.borrow();
        left == right
            || left != SPAN
                && right != SPAN
                && rows[left.start as usize / 3] == rows[right.start as usize / 3]
    }
    /// Another span of the position `span` has: `oxc_codegen` leaves out a
    /// mapping whose span is that of the one before. At most once a span, which
    /// can be in a chain of [`Spans::join`] too. O(1).
    pub fn again(&self, span: Span) -> Span {
        let rows = self.rows.borrow();
        let mut joined = self.joined.borrow_mut();
        joined.marks.push((rows[span.start as usize / 3], 0));
        let end = joined.marks.len() as u32;
        joined.ends.push(end);
        let start = (rows.len() + joined.ends.len() - 1) as u32 * 3;
        Span::new(start, start + 2)
    }
    pub fn source_text(&self) -> String {
        "  \n".repeat(self.rows.borrow().len() + self.joined.borrow().ends.len())
    }
    /// The mappings of the first token of a span, at its generated position.
    /// O(its nodes).
    pub fn add_token(
        &self,
        builder: &mut SourceMapBuilder,
        line: u32,
        column: u32,
        generated_line: usize,
        generated_column: usize,
    ) {
        #[cfg(test)]
        self.operations.set(self.operations.get() + 1);
        if column != 0 {
            return;
        }
        let rows = self.rows.borrow();
        let mut given = self.given.borrow_mut();
        if given.len() <= line as usize {
            // All at once: the spans are made before the text is printed. The
            // source text ends in a line of its own.
            given.resize(
                (rows.len() + self.joined.borrow().ends.len()).max(line as usize) + 1,
                false,
            );
        }
        if std::mem::replace(&mut given[line as usize], true) {
            return;
        }
        let Some(index) = (line as usize).checked_sub(rows.len()) else {
            return self.add_mark(builder, rows[line as usize], generated_line, generated_column);
        };
        let joined = self.joined.borrow();
        let Some(&end) = joined.ends.get(index) else { return };
        let start = index.checked_sub(1).map_or(0, |before| joined.ends[before]);
        for &(handle, columns) in &joined.marks[start as usize..end as usize] {
            let column = generated_column as i64 - i64::from(columns);
            self.add_mark(builder, handle, generated_line, usize::try_from(column).expect("a node begins on the line of its first token"));
        }
    }
    fn add_mark(&self, builder: &mut SourceMapBuilder, handle: LamLoc, generated_line: usize, generated_column: usize) {
        let loc = self.locations.get(handle).expect("located span").loc_start;
        let mut columns = self.columns.borrow_mut();
        let index = columns.entry(loc.file_name).or_insert_with(|| {
            let file = self
                .locations
                .file_name(loc.file_name)
                .filter(|s| !s.is_empty() && *s != "_none_")
                .map(Path::new)
                .unwrap_or(&self.default_source);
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
        let spans = Spans::new(locations.clone(), &source);
        let alloc = Allocator::default();
        let b = AstBuilder::new(&alloc);
        let mut body = oxc_allocator::Vec::new_in(&b);
        for loc in handles {
            let value = Expression::new_numeric_literal(
                spans.span(Some(loc)).unwrap(),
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
        assert_eq!(spans.operations.get(), 2 * N);
        assert_eq!(spans.columns.borrow().len(), 1);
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
        let spans = Spans::new(locations.clone(), Path::new("missing.res"));
        let mut builder = SourceMapBuilder::new(
            Path::new("out.js"),
            Path::new("missing.res"),
            String::new(),
            false,
        )
        .with_lam_locs(locations);
        let mut visited = 0;
        for (n, loc) in handles.into_iter().enumerate() {
            let span = spans.span(Some(loc)).unwrap();
            assert_eq!(span.start as usize, n * 3);
            // Start, closing delimiter, postfix: exactly three constant-time
            // dispatches per node, only the first enters the output builder.
            for column in 0..3 {
                spans.add_token(&mut builder, n as u32, column, n, column as usize);
                visited += 1;
            }
        }
        assert_eq!(visited, N * 3);
        assert_eq!(spans.operations.get(), N * 4);
        assert_eq!(spans.rows.borrow().len(), N);
        assert_eq!(spans.source_text().len(), N * 3);
        let json: serde_json::Value = serde_json::from_str(&builder.json()).unwrap();
        assert_eq!(json["mappings"].as_str().unwrap().split(';').count(), N);
        assert!(!json["mappings"].as_str().unwrap().contains(','));
        assert_eq!(spans.span(None).unwrap(), SPAN);
        assert_eq!(spans.span(Some(LamLoc::NONE)).unwrap(), SPAN);
        assert_eq!(spans.rows.borrow().len(), N);
    }
}
