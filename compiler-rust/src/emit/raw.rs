//! Verbatim holes in otherwise canonical oxc output. Inserted text is never
//! scanned again, so what a programmer writes there is not read as a hole.
use crate::js_ir::printer::advance_position;
use std::ops::Range;

#[derive(Clone, Copy)]
pub(super) struct Piece<'a> {
    pub text: &'a str,
    pub before: &'static str,
    pub after: &'static str,
    pub eats: Eats,
}

/// What goes with the hole of a piece. One byte.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Eats {
    Nothing,
    /// The `;` after it: the piece is a whole statement.
    Semicolon,
    /// The `, ` after it: it is the first part of a sequence.
    CommaAfter,
    /// The `, ` before it: it is the last part of a sequence.
    CommaBefore,
}

/// Where the text codegen wrote went when the pieces were put into it, for the
/// source map: lines and UTF-16 columns, both from zero.
#[derive(Default)]
pub(super) struct Moves {
    /// The end of what was read of codegen's text, and of what was written.
    read: (usize, usize),
    written: (usize, usize),
    /// One per piece, in the order of the text.
    pieces: Vec<Move>,
    /// The first piece [`Moves::moved`] has not come to.
    next: usize,
    /// Tokens moved and pieces passed.
    #[cfg(test)]
    pub steps: usize,
}

/// The place `from..to` of codegen's text became `at..end` of the file.
struct Move {
    from: (usize, usize),
    to: (usize, usize),
    at: (usize, usize),
    end: (usize, usize),
}

impl Moves {
    fn copied(&mut self, text: &str) {
        advance_position(&mut self.read.0, &mut self.read.1, text);
        advance_position(&mut self.written.0, &mut self.written.1, text);
    }

    fn replaced(&mut self, hole: &str, piece: Piece<'_>) {
        let (from, at) = (self.read, self.written);
        advance_position(&mut self.read.0, &mut self.read.1, hole);
        for text in [piece.before, piece.text, piece.after] {
            advance_position(&mut self.written.0, &mut self.written.1, text);
        }
        self.pieces.push(Move { from, to: self.read, at, end: self.written });
    }

    /// Where the position `token` of codegen's text is in the file; that of a
    /// hole is the start of its piece. The tokens come in the order of the
    /// text: O(1) beside the pieces passed.
    pub fn moved(&mut self, token: (usize, usize)) -> (usize, usize) {
        while self.pieces.get(self.next).is_some_and(|piece| piece.from <= token) {
            self.next += 1;
            #[cfg(test)]
            {
                self.steps += 1;
            }
        }
        #[cfg(test)]
        {
            self.steps += 1;
        }
        let Some(piece) = self.next.checked_sub(1).map(|last| &self.pieces[last]) else { return token };
        if token < piece.to {
            piece.at
        } else if token.0 == piece.to.0 {
            (piece.end.0, piece.end.1 + token.1 - piece.to.1)
        } else {
            (piece.end.0 + token.0 - piece.to.0, token.1)
        }
    }
}

/// Optional oracle evidence, copied directly from the raw IR payload, not from
/// reparsing the emitted output. Ranges are byte offsets in the complete file.
#[derive(Clone, Debug)]
pub struct RawSegment {
    /// Programmer text decoded from the compiler's internal byte-string form.
    pub text: String,
    /// The exact range occupied by that text, excluding legacy wrapping.
    pub text_range: Range<usize>,
    /// The entire substitution, including wrapping and statement termination.
    pub replacement_range: Range<usize>,
    /// JavaScript to restore when masking this substitution: what stood there,
    /// with a name for the hole.
    pub placeholder: String,
}

/// One left-to-right pass over codegen's buffer, never over inserted text:
/// each `prefix`, a number and a `$` gives way to that `piece`. `prefix` is in
/// nothing else of `code`, and a hole is printed once
/// ([`super::builder::Builder::hole`]): both are asserted. `seen` says after it
/// which pieces were printed. O(bytes).
pub(super) fn fill<'p>(
    code: &str,
    prefix: &str,
    piece: impl Fn(usize) -> Piece<'p>,
    seen: &mut [bool],
    output: &mut String,
    mut audit: Option<&mut Vec<RawSegment>>,
    mut moves: Option<&mut Moves>,
) {
    if seen.is_empty() {
        output.push_str(code);
        return;
    }
    let mut cursor = 0;
    while let Some(offset) = code[cursor..].find(prefix) {
        let start = cursor + offset;
        let number = start + prefix.len();
        let digits = code[number..].find('$').expect("a hole ends in a `$`");
        let id = code[number..number + digits].parse::<usize>().expect("the number of a piece");
        let mut end = number + digits + 1;
        assert!(!std::mem::replace(&mut seen[id], true), "a piece is printed once");
        let piece = piece(id);
        let mut before = start;
        match piece.eats {
            Eats::Nothing => {}
            Eats::Semicolon => {
                assert!(code[end..].starts_with(';'), "the piece is a statement");
                end += 1;
            }
            Eats::CommaAfter => {
                assert!(code[end..].starts_with(", "), "the piece begins a sequence");
                end += 2;
            }
            Eats::CommaBefore => {
                assert!(code[cursor..start].ends_with(", "), "the piece ends a sequence");
                before -= 2;
            }
        }
        output.push_str(&code[cursor..before]);
        if let Some(moves) = moves.as_deref_mut() {
            moves.copied(&code[cursor..before]);
            moves.replaced(&code[before..end], piece);
        }
        let replacement_start = output.len();
        output.push_str(piece.before);
        let text_start = output.len();
        output.push_str(piece.text);
        let text_end = output.len();
        output.push_str(piece.after);
        // The parentheses of a sequence in JSX are not the programmer's text.
        if let Some(audit) = audit.as_deref_mut()
            && matches!(piece.eats, Eats::Nothing | Eats::Semicolon)
        {
            audit.push(RawSegment {
                text: piece.text.into(),
                text_range: text_start..text_end,
                replacement_range: replacement_start..output.len(),
                placeholder: code[before..end].replace(prefix, "raw$"),
            });
        }
        cursor = end;
    }
    output.push_str(&code[cursor..]);
}

/// Raw text meets no IR identifiers. Statements keep surrounding newlines and
/// their trailing semicolon, except comment-only snippets. Expressions use the
/// existing classifier's grouping rule; arrow bodies and expression statements
/// add the legacy outer parentheses. No new parser is used by the emitter.
#[derive(Clone, Copy)]
pub(super) enum RawContext {
    Expression,
    Arrow,
    Statement,
}

/// What a parse of raw JavaScript says of it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum RawClass {
    /// Statements.
    Statement,
    /// Statements that are only a comment.
    Comment,
    /// A literal: as a statement it is not printed, or only its comment.
    Literal,
    /// An expression printed in parentheses.
    Grouped,
    /// An expression printed as it is.
    Plain,
}

/// The class of `code`, and the comment that leads it when it is a literal.
/// One parse: O(length).
pub(super) fn raw_class(code: &str, statement: bool) -> (RawClass, Option<String>) {
    use crate::binary_ast::ppx::{
        JsExpClassification, JsStmtClassification, classify_js_exp, classify_js_stmt,
    };
    if statement {
        let comment = matches!(classify_js_stmt(code), JsStmtClassification::JsStmtComment);
        return (if comment { RawClass::Comment } else { RawClass::Statement }, None);
    }
    match classify_js_exp(code) {
        JsExpClassification::JsLiteral { comment } => (RawClass::Literal, comment),
        class if crate::js_ir::printer::raw_js_expression_needs_paren_classified(code, &class) => {
            (RawClass::Grouped, None)
        }
        _ => (RawClass::Plain, None),
    }
}

impl RawClass {
    /// What stands before and after the text, and what goes with its hole. A
    /// statement stands on lines of its own wherever it is, a comment alone is
    /// written as it is (`js_dump.ml:729-735`): the lowering makes neither an
    /// operand. O(1).
    pub(super) fn wrapping(self, context: RawContext) -> (&'static str, &'static str, Eats) {
        let grouped = match (self, context) {
            (RawClass::Statement, _) => return ("\n", "\n", Eats::Nothing),
            (RawClass::Comment, RawContext::Statement) => return ("", "", Eats::Semicolon),
            (RawClass::Comment, _) => return ("", "", Eats::Nothing),
            // Legacy drops the literal and may keep only one leading comment.
            // Keeping the entire payload would violate that rule.
            (RawClass::Literal, RawContext::Statement) => {
                unreachable!("`Builder::piece` writes the comment of a literal used as a statement")
            }
            (RawClass::Grouped, _) => true,
            (RawClass::Literal | RawClass::Plain, _) => false,
        };
        let outer = matches!(context, RawContext::Arrow | RawContext::Statement);
        match (grouped, outer) {
            (false, false) => ("", "", Eats::Nothing),
            (true, true) => ("((", "))", Eats::Nothing),
            _ => ("(", ")", Eats::Nothing),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const X: Piece<'_> = Piece { text: "x", before: "", after: "", eats: Eats::Nothing };

    #[test]
    fn inserted_text_is_not_scanned() {
        let piece = Piece { text: "/* \u{7}0$ */ x(  1 )", before: "(", after: ")", eats: Eats::Nothing };
        let mut output = String::new();
        let mut audit = Vec::new();
        fill("let x = \u{7}0$;", "\u{7}", |_| piece, &mut [false], &mut output, Some(&mut audit), None);
        assert_eq!(output, "let x = (/* \u{7}0$ */ x(  1 ));");
        assert_eq!(&output[audit[0].text_range.clone()], piece.text);
        assert_eq!(audit[0].placeholder, "raw$0$");
    }

    #[test]
    fn a_piece_that_is_not_printed_is_not_seen() {
        let mut seen = [false; 2];
        fill("\u{7}1$;", "\u{7}", |_| X, &mut seen, &mut String::new(), None, None);
        assert_eq!(seen, [false, true]);
    }

    #[test]
    #[should_panic(expected = "a piece is printed once")]
    fn a_hole_printed_twice_is_a_defect() {
        fill("\u{7}0$; \u{7}0$;", "\u{7}", |_| X, &mut [false], &mut String::new(), None, None);
    }

    #[test]
    fn raw_utf8_decode_is_all_or_nothing_like_legacy() {
        let alloc = oxc_allocator::Allocator::default();
        assert_eq!(
            super::super::literal::arena_raw("caf\u{c3}\u{a9}", &alloc),
            "café"
        );
        let invalid = "caf\u{c3}\u{a9}\u{ff}";
        assert_eq!(super::super::literal::arena_raw(invalid, &alloc), invalid);
    }
}
