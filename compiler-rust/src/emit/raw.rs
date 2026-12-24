//! Verbatim holes in otherwise canonical oxc output. Inserted text is never
//! scanned again, so what a programmer writes there is not read as a hole.
use super::Unsupported;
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
/// which pieces were printed. `Err` is that of a piece. O(bytes).
pub(super) fn fill<'p>(
    code: &str,
    prefix: &str,
    piece: impl Fn(usize) -> Result<Piece<'p>, Unsupported>,
    seen: &mut [bool],
    output: &mut String,
    mut audit: Option<&mut Vec<RawSegment>>,
) -> Result<(), Unsupported> {
    if seen.is_empty() {
        output.push_str(code);
        return Ok(());
    }
    let mut cursor = 0;
    while let Some(offset) = code[cursor..].find(prefix) {
        let start = cursor + offset;
        let number = start + prefix.len();
        let digits = code[number..].find('$').expect("a hole ends in a `$`");
        let id = code[number..number + digits].parse::<usize>().expect("the number of a piece");
        let mut end = number + digits + 1;
        assert!(!std::mem::replace(&mut seen[id], true), "a piece is printed once");
        let piece = piece(id)?;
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
    Ok(())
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
        fill("let x = \u{7}0$;", "\u{7}", |_| Ok(piece), &mut [false], &mut output, Some(&mut audit)).unwrap();
        assert_eq!(output, "let x = (/* \u{7}0$ */ x(  1 ));");
        assert_eq!(&output[audit[0].text_range.clone()], piece.text);
        assert_eq!(audit[0].placeholder, "raw$0$");
    }

    #[test]
    fn a_piece_that_is_not_printed_is_not_seen() {
        let mut seen = [false; 2];
        fill("\u{7}1$;", "\u{7}", |_| Ok(X), &mut seen, &mut String::new(), None).unwrap();
        assert_eq!(seen, [false, true]);
    }

    #[test]
    #[should_panic(expected = "a piece is printed once")]
    fn a_hole_printed_twice_is_a_defect() {
        fill("\u{7}0$; \u{7}0$;", "\u{7}", |_| Ok(X), &mut [false], &mut String::new(), None).unwrap();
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
