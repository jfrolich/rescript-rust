//! JS string values decode valid UTF-8 runs and map invalid bytes to Latin-1.
#[cfg(test)]
pub(super) fn string_value(s: &str) -> String {
    let bytes = crate::string_literal::bytes_of(s);
    let mut result = String::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        let (valid, _, len) = crate::string_literal::get_utf_8_uchar(&bytes, i);
        if valid {
            result.push_str(std::str::from_utf8(&bytes[i..i + len]).expect("valid UTF-8"));
            i += len;
        } else {
            result.push(char::from(bytes[i]));
            i += 1;
        }
    }
    result
}

/// Decode directly into the AST's string storage, without a temporary allocation
/// per quoted field. A four-byte window also avoids materializing Latin-1 bytes.
pub(super) fn arena_string<'a>(s: &str, alloc: &'a oxc_allocator::Allocator) -> &'a str {
    use oxc_allocator::StringBuilder;
    if s.is_ascii() || s.chars().any(|c| c as u32 > 0xff) {
        return alloc.alloc_str(s);
    }
    let mut out = StringBuilder::with_capacity_in(s.len(), alloc);
    let mut bytes = s.chars().map(|c| c as u8);
    let mut window = [0; 4];
    let mut len = 0;
    loop {
        while len < 4 {
            let Some(b) = bytes.next() else { break };
            window[len] = b;
            len += 1;
        }
        if len == 0 {
            break;
        }
        let (valid, codepoint, width) = crate::string_literal::get_utf_8_uchar(&window[..len], 0);
        let consumed = if valid {
            out.push(char::from_u32(codepoint).expect("valid UTF-8 scalar"));
            width
        } else {
            out.push(char::from(window[0]));
            1
        };
        window.copy_within(consumed..len, 0);
        len -= consumed;
    }
    out.into_str()
}

/// Raw payloads use the legacy all-or-nothing UTF-8 decoding rule: if any
/// byte sequence is invalid, retain the original internal string in its entirety.
/// Validate with a four-byte stack window, then decode into arena storage. This
/// avoids the temporary byte Vec used by the legacy raw printer.
pub(super) fn arena_raw<'a>(s: &str, alloc: &'a oxc_allocator::Allocator) -> &'a str {
    if s.is_ascii() || s.chars().any(|c| c as u32 > 0xff) {
        return alloc.alloc_str(s);
    }
    let mut bytes = s.chars().map(|c| c as u8);
    let mut window = [0; 4];
    let mut len = 0;
    loop {
        while len < 4 {
            let Some(b) = bytes.next() else { break };
            window[len] = b;
            len += 1;
        }
        if len == 0 {
            return arena_string(s, alloc);
        }
        let (valid, _, width) = crate::string_literal::get_utf_8_uchar(&window[..len], 0);
        if !valid {
            return alloc.alloc_str(s);
        }
        window.copy_within(width..len, 0);
        len -= width;
    }
}

/// What a function body starts with: its directive, and the empty statements
/// of the `;` that is spelled with.
pub(super) struct Prologue<'a> {
    pub directives: oxc_allocator::Vec<'a, oxc_ast::ast::Directive<'a>>,
    pub empty: oxc_allocator::Vec<'a, oxc_ast::ast::Statement<'a>>,
}

/// The directive `text` of a function body: legacy prints the supplied text
/// followed by a `;`, even when it already ends in one. `Err` for a text that
/// is not one string. O(length), and one parse.
pub(super) fn directive<'a>(text: &str, ast: &oxc_ast::builder::AstBuilder<'a>) -> Result<Prologue<'a>, super::Unsupported> {
    use oxc_allocator::{GetAllocator, StringBuilder};
    let allocator = ast.allocator();
    let mut source = StringBuilder::from_str_in(arena_string(text, allocator), allocator);
    source.push(';');
    let mut parsed =
        oxc_parser::Parser::new(allocator, source.into_str(), oxc_span::SourceType::mjs()).parse();
    let empty = |s: &_| matches!(s, oxc_ast::ast::Statement::EmptyStatement(_));
    if !parsed.diagnostics.is_empty()
        || parsed.program.directives.len() != 1
        || !parsed.program.comments.is_empty()
        || !parsed.program.body.iter().all(empty)
    {
        return Err(super::Unsupported("non-string function directive"));
    }
    // A span is a position of the source map: these are of `text`.
    oxc_ast_visit::VisitMut::visit_program(&mut super::builder_shape::NoSpans, &mut parsed.program);
    Ok(Prologue { directives: parsed.program.directives, empty: parsed.program.body })
}

/// `printer::convert_ident_cow`, written into reusable block-local scratch.
pub(super) fn module_field<'a>(s: &str, out: &'a mut String) -> &'a str {
    out.clear();
    let (s, _) = member_form(s);
    if crate::js_ir::printer::is_js_keyword_or_global(s) {
        out.push_str("$$");
    }
    for (i, c) in s.chars().enumerate() {
        if c.is_ascii_alphanumeric() || matches!(c, '_' | '$') {
            out.push(c);
        } else {
            out.push_str(match c {
                '*' => "$star",
                '\'' => "$p",
                '!' => "$bang",
                '>' => "$great",
                '<' => "$less",
                '=' => "$eq",
                '+' => "$plus",
                '-' if i == 0 => "$neg",
                '-' => "$",
                '@' => "$at",
                '^' => "$caret",
                '/' => "$slash",
                '|' => "$pipe",
                '.' => "$dot",
                '%' => "$percent",
                '~' => "$tilde",
                '#' => "$hash",
                ':' => "$colon",
                '?' => "$question",
                '&' => "$amp",
                '(' => "$lpar",
                ')' => "$rpar",
                '{' | '}' => "$lbrace",
                '[' => "$lbrack",
                ']' => "$rbrack",
                _ => "$unknown",
            });
        }
    }
    out.as_str()
}

/// The name a member is read by, without the quotes of an exotic one, and
/// whether it is written behind a point. O(length of the name).
pub(super) fn member_form(name: &str) -> (&str, bool) {
    let name = name
        .strip_prefix("\\\"")
        .and_then(|s| s.strip_suffix('"'))
        .unwrap_or(name);
    let mut chars = name.chars();
    let dot = matches!(chars.next(), Some(c) if c.is_ascii_alphabetic() || c == '_' || c == '$')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$');
    (name, dot)
}

/// Canonical i64 text is a numeric index; leading zeros, +, -0 and overflow
/// remain strings (js_ir/printer.rs::print_property_access).
pub(super) fn numeric_member(name: &str) -> Option<i64> {
    let digits = name.strip_prefix('-').unwrap_or(name);
    let canonical = name == "0" || matches!(digits.as_bytes(), [b'1'..=b'9', ..]);
    canonical.then(|| name.parse::<i64>().ok()).flatten()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn arena_strings_match_byte_decoder() {
        let alloc = oxc_allocator::Allocator::default();
        for s in [
            "plain",
            "é",
            "Ã©",
            "ð\u{9f}\u{98}\u{80}",
            "ä¸",
            "💡",
            "__proto__",
        ] {
            assert_eq!(arena_string(s, &alloc), string_value(s));
        }
        for byte in 0..=255 {
            let s = char::from(byte).to_string();
            assert_eq!(arena_string(&s, &alloc), string_value(&s));
        }
    }
    #[test]
    fn module_fields_match_legacy_mangling() {
        let mut scratch = String::new();
        for s in [
            "default",
            "let",
            "Object",
            "value",
            "a-b",
            "-x",
            "*'!><=+@^/|.%~#:?&(){}[]é",
            "\\\"Foo\\\"",
        ] {
            assert_eq!(
                module_field(s, &mut scratch),
                crate::js_ir::printer::convert_ident_cow(s)
            );
        }
    }
}
