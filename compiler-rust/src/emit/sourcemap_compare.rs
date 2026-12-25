//! The mappings of two texts of one file that are laid out differently: that
//! of the printer in use and that of `oxc_codegen` (THREE_TREES 11.4, "T6y").
//!
//! A generated position is the JavaScript token it stands before, by number,
//! without the parentheses, commas and semicolons the two printers place
//! apart, and how many of the parentheses before that token are behind it.
use oxc_allocator::Allocator;
use oxc_parser::{Parser, config::TokensParserConfig};
use oxc_span::SourceType;

/// Where a mapping is in the file, and what it maps.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Mapped {
    token: usize,
    /// The `(` between the position and its token, and all before that token.
    behind: usize,
    parentheses: usize,
    source: String,
    line: i64,
    column: i64,
    /// The text at the position, to be read by a person.
    text: String,
}

/// The generated and the original position of each mapping, from zero, and
/// the source.
fn decode(map: &serde_json::Value) -> Vec<(usize, usize, usize, i64, i64)> {
    const DIGITS: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let (mut out, mut source, mut line, mut column) = (Vec::new(), 0, 0, 0);
    for (generated, mappings) in map["mappings"].as_str().unwrap().split(';').enumerate() {
        let mut at = 0;
        for mapping in mappings.split(',').filter(|mapping| !mapping.is_empty()) {
            let (mut fields, mut value, mut shift) = (Vec::new(), 0i64, 0);
            for digit in mapping.bytes() {
                let digit = DIGITS.iter().position(|d| *d == digit).unwrap() as i64;
                value |= (digit & 31) << shift;
                shift += 5;
                if digit & 32 == 0 {
                    fields.push(if value & 1 == 1 { -(value >> 1) } else { value >> 1 });
                    (value, shift) = (0, 0);
                }
            }
            let [columns, sources, lines, originals] = fields[..] else { panic!("a mapping of four fields") };
            (at, source, line, column) = (at + columns, source + sources, line + lines, column + originals);
            out.push((generated, at as usize, source as usize, line, column));
        }
    }
    out
}

/// The mappings of `map` in the file `code`, in order, and the tokens that
/// count. `Err` for a file that does not parse.
pub(super) fn mapped(code: &str, map: &str) -> Result<(Vec<Mapped>, Vec<String>), String> {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, code, SourceType::mjs().with_jsx(true))
        .with_config(TokensParserConfig)
        .parse();
    if !parsed.diagnostics.is_empty() {
        return Err(format!("{:?}", parsed.diagnostics[0]));
    }
    let all: Vec<_> = parsed.tokens.iter().map(|token| (token.start() as usize, &code[token.start() as usize..token.end() as usize])).filter(|(_, text)| !text.is_empty()).collect();
    // `{x}` for `{x: x}`, but not `c ? x : x`: the colon and the second name do not count.
    let name = |text: &str| text.starts_with(|c: char| c.is_alphabetic() || c == '_' || c == '$');
    let short = |at: usize| {
        at > 1
            && at + 1 < all.len()
            && matches!(all[at - 2].1, "{" | ",")
            && all[at].1 == ":"
            && all[at - 1].1 == all[at + 1].1
            && name(all[at + 1].1)
    };
    let counting: Vec<bool> = all
        .iter()
        .enumerate()
        .map(|(at, (_, text))| {
            !matches!(*text, "(" | ")" | "," | ";") && !short(at) && !(at > 0 && short(at - 1))
        })
        .collect();
    // The number of tokens that count before each.
    let mut before = vec![0];
    before.extend(counting.iter().scan(0, |count, counts| {
        *count += usize::from(*counts);
        Some(*count)
    }));
    // The text of the file is compared elsewhere: `1e3` is `1000` here.
    let spelled = |text: &str| match text.as_bytes()[0] {
        b'0'..=b'9' => "a number".to_string(),
        b'.' if text.len() > 1 && text != "..." => "a number".to_string(),
        b'"' | b'\'' => "a string".to_string(),
        _ => text.to_string(),
    };
    let map: serde_json::Value = serde_json::from_str(map).unwrap();
    let lines: Vec<usize> = std::iter::once(0).chain(code.match_indices('\n').map(|(at, _)| at + 1)).collect();
    let mappings = decode(&map).into_iter().map(|(line_number, column, source, line, original)| {
        let start = lines[line_number];
        let mut units = 0;
        let offset = code[start..].char_indices().find(|(_, c)| {
            let here = units;
            units += c.len_utf16();
            here >= column
        });
        let offset = start + offset.map_or(code.len() - start, |(at, _)| at);
        let first = all.partition_point(|(at, _)| *at < offset);
        // Nothing but space and comments is between a position and a token.
        if let Some((at, text)) = first.checked_sub(1).map(|last| all[last])
            && at + text.len() > offset
        {
            return Err(format!("{}:{} is inside of {text:?}", line_number + 1, column));
        }
        // The second name of `{x: x}` is the one of `{x}`.
        let first = if first > 0 && short(first - 1) { first - 2 } else { first };
        let next = first + counting[first..].iter().take_while(|counts| !**counts).count();
        let run = all[..next].iter().rev().take_while(|(_, text)| *text == "(").count();
        Ok(Mapped {
            token: before[next],
            behind: run.min(next - first),
            parentheses: run,
            source: map["sources"][source].as_str().unwrap().into(),
            line,
            column: original,
            text: code[offset..].chars().take(30).collect(),
        })
    });
    Ok((mappings.collect::<Result<_, _>>()?, all.iter().zip(&counting).filter(|(_, counts)| **counts).map(|((_, text), _)| spelled(text)).collect()))
}

/// What differs between the mappings of the printer in use and `ours`: each
/// that only one of them has, in the order of the text. Which side of the
/// parentheses it is on is compared where both texts have as many. Where ours
/// has fewer, positions they kept apart are one, the outermost: `x << 1 << 1`
/// for `(x << 1) << 1`. That is one position less a parenthesis at most.
pub(super) fn differences(legacy: &[Mapped], ours: &[Mapped]) -> Vec<String> {
    let same = |a: &Mapped, b: &Mapped| {
        (a.token, a.line, a.column, &a.source) == (b.token, b.line, b.column, &b.source) && (a.parentheses != b.parentheses || a.behind == b.behind)
    };
    let joined = |a: &Mapped| {
        let at = |list: &[Mapped]| list.iter().filter(|b| b.token == a.token).count();
        let outer = legacy.iter().find(|b| b.token == a.token) != Some(a);
        outer
            && ours.iter().any(|b| {
                b.token == a.token
                    && b.parentheses < a.parentheses
                    && at(legacy) - at(ours).min(at(legacy)) <= a.parentheses - b.parentheses
            })
    };
    let (mut out, mut l, mut o) = (Vec::new(), 0, 0);
    while l < legacy.len() || o < ours.len() {
        match (legacy.get(l), ours.get(o)) {
            (Some(a), Some(b)) if same(a, b) => (l, o) = (l + 1, o + 1),
            // Not in the other text before it is past this token.
            (Some(a), b) if b.is_none_or(|b| !legacy[l..].iter().take_while(|a| a.token <= b.token).any(|a| same(a, b)) || !ours[o..].iter().take_while(|b| b.token <= a.token).any(|b| same(a, b)))
                && b.is_none_or(|b| a.token < b.token || !ours[o..].iter().take_while(|b| b.token <= a.token).any(|b| same(a, b))) =>
            {
                if !joined(a) {
                    out.push(format!("lost {a:?}"));
                }
                l += 1;
            }
            (_, Some(b)) => {
                out.push(format!("added {b:?}"));
                o += 1;
            }
            (_, None) => unreachable!("the mappings of the printer in use are left"),
        }
    }
    out
}

/// A shifted column, a lost, a doubled and a swapped mapping, and one on the
/// other side of a parenthesis, are each a difference.
#[test]
fn the_comparison_sees_every_kind_of_difference() {
    // `▸f(▸x, ▸(y + z))` in both layouts.
    let legacy = ("  f(x,(y+z));\n", r#"{"sources":["a.res"],"mappings":"EAAA,EAAE,EAAE"}"#);
    let (expected, tokens) = mapped(legacy.0, legacy.1).unwrap();
    assert_eq!(tokens, ["f", "x", "y", "+", "z"]);
    let shift = |code: &str, mappings: &str| {
        mapped(
            code,
            &format!(r#"{{"sources":["a.res"],"mappings":"{mappings}"}}"#),
        )
        .unwrap()
    };
    let nested = shift("((x << 1) << 1);\n", "AAAA,CAAC,CAAC");
    assert_eq!(differences(&nested.0, &shift("x << 1 << 1;\n", "AAAA").0).len(), 0, "one position without the parentheses");
    assert_eq!(differences(&nested.0, &shift("x << 1 << 1;\n", "AAAC").0).len(), 1, "not the outermost");
    assert_eq!(shift("f({x: x, y: 1000});\n", "").1, shift("f({x, y: 1e3});\n", "").1);
    let ours = |mappings: &str| mapped("f(\n  x,\n  (y + z)\n);\n", &format!(r#"{{"sources":["a.res"],"mappings":"{mappings}"}}"#));
    let count = |mappings: &str| differences(&expected, &ours(mappings).unwrap().0).len();
    assert_eq!(count("AAAA;EAAE;EAAE"), 0);
    assert_eq!(count("AAAA;EAAE;GAAE"), 2, "behind the parenthesis");
    assert_eq!(count("AAAA;EAAE;IAAE"), 2, "another token");
    assert_eq!(count("AAAA;;EAAI"), 1, "lost");
    assert_eq!(count("AAAA;EAAE,EAAA;EAAE"), 1, "doubled at the next token");
    assert_eq!(count("AAAA;EAAE;EAAC"), 2, "another original column");
    assert_eq!(count("AAAA;EAAI;EAAF"), 4, "swapped");
    assert!(mapped("abc;\n", r#"{"sources":["a.res"],"mappings":"CAAA"}"#).is_err(), "inside of a token");
}
