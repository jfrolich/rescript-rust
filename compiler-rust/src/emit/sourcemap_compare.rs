//! The mappings of two texts of one file that are laid out differently: that
//! of the printer in use and that of `oxc_codegen` (THREE_TREES 11.4, "T6y").
//!
//! A generated position is the JavaScript token it stands before, by number,
//! without the parentheses, commas and semicolons the two printers place
//! apart, and how many of the parentheses before that token are behind it.
//! `tests/oxc_sourcemap_oracle.rs` includes this file: there is one comparison.
use oxc_allocator::Allocator;
use oxc_parser::{Parser, config::TokensParserConfig};
use oxc_span::SourceType;

/// Where a mapping is in the file, and what it maps.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Mapped {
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
pub(super) fn decode(map: &serde_json::Value) -> Vec<(usize, usize, usize, i64, i64)> {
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
                    fields.push(if value & 1 == 1 {
                        -(value >> 1)
                    } else {
                        value >> 1
                    });
                    (value, shift) = (0, 0);
                }
            }
            let [columns, sources, lines, originals] = fields[..] else {
                panic!("a mapping of four fields")
            };
            (at, source, line, column) = (
                at + columns,
                source + sources,
                line + lines,
                column + originals,
            );
            out.push((generated, at as usize, source as usize, line, column));
        }
    }
    out
}

/// The mappings of `map` in the file `code`, in order, and the tokens that
/// count. `Err` for a file that does not parse.
fn mapped(code: &str, map: &str) -> Result<(Vec<Mapped>, Vec<String>), String> {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, code, SourceType::mjs().with_jsx(true))
        .with_config(TokensParserConfig)
        .parse();
    if !parsed.diagnostics.is_empty() {
        return Err(format!("{:?}", parsed.diagnostics[0]));
    }
    let all: Vec<_> = parsed
        .tokens
        .iter()
        .map(|token| {
            (
                token.start() as usize,
                &code[token.start() as usize..token.end() as usize],
            )
        })
        .filter(|(_, text)| !text.is_empty())
        .collect();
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
    let lines: Vec<usize> = std::iter::once(0)
        .chain(code.match_indices('\n').map(|(at, _)| at + 1))
        .collect();
    let mappings = decode(&map)
        .into_iter()
        .map(|(line_number, column, source, line, original)| {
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
                return Err(format!(
                    "{}:{} is inside of {text:?}",
                    line_number + 1,
                    column
                ));
            }
            // The second name of `{x: x}` is the one of `{x}`.
            let first = if first > 0 && short(first - 1) {
                first - 2
            } else {
                first
            };
            let next = first
                + counting[first..]
                    .iter()
                    .take_while(|counts| !**counts)
                    .count();
            let run = all[..next]
                .iter()
                .rev()
                .take_while(|(_, text)| *text == "(")
                .count();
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
    Ok((
        mappings.collect::<Result<_, _>>()?,
        all.iter()
            .zip(&counting)
            .filter(|(_, counts)| **counts)
            .map(|((_, text), _)| spelled(text))
            .collect(),
    ))
}

/// Two positions of the printer in use that are one in our text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Joined {
    /// The outer one, which stays.
    pub kept: Mapped,
    /// One inside of it, which is lost.
    pub lost: Mapped,
}

/// What [`compare`] finds in one file.
#[derive(Debug, Default)]
pub(crate) struct Comparison {
    /// The mappings of the printer in use.
    pub mappings: usize,
    /// Those of them that are lost by the one accepted difference.
    pub joined: Vec<Joined>,
    /// Everything else, a line for each.
    pub wrong: Vec<String>,
}

impl Joined {
    /// Whether the two positions are on different lines of the source.
    pub fn is_on_two_lines(&self) -> bool {
        (&self.kept.source, self.kept.line) != (&self.lost.source, self.lost.line)
    }
}

/// The one comparison of two outputs of one file, each its text and its map:
/// that of the printer in use (or of the OCaml compiler) and ours. `Err` when
/// neither text is JavaScript.
pub(crate) fn compare(legacy: [&str; 2], ours: [&str; 2]) -> Result<Comparison, String> {
    let ((legacy, tokens), (ours, our_tokens)) =
        match (mapped(legacy[0], legacy[1]), mapped(ours[0], ours[1])) {
            (Ok(legacy), Ok(ours)) => (legacy, ours),
            (Err(error), Err(_)) => return Err(error),
            (legacy, ours) => {
                let wrong = vec![format!("legacy {:?}, ours {:?}", legacy.err(), ours.err())];
                return Ok(Comparison {
                    wrong,
                    ..Comparison::default()
                });
            }
        };
    if tokens != our_tokens {
        let at = tokens
            .iter()
            .zip(&our_tokens)
            .take_while(|(a, b)| a == b)
            .count();
        let wrong = vec![format!(
            "token {at} is {:?}, not {:?}",
            our_tokens.get(at),
            tokens.get(at)
        )];
        return Ok(Comparison {
            mappings: legacy.len(),
            wrong,
            ..Comparison::default()
        });
    }
    let (joined, wrong) = differences(&legacy, &ours);
    Ok(Comparison {
        mappings: legacy.len(),
        joined,
        wrong,
    })
}

fn is_one_position(a: &Mapped, b: &Mapped) -> bool {
    (a.line, a.column, &a.source) == (b.line, b.column, &b.source)
}

/// Whether the mappings `ours` before one token are those of `legacy`, but for
/// parentheses our text does not have there (js_source_map.ml:180: of two
/// positions at one column the first stays).
///
/// `omitted` of the parentheses behind the mapping `kept` last are not in our
/// text, and `needed` of them are between it and the last one lost since. A
/// mapping is lost only when no parenthesis is left between it and the one
/// kept before it, so the outermost always stays.
fn fits(
    legacy: &[Mapped],
    ours: &[Mapped],
    kept: Option<&Mapped>,
    omitted: usize,
    needed: usize,
    joined: &mut Vec<Joined>,
) -> bool {
    let Some((a, inner)) = legacy.split_first() else {
        return ours.is_empty() && omitted >= needed;
    };
    if let Some((b, others)) = ours.split_first()
        && is_one_position(a, b)
        && let Some(behind) = a.behind.checked_sub(b.behind)
        && let Some(between) = omitted.checked_sub(behind)
        && between >= needed
        && kept.is_none_or(|kept| between <= kept.behind - a.behind)
        && fits(inner, others, Some(a), behind, 0, joined)
    {
        return true;
    }
    let Some(kept) = kept.filter(|kept| kept.behind > a.behind) else {
        return false;
    };
    joined.push(Joined {
        kept: kept.clone(),
        lost: a.clone(),
    });
    let found = fits(
        inner,
        ours,
        Some(kept),
        omitted,
        kept.behind - a.behind,
        joined,
    );
    if !found {
        joined.pop();
    }
    found
}

/// The mappings that are joined, and what differs between those of the printer
/// in use and `ours`, in the order of the text.
///
/// The mappings before one token are compared as a group. Where both texts have
/// as many parentheses before it, the groups are equal, with the side of the
/// parentheses each mapping is on. Where ours has more (`(b) => b`), each
/// mapping is there, on its side of those both have. Where ours has fewer,
/// positions that only the missing ones kept apart are one, the outermost:
/// `x << 1 << 1` for `(x << 1) << 1` ([`fits`]).
fn differences(legacy: &[Mapped], ours: &[Mapped]) -> (Vec<Joined>, Vec<String>) {
    let (mut joined, mut out, mut l, mut o) = (Vec::new(), Vec::new(), 0, 0);
    while l < legacy.len() || o < ours.len() {
        let token = legacy
            .get(l)
            .into_iter()
            .chain(ours.get(o))
            .map(|a| a.token)
            .min()
            .expect("one is left");
        let group = |list: &[Mapped], from: usize| {
            from + list[from..].iter().take_while(|a| a.token == token).count()
        };
        let (left, right) = (&legacy[l..group(legacy, l)], &ours[o..group(ours, o)]);
        (l, o) = (l + left.len(), o + right.len());
        let parentheses = |list: &[Mapped]| list.first().map(|a| a.parentheses);
        let equal = match (parentheses(left), parentheses(right)) {
            (Some(a), Some(b)) if a >= b => fits(left, right, None, a - b, 0, &mut joined),
            (Some(a), Some(b)) => {
                // Nothing is joined where our text has a parenthesis more.
                let mut none = Vec::new();
                fits(right, left, None, b - a, 0, &mut none) && none.is_empty()
            }
            _ => false,
        };
        if equal {
            continue;
        }
        let sides = parentheses(left) == parentheses(right);
        let same =
            |a: &Mapped, b: &Mapped| is_one_position(a, b) && (!sides || a.behind == b.behind);
        let mut added: Vec<_> = right.iter().collect();
        let before = out.len();
        for a in left {
            match added.iter().position(|b| same(a, b)) {
                Some(at) => _ = added.remove(at),
                None => out.push(format!("lost {a:?}")),
            }
        }
        out.extend(added.into_iter().map(|b| format!("added {b:?}")));
        if out.len() == before {
            out.push(format!("moved {right:?}, not {left:?}"));
        }
    }
    (joined, out)
}

/// A shifted column, a lost, a doubled and a swapped mapping, and one on the
/// other side of a parenthesis, are each a difference.
#[test]
fn the_comparison_sees_every_kind_of_difference() {
    // `▸f(▸x, ▸(y + z))` in both layouts.
    let legacy = (
        "  f(x,(y+z));\n",
        r#"{"sources":["a.res"],"mappings":"EAAA,EAAE,EAAE"}"#,
    );
    let (expected, tokens) = mapped(legacy.0, legacy.1).unwrap();
    assert_eq!(tokens, ["f", "x", "y", "+", "z"]);
    let shift = |code: &str, mappings: &str| {
        mapped(
            code,
            &format!(r#"{{"sources":["a.res"],"mappings":"{mappings}"}}"#),
        )
        .unwrap()
    };
    // The mappings joined and the differences, for ours against `legacy`.
    let counts = |legacy: &(Vec<Mapped>, Vec<String>), code: &str, mappings: &str| {
        let ours = shift(code, mappings);
        assert_eq!(legacy.1, ours.1);
        let (joined, wrong) = differences(&legacy.0, &ours.0);
        (joined.len(), wrong.len())
    };
    // `▸(▸(▸x << 1) << 1)`, at the original columns 0, 1 and 2.
    let nested = shift("((x << 1) << 1);\n", "AAAA,CAAC,CAAC");
    assert_eq!(
        counts(&nested, "x << 1 << 1;\n", "AAAA"),
        (2, 0),
        "one position without the parentheses"
    );
    assert_eq!(
        counts(&nested, "x << 1 << 1;\n", "AAAC").0,
        0,
        "an inner one instead of the outermost"
    );
    assert_ne!(
        counts(&nested, "x << 1 << 1;\n", "AAAC").1,
        0,
        "an inner one instead of the outermost"
    );
    assert_eq!(
        counts(&nested, "x << 1 << 1;\n", ""),
        (0, 3),
        "all of them lost"
    );
    assert_eq!(
        counts(&nested, "(x << 1) << 1;\n", "AAAA,CAAC"),
        (1, 0),
        "one parenthesis is left"
    );
    assert_eq!(
        counts(&nested, "(x << 1) << 1;\n", "AAAA").0,
        0,
        "a parenthesis that is printed keeps two apart"
    );
    assert_ne!(
        counts(&nested, "(x << 1) << 1;\n", "AAAA").1,
        0,
        "a parenthesis that is printed keeps two apart"
    );
    assert_eq!(
        counts(&nested, "((x << 1) << 1);\n", "AAAA,CAAC"),
        (0, 1),
        "the same parentheses"
    );
    assert_eq!(
        counts(&nested, "x << 1 << 1;\n", "AAAA,CAAC"),
        (2, 1),
        "one more at another token"
    );
    // `▸x << ▸y`: no parenthesis in either text.
    let plain = shift("x << y;\n", "AAAA,KAAC");
    assert_eq!(
        counts(&plain, "x << y;\n", "AAAA"),
        (0, 1),
        "no parenthesis at all"
    );
    // Two before one token, and no parenthesis between them.
    let spaced = shift("  x << y;\n", "AAAA,EAAC");
    assert_eq!(
        counts(&spaced, "  x << y;\n", "AAAA"),
        (0, 1),
        "two that no parenthesis keeps apart are not joined"
    );
    // `(b) => b` for `b => b`: ours has a parenthesis more, and none is joined.
    let arrow = shift("b => b;\n", "AAAA,KAAC");
    assert_eq!(
        counts(&arrow, "(b) => b;\n", "AAAA,OAAC"),
        (0, 0),
        "before the parenthesis"
    );
    assert_eq!(
        counts(&arrow, "(b) => b;\n", "AAAA,CAAC,MAAA"),
        (0, 1),
        "one more behind it"
    );
    assert_eq!(
        shift("f({x: x, y: 1000});\n", "").1,
        shift("f({x, y: 1e3});\n", "").1
    );
    let ours = |mappings: &str| {
        mapped(
            "f(\n  x,\n  (y + z)\n);\n",
            &format!(r#"{{"sources":["a.res"],"mappings":"{mappings}"}}"#),
        )
    };
    let count = |mappings: &str| differences(&expected, &ours(mappings).unwrap().0).1.len();
    assert_eq!(count("AAAA;EAAE;EAAE"), 0);
    assert_eq!(count("AAAA;EAAE;GAAE"), 2, "behind the parenthesis");
    assert_eq!(count("AAAA;EAAE;IAAE"), 2, "another token");
    assert_eq!(count("AAAA;;EAAI"), 1, "lost");
    assert_eq!(count("AAAA;EAAE,EAAA;EAAE"), 1, "doubled at the next token");
    assert_eq!(count("AAAA;EAAE;EAAC"), 2, "another original column");
    assert_eq!(count("AAAA;EAAI;EAAF"), 4, "swapped");
    assert!(
        mapped("abc;\n", r#"{"sources":["a.res"],"mappings":"CAAA"}"#).is_err(),
        "inside of a token"
    );
}
