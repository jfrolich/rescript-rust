//! The text of the oxc printer against that of the printer in use, for the
//! oracles without and with source maps.
use js_reformat::{ReformatOptions, reformat};
use rescript_compiler::emit::RawSegment;

/// `actual` with a placeholder for each piece of raw JavaScript.
fn mask_raw(actual: &str, segments: &[RawSegment]) -> String {
    let mut masked = String::new();
    let mut cursor = 0;
    for segment in segments {
        let range = &segment.replacement_range;
        assert!(range.start >= cursor && range.end <= actual.len());
        assert!(segment.text_range.start >= range.start && segment.text_range.end <= range.end);
        masked.push_str(&actual[cursor..range.start]);
        masked.push_str(&segment.placeholder);
        cursor = range.end;
    }
    masked.push_str(&actual[cursor..]);
    masked
}

/// What differs between `actual` and `legacy`, the outputs of the file `name`.
///
/// Raw files have three independent obligations: canonicalized equality with
/// legacy, byte-identical IR payloads in output order, and a fixed point after
/// masking just those payloads plus their legacy wrapping. A file without raw
/// JavaScript is the canonical output exactly, and a fixed point.
pub fn differences(
    name: &str,
    legacy: &str,
    actual: &str,
    raw: &[RawSegment],
    mode: ReformatOptions,
) -> Vec<String> {
    let canonical = |what: &str, text: &str| {
        reformat(text, mode).unwrap_or_else(|error| panic!("{what} {name}: {error}"))
    };
    let mut failures = Vec::new();
    let expected = canonical("reference", legacy);
    let normalized = canonical("candidate", actual);
    let comparable = if raw.is_empty() {
        actual
    } else {
        normalized.as_str()
    };
    if expected != comparable {
        failures.push(format!(
            "{name}: reference differs\nEXPECTED:\n{expected}\nACTUAL:\n{actual}"
        ));
    }
    for segment in raw {
        let written = &actual[segment.text_range.clone()];
        if written != segment.text {
            failures.push(format!(
                "{name}: raw piece differs\nEXPECTED:\n{}\nACTUAL:\n{written}",
                segment.text
            ));
        }
    }
    let masked = mask_raw(actual, raw);
    let masked_normalized = canonical("masked candidate", &masked);
    if masked_normalized != masked {
        failures.push(format!(
            "{name}: not a fixed point\nMASKED:\n{masked}\nNORMALIZED:\n{masked_normalized}"
        ));
    }
    failures
}

/// Each of the three obligations of a file with raw JavaScript alone.
#[test]
fn every_kind_of_difference_is_seen() {
    let text = "raw();\nlet a = 1;\n";
    let raw = |text: &str| {
        [RawSegment {
            text: text.into(),
            text_range: 0..5,
            replacement_range: 0..5,
            placeholder: "raw_".into(),
        }]
    };
    let found = |actual: &str, raw: &[RawSegment]| {
        differences("Raw", text, actual, raw, ReformatOptions::default())
            .iter()
            .map(|failure| failure.lines().next().unwrap().to_string())
            .collect::<Vec<_>>()
    };
    let none: [&str; 0] = [];
    assert_eq!(found(text, &raw("raw()")), none);
    assert_eq!(
        found("raw();\nlet a = 2;\n", &raw("raw()")),
        ["Raw: reference differs"]
    );
    assert_eq!(found(text, &raw("war()")), ["Raw: raw piece differs"]);
    // `reformat` does not see it, and it is in no raw piece.
    assert_eq!(
        found("raw();\nlet  a = 1;\n", &raw("raw()")),
        ["Raw: not a fixed point"]
    );
}
