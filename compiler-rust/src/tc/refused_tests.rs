//! Annotations that are refused (compiler/ml/typetexp.ml:281-733): each with OCaml's
//! error and place, wherever an annotation can stand. OCaml was asked for every
//! pair of a row of [`REFUSED`] and one of [`PLACES`].

use super::member_oracle::Report;
use super::member_tests::{Answer, Both, word};
use super::walk::ErrorKind::{self, *};
use super::walk_oracle::WAYS;

const TYPES: &str = r#"let rec any = x => any(x)
type i = int
type o = {"a": int}
type v = [#a(int) | #b]
type p<'a> = {"k": 'a}
type r = {x: int}
type abs
type va<'a> = 'a
type arr<'a> = array<'a>
type con<'a> = array<'a> constraint 'a = ('b, int)
type pol = {m: 'a. 'a => int}
module M = { type t = {"a": string} }
"#;

/// An annotation, the part of it that is named between `‹` and `›`, and why it is
/// refused.
const REFUSED: &[(&str, ErrorKind)] = &[
    (r#"{...‹i›, "k": int}"#, NotAnObject),
    (r#"{...‹r›, "k": int}"#, NotAnObject),
    (r#"{...‹abs›, "k": int}"#, NotAnObject),
    (r#"{...‹v›, "k": int}"#, NotAnObject),
    (r#"{...‹(int, int)›, "k": int}"#, NotAnObject),
    (r#"{...‹array<int>›, "k": int}"#, NotAnObject),
    (r#"{...'‹a›, "k": int}"#, NotAnObject),
    (r#"{"a": int, "a": ‹string›}"#, MethodMismatch),
    (r#"{...o, "a": ‹string›}"#, MethodMismatch),
    ("{...o, ...‹M.t›}", MethodMismatch),
    (r#"{...‹zz›, "k": int}"#, UnboundType),
    (r#"{...‹p›, "k": int}"#, TypeArityMismatch),
    (r#"{...‹{.."a": int}›, "k": int}"#, OpenedObject),
    (r#"{...‹{..}›, "k": int}"#, NotAnObject),
    ("[‹i› | #k]", NotAVariant),
    ("[‹o› | #k]", NotAVariant),
    ("‹[#a(int) | #a(string)›]", ConstructorMismatch),
    ("‹[v | #a(string)›]", ConstructorMismatch),
    ("[‹[> #a›] | #k]", NotAVariant),
    ("[‹abs› | #k]", NotAVariant),
    ("[‹zz› | #k]", UnboundType),
    ("['‹a› | #k]", NotAVariant),
    (r#"{...‹va<'a>›, "k": int}"#, NameOfVariable),
    ("[‹va<'a>› | #k]", NameOfVariable),
    ("‹[< #a(int) | #b > #c›]", PresentHasNoType),
    ("‹[< #a(int) | #b > #a #c›]", PresentHasNoType),
    ("‹[< #a(int) & (string) | #b > #a›]", PresentHasConjunction),
    ("‹[< v | #c > #d›]", PresentHasNoType),
    ("[< ‹[> #a›] | #c]", NotAVariant),
    ("‹zz›", UnboundType),
    ("‹M.zz›", UnboundType),
    ("‹Zz.t›", UnboundModule),
    ("‹zz›<int>", UnboundType),
    ("‹int<int>›", TypeArityMismatch),
    ("‹arr›", TypeArityMismatch),
    ("‹arr<int, int>›", TypeArityMismatch),
    ("arr<‹zz›>", UnboundType),
    ("con<‹int›>", TypeMismatch),
    ("con<‹(int, string)›>", TypeMismatch),
    ("con<‹arr<int>›>", TypeMismatch),
    ("(int as 'a, ‹arr<string> as 'a›)", AliasTypeMismatch),
    ("(int, ‹arr<'a> as 'a›)", AliasTypeMismatch),
    ("‹_a›", UnboundType),
    ("'‹_a›", InvalidVariableName),
    (r#"{"a": 'b. 'b, "a": ‹int›}"#, MethodMismatch),
    (r#"{"m": 'b. ‹zz›}"#, UnboundType),
    (r#"arr<{...‹i›, "k": int}>"#, NotAnObject),
    (r#"[#a({...‹i›, "k": int})]"#, NotAnObject),
    ("(int, [‹i› | #k]) => int", NotAVariant),
    (r#"{"a": {"b": int, "b": ‹string›}}"#, MethodMismatch),
    ("{...o, ...‹i›}", NotAnObject),
    ("[v | ‹i›]", NotAVariant),
    ("[#a | ‹i›]", NotAVariant),
    ("‹[#a | #a(int)›]", ConstructorMismatch),
    ("‹[v | #b(int)›]", ConstructorMismatch),
    ("‹[> #a(int) | #a(string)›]", ConstructorMismatch),
    ("(~l: ‹zz›) => int", UnboundType),
    ("(~l: int=?, [‹i› | #k]) => zz", NotAVariant),
    ("‹o<int>›", TypeArityMismatch),
    ("‹M.t<int>›", TypeArityMismatch),
    ("arr<con<‹int›>>", TypeMismatch),
    (r#"{...‹arr<int>›, "k": zz}"#, NotAnObject),
    (r#"{...con<‹int›>, "k": int}"#, TypeMismatch),
    ("[con<‹int›> | #k]", TypeMismatch),
];

/// Where an annotation stands: at `@`.
const PLACES: &[&str] = &[
    "let f = (x: @) => x",
    "let f: @ = any()",
    "let f: @ => int = _ => 1",
    "let f = (): arr<@> => any()",
    "module N = { let f = (x: @) => x }",
    "let f = x => (x: @)",
    "let f = x => (x :> @)",
    "let f: 'z. ('z, @) => int = (_, _) => 1",
    r#"external e: @ => int = "e""#,
    "type t0 = arr<@>",
    "exception E(@)",
    "type t0 = {y: int, x: @}",
    "type t0 = A | B(@)",
    "type t0<'q> = array<'q> constraint 'q = (@, int)",
    "let f = y => { let g = (x: @) => x; g(y) }",
    "let f = {m: x => { let _ = (y: @) => y; 1 }}",
    "let rec f = (x: @) => f(x)",
    "let f = x => switch x { | (y: @) => y }",
    "let f = ({...arr<@> as r}: r) => r",
    "let f = () => { exception E(@); 1 }",
    "let f = (x: (@ as 'w)) => x",
    "let f = (x: arr<int>) => {let z = x; (z: @)}",
    "exception E({x: @})",
    "exception E({y: int, x?: @})",
    "let f = () => { exception E({x: @}); 1 }",
    "type t0 = A | B({x: @})",
    "type rec t0 = A | B({x: @}): t0",
    "exception E({...r, y: @})",
];

/// The place of `written`, which starts at the column `from` of the line `line`.
fn place_in(line: usize, from: usize, written: &str) -> String {
    match written.len() {
        1 => format!("{line}:{}", from + 1),
        len => format!("{line}:{}-{}", from + 1, from + len),
    }
}

fn refused(kind: ErrorKind, place: String) -> Answer {
    Answer::Refused(Report {
        kind: word(kind),
        place,
    })
}

#[test]
fn a_refused_annotation_has_ocamls_error() {
    let mut both = Both::over(&[]);
    let line = TYPES.lines().count() + 1;
    for item in PLACES {
        let from = item.find('@').expect("a place");
        for &(marked, kind) in REFUSED {
            let (before, rest) = marked.split_once('‹').expect(marked);
            let (named, after) = rest.split_once('›').expect(marked);
            let annotation = format!("{before}{named}{after}");
            // Two spreads alone are an inline record there.
            if item.contains("(@)") && annotation.starts_with("{...o, ...") {
                continue;
            }
            let text = format!("{TYPES}{}\n", item.replace('@', &annotation));
            let expected = refused(kind, place_in(line, from + before.len(), named));
            assert_eq!(both.today(&text, &[]), expected, "{text}");
            for ways in WAYS {
                assert_eq!(both.new_answer(&text, &[], ways), expected, "{text}");
            }
        }
    }
}

/// The error is the unit's own: neither one of the first attempt at a polymorphic
/// field, nor of a path the approximation of a `let rec` did not find, nor of the
/// unit before.
#[test]
fn an_earlier_refusal_leaves_nothing() {
    let mut both = Both::over(&[]);
    for (item, kind, named) in [
        (
            "let g = {m: {let _ = (y: zz2) => y; (z: [i | #k]) => 1}}",
            UnboundType,
            "zz2",
        ),
        (
            "let g = {m: {let _ = (y: [i | #k]) => y; (z: zz2) => 1}}",
            NotAVariant,
            "i",
        ),
        (
            "let rec g: zz2 => int = x => h(x) and h = (x: {...i, \"k\": int}) => 1",
            UnboundType,
            "zz2",
        ),
        (
            "let rec g = x => h(x) and h: {...i, \"k\": int} => int = x => 1",
            NotAnObject,
            "i",
        ),
        (
            "let f = (x: {...i, \"k\": int}, y: zz2) => x",
            NotAnObject,
            "i",
        ),
        (
            "let f = (x: arr<int>, y: con<int>) => x",
            TypeMismatch,
            "int",
        ),
    ] {
        let text = format!("{TYPES}{item}\n");
        for ways in WAYS {
            let new = both.new_answer(&text, &[], ways);
            assert_eq!(new, both.today(&text, &[]), "{text}");
            let Answer::Refused(report) = new else {
                panic!("{text}")
            };
            assert_eq!(report.kind, word(kind), "{text}: {named}");
            assert!(matches!(
                both.new_answer(TYPES, &[], ways),
                Answer::Values(_)
            ));
        }
    }
}

/// The field `x?: t` has the type `option<t>` of the `option` in scope, where one `_`
/// stands for every argument (compiler/ml/typetexp.ml:360-371).
#[test]
fn an_optional_field_takes_the_option_in_scope() {
    let mut both = Both::over(&[]);
    for (text, kind, place) in [
        (
            "type option<'a, 'b> = int\ntype r = {x?: _}",
            UnboundTypeVariable,
            "2:15",
        ),
        (
            "type option<'a, 'b> = int\ntype r = {x?: int}",
            TypeArityMismatch,
            "2:15-17",
        ),
        (
            "type option = int\ntype r = {x?: _}",
            TypeArityMismatch,
            "2:15",
        ),
        ("type r = {x?: _}", UnboundTypeVariable, "1:15"),
    ] {
        let expected = refused(kind, place.to_string());
        assert_eq!(both.today(text, &[]), expected, "{text}");
        for ways in WAYS {
            assert_eq!(both.new_answer(text, &[], ways), expected, "{text}");
        }
    }
}

/// The scope of a warning attribute is open around what is refused.
#[test]
fn a_refusal_below_a_warning_attribute_has_ocamls_error() {
    let mut both = Both::over(&[]);
    for (text, kind, place) in [
        (
            r#"let f = (x: {@warning("-8") "a": zz}) => x"#,
            UnboundType,
            "1:34-35",
        ),
        (
            r#"let f = (x: {@warning("-8") "a": int, "a": string}) => x"#,
            MethodMismatch,
            "1:44-49",
        ),
        (
            r#"let f = (x: [@warning("-8") #a(zz)]) => x"#,
            UnboundType,
            "1:32-33",
        ),
        (
            r#"let f = (x: [#a(int) | @warning("-8") #a(string)]) => x"#,
            ConstructorMismatch,
            "1:13-48",
        ),
        (r#"type r = {@warning("-8") x: zz}"#, UnboundType, "1:29-30"),
        (
            r#"type r = {@warning("-8") x?: zz}"#,
            UnboundType,
            "1:30-31",
        ),
        (r#"type v = @warning("-8") A(zz)"#, UnboundType, "1:27-28"),
        (r#"@warning("-8") exception E(zz)"#, UnboundType, "1:28-29"),
        (r#"@warning("-8") type t = zz"#, UnboundType, "1:25-26"),
        (
            r#"let f = (x: @warning("-8") zz) => x"#,
            UnboundType,
            "1:28-29",
        ),
    ] {
        let expected = refused(kind, place.to_string());
        assert_eq!(both.today(text, &[]), expected, "{text}");
        for ways in WAYS {
            assert_eq!(both.new_answer(text, &[], ways), expected, "{text}");
        }
    }
}

/// The labels of an inline record are refused with OCaml's error, those of an exception
/// as an item and below an expression too, which has no group to keep it. (R6e)
#[test]
fn a_refused_inline_record_has_ocamls_error() {
    let mut both = Both::over(&[("Aa", "type t = int\nmodule M = {type u = int}\n")]);
    const TYPES: &str = "type o = {\"a\": int}\ntype i = int\n";
    for (labels, kind) in [
        ("x: ‹Aa.zz›", UnboundType),
        ("x?: ‹Aa.zz›", UnboundType),
        ("x: ‹Aa.M.zz›", UnboundType),
        ("x: ‹Aa.N.t›", UnboundModule),
        ("x: ‹Zz.t›", UnboundModule),
        ("x: ‹Aa.t<int>›", TypeArityMismatch),
        ("...‹Aa.zz›", UnboundType),
        ("...‹Aa.zz›, x: int", UnboundType),
        ("...‹i›", NotAnObject),
        ("...o, ...‹i›", NotAnObject),
        ("x: int, ‹x›: int", DuplicateLabel),
        ("x: int, ‹@as›(\"x\") y: int", DuplicateLabel),
        ("x: int, y: int, @as(\"x\") ‹y›: int", DuplicateLabel),
        ("...o, x: int, ‹x›: int", DuplicateLabel),
        ("...o, x: int, ‹@as›(\"x\") y: int", DuplicateLabel),
        ("@as(\"a\") ‹@as›(\"b\") x: int", RepeatedRuntimeName),
        ("‹b: int›, ...o", ObjectSpreadWithField),
        ("...o, ‹b?: int›, c: int", ObjectSpreadWithField),
    ] {
        let (before, rest) = labels.split_once('‹').expect(labels);
        let (named, after) = rest.split_once('›').expect(labels);
        let labels = labels.replace(['‹', '›'], "");
        for item in [
            "exception E({@})",
            "let f = () => { exception E({@}); 1 }",
            "module M = { exception E({@}) }",
            "type t = A | B({@})",
            "type t = {@}",
        ] {
            let from = item.find('@').expect("a place") + before.len();
            let text = format!("{TYPES}{}\n", item.replace('@', &labels));
            let expected = refused(kind, place_in(3, from, named));
            assert_eq!(both.today(&text, &[]), expected, "{text}");
            for ways in WAYS {
                assert_eq!(
                    both.new_answer(&text, &[], ways),
                    expected,
                    "{text}: {after}"
                );
            }
        }
    }
}
