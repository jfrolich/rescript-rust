//! Tests of constructors, records, patterns and `switch` (CHECKER_REWRITE.md
//! 10.22). (R5b-2)

use super::decl_oracle::{
    Library, NewSide, Verdict, todays_answer_opened, unit_of, without_positions,
};
use super::exhaust::check::Found;
use super::graph::NONE;
use super::member_oracle::{self, Report, generate, report, shrink};
use super::scope::{ARMED_MATCH, ARMED_OPEN, Key, Warning, WarningKind};
use super::steps;
use super::unit::{Opens, Unit};
use super::walk::ErrorKind;
use super::walk_oracle::{WAYS, Ways, new_values_of, values_of};
use super::{Declined, Stop};
use crate::cmi::cmi_format::read_cmi;
use crate::cmi::sig_reader::SigReadContext;
use crate::context::IdGenerator;
use crate::diagnostics::WarningConfig;
use crate::parse_arena::{LocIdx, ParseArena};
use crate::parser::ast::StructureItem;
use crate::parser::module;
use crate::parser::state::Parser;
use crate::types::canonical_sig::canonical_signature;
use crate::types::context::TypeContext;
use std::sync::Arc;

/// The printed types with a node that is written once and named again (`&4(..)`,
/// then `@4`) written each time. Only for `Ways::number_values`, which no build uses:
/// it forgets the expansions at each value, so it makes nodes that are one otherwise.
/// Which nodes are one can be seen by a unit that uses the type.
fn unshared(text: &str) -> String {
    fn read(text: &[u8], at: &mut usize, known: &mut Vec<Option<String>>, out: &mut String) {
        while let Some(&c) = text.get(*at) {
            if c == b')' {
                return;
            }
            *at += 1;
            let start = *at;
            if c == b'&' || c == b'@' {
                while text.get(*at).is_some_and(u8::is_ascii_digit) {
                    *at += 1;
                }
            }
            let digits = std::str::from_utf8(&text[start..*at]).unwrap();
            let number: Option<usize> = digits.parse().ok();
            match (c, number) {
                (b'&', Some(number)) => {
                    known.resize(known.len().max(number + 1), None);
                    let mut inside = String::new();
                    *at += 1;
                    read(text, at, known, &mut inside);
                    *at += 1;
                    out.push_str(&inside);
                    known[number] = Some(inside);
                }
                (b'@', Some(number)) => match known.get(number) {
                    Some(Some(inside)) => out.push_str(inside),
                    _ => *out += &format!("@{number}"),
                },
                (b'(', _) => {
                    out.push('(');
                    read(text, at, known, out);
                    *at += 1;
                    out.push(')');
                }
                _ => out.push(c as char),
            }
        }
    }
    let line = |line: &str| {
        let (mut at, mut out) = (0, String::new());
        read(line.as_bytes(), &mut at, &mut Vec::new(), &mut out);
        assert_eq!(at, line.len(), "{line}");
        out
    };
    text.lines().map(line).collect::<Vec<_>>().join("\n")
}

/// What a checker says of a unit: the types of its values, or its first error;
/// for the new checker `Err(None)` is a refusal that is not of the walk.
#[derive(Clone, Debug, PartialEq)]
pub(super) enum Answer {
    Values(String),
    Refused(Report),
    Declined(String),
    /// The text is no program: only a shrunk one can be.
    Unparsed,
}

/// The two checkers over the library.
pub(super) struct Both {
    library: Library,
    pub(super) side: NewSide,
}

pub(super) fn parse(text: &str) -> Option<(ParseArena, Vec<StructureItem>)> {
    let mut parser = Parser::new("Case.res", text);
    let structure = module::parse_structure(&mut parser);
    (!parser.has_errors()).then(|| (parser.into_arena(), structure))
}

/// A location as a report writes it.
pub(super) fn place(arena: &ParseArena, loc: u32) -> String {
    let (start, end) = (arena.loc_start(LocIdx(loc)), arena.loc_end(LocIdx(loc)));
    let from = start.cnum - start.bol + 1;
    let to = end.cnum - end.bol;
    match (start.line == end.line, from >= to) {
        (true, true) => format!("{}:{from}", start.line),
        (true, false) => format!("{}:{from}-{to}", start.line),
        (false, _) => format!("{}:{from}-{}:{to}", start.line, end.line),
    }
}

/// The warnings the walk itself raises, by number and place.
pub(super) fn walk_warnings(arena: &ParseArena, warnings: &[Warning]) -> String {
    let rows = warnings.iter().filter_map(|row| {
        let number = match row.kind {
            WarningKind::DeprecatedMember => 3,
            WarningKind::MissingFields => 9,
            WarningKind::UselessSpread => 23,
            WarningKind::WildcardOfConstant => 28,
            WarningKind::AmbiguousName => 41,
            WarningKind::PrivateMutation => 111,
            WarningKind::RestOverlap => 112,
            _ => return None,
        };
        Some(match row.loc {
            NONE => format!("{number} -"),
            loc => format!("{number} {}", place(arena, loc)),
        })
    });
    rows.collect::<Vec<_>>().join(", ")
}

/// The word of `member_oracle::KINDS` for an error.
fn word(kind: ErrorKind) -> &'static str {
    match kind {
        ErrorKind::UnboundValue
        | ErrorKind::UnboundModule
        | ErrorKind::UnboundConstructor
        | ErrorKind::UnboundLabel => "unbound",
        ErrorKind::LiteralOverflow
        | ErrorKind::UnknownLiteral
        | ErrorKind::PolyvarLiteralOverflow => "literal",
        ErrorKind::MultiplyBoundVariable => "bound twice",
        ErrorKind::ExprTypeClash | ErrorKind::PatternTypeClash | ErrorKind::LabelMismatch => {
            "clash"
        }
        ErrorKind::WrongName | ErrorKind::NameTypeMismatch => "name",
        ErrorKind::ConstructorArityMismatch => "arity",
        ErrorKind::InvalidInterval => "interval",
        ErrorKind::OrPatternVariables => "or-pattern",
        ErrorKind::OrPatternTypeClash => "or-clash",
        ErrorKind::FieldNotOptional => "optional",
        ErrorKind::RestInvalidType => "rest form",
        ErrorKind::RestWithoutType => "rest without type",
        ErrorKind::RestNotRecord => "rest no record",
        ErrorKind::RestFieldNotOptional => "rest overlap",
        ErrorKind::RestFieldMissing => "rest missing",
        ErrorKind::RestRuntimeName => "rest name",
        ErrorKind::RestExtraField => "rest extra",
        ErrorKind::RestUnboxed => "rest unboxed",
        ErrorKind::RestArray => "rest array",
        ErrorKind::RestMutableSource => "rest mutable",
        ErrorKind::LabelMultiplyDefined => "label twice",
        ErrorKind::PolymorphicLabel => "polymorphic",
        ErrorKind::LabelNotMutable | ErrorKind::ObjectFieldNotMutable => "mutable",
        ErrorKind::LabelsMissing => "missing",
        ErrorKind::EmptyRecordLiteral => "empty",
        ErrorKind::LessGeneral => "general",
        ErrorKind::RecursivePattern | ErrorKind::RecursiveValue => "recursive",
        ErrorKind::PrivateType => "private",
        ErrorKind::RecordSyntaxOnDict | ErrorKind::FieldAccessOnDict => "dict",
        ErrorKind::UnboundType => "unbound",
        ErrorKind::TypeArityMismatch
        | ErrorKind::UnboundTypeVariable
        | ErrorKind::InvalidVariableName
        | ErrorKind::TypeMismatch
        | ErrorKind::AliasTypeMismatch
        | ErrorKind::CannotQuantify
        | ErrorKind::FixedArgument => "annotation",
        ErrorKind::NonGeneralizable | ErrorKind::NonGeneralizableModule => "weak",
        ErrorKind::AbstractWrongLabel
        | ErrorKind::ApplyNonFunction
        | ErrorKind::ApplyWrongLabel
        | ErrorKind::UncurriedArityMismatch
        | ErrorKind::JsNameClash
        | ErrorKind::RepeatedName
        | ErrorKind::StructureExpected
        | ErrorKind::ScopingLetModule
        | ErrorKind::UndefinedMethod
        | ErrorKind::TypeParamsNotSupported
        | ErrorKind::RowTypeInSignature
        | ErrorKind::JsxUnboxedProps
        | ErrorKind::JsxWithoutMake => "other",
        ErrorKind::NotSubtype => "subtype",
        ErrorKind::NotAVariantType => "no variant",
    }
}

impl Both {
    pub(super) fn new() -> Both {
        let units = member_oracle::units();
        Both::over(&units.each_ref().map(|(name, text)| (*name, text.as_str())))
    }

    /// The two over these units, in the order to compile them.
    pub(super) fn over(units: &[(&str, &str)]) -> Both {
        let library = Library::new(units);
        let side = library.worker();
        Both { library, side }
    }

    pub(super) fn today(&self, text: &str, opens: &[String]) -> Answer {
        if parse(text).is_none() {
            return Answer::Unparsed;
        }
        match todays_answer_opened(&self.library.registry, opens, text) {
            Ok(signature) => Answer::Values(without_positions(&values_of(&signature))),
            Err(text) => match report(&text) {
                Report { kind, .. } if kind == "declaration" => Answer::Refused(Report {
                    kind,
                    place: String::new(),
                }),
                report => Answer::Refused(report),
            },
        }
    }

    pub(super) fn new_answer(&mut self, text: &str, opens: &[String], ways: Ways) -> Answer {
        let Some((arena, structure)) = parse(text) else {
            return Answer::Unparsed;
        };
        let unit = Unit {
            opens: Opens {
                nopervasives: true,
                modules: opens,
            },
            ..unit_of(&arena, &structure)
        };
        self.side.worker.w.error = None;
        match new_values_of(&mut self.side, &unit, ways) {
            Verdict::Accepted(values) => Answer::Values(values),
            Verdict::Declined(reason) => Answer::Declined(format!("{reason:?}")),
            Verdict::Rejected => {
                let error = self.side.worker.w.error.take();
                let Some(error) = error else {
                    // Of a declaration, which writes none.
                    return Answer::Refused(Report {
                        kind: "declaration",
                        place: String::new(),
                    });
                };
                Answer::Refused(Report {
                    kind: word(error.kind),
                    place: match error.loc {
                        u32::MAX => String::new(),
                        loc => place(&arena, loc),
                    },
                })
            }
        }
    }

    /// The warnings of the walk and of its matches in a unit it accepts: 8, 11, 12
    /// and those of [`walk_warnings`], by number and place.
    fn warnings_of(&mut self, text: &str, opens: &[String]) -> String {
        let (arena, structure) = parse(text).expect("a program");
        let unit = Unit {
            opens: Opens {
                nopervasives: true,
                modules: opens,
            },
            ..unit_of(&arena, &structure)
        };
        let result = self.side.worker.walk(&unit, &mut self.side.units);
        assert_eq!(result, Ok(()), "{text}");
        let worker = &self.side.worker;
        let rows = worker.scopes.warnings.iter().filter_map(|row| {
            let number = match row.kind {
                WarningKind::Match => match worker.w.found[row.a as usize] {
                    Found::Partial(_) | Found::AllGuarded => 8,
                    Found::UnusedMatch(_) => 11,
                    Found::UnusedPattern(_) => 12,
                    Found::Fragile(_) | Found::Unreachable | Found::Ambiguous(_) => return None,
                },
                WarningKind::UselessSpread => 23,
                WarningKind::WildcardOfConstant => 28,
                _ => return None,
            };
            Some(format!("{number} {}", place(&arena, row.loc)))
        });
        let rows = rows.collect::<Vec<_>>().join(", ");
        self.side.worker.reset();
        rows
    }

    /// Whether two answers differ because OCaml looks up every label before it types
    /// a field and today's checker does not
    /// (`a_label_that_is_not_there_comes_before_a_clash`): the new one says that the
    /// label `nowhere` is unbound, today's has a clash in the same record, before
    /// or after it.
    fn label_first(text: &str, answers: &(Answer, Answer)) -> bool {
        let (Answer::Refused(old), Answer::Refused(new)) = answers else {
            return false;
        };
        let start = |report: &Report| -> Option<(usize, usize)> {
            let (line, columns) = report.place.split_once(':')?;
            let column: usize = columns.split('-').next()?.parse().ok()?;
            Some((line.parse().ok()?, column - 1))
        };
        let (Some((clash_line, clash)), Some((line, label))) = (start(old), start(new)) else {
            return false;
        };
        let text = text.lines().nth(line - 1).expect("the line of an error");
        if (old.kind, new.kind, clash_line) != ("clash", "unbound", line)
            || !text[label..].starts_with("nowhere:")
        {
            return false;
        }
        // The braces around the label.
        let mut depth = 0;
        let open = text[..label].rfind(|c| {
            depth += i32::from(c == '}') - i32::from(c == '{');
            depth < 0
        });
        depth = 0;
        let close = text[label..].find(|c| {
            depth += i32::from(c == '{') - i32::from(c == '}');
            depth < 0
        });
        let (Some(open), Some(close)) = (open, close) else {
            return false;
        };
        (open..label + close).contains(&clash)
    }

    /// Both answers when they differ.
    pub(super) fn differ(&mut self, text: &str, opens: &[String], ways: Ways) -> Option<(Answer, Answer)> {
        let (old, new) = (self.today(text, opens), self.new_answer(text, opens, ways));
        let same = match (&old, &new) {
            (Answer::Values(old), Answer::Values(new)) if ways.number_values => {
                unshared(old) == unshared(new)
            }
            (old, new) => old == new,
        };
        (!same).then_some((old, new))
    }
}

/// Two types of another unit with a member of one name: both are found, the
/// latest first. Wrong body: one row a name in the published table.
#[test]
fn members_of_one_name_in_another_unit() {
    let library = Library::new(&[(
        "Two",
        "type a = {x: int}\ntype b = {x: int, y: int}\ntype c = P(int) | Q\ntype d = P(string)",
    )]);
    let side = library.worker();
    let mut both = Both { library, side };
    let opens = ["Two".to_string()];
    for (text, values) in [
        ("let v = {x: 1}", Some("value v: &0(Two.a)")),
        ("let v = {x: 1, y: 2}", Some("value v: &0(Two.b)")),
        ("let v = P(\"\")", Some("value v: &0(Two.d)")),
        (
            "let v = x => switch x { | Q => 1 | P(_) => 2 }",
            Some("value v: &0((&1(Two.c)) => &2(int))"),
        ),
        ("let v = P(1)", None),
    ] {
        let today = both.today(text, &opens);
        assert_eq!(
            both.new_answer(text, &opens, Ways::default()),
            today,
            "{text}"
        );
        match (&today, values) {
            (Answer::Values(found), Some(values)) => assert_eq!(found.trim(), values, "{text}"),
            (Answer::Refused(_), None) => {}
            _ => panic!("{text}: {today:?}"),
        }
    }
}

/// The path by which the type of a record is printed: that of the record spread
/// when every field is written, for each field meets a copy of the type
/// (compiler/ml/typecore.ml:3123-3129), else that of a field.
#[test]
fn a_spread_record_keeps_its_spelling() {
    let mut both = Both::new();
    for (text, path) in [
        (
            "let v = {...{y: \"\", x: 2}, y: \"a\", Again.S.x: 1}",
            "Shapes.r4",
        ),
        (
            "let v = {...{y: \"\", x: 2}, Again.S.x: 1, y: \"a\"}",
            "Shapes.r4",
        ),
        (
            "let v = {...{Again.S.y: \"\", x: 2}, y: \"a\", x: 1}",
            "Again.S.r4",
        ),
        (
            "let s = {y: \"\", x: 2}\nlet v = {...s, Again.S.x: 1}",
            "Again.S.r4",
        ),
        ("let v = {y: \"a\", Again.S.x: 1}", "Again.S.r4"),
        // The first field in the order of the declaration names the type.
        (
            "let v = {...{y: \"\", x: 2}, Within.y: \"a\", Again.S.x: 1}",
            "Shapes.r4",
        ),
        ("let v = {Within.y: \"a\", Again.S.x: 1}", "Again.S.r4"),
        // A path does not see what is opened.
        ("let v = {Within.q: \"a\", p: 1}", "Within.s1"),
        ("let v = {q: \"a\", Within.p: 1}", "Within.s1"),
        ("let v = {q: \"a\", p: 1}", "Over.s1"),
    ] {
        let opens: &[String] = match path {
            "Within.s1" | "Over.s1" => &["Shapes".to_string(), "Over".to_string()],
            _ => &["Shapes".to_string()],
        };
        let new = both.new_answer(text, opens, Ways::default());
        assert_eq!(new, both.today(text, opens), "{text}");
        let Answer::Values(values) = &new else {
            panic!("{text}: {new:?}");
        };
        assert!(
            values.contains(&format!("value v: &0({path})")),
            "{text}: {values}"
        );
    }
}

/// A label or a constructor written by two spellings of its type is one member: it
/// is written twice, a case after it is unused, a match has it. OCaml's answers:
/// accepted with the warnings of its matches and 23, or the place of its error.
/// Wrong body: members compared by the numbers of their rows.
#[test]
fn two_spellings_of_a_type_have_one_member() {
    let mut both = Both::new();
    for (text, expected) in [
        (
            "let v = {Shapes.x: 1, Over.y: \"\", Again.S.y: \"\"}",
            Err("1:35-43"),
        ),
        (
            "let v = {Shapes.y: \"\", Over.x: 1, Within.x: 2, Again.S.x: 3}",
            Err("1:35-42"),
        ),
        (
            "let f = a => {...a, Over.x: 1, Shapes.x: 1}",
            Err("1:32-39"),
        ),
        (
            "let f = a => switch a { | {Shapes.x: 1, Over.y: _, Within.x: _} => 1 | _ => 2 }",
            Err("1:28-35"),
        ),
        (
            "let f = (a: Shapes.v1) => switch a { | Shapes.A => 1 | Over.A => 2 | Again.S.B(_) => 3 | Within.C(_, _) => 4 }",
            Ok("11 1:56-61"),
        ),
        (
            "let f = (a: Shapes.v1) => switch a { | Shapes.A | Within.A => 1 | Over.B(_) => 3 }",
            Ok("8 1:27-82, 12 1:51-58"),
        ),
        (
            "let f = (a: Shapes.v1) => switch a { | Shapes.A | Over.B(_) | Within.C(_, _) => 1 }",
            Ok(""),
        ),
        (
            "let f = a => switch a { | {Shapes.x: 1, y: _} => 1 | {Over.x: 1, y: \"a\"} => 2 | {Within.y: _} => 3 }",
            Ok("11 1:54-72"),
        ),
        (
            "let f = a => switch a { | {Shapes.x: 1, Over.y: \"a\"} => 1 | {Within.x: 1, Again.S.y: \"a\"} => 2 }",
            Ok("8 1:14-96, 11 1:61-89"),
        ),
        (
            "let f = a => switch a { | {Shapes.x: 1, y: \"a\"} | {Over.x: 1, Within.y: \"a\"} => 1 | _ => 2 }",
            Ok("12 1:51-76"),
        ),
        (
            "let v = {Over.y: \"\", Shapes.x: 1}
let f = {...v, Within.x: 1, Again.S.y: \"\"}",
            Ok("23 2:9-42"),
        ),
    ] {
        let new = both.new_answer(text, &[], Ways::default());
        assert_eq!(new, both.today(text, &[]), "{text}");
        match (&new, expected) {
            (Answer::Refused(report), Err(place)) => assert_eq!(report.place, place, "{text}"),
            (Answer::Values(_), Ok(warnings)) => {
                assert_eq!(both.warnings_of(text, &[]), warnings, "{text}")
            }
            _ => panic!("{text}: {new:?}"),
        }
    }
}

/// A field that is matched gives its type to `as` whatever its spelling, so `b` has a
/// type of its own (compiler/ml/typecore.ml:639-656). OCaml accepts the first and
/// refuses the second. Wrong body: the label looked for by the number of its row.
#[test]
fn a_matched_field_of_another_spelling_is_matched() {
    let library = Library::new(&[
        ("M", "type t<'a> = {n: int, k: option<'a>}"),
        ("N", "module S = M"),
    ]);
    let side = library.worker();
    let mut both = Both { library, side };
    for (pattern, accepted) in [("{M.n: 1, N.S.k: None}", true), ("{M.n: 1}", false)] {
        let text = format!(
            "let f = x => switch x {{ | {pattern} as b => (b, x) | _ => ({{M.n: 1, k: None}}, x) }}
let g = (x: M.t<int>): (M.t<string>, _) => f(x)"
        );
        let new = both.new_answer(&text, &[], Ways::default());
        assert_eq!(new, both.today(&text, &[]), "{text}");
        match (&new, accepted) {
            (Answer::Values(_), true) => {}
            (Answer::Refused(report), false) => assert_eq!(report.place, "2:44-47"),
            _ => panic!("{text}: {new:?}"),
        }
    }
}

/// Types of another unit that only an alias reaches and that keep their manifest
/// there: `Nullable.t` is one, and `Result.t`. Each program has a worker of its own,
/// because another one gives the unit its entries.
///
/// Wrong body: the entries of a unit made for a declaration row only. The
/// first two then ask a table of 4 billion entries, the others the index of
/// `Low.w`, whose entry is the one before that of `Low`'s second declaration.
#[test]
fn members_of_a_type_only_an_alias_reaches() {
    let mut library = Library::new(&[
        ("Low", "type w = C(int) | D(int)\ntype l = {p: int, q: int}"),
        ("High", "type t = A | B\ntype r = {x: int, y: int}"),
        (
            "Re",
            "type t = High.t = A | B\ntype u = High.t = A | B\n\
             type m = High.t = A | B\ntype r = High.r = {x: int, y: int}",
        ),
        ("Mid", "module R = Re"),
    ]);
    let low = "let low = x => switch x { | Low.C(_) => 1 | D(_) => 2 }\n\
               let two = (x: Low.l) => x.p\n";
    let accepted = [
        "let f = (x: Mid.R.t) => switch x { | A => 1 | _ => 2 }",
        "let v: Mid.R.t = B",
        "let f = (x: Mid.R.u) => switch x { | A => 1 | B => 2 }",
        "let f = (x: Mid.R.r) => x.y",
        "let v: Mid.R.r = {x: 1, y: 2}",
    ];
    let refused = [
        "let f = (x: Mid.R.u) => switch x { | C => 1 | _ => 2 }",
        "let v: Mid.R.u = D",
        "let f = (x: Mid.R.m) => x.p",
        "let f = (x: Mid.R.u) => switch x { | C(_) => 1 | _ => 2 }",
    ];
    let all = accepted.iter().map(|text| (text, true));
    for (text, fine) in all.chain(refused.iter().map(|text| (text, false))) {
        for before in ["", low] {
            let side = library.worker();
            let mut both = Both { library, side };
            let text = format!("{before}{text}");
            let today = both.today(&text, &[]);
            assert_eq!(
                matches!(today, Answer::Values(_)),
                fine,
                "{text}: {today:?}"
            );
            let differ = both.differ(&text, &[], Ways::default());
            assert!(differ.is_none(), "{text}: {differ:?}");
            library = both.library;
        }
    }
}

/// Records of a type that has an expansion, built against an expected type, are one
/// node: the copy of the label's type is the node whose expansion is memorized
/// (compiler/ml/ctype.ml:779-782). As in the `.cmi` OCaml writes. `Shapes.s2` has none.
#[test]
fn records_of_one_expanded_type_are_one_node() {
    let mut both = Both::new();
    for (text, values) in [
        (
            "let f = c => c ? ({Over.p: 0}, {Over.p: 0}) : ({Over.p: 0}, {Over.p: 0})",
            "value f: &0((&1(bool)) => &2(tuple(&3(Over.s2), @3)))",
        ),
        (
            "let f = c => c ? ({Shapes.p: 0}, {Shapes.p: 0}) : ({Shapes.p: 0}, {Shapes.p: 0})",
            "value f: &0((&1(bool)) => &2(tuple(&3(Shapes.s2), &4(Shapes.s2))))",
        ),
    ] {
        let expected = Answer::Values(values.to_string());
        assert_eq!(both.today(text, &[]), expected, "{text}");
        let new = both.new_answer(text, &[], Ways::default());
        assert_eq!(new, expected, "{text}");
    }
}

/// The index by name of a type that only an alias reaches is its own, also when the
/// declaration before it has one: with an entry counted from no base, wrapping as
/// a release build does, the first program was accepted and the second refused.
/// `r1` stands before `r2` in the library, and `v2` before `v3`.
#[test]
fn a_type_only_an_alias_reaches_has_its_own_members() {
    let of = |name: &str, other: &str, use_other: &str, body: &str| {
        format!(
            "let a = (v: Aside.O.{name}) => 1\nlet b = (v: Shapes.{other}) => {use_other}\n\
             let c = (v: Aside.O.{name}) => {body}"
        )
    };
    let record = |body| of("r2", "r1", "v.y", body);
    let variant = |body| of("v3", "v2<int>", "switch v { | D => 1 | _ => 2 }", body);
    for (text, fine) in [
        (record("v.y"), false),
        (record("v.z"), true),
        (variant("switch v { | E => 1 | _ => 2 }"), false),
        (variant("switch v { | B => 1 | _ => 2 }"), true),
    ] {
        // Its own worker: another program gives the unit its entries.
        let mut both = Both::new();
        let today = both.today(&text, &[]);
        assert_eq!(
            matches!(today, Answer::Values(_)),
            fine,
            "{text}: {today:?}"
        );
        let differ = both.differ(&text, &[], Ways::default());
        assert!(differ.is_none(), "{text}: {differ:?}");
    }
}

/// Every label is looked up before the expression of any is typed, with the
/// qualifier another one has (compiler/ml/typecore.ml:1210-1223). OCaml's answer;
/// today's checker types `false` first and reports 1:45-49.
#[test]
fn a_label_that_is_not_there_comes_before_a_clash() {
    let mut both = Both::new();
    let text = "let v = {m: false, nowhere: \"a\", Shapes.x: false}";
    let expected = Report {
        kind: "unbound",
        place: "1:20-26".to_string(),
    };
    assert_eq!(
        both.new_answer(text, &[], Ways::default()),
        Answer::Refused(expected)
    );
}

/// Programs written for a rule, with OCaml's answer: accepted, or the place of
/// its first error. The kind is compared with today's checker.
#[test]
fn programs_have_ocamls_answer() {
    let mut both = Both::new();
    for (text, expected) in [
        // The front end makes an `if` of the cases `true` and `false`
        // (compiler/frontend/bs_builtin_ppx.ml:210-243).
        ("let f = switch 1 { | true => 1 | false => 2 }", "1:16"),
        ("let f = switch 1 { | false => 1 | true => 2 }", "1:16"),
        (
            "let f = switch 1 { | true if true => 1 | false => 2 }",
            "1:22-25",
        ),
        (
            "let f = switch true { | false => \"\" | true => 2 }",
            "1:34-35",
        ),
        // The value of an optional polymorphic field is polymorphic under the
        // `option`, and no value or pattern has such a type.
        (
            "type o = {h?: 'b. list<'b>}
let v = {h: (1, 2)}",
            "2:13-18",
        ),
        (
            "type o = {h?: 'b. ('b => 'b, int)}
let v = {h: (x => x, 1)}",
            "2:13-23",
        ),
        (
            "type o = {h?: 'b. list<'b>}
let v = o => switch o { | {h: (_, _)} => 1 | _ => 2 }",
            "2:31-36",
        ),
        (
            "type o = {h?: 'b. ('b, int)}
let v = o => switch o { | {h: (_, _)} => 1 | _ => 2 }",
            "2:31-36",
        ),
        (
            "type o = {h?: 'b. list<'b>}
let v = {h: ?None}",
            "accepted",
        ),
        (
            "type o = {h?: 'b. list<'b>}
let v = o => o.h",
            "accepted",
        ),
        // What is matched is an application: only what its type gives away is
        // general (2868).
        (
            "let mk = _ => list{}
let f = () => switch mk(1) { | x => (list{1, ...x}, list{\"\", ...x}) }",
            "accepted",
        ),
        (
            "let mk = _ => []
let f = () => switch mk(1) { | x => ([x, [1]], [x, [\"\"]]) }",
            "2:53-54",
        ),
        // The type of a variable from what a parameter is stays one type (4783-4872).
        (
            "let f = x => {let g = () => switch x { | (a, _) => a }; ([g(), 1], [g(), 2])}",
            "accepted",
        ),
        (
            r#"let f = x => {let g = switch x { | (a, _) => () => a }; ([g(), 1], [g(), ""])}"#,
            "1:74-75",
        ),
        (
            r#"let f = x => {let g = switch x { | y => () => y }; ([g(), 1], [g(), ""])}"#,
            "1:69-70",
        ),
        (
            r#"type r<'a> = {v: 'a}
let f = x => {let g = switch x { | {v} => () => v }; ([g(), 1], [g(), ""])}"#,
            "2:71-72",
        ),
        (
            r#"let f = x => {let g = switch x { | (a, _) as y => () => (a, y) }; ([g(), (1, (1, 1))], [g(), ("", ("", 1))])}"#,
            "1:95-96",
        ),
        (
            r#"let f = x => {let g = switch x { | Some(_) as y => () => y | None => () => None }; ([g(), Some(1)], [g(), Some("")])}"#,
            "1:112-113",
        ),
        // Of a generalized value each use is an instance.
        (
            r#"let f = () => {let g = switch None { | y => () => y }; ([g(), Some(1)], [g(), Some("")])}"#,
            "accepted",
        ),
        (
            r#"let f = switch (x => x) { | g => (g(1), g("")) }"#,
            "accepted",
        ),
        (
            r#"let n = None
let a = switch n { | Some(1) => 1 | _ => 2 }
let b = switch n { | Some("") => 1 | _ => 2 }"#,
            "accepted",
        ),
        // Two cases that clash: of a generic value at the whole pattern (4860-4869), else at the part.
        (
            r#"let f = () => switch None { | Some(1) => 1 | Some("a") => 2 | _ => 3 }"#,
            "1:46-54",
        ),
        (
            r#"let f = x => switch x { | Some(1) => 1 | Some("a") => 2 | _ => 3 }"#,
            "1:47-49",
        ),
        (
            r#"let f = switch (None, None) { | (Some(1), Some("")) => 1 | (Some(""), _) => 2 | _ => 3 }"#,
            "1:60-72",
        ),
        // A polymorphic field in a pattern (1734-1743).
        (
            r#"type r = {id: 'a. 'a => 'a}
let f = x => switch x { | {id} => (id(1), id("")) }"#,
            "accepted",
        ),
        (
            "type r = {o: 'a. option<'a>}
let f = x => switch x { | {o: Some(1)} => 1 | _ => 2 }",
            "2:28",
        ),
        (
            "type r = {o: 'a. option<'a>}
let f = x => switch x { | {o: None} => 1 | {o: Some(_)} => 2 }",
            "accepted",
        ),
        (
            "type r = {x?: 'a. 'a => 'a}
let f = r => switch r { | {x} => x(1) | _ => 0 }",
            "2:34",
        ),
        // One that is built: typed with the field's type, then without it (4342-4359, decision 100).
        (
            "type t<'a> = list<'b> constraint 'a = array<'b>
type r = {f: 'b. t<array<'b>>}
let mk = () => list{}
let x = {f: mk()}",
            "accepted",
        ),
        (
            "type t<'a> = list<'b> constraint 'a = array<'b>
type r = {f: 'b. t<array<'b>>}
let mk = () => list{}
let x = {f: switch 1 { | _ => {let u = mk(); u} }}",
            "accepted",
        ),
        (
            "type t<'a> = list<'b> constraint 'a = array<'b>
type r = {f: 'b. t<array<'b>>}
let mk = () => list{1}
let x = {f: mk()}",
            "4:13-16",
        ),
        (
            "type r = {f: 'b. list<'b>}
let mk = () => list{}
let x = {f: mk()}",
            "accepted",
        ),
        (
            "type r = {f: 'b. list<'b>}
let x = {f: switch 1 { | _ => 1 }}",
            "2:31",
        ),
        (
            "type r = {id: 'a. 'a => 'a}
let a = {id: x => x}
let b = {id: x => {let _ = [x, 1]; x}}",
            "3:14-37",
        ),
        // The arguments of a constructor and a tuple (1306-1329).
        (
            "type t = B(int, int) | C((int, int))
let a = (B((1, 2)), C(1, 2), B(1, 2), C((1, 2)))",
            "accepted",
        ),
        (
            "type t = B(int, int) | C((int, int))
let f = x => switch x { | B((a, b)) => (a, b) | C(a, b) => (b, a) }",
            "accepted",
        ),
        (
            "type t = B(int, int)
let f = x => switch x { | B(_, _, _) => 2 }",
            "2:27-36",
        ),
        (
            r#"type t = B(int, int) | C((int, int))
let a = C(1, "")"#,
            "2:14-15",
        ),
        (
            "type t = B(int, int) | C((int, int))
let a = C(1, 2, 3)",
            "2:10-18",
        ),
        (
            "type t = B(int, int)
let p = (1, 2)
let a = B(p)",
            "3:9-12",
        ),
        (
            "type t = B(int, int)
let f = x => switch x { | B(_) => 1 }",
            "accepted",
        ),
        // The variables of an or-pattern (1783-1826).
        (
            "type t = A(int) | B(int)
let f = x => switch x { | A(n) | B(_) => 1 }",
            "2:27-37",
        ),
        (
            "type t = A(int) | B(int)
let f = x => switch x { | A(_) | B(n) => 1 }",
            "2:27-37",
        ),
        (
            "type t = A(int) | B(string)
let f = x => switch x { | A(n) | B(n) => 1 }",
            "2:27-37",
        ),
        (
            "type t = A(int, int) | B(int, int) | C(int, int)
let f = x => switch x { | A(a, b) | (B(a, _) | C(b, _)) => 0 }",
            "2:37-55",
        ),
        (
            "type t = A(int, int) | B(string, string)
let f = x => switch x { | A(b, a) | B(b, a) => 0 }",
            "2:27-43",
        ),
        (
            "type t = A(int) | B(int)
let f = x => switch x { | (n, A(n) | B(n)) => 0 }",
            "2:33",
        ),
        (
            "let f = x => switch x { | (a, b) | (b, a) => [a, b] }",
            "accepted",
        ),
        (
            r#"let f = x => switch x { | (1, b) | (b, "") => b | _ => 0 }"#,
            "1:27-42",
        ),
        // `as` (1631-1645): a constructor leaves the parameters it does not mention free.
        (
            r#"type t<'a> = A | B('a)
let f = x => switch x { | A as y => (y, [x, B(1)]) | B(_) => (B(""), []) }"#,
            "accepted",
        ),
        (
            r#"type t<'a> = A | B('a)
let f = x => switch x { | B(_) => (B(""), [x, B(1)]) | y => (y, []) }"#,
            "2:62",
        ),
        (
            r#"type t<'a> = A | C | B('a)
let f = x => switch x { | (A | C) as y => (y, [x, B(1)]) | _ => (B(""), []) }"#,
            "accepted",
        ),
        (
            r#"let f = x => switch x { | [] as y => (y, [x, [1]]) | _ => ([""], []) }"#,
            "1:61-62",
        ),
        (
            r#"type t<'a> = {k: option<'a>, n: int}
let f = x => switch x { | {k: None} as y => (y, [x, {k: Some(1), n: 1}]) | _ => ({k: Some(""), n: 1}, []) }"#,
            "accepted",
        ),
        (
            r#"type t<'a> = {k: option<'a>, n: int}
let f = x => switch x { | {n: 1} as y => (y, [x, {k: Some(1), n: 1}]) | _ => ({k: Some(""), n: 1}, []) }"#,
            "2:88-89",
        ),
        (
            r#"type t<'a> = {mutable k: option<'a>, n: int}
let f = x => switch x { | {k: None} as y => (y, [x, {k: Some(1), n: 1}]) | _ => ({k: Some(""), n: 1}, []) }"#,
            "2:91-92",
        ),
        // Constants and intervals.
        (
            "let f = x => switch x { | 'a'..'c' | 'x' => 1 | _ => 2 }",
            "accepted",
        ),
        (
            "let f = x => switch x { | 1 .. 5 => 1 | _ => 2 }",
            "accepted",
        ),
        (
            r#"let f = x => switch x { | "a" .. "c" => 1 | _ => 2 }"#,
            "1:27-36",
        ),
        (
            "let f = x => switch x { | 1.5 .. 2.5 => 1 | _ => 2 }",
            "1:27-36",
        ),
        (
            "let f = x => switch x { | 'c'..'a' => 1 | _ => 2 }",
            "accepted",
        ),
        (
            "let f = x => switch x { | -1 | 2 => 1 | 99999999999999999999 => 3 | _ => 2 }",
            "1:41-60",
        ),
        (
            "let f = x => switch x { | 1n => 1 | -1n => 2 | _ => 3 }",
            "accepted",
        ),
        ("let f = x => switch x { | (x, x) => 1 }", "1:31"),
        ("let f = ((x, x)) => 1", "1:14"),
        ("let f = (x, (x, y)) => 1", "accepted"),
        // Records.
        (
            "type a = {x: int, y: int}
let r = {...1, x: 1}",
            "2:13",
        ),
        (
            r#"type a<'p> = {x: 'p}
let f = r => ([r, {x: 1}], {...r, x: ""})"#,
            "accepted",
        ),
        (
            r#"type a<'p> = {x: 'p, y: 'p}
let f = r => ([r, {x: 1, y: 1}], {...r, x: ""})"#,
            "2:34-46",
        ),
        (
            "type a = {x: int, y: int}
type b = {x: int, z: int}
let f = r => ([r, {x: 1, z: 1}], [{...r, x: 1}, {x: 1, y: 1}])",
            "3:56",
        ),
        (
            r#"type a = {mutable l: int}
let f = r => r.l = """#,
            "2:20-21",
        ),
        (
            "type a = {l: int}
let f = r => r.l = 1",
            "2:14-20",
        ),
        (
            "type a = {l: int}
let f = 1.l",
            "2:9-11",
        ),
        (
            "type a = {l: int}
let x = {l: 1}
let f = x.m",
            "3:11",
        ),
        (
            "type a = {l: int}
type b = {m: int}
let x = {l: 1}
let f = x.m",
            "4:11",
        ),
        (
            "type a = {l: int}
type b = {l: int, m: int}
let x = {l: 1}
let f = x.l",
            "accepted",
        ),
        ("let f = {x: 1}", "1:10"),
        ("let f = {}", "1:9-10"),
        (
            r#"type a<'p> = {x: 'p, y: int}
let r = {x: x => x, y: 1}
let b = (r.x(1), r.x(""))"#,
            "accepted",
        ),
        (
            r#"type a<'p> = {mutable x: 'p, y: int}
let r = {x: x => x, y: 1}
let b = (r.x(1), r.x(""))"#,
            "3:22-23",
        ),
        (
            "type a = {x: int, y: int}
type b = {x: string, z: int}
let r = {x: 1}",
            "3:13",
        ),
        (
            r#"type a<'p> = {mutable x?: 'p}
type w<'p> = {v: a<'p>}
let r = {v: {}}
let b = ([r, {v: {x: 1}}], [r, {v: {x: ""}}])"#,
            "4:40-41",
        ),
        (
            r#"type a<'p> = {x?: 'p}
type w<'p> = {v: a<'p>}
let r = {v: {}}
let b = ([r, {v: {x: 1}}], [r, {v: {x: ""}}])"#,
            "accepted",
        ),
        (
            "type a = {x: int, y: int}
let f = ({x, y}) => (y, x)
let g = f({y: 1, x: 2})",
            "accepted",
        ),
        (
            "type a = {x: int, y: int}
let {x, y: z} = {y: 1, x: 2}
let w = (x, z)",
            "accepted",
        ),
        // Optional fields.
        (
            "type a = {x?: int}
let b = [{x: 1}, {x: ?Some(1)}, {x: ?None}, {}]
let f = r => r.x
let g = r => switch r { | {x: 1} => 1 | {x: ?Some(y)} => y | {x: ?None} => 0 | _ => 2 }",
            "accepted",
        ),
        (
            "type a = {x?: option<int>}
let b = [{x: 1}]",
            "2:14",
        ),
        (
            "type a = {x?: option<int>}
let b = [{x: Some(1)}, {x: ?Some(None)}]",
            "accepted",
        ),
        (
            "type option<'a> = Mine('a)
type a = {x?: int}
let b = {x: ?Mine(1)}",
            "accepted",
        ),
        (
            "type option<'a> = Mine('a)
type a = {x?: int}
let b = {x: 1}",
            "nowhere",
        ),
        // A `let` pattern (5052-5137).
        (
            r#"let (a, b) = (x => x, 1)
let c = (a(1), a(""))"#,
            "accepted",
        ),
        (
            r#"let (a, b) = (x => x)((x => x, 1))
let c = (a(1), a(""))"#,
            "2:18-19",
        ),
        ("let (a, a) = (1, 2)", "1:9"),
        ("let (a, b) = 1", "1:14"),
        ("let {contents: a} = 1", "1:6-13"),
        (r#"let (a, b) as c = (1, "")"#, "accepted"),
        (r#"let _ = [Some(1), Some("")]"#, "1:24-25"),
        ("let (Some(a) | None as a) = Some(1)", "1:34"),
    ] {
        let today = both.today(text, &[]);
        for ways in WAYS {
            let new = both.new_answer(text, &[], ways);
            let place = match &new {
                Answer::Values(_) => "accepted",
                Answer::Refused(report) if report.place.is_empty() => "nowhere",
                Answer::Refused(report) => &report.place,
                other => panic!("{text}: {other:?}"),
            };
            assert_eq!(place, expected, "{text} {ways:?}");
            assert_eq!(new, today, "{text} {ways:?}");
        }
    }
}

/// The front end makes a `switch` of a local `let` of a record
/// (compiler/frontend/bs_builtin_ppx.ml:373-400): the value is typed first.
#[test]
fn a_local_let_of_a_record_is_a_switch() {
    let mut both = Both::new();
    for (text, expected) in [
        (
            "type u = A | B
type w = A | C
type o<'a> = {v: 'a}
let f = _ => {let {v: B | A} = {v: A}; 1}",
            "4:23",
        ),
        (
            "type b = {p: int, q: string}
type a = {p: int}
let f = _ => {let {p} = {p: 1, q: \"\"}; p}",
            "accepted",
        ),
        (
            "type b = {p: int, q: string}
type a = {p: int}
let f = _ => {let {p} as r = {p: 1, q: \"\"}; (p, r)}",
            "accepted",
        ),
    ] {
        let today = both.today(text, &[]);
        for ways in WAYS {
            let new = both.new_answer(text, &[], ways);
            let place = match &new {
                Answer::Values(_) => "accepted",
                Answer::Refused(report) => &report.place,
                other => panic!("{text}: {other:?}"),
            };
            assert_eq!(place, expected, "{text} {ways:?}");
            assert_eq!(new, today, "{text} {ways:?}");
        }
    }
}

/// The warnings of the walk, by number and place, in OCaml's order. 26 and 27 of
/// these programs are not compared, nor is 52, which is of exceptions.
#[test]
fn warnings_are_ocamls() {
    let library = Library::new(&[(
        "Priv",
        "type t = private {mutable x: int, y: int}\ntype v = | @deprecated(\"no\") A | B(int)\ntype a = P1 | P2\ntype b = a = P1 | P2\ntype c = Z\ntype d = Z",
    )]);
    let mut side = library.worker();
    for (text, expected) in [
        (
            "type a = {x: int, y: int, z?: int}
let f = r => switch r { | {x: 1} => 1 | {y: 1, _} => 2 | {x, y} => x }",
            "9 2:27-32, 9 2:58-63",
        ),
        (
            "type a = {x: int, y: int}
let f = r => [{...r, x: 1, y: 2}, {...r, x: 1}]",
            "23 2:15-32",
        ),
        (
            "type t = A | B(int, int)
let f = x => switch x { | A(_) => 1 | B(_) => 2 }",
            "28 2:29",
        ),
        (
            "type a = A | B
type b = A | C
let f = A",
            "41 3:9",
        ),
        (
            "type a = {x: int, y: int}
type b = {x: int, y: int}
let f = {x: 1, y: 2}",
            "41 3:9-20",
        ),
        (
            "type a = {x: int}
type b = {x: int}
let f = r => r.x",
            "41 3:16",
        ),
        (
            "type a = {x: int, y: int}
type b = {x: int, y: int}
type c = {x: int, y: int}
let f = r => switch r { | {x, y} => [x, y] }",
            "41 4:27-32",
        ),
        (
            "type a = A | B
type b = A | C
let f = x => switch x { | A => 1 | _ => 2 }",
            "41 3:27",
        ),
        (
            "let f = Priv.P1
let g = Priv.Z",
            "41 2:9-14",
        ),
        (
            r#"type t = | @deprecated("no") A | @deprecated("not me") B(int) | C
let f = x => switch x { | A => B(1) | y => y }
let g = [A, C]"#,
            "3 2:27, 3 2:32-35, 3 3:10",
        ),
        (
            r#"type t = {@deprecated("no") x: int, y: int}
let f = r => switch r { | {x, y} => r.x }
let g = {x: 1, y: 2}"#,
            "",
        ),
        ("let f = r => {let _ = r.Priv.x; r.x = 1}", "111 1:35"),
        (
            "let f = [Priv.A, Priv.B(1)]
let g = x => switch x { | Priv.A => 1 | Priv.B(_) => 2 }
let h = r => switch r { | {Priv.x: 1} => 1 | {Priv.x: _, y: _} => 2 }",
            "3 1:10-15, 3 2:27-32, 9 3:27-37",
        ),
        (
            r#"type t = {@deprecated("no") x: int, y: int}
type c = | @deprecated("no") A | B
let f = r => switch r { | (({x: 1}, _) | (_, A)) as z => [z] | _ => [] }"#,
            "9 3:29-34, 3 3:46",
        ),
        (
            "type a = {x: int}
type b = {x: int}
let r = {x: 1}
let f = [r.x]",
            "41 3:9-14",
        ),
        (
            "type a = {x: int, y: int}
type b = {x: int, y: int}
type c = {x: int, z: int}
let f = {x: 1, y: 2}
let g = {x: 1, z: 2}
let h = r => switch r { | {y: 1} => 1 | _ => 2 }",
            "41 4:9-20, 41 6:27-32, 9 6:27-32",
        ),
        (
            "type t = A | B(int, int)
let f = x => switch x { | (A(_), A(_)) => 1 | (B(_), _) => 2 | _ => 3 }",
            "28 2:30, 28 2:36",
        ),
        (
            "type t<'a> = list<'b> constraint 'a = array<'b>
type r = {f: 'b. t<array<'b>>}
type a = {x: int}
type b = {x: int}
let mk = _ => list{}
let v = {f: switch {x: 1} { | {x: 1} as z => mk(z) | {x: _} => mk({x: 2}) }}",
            "41 6:20-25, 41 6:67-72, 41 6:20-25, 41 6:67-72",
        ),
        // The first time the outer record gives `y`, or the inner parameter, its
        // type; the second time it does not, and the inner value must be typed again.
        (
            "type t<'a> = list<'b> constraint 'a = array<'b>
type r = {f: 'b. t<array<'b>>}
type b = {x: int}
type a = {x: int}
type p<'k> = {h: 'b. ('k, t<array<'b>>)}
type q = {g: 'b. (a, r, t<array<'b>>)}
type s = {i: 'b. (p<a>, t<array<'b>>)}
let mk = _ => list{}
let v = y => {g: (y, {f: mk(y.x)}, mk(1))}",
            "41 9:31, 41 9:31",
        ),
        (
            "type t<'a> = list<'b> constraint 'a = array<'b>
type r = {f: 'b. t<array<'b>>}
type b = {x: int}
type a = {x: int}
type p<'k> = {h: 'b. ('k, t<array<'b>>)}
type q = {g: 'b. (a, r, t<array<'b>>)}
type s = {i: 'b. (p<a>, t<array<'b>>)}
let mk = _ => list{}
let v = {i: ({h: ({x: 1}, mk(1))}, mk(1))}",
            "41 9:19-24, 41 9:19-24, 41 9:19-24",
        ),
        (
            "type t<'a> = list<'b> constraint 'a = array<'b>
type r = {f: 'b. t<array<'b>>}
type b = {x: int}
type a = {x: int}
type p<'k> = {h: 'b. ('k, t<array<'b>>)}
type q = {g: 'b. (a, r, t<array<'b>>)}
type s = {i: 'b. (p<a>, t<array<'b>>)}
let mk = _ => list{}
let v = y => {g: (y, {f: mk((y.x, {f: mk(1)}))}, mk(1))}",
            "41 9:32, 41 9:32",
        ),
        (
            "type t<'a> = list<'b> constraint 'a = array<'b>
type r = {f: 'b. t<array<'b>>}
type b = {x: int}
type a = {x: int}
type p<'k> = {h: 'b. ('k, t<array<'b>>)}
type q = {g: 'b. (a, r, t<array<'b>>)}
type s = {i: 'b. (p<a>, t<array<'b>>)}
let mk = _ => list{}
let v = y => {g: (y, {f: mk((y.x, {f: list{}}))}, mk(1))}",
            "41 9:32, 41 9:32",
        ),
        (
            "type t<'a> = list<'b> constraint 'a = array<'b>
type r = {f: 'b. t<array<'b>>}
type b = {x: int}
type a = {x: int}
type p<'k> = {h: 'b. ('k, t<array<'b>>)}
type q = {g: 'b. (a, r, t<array<'b>>)}
type s = {i: 'b. (p<a>, t<array<'b>>)}
let mk = _ => list{}
let v = y => {g: (y, {let z = y; {f: mk(z.x)}}, mk(1))}",
            "41 9:43, 41 9:43",
        ),
        // The check of a match types a pattern again and reports what is below the
        // root of a case, and a missing case, without a place. OCaml reports the root a
        // second time too, at its place (CHECKER_DEPARTURES.md, N-4).
        (
            "let f = x => switch x { | Priv.A => 1 | _ => 2 }",
            "3 1:27-32",
        ),
        (
            "let f = x => switch x { | Priv.B(_) => 1 | A => 2 }",
            "3 1:44",
        ),
        (
            "let f = x => switch x { | Priv.B(_) => 1 | A as y => { let _ = y; 2 } }",
            "3 1:44",
        ),
        ("let f = x => switch x { | Priv.B(_) => 1 }", "3 -"),
        (
            "let f = x => switch x { | (Priv.B(_), 1) => 1 | (Priv.A, _) => 2 | _ => 3 }",
            "3 1:50-55, 3 -",
        ),
        (
            "type s = | @deprecated(\"one\") One(int)
type t = | @deprecated(\"x\") X(s, bool) | Y
let f = x => switch x { | X(One(1), true) => 1 }",
            "3 3:27-41, 3 3:29-34, 3 -, 3 -, 3 -, 3 -",
        ),
        // An annotation is a value from outside too: the outer record gives `'k`.
        (
            "type t<'a> = list<'b> constraint 'a = array<'b>
type r = {f: 'b. t<array<'b>>}
type b = {x: int}
type a = {x: int}
type q = {g: 'b. (a, r, t<array<'b>>)}
let mk = _ => list{}
let v = y => {g: ((y: 'k), {f: mk((z: 'k) => z.x)}, mk(1))}",
            "41 7:48, 41 7:48",
        ),
    ] {
        let (arena, structure) = parse(text).expect("a program");
        let result = side
            .worker
            .walk(&every_warning(&arena, &structure), &mut side.units);
        assert!(result.is_ok(), "{result:?} {text}");
        let rows = walk_warnings(&arena, &side.worker.scopes.warnings);
        side.worker.reset();
        assert_eq!(rows, expected, "{text}");
    }
}

/// [`unit_of`] with every warning on.
pub(super) fn every_warning<'a>(arena: &'a ParseArena, structure: &'a [StructureItem]) -> Unit<'a> {
    const EVERY: WarningConfig = WarningConfig::everything();
    Unit {
        warnings: &EVERY,
        ..unit_of(arena, structure)
    }
}

/// Which constructors warning 37 is asked of at the end: none of a type whose name
/// starts with `_` (compiler/ml/env.ml:1825).
#[test]
fn constructors_of_an_underscored_type_may_be_unused() {
    let mut side = Library::new(&[]).worker();
    for (text, expected) in [
        ("type _t = A | B", 0),
        ("type t = A | B", 2),
        ("type rec _t = A(u) | B and u = C(_t)", 1),
    ] {
        let (arena, structure) = parse(text).expect("a program");
        let result = side
            .worker
            .walk(&unit_of(&arena, &structure), &mut side.units);
        assert!(result.is_ok(), "{result:?} {text}");
        let scopes = &side.worker.scopes;
        let armed = scopes.armed.iter().filter(|&&entry| {
            entry & (ARMED_MATCH | ARMED_OPEN) == 0
                && scopes.binders.kind[entry as usize].is_constructor()
        });
        assert_eq!(armed.count(), expected, "{text}");
        side.worker.reset();
    }
}

/// The variables nobody uses, in the order armed: not one that says so by its name.
#[test]
fn a_variable_may_say_that_it_is_unused() {
    let text = "let f = (_a, b) => switch 1 { | _c as d => {let _e = 1; let g = 2; 3} }";
    let mut side = Library::new(&[]).worker();
    let (arena, structure) = parse(text).expect("a program");
    let answer = side
        .worker
        .walk(&unit_of(&arena, &structure), &mut side.units);
    assert_eq!(answer, Ok(()));
    let scopes = &side.worker.scopes;
    let unused = scopes
        .warnings
        .iter()
        .filter(|row| row.kind == WarningKind::Unused)
        .map(|row| {
            scopes
                .names
                .text(Key(scopes.binders.key[row.a as usize]).name())
        });
    assert_eq!(unused.collect::<Vec<_>>(), ["b", "d", "g"]);
}

/// The seeds of [`generated_units_agree`] whose two answers differ as
/// `Both::label_first` says, each read, and refused by OCaml at the place the new
/// checker gives. One that is not here fails the test, which prints it.
const LABEL_FIRST: [u64; 6] = [564, 1180, 1300, 1408, 2403, 2636];

/// Every seed alike by today's checker and by the new one: the verdict, the
/// types of the values, and the kind and the place of the first error, but for
/// [`LABEL_FIRST`].
#[test]
fn generated_units_agree() {
    let mut both = Both::new();
    let from: u64 = std::env::var("TC_FROM").map_or(0, |seed| seed.parse().unwrap());
    let count: u64 = std::env::var("TC_COUNT").map_or(3_000, |count| count.parse().unwrap());
    let shown: usize = std::env::var("TC_SHOW").map_or(1, |shown| shown.parse().unwrap());
    let (mut accepted, mut differ) = (0, 0);
    let mut refused = std::collections::BTreeMap::new();
    for seed in from..from + count {
        let case = generate(seed);
        let opens = case.opens();
        let text = case.items.text();
        for ways in WAYS {
            let Some(answers) = both.differ(&text, &opens, ways) else {
                continue;
            };
            if Both::label_first(&text, &answers) {
                println!("---- seed {seed}, a label first\n{text}\n{answers:?}");
                if LABEL_FIRST.contains(&seed) {
                    continue;
                }
            }
            differ += 1;
            if differ > shown {
                break;
            }
            let cell = std::cell::RefCell::new(&mut both);
            let small = shrink(&case, &|case| {
                cell.borrow_mut()
                    .differ(&case.items.text(), &opens, ways)
                    .is_some_and(|(old, _)| old != Answer::Unparsed)
            });
            let text = small.items.text();
            let answers = both.differ(&text, &opens, ways);
            let report = todays_answer_opened(&both.library.registry, &opens, &text);
            println!("---- seed {seed} {ways:?} opened {opens:?}\n{text}\n{answers:?}");
            if let Err(report) = report {
                println!("{report}");
            }
            break;
        }
        match both.today(&text, &opens) {
            Answer::Refused(report) => *refused.entry(report.kind).or_insert(0) += 1,
            Answer::Values(_) => accepted += 1,
            other => panic!("seed {seed}: {other:?}\n{text}"),
        }
    }
    println!("{accepted} accepted, refused {refused:?}, {differ} differ");
    assert_eq!(differ, 0);
    assert!(accepted * 4 > count, "{accepted} accepted");
}

/// Both answers to the texts of the file `TC_TEXT`, which `////` separates; one
/// that starts with `opened` has the library opened.
#[test]
#[ignore = "for looking at a program by hand"]
fn answers_to_a_file() {
    let file = std::env::var("TC_TEXT").expect("TC_TEXT names a file");
    let file = std::fs::read_to_string(file).unwrap();
    let mut both = Both::new();
    for text in file.split("////").skip(1) {
        let (name, text) = text.split_once('\n').expect("a name, then the text");
        let opens = match name.contains("opened") {
            true => vec!["Shapes".to_string()],
            false => vec![],
        };
        let new = both.new_answer(text, &opens, Ways::default());
        let old = both.today(text, &opens);
        let same = if old == new { "same" } else { "DIFFER" };
        println!("==== {name}: {same}\n{text}  today {old:?}\n  new   {new:?}");
    }
}

/// Leave the generated units, the library and what the two checkers say in the
/// directory `TC_UNITS`, for a run of OCaml over them. `P*` is an accepted unit
/// with a clash at its end that prints the type of every value.
#[test]
#[ignore = "writes files for a run of OCaml"]
fn write_units_for_ocaml() {
    let directory = std::env::var("TC_UNITS").expect("TC_UNITS names a directory");
    let from: u64 = std::env::var("TC_FROM").map_or(0, |seed| seed.parse().unwrap());
    let count: u64 = std::env::var("TC_COUNT").map_or(20_000, |count| count.parse().unwrap());
    let directory = std::path::Path::new(&directory);
    let write = |name: String, text: &str| std::fs::write(directory.join(name), text).unwrap();
    let mut both = Both::new();
    for (name, text) in member_oracle::units() {
        write(format!("{name}.res"), &text);
    }
    let mut list = String::new();
    for seed in from..from + count {
        let case = generate(seed);
        let (opens, text) = (case.opens(), case.items.text());
        let new = both.new_answer(&text, &opens, Ways::default());
        let same = both.today(&text, &opens) == new;
        let place = match &new {
            Answer::Values(_) => "accepted",
            Answer::Refused(report) if report.place.is_empty() => "nowhere",
            Answer::Refused(report) => &report.place,
            _ => "declined",
        };
        write(format!("U{seed}.res"), &text);
        if let Answer::Values(_) = &new {
            write(format!("U{seed}.warn"), &both.warnings_of(&text, &opens));
        }
        let mut texts = vec![(format!("U{seed}"), text)];
        if let Answer::Values(values) = &new {
            write(format!("P{seed}.new"), values);
            let names: Vec<&str> = values
                .lines()
                .filter_map(|line| line.strip_prefix("value ")?.split(':').next())
                .collect();
            if !names.is_empty() {
                // Two items: a tuple that is written where an `int` is expected has
                // the type `('a, 'b)` in the report.
                let probe = format!(
                    "{}\nlet probe = ({})\nlet probed: int = probe\n",
                    texts[0].1,
                    names.join(", ")
                );
                write(format!("P{seed}.res"), &probe);
                texts.push((format!("P{seed}"), probe));
            }
        }
        for (name, text) in texts {
            let said = todays_answer_opened(&both.library.registry, &opens, &text);
            write(
                format!("{name}.today"),
                &said.map_or_else(|text| text, |_| String::new()),
            );
            let opened = if opens.is_empty() {
                "-".to_string()
            } else {
                opens.join(",")
            };
            let same = u8::from(same);
            list += &format!("{name} {opened} {same} {place}\n");
        }
    }
    write("list.txt".to_string(), &list);
}

/// The interfaces OCaml published for the units in the directory `TC_UNITS`
/// against what each checker says of the unit's values, to the node: which types
/// of a value are one node can be seen by a unit that uses it.
#[test]
#[ignore = "reads files of a run of OCaml"]
fn interfaces_of_ocaml_agree() {
    let directory = std::env::var("TC_UNITS").expect("TC_UNITS names a directory");
    let shown: usize = std::env::var("TC_SHOW").map_or(3, |shown| shown.parse().unwrap());
    let directory = std::path::Path::new(&directory);
    let mut both = Both::new();
    let (mut same, mut today, mut new) = (0, 0, 0);
    for line in std::fs::read_to_string(directory.join("list.txt"))
        .unwrap()
        .lines()
    {
        let mut words = line.split(' ');
        let (name, opens) = (words.next().unwrap(), words.next().unwrap());
        let file = directory.join(format!("{name}.cmi"));
        if !name.starts_with('U') || !file.exists() {
            continue;
        }
        let opens: Vec<String> = match opens {
            "-" => vec![],
            opens => opens.split(',').map(String::from).collect(),
        };
        let text = std::fs::read_to_string(directory.join(format!("{name}.res"))).unwrap();
        let ctx = TypeContext::new(Arc::new(IdGenerator::new()));
        let read = read_cmi(file.to_str().unwrap()).expect("an interface");
        let read = SigReadContext::new(&ctx).read_signature(&read.cmi_sign);
        let read = canonical_signature(&ctx, name, &read, None, None);
        let ocaml = Answer::Values(without_positions(&values_of(&read)));
        let answers = [
            both.today(&text, &opens),
            both.new_answer(&text, &opens, Ways::default()),
        ];
        let agree = answers.each_ref().map(|answer| *answer == ocaml);
        same += u32::from(agree == [true, true]);
        today += u32::from(!agree[0]);
        new += u32::from(!agree[1]);
        if !agree[1] && new as usize <= shown {
            println!(
                "---- {name} {opens:?}\n{text}ocaml {ocaml:?}\ntoday {:?}\nnew   {:?}",
                answers[0], answers[1]
            );
        }
        if !agree[0] {
            println!("today differs: {name}, new differs: {}", !agree[1]);
        }
    }
    println!("{same} as OCaml, today differs in {today}, new in {new}");
    assert_eq!(new, 0);
}

// ---------------------------------------------------------------------------
// Cost.
// ---------------------------------------------------------------------------

pub(super) fn join(n: usize, element: impl Fn(usize) -> String, between: &str) -> String {
    (0..n).map(element).collect::<Vec<_>>().join(between)
}

/// The steps of a unit of `n` elements over the unit `Big` at 1,000 and 10,000,
/// and that it is accepted: linear, counted, and at most `per_element` an
/// element. It runs on a stack of 2 MB.
pub(super) fn linear(shape: &str, big: fn(usize) -> String, make: fn(usize) -> String, per_element: u64) {
    let steps_at = |n: usize| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn(move || {
                // The parser is recursive, and so is today's checker, which
                // publishes `Big`.
                let library = Library::new(&[("Big", &big(n))]);
                let (arena, structure) = parse(&make(n)).expect("a program");
                let walk = move || {
                    let mut side = library.worker();
                    let steps = steps::scope(|| {
                        let unit = unit_of(&arena, &structure);
                        let result = side.worker.walk(&unit, &mut side.units);
                        assert!(result.is_ok(), "{result:?} {:?}", side.worker.w.error);
                    });
                    drop(side);
                    // Dropping the tree recurses.
                    (steps, library, arena, structure)
                };
                let small = std::thread::Builder::new().stack_size(2 << 20);
                small.spawn(walk).unwrap().join().unwrap().0
            })
            .unwrap()
            .join()
            .unwrap()
    };
    let (small, large) = (steps_at(1_000), steps_at(10_000));
    println!("{shape}: {small} steps at 1,000, {large} at 10,000");
    assert!(small >= 1_000, "{shape}: {small} steps at 1,000");
    // A search among n members is log n.
    assert!(
        large <= 14 * small && large <= per_element * 10_000 + 1_000,
        "{shape}: {small} at 1,000, {large} at 10,000"
    );
}

fn no_library(_: usize) -> String {
    String::new()
}

fn constructors(n: usize) -> String {
    format!("type t = {}", join(n, |at| format!("A{at}(int)"), " | "))
}

fn fields(n: usize) -> String {
    format!("type r = {{{}}}", join(n, |at| format!("f{at}: int"), ", "))
}

/// Cases, fields, parts, depths and uses.
///
/// Not here: a `switch` over a generic type n deep. Its patterns are typed
/// against copies of the type, which are then unified, and that is quadratic in
/// the depth of two equal types (R3, `occur` once a pair, as in OCaml).
#[test]
fn what_is_written_is_linear() {
    linear(
        "n cases of a type of n constructors",
        no_library,
        |n| {
            format!(
                "{}\nlet f = x => switch x {{ {} }}",
                constructors(n),
                join(n, |at| format!("| A{at}(y) => y"), " ")
            )
        },
        // 4 of them the end of the unit: the constructor bound, marked and asked twice.
        100 + 4,
    );
    linear(
        "n cases of another unit's type",
        constructors,
        |n| {
            format!(
                "let f = x => switch x {{ {} }}",
                join(n, |at| format!("| Big.A{at}(y) => y"), " ")
            )
        },
        97,
    );
    linear(
        "n constructors built of another unit's type",
        constructors,
        |n| format!("let f = [{}]", join(n, |at| format!("Big.A{at}(1)"), ", ")),
        37,
    );
    linear(
        "n fields built, matched and read, the last first",
        no_library,
        |n| {
            format!(
                "{}\nlet r = {{{}}}\nlet f = x => switch x {{ | {{{}}} => 1 }}\nlet a = [{}]",
                fields(n),
                join(n, |at| format!("f{}: 1", n - 1 - at), ", "),
                join(n, |at| format!("f{}: _", n - 1 - at), ", "),
                join(n, |at| format!("r.f{}", n - 1 - at), ", ")
            )
        },
        // 2 of them the end of the unit.
        127 + 2,
    );
    linear(
        "n fields of another unit's type built, matched and read",
        fields,
        |n| {
            format!(
                "let r = {{{}}}\nlet f = x => switch x {{ | {{{}}} => 1 }}\nlet a = [{}]",
                join(n, |at| format!("Big.f{}: 1", n - 1 - at), ", "),
                join(n, |at| format!("Big.f{}: _", n - 1 - at), ", "),
                join(n, |at| format!("r.f{}", n - 1 - at), ", ")
            )
        },
        139,
    );
    linear(
        "n types with one label, each used by its known type",
        no_library,
        |n| {
            join(
                n,
                |at| {
                    let ty = format!("type t{at} = {{x: int, y{at}: int}}");
                    let of = format!("let r{at} = {{x: 1, y{at}: 1}}");
                    format!("{ty}\n{of}\nlet a{at} = r{at}.x")
                },
                "\n",
            )
        },
        // 10 of them the end of the unit.
        110 + 10,
    );
    linear(
        "a pattern n deep",
        no_library,
        |n| {
            format!(
                "let f = x => switch x {{ | {}y{} => 1 }}",
                "Some((_, [".repeat(n),
                "]))".repeat(n)
            )
        },
        81,
    );
    linear(
        "an expression n deep",
        no_library,
        |n| format!("let f = {}1{}", "Some((1, [".repeat(n), "]))".repeat(n)),
        43,
    );
    linear(
        "n parts of an or-pattern with a variable",
        no_library,
        |n| {
            format!(
                "let f = x => switch x {{ | {} => y }}",
                join(n, |at| format!("({at}, y)"), " | ")
            )
        },
        67,
    );
    linear(
        "n variables on both sides of an or-pattern",
        no_library,
        |n| {
            let part = format!("[{}]", join(n, |at| format!("x{at}"), ", "));
            format!("let f = x => switch x {{ | {part} | {part} => 1 }}")
        },
        23,
    );
    linear(
        "n names for one pattern",
        no_library,
        |n| {
            let names = join(n, |at| format!(" as x{at})"), "");
            format!(
                "let f = x => switch x {{ | {}_{names} => 1 }}",
                "(".repeat(n)
            )
        },
        // 1 of them the end of the unit.
        8 + 1,
    );
    linear(
        "n switches one in the other",
        no_library,
        |n| {
            format!(
                "let f = x => {}1{}",
                "switch x { | _ => ".repeat(n),
                " }".repeat(n)
            )
        },
        9,
    );
}

// ---------------------------------------------------------------------------
// Polymorphic fields in polymorphic fields.
// ---------------------------------------------------------------------------

const NEST: &str = "type t<'a> = list<'b> constraint 'a = array<'b>
type r = {f: 'b. t<array<'b>>}
type q<'k> = {g: 'b. t<array<'b>>, k: 'k}
type o = {h?: 'b. t<array<'b>>}
type e = {i: 'b. 'b => 'b}
type a = {x: int, w: int}
type b = {x: int, w: int}
let mk = _ => list{}
let bad = _ => list{1}
let id = x => x
";

/// A nest of at most `depth` fields; `inside` a function whose parameter is `y`.
struct Nest {
    state: u64,
    inside: bool,
    faults: bool,
}

impl Nest {
    fn below(&mut self, n: u64) -> u64 {
        self.state ^= self.state << 13;
        self.state ^= self.state >> 7;
        self.state ^= self.state << 17;
        (self.state >> 11) % n
    }

    fn record(&mut self, depth: usize) -> String {
        let value = self.value(depth);
        match self.below(9) {
            0..=4 => format!("{{f: {value}}}"),
            5 => format!("{{g: {value}, k: {}}}", self.any(0)),
            6 => format!("{{k: {}, g: {value}}}", self.any(depth / 2)),
            7 => format!("{{h: {value}}}"),
            _ => format!("{{h: ?Some({value})}}"),
        }
    }

    /// A list, of any element when nothing is wrong.
    fn value(&mut self, depth: usize) -> String {
        let below = self.any(depth);
        match self.below(if self.faults { 14 } else { 10 }) {
            0..=4 => format!("mk({below})"),
            5 => format!("switch 1 {{ | _ => mk({below}) }}"),
            6 => format!("{{let u = {below}; mk(u)}}"),
            7 => format!("{{let u = 1; mk({below})}}"),
            8 => format!("({{f: mk({below})}}).f"),
            9 => format!("id(mk({below}))"),
            10 => format!("bad({below})"),
            11 if self.inside => "y".to_string(),
            12 => format!("switch y {{ | {{x: 1}} => mk({below}) | _ => list{{}} }}"),
            _ => below,
        }
    }

    fn any(&mut self, depth: usize) -> String {
        match self.below(if depth == 0 { 5 } else { 12 }) {
            0 => "1".to_string(),
            1 => "{x: 1, w: 2}".to_string(),
            2 if self.inside => "y".to_string(),
            2 => "\"\"".to_string(),
            3 => "switch {x: 1, w: 1} { | {x: 1} => 1 | {w: _} as z => z.w }".to_string(),
            4 => "{let v = 1; 2}".to_string(),
            5 => format!("({}, {})", self.any(depth / 2), self.record(depth - 1)),
            6 => "{i: x => x}".to_string(),
            _ => self.record(depth - 1),
        }
    }

    fn unit(seed: u64, depth: usize) -> String {
        let mut nest = Nest {
            state: seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1,
            inside: false,
            faults: seed.is_multiple_of(3),
        };
        nest.below(2);
        nest.inside = nest.below(2) == 0;
        let record = nest.record(depth);
        match nest.inside {
            true => format!("{NEST}let v = y => {record}\nlet w = v(list{{}})"),
            false => format!("{NEST}let v = {record}"),
        }
    }
}

/// As [`generated_units_agree`]: fields up to five deep, whose first attempts fail
/// each time they are made.
#[test]
fn nested_polymorphic_fields_agree() {
    let mut both = Both::new();
    let count: u64 = std::env::var("TC_NESTS").map_or(1_500, |count| count.parse().unwrap());
    let (mut accepted, mut differ) = (0, 0);
    for seed in 0..count {
        let text = Nest::unit(seed, 1 + seed as usize % 5);
        for ways in WAYS {
            if let Some(answers) = both.differ(&text, &[], ways) {
                differ += 1;
                if differ <= 5 {
                    println!("---- seed {seed} {ways:?}\n{text}\n{answers:?}");
                }
                break;
            }
        }
        accepted += u64::from(matches!(both.today(&text, &[]), Answer::Values(_)));
    }
    println!("{accepted} of {count} accepted, {differ} differ");
    assert_eq!(differ, 0);
    assert!(
        accepted * 3 > count && accepted * 10 < count * 9,
        "{accepted}"
    );
}

/// What a first attempt that is not made again would have reported is there: the
/// warnings, and what waits for the end of the unit, in the same order as when
/// each attempt is made.
#[test]
fn what_is_not_typed_again_is_reported_again() {
    let mut side = Library::new(&[]).worker();
    let (mut fewer, mut entries) = (0, 0);
    for seed in 0..1_500 {
        let text = Nest::unit(seed, 1 + seed as usize % 5);
        let (arena, structure) = parse(&text).expect("a program");
        let [again, once] = [true, false].map(|again| {
            side.worker.w.always_again = again;
            let mut answer = Ok(());
            let steps = steps::scope(|| {
                answer = side
                    .worker
                    .walk(&every_warning(&arena, &structure), &mut side.units);
            });
            let scopes = &side.worker.scopes;
            let armed: Vec<(u32, u32)> = scopes
                .armed
                .iter()
                .map(|&entry| match entry & (ARMED_OPEN | ARMED_MATCH) {
                    0 => (0, scopes.binders.loc[entry as usize]),
                    ARMED_OPEN => (1, scopes.opens[(entry & !ARMED_OPEN) as usize].loc),
                    _ => (2, 0),
                })
                .collect();
            let warnings = walk_warnings(&arena, &scopes.warnings);
            let error = side.worker.w.error.take();
            side.worker.reset();
            (steps, (answer, error, warnings, armed))
        });
        fewer += u32::from(once.0 < again.0);
        entries += once.1.3.len();
        assert_eq!(once.1, again.1, "{text}");
    }
    side.worker.w.always_again = false;
    println!("{fewer} units in fewer steps, {entries} entries");
    assert!(fewer > 150, "{fewer}");
}

/// The nests with the new checker's answer and warnings, for a run of OCaml.
#[test]
#[ignore = "writes files for a run of OCaml"]
fn write_nests_for_ocaml() {
    let directory = std::env::var("TC_UNITS").expect("TC_UNITS names a directory");
    let count: u64 = std::env::var("TC_COUNT").map_or(5_000, |count| count.parse().unwrap());
    let mut both = Both::new();
    let mut list = String::new();
    for seed in 0..count {
        let text = Nest::unit(seed, 1 + seed as usize % 7);
        let path = std::path::Path::new(&directory).join(format!("N{seed}.res"));
        std::fs::write(path, &text).unwrap();
        let (arena, structure) = parse(&text).expect("a program");
        let worker = &mut both.side.worker;
        let result = worker.walk(&every_warning(&arena, &structure), &mut both.side.units);
        let word = match result {
            Ok(()) => "accepted".to_string(),
            Err(Stop::Declined(reason)) => format!("{reason:?}"),
            Err(Stop::General) => unreachable!("no derived item"),
            Err(Stop::Error) => match worker.w.error.take() {
                Some(error) => format!("{} {}", word(error.kind), place(&arena, error.loc)),
                None => "no error".to_string(),
            },
        };
        let rows = walk_warnings(&arena, &worker.scopes.warnings);
        worker.reset();
        list += &format!("N{seed}|{word}|{rows}\n");
    }
    std::fs::write(std::path::Path::new(&directory).join("nests.txt"), list).unwrap();
}

/// A nest is typed in steps linear in what it is, times its depth: OCaml doubles
/// them a level. So too for one that must be typed again: it declines.
#[test]
fn a_nest_is_not_typed_twice_a_level() {
    let nest = |depth: usize, last: &str| {
        let open = "{f: mk(".repeat(depth);
        format!("{open}{last}{}", ")}".repeat(depth))
    };
    let steps_of = |text: &str| {
        let mut side = Library::new(&[]).worker();
        let (arena, structure) = parse(text).expect("a program");
        let mut answer = Ok(());
        let steps = steps::scope(|| {
            answer = side
                .worker
                .walk(&unit_of(&arena, &structure), &mut side.units);
        });
        (steps, answer)
    };
    for (shape, make) in [
        (
            "alone",
            Box::new(|depth| format!("{NEST}let v = {}", nest(depth, "1")))
                as Box<dyn Fn(usize) -> String>,
        ),
        (
            "wide",
            Box::new(|depth| {
                let nests = join(20, |_| nest(depth, "1"), ", ");
                format!("{NEST}let v = [{nests}]")
            }),
        ),
    ] {
        let [five, ten, fifteen] = [5, 10, 15].map(|depth| {
            let (steps, answer) = steps_of(&make(depth));
            assert_eq!(answer, Ok(()), "{shape} {depth}");
            steps
        });
        println!("{shape}: {five} steps at 5, {ten} at 10, {fifteen} at 15");
        // Each value is typed twice for each field around it.
        assert!(ten <= 5 * five && fifteen <= 3 * ten, "{shape}");
    }
    // A use of the parameter beside a nest does not make the nest typed again.
    let beside = |depth| format!("{NEST}let v = y => {{f: mk((y, {}))}}", nest(depth, "1"));
    let (steps, answer) = steps_of(&beside(15));
    println!("beside a parameter: {steps} steps at 15");
    assert_eq!(answer, Ok(()));
    assert!(steps < 20_000, "{steps}");
    // Nor one level down, where the use is counted: it is the outer attempt's.
    let below = |depth| {
        let nest = nest(depth, "1");
        format!("{NEST}let v = y => {{f: mk({{f: mk((y, {nest}))}})}}")
    };
    let (steps, answer) = steps_of(&below(15));
    println!("below a parameter: {steps} steps at 15");
    assert_eq!(answer, Ok(()));
    assert!(steps < 40_000, "{steps}");
    // What uses the parameter is typed again: five deep it is, fifteen declines.
    let outer = |depth| format!("{NEST}let v = y => {}", nest(depth, "y"));
    assert_eq!(steps_of(&outer(5)).1, Ok(()));
    let (steps, answer) = steps_of(&outer(15));
    println!("declined after {steps} steps");
    assert_eq!(answer, Err(Stop::Declined(Declined::RepeatedField)));
    assert!(steps < 100_000, "{steps}");
}

/// 1,000 records of a type without an expansion, where the memo has the expansions of
/// 1,000 other types: three lookups of the memo for each record, as for every copy of
/// a type, and none for the record itself. Wrong bodies: `never_expands` is false; the
/// path of another type is asked.
#[test]
fn a_record_without_an_expansion_does_not_read_the_memo() {
    let steps_of = |n: usize, records: usize| {
        let mut text = "type s = {x: int}\ntype p = {p: int}\nexternal z: s = \"z\"\n".to_string();
        for i in 0..n {
            text += &format!("type t{i} = s\nexternal a{i}: t{i} = \"a\"\n");
        }
        let values: String = (0..n).map(|i| format!("a{i},\n")).collect();
        let records = "{p: 1},\n".repeat(records);
        text += &format!("let f = () => ([z, {values}], [{records}])\n");
        let library = Library::new(&[]);
        steps::scope(|| {
            todays_answer_opened(&library.registry, &[], &text).expect("a program");
        })
    };
    for n in [1_000, 100] {
        let steps = steps_of(n, n + 1) - steps_of(n, 1);
        println!("{n} records after {n} expansions: {steps} steps");
        assert!(steps <= (3 * n * n + 100 * n) as u64, "{n}: {steps}");
    }
}
