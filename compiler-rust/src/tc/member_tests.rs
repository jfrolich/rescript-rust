//! Tests of constructors, records, patterns and `switch` (CHECKER_REWRITE.md
//! 10.22). (R5b-2)

use super::decl_oracle::{
    Library, NewSide, Verdict, opening, todays_answer_opened, unit_of, without_positions,
};
use super::exhaust::check::Found;
use super::graph::NONE;
use super::member_oracle::{self, Report, generate, generate_pair, report, shrink};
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

impl Answer {
    /// That of a unit whose declarations are all there: a shrunk one that has lost a
    /// type it names is another difference.
    fn is_whole(&self) -> bool {
        !matches!(
            self,
            Answer::Unparsed
                | Answer::Refused(Report {
                    kind: "declaration" | "unbound type",
                    ..
                })
        )
    }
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

/// Whether the text parses.
pub(super) fn is_program(text: &str) -> bool {
    parse(text).is_some()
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
pub(super) fn word(kind: ErrorKind) -> &'static str {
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
        ErrorKind::InlinedRecordEscape => "escape",
        ErrorKind::InlinedRecordExpected => "expected",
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
        ErrorKind::LabelMultiplyDefined | ErrorKind::DuplicateLabel => "label twice",
        ErrorKind::RepeatedRuntimeName => "as twice",
        ErrorKind::ObjectSpreadWithField => "object spread",
        ErrorKind::DictKeyMultiplyDefined => "key twice",
        ErrorKind::PolymorphicLabel => "polymorphic",
        ErrorKind::LabelNotMutable | ErrorKind::ObjectFieldNotMutable => "mutable",
        ErrorKind::LabelsMissing => "missing",
        ErrorKind::EmptyRecordLiteral => "empty",
        ErrorKind::LessGeneral => "general",
        ErrorKind::RecursivePattern | ErrorKind::RecursiveValue => "recursive",
        ErrorKind::PrivateType => "private",
        ErrorKind::RecordSyntaxOnDict | ErrorKind::FieldAccessOnDict => "dict",
        ErrorKind::UnboundType => "unbound type",
        ErrorKind::UnboundModuleType => "unbound module type",
        ErrorKind::TypeMismatch => "type mismatch",
        ErrorKind::AliasTypeMismatch => "alias",
        ErrorKind::TypeArityMismatch => "type arity",
        ErrorKind::PresentHasConjunction => "conjunction",
        ErrorKind::PresentHasNoType => "no type",
        ErrorKind::ConstructorMismatch => "tag clash",
        ErrorKind::NotAVariant => "no row",
        ErrorKind::NameOfVariable => "name of variable",
        ErrorKind::InvalidVariableName => "variable name",
        ErrorKind::CannotQuantify => "quantify",
        ErrorKind::UnboundTypeVariable => "unbound variable",
        ErrorKind::MethodMismatch => "field clash",
        ErrorKind::OpenedObject => "opened",
        ErrorKind::NotAnObject => "no object",
        ErrorKind::RepeatedParameter | ErrorKind::FixedArgument => "annotation",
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
        | ErrorKind::NotRepeated
        | ErrorKind::NotIncluded
        | ErrorKind::JsxUnboxedProps
        | ErrorKind::JsxWithoutMake
        | ErrorKind::BreakOutsideLoop
        | ErrorKind::ContinueOutsideLoop
        | ErrorKind::BreakOutOfFinally
        | ErrorKind::ContinueOutOfFinally
        | ErrorKind::NoValueClauses
        | ErrorKind::ExceptionPatternBelowToplevel
        | ErrorKind::Uninterpreted
        | ErrorKind::InvalidForLoopIndex
        | ErrorKind::InvalidStringEscape
        | ErrorKind::TaggedTemplateNonTag => "other",
        ErrorKind::RebindWrongType => "rebind",
        ErrorKind::UnboundVariableInExtension => "variable",
        ErrorKind::RepeatedExtension => "repeated",
        ErrorKind::NotSubtype => "subtype",
        ErrorKind::NotAVariantType => "no variant",
    }
}

impl Both {
    pub(super) fn new() -> Both {
        Both::of(member_oracle::whole_library())
    }

    /// The two over these units, in the order to compile them.
    pub(super) fn over(units: &[(&str, &str)]) -> Both {
        Both::of(Library::new(units))
    }

    fn of(library: Library) -> Both {
        let side = library.worker();
        Both { library, side }
    }

    pub(super) fn today(&self, text: &str, opens: &[String]) -> Answer {
        if parse(text).is_none() {
            return Answer::Unparsed;
        }
        match todays_answer_opened(&self.library.registry, opens, text) {
            Ok(signature) => Answer::Values(without_positions(&values_of(&signature))),
            Err(text) => Answer::Refused(report(&text)),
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
                    // Of a declaration, but not of an annotation in it.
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

    /// The unit `text` can be named `name`, in place of the one of that name. `false`
    /// when today's checker refuses it.
    fn add(&mut self, name: &str, text: &str, opens: &[String]) -> bool {
        let added = self.library.add(name, text, &opening(opens)).is_ok();
        self.side = self.library.worker();
        added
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
                    Found::Fragile(..) | Found::Unreachable | Found::Ambiguous(_) => return None,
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

    /// Both answers when they differ. Which types are one node counts: what a type
    /// is called goes to the others of its node (`type il = list<int>`; `let g = (y:
    /// il) => f(y)` is `il => il` or `il => list<int>` by the nodes of `f`).
    pub(super) fn differ(
        &mut self,
        text: &str,
        opens: &[String],
        ways: Ways,
    ) -> Option<(Answer, Answer)> {
        let (old, new) = (self.today(text, opens), self.new_answer(text, opens, ways));
        (old != new).then_some((old, new))
    }
}

/// What is expected of a condition, a bound, a value of a template or an `if` without
/// `else` is generic (`Predef.type_unit ()`, compiler/ml/predef.ml:119): the cases of a
/// `switch` there each have a node of their own. The signatures are those of OCaml's `.cmi`.
/// Wrong body: `Walker::predef` without the level, which gives `h()` and `a` one node.
#[test]
fn an_expected_base_type_is_copied_for_each_use() {
    let library = Library::new(&[]);
    let side = library.worker();
    let mut both = Both { library, side };
    let inner = "switch h { | Some(h) => h() | None => a }";
    for (around, ty, result) in [
        ("if b { X }", "unit", "unit"),
        ("if X { () }", "bool", "unit"),
        ("assert(X)", "bool", "unit"),
        ("while X { () }", "bool", "unit"),
        ("for _ in X to 3 { () }", "int", "unit"),
        ("for _ in 0 to X { () }", "int", "unit"),
        ("switch 1 { | _ if X => 1 | _ => 2 }", "bool", "int"),
        ("`x${X}`", "string", "string"),
        ("`x${\"\"}${X}`", "string", "string"),
    ] {
        let text = format!("let f = (h, a, b: bool) => {}", around.replace('X', inner));
        let expected = format!(
            "value f: &0((&1(option<&2((&3(unit)) => &4({ty}))>), &5({ty}), &6(bool)) => &7({result}))"
        );
        let today = both.today(&text, &[]);
        let Answer::Values(found) = &today else {
            panic!("{text}: {today:?}");
        };
        assert_eq!(found.trim(), expected, "{text}");
        assert_eq!(
            both.new_answer(&text, &[], Ways::default()),
            today,
            "{text}"
        );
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

/// Exceptions of another unit: found by a path and through an open, past a variant's
/// constructor of the name when `exn` is expected, one by each path it has. One with
/// an inline record or a stated result declines only when it is used. The verdicts are
/// OCaml's. Wrong bodies: the latest constructor of the name whatever its type, a row
/// filled when its name is resolved, and a stated result that is not looked at: OCaml
/// refuses the first use of `G`, whose `n` is an existential.
#[test]
fn exceptions_of_another_unit() {
    let library = Library::new(&[
        (
            "Two",
            "type t = {x: int}\nexception E(t)\nexception R({y: int})\nexception F = E\n\
             exception Pair(int, string)\ntype v = E(string) | N\nexception S(string)\n\
             exception G('a): exn",
        ),
        ("Again", "module T = Two"),
    ]);
    let side = library.worker();
    let mut both = Both { library, side };
    let opens = ["Two".to_string()];
    let any = "| _ => 0 }";
    for (text, accepted) in [
        (
            "type r = {a: exn}\nlet v = {a: E({x: 1})}".to_string(),
            true,
        ),
        ("type r = {a: exn}\nlet v = {a: Two.E({x: 1})}".into(), true),
        ("type r = {a: exn}\nlet v = {a: E(\"\")}".into(), false),
        ("let v = E(\"\")".into(), true),
        ("let v = E({x: 1})".into(), false),
        (
            "let v = [F({x: 1}), Again.T.F({x: 1}), Two.S(\"\"), Not_found]".into(),
            true,
        ),
        ("let v = [Pair(1, \"\"), Pair((1, \"\"))]".into(), true),
        (
            format!("let v = x => switch x {{ | F({{x}}) => x | Two.Pair(x, _) => x {any}"),
            true,
        ),
        (format!("let v = x => switch x {{ | S(1) => 1 {any}"), false),
        (
            format!("let v = x => switch x {{ | Again.T.S(_) => 1 | S(_) => 2 {any}"),
            true,
        ),
        (
            "exception E = Two.F\nlet v = [E({x: 1}), Two.F({x: 1})]".into(),
            true,
        ),
        ("exception G = Two.E".into(), false),
        ("exception E(int)\nlet v = [E(1), F({x: 1})]".into(), true),
        ("let v = Two.Nope".into(), false),
        ("let v = R({y: 1})".into(), true),
        (
            "let v = x => switch x { | R(_) => 1 | _ => 2 }".into(),
            true,
        ),
        ("type r = {a: exn}\nlet v = {a: Two.N}".into(), false),
    ] {
        let today = both.today(&text, &opens);
        assert_eq!(
            matches!(today, Answer::Values(_)),
            accepted,
            "{text}: {today:?}"
        );
        for ways in WAYS {
            assert_eq!(both.new_answer(&text, &opens, ways), today, "{text}");
        }
    }
    for (text, reason) in [
        (
            "let v = x => switch x { | G(n) => n | _ => 2 }",
            "GadtMatch",
        ),
        ("exception H = G\nlet v = 1", "GadtMatch"),
        ("exception H('a): exn\nlet v = 1", "GadtMatch"),
    ] {
        let declined = Answer::Declined(reason.to_string());
        assert_eq!(
            both.new_answer(text, &opens, Ways::default()),
            declined,
            "{text}"
        );
    }
}

/// Each case of a match has an instance of its own of what is matched
/// (compiler/ml/typecore.ml:4850), so an annotation, a constructor or a field in
/// one names nothing in the types of another. The answers are OCaml's. Wrong bodies:
/// `Walker::take_once` that does not ask for annotations, for constructors, or for
/// variables below an or-pattern.
#[test]
fn a_case_names_nothing_in_the_others() {
    let mut both = Both::new();
    let types = "type couple = (int, string)\ntype num = int\ntype text = string\n\
                 type other = string\ntype row = {n: int, s: string}\ntype il = list<int>";
    for (text, answer) in [
        (
            r#"switch (1, "b") { | (_: couple) => 7 | ('a', _) => 1 | (x, _) => x }"#,
            "int",
        ),
        (
            r#"switch (1, "b") { | (_: couple) => 7 | (x, _) => x | ('a', _) => 1 }"#,
            "int",
        ),
        (
            r#"switch (1, "b") { | (x, _) => x | (_: couple) => 7 | ('a', _) => 1 }"#,
            "char",
        ),
        (
            r#"switch (1, "b") { | (x, _) => x | ('a', _) => 1 | (_: couple) => 7 }"#,
            "char",
        ),
        (
            r#"switch (1, "b") { | ('a', _) => 1 | (_: couple) => 7 | (x, _) => x }"#,
            "int",
        ),
        (
            r#"switch (1, "b") { | ('a', _) => 1 | (x, _) => x | (_: couple) => 7 }"#,
            "char",
        ),
        (
            r#"switch list{"b"} { | (_: list<other>) => "" | list{x, ...list{(_: text)}} => x | _ => "" }"#,
            "text",
        ),
        (
            r#"switch list{"b"} { | list{x, ...list{(_: text)}} => x | (_: list<other>) => "" | _ => "" }"#,
            "text",
        ),
        (
            r#"switch ["b"] { | (_: array<other>) => "" | [x, (_: text)] => x | _ => "" }"#,
            "text",
        ),
        (
            r#"switch ("b", 1) { | ((_: other), _) => "" | ((_: text), 1) => "" | (x, _) => x }"#,
            "other",
        ),
        (
            r#"switch ("b", 1) { | ((_: other), _) => "" | (x, _) if true => x | ((y: text), _) => y }"#,
            "other",
        ),
        (
            r#"switch ((1, ""), 1) { | ((_: couple), _) => 1 | (('a', _), _) => 1 | ((x, _), _) => x }"#,
            "int",
        ),
        (
            r#"switch Some((1, "")) { | (_: option<couple>) => 1 | Some('a', _) => 1 | Some(x, _) => x | None => 2 }"#,
            "int",
        ),
        (
            r#"() => switch (1, "b") { | (_: couple) => 7 | ('a', _) => 1 | (x, _) => x }"#,
            "(&1(unit)) => &2(int)",
        ),
        (
            r#"switch {n: 1, s: ""} { | {n: 'a'} => 1 | {n: x} => x }"#,
            "int",
        ),
        (
            r#"switch {n: 1, s: ""} { | (_: row) => 1 | {n: 'a'} => 1 | {n: x} => x }"#,
            "int",
        ),
        (
            r#"switch (list{1}, list{1}) { | (_: (il, il)) => list{} | (list{_, ...(l: list<num>)}, x) => x | (_, y) => y }"#,
            "il",
        ),
        (r#"switch 1 { | (_: num) => 1 | 'a' => 1 | x => x }"#, "num"),
        (
            r#"switch 1 { | 'a' => 1 | (_: num) => 1 | x => x }"#,
            "char",
        ),
        (
            r#"(c: couple) => switch c { | ('a', _) => 1 | (x, _) => x }"#,
            "(&1(couple)) => &2(char)",
        ),
        (
            r#"switch ((1, "b"), 1) { | (((_: couple) as z), 1) | (z, 2) => {let (a, _) = z; a} | (('a', _), _) => 1 | ((x, _), _) => x }"#,
            "int",
        ),
        (
            r#"switch [Some((1, "b"))] { | [Some((_: couple) | (_, "q"))] => 7 | [Some(('a', _))] => 1 | [Some((x, _))] => x | _ => 2 }"#,
            "int",
        ),
        (
            r#"switch [Shapes.P((1, "b"))] { | [Within.P(_)] => Shapes.P((1, "b")) | [x, Over.P(_)] => x | _ => Shapes.P((1, "b")) }"#,
            "Over.pairs",
        ),
        (
            r#"switch [{Shapes.x: 1, y: ""}] { | [{Within.x: 1}] => {Shapes.x: 1, y: ""} | [x, {Over.x: 1}] => x | _ => {Shapes.x: 1, y: ""} }"#,
            "Over.r4",
        ),
        // An or-pattern that binds a variable makes two parts one.
        (
            r#"{let q: ((int, text), (int, other)) = ((1, ""), (1, "")); switch q { | (x, _) | (_, x) if false => "" | ((_, y), _) => y | _ => "" }}"#,
            "text",
        ),
        // A guard and a body come after the types of all cases are one.
        (
            r#"switch (1, "b") { | c if {let _: couple = c; false} => {let (a, _): (num, text) = c; let _ = a; 7} | (2, _) => 1 | (x, _) => x }"#,
            "int",
        ),
    ] {
        let text = format!("{types}\nlet v = {text}");
        let expected = Answer::Values(format!("value v: &0({answer})"));
        assert_eq!(both.today(&text, &[]), expected, "{text}");
        assert_eq!(
            both.new_answer(&text, &[], Ways::default()),
            expected,
            "{text}"
        );
    }
}

/// The same of open rows: a tag is refused where the cases are unified, not at the tag.
/// The places are OCaml's. Wrong body: `Walker::take_once` that does not ask for
/// variables below an or-pattern.
#[test]
fn an_or_pattern_joins_nothing_in_the_other_cases() {
    let mut both = Both::new();
    for (text, place) in [
        (
            "switch q { | (x, _) | (_, x) if false => 1 | (_, #a) => 2 | _ => 3 }",
            "2:54-60",
        ),
        (
            "switch q { | (_ as x, _) | (_, _ as x) if false => 1 | (_, #a) => 2 | _ => 3 }",
            "2:64-70",
        ),
        (
            "switch q { | ((x, _) | (_, x)) as z if false => 1 | (_, #a) => 2 | _ => 3 }",
            "2:61-67",
        ),
        (
            "switch (q, q) { | ((x, _) | (_, x), (y, _) | (_, y)) if false => 1 | ((_, #a), _) => 2 | _ => 3 }",
            "2:78-89",
        ),
        (
            "switch (q, q) { | ((x, _), _) | (_, (_, x)) if false => 1 | (_, (_, #a)) => 2 | _ => 3 }",
            "2:69-80",
        ),
        (
            "switch q { | ((_, _) | (_, _)) as z if false => 1 | (_, #a) => 2 | _ => 3 }",
            "",
        ),
        (
            "switch q { | ((#a(_) | #c) as x, _) if false => 1 | (_, #a) => 2 | _ => 3 }",
            "",
        ),
    ] {
        let text = format!("let q: ([> #a(int)], [> #b]) = (#a(1), #b)\nlet v = {text}");
        let today = both.today(&text, &[]);
        let refused = match &today {
            Answer::Refused(report) => report.place.as_str(),
            _ => "",
        };
        assert_eq!(refused, place, "{text}: {today:?}");
        assert_eq!(
            both.new_answer(&text, &[], Ways::default()),
            today,
            "{text}"
        );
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
            "type a = {x: int, y: int}
let r = {...(1: int), x: 1}",
            "2:14",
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
        // Not at the rebinding of line 3.
        (
            "type t = E(int)
exception E(int)
exception F = E
let a = E(1)",
            "41 4:9",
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
                    .is_some_and(|(old, _)| old.is_whole())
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

/// A unit that uses the values another exports, which has types with names: what is
/// one node there shows here.
#[test]
fn a_second_unit_agrees() {
    let mut both = Both::new();
    let from: u64 = std::env::var("TC_FROM").map_or(0, |seed| seed.parse().unwrap());
    let count: u64 = std::env::var("TC_COUNT").map_or(600, |count| count.parse().unwrap());
    let shown: usize = std::env::var("TC_SHOW").map_or(1, |shown| shown.parse().unwrap());
    let (mut pairs, mut accepted, mut differ) = (0, 0, 0);
    for seed in from..from + count {
        let (first, second) = generate_pair(seed);
        if !both.add("First", &first.items.text(), &first.opens()) {
            continue;
        }
        pairs += 1;
        let opens = second.opens();
        let text = second.items.text();
        accepted += u64::from(matches!(both.today(&text, &opens), Answer::Values(_)));
        if both.differ(&text, &opens, Ways::default()).is_none() {
            continue;
        }
        differ += 1;
        if differ > shown {
            continue;
        }
        let cell = std::cell::RefCell::new(&mut both);
        let small = shrink(&second, &|case| {
            cell.borrow_mut()
                .differ(&case.items.text(), &opens, Ways::default())
                .is_some_and(|(old, _)| old.is_whole())
        });
        let small = small.items.text();
        let answers = both.differ(&small, &opens, Ways::default());
        println!(
            "---- seed {seed} opened {opens:?}\n{}----\n{small}\n{answers:?}",
            first.items.text()
        );
    }
    println!("{pairs} pairs, {accepted} accepted, {differ} differ");
    assert_eq!(differ, 0);
    assert!(
        pairs * 3 > count && accepted * 4 > pairs,
        "{pairs} {accepted}"
    );
}

/// Two types are one node only where OCaml makes one: the tail of a list and the
/// list are two (compiler/ml/predef.ml:313), and so are the uses of the exception a
/// handler binds (typecore.ml:2912, 4847) and the spreads of a literal (3247, 3271), so
/// the name of the one is not that of the other. OCaml prints these types. Wrong
/// bodies: the predefined `::` with one node for its tail and its result; an `exn` for
/// handlers that is not generic; one node for all spreads.
#[test]
fn the_name_of_a_type_stays_with_its_node() {
    let mut both = Both::new();
    for (text, expected) in [
        (
            "let f = (x: il) => switch x { | list{_, ...l} => l | _ => list{} }",
            "&0((&1(il)) => &2(list<&3(int)>))",
        ),
        (
            "let f = (l: il) => list{1, ...l}",
            "&0((&1(il)) => &2(list<&3(int)>))",
        ),
        (
            "let t = x => switch x { | list{_, ...l} => l | _ => list{} }\nlet f = (y: il) => t(y)",
            "&0((&1(il)) => &2(list<&3(int)>))",
        ),
        (
            "external e: list<int> => list<int> = \"%identity\"\nlet f = (y: il) => e(y)",
            "&0((&1(il)) => &2(list<&3(int)>))",
        ),
        (
            "external e: (list<int> as 'a) => 'a = \"%identity\"\nlet f = (y: il) => e(y)",
            "&0((&1(il)) => &2(il))",
        ),
        (
            "let h = ((a, b)) => z => {let _ = [z, a]; b}
let f = (y: ex) => h((try ((Not_found, Not_found)) catch { | x => (x, x) }))(y)",
            "&0((&1(ex)) => &2(exn))",
        ),
        (
            "let h = ((a, b)) => z => {let _ = [z, a]; b}
let f = (y: ex) => h(switch 1 { | exception (x) => (x, x) | _ => (Not_found, Not_found) })(y)",
            "&0((&1(ex)) => &2(exn))",
        ),
        (
            "let f = (x: il, y) => (list{...x, ...y}, y)",
            "&0((&1(il), &2(list<&3(int)>)) => &4(tuple(&5(list<@3>), @2)))",
        ),
        (
            "let f = (x: ar, y) => ([1, ...x, ...y], y)",
            "&0((&1(ar), &2(array<&3(int)>)) => &4(tuple(&5(array<@3>), @2)))",
        ),
        (
            "let f = (x: dc, y) => (dict{...x, \"a\": 1, ...y}, y)",
            "&0((&1(dc), &2(dict<&3(int)>)) => &4(tuple(&5(dict<@3>), @2)))",
        ),
    ] {
        let text = format!(
            "type il = list<int>\ntype ar = array<int>\ntype dc = dict<int>\ntype ex = exn\n{text}"
        );
        for ways in WAYS {
            assert_eq!(both.differ(&text, &[], ways), None, "{text}");
        }
        let new = both.new_answer(&text, &[], Ways::default());
        let line = format!("value f: {expected}");
        assert!(
            matches!(&new, Answer::Values(values) if values.lines().any(|row| row == line)),
            "{text}\n{new:?}"
        );
    }
}

/// The expansion of a type is made anew where a variable comes into scope or goes
/// (compiler/ml/ctype.ml:1163), and is the same one elsewhere: a name that a use gives
/// to a part of it is seen by the uses that share it. OCaml prints these types, but for
/// the two of `Again.S.r4`, whose nodes are those of its .cmi. Wrong bodies: a value
/// that makes no new environment; a memo that is forgotten with the scope, before
/// anything is expanded in the next; patterns unified without their variables; a type
/// without an expansion that does not look at the environment; a memo forgotten when
/// the type matched is copied for the checks of a `switch`; one
/// instance for all cases without that look.
#[test]
fn the_name_of_a_part_stays_with_its_expansion() {
    let mut both = Both::new();
    for (text, expected) in [
        (
            "let a = (f: fn) => (f(1): il)
let c = (f: fn) => f(1)",
            "&0((&1(fn)) => &2(list<&3(int)>))",
        ),
        (
            "let c = (f: fn, g: fn) => ((f(1): il), g(1))",
            "&0((&1(fn), &2(fn)) => &3(tuple(&4(il), &5(il))))",
        ),
        (
            "let c = (f: fn, g: fn) => (g(1), (f(1): il))",
            "&0((&1(fn), &2(fn)) => &3(tuple(&4(list<&5(int)>), &6(il))))",
        ),
        (
            "let c = (t: tu, u: tu) => { let (x, _) = t; let _ = (x: il); let (y, _) = u; y }",
            "&0((&1(tu), &2(tu)) => &3(list<&4(int)>))",
        ),
        (
            "let c = (t: tu) => { let (x, _) = t; let _ = (x: il); let (y, _) = t; y }",
            "&0((&1(tu)) => &2(list<&3(int)>))",
        ),
        (
            "let c = (f: fn, g: fn) => (switch 1 { | a => (f(1): il) }, g(1))",
            "&0((&1(fn), &2(fn)) => &3(tuple(&4(il), &5(list<&6(int)>))))",
        ),
        (
            "let c = (f: fn, g: fn) => ((f(1): il), switch 1 { | a => g(1) })",
            "&0((&1(fn), &2(fn)) => &3(tuple(&4(il), &5(list<&6(int)>))))",
        ),
        (
            "let c = (f: fn, g: fn) => switch 1 { | a => Ok((f(1): il)) | b => Error(g(1)) }",
            "&0((&1(fn), &2(fn)) => &3(result<&4(il), &5(list<&6(int)>)>))",
        ),
        (
            "let c = (f: fn, g: fn) => ((x: int) => (f(1): il), g(1))",
            "&0((&1(fn), &2(fn)) => &3(tuple(&4((&5(int)) => &6(il)), &7(list<&8(int)>))))",
        ),
        (
            "let c = (f: fn, g: fn) => ((x: int) => (f(1): il), (y: int) => g(1))",
            "&0((&1(fn), &2(fn)) => &3(tuple(&4((&5(int)) => &6(il)), &7((&8(int)) => &9(list<&10(int)>)))))",
        ),
        (
            "let c = ((x, _): tu, (y, _): tu) => ((x: il), y)",
            "&0((&1(tu), &2(tu)) => &3(tuple(&4(il), &5(list<&6(int)>))))",
        ),
        (
            "let c = (t: tu, u: tu) => (switch t { | (x, _) => (x: il) }, switch u { | (x, _) => x })",
            "&0((&1(tu), &2(tu)) => &3(tuple(&4(il), &5(list<&6(int)>))))",
        ),
        (
            "let c = (f: fn, g: fn) => (try ((f(1): il)) catch { | e => list{} }, g(1))",
            "&0((&1(fn), &2(fn)) => &3(tuple(&4(il), &5(list<&6(int)>))))",
        ),
        (
            "let c = (f: fn, g: fn) => ((f(1): il), (try (list{}) catch { | e => g(1) }))",
            "&0((&1(fn), &2(fn)) => &3(tuple(&4(il), &5(list<&6(int)>))))",
        ),
        (
            "let c = (f: fn, g: fn) => ((f(1): il), (try (g(1)) catch { | _ => list{} }))",
            "&0((&1(fn), &2(fn)) => &3(tuple(&4(il), &5(il))))",
        ),
        (
            "let c = (f: fn, g: fn) => ((f(1): il), if true { g(1) } else { g(1) })",
            "&0((&1(fn), &2(fn)) => &3(tuple(&4(il), &5(il))))",
        ),
        (
            "let c = (f: fn, g: fn) => ((f(1): il), {exception Foo; g(1)})",
            "&0((&1(fn), &2(fn)) => &3(tuple(&4(il), &5(list<&6(int)>))))",
        ),
        (
            "let c = (f: fn, g: fn, k: il => unit) => { for i in 0 to 1 { k(f(1)) }; g(1) }",
            "&0((&1(fn), &2(fn), &3((&4(il)) => &5(unit))) => &6(list<&7(int)>))",
        ),
        (
            "let c = (f: fn, g: fn, k: il => unit) => { for _ in 0 to 1 { k(f(1)) }; g(1) }",
            "&0((&1(fn), &2(fn), &3((&4(il)) => &5(unit))) => &6(il))",
        ),
        (
            "let c = (f: fn, g: fn, k: il => unit, r) => { k(f(1)); for i in 0 to 1 { r(g(1)) }; r }",
            "&0((&1(fn), &2(fn), &3((&4(il)) => &5(unit)), &6((&7(list<&8(int)>)) => &9(unit))) => @6)",
        ),
        (
            "let c = (f: fn, g: fn, k: il => unit, r) => { k(f(1)); for _ in 0 to 1 { r(g(1)) }; r }",
            "&0((&1(fn), &2(fn), &3((&4(il)) => &5(unit)), &6((&7(il)) => &8(unit))) => @6)",
        ),
        (
            "let c = (f: fn, g: fn, k: il => unit, r) => { k(f(1)); for i of [1] { r(g(1)) }; r }",
            "&0((&1(fn), &2(fn), &3((&4(il)) => &5(unit)), &6((&7(list<&8(int)>)) => &9(unit))) => @6)",
        ),
        (
            "let c = (f: fn, g: fn, k: il => unit, r) => { k(f(1)); while true { r(g(1)) }; r }",
            "&0((&1(fn), &2(fn), &3((&4(il)) => &5(unit)), &6((&7(il)) => &8(unit))) => @6)",
        ),
        (
            "let c = (t: tu) => switch t { | (x, 1) => Ok(x) | (y, _) => Error((y: il)) }",
            "&0((&1(tu)) => &2(result<&3(list<&4(int)>), &5(il)>))",
        ),
        (
            "let c = (t: (tu, int)) => switch t { | ((x, _), 1) => Ok(x) | ((y: il, _), _) => Error(y) }",
            "&0((&1(tuple(&2(tu), &3(int)))) => &4(result<&5(il), &6(il)>))",
        ),
        (
            "let c = (t: (tu, int)) => switch t { | ((y: il, _), 1) => Error(y) | ((x, _), _) => Ok(x) }",
            "&0((&1(tuple(&2(tu), &3(int)))) => &4(result<&5(list<&6(int)>), &7(il)>))",
        ),
        (
            "let c = (t: tu, u: tu) => switch (t, u) { | ((y: il, _), _) => y | (_, (x, _)) => x }",
            "&0((&1(tu), &2(tu)) => &3(il))",
        ),
        (
            "let c = (t: tu, u: tu) => switch (t, u) { | ((y: il, _), (x, _)) => (x, y) }",
            "&0((&1(tu), &2(tu)) => &3(tuple(&4(list<&5(int)>), &6(il))))",
        ),
        (
            "let c = ({Again.S.y: \"b\", Shapes.x: 1}, (_x => {Shapes.y: \"a\", Again.S.x: 1})(1))",
            "&0(tuple(&1(Again.S.r4), @1))",
        ),
        (
            "let c = ({Again.S.y: \"b\", Shapes.x: 1}, {let z = 1; {Shapes.y: \"a\", Again.S.x: z}})",
            "&0(tuple(&1(Again.S.r4), &2(Again.S.r4)))",
        ),
        (
            "let c = (f: fn, g: fn) => ((f(1): il), {let rec h = (x: int) => h(x); g(1)})",
            "&0((&1(fn), &2(fn)) => &3(tuple(&4(il), &5(list<&6(int)>))))",
        ),
        (
            "let c = (g, k: ff<int> => unit, m: (int => il) => unit, l: list<int>) => (k(g), m(g), switch l { | list{} => 1 | _ => 2 }, g(1))",
            "&0((&1(ff<&2(int)>), &3((&4(ff<&5(int)>)) => &6(unit)), &7((&8((&9(int)) => &10(il))) => &11(unit)), &12(list<&13(int)>)) => &14(tuple(&15(unit), &16(unit), &17(int), &18(il))))",
        ),
        (
            "let c = (g, k: ff<int> => unit, m: (int => il) => unit, l: list<int>) => (k(g), m(g), switch l { | list{} => 1 | z => 2 }, g(1))",
            "&0((&1(ff<&2(int)>), &3((&4(ff<&5(int)>)) => &6(unit)), &7((&8((&9(int)) => &10(il))) => &11(unit)), &12(list<&13(int)>)) => &14(tuple(&15(unit), &16(unit), &17(int), &18(list<&19(int)>))))",
        ),
        (
            "let c = (g, k: ff<int> => unit, m: (int => il) => unit, l: (list<int>, int)) => (k(g), m(g), switch l { | (list{}, _) => 1 | z => 2 }, g(1))",
            "&0((&1(ff<&2(int)>), &3((&4(ff<&5(int)>)) => &6(unit)), &7((&8((&9(int)) => &10(il))) => &11(unit)), &12(tuple(&13(list<&14(int)>), &15(int)))) => &16(tuple(&17(unit), &18(unit), &19(int), &20(list<&21(int)>))))",
        ),
        (
            "let c = (g, k: ff<int> => unit, m: (int => il) => unit, l: [#a(list<int>) | #b]) => (k(g), m(g), switch l { | #b => 1 | z => 2 }, g(1))",
            "&0((&1(ff<&2(int)>), &3((&4(ff<&5(int)>)) => &6(unit)), &7((&8((&9(int)) => &10(il))) => &11(unit)), &12(variant[#a(&13(list<&14(int)>)) | #b] more=&15(nil) closed=true fixed=false)) => &16(tuple(&17(unit), &18(unit), &19(int), &20(list<&21(int)>))))",
        ),
        (
            "type al<'a> = list<'a>\nlet c = (g, k: ff<int> => unit, m: (int => il) => unit) => (k(g), m(g), switch (list{}: al<_>) { | list{} => 1 | z => 2 }, g(1))",
            "&0((&1(ff<&2(int)>), &3((&4(ff<&5(int)>)) => &6(unit)), &7((&8((&9(int)) => &10(il))) => &11(unit))) => &12(tuple(&13(unit), &14(unit), &15(int), &16(list<&17(int)>))))",
        ),
        (
            "type al<'a> = list<'a>\nlet c = (g, k: ff<int> => unit, m: (int => il) => unit) => (k(g), m(g), switch (list{}: al<int>) { | list{} => 1 | z => 2 }, g(1))",
            "&0((&1(ff<&2(int)>), &3((&4(ff<&5(int)>)) => &6(unit)), &7((&8((&9(int)) => &10(il))) => &11(unit))) => &12(tuple(&13(unit), &14(unit), &15(int), &16(list<&17(int)>))))",
        ),
        (
            "let c = (g, k: ff<int> => unit, m: (int => il) => unit, l: (int, string)) => (k(g), m(g), switch l { | (1, _) => 1 | z => 2 }, g(1))",
            "&0((&1(ff<&2(int)>), &3((&4(ff<&5(int)>)) => &6(unit)), &7((&8((&9(int)) => &10(il))) => &11(unit)), &12(tuple(&13(int), &14(string)))) => &15(tuple(&16(unit), &17(unit), &18(int), &19(il))))",
        ),
        (
            "let c = (g, k: ff<int> => unit, m: (int => il) => unit, l: [#a | #b]) => (k(g), m(g), switch l { | #a => 1 | z => 2 }, g(1))",
            "&0((&1(ff<&2(int)>), &3((&4(ff<&5(int)>)) => &6(unit)), &7((&8((&9(int)) => &10(il))) => &11(unit)), &12(variant[#a | #b] more=&13(nil) closed=true fixed=false)) => &14(tuple(&15(unit), &16(unit), &17(int), &18(il))))",
        ),
        (
            "let c = (l: list<int>, m: list<int>) => ({Again.S.y: \"b\", Shapes.x: 1}, (_x => ([l, m], {Shapes.y: \"a\", Again.S.x: 1}))(1))",
            "&0((&1(list<&2(int)>), &3(list<&4(int)>)) => &5(tuple(&6(Again.S.r4), &7(tuple(&8(array<&9(list<&10(int)>)>), &11(Again.S.r4))))))",
        ),
        (
            "let c = (f: fn, l) => (switch l { | list{} => (f(1): il) | _ => f(1) }, f(1))",
            "&0((&1(fn), &2(list<'0>)) => &3(tuple(&4(il), @4)))",
        ),
        (
            "let c = (g, k: ff<int> => unit, l) => (k(g), (g(1): il), switch l { | list{1} => 1 | list{} => 3 | z => 2 }, g(1))",
            "&0((&1(ff<&2(int)>), &3((&4(ff<&5(int)>)) => &6(unit)), &7(list<&8(int)>)) => &9(tuple(&10(unit), &11(il), &12(int), &13(il))))",
        ),
        (
            "let c = (g, k: ff<int> => unit, l) => (k(g), (g(1): il), switch l { | list{} => 1 | z => 2 }, g(1))",
            "&0((&1(ff<&2(int)>), &3((&4(ff<&5(int)>)) => &6(unit)), &7(list<'0>)) => &8(tuple(&9(unit), &10(il), &11(int), &12(il))))",
        ),
        (
            "let c = (t, k: tp<int> => unit, l) => (k(t), (switch t { | (x, _) => x }: il), 0, switch t { | (x, _) => x })",
            "&0((&1(tp<&2(int)>), &3((&4(tp<&5(int)>)) => &6(unit)), '0) => &7(tuple(&8(unit), &9(il), &10(int), &11(list<&12(int)>))))",
        ),
    ] {
        let types = "type il = list<int>\ntype fn = int => list<int>\ntype tu = (list<int>, int)\ntype ff<'a> = 'a => list<int>\ntype tp<'a> = (list<int>, 'a)";
        let text = format!("{types}\n{text}");
        for ways in WAYS {
            assert_eq!(both.differ(&text, &[], ways), None, "{text}");
        }
        let new = both.new_answer(&text, &[], Ways::default());
        let line = format!("value c: {expected}");
        assert!(
            matches!(&new, Answer::Values(values) if values.lines().any(|row| row == line)),
            "{text}\n{new:?}"
        );
    }
}

/// A record that spreads another has the name of the other's type, unless a field
/// that is not written connects the two (compiler/ml/typecore.ml:3123-3161).
/// `Again.S.r4` is `Shapes.r4`. Wrong bodies: a type that is not generic, which takes
/// the name of a field's; only the first label looked at.
#[test]
fn a_spread_record_has_the_name_of_its_source() {
    let mut both = Both::new();
    for (text, name) in [
        ("{...r, Again.S.x: 1, Again.S.y: \"\"}", "Shapes.r4"),
        ("{...r, Again.S.x: 1}", "Again.S.r4"),
        ("{...r, Again.S.y: \"\"}", "Again.S.r4"),
        ("{...r, Shapes.x: 1}", "Shapes.r4"),
        (
            "{...{Shapes.x: 1, y: r.y}, Again.S.x: 1, Again.S.y: \"\"}",
            "Shapes.r4",
        ),
    ] {
        let text = format!("let f = (r: Shapes.r4) => {text}\n");
        for ways in WAYS {
            assert_eq!(both.differ(&text, &[], ways), None, "{text}");
        }
        let new = both.new_answer(&text, &[], Ways::default());
        let expected = format!("=> &2({name}))");
        assert!(
            matches!(&new, Answer::Values(values) if values.contains(&expected)),
            "{text}{new:?}"
        );
    }
}

/// Two uses of a value of another unit whose type was found after its binding are two
/// types, with the nodes OCaml's interfaces have. Wrong body: a saved node that keeps the
/// level it had, which is the same node at every use.
#[test]
fn uses_of_a_value_of_another_unit_share_no_node() {
    let mut both = Both::new();
    let cells = "type opt<'a> = Nil | One('a)\ntype cell<'a> = {mutable at: opt<'a>}\n\
        let other = {at: Nil}\nlet far = x => (x, other)\n\
        let fetch = x => {let _ = x; other}\nlet gave = other.at = One(true)\n";
    assert!(both.add("First", cells, &[]));
    for (text, ocaml) in [
        (
            "let x = (First.other, First.other)",
            "&0(tuple(&1(First.cell<&2(bool)>), &3(First.cell<&4(bool)>)))",
        ),
        (
            "let x = () => (First.other, First.fetch(1))",
            "&0((&1(unit)) => &2(tuple(&3(First.cell<&4(bool)>), &5(First.cell<&6(bool)>))))",
        ),
        (
            "let x = _ => First.far(First.fetch)",
            "&0(('0) => &1(tuple(&2(('1) => &3(First.cell<&4(bool)>)), &5(First.cell<&6(bool)>))))",
        ),
        (
            "let x = () => (First.far(1), First.far(2))",
            "&0((&1(unit)) => &2(tuple(&3(tuple(&4(int), &5(First.cell<&6(bool)>))), \
             &7(tuple(&8(int), &9(First.cell<&10(bool)>))))))",
        ),
    ] {
        let ocaml = Answer::Values(format!("value x: {ocaml}"));
        assert_eq!(both.today(text, &[]), ocaml, "{text}");
        assert_eq!(both.new_answer(text, &[], Ways::default()), ocaml, "{text}");
    }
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

/// `text`, which has these values, with a clash at its end that prints the type of
/// every one.
fn probe(text: &str, answer: &Answer) -> Option<String> {
    let Answer::Values(values) = answer else {
        return None;
    };
    let names: Vec<&str> = values
        .lines()
        .filter_map(|line| line.strip_prefix("value ")?.split(':').next())
        .collect();
    // Two items: a tuple that is written where an `int` is expected has the type
    // `('a, 'b)` in the report.
    (!names.is_empty()).then(|| {
        let names = names.join(", ");
        format!("{text}\nlet probe = ({names})\nlet probed: int = probe\n")
    })
}

/// Leave the generated units, the library and what the two checkers say in the
/// directory `TC_UNITS`, for a run of OCaml over them. `P*` is an accepted unit
/// with a clash at its end that prints the type of every value. `S*` and `T*` are the
/// same over a unit `F*`.
#[test]
#[ignore = "writes files for a run of OCaml"]
fn write_units_for_ocaml() {
    let directory = std::env::var("TC_UNITS").expect("TC_UNITS names a directory");
    let from: u64 = std::env::var("TC_FROM").map_or(0, |seed| seed.parse().unwrap());
    let count: u64 = std::env::var("TC_COUNT").map_or(20_000, |count| count.parse().unwrap());
    let directory = std::path::Path::new(&directory);
    let write = |name: String, text: &str| std::fs::write(directory.join(name), text).unwrap();
    let mut both = Both::new();
    let word = |opens: &[String]| match opens {
        [] => "-".to_string(),
        opens => opens.join(","),
    };
    for (name, text) in member_oracle::units() {
        write(format!("{name}.res"), &text);
    }
    let mut pairs = String::new();
    for seed in from..from + count / 4 {
        let (first, second) = generate_pair(seed);
        let text = first.items.text();
        if !both.add("First", &text, &first.opens()) {
            continue;
        }
        write(format!("F{seed}.res"), &text);
        let (opens, text) = (second.opens(), second.items.text());
        let new = both.new_answer(&text, &opens, Ways::default());
        let same = both.today(&text, &opens) == new;
        let mut texts = vec![(format!("S{seed}"), text)];
        texts.extend(probe(&texts[0].1, &new).map(|probe| (format!("T{seed}"), probe)));
        for (name, text) in texts {
            let own = |text: &str| text.replace("First.", &format!("F{seed}."));
            write(format!("{name}.res"), &own(&text));
            let said = todays_answer_opened(&both.library.registry, &opens, &text);
            let said = said.map_or_else(|text| own(&text), |_| String::new());
            write(format!("{name}.today"), &said);
            pairs += &format!(
                "{name} {} {} F{seed} {}\n",
                word(&opens),
                u8::from(same),
                word(&first.opens())
            );
        }
    }
    write("pairs.txt".to_string(), &pairs);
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
        if let Some(probe) = probe(&texts[0].1, &new) {
            let Answer::Values(values) = &new else {
                unreachable!("a probe is of values");
            };
            write(format!("P{seed}.new"), values);
            write(format!("P{seed}.res"), &probe);
            texts.push((format!("P{seed}"), probe));
        }
        for (name, text) in texts {
            let said = todays_answer_opened(&both.library.registry, &opens, &text);
            write(
                format!("{name}.today"),
                &said.map_or_else(|text| text, |_| String::new()),
            );
            let opened = word(&opens);
            let same = u8::from(same);
            list += &format!("{name} {opened} {same} {place}\n");
        }
    }
    write("list.txt".to_string(), &list);
}

/// The interfaces OCaml published for the units [`write_units_for_ocaml`] left in the
/// directory `TC_UNITS`, against what each checker says of the unit's values, to the
/// node: which types of a value are one node can be seen by a unit that uses it.
#[test]
#[ignore = "reads files of a run of OCaml"]
fn interfaces_of_ocaml_agree() {
    let directory = std::env::var("TC_UNITS").expect("TC_UNITS names a directory");
    let shown: usize = std::env::var("TC_SHOW").map_or(3, |shown| shown.parse().unwrap());
    let directory = std::path::Path::new(&directory);
    let read = |name: String| std::fs::read_to_string(directory.join(name)).unwrap();
    let opens = |word: &str| match word {
        "-" => vec![],
        opens => opens.split(',').map(String::from).collect(),
    };
    let mut both = Both::new();
    let (mut same, mut today, mut new) = (0, 0, 0);
    for line in (read("list.txt".into()) + &read("pairs.txt".into())).lines() {
        let words: Vec<&str> = line.split(' ').collect();
        let (name, opened) = (words[0], opens(words[1]));
        let file = directory.join(format!("{name}.cmi"));
        if !name.starts_with(['U', 'S']) || !file.exists() {
            continue;
        }
        let mut text = read(format!("{name}.res"));
        let first = words.get(3).map(|first| format!("{first}."));
        if let Some(first) = &first {
            text = text.replace(first, "First.");
            both.add("First", &read(format!("{first}res")), &opens(words[4]));
        }
        let ctx = TypeContext::new(Arc::new(IdGenerator::new()));
        let cmi = read_cmi(file.to_str().unwrap()).expect("an interface");
        let cmi = SigReadContext::new(&ctx).read_signature(&cmi.cmi_sign);
        let cmi = canonical_signature(&ctx, name, &cmi, None, None);
        let mut ocaml = without_positions(&values_of(&cmi));
        if let Some(first) = &first {
            ocaml = ocaml.replace(first, "First.");
        }
        let ocaml = Answer::Values(ocaml);
        let answers = [
            both.today(&text, &opened),
            both.new_answer(&text, &opened, Ways::default()),
        ];
        let agree = answers.each_ref().map(|answer| *answer == ocaml);
        same += u32::from(agree == [true, true]);
        today += u32::from(!agree[0]);
        new += u32::from(!agree[1]);
        if !agree[1] && new as usize <= shown {
            println!(
                "---- {name} {opened:?}\n{text}ocaml {ocaml:?}\ntoday {:?}\nnew   {:?}",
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
pub(super) fn linear(
    shape: &str,
    big: fn(usize) -> String,
    make: fn(usize) -> String,
    per_element: u64,
) {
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
        102 + 4,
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
        // 1 of them its name, the first time a worker asks it.
        99 + 1,
    );
    linear(
        "n uses of one path in a type of another unit",
        |n| {
            format!(
                "module M = {{module N = {{type t = int}}}}\nlet v: ({}) = ({})",
                "M.N.t, ".repeat(n),
                "1, ".repeat(n)
            )
        },
        |_| "let a = Big.v".to_string(),
        5,
    );
    linear(
        "n constructors built of another unit's type",
        constructors,
        |n| format!("let f = [{}]", join(n, |at| format!("Big.A{at}(1)"), ", ")),
        37 + 1,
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
        139 + 1,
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
        12,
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
