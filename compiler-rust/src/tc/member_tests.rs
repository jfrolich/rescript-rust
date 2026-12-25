//! Tests of constructors, records, patterns and `switch` (CHECKER_REWRITE.md
//! 10.22). (R5b-2)

use super::decl_oracle::{
    Library, NewSide, Verdict, todays_answer_opened, unit_of, without_positions,
};
use super::member_oracle::{AGAIN, Case, PROMISES, Report, generate, library, report, shrink};
use super::steps;
use super::unit::{Opens, Unit};
use super::walk::ErrorKind;
use super::walk_oracle::{WAYS, Ways, new_values_of, values_of};
use crate::parse_arena::{LocIdx, ParseArena};
use crate::parser::ast::StructureItem;
use crate::parser::module;
use crate::parser::state::Parser;

/// What a checker says of a unit: the types of its values, or its first error;
/// for the new checker `Err(None)` is a refusal that is not of the walk.
#[derive(Clone, Debug, PartialEq)]
enum Answer {
    Values(String),
    Refused(Report),
    Declined(String),
    /// The text is no program: only a shrunk one can be.
    Unparsed,
}

/// The two checkers over the library.
struct Both {
    library: Library,
    side: NewSide,
}

fn parse(text: &str) -> Option<(ParseArena, Vec<StructureItem>)> {
    let mut parser = Parser::new("Case.res", text);
    let structure = module::parse_structure(&mut parser);
    (!parser.has_errors()).then(|| (parser.into_arena(), structure))
}

/// A location as a report writes it.
fn place(arena: &ParseArena, loc: u32) -> String {
    let (start, end) = (arena.loc_start(LocIdx(loc)), arena.loc_end(LocIdx(loc)));
    let from = start.cnum - start.bol + 1;
    let to = end.cnum - end.bol;
    match (start.line == end.line, from >= to) {
        (true, true) => format!("{}:{from}", start.line),
        (true, false) => format!("{}:{from}-{to}", start.line),
        (false, _) => format!("{}:{from}-{}:{to}", start.line, end.line),
    }
}

/// The word of `member_oracle::KINDS` for an error.
fn word(kind: ErrorKind) -> &'static str {
    match kind {
        ErrorKind::UnboundValue
        | ErrorKind::UnboundModule
        | ErrorKind::UnboundConstructor
        | ErrorKind::UnboundLabel => "unbound",
        ErrorKind::LiteralOverflow | ErrorKind::UnknownLiteral => "literal",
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
        ErrorKind::LabelMultiplyDefined => "label twice",
        ErrorKind::DictKeyMultiplyDefined => "key twice",
        ErrorKind::PolymorphicLabel => "polymorphic",
        ErrorKind::LabelNotMutable => "mutable",
        ErrorKind::LabelsMissing => "missing",
        ErrorKind::EmptyRecordLiteral => "empty",
        ErrorKind::LessGeneral => "general",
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
        ErrorKind::NonGeneralizable => "weak",
        ErrorKind::AbstractWrongLabel
        | ErrorKind::ApplyNonFunction
        | ErrorKind::ApplyWrongLabel
        | ErrorKind::UncurriedArityMismatch
        | ErrorKind::JsNameClash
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
        ErrorKind::RepeatedExtension => "repeated",
    }
}

impl Both {
    fn new() -> Both {
        let library = Library::new(&[
            ("Primitive_promise", PROMISES),
            ("Shapes", &library()),
            ("Again", AGAIN),
        ]);
        let side = library.worker();
        Both { library, side }
    }

    fn today(&self, text: &str, opens: &[String]) -> Answer {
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

    fn new_answer(&mut self, text: &str, opens: &[String], ways: Ways) -> Answer {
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

    /// Both answers when they differ.
    fn differ(&mut self, text: &str, opens: &[String], ways: Ways) -> Option<(Answer, Answer)> {
        let (old, new) = (self.today(text, opens), self.new_answer(text, opens, ways));
        (old != new).then_some((old, new))
    }
}

fn opens(case: &Case) -> Vec<String> {
    match case.opened {
        true => vec!["Shapes".to_string()],
        false => vec![],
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
/// an inline record declines only when it is used. The verdicts are OCaml's. Wrong
/// bodies: the latest constructor of the name whatever its type, and a row filled
/// when its name is resolved.
#[test]
fn exceptions_of_another_unit() {
    let library = Library::new(&[
        (
            "Two",
            "type t = {x: int}\nexception E(t)\nexception R({y: int})\nexception F = E\n\
             exception Pair(int, string)\ntype v = E(string) | N\nexception S(string)",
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
    for text in [
        "let v = R({y: 1})",
        "let v = x => switch x { | R(_) => 1 | _ => 2 }",
    ] {
        let declined = Answer::Declined("InlineRecord".to_string());
        assert_eq!(
            both.new_answer(text, &opens, Ways::default()),
            declined,
            "{text}"
        );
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

/// Every seed alike by today's checker and by the new one: the verdict, the
/// types of the values, and the kind and the place of the first error.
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
        let opens = opens(&case);
        let text = case.items.text();
        for ways in WAYS {
            if both.differ(&text, &opens, ways).is_none() {
                continue;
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
    write("Shapes.res".to_string(), &library());
    write("Again.res".to_string(), AGAIN);
    let mut list = String::new();
    for seed in from..from + count {
        let case = generate(seed);
        let (opens, text) = (opens(&case), case.items.text());
        let new = both.new_answer(&text, &opens, Ways::default());
        let same = both.today(&text, &opens) == new;
        write(format!("U{seed}.res"), &text);
        let mut texts = vec![(format!("U{seed}"), text)];
        if let Answer::Values(values) = &new {
            let names: Vec<&str> = values
                .lines()
                .filter_map(|line| line.strip_prefix("value ")?.split(':').next())
                .collect();
            if !names.is_empty() {
                let probe = format!("{}\nlet probe: int = ({})\n", texts[0].1, names.join(", "));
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
            list += &format!("{name} {} {}\n", u8::from(case.opened), u8::from(same));
        }
    }
    write("list.txt".to_string(), &list);
}

// ---------------------------------------------------------------------------
// Cost.
// ---------------------------------------------------------------------------

fn join(n: usize, element: impl Fn(usize) -> String, between: &str) -> String {
    (0..n).map(element).collect::<Vec<_>>().join(between)
}

/// The steps of a unit of `n` elements over the unit `Big` at 1,000 and 10,000,
/// and that it is accepted: linear, counted, and at most `per_element` an
/// element. It runs on a stack of 2 MB.
fn linear(shape: &str, big: fn(usize) -> String, make: fn(usize) -> String, per_element: u64) {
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
                    side.worker.w.assume_total = true;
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
        54,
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
        50,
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
        113,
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
        125,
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
        110,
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
        33,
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
        15,
    );
    linear(
        "n variables on both sides of an or-pattern",
        no_library,
        |n| {
            let part = format!("[{}]", join(n, |at| format!("x{at}"), ", "));
            format!("let f = x => switch x {{ | {part} | {part} => 1 }}")
        },
        7,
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
        8,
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
