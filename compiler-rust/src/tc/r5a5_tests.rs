//! Tests of slice R5a-5 (CHECKER_REWRITE 10.15): variants. The judge of
//! generated units is today's checker (`decl_oracle`); the fixed programs
//! and warning 30 carry the answers of the released OCaml-built compiler,
//! each file alone.

use super::Declined;
use super::decl::{
    MEMBER_RESULT, PREDEFINED,
    PredefinedArg::{self, Existential, Itself, Param},
    VARIANT,
};
use super::decl_oracle::*;
use super::expand::DATATYPE;
use super::graph::{CONSTR, VAR};
use super::r5a3_tests::{linear, run};
use super::r5a4_tests::{
    Ocaml::{self, Accepts, Refuses},
    answers, list, reports_are_ocamls, uses_are_linear,
};
use crate::types::TypeDesc;
use crate::types::decl::{ConstructorArguments, TypeKind};

// ---------------------------------------------------------------------------
// Generated units.
// ---------------------------------------------------------------------------

/// Units of abbreviations, records and variants (labelled arrows, a
/// constructor twice in a variant and across a group). What declines is an
/// alias of a variable of a field's binder and nothing else.
#[test]
fn generated_variants_agree_with_todays_checker() {
    let tally = run(0..800, &generate_variants, Refusals::OfAnySlice);
    println!("variants: {tally:?} judged {}", tally.judged());
    // The seeds are fixed, as in `r5a4_tests`.
    assert_eq!(
        tally,
        Tally {
            accepted: 422,
            refused: 358,
            refused_later: 0,
            shared: 0,
            spelled: 0,
            declined: 20,
            mutual: 23,
            mutual_accepted: 6,
        }
    );
    let mut side = NewSide::new();
    for seed in 0..800 {
        let text = source(&generate_variants(seed));
        if let Verdict::Declined(reason) = side.judge(&text) {
            assert_eq!(reason, Declined::PolyType, "{text}");
        }
    }
}

/// An abbreviation and a variant that name each other.
#[test]
fn an_abbreviation_and_a_variant_that_name_each_other() {
    let tally = run(0..500, &generate_mutual_variants, Refusals::OfAnySlice);
    println!("mutual variants: {tally:?} judged {}", tally.judged());
    assert_eq!(tally.mutual, tally.judged());
    // The seeds are fixed, as in `r5a4_tests`.
    assert_eq!(
        tally,
        Tally {
            accepted: 160,
            refused: 329,
            refused_later: 0,
            shared: 0,
            spelled: 0,
            declined: 11,
            mutual: 489,
            mutual_accepted: 160,
        }
    );
}

/// Of the first 1,200 units of `generate_variants`, how many have a
/// constructor twice in one variant (and are refused), and how many are
/// accepted with a constructor of two variants of a group.
#[test]
fn the_generator_draws_constructors_met_twice() {
    let mut counts = [0; 2];
    let mut side = NewSide::new();
    for seed in 0..1200 {
        let group = generate_variants(seed);
        let inside = group.0.iter().any(|decl| match &decl.body {
            Body::Variant(constructors) => constructors.iter().enumerate().any(|(at, row)| {
                row.name.is_some()
                    && constructors[..at]
                        .iter()
                        .any(|other| other.name == row.name)
            }),
            _ => false,
        });
        let text = source(&group);
        let warned = side.check(&text).is_ok()
            && side
                .decls
                .warnings
                .iter()
                .any(|row| row.second & super::decl::LABEL_WARNING == 0);
        side.reset();
        if inside {
            assert_ne!(
                std::mem::discriminant(&side.judge(&text)),
                std::mem::discriminant(&Verdict::Accepted(String::new())),
                "{text}"
            );
        }
        counts[0] += u32::from(inside);
        counts[1] += u32::from(warned);
    }
    println!("a constructor twice in a variant, across a group: {counts:?}");
    assert!(counts.iter().all(|&count| count >= 10), "{counts:?}");
}

// ---------------------------------------------------------------------------
// Fixed programs with OCaml's answers.
// ---------------------------------------------------------------------------

const PROGRAMS: &[(&str, Ocaml)] = &[
    ("type t = A", Accepts(&[" | variant; A"])),
    (
        "type t = A | B(int) | C(int, string)",
        Accepts(&[" | variant; A; B(&0(int)); C(&1(int), &2(string))"]),
    ),
    (
        "type t = A(int) | B | C(string) | D",
        Accepts(&[" | variant; A(&0(int)); B; C(&1(string)); D"]),
    ),
    ("type t = A | A", Refuses),
    ("type t = A | B(missing) | A(int)", Refuses),
    ("type t = A(missing)", Refuses),
    (
        "type rec a = B(int) and b = B | C and c = C(b, a)",
        Accepts(&[
            " | variant; B(&0(int))",
            " | variant; B; C",
            " | variant; C(&0(b), &1(a))",
        ]),
    ),
    (
        "type t = A((int, string))",
        Accepts(&[" | variant; A(&0(tuple(&1(int), &2(string))))"]),
    ),
    ("type t = A(unit)", Accepts(&[" | variant; A(&0(unit))"])),
    ("type t = A(_)", Refuses),
    ("type t = A('q)", Refuses),
    (
        "type t<'a, 'b> = A('b) | B('a, ('a, 'b)) | C",
        Accepts(&["'0:a, '1:b | variant; A('1:b); B('0:a, &0(tuple('0:a, '1:b))); C"]),
    ),
    ("type t<'a, 'a> = A('a)", Refuses),
    (
        "type t = A(int, string as 'x, 'x)",
        Accepts(&[" | variant; A(&0(int), &1(string), @1)"]),
    ),
    (
        "type t = A(int as 'x) | B('x)",
        Accepts(&[" | variant; A(&0(int)); B(@0)"]),
    ),
    ("type t = A('x) | B(int as 'x)", Refuses),
    ("type t = A(int as 'x) | B(string as 'x)", Refuses),
    (
        "type t<'a> = A(int as 'a) | B('a)",
        Accepts(&["&0(int) | variant; A(@0); B(@0)"]),
    ),
    (
        "type t<'a, 'b> = A('a as 'b) | B('a, 'b)",
        Accepts(&["'0:a, '0:a | variant; A('0:a); B('0:a, '0:a)"]),
    ),
    (
        "type t = A((~a: int, ~b: string=?, int) => int)",
        Accepts(&[
            " | variant; A(&0((~a:&1(int), ?b:&2(option<&3(string)>), &4(int)) => &5(int)))",
        ]),
    ),
    (
        "type rec list2<'a> = Nil | Cons('a, list2<'a>)",
        Accepts(&["'0:a | variant; Nil; Cons('0:a, &0(list2<'0:a>))"]),
    ),
    ("type t = A(t)", Refuses),
    ("type rec t<'a> = A(t)", Refuses),
    (
        "type rec t<'a> = A | B(t<array<'a>>)",
        Accepts(&["'0:a | variant; A; B(&0(t<&1(array<'0:a>)>))"]),
    ),
    (
        "type rec a = array<v> and v = A(a) | B",
        Accepts(&[" | &0(array<&1(v)>)", " | variant; A(&0(a)); B"]),
    ),
    (
        "type rec a<'p> = (v<'p>, int) and v<'q> = A(a<'q>, 'q) | B | C('q)",
        Accepts(&[
            "'0:p | &0(tuple(&1(v<'0:p>), &2(int)))",
            "'0:q | variant; A(&0(a<'0:q>), '0:q); B; C('0:q)",
        ]),
    ),
    (
        "type rec a = v and v = A(a)",
        Accepts(&[" | &0(v)", " | variant; A(&0(a))"]),
    ),
    (
        "type rec v = A((int as 'x, b as 'x)) and b = int",
        Accepts(&[" | variant; A(&0(tuple(&1(b), &2(b))))", " | &0(int)"]),
    ),
    (
        "type rec v = A((int as 'x, b as 'x)) and b = string",
        Refuses,
    ),
    (
        "type rec v<'p> = A(list<'p> as 'x, b<'p> as 'x) and b<'q> = list<'q>",
        Accepts(&[
            "'0:q | variant; A(&0(b<'0:q>), &1(b<'0:q>))",
            "'0:q | &0(list<'0:q>)",
        ]),
    ),
    (
        "type rec b<'q> = array<'q> and v<'p> = A(b<int> as 'x) | B(array<int> as 'x)",
        Accepts(&[
            "&0(int) | &1(array<@0>)",
            "'0:p | variant; A(&0(b<&1(int)>)); B(&2(b<&3(int)>))",
        ]),
    ),
    (
        "type rec v<'q> = A('q) and a = (v<int> as 'x, int as 'x)",
        Refuses,
    ),
    (
        "type rec v = A(r) | N and r = {x: v, mutable y: option<v>}",
        Accepts(&[
            " | variant; A(&0(r)); N",
            " | record; x: &0(v); mutable y: &1(option<&2(v)>)",
        ]),
    ),
    (
        "type a = A | B and b = {b: int} and c = array<int>",
        Accepts(&[
            " | variant; A; B",
            " | record; b: &0(int)",
            " | &0(array<&1(int)>)",
        ]),
    ),
    (
        "type v<'a> = A('a) | B\ntype u<'b> = v<list<'b>>\ntype w = W(u<int>)",
        Accepts(&[
            "'0:a | variant; A('0:a); B",
            "'0:b | &0(v<&1(list<'0:b>)>)",
            " | variant; W(&0(u<&1(int)>))",
        ]),
    ),
    (
        "type t = None | Some(int)",
        Accepts(&[" | variant; None; Some(&0(int))"]),
    ),
    (
        "type t = Ok(int) | Error(string)",
        Accepts(&[" | variant; Ok(&0(int)); Error(&1(string))"]),
    ),
    (
        "type t = A | B\ntype u = B | A(t)",
        Accepts(&[" | variant; A; B", " | variant; B; A(&0(t))"]),
    ),
    ("type rec a = array<a> and v = A(a)", Refuses),
    (
        "type rec b<'q> = array<'q> and v<'p> = A(b<int> as 'x, array<int> as 'x) | B(b<string>)",
        Refuses,
    ),
    (
        "type rec v = A(v => int)",
        Accepts(&[" | variant; A(&0((&1(v)) => &2(int)))"]),
    ),
];

#[test]
fn fixed_programs_have_ocamls_answers() {
    answers(PROGRAMS);
}

/// What declines, each with its own reason (CHECKER_REWRITE 10.5), in a
/// variant that is otherwise fine and in the second declaration of a group.
#[test]
fn what_is_not_built_declines_under_its_name() {
    use Declined::*;
    let mut side = NewSide::new();
    for (body, reason) in [
        ("A | B: t", GadtConstructor),
        ("A | B(int): t", GadtConstructor),
        ("A | @as(\"b\") B", VariantRuntime),
        ("A | @as(1) B(int)", VariantRuntime),
        ("A | @tag(\"b\") B(int)", VariantRuntime),
        ("A | @as([1]) B", VariantRuntime),
        ("A | @unboxed B(int)", Unboxed),
        ("A | @foo @unboxed B(int)", Unboxed),
        ("A | @foo @ppwarning(\"x\") B(int)", WarningAttribute),
        ("A | B({x: int})", InlineRecord),
        ("A | ...k", VariantSpread),
        ("private A | B", PrivateType),
        ("k = K | L", Reexport),
        ("A | B(int, module(S))", PackageType),
    ] {
        for text in [
            format!("type k = K | L\ntype t = {body}\n"),
            format!("type k = K | L\ntype rec s = S(t) and t = {body}\n"),
        ] {
            assert_eq!(side.judge(&text), Verdict::Declined(reason), "{text}");
        }
    }
    for (text, reason) in [
        ("@unboxed type t = A(int)", Unboxed),
        ("@tag(\"kind\") type t = A | B(int)", VariantRuntime),
    ] {
        assert_eq!(side.judge(text), Verdict::Declined(reason), "{text}");
    }
}

/// Every name is read before any argument (compiler/ml/typedecl.ml:484-490):
/// a constructor met twice is refused where the first argument declines.
#[test]
fn a_constructor_met_twice_is_refused_before_any_argument_is_read() {
    let mut side = NewSide::new();
    assert_eq!(
        side.judge("type t = A(module(S)) | A"),
        Verdict::Rejected
    );
    assert_eq!(
        side.judge("type t = A(module(S)) | B"),
        Verdict::Declined(Declined::PackageType)
    );
}

/// `install` marks a variant as a type with a definition.
#[test]
fn an_installed_variant_is_a_datatype() {
    let mut side = NewSide::new();
    side.check("type rec v = A and w<'a> = B('a, a) and a and b = array<v>")
        .unwrap();
    let first = side.decls.group;
    let marked = [0, 1, 2, 3].map(|at| side.c.types.info(first + at).flags & DATATYPE != 0);
    assert_eq!(marked, [true, true, false, false]);
}

/// `Declined::Arity` is an arity of more than 16 bits: of a
/// declaration and of a constructor. One argument less is built, and its row
/// has all of them: 65,535 is 255 in 8 bits.
#[test]
fn an_arity_of_more_than_sixteen_bits_is_not_built() {
    let constructor = |n: usize| format!("type t = A({})\n", list(n, ", ", |_| "int".to_string()));
    let mut side = NewSide::new();
    side.check_only(&constructor(65_535));
    let row = side.decls.row_of(side.decls.group);
    let member = side.decls.members[row.members as usize];
    assert_eq!(member.types().len(), 65_535);
    side.reset();
    let declaration = format!("type t<{}>\n", list(65_536, ", ", |at| format!("'p{at}")));
    for text in [constructor(65_536), declaration] {
        assert!(side.judge(&text) == Verdict::Declined(Declined::Arity));
    }
}

// ---------------------------------------------------------------------------
// Warning 30.
// ---------------------------------------------------------------------------

/// As `r5a4_tests::WARNINGS`, for constructors, and with labels beside them.
const WARNINGS: &[(&str, &[&str])] = &[
    (
        "type rec a = A(int) | B and b = A | C",
        &["2:33 the constructor A is defined in both types a and b."],
    ),
    (
        "type a = X(old) | Y and b = Y(old) | X | Z(int) and c = Z(old, old) | X",
        &[
            "2:12-14 deprecated: old",
            "2:31-33 deprecated: old",
            "2:59-61 deprecated: old",
            "2:64-66 deprecated: old",
            "2:29-34 the constructor Y is defined in both types a and b.",
            "2:36-38 the constructor X is defined in both types a and b.",
            "2:57-67 the constructor Z is defined in both types b and c.",
            "2:69-71 the constructor X is defined in both types a and c.",
        ],
    ),
    (
        "type rec a = X(old) and b = {x: b} and c = {x: a, z: old} and d = X(old) | Z\ntype rec e = Z(old) and f = X(old)\ntype rec g = X(old) and h = X(g) | Z",
        &[
            "2:16-18 deprecated: old",
            "2:54-56 deprecated: old",
            "2:69-71 deprecated: old",
            "2:45-48 the label x is defined in both types b and c.",
            "2:67-72 the constructor X is defined in both types a and d.",
            "3:16-18 deprecated: old",
            "3:31-33 deprecated: old",
            "4:16-18 deprecated: old",
            "4:29-32 the constructor X is defined in both types g and h.",
        ],
    ),
    ("type a = X\ntype b = X", &[]),
    (
        "type a = A | B(old) and b = {\\\"A\": old, y: int} and c = {y: old} and d = B",
        &[
            "2:16-18 deprecated: old",
            "2:36-38 deprecated: old",
            "2:61-63 deprecated: old",
            "2:58-63 the label y is defined in both types b and c.",
            "2:74 the constructor B is defined in both types a and d.",
        ],
    ),
    (
        "type a = Some(int) | None and b = None(old)",
        &[
            "2:40-42 deprecated: old",
            "2:35-43 the constructor None is defined in both types a and b.",
        ],
    ),
];

#[test]
fn a_constructor_of_two_types_is_reported_as_ocaml_does() {
    reports_are_ocamls(WARNINGS);
}

// ---------------------------------------------------------------------------
// The predefined variants.
// ---------------------------------------------------------------------------

/// A constructor: its name, its arguments, whether it states its result.
type Constructor = (String, Vec<PredefinedArg>, bool);

/// The constructors of every predefined type as today's initial environment
/// has them.
fn todays_constructors() -> Vec<Vec<Constructor>> {
    let ctx = crate::types::context::TypeContext::new(std::sync::Arc::new(
        crate::context::IdGenerator::new(),
    ));
    let env = crate::types::initial_env(&ctx);
    let of = |name: &str| {
        let old = env.find_type(name).expect(name);
        let TypeKind::TypeVariant(constructors, _) = &old.type_kind else {
            return Vec::new();
        };
        let params: Vec<_> = old.type_params.iter().map(|&ty| ctx.repr(ty)).collect();
        let constructors = constructors.iter().map(|row| {
            let ConstructorArguments::CstrTuple(args) = &row.cd_args else {
                panic!("{name}: a tuple")
            };
            let args = args.iter().map(|&arg| {
                let arg = ctx.repr(arg);
                if let Some(at) = params.iter().position(|&param| param == arg) {
                    return Param(at as u8);
                }
                match ctx.get_desc(arg).into_desc() {
                    TypeDesc::Tvar(_) => Existential,
                    TypeDesc::Tconstr { path, args, .. } => {
                        assert_eq!(path.last(), name);
                        let args = ctx.type_list(args);
                        assert!(
                            args.iter()
                                .map(|arg| ctx.repr(arg))
                                .eq(params.iter().copied())
                        );
                        Itself
                    }
                    other => panic!("{name}: {other:?}"),
                }
            });
            (
                row.cd_id.name().to_string(),
                args.collect(),
                row.cd_res.is_some(),
            )
        });
        constructors.collect()
    };
    PREDEFINED
        .iter()
        .map(|declared| of(declared.name))
        .collect()
}

/// The same read from a worker's rows and a use of each constructor.
fn new_constructors(side: &mut NewSide) -> Vec<Vec<Constructor>> {
    let mut out = Vec::new();
    for index in 0..PREDEFINED.len() as u32 {
        let row = side.decls.row_of(index);
        let members = row.members as usize..(row.members + row.member_len) as usize;
        if row.kind != VARIANT {
            // The constructors of `exn` are the exceptions, in no order of a declaration.
            let none = match PREDEFINED[index as usize].name {
                "exn" => super::decl::DeclRow {
                    kind: super::decl::OPEN,
                    ..super::decl::NO_DECL
                },
                _ => super::decl::NO_DECL,
            };
            assert_eq!(row, none);
            out.push(Vec::new());
            continue;
        }
        assert_eq!(
            side.scopes.names.text(row.name),
            PREDEFINED[index as usize].name
        );
        let members = members.map(|at| {
            let member = side.decls.members[at];
            let mut copies = Vec::new();
            let types = side.decls.types[member.types()].to_vec();
                let types = &types[..];
            let result = side
                .c
                .instance_constructor(types, member.result, &mut copies);
            let node = side.c.g.nodes[result.0 as usize];
            assert_eq!((node.tag(), node.a), (CONSTR, index));
            assert_eq!(node.arity(), u32::from(row.arity));
            let params = &side.c.g.lists[node.b as usize + 1..][..node.arity() as usize];
            let args = copies.iter().map(|&ty| {
                if let Some(at) = params.iter().position(|&param| param == ty) {
                    return Param(at as u8);
                }
                let node = side.c.g.nodes[ty.0 as usize];
                if node.tag() == VAR {
                    return Existential;
                }
                // Its own type, by another node than the result's.
                assert_ne!(ty, result);
                assert_eq!((node.tag(), node.a), (CONSTR, index));
                let own = &side.c.g.lists[node.b as usize + 1..][..node.arity() as usize];
                assert_eq!(own, params);
                Itself
            });
            (
                side.scopes.names.text(member.name).to_string(),
                args.collect(),
                member.flags & MEMBER_RESULT != 0,
            )
        });
        out.push(members.collect());
    }
    out
}

/// The members of the predefined variants are those of today's initial
/// environment (compiler/ml/predef.ml:266-365), on a new worker and after a
/// unit with members of its own.
#[test]
fn predefined_constructors_agree_with_todays_checker() {
    let today = todays_constructors();
    assert_eq!(
        today.iter().filter(|members| !members.is_empty()).count(),
        6
    );
    let mut side = NewSide::new();
    assert_eq!(new_constructors(&mut side), today);
    side.reset();
    let unit = "type rec t<'a> = None | Some('a, t<'a>) and r = {x: t<int>, y: r}";
    assert!(matches!(side.judge(unit), Verdict::Accepted(_)));
    assert_eq!(new_constructors(&mut side), today);
}

// ---------------------------------------------------------------------------
// Cost.
// ---------------------------------------------------------------------------

/// Constant constructors, constructors with an argument, parameters, and the
/// arguments of one constructor: a fixed number of steps each.
#[test]
fn variants_are_linear() {
    let variant = |n: usize, args: &str| {
        format!("type t = {}\n", list(n, " | ", |at| format!("C{at}{args}")))
    };
    linear("constant constructors", |n| variant(n, ""), true, 10);
    linear("constructors", |n| variant(n, "(int)"), true, 20);
    linear(
        "the arguments of a constructor",
        |n| format!("type t = A({})\n", list(n, ", ", |_| "int".to_string())),
        true,
        20,
    );
    linear(
        "a variant with parameters",
        |n| {
            format!(
                "type t<{}> = {}\n",
                list(n, ", ", |at| format!("'p{at}")),
                list(n, " | ", |at| format!("C{at}('p{at})"))
            )
        },
        true,
        // 1 of them the end of the unit: the constructor asked for its name in
        // JavaScript (`JsNames::clash` looks at each binding).
        30 + 1,
    );
}

/// A use of a constructor costs its arguments and the variant's parameters,
/// whatever the number of constructors.
#[test]
fn a_use_of_each_constructor_is_linear() {
    let variant = |n: usize, args: &str| {
        let constructors = list(n, " | ", |at| format!("C{at}{args}"));
        format!("type t<'p> = {constructors}\n")
    };
    uses_are_linear("a use of each constant", |n| variant(n, ""), 5);
    uses_are_linear("a use of each constructor", |n| variant(n, "('p, int)"), 10);
}

/// A group of n variants with one constructor of one name, and of n names.
#[test]
fn groups_of_variants_are_linear() {
    let group = |n: usize, name: &dyn Fn(usize) -> String| {
        list(n, "", |at| {
            let word = if at == 0 { "type rec" } else { "and" };
            format!("{word} t{at} = {}(t{})\n", name(at), (at + 1) % n)
        })
    };
    linear(
        "variants with one constructor",
        |n| group(n, &|_| "X".to_string()),
        true,
        // 7 of them the end of the unit: the type, its use and the constructor
        // marked, the two binders asked, also for a name in JavaScript.
        30 + 7,
    );
    linear(
        "variants with a constructor each",
        |n| group(n, &|at| format!("X{at}")),
        true,
        // 7 of them the end of the unit: as above.
        30 + 7,
    );
    let mut side = NewSide::new();
    side.check(&group(1_000, &|_| "X".to_string())).unwrap();
    let first = side.decls.group;
    assert!(
        side.decls
            .warnings
            .iter()
            .map(|row| (row.first, row.second))
            .eq((first + 1..first + 1_000).map(|second| (first, second)))
    );
}
