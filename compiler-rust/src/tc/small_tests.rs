//! Tests of the small constructs of expressions (CHECKER_REWRITE.md 10.22, "R5b-6
//! as designed"). Every verdict, place and warning was OCaml's first.

use super::decl_oracle::{Library, NewSide, Published, Verdict, old_judge_in, parsed, unit_of};
use super::graph::NONE;
use super::member_oracle::PROMISES;
use super::member_tests::{Answer, Both};
use super::pattern::{PatKind, PossibleMode};
use super::scope::{BinderKind, Warning, WarningKind};
use super::unit::{Items, Worker};
use super::walk::Walker;
use super::walk::typetexp::Annot;
use super::walk_oracle::{
    WAYS, new_values, new_values_of, new_values_opening, old_values, old_values_in, values_of,
};
use super::walk_tests::{linear, linear_among, on_a_deep_stack};
use super::{Stop, steps};
use crate::parse_arena::{LocIdx, ParseArena};
use crate::parser::ast::StructureItem;

/// The text of `text` at a location of its tree.
fn written<'t>(arena: &ParseArena, text: &'t str, loc: u32) -> &'t str {
    let loc = LocIdx(loc);
    &text[arena.loc_start(loc).cnum as usize..arena.loc_end(loc).cnum as usize]
}

/// Statements, sequences, loops, templates and `assert`: accepted, with the types
/// today's checker gives.
#[test]
fn small_constructs_are_accepted() {
    let mut side = NewSide::new();
    for text in [
        "let f = c => while c { () }",
        "let f = c => while c { while c { () } }",
        "let f = c => { while c { () }; 1 }",
        "let f = c => while c { break }",
        "let f = c => while c { continue }",
        "let f = c => while c { if c { break } }",
        "let f = c => while c { let g = () => { while c { break } }; g() }",
        "let f = c => while c { while { break; c } { () } }",
        "let f = c => while c { let x = { break; 1 }; let _ = x }",
        "let f = () => for i in 0 to 3 { let _ = i }",
        "let f = (a, b) => { for i in a to b { let _ = i }; (a, b) }",
        "let f = g => for i in 0 to 3 { g(i) }",
        "let f = i => { for i in 0 to i { let _ = i }; i }",
        "let f = () => for _ in 0 to 1 { () }",
        "let f = a => for x of a { let _ = x }",
        "let f = () => for x of [1] { let _ = x }",
        "let f = g => for x of [1] { g(x) }",
        "let f = (x, a) => {for y of a { x(y) }; a}",
        "let f = x => for x of x { let _ = x }",
        "let f = (a, k) => { let _ = k(a); let _ = k([1]); for x of a { k([x]) } }",
        "type t = array<int>\ntype r = {a: t}\nlet f = (r, k) => for x of r.a { k(x) }",
        "type r = {a: iterable<int>}\nlet f = (r, k) => for x of r.a { k(x) }",
        "type t<'a> = iterable<'a>\ntype r<'a> = {a: t<'a>}\nlet f = (r, k) => for x of r.a { k(x) }",
        "type a = {y: int}\ntype b = {y: string}\ntype r = {l: array<a>}\nlet f = r => for x of r.l { let _ = x.y }",
        "let f = () => { (); 2 }",
        "let f = g => { g(1); 2 }",
        "let f = g => { g(1); g(2); g }",
        "let f = g => { g(1); let x = g(2); x }",
        "let f = c => { if c { () }; 3 }",
        "let f = { (); x => x }\nlet a = f(1)\nlet b = f(\"\")",
        "let f = { (x => x)(()); x => x }\nlet a = f(1)\nlet b = f(\"\")",
        "let f = { while false { () }; x => x }\nlet a = f(1)\nlet b = f(\"\")",
        "type u = unit\ntype r = {a: u}\nlet f = r => { r.a; 1 }",
        "let a = `a`",
        "let f = s => `a${s}`",
        "let f = s => (`a${s}b${s}`, s)",
        "let f = (`a`, x => x)\nlet a = switch f { | (_, g) => g(1) }\nlet b = switch f { | (_, g) => g(\"\") }",
        "let f = () => `a${{let g = x => x; let _ = g(1); g(\"\")}}`",
        "let f = t => t`x${1}y${2}`",
        "let f = t => t`x`",
        "let f = t => { let _ = t`x${1}`; t }",
        "let f = t => { let x = t`x${1}`; x }",
        "let f = (t, x) => { let _ = t`a${x}b`; (t, x) }",
        "type r = {t: taggedTemplate<int, string>}\nlet f = r => { let t = r.t; `a${t`x${1}`}` }",
        "type tt<'a> = taggedTemplate<'a, 'a>\ntype r<'a> = {t: tt<'a>}\nlet f = r => { let t = r.t; t`x${1}` }",
        "let f = c => assert(c)",
        "let f = () => assert(true)",
        "let f = c => { assert(c); 1 }",
        "let a = assert(false)\nlet b = (a, a)",
        "let f = c => if c { 1 } else { assert(false) }",
        "let f = c => if c { 1 } else { assert({false}) }",
        "let f = () => { assert(false); 1 }",
        "let f = c => { if c { assert(false) } else { assert(false) }; 1 }",
        "let f = c => { if c { () } else { assert(false) }; 1 }",
        "let f = x => { switch x { | 1 => assert(false) | _ => assert(false) }; 1 }",
        "let f = () => { let y = 1; let _ = y; assert(false) }",
        "let f = () => { {let y = 1; let _ = y; assert(false)}; 1 }",
        "let f = c => while c { assert(false) }",
        "let f = () => for i in 0 to 1 { assert(false) }",
        "let f = a => for x of a { assert(false) }",
        "let f = () => for _i in 0 to 1 { () }",
        "let f = c => while c { {break}; () }",
        "let f = c => while c { {{continue}}; () }",
        "let f = c => while c { let _ = 1; break }",
        "let f = () => { assert(false); assert(false); 1 }",
    ] {
        for ways in WAYS.into_iter().rev() {
            let new = new_values(&mut side, text, ways);
            assert_eq!(new, old_values(text), "{text} {ways:?}");
            assert!(matches!(new, Verdict::Accepted(_)), "{text}");
        }
    }
}

/// The kind of the first error and the text of its place.
#[test]
fn the_errors_of_small_constructs_have_ocamls_place() {
    use super::walk::ErrorKind::*;
    let mut side = NewSide::new();
    for (text, kind, place) in [
        ("let f = () => while 1 { () }", ExprTypeClash, "1"),
        ("let f = c => while c { 1 }", ExprTypeClash, "1"),
        (
            "let f = (c, g) => while g(c) { g(c) }",
            ExprTypeClash,
            "g(c)",
        ),
        (
            "let f = c => while c { let g = () => { break }; g() }",
            BreakOutsideLoop,
            "break",
        ),
        (
            "let f = c => while { break; c } { () }",
            BreakOutsideLoop,
            "break",
        ),
        (
            "let f = c => while c { [{ break; 1 }]; () }",
            ExprTypeClash,
            "[{ break; 1 }]",
        ),
        (
            "let f = c => { if c { continue }; 1 }",
            ContinueOutsideLoop,
            "continue",
        ),
        (
            "let f = () => for i in 0 to \"\" { let _ = i }",
            ExprTypeClash,
            "\"\"",
        ),
        (
            "let f = () => for i in \"\" to 3 { let _ = i }",
            ExprTypeClash,
            "\"\"",
        ),
        (
            "let f = () => for i in 0 downto -3 { i }",
            ExprTypeClash,
            "i",
        ),
        (
            "let f = i => for i in 0 to {i(i)} { let _ = i }",
            ExprTypeClash,
            "i",
        ),
        (
            "let f = () => for (a, b) in 0 to 1 { () }",
            InvalidForLoopIndex,
            "(a, b)",
        ),
        (
            "let f = () => for (a, b) in 0 to \"\" { () }",
            ExprTypeClash,
            "\"\"",
        ),
        (
            "let f = () => { for i in 0 to 1 { () }; i }",
            UnboundValue,
            "i",
        ),
        ("let f = () => for x of [1] { x }", ExprTypeClash, "x"),
        ("let f = () => for x of 1 { let _ = x }", ExprTypeClash, "1"),
        (
            "let f = () => for x of (1, 2) { let _ = x }",
            ExprTypeClash,
            "(1, 2)",
        ),
        (
            "let f = (x, a) => for y of a { x(y) }\nlet g = f(x => x, [()])",
            ExprTypeClash,
            "[()]",
        ),
        (
            "let f = (a, k) => { let _ = k([1]); for x of a { k(a) } }",
            ExprTypeClash,
            "a",
        ),
        (
            "type t<'a> = array<'a>\ntype u = t<string>\ntype r = {a: u}\nlet f = (r, k) => { for x of r.a { let _ = k(x) }; k(1) }",
            ExprTypeClash,
            "1",
        ),
        (
            "type t\ntype r = {a: t}\nlet f = (r, k) => for x of r.a { k(x) }",
            ExprTypeClash,
            "r.a",
        ),
        (
            "type r = {a: asyncIterable<int>}\nlet f = (r, k) => for x of r.a { k(x) }",
            ExprTypeClash,
            "r.a",
        ),
        ("let f = () => { 1; 2 }", ExprTypeClash, "1"),
        ("let f = () => { x => x; 2 }", ExprTypeClash, "=> x"),
        ("let f = () => { {1}; 2 }", ExprTypeClash, "1"),
        ("let f = () => { {(); 1}; 2 }", ExprTypeClash, "(); 1"),
        (
            "let f = c => { if c { 1 } else { 2 }; 3 }",
            ExprTypeClash,
            "if c { 1 } else { 2 }",
        ),
        (
            "let f = (while false { () }, x => x)\nlet a = switch f { | (_, g) => g(1) }\nlet b = switch f { | (_, g) => g(\"\") }",
            ExprTypeClash,
            "\"\"",
        ),
        ("let f = () => `a${1}`", ExprTypeClash, "1"),
        ("let f = () => `a${\"x\"}${1}`", ExprTypeClash, "1"),
        ("let f = () => `a${1}${b}`", ExprTypeClash, "1"),
        (
            "let f = (`a${\"s\"}`, x => x)\nlet a = switch f { | (_, g) => g(1) }\nlet b = switch f { | (_, g) => g(\"\") }",
            ExprTypeClash,
            "\"\"",
        ),
        ("let f = () => (x => x(1))(`a`)", ExprTypeClash, "`a`"),
        ("let f = t => t`x${1}y${\"\"}`", ExprTypeClash, "\"\""),
        (
            "let f = () => { let t = 1; t`x${b}` }",
            TaggedTemplateNonTag,
            "t",
        ),
        (
            "type r = {t: taggedTemplate<int, string>}\nlet f = r => { let t = r.t; t`x${\"\"}` }",
            ExprTypeClash,
            "\"\"",
        ),
        (
            "type r = {t: taggedTemplate<int, int>}\nlet f = r => { let t = r.t; `a${t`x${1}`}` }",
            ExprTypeClash,
            "t`x${1}`",
        ),
        ("let f = () => assert(1)", ExprTypeClash, "1"),
        (
            "let f = c => if c { 1 } else { assert(true) }",
            ExprTypeClash,
            "assert(true)",
        ),
        (
            "let f = c => if c { 1 } else { assert(c) }",
            ExprTypeClash,
            "assert(c)",
        ),
    ] {
        for ways in WAYS.into_iter().rev() {
            assert_eq!(
                new_values(&mut side, text, ways),
                Verdict::Rejected,
                "{text}"
            );
            assert_eq!(old_values(text), Verdict::Rejected, "{text}");
        }
        let (arena, _) = parsed(text);
        let error = side.worker.w.error.expect("a named error");
        let found = (error.kind, written(&arena, text, error.loc));
        assert_eq!(found, (kind, place), "{text}");
    }
}

/// The warnings of a unit that is accepted, with the text of their places: those the
/// walk raises, then those of the binders at its end.
fn warnings_of(text: &str) -> Vec<(u32, String)> {
    warnings_in(&mut NewSide::new(), text)
}

/// [`warnings_of`] on a new worker that has units to look up.
fn warnings_in(side: &mut NewSide, text: &str) -> Vec<(u32, String)> {
    let (arena, structure) = parsed(text);
    let result = side
        .worker
        .walk(&unit_of(&arena, &structure), &mut side.units);
    assert_eq!(result, Ok(()), "{text}");
    let scopes = &side.worker.scopes;
    let number = |warning: &Warning| match warning.kind {
        WarningKind::DeprecatedMember => Some(3),
        WarningKind::NonreturningStatement => Some(21),
        WarningKind::FragileLiteral => Some(52),
        WarningKind::Unused => match scopes.binders.kind[warning.a as usize] {
            BinderKind::Index => Some(35),
            BinderKind::Extension => Some(38),
            _ => None,
        },
        _ => None,
    };
    let warnings = scopes.warnings.iter();
    let warnings = warnings.filter_map(|warning| Some((number(warning)?, warning.loc)));
    warnings
        .map(|(number, loc)| (number, written(&arena, text, loc).to_string()))
        .collect()
}

fn owned(warnings: &[(u32, &str)]) -> Vec<(u32, String)> {
    warnings
        .iter()
        .map(|&(number, place)| (number, place.to_string()))
        .collect()
}

/// Warnings 21, in the order raised, then 35, at the end of the unit.
#[test]
fn small_constructs_warn_where_ocaml_does() {
    for (text, warnings) in [
        (
            "let f = c => while c { while { break; c } { () } }",
            &[(21, "break")][..],
        ),
        (
            "let f = c => while c { let x = { break; 1 }; let _ = x }",
            &[(21, "break")][..],
        ),
        (
            "let f = () => { assert(false); 1 }",
            &[(21, "assert(false)")][..],
        ),
        (
            "let f = c => { if c { assert(false) } else { assert(false) }; 1 }",
            &[(21, "assert(false)")][..],
        ),
        (
            "let f = x => { switch x { | 1 => assert(false) | _ => assert(false) }; 1 }",
            &[(21, "assert(false)")][..],
        ),
        // The branch of `true`, wherever it stands; no such rule with a guard.
        (
            "let f = x => { switch x { | true => assert(false) | false => {assert(false)} }; switch x { | false => {assert(false)} | true => assert(false) }; 1 }",
            &[(21, "assert(false)"), (21, "assert(false)")][..],
        ),
        (
            "let f = (x, stop) => { switch x { | false => stop(1) | true => assert(false) }; 1 }",
            &[],
        ),
        (
            "let f = (x: bool) => { switch x { | false => {let y = 1; let _ = y; assert(false)} | true => {{assert(false)}} }; 1 }",
            &[(21, "assert(false)")][..],
        ),
        (
            "let f = () => { {let y = 1; let _ = y; assert(false)}; 1 }",
            &[(21, "assert(false)")][..],
        ),
        (
            "let f = c => while c { assert(false) }",
            &[(21, "assert(false)")][..],
        ),
        (
            "let f = () => for i in 0 to 1 { assert(false) }",
            &[
                (21, "assert(false)"),
                (35, "for i in 0 to 1 { assert(false) }"),
            ][..],
        ),
        (
            "let f = a => for x of a { assert(false) }",
            &[(21, "assert(false)"), (35, "for x of a { assert(false) }")][..],
        ),
        ("let f = c => while c { {break}; () }", &[(21, "break")][..]),
        (
            "let f = c => while c { {{continue}}; () }",
            &[(21, "continue")][..],
        ),
        (
            "let f = () => { assert(false); assert(false); 1 }",
            &[(21, "assert(false)"), (21, "assert(false)")][..],
        ),
        // Neither: the statement is `unit`, or the last thing there is.
        ("let f = c => while c { break }", &[]),
        ("let f = c => while c { if c { break } }", &[]),
        (
            "let f = c => while c { let g = () => { while c { break } }; g() }",
            &[],
        ),
        ("let f = () => for _ in 0 to 1 { () }", &[]),
        ("let f = g => { g(1); 2 }", &[]),
        ("let a = assert(false)\nlet b = (a, a)", &[]),
        ("let f = c => if c { 1 } else { assert(false) }", &[]),
        (
            "let f = c => { if c { () } else { assert(false) }; 1 }",
            &[],
        ),
        ("let f = () => { let y = 1; let _ = y; assert(false) }", &[]),
        ("let f = () => for _i in 0 to 1 { () }", &[]),
        ("let f = c => while c { let _ = 1; break }", &[]),
    ] {
        assert_eq!(warnings_of(text), owned(warnings), "{text}");
    }
}

/// The text between the values of a template must mean something
/// (compiler/ml/typecore.ml:2749-2757). The parser refuses such a file first, so the
/// tree is made here.
#[test]
fn the_text_of_a_template_is_read_before_its_values() {
    use super::walk::ErrorKind::InvalidStringEscape;
    use crate::parser::ast::{ExpressionDesc, StructureItemDesc};
    for (segment, refused) in [
        ("\\u{zz}", true),
        ("\\1", true),
        ("\\", true),
        ("\\n", false),
        ("\\u{e9}", false),
        ("\u{4e00}", false),
        ("plain", false),
    ] {
        let (mut arena, structure) = parsed("let f = s => `a${s}`");
        let StructureItemDesc::Pstr_value((_, bindings)) = &structure[0].pstr_desc else {
            unreachable!("a let");
        };
        let body = arena.vb_list(*bindings)[0].pvb_expr;
        let ExpressionDesc::Pexp_fun(fun) = &arena.get_expr(body).pexp_desc else {
            unreachable!("a function");
        };
        let template = arena.nary_fun_body(fun);
        let text = arena.push_string(segment);
        let ExpressionDesc::Pexp_template(parts) = &mut arena.get_expr_mut(template).pexp_desc
        else {
            unreachable!("a template");
        };
        parts.source_segments[0].txt = text;
        let loc = parts.source_segments[0].loc.0;
        let mut side = NewSide::new();
        let result = side
            .worker
            .walk(&unit_of(&arena, &structure), &mut side.units);
        let error = side.worker.w.error.map(|error| (error.kind, error.loc));
        if refused {
            assert_eq!(result, Err(Stop::Error), "{segment}");
            assert_eq!(error, Some((InvalidStringEscape, loc)), "{segment}");
        } else {
            assert_eq!((result, error), (Ok(()), None), "{segment}");
        }
    }
}

/// Exceptions declared, rebound, built and matched: accepted, with the types
/// today's checker gives.
#[test]
fn exceptions_are_accepted() {
    let mut side = NewSide::new();
    for text in [
        "exception E\nlet a = E",
        // The type variables named before an exception are forgotten
        // (compiler/ml/typedecl.ml:1899): `('a, 'b) => ('a, 'b)`.
        "let f = (x: 'a, y) => { exception E; let z: 'a = y; (x, z) }",
        "let f = (x: 'a, y) => { exception E = Not_found; let z: 'a = y; (x, z) }",
        "exception E(int)\nlet a = E(1)",
        "exception E(int, string)\nlet a = E(1, \"\")\nlet f = x => switch x { | E(i, s) => (i, s) | _ => (0, \"\") }",
        "exception E((int, string))\nlet a = E(1, \"\")\nlet f = x => switch x { | E(i, s) => (i, s) | _ => (0, \"\") }",
        "exception E(int)\nlet f = x => switch x { | E(i) as y => (i, y) | _ => (0, x) }",
        "exception E(array<int>)\nlet a = E([])\nlet f = x => switch x { | E([]) => 1 | E([1]) => 2 | E(_) => 3 | _ => 4 }",
        "type e = exn\ntype r = {a: e}\nexception E(int)\nlet a = {a: E(1)}\nlet f = x => switch x.a { | E(i) => i | Failure(_) => 1 | _ => 0 }",
        "let f = x => switch x { | Not_found => 1 | End_of_file => 2 | Failure(s) => 3 | _ => 0 }\nlet a = Not_found",
        "let f = x => switch x { | JsExn(e) => (e, x) | _ => assert(false) }",
        "let a = [Failure(\"\"), Invalid_argument(\"x\"), Not_found, End_of_file, Division_by_zero]",
        "let f = x => switch x { | Match_failure(a, b, c) => (a, b, c) | Assert_failure(t) => t | _ => (\"\", 0, 0) }\nlet a = Match_failure(\"\", 1, 2)\nlet b = Undefined_recursive_module((\"\", 1, 2))",
        "let f = x => switch x { | Failure(\"a\") => 1 | _ => 0 }",
        "exception E(string)\nlet a = E(\"\")\nlet f = x => switch x { | E(\"a\") => 1 | _ => 0 }",
        "type r = {a: exn}\ntype t = E(string)\nexception E(int)\ntype u = E(bool)\nlet a = {a: E(1)}\nlet b = E(true)\nlet f = x => switch x.a { | E(i) => i | _ => 0 }",
        "exception E(int)\nexception F = E\nlet a = F(1)\nlet f = x => switch x { | F(i) => i | E(i) => i | _ => 0 }\nlet b = E(1)",
        "exception F = Failure\nlet a = [F(\"\"), Failure(\"\")]",
        "exception E(int)\nexception F = E\nexception G = F\nlet a = [G(1), F(2), E(3), Not_found]",
        "type e = E\nexception E\nlet a = E\nlet f = x => switch x { | E => 1 | _ => 2 }",
        "exception E\ntype e = E\nlet a = E\nlet f = x => switch x { | E => 1 }",
        "exception E(int)\nlet f = () => { exception E(string); E(\"x\") }\nlet a = E(1)",
        "let f = x => { exception E(int, string); switch x { | E(i, _) => i | _ => 0 } }\nlet a = f(Not_found)",
        "let g = {exception E; x => x}\nlet a = g(1)",
        "let f = x => { exception E(int); exception F = E; switch x { | F(i) => i | E(i) => i | _ => 0 } }",
        "let f = () => { exception E(int); exception E(string); E(\"\") }",
        "let f = c => while c { exception E; let _ = E; break }",
        "let f = x => switch x { | Not_found => 1 }",
        "let f = x => switch x { | Not_found => 1 | Not_found => 2 | _ => 3 }",
        "exception E(int)\nexception F = E\nlet a = [E(1), F(1)]\nlet f = x => switch x { | E(_) => 1 | F(_) => 2 | _ => 3 }",
        "exception E(option<int>)\nlet a = E(None)\nlet f = x => switch x { | E(None) => 1 | E(Some(_)) => 2 | _ => 3 }",
        "exception E(int)\nlet a = E(1)\nlet f = x => switch x { | E(1) => 1 | E(2) => 1 }",
        "let f = (x, y) => switch (x, y) { | (Not_found, Some(_)) => 1 | (_, None) => 2 }",
        "exception E(option<int>)\nlet a = E(None)\nlet f = x => switch x { | E(Some(_)) => 1 | _ => 2 }",
        "type rec t = {e: exn, n: option<t>}\nlet f = x => switch x { | {e: Not_found, n: None} => 1 | {e: Failure(_)} => 2 | {n: Some({e: _})} => 3 | _ => 4 }",
        "let f = (Not_found) => 1",
        "exception E(int => int)\nlet a = E(x => x)\nlet f = x => switch x { | E(g) => g(1) | _ => 0 }",
        "type rec a = {f: b} and b = exn\nexception E(a)\nlet f = x => switch x { | E({f: E({f})}) => f | y => y }\nlet b = E({f: Not_found})",
        "@deprecated(\"no\") exception E(int)\nlet a = E(1)",
        "@deprecated(\"no\") exception E(int)\nexception F = E\nlet a = F(1)",
    ] {
        for ways in WAYS.into_iter().rev() {
            let new = new_values(&mut side, text, ways);
            assert_eq!(new, old_values(text), "{text} {ways:?}");
            assert!(matches!(new, Verdict::Accepted(_)), "{text}");
        }
    }
}

/// The kind of the first error and the text of its place. Wrong bodies: the first
/// constructor of the name where `exn` is expected, an exception that takes the
/// type variables of the function around it, and one name for all of a unit's
/// scopes.
#[test]
fn the_errors_of_exceptions_have_ocamls_place() {
    use super::walk::ErrorKind::*;
    let mut side = NewSide::new();
    for (text, kind, place) in [
        ("exception E(int)\nlet a = E", ConstructorArityMismatch, "E"),
        ("exception E(int)\nlet a = E(1, 2)", ExprTypeClash, "(1, 2)"),
        (
            "exception E(int, string)\nlet a = E(1)",
            ConstructorArityMismatch,
            "E(1)",
        ),
        ("let a = Failure(1)", ExprTypeClash, "1"),
        ("let a = Match_failure(\"\", 1)", ExprTypeClash, "(\"\", 1)"),
        (
            "let f = x => switch x { | Failure(1) => 1 | _ => 0 }",
            PatternTypeClash,
            "1",
        ),
        (
            "type r = {a: exn}\ntype t = E(string)\nlet a = {a: E(\"\")}",
            WrongName,
            "E",
        ),
        ("type r = {a: exn}\nlet a = {a: Nope(1)}", WrongName, "Nope"),
        (
            "type r = {a: exn}\nlet f = x => switch x.a { | Nope => 1 | _ => 0 }",
            WrongName,
            "Nope",
        ),
        ("let a = Nope(1)", UnboundConstructor, "Nope"),
        ("type r = {a: exn}\nlet a = {a: Some(1)}", WrongName, "Some"),
        (
            "type t = E(string)\nexception E(int)\ntype u = E(bool)\nexception F = E",
            RebindWrongType,
            "E",
        ),
        ("exception F = Some", RebindWrongType, "Some"),
        (
            "exception X([> #a])",
            UnboundVariableInExtension,
            "exception X([> #a])",
        ),
        (
            "exception X([> #a] as 'a)",
            UnboundVariableInExtension,
            "exception X([> #a] as 'a)",
        ),
        (
            "exception X([< #a | #b])",
            UnboundVariableInExtension,
            "exception X([< #a | #b])",
        ),
        (
            "exception X({..})",
            UnboundVariableInExtension,
            "exception X({..})",
        ),
        (
            "exception X({..\"a\": int})",
            UnboundVariableInExtension,
            "exception X({..\"a\": int})",
        ),
        (
            "exception X([#a | #b], array<[> #a]>)",
            UnboundVariableInExtension,
            "exception X([#a | #b], array<[> #a]>)",
        ),
        ("exception F = Nope", UnboundConstructor, "Nope"),
        ("exception F = M.E", UnboundModule, "M.E"),
        (
            "exception E(int)\nlet a = 1\nexception E",
            RepeatedExtension,
            "E",
        ),
        (
            "exception E\nexception F = E\nexception F",
            RepeatedExtension,
            "F",
        ),
        (
            "let g = {exception E; x => x}\nlet a = g(1)\nlet b = g(\"\")",
            ExprTypeClash,
            "\"\"",
        ),
        (
            "let f = () => { exception E(int); E(1) }\nlet a = E(1)",
            UnboundConstructor,
            "E",
        ),
        (
            "let f = x => { exception E(int); E(x) }\nlet a = f(\"\")",
            ExprTypeClash,
            "\"\"",
        ),
        (
            "exception E(int => int)\nlet a = E(x => \"\")",
            ExprTypeClash,
            "\"\"",
        ),
    ] {
        for ways in WAYS.into_iter().rev() {
            assert_eq!(
                new_values(&mut side, text, ways),
                Verdict::Rejected,
                "{text}"
            );
            assert_eq!(old_values(text), Verdict::Rejected, "{text}");
        }
        let (arena, _) = parsed(text);
        let error = side.worker.w.error.expect("a named error");
        let found = (error.kind, written(&arena, text, error.loc));
        assert_eq!(found, (kind, place), "{text}");
    }
    // Of an annotation: the walk names no error.
    for text in [
        "exception E(nope)",
        "exception E('a)",
        "exception E(_)",
        "let f = x => { exception E('a); x }",
        "let f = (x: 'a) => { exception E('a); x }",
        "exception E(array<int, int>)",
    ] {
        assert_eq!(new_values(&mut side, text, WAYS[0]), Verdict::Rejected);
        assert_eq!(old_values(text), Verdict::Rejected, "{text}");
    }
}

/// Warnings 3 and 52 where OCaml raises them, then 38 of the exceptions that no
/// `exception` item of the unit declares. A rebinding builds the exception it names
/// and is not told that it is deprecated.
#[test]
fn exceptions_warn_where_ocaml_does() {
    for (text, warnings) in [
        (
            "let f = x => switch x { | Failure(\"a\") => 1 | _ => 0 }",
            &[(52, "\"a\"")][..],
        ),
        (
            "exception E(string)\nlet a = E(\"\")\nlet f = x => switch x { | E(\"a\") => 1 | _ => 0 }",
            &[][..],
        ),
        (
            "exception E(int)\nexception F = E\nlet a = F(1)\nlet f = x => switch x { | F(i) => i | E(i) => i | _ => 0 }\nlet b = E(1)",
            &[][..],
        ),
        (
            "let f = x => { exception E(int, string); switch x { | E(i, _) => i | _ => 0 } }\nlet a = f(Not_found)",
            &[(38, "exception E(int, string)")][..],
        ),
        (
            "let g = {exception E; x => x}\nlet a = g(1)",
            &[(38, "exception E")][..],
        ),
        (
            "let f = x => { exception E(int); exception F = E; switch x { | F(i) => i | E(i) => i | _ => 0 } }",
            &[(38, "exception F = E")][..],
        ),
        (
            "let f = () => { exception E(int); exception E(string); E(\"\") }",
            &[(38, "exception E(int)")][..],
        ),
        (
            "let f = c => while c { exception E; let _ = E; break }",
            &[][..],
        ),
        (
            "@deprecated(\"no\") exception E(int)\nlet a = E(1)",
            &[(3, "E(1)")][..],
        ),
        (
            "@deprecated(\"no\") exception E(int)\nexception F = E\nlet a = F(1)",
            &[][..],
        ),
    ] {
        assert_eq!(warnings_of(text), owned(warnings), "{text}");
    }
}

/// `try`, and `exception` cases of a `switch`: accepted, with the types today's
/// checker gives.
#[test]
fn handlers_are_accepted() {
    let mut side = NewSide::new();
    for text in [
        "let f = g => try g() catch { | Not_found => 1 }",
        "let f = (g, p) => try g() catch { | Not_found => 1 | Failure(s) if p(s) => 2 | _ => 3 }",
        "let f = g => try 1 catch { | Not_found => g() }",
        "let f = g => try g() catch { | e => (e, 1) }",
        "let f = g => try 1 finally { g() }",
        "let f = g => try g() catch { | Failure(s) => s } finally { () }",
        "let f = () => try 1 finally { assert(false) }",
        "let f = c => while c { try { break } catch { | _ => () } }",
        "let f = c => while c { try { () } catch { | _ => break } }",
        "let f = c => try { () } finally { while c { break } }",
        "let h = try (x => x) finally { () }\nlet a = h(1)",
        "let h = switch 1 { | _ => x => x }\nlet a = h(1)\nlet b = h(\"\")",
        "let f = (g, k) => switch g() { | x => k(x) | exception Not_found => 0 }",
        "let f = g => switch g() { | exception Not_found => \"\" | 1 => \"a\" | exception Failure(s) => s | _ => \"b\" }",
        "let f = g => switch g() { | exception (Not_found | End_of_file) => 0 | _ => 1 }",
        "let f = g => switch g() { | exception e => (e, 1) | x => x }",
        "let f = (g, p) => switch g() { | (x, y) => [x, y] | exception Failure(_) => [] | exception Invalid_argument(x) if p(x) => [] }",
        "let f = g => try g() catch { | Not_found => 1 | Not_found => 2 }",
        "let f = g => switch g() { | exception Not_found => 1 | exception _ => 3 | exception Failure(_) => 2 | true => 4 }",
        "let f = g => switch g() { | exception _ => 1 | exception _ => 3 | _ => 4 | _ => 5 }",
        "let f = g => try g() catch { | _ => 1 | _ => 2 }",
        "let f = g => try try g() catch { | Not_found => 1 } catch { | Failure(_) => 2 }",
        "let f = (g, h) => { try g() catch { | _ => () }; h() }",
        "let f = g => { try g() catch { | _ => assert(false) }; 1 }",
        "let f = () => { try assert(false) catch { | _ => assert(false) }; 1 }",
        "let f = () => { try assert(false) finally { () }; 1 }",
        "let f = () => { switch 1 { | _ => assert(false) | exception _ => assert(false) }; 1 }",
        "type a = {y: int}\ntype b = {y: string}\ntype r = {a: a}\nlet f = r => try r.a catch { | _ => {y: 2} }",
        "type a = {y: int}\ntype b = {y: string}\ntype r = {a: a}\nlet f = r => switch 1 { | exception _ => {y: 2} | _ => r.a }",
        "let f = (g, p, q) => switch g() { | Some(x) if p(x) => 1 | exception (Failure(x) | Invalid_argument(x)) if q(x) => 2 | Some(x) => x | None => 0 | exception _ => 3 }",
        "exception E(int)\nlet f = g => try g() catch { | E(x) => x }\nlet a = f(() => 1)\nlet b = E(1)",
        "let f = g => { exception E(int); try g(E(1)) catch { | E(x) => x } }",
        "let f = x => (try x catch { | _ => x }, 1)\nlet a = f(\"\")\nlet b = f(1)",
    ] {
        for ways in WAYS.into_iter().rev() {
            let new = new_values(&mut side, text, ways);
            assert_eq!(new, old_values(text), "{text} {ways:?}");
            assert!(matches!(new, Verdict::Accepted(_)), "{text}");
        }
    }
}

/// The kind of the first error and the text of its place. Wrong bodies: the cases in
/// the order written, the handlers of a `try` before its body, and a `finally` that
/// is in the loop around it.
#[test]
fn the_errors_of_handlers_have_ocamls_place() {
    use super::walk::ErrorKind::*;
    let mut side = NewSide::new();
    for (text, kind, place) in [
        (
            "let f = () => try 1 catch { | _ => \"\" }",
            ExprTypeClash,
            "\"\"",
        ),
        (
            "let f = () => try \"\" catch { | _ => 1 }",
            ExprTypeClash,
            "1",
        ),
        ("let f = () => try 1 catch { | e => e }", ExprTypeClash, "e"),
        ("let f = () => try 1 finally { 1 }", ExprTypeClash, "1"),
        (
            "let f = c => while c { try { () } finally { break } }",
            BreakOutOfFinally,
            "break",
        ),
        (
            "let f = c => while c { try { () } finally { continue } }",
            ContinueOutOfFinally,
            "continue",
        ),
        (
            "let f = () => try { () } finally { break }",
            BreakOutOfFinally,
            "break",
        ),
        (
            "let f = c => while c { try { () } finally { let g = () => { break }; g() } }",
            BreakOutsideLoop,
            "break",
        ),
        (
            "let f = c => while c { try { () } finally { try { () } catch { | _ => break } } }",
            BreakOutOfFinally,
            "break",
        ),
        (
            "let h = try (x => x) catch { | _ => x => x }\nlet a = h(1)\nlet b = h(\"\")",
            ExprTypeClash,
            "\"\"",
        ),
        (
            "let h = switch 1 { | _ => x => x | exception _ => x => x }\nlet a = h(1)\nlet b = h(\"\")",
            ExprTypeClash,
            "\"\"",
        ),
        (
            "let f = g => switch g() { | exception Not_found => \"\" | x => [x] }",
            ExprTypeClash,
            "\"\"",
        ),
        (
            "let f = g => switch g() { | exception Not_found => 0 }",
            NoValueClauses,
            "switch g() { | exception Not_found => 0 }",
        ),
        (
            "let f = () => switch nope { | exception Not_found => 0 }",
            UnboundValue,
            "nope",
        ),
        (
            "let f = g => switch g() { | Some(exception Not_found) => 0 | _ => 1 }",
            ExceptionPatternBelowToplevel,
            "exception Not_found",
        ),
        (
            "let f = g => switch g() { | (exception Not_found) as y => 0 | _ => 1 }",
            ExceptionPatternBelowToplevel,
            "(exception Not_found)",
        ),
        (
            "let f = g => switch g() { | exception Not_found | exception End_of_file => 0 | _ => 1 }",
            ExceptionPatternBelowToplevel,
            "exception Not_found",
        ),
        (
            "let f = g => switch g() { | exception Not_found | 1 => 0 | _ => 1 }",
            ExceptionPatternBelowToplevel,
            "exception Not_found",
        ),
        (
            "let f = (exception Not_found) => 0",
            ExceptionPatternBelowToplevel,
            "exception Not_found",
        ),
        (
            "let f = () => { let exception Not_found = 1; 0 }",
            ExceptionPatternBelowToplevel,
            "exception Not_found",
        ),
        (
            "let f = g => try g() catch { | exception Not_found => 0 }",
            ExceptionPatternBelowToplevel,
            "exception Not_found",
        ),
        (
            "let f = g => switch g() { | exception 1 => 0 | _ => 1 }",
            PatternTypeClash,
            "1",
        ),
        (
            "let f = g => try g() catch { | 1 => 0 }",
            PatternTypeClash,
            "1",
        ),
        (
            "type a = {y: int}\ntype b = {y: string}\ntype r = {a: a}\nlet f = r => try {y: 2} catch { | _ => r.a }",
            ExprTypeClash,
            "2",
        ),
        (
            "type a = {y: int}\ntype b = {y: string}\ntype r = {a: a}\nlet f = r => switch 1 { | exception _ => r.a | _ => {y: 2} }",
            ExprTypeClash,
            "2",
        ),
        (
            "type r = {g: 'a. 'a => 'a}\nlet f = c => {g: try (x => x) catch { | _ => assert(false) }}",
            LessGeneral,
            "try (x => x) catch { | _ => assert(false) }",
        ),
        (
            "let f = (g, p) => switch g() { | x if p(x) => 1 | exception Failure(x) if p(x) => 2 | x => x | exception Failure(x) | exception Invalid_argument(x) => 3 }",
            ExceptionPatternBelowToplevel,
            "exception Failure(x)",
        ),
        (
            "let f = x => switch x { | exception _ => 1 | y => y }\nlet a = f(\"\")",
            ExprTypeClash,
            "\"\"",
        ),
        (
            "let f = () => try { let x = 1; x } catch { | _ => x }",
            UnboundValue,
            "x",
        ),
        (
            "let f = g => try g() catch { | Failure(x) => x } finally { let _ = x }",
            UnboundValue,
            "x",
        ),
        (
            "let f = g => switch g() { | exception Failure(a) => a | b => a }",
            UnboundValue,
            "a",
        ),
    ] {
        for ways in WAYS.into_iter().rev() {
            assert_eq!(
                new_values(&mut side, text, ways),
                Verdict::Rejected,
                "{text}"
            );
            assert_eq!(old_values(text), Verdict::Rejected, "{text}");
        }
        let (arena, _) = parsed(text);
        let error = side.worker.w.error.expect("a named error");
        let found = (error.kind, written(&arena, text, error.loc));
        assert_eq!(found, (kind, place), "{text}");
    }
}

/// Warning 21 looks at the body of a `try` and at the first case written; a
/// `finally` that throws has none.
#[test]
fn handlers_warn_where_ocaml_does() {
    for (text, warnings) in [
        ("let f = () => try 1 finally { assert(false) }", &[][..]),
        (
            "let f = g => { try g() catch { | _ => assert(false) }; 1 }",
            &[][..],
        ),
        (
            "let f = () => { try assert(false) catch { | _ => assert(false) }; 1 }",
            &[(21, "assert(false)")][..],
        ),
        (
            "let f = () => { try assert(false) finally { () }; 1 }",
            &[(21, "assert(false)")][..],
        ),
        (
            "let f = () => { switch 1 { | _ => assert(false) | exception _ => assert(false) }; 1 }",
            &[(21, "assert(false)")][..],
        ),
    ] {
        assert_eq!(warnings_of(text), owned(warnings), "{text}");
    }
}

/// The rows the checks at the end of the unit and the backend read: the values,
/// then the row that says where the exceptions start, then those. Wrong body: the
/// rows in the order written.
#[test]
fn the_cases_of_exceptions_come_after_the_values() {
    let mut side = NewSide::new();
    let mut walk = |text: &str| {
        side.worker.reset();
        let (arena, structure) = parsed(text);
        let result = side
            .worker
            .walk(&unit_of(&arena, &structure), &mut side.units);
        assert_eq!(result, Ok(()), "{text}");
        let w = &side.worker.w;
        let rows: Vec<(String, u32)> = w
            .cases
            .iter()
            .map(|case| match case.loc {
                u32::MAX => ("exceptions".to_string(), case.pat),
                loc => (written(&arena, text, loc).to_string(), 0),
            })
            .collect();
        let delayed: Vec<(u32, u32)> = w.delayed.iter().map(|row| (row.first, row.len)).collect();
        (rows, delayed)
    };
    let row = |text: &str| (text.to_string(), 0);
    let (rows, _) = walk(
        "let f = g => switch g() { | exception Not_found => \"\" | 1 => \"a\" | exception Failure(s) => s | _ => \"b\" }",
    );
    let exceptions = ("exceptions".to_string(), 3);
    assert_eq!(
        rows,
        [
            row("1"),
            row("_"),
            exceptions,
            row("Not_found"),
            row("Failure(s)")
        ]
    );
    // Nobody asks of handlers whether they are all: only whether each is needed.
    let text = "let f = g => try g() catch { | Not_found => 1 | _ => 2 }";
    let (rows, delayed) = walk(text);
    assert_eq!(
        (rows, delayed),
        (vec![row("Not_found"), row("_")], vec![(0, 2)])
    );
    let (rows, delayed) = walk("let f = g => try g() catch { | _ => 2 }");
    assert_eq!((rows, delayed), (vec![row("_")], vec![]));
}

/// The unit `async` and `await` look up.
fn promise_unit() -> Library {
    Library::new(&[("Primitive_promise", PROMISES)])
}

/// `async` functions and `await`: accepted, with the types today's checker gives.
#[test]
fn promises_are_accepted() {
    let library = promise_unit();
    let mut side = library.worker();
    for text in [
        "let f = async () => 1",
        "let f = async x => x\nlet a = f(1)\nlet b = f(\"\")",
        "let f = async (x, y) => (y, x)",
        "let f = async p => await p",
        "let f = async p => switch await p { | 1 => 2 | _ => 3 }",
        "let f = async p => { let x = await p; let _ = p; (x, p) }",
        "let f = async p => { await p; 1 }",
        "let f = async p => { let _ = await p; await p }",
        "let f = async p => await (await p)",
        "let f = async () => { await (async () => ())(); 1 }",
        "let g = async () => 1\nlet f = async () => [await g(), 1]",
        "type r = {g: int => promise<int>}\nlet a = {g: async x => x}",
        "type p = promise<int>\ntype r = {g: int => p}\nlet a = {g: async x => x}",
        "type a = {y: int}\ntype b = {y: string}\ntype r = {g: int => promise<a>}\nlet c = {g: async x => {y: x}}",
        "type a = {y: int}\ntype b = {y: string}\ntype r = {g: promise<a>, h: a}\nlet f = async r => [await r.g, {y: 1}]",
        "let f = async x => async y => (x, y)",
        "let f = async x => { let g = async () => x; await g() }",
        "let f = g => g(async x => x)",
        "let f = (async x => x)(1)",
        "let f = async c => while c { await (async () => ())() }",
        "let f = async c => { while await c { () } }",
        "let f = async p => switch await p { | Some(x) => x | None => 0 }",
        "let f = async p => try await p catch { | Failure(s) => s | _ => \"\" }",
        "let f = async p => `a${await p}`",
        "let f = async p => assert(await p)",
        "let f = async p => if await p { 1 } else { 2 }",
        "let f = async p => await p(1)",
        "let f = async p => [await p, 1]",
        "let f = async (p, k) => { k(await p); 1 }",
        "type r = {g: 'a. 'a => promise<'a>}\nlet a = {g: async x => x}\nlet b = (a.g(1), a.g(\"\"))",
        "type r = {y: int}\nlet f = async ({y: x}) => x",
        "let f = async (Some(x)) => x",
        "let f = async () => assert(false)",
        "let f = async a => for await x of a { let _ = [x, 1] }",
        "let f = async (a, k) => { for await x of a { await k(x) }; a }",
        "let f = async p => { let g = x => { let _ = x; p }; await g(1) }",
        "let f = async p => { exception E(int); let _ = E(1); await p }",
        "let f = async p => (await p, await p)\nlet a = f((async () => 1)())",
        "type t<'a> = promise<'a>\ntype r<'a> = {p: t<'a>}\nlet f = async r => await r.p",
        "let f = async p => { let x = {await p}; x }",
        "let f = async p => (await p)(1, 2)",
        "type r = {p: promise<int>, s: string}\nlet f = async r => { let {s, p} = r; let x = await p; (x, s) }",
    ] {
        let old = match old_judge_in(&library.registry, text) {
            Verdict::Accepted(signature) => Verdict::Accepted(values_of(&signature)),
            other => panic!("{text}: {other:?}"),
        };
        for ways in WAYS.into_iter().rev() {
            assert_eq!(new_values(&mut side, text, ways), old, "{text} {ways:?}");
        }
    }
}

/// The kind of the first error and the text of its place. Wrong bodies: a clash of
/// the promise at the whole function or after the body, and one of an `await` at the
/// whole `await`.
#[test]
fn the_errors_of_promises_have_ocamls_place() {
    use super::walk::ErrorKind::*;
    let library = promise_unit();
    let mut side = library.worker();
    for (text, kind, place) in [
        ("let f = async () => await 1", ExprTypeClash, "1"),
        // `for await` takes an `asyncIterable` only, `for .. of` an array too.
        (
            "let f = async () => for await x of [1] { let _ = x }",
            ExprTypeClash,
            "[1]",
        ),
        (
            "let f = async (a: array<int>) => for await x of a { let _ = x }",
            ExprTypeClash,
            "a",
        ),
        (
            "let g = async () => 1\nlet f = async () => { let x = await g(); [x, \"\"] }",
            ExprTypeClash,
            "\"\"",
        ),
        (
            "type r = {g: int => int}\nlet a = {g: async x => nope}",
            ExprTypeClash,
            "x",
        ),
        (
            "type r = {g: int => int}\nlet a = {g: async x => x}",
            ExprTypeClash,
            "x",
        ),
        (
            "type r = {g: int => promise<string>}\nlet a = {g: async x => x}",
            ExprTypeClash,
            "x",
        ),
        (
            "let f = async p => try await p catch { | _ => 1 } finally { () }\nlet g = async () => await f((async () => \"\")())",
            ExprTypeClash,
            "() => \"\")()",
        ),
        (
            "let f = async () => (x => x)\nlet g = async () => { let h = await f(); (h(1), h(\"\")) }",
            ExprTypeClash,
            "\"\"",
        ),
        (
            "type r = {g: 'a. 'a => promise<'a>}\nlet a = {g: async x => 1}",
            LessGeneral,
            "x => 1",
        ),
        ("let f = async ({y: x}) => x", UnboundLabel, "y"),
        (
            "let f = async (x, y) => [x, y]\nlet a = f(1, \"\")",
            ExprTypeClash,
            "\"\"",
        ),
        ("let f = async p => [p, await p]", ExprTypeClash, "p"),
        // An `await` stands where its operand does, here and in the parts of others.
        (
            "let f = async (p: promise<int>) => { await p; 1 }",
            ExprTypeClash,
            "p",
        ),
        (
            "let f = async (p: promise<promise<int>>) => { await (await p); 1 }",
            ExprTypeClash,
            "p",
        ),
        (
            "let f = async (p: promise<int>) => for x of await p { let _ = x }",
            ExprTypeClash,
            "p",
        ),
        (
            "let f = async p => await p\nlet a = f(1)",
            ExprTypeClash,
            "1",
        ),
        (
            "type t\ntype r = {p: t}\nlet f = async r => await r.p",
            ExprTypeClash,
            "r.p",
        ),
        (
            "let f = c => c ? async () => 1 : async () => \"\"",
            ExprTypeClash,
            "\"\"",
        ),
        (
            "let f = c => c ? async () => 1 : () => 1",
            ExprTypeClash,
            "1",
        ),
    ] {
        for ways in WAYS.into_iter().rev() {
            assert_eq!(
                new_values(&mut side, text, ways),
                Verdict::Rejected,
                "{text}"
            );
        }
        let old = old_judge_in(&library.registry, text);
        assert_eq!(old, Verdict::Rejected, "{text}");
        let (arena, _) = parsed(text);
        let error = side.worker.w.error.expect("a named error");
        let found = (error.kind, written(&arena, text, error.loc));
        assert_eq!(found, (kind, place), "{text}");
    }
}

/// Warning 21 of an `await` is at its operand. Wrong bodies: at the whole `await`, and
/// at the first case of a `switch` on `true` and `false`.
#[test]
fn an_await_that_does_not_return_is_named_at_its_operand() {
    let library = promise_unit();
    for (text, place) in [
        (
            "let f = async p => { await assert(false); let _ = p; 1 }",
            "assert(false)",
        ),
        (
            "let f = async () => { await (await assert(false)); 1 }",
            "assert(false)",
        ),
        (
            "external boom: unit => promise<'a> = \"boom\"\nlet f = async b => { switch b { | false => assert(false) | true => await boom() }; 1 }",
            "boom()",
        ),
    ] {
        assert_eq!(
            warnings_in(&mut library.worker(), text),
            owned(&[(21, place)]),
            "{text}"
        );
    }
}

/// `Primitive_promise.unsafe_async(e)` in the source has its type before `e` is typed, as
/// OCaml's checker does for the call it makes itself (compiler/ml/typecore.ml:2816). OCaml's
/// verdicts and places. An alias of the unit makes it a call like any other. Wrong bodies:
/// the argument first; the rule for an alias too; not for an open, or a partial call.
#[test]
fn a_written_async_call_has_its_type_before_its_argument() {
    use super::walk::ErrorKind::*;
    const TYPES: &str = "type r = {x: int}\ntype s = {x: string}\ntype p = {p: promise<r>}
type n = {n: int}\ntype i = {i: promise<int>}\n";
    let library = Library::new(&[
        ("Primitive_promise", PROMISES),
        ("Again", "module P = Primitive_promise\n"),
    ]);
    let mut side = library.worker();
    for (text, error) in [
        ("let f = {p: Primitive_promise.unsafe_async({x: 1})}", None),
        (
            "open Primitive_promise\nlet f = {p: unsafe_async({x: 1})}",
            None,
        ),
        ("let f = Primitive_promise.unsafe_async({x: \"\"})", None),
        (
            "let f = {p: Again.P.unsafe_async({x: 1})}",
            Some((ExprTypeClash, "1")),
        ),
        (
            "open Again.P\nlet f = {p: unsafe_async({x: 1})}",
            Some((ExprTypeClash, "1")),
        ),
        (
            "let f = {i: Primitive_promise.unsafe_async(\"\")}",
            Some((ExprTypeClash, "\"\"")),
        ),
        (
            "open Primitive_promise\nlet f = {i: unsafe_async(\"\")}",
            Some((ExprTypeClash, "\"\"")),
        ),
        (
            "let f = {i: Again.P.unsafe_async(\"\")}",
            Some((ExprTypeClash, "Again.P.unsafe_async(\"\")")),
        ),
        (
            "let f = {n: Primitive_promise.unsafe_async(nope)}",
            Some((ExprTypeClash, "Primitive_promise.unsafe_async(nope)")),
        ),
        (
            "let f = {n: Primitive_promise.unsafe_async(nope, ...)}",
            Some((ExprTypeClash, "Primitive_promise.unsafe_async(nope, ...)")),
        ),
        (
            "let f = {n: Again.P.unsafe_async(nope)}",
            Some((UnboundValue, "nope")),
        ),
        (
            "let f = {n: Primitive_promise.unsafe_async(1, 2)}",
            Some((UncurriedArityMismatch, "Primitive_promise.unsafe_async")),
        ),
        (
            "let f = {n: Primitive_promise.unsafe_await(Primitive_promise.unsafe_async(\"\"))}",
            Some((
                ExprTypeClash,
                "Primitive_promise.unsafe_await(Primitive_promise.unsafe_async(\"\"))",
            )),
        ),
    ] {
        // `open` itself is not built: the unit is compiled with an `-open`.
        let (opens, text) = match text
            .strip_prefix("open ")
            .and_then(|text| text.split_once('\n'))
        {
            Some((module, text)) => (vec![module.to_string()], text),
            None => (Vec::new(), text),
        };
        let text = &format!("{TYPES}{text}");
        let old = old_values_in(&library.registry, &opens, text);
        assert_eq!(old == Verdict::Rejected, error.is_some(), "{text}");
        for ways in WAYS.into_iter().rev() {
            let new = new_values_opening(&mut side, &opens, text, ways);
            assert_eq!(new, old, "{text} {ways:?}");
        }
        if let Some(error) = error {
            let (arena, _) = parsed(text);
            let found = side.worker.w.error.expect("a named error");
            let found = (found.kind, written(&arena, text, found.loc));
            assert_eq!(found, error, "{text}");
        }
    }
}

/// Without the unit there is no such module, at the first parameter of the function and
/// at the operand of `await`.
#[test]
fn a_promise_needs_the_unit_of_the_runtime() {
    let mut side = NewSide::new();
    for (text, place) in [
        ("let f = async x => 1", "x"),
        ("let f = async (x, y) => Nope", "x"),
    ] {
        assert_eq!(old_values(text), Verdict::Rejected, "{text}");
        assert_eq!(new_values(&mut side, text, WAYS[0]), Verdict::Rejected);
        let (arena, _) = parsed(text);
        let error = side.worker.w.error.expect("a named error");
        let found = (error.kind, written(&arena, text, error.loc));
        assert_eq!(found, (super::walk::ErrorKind::UnboundModule, place));
    }
}

#[test]
fn promises_are_linear() {
    let library = promise_unit();
    let list = &library.segments;
    linear_among(
        list,
        "`await` one after the other",
        |n| format!("let f = async p => {{ {} 1 }}", "await p; ".repeat(n)),
        60,
    );
    linear_among(
        list,
        "`await` of `await`",
        |n| {
            format!(
                "let f = async p => {}p{}",
                "await (".repeat(n),
                ")".repeat(n)
            )
        },
        40,
    );
    linear_among(
        list,
        "nested `async` functions",
        |n| format!("let f = {}1", "async () => ".repeat(n)),
        60,
    );
}

/// A text as the pass before the checker leaves it.
fn rewritten(text: &str) -> (ParseArena, Vec<StructureItem>) {
    let (mut arena, structure) = parsed(text);
    let structure = crate::binary_ast::ppx::rewrite_structure(&structure, &mut arena, true);
    (arena, structure.expect("nothing to refuse"))
}

/// `%raw` has any type, whatever module `J` there is; a program that writes what it
/// stands for has it too. Its code is a function or not: only the first is no
/// computation.
#[test]
fn raw_code_has_any_type() {
    let library = Library::new(&[("J", "let x = 1")]);
    let mut side = library.worker();
    for text in [
        "let x = %raw(\"1\")",
        "let x = %raw(\"1\")\nlet f = (g, h) => (g(x), h(x))\ntype r = {a: int, b: string}\nlet y = {a: x, b: x}",
        "type r = {a: int}\nlet x = {a: %raw(\"1\")}",
        "let f = %raw(\"function(a, b){ return a }\")\nlet y = (f(1, 2), f(\"\"))",
        "let f = x => { let y = %raw(\"x\"); [x, y] }\nlet a = f(1)\nlet b = f(\"\")",
        "let f = () => { %raw(\"x\"); 1 }",
        "let f = c => if c { 1 } else { %raw(\"x\") }",
        "let f = c => if %raw(\"c\") { 1 } else { 2 }",
        "let x = [%raw(\"1\"), 1, %raw(\"2\")]",
        "let f = {let g = %raw(\"1\"); (g(1), g(\"\"))}",
        "let f = () => while true { %raw(\"x\") }",
        "let f = x => %raw(\"x\")(x)",
        "type r = {f: array<int>}\nlet x = {f: %raw(\"[]\")}",
        "let x = switch %raw(\"1\") { | 1 => 2 | _ => 3 }",
        "type r = {g: 'a. 'a => 'a}\nlet x = {g: %raw(\"x => x\")}",
        "let f = x => { let g = %raw(\"(a) => a\"); (g(x), g(1)) }",
        "let f = {\n  module J = {external unsafe_expr: _ => _ = \"#raw_expr\"}\n  J.unsafe_expr(\"1\")\n}\nlet g = [f, 1]\nlet h = [f, \"\"]",
        "let f = {\n  module Q = {external run: _ => _ = \"#raw_expr\"}\n  Q.run(\"1\")\n}\nlet g = [f, 1]\nlet h = [f, \"\"]",
        "let p = (%raw(\"function(){}\"), x => x)\nlet a = switch p { | (_, f) => f(1) }\nlet b = switch p { | (_, f) => f(\"\") }",
    ] {
        let old = old_values(text);
        assert!(matches!(old, Verdict::Accepted(_)), "{text}: {old:?}");
        for ways in WAYS.into_iter().rev() {
            let (arena, structure) = rewritten(text);
            let new = new_values_of(&mut side, &unit_of(&arena, &structure), ways);
            assert_eq!(new, old, "{text} {ways:?}");
        }
    }
    for text in [
        "let p = (%raw(\"1\"), x => x)\nlet a = switch p { | (_, f) => f(1) }\nlet b = switch p { | (_, f) => f(\"\") }",
        "let x = [%raw(\"function(){}\")]\nlet y = (x, x)",
    ] {
        let (arena, structure) = rewritten(text);
        let new = new_values_of(&mut side, &unit_of(&arena, &structure), WAYS[0]);
        assert_eq!(
            (new, old_values(text)),
            (Verdict::Rejected, Verdict::Rejected)
        );
    }
}

/// What looks like the code of a `%raw` is an ordinary `let module`, with the verdict and
/// types of today's checker. Wrong bodies: no more than the primitive is asked for; the
/// body is not.
#[test]
fn a_module_like_that_of_raw_code_is_none() {
    let raw = "external unsafe_expr: _ => _ = \"#raw_expr\"";
    let own = "external other: int => int = \"%identity\"";
    let mut side = NewSide::new();
    for (module, body) in [
        (format!("{raw}; {own}"), "J.unsafe_expr(\"1\")"),
        (format!("{own}; {raw}"), "J.unsafe_expr(\"1\")"),
        (own.replace("other", "unsafe_expr"), "J.unsafe_expr(\"1\")"),
        (
            raw.replace("_ => _", "string => int"),
            "J.unsafe_expr(\"1\")",
        ),
        (raw.replace("_ => _", "'a => 'a"), "J.unsafe_expr(\"1\")"),
        (
            raw.replace("_ => _", "(~x: _) => _"),
            "J.unsafe_expr(\"1\")",
        ),
        (raw.into(), "J.unsafe_expr(1)"),
        (raw.into(), "K.unsafe_expr(\"1\")"),
        (raw.into(), "J.other(\"1\")"),
        (raw.into(), "J.unsafe_expr"),
        (raw.into(), "[J.unsafe_expr(\"1\")]"),
    ] {
        let text = format!("let f = {{\n  module J = {{{module}}}\n  {body}\n}}");
        let new = new_values(&mut side, &text, WAYS[0]);
        assert_eq!(new, old_values(&text), "{text}");
    }
    // The checker does not see `%raw` itself.
    for text in ["let x = %raw(\"1\")", "let x = %todo"] {
        assert_eq!(new_values(&mut side, text, WAYS[0]), Verdict::Rejected);
        let error = side.worker.w.error.expect("a named error");
        assert_eq!(error.kind, super::walk::ErrorKind::Uninterpreted, "{text}");
    }
}

/// The handlers of a `try` see the type of its body at the level of the `try`
/// (compiler/ml/typecore.ml:2909-2914): a `let` in one does not generalize it.
/// Verdicts of OCaml. The lowering in `Walker::resume_try` shows in none of them
/// (CHECKER_REWRITE.md 10.22 says why).
#[test]
fn a_handler_does_not_generalize_the_type_of_the_body() {
    let mut side = NewSide::new();
    for (text, accepted) in [
        (
            "let v = try (y => y) catch { | _ => z => {let h = () => z; let _ = (h(): int); h()} }",
            true,
        ),
        (
            "let v = try (y => y) catch { | _ => z => {let h = () => z; let _ = (h(): int); let _ = (h(): string); z} }",
            false,
        ),
        (
            "let v = try ((y => y), 1) catch { | _ => (z => {let h = () => z; let _ = (h(): int); let _ = (h(): string); z}, 2) }",
            false,
        ),
        (
            "let v = switch try (y => y) catch { | _ => z => z } { | f => (f(1), f(\"a\")) }",
            false,
        ),
        (
            "let v = {let f = try (y => y) catch { | _ => z => z }; (f(1), f(\"a\"))}",
            false,
        ),
        (
            "let v = switch try (_ => list{}) catch { | _ => _ => list{} } { | f => ((f(1): list<int>), (f(1): list<string>)) }",
            true,
        ),
    ] {
        for ways in WAYS {
            let new = new_values(&mut side, text, ways);
            assert_eq!(new, old_values(text), "{text}");
            assert_eq!(matches!(new, Verdict::Accepted(_)), accepted, "{text}");
        }
    }
}

/// `Rec_check` (compiler/ml/rec_check.ml:170-326) of the small constructs. OCaml's
/// verdicts; the types are today's checker's too. Wrong bodies: the body of a loop
/// inspected; the text of a template inspected; a dict or a spread that only guards;
/// the guard of a handler or of an `exception` case looked at; `finally` not; a `try`
/// whose size is known; the result of an `async` function approximated.
#[test]
fn small_constructs_in_a_recursive_binding_have_their_verdict() {
    let library = promise_unit();
    let mut side = library.worker();
    for (text, accepted) in [
        ("let rec f = x => {while f(x) { () }; true}", true),
        ("let rec x = {while x { () }; true}", false),
        ("let rec x = {while true { let _ = x }; true}", true),
        (
            "let rec x = {for i in 0 to 1 { let _ = x }; {next: None}}",
            true,
        ),
        ("let rec x = {for i in x to 1 { () }; 1}", false),
        ("let rec x = {for i in 0 to x { () }; 1}", false),
        (
            "let rec x = {for v of [x] { let _ = v }; {next: None}}",
            false,
        ),
        (
            "let rec x = {for v of [1] { let _ = x }; {next: None}}",
            true,
        ),
        ("let rec x = while true { let _ = x }", true),
        ("let rec x = `a${x}`", false),
        ("let rec x = `a`", true),
        ("let rec x = {let y = `a${x}`; y}", true),
        ("let rec x = {let s = `a${x.name}`; {name: s}}", false),
        ("let rec d = dict{\"a\": 1}", true),
        ("let rec d = dict{\"a\": () => d}", false),
        ("let rec d = dict{\"a\": 1, ...d}", false),
        ("let rec x = {let d = dict{\"a\": x}; {next: None}}", false),
        ("let rec x = [1, ...x]", false),
        ("let rec x = list{1, ...x}", true),
        ("let rec x = list{...x, 1}", false),
        ("let rec x = list{...list{1}, 2}", true),
        ("let rec x = [...[1], 2]", true),
        ("let rec x = {let y = [...[x]]; {next: None}}", false),
        ("let rec x = assert(x)", false),
        ("let rec x = assert(true)", true),
        ("let rec x = {let _ = () => assert(x); true}", true),
        ("let rec x = {exception E; {next: Some(x)}}", true),
        ("let rec x = {exception E; x}", false),
        // What a `finally` ends in is not the value of the `try`. Wrong body: its
        // context as that of the body (`Context::SAME`), which refuses this.
        (
            "let rec x = {let y = try () catch { | _ => () } finally {x}; y}",
            true,
        ),
        (
            "let rec x = {let y = try (x) catch { | _ => () }; y}",
            false,
        ),
        ("let rec x = {let y = try () catch { | _ => x }; y}", false),
        ("let rec x = {exception E; {next: None}}", true),
        // What is below decides whether the size is known (`is_dynamic`).
        (
            "let rec x = {exception E; true ? list{1, ...x} : list{}}",
            false,
        ),
        (
            "let rec x = try {next: Some(x)} catch { | _ => {next: None} }",
            false,
        ),
        (
            "let rec x = try {next: None} catch { | _ => {next: Some(x)} }",
            false,
        ),
        (
            "let rec x = try {next: None} catch { | _ => {next: None} }",
            true,
        ),
        (
            "let rec x = switch 1 { | 1 => {next: None} | _ => {next: None} | exception _ => {next: Some(x)} }",
            false,
        ),
        (
            "let rec x = switch 1 { | _ => {next: None} | exception _ => x }",
            false,
        ),
        (
            "let rec x = {let y = switch x { | {next} => next | exception _ => None }; {next: y}}",
            false,
        ),
        (
            "let rec x = switch dict{\"a\": () => x} { | dict{\"a\": f} => f | _ => () => 1 }",
            false,
        ),
        ("let rec f = z => await f(z)", false),
        ("let rec f = async z => await f(z)", true),
        // What an `async` function gives is not approximated
        // (compiler/ml/typecore.ml:2174-2247): it would be the tuple.
        ("let rec f = async (x: bool) => (x, 1)", true),
        (
            "let rec f = async x => {let _: promise<(int, int)> = f(x); (x, 1)}",
            true,
        ),
        (
            "let rec f = async x => {let _: (int, int) = f(x); (x, 1)}",
            false,
        ),
        ("let rec f = async z => f(z)", false),
        ("let rec x = {let y = async () => x; {next: None}}", true),
        (
            "let rec f = z => {let _ = a; (z: int)} and a = [...[f]]",
            false,
        ),
        (
            "let rec f = z => {let _ = a; (z: int)} and a = dict{\"k\": f}",
            false,
        ),
        (
            "let rec f = z => {let _ = a; (z: int)} and a = try f catch { | _ => f }",
            false,
        ),
    ] {
        let text = format!("type rec t = {{next: option<t>}}\ntype n = {{name: string}}\n{text}");
        for ways in WAYS {
            let new = new_values(&mut side, &text, ways);
            assert_eq!(new, old_values_in(&library.registry, &[], &text), "{text}");
            assert_eq!(matches!(new, Verdict::Accepted(_)), accepted, "{text}");
        }
    }
}

/// Dicts and literals with spreads, built and matched: accepted, with the types
/// today's checker gives.
#[test]
fn dicts_and_spreads_are_accepted() {
    let mut side = NewSide::new();
    for text in [
        "let f = d => switch d { | dict{\"a\": dict{\"a\": 1}} => 1 | _ => 0 }",
        "let f = d => switch d { | dict{\"a\": 1, \"\\x61\": 2} => 1 | _ => 0 }",
        "let f = d => switch d { | dict{\"a\": 1} | dict{\"b\": ?Some(1)} => 1 | _ => 0 }",
        "let f = d => switch d { | dict{\"a\": ?x} => x | _ => None }\nlet a = f(dict{\"a\": 1})\nlet b = f(dict{\"a\": \"\"})",
        "let f = d => switch d { | dict{} => 1 }\nlet a = f(dict{\"a\": 1})\nlet b = f(dict{\"a\": \"\"})",
        "let f = (dict{\"a\": x}) => x\nlet a = f(dict{\"a\": 1})",
        "let d = dict{\"a\": 1, \"a\": 2}",
        "type a = {y: int}\ntype b = {y: string}\ntype r = {k: dict<a>}\nlet e = r => dict{...r.k, \"a\": {y: 1}}",
        "type a = {y: int}\ntype b = {y: string}\ntype r = {k: array<a>}\nlet f = r => [...r.k, {y: 1}]",
        "let f = a => [...a]\nlet g = f([1])\nlet h = f([\"\"])",
        "let f = a => list{...a}\nlet g = f([1])",
        "let f = a => { let g = [...a]; g }\nlet b = (f([1]), f([\"\"]))",
        "type t = array<int>\ntype r = {k: t}\nlet f = r => {k: [...r.k, 1]}",
    ] {
        for ways in WAYS.into_iter().rev() {
            let new = new_values(&mut side, text, ways);
            assert_eq!(new, old_values(text), "{text} {ways:?}");
            assert!(matches!(new, Verdict::Accepted(_)), "{text}");
        }
    }
}

/// The kind of the first error and the text of its place. Wrong bodies: the key after
/// the patterns before it; the first of two equal keys; the expected type given to
/// the entries of a pattern; the parts of a literal with its spreads first; an empty
/// literal that is not expansive.
#[test]
fn the_errors_of_dicts_and_spreads_have_ocamls_place() {
    use super::walk::ErrorKind::*;
    let mut side = NewSide::new();
    for (text, kind, place) in [
        (
            "let f = d => switch d { | dict{\"a\": 1, \"a\": 2} => 1 | _ => 0 }",
            DictKeyMultiplyDefined,
            "\"a\"",
        ),
        (
            "let f = d => switch d { | dict{\"b\": 1, \"a\": 1, \"b\": 2, \"a\": 3} => 1 | _ => 0 }",
            DictKeyMultiplyDefined,
            "\"b\"",
        ),
        (
            "let f = d => switch d { | dict{\"a\": Nope, \"a\": 1} => 1 | _ => 0 }",
            DictKeyMultiplyDefined,
            "\"a\"",
        ),
        (
            "let f = d => switch d { | dict{\"a\": 1, \"b\": \"\"} => 1 | _ => 0 }",
            PatternTypeClash,
            "\"\"",
        ),
        (
            "let f = d => switch d { | dict{\"a\": x, \"b\": x} => 1 | _ => 0 }",
            MultiplyBoundVariable,
            "x",
        ),
        (
            "type r = {k: dict<int>}\nlet f = r => switch r.k { | dict{\"a\": \"\"} => 1 | _ => 0 }",
            PatternTypeClash,
            "dict{\"a\": \"\"}",
        ),
        (
            "type r = {k: int}\nlet f = r => switch r.k { | dict{\"a\": 1} => 1 | _ => 0 }",
            PatternTypeClash,
            "dict{\"a\": 1}",
        ),
        (
            "type a = {y: int}\ntype b = {y: string}\ntype r = {k: dict<a>}\nlet f = r => switch r.k { | dict{\"k\": {y: 1}} => 1 | _ => 0 }",
            PatternTypeClash,
            "1",
        ),
        (
            "type a = {y: int}\ntype b = {y: string}\ntype r = {k: dict<a>}\nlet f = r => switch r.k { | dict{\"k\": {y}} => y | _ => 0 }",
            PatternTypeClash,
            "dict{\"k\": {y}}",
        ),
        (
            "let f = d => switch d { | dict{\"a\": ?1} => 1 | _ => 0 }",
            PatternTypeClash,
            "1",
        ),
        (
            "let f = d => switch d { | dict{} => 1 }\nlet a = f([1])",
            ExprTypeClash,
            "[1]",
        ),
        (
            "let f = d => switch d { | dict{\"a\": 1} as x => x | y => y }\nlet g = f(dict{\"b\": \"\"})",
            ExprTypeClash,
            "\"\"",
        ),
        ("let d = dict{\"a\": 1, \"b\": \"\"}", ExprTypeClash, "\"\""),
        (
            "let e = d => dict{...d, \"b\": \"\"}\nlet g = e(dict{\"a\": 1})",
            ExprTypeClash,
            "1",
        ),
        (
            "let e = d => dict{\"b\": \"\", ...d}\nlet g = e(1)",
            ExprTypeClash,
            "1",
        ),
        (
            "type r = {k: int}\nlet e = r => dict{\"a\": 1, ...r.k}",
            ExprTypeClash,
            "r.k",
        ),
        (
            "type r = {k: dict<int>}\nlet e = r => {k: dict{\"a\": \"\", ...r.k}}",
            ExprTypeClash,
            "\"\"",
        ),
        (
            "type r = {k: int}\nlet e = r => {k: dict{\"a\": \"\"}}",
            ExprTypeClash,
            "dict{\"a\": \"\"}",
        ),
        (
            "type r = {k: dict<int>, l: dict<string>}\nlet e = r => {...r, k: dict{...r.l}}",
            ExprTypeClash,
            "r.l",
        ),
        (
            "type a = {y: int}\ntype b = {y: string}\ntype r = {k: dict<a>}\nlet e = r => dict{\"a\": {y: \"\"}, ...r.k}",
            ExprTypeClash,
            "r.k",
        ),
        (
            "let d = dict{}\nlet e = (dict{...d, \"a\": 1}, dict{...d, \"a\": \"\"})",
            ExprTypeClash,
            "\"\"",
        ),
        (
            "let f = () => { let d = dict{}; (dict{...d, \"a\": 1}, dict{...d, \"a\": \"\"}) }",
            ExprTypeClash,
            "\"\"",
        ),
        ("let f = a => [1, ...a, \"\"]", ExprTypeClash, "\"\""),
        (
            "type r = {k: array<string>}\nlet f = r => [1, ...r.k]",
            ExprTypeClash,
            "r.k",
        ),
        (
            "type r = {k: list<string>}\nlet f = r => list{1, ...r.k}",
            ExprTypeClash,
            "r.k",
        ),
        (
            "type r = {k: list<string>}\nlet f = r => list{...r.k, 1}",
            ExprTypeClash,
            "1",
        ),
        (
            "let f = (a, b) => list{...a, 1, ...b, \"\"}",
            ExprTypeClash,
            "\"\"",
        ),
        (
            "type r = {k: int}\nlet f = r => [...r.k]",
            ExprTypeClash,
            "r.k",
        ),
        (
            "type r = {k: int}\nlet f = r => {k: [...[1], 1]}",
            ExprTypeClash,
            "[...[1], 1]",
        ),
        (
            "type r = {k: array<int>}\nlet f = r => {k: [...[\"\"], 1]}",
            ExprTypeClash,
            "\"\"",
        ),
        (
            "type r = {k: array<int>}\nlet f = r => {k: [...r.k, \"\"]}",
            ExprTypeClash,
            "\"\"",
        ),
        (
            "type a = {y: int}\ntype b = {y: string}\ntype r = {k: array<a>}\nlet f = r => [{y: \"\"}, ...r.k]",
            ExprTypeClash,
            "r.k",
        ),
        (
            "let g = [...[], x => x]\nlet b = [g, [x => 1]]\nlet c = [g, [x => \"\"]]",
            ExprTypeClash,
            "\"\"",
        ),
        ("let f = a => [Nope, ...Nada]", UnboundConstructor, "Nope"),
        ("let f = a => [...Nada, Nope]", UnboundConstructor, "Nada"),
        (
            "let f = a => list{Nope, 1, ...a}",
            UnboundConstructor,
            "Nope",
        ),
    ] {
        for ways in WAYS.into_iter().rev() {
            let new = new_values(&mut side, text, ways);
            assert_eq!(new, Verdict::Rejected, "{text}");
            assert_eq!(old_values(text), Verdict::Rejected, "{text}");
        }
        let (arena, _) = parsed(text);
        let error = side.worker.w.error.expect("a named error");
        let found = (error.kind, written(&arena, text, error.loc));
        assert_eq!(found, (kind, place), "{text}");
    }
    // A private name of an array is no array. The unit's own decline before R6f.
    let library = Library::new(&[("Dep", "type t = private array<int>\n")]);
    let mut other = library.worker();
    let text = "type r = {k: Dep.t}\nlet f = r => [...r.k]";
    assert_eq!(
        old_values_in(&library.registry, &[], text),
        Verdict::Rejected
    );
    assert_eq!(new_values(&mut other, text, WAYS[0]), Verdict::Rejected);
    let (arena, _) = parsed(text);
    let error = other.worker.w.error.expect("a named error");
    assert_eq!(error.kind, ExprTypeClash);
    assert_eq!(written(&arena, text, error.loc), "r.k");
    // Two equal keys: the one written second, of the keys the first that is.
    let text =
        "let f = d => switch d { | dict{\"b\": 1, \"a\": 1, \"b\": 2, \"a\": 3} => 1 | _ => 0 }";
    assert_eq!(new_values(&mut side, text, WAYS[0]), Verdict::Rejected);
    let (arena, _) = parsed(text);
    let loc = LocIdx(side.worker.w.error.expect("a named error").loc);
    let second = text.rfind("\"b\"").expect("a key");
    assert_eq!(arena.loc_start(loc).cnum as usize, second);
}

/// The same warnings of a whole unit, in OCaml's order: the case, the missing case
/// before warning 8, and the case once more. A place is that of the case or none; the
/// second warning 3 at the case is left out (CHECKER_DEPARTURES.md, N-4).
#[test]
fn a_match_warns_as_often_as_ocaml() {
    let f = "let f = x => switch x { | G => 1 | F(\"a\") => 2 }";
    for (text, warnings) in [
        (
            format!("type e = | @warn_on_literal_pattern F(string) | G\n{f}"),
            &[(52, Some("\"a\"")), (52, None), (8, None), (52, None)][..],
        ),
        (
            format!("type e = | @deprecated(\"no\") F(string) | G\n{f}"),
            &[(3, Some("F(\"a\")")), (3, None), (8, None)][..],
        ),
        (
            "let f = x => switch x { | None => 1 | Some(Failure(\"a\")) => 2 }".to_string(),
            &[(52, Some("\"a\"")), (52, None), (8, None), (52, None)][..],
        ),
    ] {
        let (arena, structure) = parsed(&text);
        let mut side = NewSide::new();
        let unit = unit_of(&arena, &structure);
        assert_eq!(side.worker.walk(&unit, &mut side.units), Ok(()), "{text}");
        let rows = side.worker.scopes.warnings.iter();
        let found = rows.filter_map(|row| match row.kind {
            WarningKind::Match => Some((8, None)),
            WarningKind::DeprecatedMember | WarningKind::FragileLiteral => {
                let number = match row.kind {
                    WarningKind::DeprecatedMember => 3,
                    _ => 52,
                };
                let place = (row.loc != NONE).then(|| written(&arena, &text, row.loc));
                Some((number, place))
            }
            _ => None,
        });
        assert_eq!(found.collect::<Vec<_>>(), warnings, "{text}");
    }
}

/// Typing a case again warns again (decision 139): warnings 3 and 52 of the pattern of
/// the last case but one. A place only for the pattern itself, the case's. Wrong
/// bodies: no second warning; the place of the source for a part.
#[test]
fn a_case_typed_again_warns_again() {
    const T: &str = "type t = A | @deprecated(\"no\") B(int) | C\n";
    for (text, warnings) in [
        (
            "let f = x => switch x { | A => 0 | B(1) => 1 | _ => 2 }",
            &[][..],
        ),
        (
            "let f = x => switch x { | A => 0 | B(1) as y => {let _ = y; 1} | _ => 2 }",
            &[][..],
        ),
        (
            "let f = x => switch x { | None => 0 | Some(B(1)) => 1 | _ => 2 }",
            &[(3, "none")][..],
        ),
        // The first side that can be is enough.
        (
            "let f = x => switch x { | A => 0 | B(1) | B(2) => 1 | _ => 2 }",
            &[(3, "none")][..],
        ),
        (
            "let f = x => switch x { | A => 0 | C => 1 | _ => 2 }",
            &[][..],
        ),
        (
            "let f = x => switch x { | Failure(\"y\") => 0 | Failure(\"x\") => 1 | _ => 2 }",
            &[(52, "none")][..],
        ),
        (
            "let f = x => switch x { | Failure(\"y\") => 0 | Failure(_) => 1 | _ => 2 }",
            &[][..],
        ),
        (
            "let f = x => switch x { | (0, _) => 0 | (1, Failure(\"x\")) => 1 | _ => 2 }",
            &[(52, "none")][..],
        ),
        // `check_partial` asks this of a dict; `check_unused` makes it a `_` first.
        (
            "let f = x => switch x { | None => 0 | Some(dict{\"a\": B(1), \"b\": ?Some(B(2))}) => 1 | _ => 2 }",
            &[(3, "none"), (3, "none")][..],
        ),
    ] {
        let text = format!("{T}{text}");
        let (arena, structure) = parsed(&text);
        let mut side = NewSide::new();
        let result = side
            .worker
            .walk(&unit_of(&arena, &structure), &mut side.units);
        assert_eq!(result, Ok(()), "{text}");
        let Worker {
            c,
            scopes,
            decls,
            st,
            w,
            ..
        } = &mut side.worker;
        scopes.warnings.clear();
        let case = w.cases[w.cases.len() - 2];
        let annot = Annot {
            c,
            scopes,
            arena: &arena,
            st,
            units: &mut side.units,
        };
        let mut walker = Walker {
            annot,
            decls,
            w,
            unit: Items::Implementation(&structure),
            item: crate::tc::unit::Item::Nothing,
        };
        let expected = walker.w.pats.rows[case.pat as usize].ty;
        let expected = walker.instance_of(expected);
        let mode = PossibleMode::SplitOr;
        // The root is the pattern under its `as`, as the check makes it.
        let mut pat = case.pat;
        while walker.w.pats.rows[pat as usize].kind == PatKind::Alias {
            pat = walker.w.pats.rows[pat as usize].first;
        }
        let possible = walker.possible(pat, expected, 5, mode);
        assert!(matches!(possible, Ok(Some(_))), "{text}: {possible:?}");
        let found: Vec<(u32, &str)> = side
            .worker
            .scopes
            .warnings
            .iter()
            .map(|warning| {
                let number = match warning.kind {
                    WarningKind::DeprecatedMember => 3,
                    WarningKind::FragileLiteral => 52,
                    kind => panic!("{text}: {kind:?}"),
                };
                let place = match warning.loc {
                    loc if loc == case.loc => "the case",
                    NONE => "none",
                    _ => "another",
                };
                (number, place)
            })
            .collect();
        assert_eq!(found, warnings, "{text}");
    }
}

#[test]
fn dicts_and_spreads_are_linear() {
    let lines = |n: usize, line: &dyn Fn(usize) -> String| (0..n).map(line).collect::<String>();
    linear(
        "entries of a dict",
        |n| {
            format!(
                "let f = d => dict{{{}}}",
                lines(n, &|i| format!("\"k{i}\": {i}, ...d, "))
            )
        },
        30,
    );
    linear(
        "elements between spreads",
        |n| format!("let f = a => [{}]", "1, ...a, ".repeat(n)),
        30,
    );
    linear(
        "nested spreads",
        |n| format!("let f = a => {}a{}", "list{1, ...".repeat(n), "}".repeat(n)),
        30,
    );
    linear(
        "entries of a dict pattern",
        |n| {
            let entries = lines(n, &|i| format!("\"k{}\": 1, ", n - i));
            format!("let f = d => switch d {{ | dict{{{entries}}} => 1 | _ => 0 }}")
        },
        40,
    );
}

/// The one shape that is not linear, as in OCaml: a dict pattern is unified with the
/// type it is matched with after its entries, and `deep_occur` and `occur` walk all
/// below it: one step a node and walk. The checks of the match add a multiple of n.
#[test]
fn nested_dict_patterns_cost_one_occurrence_walk_each() {
    for n in [100, 1_000] {
        let (open, close) = ("dict{\"a\": ".repeat(n), "}".repeat(n));
        let text = format!("let f = d => switch d {{ | {open}x{close} => x | _ => 0 }}");
        let steps = on_a_deep_stack(move || {
            let (arena, structure) = parsed(&text);
            let mut worker = Worker::new();
            steps::scope(|| {
                let unit = unit_of(&arena, &structure);
                let result = worker.check_unit(&unit, &mut Published::default());
                assert_eq!(result.map(drop), Ok(()));
            })
        });
        let n = n as u64;
        println!("dict patterns {n} deep: {steps} steps");
        assert!(steps <= n * n + 40 * n, "{n}: {steps}");
    }
}

/// Every binding is a new environment, and the first expansion in one forgets those
/// before it (`check_abbrev_env`, compiler/ml/ctype.ml:1163): `n` bindings that use the
/// same ten abbreviations expand them again, each through its whole chain.
#[test]
fn bindings_that_expand_the_same_abbreviations_are_linear() {
    fn unit(n: usize, depth: usize, parameter: bool) -> String {
        let (formal, actual, end) = match parameter {
            true => ("<'a>", "<int>", ("array<'a>", "array<int>")),
            false => ("", "", ("int", "int")),
        };
        let mut text = String::new();
        for at in 0..10 {
            text += &format!("type t{at}_0{formal} = {}\n", end.0);
            for link in 1..depth {
                text += &format!("type t{at}_{link}{formal} = t{at}_{}{formal}\n", link - 1);
            }
            text += &format!(
                "external p{at}: t{at}_{}{actual} = \"#undefined\"\n",
                depth - 1
            );
        }
        let uses: String = (0..10).map(|at| format!("(p{at}: {}), ", end.1)).collect();
        for at in 0..n {
            text += &format!("let v{at} = ({uses})\n");
        }
        text
    }
    linear("one step, no argument", |n| unit(n, 1, false), 380);
    linear("ten steps, no argument", |n| unit(n, 10, false), 1_280);
    linear("one step, an argument", |n| unit(n, 1, true), 660);
    linear("ten steps, an argument", |n| unit(n, 10, true), 3_190);
}

/// [`bindings_that_expand_the_same_abbreviations_are_linear`] for the parameters of a
/// function, which are one node at every use. An annotation forgets the expansions of
/// types without arguments by itself (compiler/ml/ctype.ml:542).
#[test]
fn uses_of_one_node_expand_it_again_in_each_binding() {
    fn unit(n: usize, depth: usize, parameter: bool) -> String {
        let (formal, actual, end) = match parameter {
            true => ("<'a>", "<int>", ("array<'a>", "array<int>")),
            false => ("", "", ("int", "int")),
        };
        let mut text = String::new();
        for at in 0..10 {
            text += &format!("type t{at}_0{formal} = {}\n", end.0);
            for link in 1..depth {
                text += &format!("type t{at}_{link}{formal} = t{at}_{}{formal}\n", link - 1);
            }
        }
        let taken: String = (0..10)
            .map(|at| format!("p{at}: t{at}_{}{actual}, ", depth - 1))
            .collect();
        let uses: String = (0..10).map(|at| format!("(p{at}: {}), ", end.1)).collect();
        text += &format!("let f = ({taken}) => {{\n");
        for at in 0..n {
            text += &format!("let v{at} = ({uses})\n");
        }
        text + "1}"
    }
    linear("one step, no argument", |n| unit(n, 1, false), 380);
    linear("ten steps, no argument", |n| unit(n, 10, false), 1_280);
    linear("one step, an argument", |n| unit(n, 1, true), 660);
    linear("ten steps, an argument", |n| unit(n, 10, true), 3_190);
}

/// `unify_exp_types_through_private` (compiler/ml/typecore.ml:464-480): the elements of a
/// private abbreviation of an iterable. Wrong body: it is not expanded.
#[test]
fn a_loop_goes_over_a_private_iterable() {
    let library = Library::new(&[
        ("Primitive_promise", PROMISES),
        (
            "Dep",
            "type it = private iterable<int>\ntype ait = private asyncIterable<int>",
        ),
    ]);
    let mut side = library.worker();
    for text in [
        "let f = (a: Dep.it) => for x of a { let _ = [x, 1] }",
        "let f = async (a: Dep.ait) => for await x of a { let _ = [x, 1] }",
    ] {
        let old = old_values_in(&library.registry, &[], text);
        assert!(matches!(old, Verdict::Accepted(_)), "{text}");
        assert_eq!(new_values(&mut side, text, WAYS[0]), old, "{text}");
    }
}

#[test]
fn handlers_are_linear() {
    let lines = |n: usize, line: &dyn Fn(usize) -> String| (0..n).map(line).collect::<String>();
    linear(
        "handlers of one `try`",
        |n| {
            let declared = lines(n, &|i| format!("exception E{i}(string)\n"));
            let cases = lines(n, &|i| format!("| E{i}(x) if p(x) => 1 "));
            format!("{declared}let f = (g, p) => try g() catch {{ {cases}}}")
        },
        160,
    );
    linear(
        "`try` in the body of a `try`",
        |n| {
            format!(
                "let f = g => {}g(){}",
                "try {".repeat(n),
                "} catch { | _ => 1 }".repeat(n)
            )
        },
        60,
    );
    linear(
        "`try` in a handler",
        |n| {
            format!(
                "let f = g => {}g(){}",
                "try 1 catch { | _ => ".repeat(n),
                "}".repeat(n)
            )
        },
        60,
    );
    linear(
        "`try` in a `finally`",
        |n| {
            format!(
                "let f = () => {}(){}",
                "try () finally {".repeat(n),
                "}".repeat(n)
            )
        },
        60,
    );
}

#[test]
fn exceptions_are_linear() {
    let lines = |n: usize, line: &dyn Fn(usize) -> String| (0..n).map(line).collect::<String>();
    linear(
        "exceptions declared, built and matched",
        |n| {
            let declared = lines(n, &|i| format!("exception E{i}(int)\nlet v{i} = E{i}(1)\n"));
            let cases = lines(n, &|i| format!("| E{i}(x) => x "));
            format!("{declared}let f = x => switch x {{ {cases}| _ => 0 }}")
        },
        200,
    );
    linear(
        "exceptions that are the one before",
        |n| {
            let declared = lines(n, &|i| format!("exception E{} = E{i}\n", i + 1));
            format!("exception E0(int)\n{declared}")
        },
        30,
    );
    // `E` is found at once where `exn` is expected, however many variants have an
    // `E` later.
    linear(
        "an exception below variants of its name",
        |n| {
            let variants = lines(n, &|i| format!("type t{i} = E\n"));
            let uses = "r.a = E; ".repeat(n);
            format!(
                "type r = {{mutable a: exn}}\nexception E\n{variants}let f = r => {{ {uses} () }}"
            )
        },
        120,
    );
    linear(
        "nested local exceptions",
        |n| {
            format!(
                "let f = () => {}(){}",
                "{exception E; let _ = E; ".repeat(n),
                "}".repeat(n)
            )
        },
        80,
    );
}

#[test]
fn small_constructs_are_linear() {
    let lines = |n: usize, line: &dyn Fn(usize) -> String| (0..n).map(line).collect::<String>();
    linear(
        "expansions, each in an environment of its own",
        |n| {
            format!(
                "type fn = int => list<int>\nlet f = (f: fn) => [{}]",
                "x => f(1), ".repeat(n)
            )
        },
        100,
    );
    linear(
        "statements",
        |n| format!("let f = () => {{ {} 1 }}", "(); ".repeat(n)),
        30,
    );
    linear(
        "nested statements",
        |n| format!("let f = () => {}(){}", "{".repeat(n), "; ()}".repeat(n)),
        40,
    );
    linear(
        "nested loops",
        |n| format!("let f = c => {}(){}", "while c {".repeat(n), "}".repeat(n)),
        40,
    );
    linear(
        "nested loops with an index",
        |n| {
            format!(
                "let f = c => {}(){}",
                "for i in 0 to c {".repeat(n),
                "}".repeat(n)
            )
        },
        60,
    );
    linear(
        "loops one after the other",
        |n| {
            format!(
                "let f = c => {{ {} }}",
                "for x of c { let _ = x }; ".repeat(n)
            )
        },
        90,
    );
    linear(
        "the last expression of a statement",
        |n| {
            format!(
                "let f = () => {{ {{ {} assert(false) }}; 1 }}",
                "(); ".repeat(n)
            )
        },
        40,
    );
    linear(
        "statements that do not return",
        |n| {
            format!(
                "let f = () => {}(){}",
                "{ assert(false); ".repeat(n),
                "}".repeat(n)
            )
        },
        40,
    );
    linear(
        "a `break` in braces",
        |n| {
            format!(
                "let f = c => while c {{ {}break{}; () }}",
                "{".repeat(n),
                "}".repeat(n)
            )
        },
        20,
    );
    linear(
        "values of a template",
        |n| format!("let f = s => `{}`", lines(n, &|_| "${s}".into())),
        20,
    );
    linear(
        "nested templates",
        |n| format!("let f = s => {}s{}", "`${".repeat(n), "}`".repeat(n)),
        20,
    );
    linear(
        "values of a tagged template",
        |n| format!("let f = t => t`{}`", lines(n, &|_| "${1}".into())),
        20,
    );
    linear(
        "nested `assert`",
        |n| format!("let f = c => {{ {} }}", "assert(c); ".repeat(n)),
        40,
    );
}

/// The arguments of an exception name types of another unit, which no group of types
/// before it has prepared. After `p` the drop of `'a` was read as a use that keeps it,
/// and the exception refused.
#[test]
fn an_exception_names_types_of_another_unit() {
    let mut both = Both::over(&[(
        "Aa",
        "type t<'a> = array<'a>\ntype drop<'a> = int\ntype pair<'a> = 'b constraint 'a = ('b, 'c)\n",
    )]);
    for before in [
        "",
        "type p<'y> = array<'y>\n",
        "type p<'y, 'z> = (array<'y>, 'z)\n",
        "type p<'y> = int\n",
    ] {
        for arguments in [
            "Aa.t<int>",
            "Aa.drop<'a> as 'a",
            "(int, Aa.drop<'a>) as 'a",
            "array<Aa.drop<array<'a>>> as 'a",
            "{\"y\": Aa.t<int>}",
            "[#a(Aa.t<int>)]",
            "Aa.pair<(int, string)>",
            "Aa.t<Aa.t<int>>, Aa.drop<int>",
        ] {
            for text in [
                format!("{before}exception E({arguments})\n"),
                format!("{before}let f = () => {{ exception E({arguments}); 1 }}\n"),
                format!(
                    "{before}module M = {{ type u<'a> = array<'a>\nexception E({arguments}) }}\n"
                ),
            ] {
                let today = both.today(&text, &[]);
                assert!(matches!(today, Answer::Values(_)), "{text}");
                for ways in WAYS {
                    assert_eq!(both.new_answer(&text, &[], ways), today, "{text}");
                }
            }
        }
        for (arguments, unbound) in [
            ("Aa.t<[> #a]>", true),
            ("Aa.drop<[> #a]>", true),
            ("Aa.t<'a>", false),
        ] {
            let text = format!("{before}exception E({arguments})\n");
            let today = both.today(&text, &[]);
            let Answer::Refused(report) = &today else {
                panic!("{text}")
            };
            assert_eq!(report.kind == "variable", unbound, "{text}");
            for ways in WAYS {
                assert_eq!(both.new_answer(&text, &[], ways), today, "{text}");
            }
        }
    }
}

/// Each exception prepares only the types entered since the one before.
#[test]
fn exceptions_that_name_types_are_linear() {
    let types: String = (0..10_000)
        .map(|at| format!("type t{at}<'a> = array<'a>\n"))
        .collect();
    let units = Library::new(&[("Aa", &types)]).segments;
    let of = |argument: fn(usize) -> String| {
        move |count: usize| -> String {
            (0..count)
                .map(|at| format!("exception E{at}({})\n", argument(at)))
                .collect()
        }
    };
    linear_among(
        &units,
        "one type each",
        of(|at| format!("Aa.t{at}<int>")),
        90,
    );
    linear_among(&units, "one type for all", of(|_| "Aa.t0<int>".into()), 60);
}

/// The group of types before an exception is closed: what one of them drops of its
/// arguments is not part of the exception.
#[test]
fn an_exception_names_types_of_the_group_before_it() {
    let mut both = Both::over(&[]);
    for text in [
        "type d<'a> = int\nexception E(d<'a> as 'a)",
        "type rec d<'a> = int and k<'a> = array<d<'a>>\nexception E(k<'a> as 'a)",
        "type d<'a> = int\nlet f = () => { exception E(d<'a> as 'a); 1 }",
        "module M = { type d<'a> = int\nexception E(d<'a> as 'a) }",
    ] {
        let today = both.today(text, &[]);
        assert!(matches!(today, Answer::Values(_)), "{text}");
        for ways in WAYS {
            assert_eq!(both.new_answer(text, &[], ways), today, "{text}");
        }
    }
}
