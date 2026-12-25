//! Tests of the small constructs of expressions (CHECKER_REWRITE.md 10.22, "R5b-6
//! as designed"). Every verdict, place and warning was OCaml's first.

use super::Stop;
use super::decl_oracle::{NewSide, Verdict, parsed, unit_of};
use super::scope::{ARMED_MATCH, BinderKind, WarningKind};
use super::walk_oracle::{WAYS, new_values, old_values};
use super::walk_tests::linear;
use crate::parse_arena::{LocIdx, ParseArena};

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
        for ways in WAYS {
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
        for ways in WAYS {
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
        let (arena, structure) = parsed(text);
        let mut side = NewSide::new();
        side.worker.w.assume_total = true;
        let result = side
            .worker
            .walk(&unit_of(&arena, &structure), &mut side.units);
        assert_eq!(result, Ok(()), "{text}");
        let scopes = &mut side.worker.scopes;
        for at in 0..scopes.armed.len() {
            // The walk checks a match.
            if scopes.armed[at] & ARMED_MATCH == 0 {
                scopes.finish_entry(scopes.armed[at]);
            }
        }
        let found: Vec<(u32, &str)> = scopes
            .warnings
            .iter()
            .filter_map(|warning| {
                let number = match warning.kind {
                    WarningKind::NonreturningStatement => 21,
                    WarningKind::Unused => {
                        if scopes.binders.kind[warning.a as usize] != BinderKind::Index {
                            return None;
                        }
                        35
                    }
                    _ => return None,
                };
                Some((number, written(&arena, text, warning.loc)))
            })
            .collect();
        assert_eq!(found, warnings, "{text}");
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
        let text = arena.push_string(segment.to_string());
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

#[test]
fn small_constructs_are_linear() {
    let lines = |n: usize, line: &dyn Fn(usize) -> String| (0..n).map(line).collect::<String>();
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
