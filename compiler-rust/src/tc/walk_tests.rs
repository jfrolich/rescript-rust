//! Tests of the walk over expressions (CHECKER_REWRITE.md 10.22).

use super::decl_oracle::{NewSide, Published, Verdict, parsed, unit_of};
use super::scope::WarningKind;
use super::unit::Worker;
use super::walk_oracle::{WAYS, Ways, generate, new_values, old_values, shrink, source};
use super::{Declined, Stop, steps};

/// Every seed alike by today's checker and by the new one, driven in every way.
#[test]
fn generated_units_agree() {
    let mut side = NewSide::new();
    let (mut accepted, mut refused) = (0, 0);
    for seed in 0..7_000 {
        let unit = generate(seed);
        let text = source(&unit);
        let old = old_values(&text);
        for ways in WAYS {
            let new = new_values(&mut side, &text, ways);
            if new == old {
                continue;
            }
            let side = std::cell::RefCell::new(NewSide::new());
            let small = shrink(&unit, &|unit| {
                let text = source(unit);
                new_values(&mut side.borrow_mut(), &text, ways) != old_values(&text)
            });
            let text = source(&small);
            let new = new_values(&mut side.borrow_mut(), &text, ways);
            panic!(
                "seed {seed} {ways:?}\n{text}\ntoday: {:?}\nnew: {new:?}",
                old_values(&text)
            );
        }
        match old {
            Verdict::Accepted(_) => accepted += 1,
            Verdict::Rejected => refused += 1,
            Verdict::Declined(reason) => panic!("seed {seed}: {reason:?}"),
        }
    }
    println!("{accepted} accepted, {refused} refused");
    assert!(accepted >= 1_000 && refused >= 500, "{accepted} {refused}");
}

/// Leave the generated units and the new checker's verdicts in the directory
/// `TC_UNITS`, for a run of OCaml over them.
#[test]
#[ignore = "writes files for a run of OCaml"]
fn write_units_for_ocaml() {
    let directory = std::env::var("TC_UNITS").expect("TC_UNITS names a directory");
    let count: u64 = std::env::var("TC_COUNT").map_or(20_000, |count| count.parse().unwrap());
    let directory = std::path::Path::new(&directory);
    let mut side = NewSide::new();
    let mut verdicts = String::new();
    for seed in 0..count {
        let text = source(&generate(seed));
        std::fs::write(directory.join(format!("U{seed}.res")), &text).unwrap();
        let word = match new_values(&mut side, &text, Ways::default()) {
            Verdict::Accepted(_) => "accepted",
            Verdict::Rejected => "refused",
            Verdict::Declined(_) => "declined",
        };
        verdicts += &format!("U{seed} {word}\n");
    }
    std::fs::write(directory.join("verdicts.txt"), verdicts).unwrap();
}

/// Programs written for a rule, with OCaml's verdict.
#[test]
fn programs_have_their_verdict() {
    let mut side = NewSide::new();
    for (text, accepted) in [
        // A function is generalized, the result of a call is not (5138-5145).
        ("let id = x => x\nlet a = id(1)\nlet b = id(\"\")", true),
        ("let id = x => x\nlet w = id(id)", false),
        ("let id = x => x\nlet w = id(id)\nlet a = w(1)", true),
        (
            "let id = x => x\nlet w = id(id)\nlet a = w(1)\nlet b = w(\"\")",
            false,
        ),
        // The parameter that is never given is one that may be written to.
        ("let f = x => y => x\nlet w = f(1)", false),
        ("let f = x => y => x\nlet w = f(1)\nlet a = w(2)", true),
        ("let f = (x, k) => k(x)\nlet w = f(1)", false),
        // Hidden by a later value of the name, it is no export.
        ("let id = x => x\nlet w = id(id)\nlet w = 1", true),
        ("let id = x => x\nlet _ = id(id)", true),
        // A `let` inside: the level of its definition.
        ("let f = x => {let g = y => x; let a = g(1); g(\"\")}", true),
        (
            "let f = x => {let g = y => {let _ = x(y); y}; let a = g(1); g(\"\")}",
            false,
        ),
        ("let f = x => {let y = x; let a = y(1); y(\"\")}", false),
        // A body sees the names before it, not those beside it.
        ("let a = 1 and b = a", false),
        (
            "let a = 1\nlet a = \"\" and b = a\nlet c = (x => x)(b)",
            true,
        ),
        ("let f = (x, y) => y\nlet x = f(1, 2)", true),
        ("let a = b", false),
        ("let a = 1 and a = 2", false),
        ("let f = {let x = 1 and x = 2; x}", false),
        // An occurrence of a type in itself, and a number of arguments.
        ("let f = x => x(x)", false),
        ("let f = (x, y) => x\nlet a = f(1)", false),
        ("let f = x => x\nlet a = f(1, 2)", false),
        ("let a = 1(2)", false),
        ("let f = k => {let _ = k(1); k(1, 2)}", false),
        // A function that is expected to be one.
        ("let f = k => {let _ = k(1); k}\nlet g = f(x => x)", true),
        (
            "let app = (k, x) => k(x)\nlet a = app(x => app(y => y, x), 1)",
            true,
        ),
        (
            "let app = (k, x) => {let _ = k(x, x); k}\nlet a = app(x => x, 1)",
            false,
        ),
        (
            "let app = (k, x) => {let _ = k(x, x); k}\nlet a = app((x, y) => x(y), 1)",
            false,
        ),
        // Constants.
        ("let a = 99999999999999999999", false),
        ("let a = 4611686018427387904", true),
        ("let a = 1n\nlet b = 'c'\nlet c = 1.5", true),
        // `if` (3292-3331): the condition is a bool, the branches have one type,
        // and `unit` is that of one without a second.
        ("let f = (c, x) => if c { x } else { 1 }", true),
        ("let f = c => if c { 1 } else { \"\" }", false),
        ("let f = c => c ? 1 : 2\nlet a = f(1)", false),
        ("let f = c => {let _ = c ? 1 : 2; c(1)}", false),
        ("let f = (c, x) => if c { x }\nlet a = f(1, 2)", false),
        (
            "let f = (c, x) => {let _ = if c { x }; if x { 1 } else { 2 }}",
            false,
        ),
        // A branch that is a function is expected to be the first one.
        ("let f = c => if c { x => x } else { x => 1 }", true),
        ("let f = c => if c { x => x } else { (x, y) => x }", false),
        // Generalized when both branches are nonexpansive, and at the level
        // around it only.
        (
            "let f = c => {let g = if c { x => x } else { x => x }; let a = g(1); g(\"\")}",
            true,
        ),
        (
            "let id = x => x\nlet f = c => {let g = if c { x => x } else { id(id) }; let a = g(1); g(\"\")}",
            false,
        ),
        (
            "let f = (c, y) => {let g = if c { x => y } else { x => x }; let a = g(1); g(\"\")}",
            false,
        ),
        // Externals whose call is not expansive when its arguments are not (2068,
        // 2119-2129), found through braces and nothing else.
        ("external c: 'a => 'a = \"%component_identity\"\nlet f = c(x => x)\nlet a = f(1)\nlet b = f(\"\")", true),
        ("external c: 'a => 'a = \"%component_identity\"\nlet g = x => x\nlet f = c(g(g))", false),
        ("external c: 'a => 'a = \"%identity\"\nlet f = c(x => x)", false),
        ("external c: 'a => 'a = \"%component_identity\"\nlet f = {c}(x => x)", true),
        ("external c: 'a => 'a = \"%component_identity\"\nlet f = (true ? c : c)(x => x)", false),
        ("external c: 'a => 'a = \"%component_identity\"\nlet f = {let _ = 1; c}(x => x)", false),
        ("external c: (~x: 'a) => 'a = \"%component_identity\"\nlet f = c(~x=x => x)", true),
        ("external r: 'e => ('a => 'a) = \"%raise\"\nlet f = r(1)", true),
        ("external r: 'e => ('a => 'a) = \"%raise\"\nlet g = x => x\nlet f = r(g(1))", false),
        ("external r: (~e: 'e) => ('a => 'a) = \"%raise\"\nlet f = r(~e=1)", false),
        ("external r: 'e => ('a => 'a) = \"%id\"\nlet f = r(1)", false),
        // Two names that are one in JavaScript.
        ("let delete = 1\nlet \\\"$$delete\" = 2", false),
        ("let default = 1\nlet \\\"$$default\" = 2", true),
    ] {
        for ways in WAYS {
            let new = new_values(&mut side, text, ways);
            assert_eq!(new, old_values(text), "{text} {ways:?}");
            assert_eq!(matches!(new, Verdict::Accepted(_)), accepted, "{text}");
        }
    }
}

fn check(text: &str) -> Result<Vec<WarningKind>, Stop> {
    let (arena, structure) = parsed(text);
    let mut worker = Worker::new();
    let checked = worker.check_unit(&unit_of(&arena, &structure), &mut Published::default())?;
    Ok(checked
        .scopes
        .warnings
        .iter()
        .map(|warning| warning.kind)
        .collect())
}

/// Warning 20 (4518-4526) is for a function that returns anything, not for a
/// parameter whose type the call decides.
#[test]
fn a_parameter_that_is_called_does_not_warn() {
    assert_eq!(
        check("let f = (k, x) => {let g = y => k(y); k(x)}"),
        Ok(vec![])
    );
}

/// Calls with labels, of functions that an earlier call gave their type
/// (compiler/ml/typecore.ml:4490-4650). OCaml's verdicts; the types are today's
/// checker's too.
#[test]
fn calls_with_labels_have_their_verdict() {
    let mut side = NewSide::new();
    for (body, accepted) in [
        // In the order of the parameters, whatever that of the call.
        ("f => {let _ = f(~a=1, ~b=2); f(~b=3, ~a=4)}", true),
        ("f => {let _ = f(~a=1, ~b=\"\"); f(~b=3, ~a=4)}", false),
        ("f => {let _ = f(~a=1, 2); f(2, ~a=1)}", true),
        // One label twice: the first argument to the first parameter.
        ("f => {let _ = f(~a=1, ~a=\"\"); f(~a=2, ~a=\"\", ...)}", true),
        ("f => {let _ = f(~a=1, ~a=\"\"); f(~a=\"\", ~a=2)}", false),
        ("f => {let _ = f(~a=1, ~a=\"\"); f(~a=2, ...)}", true),
        // No parameter for it, or no argument.
        ("f => {let _ = f(~a=1); f(1)}", false),
        ("f => {let _ = f(~a=1); f(~b=1, ...)}", false),
        ("f => {let _ = f(~a=1, ~b=2); f(~a=1)}", false),
        ("f => {let _ = f(~a=1, ~b=2); f(~b=1, ~c=3)}", false),
        ("f => {let _ = f(1); f(1, 2, ...)}", false),
        ("f => {let _ = f(1)(2); f(1, 2, ...)}", false),
        // An optional parameter: left out of a total call, and of a partial one
        // when a later argument has no label.
        ("(f, y) => {let _ = f(~a=?y, 1); f(2)}", true),
        ("(f, y) => {let _ = f(~a=?y, 1); f(~a=?y, 2)}", true),
        ("(f, y) => {let _ = f(~a=?y, 1); let g = f(1, ...); let k = f(~a=?y, ...); k(2)}", true),
        ("(f, y) => {let _ = f(~a=?y, ~b=1, 2); let g = f(~b=1, ...); g(~a=?y, 2)}", true),
        ("(f, y) => {let _ = f(~a=?y, ~b=1, 2); let g = f(2, ...); g(~a=?y, ~b=1)}", false),
        ("(f, y) => {let _ = f(~a=?y, 1); f(1, 2)}", false),
        ("(f, y) => {let _ = f(~a=?y, ~c=1, 1); f(~c=\"\", 2)}", false),
        // In a `Some`, when the parameter is known to be an `option`; and `f()`
        // where every parameter is optional.
        ("f => {let _ = f(~a=?Some(1)); f(~a=2)}", true),
        ("f => {let _ = f(~a=?Some(1)); f(~a=\"\")}", false),
        ("f => {let _ = f(~a=?Some(1)); f(~a=Some(2))}", false),
        ("f => {let _ = f(~a=?Some(1), 1); f(~a=2, ...)}", true),
        ("f => {let _ = f(~a=?Some(1), ~b=?Some(\"\")); f()}", true),
        ("f => {let _ = f(~a=?Some(1), ~b=?Some(\"\")); f(1)}", false),
        ("f => {let _ = f(~a=?Some(1), ()); f()}", true),
        ("f => {let _ = f(~a=?Some(1), 1); f()}", false),
        ("f => {let _ = f(~a=?Some(1)); f(~a=2, ())}", false),
        ("f => {let _ = f(~a=?Some(1)); f((), ...)}", false),
        // With `?` for one that is not optional: warning 43.
        ("(f, x) => {let _ = f(~a=1); f(~a=?x)}", true),
        // What a partial application leaves keeps its order.
        ("f => {let _ = f(~a=1, ~b=\"\", 2); let g = f(~b=\"\", ...); g(2, ~a=1)}", true),
        ("f => {let _ = f(~a=1, 2, \"\"); let g = f(4, ...); g(~a=1, \"\")}", true),
        ("f => {let _ = f(~a=1, 2, \"\"); let g = f(4, ...); g(~a=1, 2)}", false),
        ("f => f(1, ...)", false),
        ("f => {let _ = f(1); f(1, ...)}", true),
    ] {
        let text = format!("let h = {body}");
        for ways in WAYS {
            let new = new_values(&mut side, &text, ways);
            assert_eq!(new, old_values(&text), "{text} {ways:?}");
            assert_eq!(matches!(new, Verdict::Accepted(_)), accepted, "{text}");
        }
    }
}

/// A partial application is generalized when what it is given is
/// (compiler/ml/typecore.ml:2072-2077), a total one is not.
#[test]
fn a_partial_application_is_generalized() {
    let mut side = NewSide::new();
    let before = "let id = x => x\nlet k = (a, b) => b\nlet mk = x => y => y\n";
    for (item, accepted) in [
        ("let g = id(id, ...)\nlet a = g(1)\nlet b = g(\"\")", true),
        ("let g = id(id)\nlet a = g(1)\nlet b = g(\"\")", false),
        ("let g = k(1, ...)\nlet a = g(1)\nlet b = g(\"\")", true),
        ("let g = k(id(1), ...)\nlet a = g(1)\nlet b = g(\"\")", false),
        ("let g = (mk(1))(id, ...)\nlet a = g(1)\nlet b = g(\"\")", false),
    ] {
        let text = format!("{before}{item}");
        let new = new_values(&mut side, &text, Ways::default());
        assert_eq!(new, old_values(&text), "{text}");
        assert_eq!(matches!(new, Verdict::Accepted(_)), accepted, "{text}");
    }
}

/// The kind of the first error and the text of its place, as OCaml has them.
#[test]
fn the_errors_of_a_call_have_ocamls_place() {
    use super::walk::ErrorKind::*;
    for (body, kind, place) in [
        ("f => {let _ = f(~a=1); f(11)}", ApplyWrongLabel, "11"),
        ("f => {let _ = f(~a=1, ~b=2); f(~a=1, ~a=22)}", ApplyWrongLabel, "22"),
        ("f => {let _ = f(~a=1, ~b=2); f(~b=\"\", ~c=33)}", ApplyWrongLabel, "33"),
        ("f => {let _ = f(~a=1, ~b=2); f(~b=\"\")}", ExprTypeClash, "\"\""),
        ("ff => {let _ = ff(~a=1, ~b=2); (ff)(~a=1)}", UncurriedArityMismatch, "ff"),
        ("ff => {let _ = ff(1); let y = 1; {ff}(1, 2, ...)}", ApplyNonFunction, "ff"),
        ("f => {let _ = f(1)(2); f(1, 22, ...)}", ApplyWrongLabel, "22"),
        ("f => {let _ = f(1); f({\"\"})}", ExprTypeClash, "\"\""),
        ("f => {let _ = f(1); f(1, {22}, ...)}", ApplyNonFunction, "f"),
        ("f => {let _ = f(~a=1); f({22})}", ApplyWrongLabel, "22"),
        ("(f, y) => {let _ = f(~a=?y, 1); f(1, 22)}", ApplyWrongLabel, "22"),
        ("(f, y) => {let _ = f(~a=?y, 1); f(~a=11, ...)}", ExprTypeClash, "11"),
    ] {
        let text = format!("let h = {body}");
        let (arena, structure) = parsed(&text);
        let mut side = NewSide::new();
        let result = side.worker.walk(&unit_of(&arena, &structure), &mut side.units);
        assert_eq!(result, Err(Stop::Error), "{text}");
        let error = side.worker.w.error.expect("a named error");
        let loc = crate::parse_arena::LocIdx(error.loc);
        let place_found = &text[arena.loc_start(loc).cnum as usize..arena.loc_end(loc).cnum as usize];
        assert_eq!((error.kind, place_found), (kind, place), "{text}");
    }
}

/// The rows of a call that is not one argument a parameter in order
/// (`walk::rows::CallRow`); the others have none.
#[test]
fn the_rows_of_a_call() {
    use super::walk::rows::{DEFAULTED, OMITTED};
    for (body, rows) in [
        ("f => {let _ = f(~a=1, ~b=2); f(~a=1, ~b=2)}", vec![]),
        ("f => {let _ = f(~a=1, ~b=2); f(~b=1, ~a=2)}", vec![vec![1, 0]]),
        ("f => {let _ = f(~a=1, ~b=2); f(~a=1, ...)}", vec![]),
        ("f => {let _ = f(~a=1, ~b=2); f(~b=1, ...)}", vec![vec![OMITTED, 0]]),
        ("(f, y) => {let _ = f(~a=?y, 1); f(1)}", vec![vec![DEFAULTED, 0]]),
        ("(f, y) => {let _ = f(~a=?y, 1, ~c=?y); f(1)}", vec![vec![DEFAULTED, 0, DEFAULTED]]),
    ] {
        let text = format!("let h = {body}");
        let (arena, structure) = parsed(&text);
        let mut side = NewSide::new();
        let result = side.worker.walk(&unit_of(&arena, &structure), &mut side.units);
        assert_eq!(result, Ok(()), "{text}");
        let table = &side.worker.w.rows;
        let found: Vec<Vec<u32>> = table
            .calls
            .iter()
            .map(|row| {
                let words = &table.call_args[row.first as usize..][..2 * row.len as usize];
                words.chunks(2).map(|pair| pair[0]).collect()
            })
            .collect();
        assert_eq!(found, rows, "{text}");
    }
}

/// What no slice has built declines, wherever it stands, with the reason of
/// its family.
#[test]
fn a_construct_that_is_not_built_declines() {
    for (text, reason) in [
        ("let a = M.x", Declined::ForeignValue),
        ("let a = (~x) => x", Declined::Labels),
        ("let a = `a`", Declined::Template),
        ("let a = dict{\"a\": 1}", Declined::Dict),
        ("let a = async () => 1", Declined::Async),
        ("let a = _ => while c { 1 }", Declined::Loop),
        ("let a = _ => assert(c)", Declined::Try),
        ("let a = _ => try 1 catch { | _ => 2 }", Declined::Try),
        ("let a = #a", Declined::VariantExpression),
        ("let a = {\"a\": 1}", Declined::ObjectExpression),
        ("let a = x => (x :> int)", Declined::Coercion),
        ("let a = (type t, x) => x", Declined::Newtype),
        ("let a = x => {open M; x}", Declined::Open),
        ("let a = x => {module N = M; x}", Declined::Module),
        ("let a = %ext", Declined::ExtensionItem),
        (
            "let a = x => {let y = @warning(\"-3\") x; y}",
            Declined::WarningAttribute,
        ),
        ("@warning(\"-3\") let a = 1", Declined::WarningAttribute),
        ("let a = (x: int) => x", Declined::Expression),
        ("let a: int = 1", Declined::Expression),
        ("let a = x => {x; x}", Declined::Expression),
        ("let a = x => if x { #a } else { 2 }", Declined::VariantExpression),
        ("let a = {let rec f = x => f(x); f}", Declined::Expression),
    ] {
        assert_eq!(check(text), Err(Stop::Declined(reason)), "{text}");
    }
}

/// A unit refused or declined in the middle of each kind of frame, at any
/// depth, leaves the worker as a new one.
#[test]
fn a_unit_that_stopped_leaves_nothing() {
    let last = "let id = x => x\nlet app = (f, x) => f(x)\nlet a = app(id, 1)\nlet b = {let g = (x, y) => app(x, y); g}";
    let expected = new_values(&mut NewSide::new(), last, Ways::default());
    assert!(matches!(expected, Verdict::Accepted(_)));
    let mut side = NewSide::new();
    for stop in ["missing", "1(2)", "[1]", "M.x"] {
        for around in [
            "NN",
            "x => NN",
            "(x, y) => (z => NN)(x)",
            "NN(1)",
            "(x => x)(NN)",
            "((x, y) => x)(1, NN)",
            "{let y = NN; y}",
            "{let y = 1 and z = NN; y}",
            "{let y = z => z; y(NN)}",
            "{NN}",
            "c => if NN {1} else {2}",
            "c => if c {NN} else {2}",
            "c => {let z = c ? 1 : NN; z}",
            "x => {let y = z => {let k = (a => x(a))(NN); k}; y}",
        ] {
            let text = format!(
                "let p = x => x\nlet q = p(p)\ntype t = int\nlet u = {}",
                around.replace("NN", stop)
            );
            let answer = new_values(&mut side, &text, Ways::default());
            assert!(!matches!(answer, Verdict::Accepted(_)), "{text}");
            assert_eq!(side.worker.c.g.level, 1);
            assert!(side.worker.w.frames.is_empty() && side.worker.w.values.is_empty());
            assert_eq!(side.worker.scopes.entered.len(), 1);
            assert_eq!(
                new_values(&mut side, last, Ways::default()),
                expected,
                "{text}"
            );
        }
    }
}

fn on_a_deep_stack<T: Send + 'static>(body: impl FnOnce() -> T + Send + 'static) -> T {
    let thread = std::thread::Builder::new().stack_size(1 << 30);
    thread.spawn(body).unwrap().join().unwrap()
}

/// Steps at 1,000 and 10,000, on a stack of 256 KiB: linear, at most
/// `per_element`.
fn linear(shape: &str, make: impl Fn(usize) -> String, per_element: u64) {
    let steps_at = |n: usize| {
        let text = make(n);
        let (arena, structure) = on_a_deep_stack(move || parsed(&text));
        let shape = shape.to_string();
        let thread = std::thread::Builder::new().stack_size(256 << 10);
        let (steps, arena, structure) = thread
            .spawn(move || {
                let mut worker = Worker::new();
                let steps = steps::scope(|| {
                    let unit = unit_of(&arena, &structure);
                    let result = worker.check_unit(&unit, &mut Published::default());
                    assert_eq!(result.map(drop), Ok(()), "{shape}");
                });
                (steps, arena, structure)
            })
            .unwrap()
            .join()
            .unwrap();
        on_a_deep_stack(move || drop((arena, structure)));
        steps
    };
    let (small, large) = (steps_at(1_000), steps_at(10_000));
    println!("{shape}: {small} steps at 1,000, {large} at 10,000");
    assert!(
        small >= 1_000 && large <= 11 * small,
        "{shape}: {small}, {large}"
    );
    assert!(large <= per_element * 10_000 + 300, "{shape}: {large}");
}

/// Loops of the walk over its input.
#[test]
fn the_walk_is_linear() {
    let lines = |n: usize, line: &dyn Fn(usize) -> String| (0..n).map(line).collect::<String>();
    linear("items", |n| lines(n, &|at| format!("let x{at} = 1\n")), 30);
    linear(
        "bindings of one let",
        |n| format!("let x = 1{}", lines(n, &|at| format!(" and x{at} = 1"))),
        30,
    );
    linear(
        "nested blocks",
        |n| format!("let a = {}1{}", "{let x = 1; ".repeat(n), "}".repeat(n)),
        30,
    );
    linear(
        "nested bodies of let",
        |n| format!("let a = {}1{}", "{let x = ".repeat(n), "; x}".repeat(n)),
        30,
    );
    linear(
        "nested calls",
        |n| format!("let a = f => {}1{}", "f(".repeat(n), ")".repeat(n)),
        40,
    );
    linear(
        "nested callees",
        |n| {
            format!(
                "let id = x => x\nlet a = {}{}(1)",
                "id(".repeat(n),
                "id".to_string() + &")".repeat(n)
            )
        },
        60,
    );
    linear(
        "nested braces",
        |n| format!("let a = {}1{}", "{".repeat(n), "}".repeat(n)),
        10,
    );
    linear(
        "nested conditions",
        |n| format!("let a = c => {}c{}", "(c ? ".repeat(n), " : c)".repeat(n)),
        60,
    );
    linear(
        "a chain of else",
        |n| format!("let a = c => {}{{1}}", "if c {1} else ".repeat(n)),
        60,
    );
    linear(
        "parameters",
        |n| format!("let a = ({}) => 1", lines(n, &|at| format!("x{at},"))),
        30,
    );
    linear(
        "arguments",
        |n| format!("let a = f => f({})", lines(n, &|_| "1,".into())),
        30,
    );
    linear(
        "arguments in the other order",
        |n| {
            let args = |at: &dyn Fn(usize) -> usize| lines(n, &|i| format!("~a{}=1,", at(i)));
            format!("let a = f => {{let _ = f({}); f({})}}", args(&|i| i), args(&|i| n - 1 - i))
        },
        40,
    );
    linear(
        "arguments of one label",
        |n| {
            let args = lines(n, &|_| "~a=1,".into());
            format!("let a = f => {{let _ = f({args}); f({args})}}")
        },
        40,
    );
    linear(
        "a chain of partial applications",
        |n| {
            let args = lines(100, &|_| "1,".into());
            let below = "g(1, ...)(1, ...)";
            format!(
                "let a = f => {{let _ = f({args}); {}1{}}}",
                format!("{{let g = f(1, ...); let _ = {below}; ").repeat(n),
                "}".repeat(n)
            )
        },
        1_000,
    );
    linear(
        "uses of one scheme",
        |n| {
            format!(
                "let id = x => x\n{}",
                lines(n, &|at| format!("let x{at} = id(1)\n"))
            )
        },
        60,
    );
}
