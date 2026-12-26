//! The record rest (`rest.rs`) against the pass of the backend in use, one
//! form a test: `rule` compares the text after the record-rest pass and
//! after every pass.
use super::splice_tests::{at_two_sizes, call_of, id, int, lambda, member, rest_of, rule, set_member};
use super::*;
use crate::lambda::lam_primitive::Primitive as P;

/// `(s, t) => { let rest = {...s} without a and b; <tail(s, t, rest)> }`.
fn after_rest(a: &mut LamArena, tail: impl Fn(&mut LamArena, [Ident; 3]) -> Lam) -> Lam {
    let (s, t, rest) = (id("s", 10), id("t", 11), id("rest", 12));
    let source = a.var(s);
    let value = rest_of(a, source, &["a", "b"]);
    let body = tail(a, [s, t, rest]);
    let body = a.let_(LetKind::Strict, rest, value, body);
    lambda(a, &[s, t], body)
}
/// `s.label`.
fn read(a: &mut LamArena, s: Ident, label: &str) -> Lam {
    let s = a.var(s);
    member(a, s, label)
}
/// `ext(s.a)`.
fn use_a(a: &mut LamArena, s: Ident) -> Lam {
    let value = read(a, s, "a");
    ext_call(a, &[value])
}
/// `{ ext(rest); <last> }`: the rest is used.
fn keep(a: &mut LamArena, rest: Ident, last: Lam) -> Lam {
    let rest = a.var(rest);
    let used = ext_call(a, &[rest]);
    a.seq_raw(used, last)
}
fn prim(a: &mut LamArena, primitive: P, args: &[Lam]) -> Lam {
    a.prim_raw(primitive, args, crate::lambda::LamLoc::NONE)
}
/// The statements `rule` prints for `run`, without indentation.
fn lines(build: impl Fn(&mut LamArena) -> Lam + Copy) -> Vec<String> {
    let text = rule(build).0;
    let lines: Vec<_> = text.lines().map(|line| line.trim().to_string()).filter(|line| !line.is_empty()).collect();
    lines[1..lines.len() - 1].to_vec()
}
const PATTERN: &str = "let {a, b: __unused1, ...rest} = s;";

/// Each kind of statement and of expression that holds `s.a` after the rest,
/// at any depth. Leaving one kind out of the walk fails its row.
#[test]
fn a_read_in_every_kind_of_statement_and_expression_is_the_field() {
    type Tail = fn(&mut LamArena, [Ident; 3]) -> Lam;
    let kinds: &[(&str, Tail)] = &[
        ("expression", |a, [s, ..]| use_a(a, s)),
        ("declaration", |a, [s, _, _]| {
            let x = id("x", 20);
            let (value, used) = (read(a, s, "a"), a.var(x));
            let used = ext_call(a, &[used, used]);
            a.let_(LetKind::Strict, x, value, used)
        }),
        ("return", |a, [s, ..]| read(a, s, "a")),
        ("if test", |a, [s, ..]| {
            let (test, yes, no) = (read(a, s, "a"), ext_call(a, &[]), int(a, 2));
            a.if_raw(test, yes, no)
        }),
        ("if branch", |a, [s, t, _]| {
            let (test, yes, no) = (a.var(t), use_a(a, s), int(a, 2));
            let first = a.if_raw(test, yes, no);
            let last = use_a(a, s);
            a.seq_raw(first, last)
        }),
        ("while", |a, [s, ..]| {
            let (test, body) = (read(a, s, "a"), use_a(a, s));
            a.while_(test, body)
        }),
        ("for", |a, [s, ..]| {
            let (from, to, body) = (read(a, s, "a"), read(a, s, "a"), use_a(a, s));
            a.for_(id("i", 20), from, to, crate::lambda::DirectionFlag::Upto, body)
        }),
        ("try", |a, [s, ..]| {
            let (body, handler) = (use_a(a, s), use_a(a, s));
            a.try_(body, id("e", 20), handler)
        }),
        ("throw", |a, [s, ..]| {
            let value = read(a, s, "a");
            prim(a, P::Praise, &[value])
        }),
        ("switch", |a, [s, ..]| {
            use crate::lambda::{SwitchDispatch, SwitchKey};
            let scrutinee = read(a, s, "a");
            let actions = [use_a(a, s), ext_call(a, &[]), use_a(a, s)];
            let actions = a.add_list(&actions);
            let info = a.add_switch(false, (0..2).map(SwitchKey::Int), false, std::iter::empty(), true, SwitchDispatch::Direct);
            a.switch_raw(scrutinee, actions, info)
        }),
        ("string switch", |a, [s, ..]| {
            let scrutinee = read(a, s, "a");
            let actions = [use_a(a, s), use_a(a, s)];
            let actions = a.add_list(&actions);
            let info = a.add_str_switch(["x"], true);
            a.string_switch_raw(scrutinee, actions, info)
        }),
        ("function literal", |a, [s, ..]| {
            let inner = use_a(a, s);
            let inner = lambda(a, &[], inner);
            lambda(a, &[], inner)
        }),
        ("assigned value", |a, [s, t, _]| {
            let (t, value) = (a.var(t), read(a, s, "a"));
            set_member(a, t, "a", value)
        }),
        ("member of the field", |a, [s, ..]| {
            let field = read(a, s, "a");
            member(a, field, "a")
        }),
        ("block, operator and negation", |a, [s, ..]| {
            let (one, two) = (read(a, s, "a"), read(a, s, "a"));
            let sum = prim(a, P::Paddint, &[one, two]);
            let field = read(a, s, "a");
            let not = prim(a, P::Pnot, &[field]);
            prim(a, P::Pmakeblock(crate::lambda::TagInfo::Tuple, crate::lambda::lam_primitive::Mutable::Immutable), &[sum, not])
        }),
        ("record spread", |a, [s, ..]| {
            let field = read(a, s, "a");
            prim(a, P::Pduprecord, &[field])
        }),
        ("source of another rest", |a, [s, ..]| {
            let field = read(a, s, "a");
            rest_of(a, field, &["a"])
        }),
    ];
    for &(kind, tail) in kinds {
        let printed = lines(|a| {
            after_rest(a, |a, all| {
                let body = tail(a, all);
                keep(a, all[2], body)
            })
        });
        assert_eq!(printed[0], PATTERN, "{kind}");
        assert!(!printed.join("\n").contains("s.a"), "{kind}: {printed:#?}");
    }
}

#[test]
fn what_stands_before_or_beside_the_rest_keeps_its_read() {
    // `ext(s.a)` before it; a branch that holds the rest, and what follows.
    let printed = lines(|a| {
        let (s, t, rest) = (id("s", 10), id("t", 11), id("rest", 12));
        let source = a.var(s);
        let value = rest_of(a, source, &["a"]);
        let inside = use_a(a, s);
        let inside = keep(a, rest, inside);
        let inside = a.let_(LetKind::Strict, rest, value, inside);
        let (test, no, after) = (a.var(t), use_a(a, s), use_a(a, s));
        let branch = a.if_raw(test, inside, no);
        let body = a.seq_raw(branch, after);
        let before = use_a(a, s);
        let body = a.seq_raw(before, body);
        lambda(a, &[s, t], body)
    });
    assert_eq!(printed, ["ext(s.a);", "if (t) {", "let {a, ...rest} = s;", "ext(rest);", "ext(a);", "} else {", "ext(s.a);", "}", "return ext(s.a);"]);
}

#[test]
fn a_source_that_is_no_variable_gives_every_field_an_unused_name() {
    let printed = lines(|a| {
        let (s, rest) = (id("s", 10), id("rest", 12));
        let source = read(a, s, "a");
        let value = rest_of(a, source, &["a", "b"]);
        let inner = read(a, s, "a");
        let inner = member(a, inner, "a");
        let body = keep(a, rest, inner);
        let body = a.let_(LetKind::Strict, rest, value, body);
        lambda(a, &[s], body)
    });
    assert_eq!(printed, ["let {a: __unused0, b: __unused1, ...rest} = s.a;", "ext(rest);", "return s.a.a;"]);
}

#[test]
fn a_source_the_rest_before_it_turned_into_a_variable_captures_nothing() {
    // `let r1 = {...s} without a; let r2 = {...s.a} without b; s.a.b`: the
    // source of `r2` prints as `a`, and `a.b` stays.
    let printed = lines(|a| {
        after_rest(a, |a, [s, _, rest]| {
            let second = id("second", 20);
            let source = read(a, s, "a");
            let value = rest_of(a, source, &["b"]);
            let field = read(a, s, "a");
            let last = member(a, field, "b");
            let body = keep(a, second, last);
            let body = a.let_(LetKind::Strict, second, value, body);
            keep(a, rest, body)
        })
    });
    assert_eq!(printed, [PATTERN, "ext(rest);", "let {b: __unused0, ...second} = a;", "ext(second);", "return a.b;"]);
}

#[test]
fn a_returned_rest_is_declared_first() {
    let printed = lines(|a| {
        let s = id("s", 10);
        let source = a.var(s);
        let value = rest_of(a, source, &["a"]);
        lambda(a, &[s], value)
    });
    assert_eq!(printed, ["let {a: __unused0, ...rest} = s;", "return rest;"]);
}

#[test]
fn a_returned_rest_captures_nothing_after_it() {
    // `let f = p => { if (p) { return {...s} without a } <loop>; .. s.a }`
    // called with `true`: the splice decides the test, and the statements
    // after it stand behind the `return` in one list. The pass leaves them
    // as they are (js_pass_record_rest.ml:103-118), but for what a rest
    // before the `return` captures.
    let build = |a: &mut LamArena, before: bool| {
        let (s, t, f, p, x, i) = (id("s", 10), id("t", 11), id("f", 12), id("p", 18), id("x", 15), id("i", 16));
        let source = a.var(s);
        let value = rest_of(a, source, &["a"]);
        let (from, to, used) = (a.var(t), a.var(t), ext_call(a, &[]));
        let looped = a.for_(i, from, to, crate::lambda::DirectionFlag::Upto, used);
        let (one, two, field) = (a.var(x), a.var(x), read(a, s, "a"));
        let used = ext_call(a, &[one, two, field]);
        let init = ext_call(a, &[]);
        let tail = a.let_(LetKind::Strict, x, init, used);
        let tail = a.seq_raw(looped, tail);
        let test = a.var(p);
        let body = a.if_raw(test, value, tail);
        let function = lambda(a, &[p], body);
        let yes = a.true_();
        let call = call_of(a, f, &[yes]);
        let body = a.let_(LetKind::Strict, f, function, call);
        if !before {
            return lambda(a, &[s, t], body);
        }
        let rest = id("rest", 17);
        let source = a.var(s);
        let value = rest_of(a, source, &["a"]);
        let body = keep(a, rest, body);
        let body = a.let_(LetKind::Strict, rest, value, body);
        lambda(a, &[s, t], body)
    };
    let printed = lines(|a| build(a, false));
    assert_eq!(printed[..2], ["let {a: __unused0, ...rest} = s;", "return rest;"]);
    assert!(printed.contains(&"return ext(x, x, s.a);".to_string()), "{printed:?}");
    let printed = lines(|a| build(a, true));
    assert_eq!(printed[..4], ["let {a, ...rest} = s;", "ext(rest);", "let {a: __unused0, ...rest$1} = s;", "return rest$1;"]);
    assert!(printed.contains(&"return ext(x, x, a);".to_string()), "{printed:?}");
}

#[test]
fn a_returned_rest_of_a_nested_function_is_free_in_none() {
    // The reference to `rest` was recorded with no function open: in the
    // function it stands in, it is free nowhere, and the name is free for
    // the variable around it.
    let mut a = LamArena::new();
    let build = |a: &mut LamArena| {
        let (s, rest) = (id("s", 10), id("rest", 12));
        let source = a.var(s);
        let inner = rest_of(a, source, &["a"]);
        let inner = lambda(a, &[], inner);
        let inner = lambda(a, &[], inner);
        let (value, one) = (ext_call(a, &[]), a.var(rest));
        let last = ext_call(a, &[one, inner, one]);
        let body = a.let_(LetKind::Strict, rest, value, last);
        lambda(a, &[s], body)
    };
    assert!(rule(build).0.contains("let {a: __unused0, ...rest} = s;"));
    let unit = build(&mut a);
    let lowered = super::splice_tests::lowered_from(&a, unit);
    let arena = &lowered.program.arena;
    let mut nodes = vec![lowered.program.root];
    let mut returned = 0;
    while let Some(node) = nodes.pop() {
        let view = arena.view(node);
        nodes.extend((0..view.child_count()).map(|at| view.child_at(at)));
        if let View::SReturn { value } = view
            && let View::Var { var } = arena.view(value)
        {
            // Two literals deep: the scope row of neither `run` nor the unit.
            assert!(arena.site_row(value) > 2);
            assert_eq!(arena.vars.name(var).as_str(), "rest");
            returned += 1;
        }
    }
    assert_eq!(returned, 1);
    let run = build(&mut a);
    let name = id("run", 900);
    let end = export_of(&mut a, name);
    let root = a.let_(LetKind::Strict, name, run, end);
    names_agree(a, root, None, false);
}

#[test]
fn a_tag_is_no_field() {
    // `%obj_tag` of the source, whose tag the rest of an inline record
    // leaves out, beside a field of that name.
    let printed = lines(|a| {
        let (s, rest) = (id("s", 10), id("rest", 12));
        let source = a.var(s);
        let value = rest_of(a, source, &["TAG", "x"]);
        let again = a.var(s);
        let (tag, field) = (prim(a, P::Pobjtag, &[again]), read(a, s, "x"));
        let last = ext_call(a, &[tag, field]);
        let body = keep(a, rest, last);
        let body = a.let_(LetKind::Strict, rest, value, body);
        lambda(a, &[s], body)
    });
    assert_eq!(printed, ["let {TAG: __unused0, x, ...rest} = s;", "ext(rest);", "return ext(s.TAG, x);"]);
}

#[test]
fn an_assigned_source_captures_as_any_other() {
    // The pass does not ask whether `m` is written between the two.
    let printed = lines(|a| {
        let (s, m, rest) = (id("s", 10), id("m", 11), id("rest", 12));
        let source = a.var(m);
        let value = rest_of(a, source, &["a"]);
        let (other, last) = (a.var(s), use_a(a, m));
        let write = a.assign(m, other);
        let body = a.seq_raw(write, last);
        let body = keep(a, rest, body);
        let body = a.let_(LetKind::Strict, rest, value, body);
        let first = ext_call(a, &[]);
        let body = a.let_(LetKind::Variable, m, first, body);
        lambda(a, &[s], body)
    });
    assert_eq!(printed, ["let m = ext();", "let {a, ...rest} = m;", "ext(rest);", "m = s;", "return ext(a);"]);
}

#[test]
fn the_first_of_two_equal_labels_has_the_reads() {
    // js_pass_record_rest.ml, `List.assoc_opt`.
    let printed = lines(|a| {
        let (s, rest) = (id("s", 10), id("rest", 12));
        let source = a.var(s);
        let value = rest_of(a, source, &["a", "b", "a"]);
        let last = use_a(a, s);
        let body = keep(a, rest, last);
        let body = a.let_(LetKind::Strict, rest, value, body);
        lambda(a, &[s], body)
    });
    assert_eq!(printed, ["let {a, b: __unused1, a: __unused2, ...rest} = s;", "ext(rest);", "return ext(a);"]);
}

#[test]
fn a_field_is_numbered_by_its_place_in_its_own_rest() {
    let printed = lines(|a| {
        after_rest(a, |a, [_, t, rest]| {
            let second = id("second", 20);
            let source = a.var(t);
            let value = rest_of(a, source, &["b", "a-b", "a"]);
            let last = read(a, t, "a-b");
            let last = ext_call(a, &[last]);
            let body = keep(a, second, last);
            let body = a.let_(LetKind::Strict, second, value, body);
            keep(a, rest, body)
        })
    });
    assert_eq!(printed[2..], ["let {b: __unused0$1, \"a-b\": __rest_field1, a: __unused2, ...second} = t;", "ext(second);", "return ext(__rest_field1);"]);
}

#[test]
fn of_two_rests_of_one_source_the_last_before_the_read_has_it() {
    let printed = lines(|a| {
        after_rest(a, |a, [s, _, rest]| {
            let second = id("second", 20);
            let source = a.var(s);
            let value = rest_of(a, source, &["a"]);
            let (one, two) = (read(a, s, "a"), read(a, s, "b"));
            let last = ext_call(a, &[one, two]);
            let body = keep(a, second, last);
            let body = a.let_(LetKind::Strict, second, value, body);
            let between = use_a(a, s);
            let body = a.seq_raw(between, body);
            keep(a, rest, body)
        })
    });
    assert_eq!(printed, ["let {a, b, ...rest} = s;", "ext(rest);", "ext(a);", "let {a: a$1, ...second} = s;", "ext(second);", "return ext(a$1, b);"]);
}

#[test]
fn a_rest_below_the_tail_of_another_gives_its_fields_back() {
    // The inner list's rest has the reads of that list only.
    let printed = lines(|a| {
        after_rest(a, |a, [s, t, rest]| {
            let second = id("second", 20);
            let source = a.var(s);
            let value = rest_of(a, source, &["a"]);
            let inner = use_a(a, s);
            let inner = keep(a, second, inner);
            let inner = a.let_(LetKind::Strict, second, value, inner);
            let (test, no) = (a.var(t), ext_call(a, &[]));
            let branch = a.if_raw(test, inner, no);
            let last = use_a(a, s);
            let body = a.seq_raw(branch, last);
            keep(a, rest, body)
        })
    });
    assert_eq!(printed, [PATTERN, "ext(rest);", "if (t) {", "let {a: a$1, ...second} = s;", "ext(second);", "ext(a$1);", "} else {", "ext();", "}", "return ext(a);"]);
}

#[test]
fn a_label_names_its_variable_when_a_key_prints_it_as_it_is() {
    let printed = lines(|a| {
        let (s, rest) = (id("s", 10), id("rest", 12));
        let labels = ["class", "__proto__", "a-b", "x$"];
        let source = a.var(s);
        let value = rest_of(a, source, &labels);
        let reads: Vec<_> = labels.iter().map(|label| read(a, s, label)).collect();
        let last = ext_call(a, &reads);
        let body = keep(a, rest, last);
        let body = a.let_(LetKind::Strict, rest, value, body);
        lambda(a, &[s], body)
    });
    assert_eq!(printed, ["let {class: $$class, [\"__proto__\"]: __rest_field1, \"a-b\": __rest_field2, x$, ...rest} = s;", "ext(rest);", "return ext($$class, __rest_field1, __rest_field2, x$);"]);
}

#[test]
fn a_write_of_a_removed_field_writes_its_variable() {
    // As OCaml's mapper; only a cast reaches it.
    let printed = lines(|a| {
        after_rest(a, |a, [s, _, rest]| {
            let (record, one) = (a.var(s), int(a, 1));
            let write = set_member(a, record, "a", one);
            let last = use_a(a, s);
            let body = a.seq_raw(write, last);
            keep(a, rest, body)
        })
    });
    assert_eq!(printed, [PATTERN, "ext(rest);", "a = 1;", "return ext(a);"]);
}

#[test]
fn a_record_that_is_rested_and_spread_is_read_whole() {
    let printed = lines(|a| {
        after_rest(a, |a, [s, _, rest]| {
            let whole = a.var(s);
            let copy = prim(a, P::Pduprecord, &[whole]);
            let last = ext_call(a, &[copy]);
            keep(a, rest, last)
        })
    });
    assert_eq!(printed, ["let {a: __unused0, b: __unused1, ...rest} = s;", "ext(rest);", "return ext({...s});"]);
}

#[test]
fn a_global_can_be_the_source() {
    let printed = lines(|a| {
        let rest = id("rest", 12);
        let source = js_global(a, "window");
        let value = rest_of(a, source, &["a"]);
        let again = js_global(a, "window");
        let field = member(a, again, "a");
        let last = ext_call(a, &[field]);
        let body = keep(a, rest, last);
        let body = a.let_(LetKind::Strict, rest, value, body);
        lambda(a, &[], body)
    });
    assert_eq!(printed, ["let {a, ...rest} = window;", "ext(rest);", "return ext(a);"]);
}

#[test]
fn a_rest_of_a_spliced_function_captures_in_the_list_of_the_call() {
    // `f = x => { let rest = {...x} without a; ext(rest); return ext(x.a) }`,
    // `return f(s)`: the source is the argument.
    let (text, spliced) = rule(|a| {
        let (s, f, x, rest) = (id("s", 10), id("f", 11), id("x", 12), id("rest", 14));
        let source = a.var(x);
        let value = rest_of(a, source, &["a"]);
        let last = use_a(a, x);
        let body = keep(a, rest, last);
        let body = a.let_(LetKind::Strict, rest, value, body);
        let function = lambda(a, &[x], body);
        let argument = a.var(s);
        let call = call_of(a, f, &[argument]);
        let body = a.let_(LetKind::Strict, f, function, call);
        lambda(a, &[s], body)
    });
    assert_eq!(spliced, 1);
    assert!(text.contains("let {a, ...rest} = s;\n  ext(rest);\n  return ext(a);"), "{text}");
}

#[test]
fn a_spliced_read_is_captured_where_it_lands() {
    // `let f = () => ext(s.a); let rest = {...s} without a; return f()`: the
    // read was built before the rest, and stands after it.
    let (text, spliced) = rule(|a| {
        let (s, f, rest) = (id("s", 10), id("f", 11), id("rest", 14));
        let inner = use_a(a, s);
        let function = lambda(a, &[], inner);
        let source = a.var(s);
        let value = rest_of(a, source, &["a"]);
        let call = call_of(a, f, &[]);
        let body = keep(a, rest, call);
        let body = a.let_(LetKind::Strict, rest, value, body);
        let body = a.let_(LetKind::Strict, f, function, body);
        lambda(a, &[s], body)
    });
    assert_eq!(spliced, 1);
    assert!(text.contains("let {a, ...rest} = s;\n  ext(rest);\n  return ext(a);"), "{text}");
}

#[test]
fn a_field_named_as_a_global_does_not_shadow_it() {
    // The external-shadow pass reads declared variables, and a pattern's
    // fields are none of them (js_pass_external_shadow.ml).
    let printed = lines(|a| {
        let (s, rest) = (id("s", 10), id("rest", 12));
        let source = a.var(s);
        let value = rest_of(a, source, &["location"]);
        let (field, global) = (read(a, s, "location"), js_global(a, "location"));
        let last = ext_call(a, &[field, global]);
        let body = keep(a, rest, last);
        let body = a.let_(LetKind::Strict, rest, value, body);
        lambda(a, &[s], body)
    });
    assert_eq!(printed.len(), 3, "{printed:?}");
    // The declared variable does.
    let build = |a: &mut LamArena| {
        let (s, rest) = (id("s", 10), id("location", 12));
        let source = a.var(s);
        let value = rest_of(a, source, &["a"]);
        let global = js_global(a, "location");
        let last = ext_call(a, &[global]);
        let body = keep(a, rest, last);
        let body = a.let_(LetKind::Strict, rest, value, body);
        lambda(a, &[s], body)
    };
    let (text, marked) = new_text(build, None, &[2, 6]);
    super::splice_tests::on_both(build);
    assert_eq!(text, legacy_text(build, &[1, 3, 4, 5, 2, 6]));
    assert!(marked == 1 && text.contains("ext(globalThis.location)"), "{text}");
}

/// Steps of the rule and of the rest of the unit's end, for one input at
/// 1,000 and 10,000.
fn grows_linearly(build: impl Fn(&mut LamArena, usize) -> Lam) -> [super::super::rest::Rested; 2] {
    let units = at_two_sizes(build);
    let [small, large] = [&units[0], &units[1]].map(|unit| unit.switch_stats.rested);
    assert!(small.rests > 0 && large.steps() <= 10 * small.steps() + 100, "{small:?} {large:?}");
    [small, large]
}

#[test]
fn ten_thousand_statements_after_one_rest_are_read_once() {
    let [_, large] = grows_linearly(|a, count| {
        after_rest(a, |a, [s, _, rest]| {
            let mut body = a.var(rest);
            for _ in 0..count {
                let used = use_a(a, s);
                body = a.seq_raw(used, body);
            }
            body
        })
    });
    assert_eq!((large.rests, large.rest_reads), (1, 10_000));
}

#[test]
fn ten_thousand_rests_of_one_list_do_not_read_its_tail_again() {
    // `let r_i = {...s} without a; ext(r_i, s.a)`: a walk per tail would be
    // fifty million statements.
    let [_, large] = grows_linearly(|a, count| {
        let s = id("s", 10);
        let mut body = int(a, 1);
        for i in 0..count as i32 {
            let rest = id("r", 100 + i);
            let source = a.var(s);
            let value = rest_of(a, source, &["a"]);
            let (one, two) = (a.var(rest), read(a, s, "a"));
            let used = ext_call(a, &[one, two]);
            body = a.seq_raw(used, body);
            body = a.let_(LetKind::Strict, rest, value, body);
        }
        lambda(a, &[s], body)
    });
    assert_eq!((large.rests, large.rest_reads), (10_000, 10_000));
}

#[test]
fn ten_thousand_nested_functions_below_a_rest_do_not_recurse() {
    let [_, large] = grows_linearly(|a, count| {
        after_rest(a, |a, [s, _, rest]| {
            let mut body = use_a(a, s);
            for _ in 0..count {
                body = lambda(a, &[], body);
            }
            keep(a, rest, body)
        })
    });
    assert_eq!(large.rest_reads, 1);
}

#[test]
fn the_rule_allocates_for_its_variables_only_in_a_warm_unit() {
    // Two variables, whatever the number of reads and of statements: what a
    // warm unit allocates is the growth of the columns of the variables.
    let counts = [1_000, 10_000].map(|count| {
        let mut a = LamArena::new();
        let root = after_rest(&mut a, |a, [s, _, rest]| {
            let mut body = a.var(rest);
            for _ in 0..count {
                let used = use_a(a, s);
                body = a.seq_raw(used, body);
            }
            body
        });
        super::splice_tests::warm_end(&a, root)[1][3]
    });
    assert_eq!(counts[0], counts[1]);
    assert!(counts[0] <= 24, "{counts:?}");
}

#[test]
fn a_unit_without_a_rest_has_no_step_of_the_rule() {
    for lowered in at_two_sizes(|a, count| {
        let s = id("s", 10);
        let mut body = int(a, 1);
        for _ in 0..count {
            let used = use_a(a, s);
            body = a.seq_raw(used, body);
        }
        lambda(a, &[s], body)
    }) {
        assert_eq!(lowered.switch_stats.rested, Default::default());
    }
}

#[test]
fn the_counters_are_those_of_the_unit_in_hand() {
    // Of a storage that held a unit with a rest, in one without.
    let mut a = LamArena::new();
    let s = id("s", 10);
    let body = use_a(&mut a, s);
    let root = lambda(&mut a, &[s], body);
    let input = bridge::import_lambda(&a, root).unwrap();
    let source_root = input.root;
    let mut state = State::new(input);
    state.names.rest.done.rests = 1;
    let probed = state.probe(Cx::value(), source_root).unwrap();
    assert_eq!(state.complete(Cx::value(), probed).switch_stats.rested, Default::default());
}

#[test]
fn the_names_agree_with_the_naming_pass_on_a_pattern() {
    // The fields are named before the variable: `a` of the pattern has the
    // name, and the declared `a` the number.
    let mut a = LamArena::new();
    let (s, rest) = (id("s", 10), id("a", 12));
    let source = a.var(s);
    let value = rest_of(&mut a, source, &["a", "b"]);
    let inner = use_a(&mut a, s);
    let inner = lambda(&mut a, &[], inner);
    let body = keep(&mut a, rest, inner);
    let body = a.let_(LetKind::Strict, rest, value, body);
    let run = lambda(&mut a, &[s], body);
    let name = id("run", 900);
    let end = export_of(&mut a, name);
    let root = a.let_(LetKind::Strict, name, run, end);
    names_agree(a, root, None, false);
    let printed = lines(|a| {
        let (s, rest) = (id("s", 10), id("a", 12));
        let source = a.var(s);
        let value = rest_of(a, source, &["a"]);
        let last = use_a(a, s);
        let body = keep(a, rest, last);
        let body = a.let_(LetKind::Strict, rest, value, body);
        lambda(a, &[s], body)
    });
    assert_eq!(printed, ["let {a, ...a$1} = s;", "ext(a$1);", "return ext(a);"]);
}

#[test]
fn a_dead_rest_in_an_argument_of_a_spliced_call_captures_nothing() {
    // The form in which the rule differs from the backend in use and from
    // OCaml (THREE_TREES 11.4, "T4d: the record rest"): there `s.a` becomes
    // `a`, which nothing declares.
    let build = |a: &mut LamArena| {
        let (s, f, k, rest) = (id("s", 10), id("f", 11), id("k", 12), id("rest", 14));
        let (one, two) = (a.var(k), a.var(k));
        let used = ext_call(a, &[one, two]);
        let function = lambda(a, &[k], used);
        let source = a.var(s);
        let value = rest_of(a, source, &["a"]);
        let last = use_a(a, s);
        let body = a.let_(LetKind::Strict, rest, value, last);
        let argument = lambda(a, &[], body);
        let call = call_of(a, f, &[argument]);
        let body = a.let_(LetKind::Strict, f, function, call);
        lambda(a, &[s], body)
    };
    super::splice_tests::on_both(build);
    let new = new_text(build, None, &[2]).0;
    assert_eq!(new.trim_start().split("\n\nexport").next().unwrap(), "\
function run(s) {
  let k = () => {
    (({a: __unused0, ...__rest}) => __rest)(s);
    return ext(s.a);
  };
  return ext(k, k);
}");
    assert_eq!(new, legacy_text(build, &[1, 3, 8, 4, 7]));
    let legacy = legacy_text(build, &[1, 3, 4, 7]);
    assert!(legacy.contains("return ext(a);") && !legacy.contains("let {a"), "{legacy}");
}
