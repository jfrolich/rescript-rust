//! The block projections and the dead marks (`project.rs`) against the pass
//! of the backend in use, `lambda/js_pass_flatten_and_mark_dead.rs`.
use super::splice_tests::{Failures, Shape, at_two_sizes, call_of, ext_of, id, int, lambda, legacy_copied, lowered_by, member, new_copied, random_unit, rest_of, rule, unit_from, warm_end};
use super::*;
use crate::lambda::LamLoc;

/// `rule`, the printed body, and what the projections did.
fn projected(build: impl Fn(&mut LamArena) -> Lam + Copy) -> (String, super::super::project::Projected) {
    (rule(build).0, lowered_by(build).switch_stats.projected)
}
/// `let var = [elements]; body`, of the type `shape`.
fn let_block(a: &mut LamArena, kind: LetKind, var: Ident, shape: Shape, elements: &[Lam], body: Lam) -> Lam {
    let block = shape.make(a, elements);
    a.let_(kind, var, block, body)
}
/// The field `index` of `var`.
fn field(a: &mut LamArena, var: Ident, shape: Shape, index: usize) -> Lam {
    let var = a.var(var);
    shape.read(a, var, index)
}
fn item(a: &mut LamArena, var: Ident, index: usize) -> Lam {
    field(a, var, Shape::Tuple, index)
}
/// The parameters `a` and `b` of the functions below.
fn first() -> Ident {
    id("a", 1)
}
fn second() -> Ident {
    id("b", 2)
}

#[test]
fn a_read_of_a_block_is_its_element() {
    // `let t = [a, ext(), "s", true]; ext(t[0], t[1], t[2], t[3])`: a
    // boolean is not one of the elements a read becomes (ml:309).
    let t = id("t", 10);
    let (text, done) = projected(|a| {
        let elements = [a.var(first()), ext_call(a, &[]), a.const_(C::string("s")), a.true_()];
        let reads = [0, 1, 2, 3].map(|index| item(a, t, index));
        let body = ext_call(a, &reads);
        let body = let_block(a, LetKind::Strict, t, Shape::Tuple, &elements, body);
        lambda(a, &[first(), second()], body)
    });
    assert_eq!(text, "function run(a, b) {\n  let t_1 = ext();\n  let t = [\n    a,\n    t_1,\n    \"s\",\n    true\n  ];\n  return ext(a, t_1, \"s\", t[3]);\n}");
    assert_eq!((done.projected_blocks, done.projected_elements, done.projected_sites, done.projected_reads, done.projected_bound), (1, 4, 4, 3, 1));
}

#[test]
fn every_class_of_element_of_every_type_reads_as_in_the_pass() {
    // Each class of element, read and not read, in every type and with every
    // `let`; the block itself is used or not.
    use crate::lambda::{FieldDbgInfo, lam_primitive::Primitive};
    let (t, k) = (id("t", 10), id("k", 11));
    type Make = fn(&mut LamArena) -> Lam;
    let classes: [(&str, Make); 12] = [
        ("variable", |a| a.var(first())),
        ("assigned", |a| a.var(id("m", 40))),
        ("global", |a| js_global(a, "location")),
        ("number", |a| int(a, 7)),
        ("string", |a| a.const_(C::string("s"))),
        ("boolean", |a| a.false_()),
        ("undefined", |a| a.unit()),
        ("null", |a| a.const_(C::JsNull)),
        ("member", |a| {
            let module = a.global_module(Ident::create_persistent("M"));
            a.prim_raw(Primitive::Pfield(0, FieldDbgInfo::Module { name: crate::name::Name::new("m") }), &[module], LamLoc::NONE)
        }),
        ("block", |a| {
            let elements = [int(a, 1), int(a, 2)];
            Shape::Tuple.make(a, &elements)
        }),
        ("function", |a| {
            let body = ext_of(a, &[first()]);
            lambda(a, &[], body)
        }),
        ("effect", |a| ext_call(a, &[])),
    ];
    let mut bound = 0;
    for shape in Shape::ALL {
        for (class, make) in classes {
            for kind in [LetKind::Strict, LetKind::StrictOpt, LetKind::Alias, LetKind::Variable] {
                for (reads, used) in [(true, true), (true, false), (false, true), (false, false)] {
                    let (text, done) = projected(|a| {
                        let elements = [make(a), a.var(second()), make(a)];
                        let mut args = vec![a.var(id("m", 40))];
                        if reads {
                            args.extend([0, 1, 2, 3].map(|index| field(a, t, shape, index)));
                        }
                        if used {
                            args.push(a.var(t));
                        }
                        let body = ext_call(a, &args);
                        let nine = int(a, 9);
                        let assigned = a.assign(id("m", 40), nine);
                        let body = a.seq(assigned, body);
                        let body = let_block(a, kind, t, shape, &elements, body);
                        let one = a.var(k);
                        let body = a.let_(LetKind::Variable, id("m", 40), one, body);
                        lambda(a, &[first(), second(), k], body)
                    });
                    bound += done.projected_bound;
                    assert!(kind != LetKind::Variable || done == Default::default(), "{class} {text}");
                    assert!(!reads || kind == LetKind::Variable || done.projected_reads >= 1, "{class} {text}");
                }
            }
        }
    }
    assert!(bound > 500, "{bound}");
}

#[test]
fn a_block_of_one_element_keeps_its_reads() {
    // ml:183: `_ :: _ :: _`. A sparse record counts the fields of its type.
    let t = id("t", 10);
    for shape in Shape::ALL {
        let (text, done) = projected(|a| {
            let elements = [ext_call(a, &[])];
            let reads = [field(a, t, shape, 0), a.var(t)];
            let body = ext_call(a, &reads);
            let body = let_block(a, LetKind::Strict, t, shape, &elements, body);
            lambda(a, &[first()], body)
        });
        assert_eq!(done.projected_reads, usize::from(shape == Shape::Sparse), "{text}");
    }
}

#[test]
fn a_field_that_a_sparse_record_does_not_write_is_undefined() {
    // The fields `a`, `b-c` and `d` of a type of four: `t.location` is the
    // `undefined` OCaml's block holds there, and `t.d` the third element.
    let t = id("t", 10);
    let (text, _) = projected(|a| {
        let elements = [a.var(first()), a.var(second()), ext_call(a, &[])];
        let reads = [1, 3, 2].map(|index| field(a, t, Shape::Sparse, index));
        let body = ext_call(a, &reads);
        let body = let_block(a, LetKind::Strict, t, Shape::Sparse, &elements, body);
        lambda(a, &[first(), second()], body)
    });
    assert!(text.contains("return ext(undefined, t_d, b);"), "{text}");
}

#[test]
fn what_a_read_became_is_not_read_again() {
    // `let y = [a, b]; let x = [y, y[0]]; ext(x[0][1], x[1], x)`: `x[0]` is
    // `y`, and the `y[1]` this makes stays. `y[0]` is no variable where `x`
    // is read, so `x` declares `x_1`, although `y[0]` becomes `a`.
    let (x, y) = (id("x", 10), id("y", 11));
    let (text, _) = projected(|a| {
        let inner = item(a, x, 0);
        let reads = [Shape::Tuple.read(a, inner, 1), item(a, x, 1), a.var(x)];
        let body = ext_call(a, &reads);
        let elements = [a.var(y), item(a, y, 0)];
        let body = let_block(a, LetKind::Strict, x, Shape::Tuple, &elements, body);
        let elements = [a.var(first()), a.var(second())];
        let body = let_block(a, LetKind::Strict, y, Shape::Tuple, &elements, body);
        lambda(a, &[first(), second()], body)
    });
    assert!(text.contains("let x_1 = a;\n") && text.contains("return ext(y[1], x_1, x);"), "{text}");
}

#[test]
fn a_nested_block_is_declared_and_its_own_reads_stay() {
    // `let x = [[a, b], 1]; ext(x[0][1], x)`: `x_0` is declared by a block
    // that the pass made itself and did not see.
    let x = id("x", 10);
    let (text, done) = projected(|a| {
        let inner = item(a, x, 0);
        let reads = [Shape::Tuple.read(a, inner, 1), a.var(x)];
        let body = ext_call(a, &reads);
        let elements = [a.var(first()), a.var(second())];
        let elements = [Shape::Tuple.make(a, &elements), int(a, 1)];
        let body = let_block(a, LetKind::Strict, x, Shape::Tuple, &elements, body);
        lambda(a, &[first(), second()], body)
    });
    assert!(text.contains("return ext(x_0[1], x);"), "{text}");
    assert_eq!((done.projected_reads, done.projected_bound), (1, 1));
}

/// `let rec f = () => ext(x[0]) and x = [() => ext(x[1]), () => 2] and w =
/// [() => ext(x[0]), () => 3] in body`.
fn group(a: &mut LamArena, [f, x, w]: [Ident; 3], body: Lam) -> Lam {
    let reader = |a: &mut LamArena, index| {
        let read = item(a, x, index);
        let body = ext_call(a, &[read]);
        lambda(a, &[], body)
    };
    let constant = |a: &mut LamArena, i| {
        let body = int(a, i);
        lambda(a, &[], body)
    };
    let first = reader(a, 0);
    let elements = [reader(a, 1), constant(a, 2)];
    let second = Shape::Tuple.make(a, &elements);
    let elements = [reader(a, 0), constant(a, 3)];
    let third = Shape::Tuple.make(a, &elements);
    a.letrec(&[(f, first), (x, second), (w, third)], body)
}

#[test]
fn a_read_that_stands_before_its_block_stays() {
    // The pass has the elements from the end of the declaration on. `f` and
    // the elements of `x` itself stand before that, `w` and the body after.
    let names @ [f, x, w] = [id("f", 20), id("x", 21), id("w", 22)];
    let build = |a: &mut LamArena| {
        let read = item(a, x, 1);
        let args = [a.var(f), a.var(f), read, a.var(x), a.var(w)];
        let body = ext_call(a, &args);
        let body = group(a, names, body);
        lambda(a, &[first()], body)
    };
    let (text, done) = projected(build);
    assert_eq!(text, "\
function run(a) {
  let f = () => ext(x[0]);
  let x_0 = () => ext(x[1]);
  let x_1 = () => 2;
  let x = [
    x_0,
    x_1
  ];
  let w_0 = () => ext(x_0);
  let w_1 = () => 3;
  let w = [
    w_0,
    w_1
  ];
  return ext(f, f, x_1, x, w);
}");
    assert_eq!(done.projected_reads, 2);
}

#[test]
fn a_read_in_a_recursive_module_that_stands_before_its_block_stays() {
    // `module rec X = { let h = () => ext(w[0]); .. } and W = { let k = () =>
    // ext(x[0]); .. }`: a member is its declarations and then its block. `h`
    // stands before `w`, `k` after `x` and before `w`
    // (tests/tests/src/rec_module_test.res).
    let [x, w, h, k] = [id("x", 20), id("w", 21), id("h", 22), id("k", 23)];
    let (text, done) = projected(|a| {
        let member = |a: &mut LamArena, name: Ident, reads: &[Ident]| {
            let args: Vec<Lam> = reads.iter().map(|read| item(a, *read, 0)).collect();
            let body = ext_call(a, &args);
            let function = lambda(a, &[], body);
            let elements = [a.var(name), int(a, 1)];
            let block = Shape::Tuple.make(a, &elements);
            a.let_(LetKind::Strict, name, function, block)
        };
        let (first_member, second_member) = (member(a, h, &[w]), member(a, k, &[x, w]));
        let args = [item(a, x, 0), item(a, w, 0), a.var(x), a.var(w)];
        let body = ext_call(a, &args);
        let body = a.letrec(&[(x, first_member), (w, second_member)], body);
        lambda(a, &[first()], body)
    });
    assert!(text.contains("let h = () => ext(w[0]);"), "{text}");
    assert!(text.contains("let k = () => ext(h, w[0]);"), "{text}");
    assert!(text.contains("return ext(h, k, x, w);"), "{text}");
    assert_eq!(done.projected_reads, 3);
}

#[test]
fn a_read_that_the_splice_moves_behind_its_block_is_replaced() {
    // `f` is used once, by the tail call of the body: its statements stand
    // after `x` then.
    let names @ [f, x, w] = [id("f", 20), id("x", 21), id("w", 22)];
    let (text, _) = projected(|a| {
        let used = ext_of(a, &[x, w]);
        let applied = call_of(a, f, &[]);
        let body = a.seq_raw(used, applied);
        let body = group(a, names, body);
        lambda(a, &[first()], body)
    });
    assert!(text.contains("  return ext(x_0);\n}") && text.contains("let x_0 = () => ext(x[1]);"), "{text}");
}

#[test]
fn a_read_in_a_function_of_a_function_that_the_splice_moves_is_replaced() {
    // `let rec f = () => { ext(() => ext(x[0])); ext(() => ext(x[0])) } and
    // x = [..]; ext(x); return f()`: the functions were made before `x` and
    // stand after it (seed 5 of the random units).
    let (f, x) = (id("f", 20), id("x", 21));
    let (text, done) = projected(|a| {
        let reader = |a: &mut LamArena| {
            let args = [item(a, x, 0)];
            let body = ext_call(a, &args);
            let inner = lambda(a, &[], body);
            ext_call(a, &[inner])
        };
        let (one, two) = (reader(a), reader(a));
        let body = a.seq_raw(one, two);
        let function = lambda(a, &[], body);
        let elements = [1, 2].map(|value| {
            let value = int(a, value);
            lambda(a, &[], value)
        });
        let block = Shape::Tuple.make(a, &elements);
        let used = ext_of(a, &[x]);
        let applied = call_of(a, f, &[]);
        let body = a.seq_raw(used, applied);
        let body = a.letrec(&[(f, function), (x, block)], body);
        lambda(a, &[first()], body)
    });
    assert_eq!((text.matches("() => ext(x_0)").count(), text.contains("x[0]"), done.projected_reads), (2, false, 2), "{text}");
}

#[test]
fn an_element_that_an_assignment_writes_is_read_from_its_block() {
    // `let t = [a, ext(), 1]; ext(t[0], t[1], t[2]); t[at] = 5; ext(t[0], ..)`
    // for a copied, a declared and an unwritten element: every read of the
    // written one stays, before the write too, the others are replaced (#465).
    let t = id("t", 10);
    for shape in [Shape::Tuple, Shape::Record, Shape::Sparse] {
        for at in 0..4 {
            let (text, done) = projected(|a| {
                let elements = [a.var(first()), ext_call(a, &[]), int(a, 1)];
                let reads = |a: &mut LamArena| {
                    let reads = [0, 1, 2, 3].map(|index| field(a, t, shape, index));
                    ext_call(a, &reads)
                };
                let (before, after) = (reads(a), reads(a));
                let (block, value) = (a.var(t), int(a, 5));
                let write = shape.write(a, block, at, value);
                let body = a.seq_raw(write, after);
                let body = a.seq_raw(before, body);
                let body = let_block(a, LetKind::Strict, t, shape, &elements, body);
                lambda(a, &[first()], body)
            });
            // Nothing is read of a position the type does not have.
            let known = if shape == Shape::Sparse { 4 } else { 3 };
            assert_eq!(done.projected_reads, 2 * (known - usize::from(at < known)), "{at} {text}");
        }
    }
}

#[test]
fn a_read_that_a_replacement_made_stays() {
    // `let y = [a, 1]; ext(y); ext(() => { let x = [y, 2]; ext(x);
    // ext(x[0][0]) })`: the list of `x` closes before that of `y`, so the
    // read `y[0]` is there when the reads of `y` are replaced. The pass does
    // not look at what it put in place.
    let (x, y) = (id("x", 10), id("y", 11));
    let (text, done) = projected(|a| {
        let read = item(a, x, 0);
        let read = Shape::Tuple.read(a, read, 0);
        let (last, used) = (ext_call(a, &[read]), ext_of(a, &[x]));
        let body = a.seq_raw(used, last);
        let elements = [a.var(y), int(a, 2)];
        let body = let_block(a, LetKind::Strict, x, Shape::Tuple, &elements, body);
        let inner = lambda(a, &[], body);
        let (last, used) = (ext_call(a, &[inner]), ext_of(a, &[y]));
        let body = a.seq_raw(used, last);
        let elements = [a.var(first()), int(a, 1)];
        let body = let_block(a, LetKind::Strict, y, Shape::Tuple, &elements, body);
        lambda(a, &[first()], body)
    });
    assert!(text.contains("return ext(y[0]);"), "{text}");
    assert_eq!(done.projected_reads, 1);
}

#[test]
fn a_field_of_a_rest_that_is_written_is_copied() {
    // `let {k, ...rest} = s; let t = [s.k, ext()]; s.k = 5; ext(t, t[0],
    // rest)`: the pass asks which variables the source assigns, and `k` is
    // none. No source gives it: a rest needs a record without mutable fields.
    let (s, rest, t) = (id("s", 24), id("rest", 25), id("t", 10));
    let (text, _) = projected(|a| {
        let args = [a.var(t), item(a, t, 0), a.var(rest)];
        let used = ext_call(a, &args);
        let (source, value) = (a.var(s), int(a, 5));
        let write = super::splice_tests::set_member(a, source, "k", value);
        let body = a.seq_raw(write, used);
        let source = a.var(s);
        let elements = [member(a, source, "k"), ext_call(a, &[])];
        let body = let_block(a, LetKind::Strict, t, Shape::Tuple, &elements, body);
        let source = a.var(s);
        let value = rest_of(a, source, &["k"]);
        let body = a.let_(LetKind::Strict, rest, value, body);
        lambda(a, &[first(), s], body)
    });
    assert!(text.contains("k = 5;") && text.contains("ext(t, k, rest)"), "{text}");
}

#[test]
fn an_item_in_the_tag_of_a_preserved_element_stays() {
    // `let t = [a, 1]; <t[0] title={t[0]} />`: where JSX is preserved the tag
    // stays an item, which no lowercase name can take the place of (#7432).
    // The property is a read like any other.
    use crate::lambda::LamLoc;
    use crate::lambda::lam_primitive::{DeclKind, ExternalDecl, ExternalModuleName, JsxElement, ModuleBindName, ModuleSource, Primitive as P};
    let t = id("t", 10);
    let build = |a: &mut LamArena| {
        let runtime = ModuleSource::ModuleNamed(ExternalModuleName { bundle: "react/jsx-runtime".into(), module_bind_name: ModuleBindName::PhintNothing, import_attributes: None });
        let jsx = JsxElement {
            jsx_name: "jsx".into(),
            jsx_ffi: ExternalDecl { kind: DeclKind::DeclVal { name: "jsx".into() }, module_: Some(runtime), scopes: vec![], variadic: false, effective_arity: 2 },
            jsx_multi: false,
            jsx_fragment: false,
            jsx_spread: false,
            jsx_props: vec![("title".into(), false)],
            jsx_children: None,
            jsx_key: false,
        };
        let reads = [item(a, t, 0), item(a, t, 0)];
        let element = a.prim_raw(P::Pjsx(Box::new(jsx)), &reads, LamLoc::NONE);
        let elements = [a.var(first()), int(a, 1)];
        let body = let_block(a, LetKind::Strict, t, Shape::Tuple, &elements, element);
        lambda(a, &[first()], body)
    };
    let resolver = crate::js_ir::ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
    for (preserve, pass, stay) in [(false, 5, 0), (true, 10, 1)] {
        let mut a = LamArena::new();
        let (run, function) = (id("run", 900), build(&mut a));
        let end = export_of(&mut a, run);
        let root = a.let_(LetKind::Strict, run, function, end);
        let lowered = lower_for_names(&a, root, &resolver, false, preserve, None);
        let program = bridge_j::export_lowered(&lowered.program).expect("the lowered program exports").program;
        let text = crate::js_ir::print_deps_program_with_directives_and_options(&program, None, &[], false, false, false);
        let legacy = legacy_text_assigning(build, &[1, 3, 4, pass], &Default::default());
        assert_eq!([&text, &legacy].map(|text| text.matches("t[0]").count()), [stay; 2], "{text}\n{legacy}");
        assert!(text.contains("title") && legacy.contains("title"), "{text}\n{legacy}");
        assert_eq!(lowered.switch_stats.projected.projected_reads, 2 - stay);
        // The same on the builder over oxc nodes.
        compared_names(a, root, Some(&resolver), false, preserve, None);
    }
}

#[test]
fn an_argument_that_becomes_undefined_is_written() {
    // `let t = [undefined, ext()]; ext(t); let f = (p, q) => ext(p, p, q);
    // return f(t[0], undefined)`: the pass declares `p` before it replaces the
    // read; `q` is a constant and replaced itself (seed 1475).
    let (t, f, p, q) = (id("t", 10), id("f", 20), id("p", 21), id("q", 22));
    let (text, _) = projected(|a| {
        let elements = [a.unit(), ext_call(a, &[])];
        let body = ext_of(a, &[p, p, q]);
        let function = lambda(a, &[p, q], body);
        let args = [item(a, t, 0), a.unit()];
        let applied = call_of(a, f, &args);
        let body = a.let_(LetKind::Strict, f, function, applied);
        let used = ext_of(a, &[t]);
        let body = a.seq_raw(used, body);
        let body = let_block(a, LetKind::Strict, t, Shape::Tuple, &elements, body);
        lambda(a, &[first()], body)
    });
    assert!(text.contains("let p = undefined;") && text.contains("return ext(p, p, undefined);"), "{text}");
}

#[test]
fn a_copy_of_a_function_reads_its_own_blocks() {
    // Two of the function: each declares its elements, and a read that
    // stands before its block stays in both. OCaml maps one shared literal
    // twice: the second time it knows `x` from the first, and its `f` reads the
    // `x_0` of the other function.
    let names @ [f, x, w] = [id("f", 20), id("x", 21), id("w", 22)];
    let build = |a: &mut LamArena| {
        let read = item(a, x, 1);
        let args = [a.var(f), a.var(f), read, a.var(x), a.var(w)];
        let body = ext_call(a, &args);
        let body = group(a, names, body);
        lambda(a, &[first()], body)
    };
    super::splice_tests::on_both(build);
    let text = new_copied(build, &[]);
    let shared = legacy_copied(build, &[1, 3, 4, 5], &Default::default());
    assert_eq!(text, shared);
    let parts: Vec<_> = text.split("(a => {").collect();
    assert!(parts.len() == 3 && parts[2].starts_with(parts[1].trim_end()), "{text}");
    assert_eq!((text.matches("let f = () => ext(x[0]);").count(), text.matches("() => ext(x_0)").count()), (2, 2), "{text}");
}

#[test]
fn an_element_is_classified_after_the_splice_and_the_rests() {
    // `let f = (p, q) => { let t = [p, q, s.k]; ext(t[0], t[1], t[2], t, t) };
    // return f(1, a)`: the parameters are a constant and a variable by then,
    // and `s.k` is the variable of the field that a rest of `s` removes.
    let (f, p, q, t, s, rest) = (id("f", 20), id("p", 21), id("q", 22), id("t", 23), id("s", 24), id("rest", 25));
    let (text, done) = projected(|a| {
        let reads = [item(a, t, 0), item(a, t, 1), item(a, t, 2), a.var(t), a.var(t)];
        let body = ext_call(a, &reads);
        let source = a.var(s);
        let elements = [a.var(p), a.var(q), member(a, source, "k")];
        let body = let_block(a, LetKind::Strict, t, Shape::Tuple, &elements, body);
        let function = lambda(a, &[p, q], body);
        let args = [int(a, 1), a.var(first())];
        let applied = call_of(a, f, &args);
        let kept = ext_of(a, &[rest]);
        let body = a.seq_raw(kept, applied);
        let source = a.var(s);
        let value = rest_of(a, source, &["k"]);
        let body = a.let_(LetKind::Strict, rest, value, body);
        let body = a.let_(LetKind::Strict, f, function, body);
        lambda(a, &[first(), s], body)
    });
    assert!(text.contains("return ext(1, a, k, t, t);") && done.projected_bound == 0, "{text}");
}

#[test]
fn a_use_that_goes_with_a_spliced_call_is_none() {
    // `let y = ext(); let z = () => 1; let f = (p, q) => ext(a); f(y, z)`: the
    // arguments replace parameters that nothing reads. `y` runs for its
    // effect, `z` is not printed.
    let (f, p, q, y, z) = (id("f", 20), id("p", 21), id("q", 22), id("y", 23), id("z", 24));
    let (text, _) = projected(|a| {
        let applied = {
            let args = [a.var(y), a.var(z)];
            call_of(a, f, &args)
        };
        let body = ext_of(a, &[first()]);
        let function = lambda(a, &[p, q], body);
        let body = a.let_(LetKind::Strict, f, function, applied);
        let one = int(a, 1);
        let value = lambda(a, &[], one);
        let body = a.let_(LetKind::Strict, z, value, body);
        let value = ext_call(a, &[]);
        let body = a.let_(LetKind::Strict, y, value, body);
        lambda(a, &[first()], body)
    });
    assert!(text.contains("  ext();\n") && !text.contains("let "), "{text}");
}

#[test]
fn a_rest_is_used_by_its_fields_and_dead_without_a_use() {
    // `let {k, ...rest} = s`, whose rest and whose field `k` are used or not.
    // The use of the rest goes with a call that is spliced, so the rest was
    // no dead declaration before.
    let (f, p, s, rest) = (id("f", 20), id("p", 21), id("s", 24), id("rest", 25));
    for reads in [true, false] {
        let (text, _) = projected(|a| {
            let applied = {
                let args = [a.var(rest)];
                call_of(a, f, &args)
            };
            let source = a.var(s);
            let args = if reads { vec![member(a, source, "k")] } else { vec![] };
            let used = ext_call(a, &args);
            let body = a.seq_raw(used, applied);
            let source = a.var(s);
            let value = rest_of(a, source, &["k"]);
            let body = a.let_(LetKind::Strict, rest, value, body);
            let inner = ext_of(a, &[first()]);
            let function = lambda(a, &[p], inner);
            let body = a.let_(LetKind::Strict, f, function, body);
            lambda(a, &[first(), s], body)
        });
        assert_eq!(text.contains("let {k, ...rest} = s;"), reads, "{text}");
        assert_eq!(text.contains("=> __rest)(s);"), !reads, "{text}");
    }
}

#[test]
fn a_declaration_a_dead_one_reads_is_used() {
    // The pass counts a use wherever it stands: `let t = [ext(), 1]` is dead
    // and `t_0`, which it reads, is not. The shake drops the rest.
    let t = id("t", 10);
    let build = |a: &mut LamArena| {
        let elements = [ext_call(a, &[]), int(a, 1)];
        let read = item(a, t, 0);
        let body = ext_call(a, &[read]);
        let body = let_block(a, LetKind::Strict, t, Shape::Tuple, &elements, body);
        lambda(a, &[first()], body)
    };
    let (text, _) = projected(build);
    assert_eq!(text, "function run(a) {\n  let t_0 = ext();\n  return ext(t_0);\n}");
}

#[test]
fn an_element_declared_in_a_block_statement_shadows_a_global() {
    // `if (a) { let t = [ext(), 1]; ext(t[0], <global t_0>) }; <global t_0>`,
    // and the same
    // below a function: the declaration covers its list.
    let t = id("t", 10);
    for nested in [false, true] {
        let build = |a: &mut LamArena| {
            let elements = [ext_call(a, &[]), int(a, 1)];
            let args = [item(a, t, 0), js_global(a, "t_0")];
            let mut body = ext_call(a, &args);
            if nested {
                let inner = lambda(a, &[], body);
                body = ext_call(a, &[inner]);
            }
            let yes = let_block(a, LetKind::Strict, t, Shape::Tuple, &elements, body);
            let (test, no, after) = (a.var(first()), a.unit(), js_global(a, "t_0"));
            let guarded = a.if_raw(test, yes, no);
            let body = a.seq_raw(guarded, after);
            lambda(a, &[first()], body)
        };
        rule(build);
        let (text, marked) = new_text(build, None, &[2, 6]);
        super::splice_tests::on_both(build);
        assert!(marked == 1 && text.contains("ext(t_0$1, globalThis.t_0)") && text.contains("return t_0;"), "{text}");
    }
}

#[test]
fn a_block_that_went_with_a_branch_is_passed_over() {
    // `let f = p => { if (p) { let t = [ext(), 1]; ext(t[0]) }; 2 };
    // return f(false)`: the splice decides the test.
    let (f, p, t) = (id("f", 20), id("p", 21), id("t", 10));
    let (text, done) = projected(|a| {
        let elements = [ext_call(a, &[]), int(a, 1)];
        let read = item(a, t, 0);
        let body = ext_call(a, &[read]);
        let yes = let_block(a, LetKind::Strict, t, Shape::Tuple, &elements, body);
        let (test, no, after) = (a.var(p), a.unit(), int(a, 2));
        let guarded = a.if_raw(test, yes, no);
        let body = a.seq_raw(guarded, after);
        let function = lambda(a, &[p], body);
        let args = [a.false_()];
        let applied = call_of(a, f, &args);
        let body = a.let_(LetKind::Strict, f, function, applied);
        lambda(a, &[first()], body)
    });
    assert_eq!(text, "function run(a) {\n  return 2;\n}");
    assert_eq!((done.projected_blocks, done.projected_elements), (1, 0));
}

/// The two texts and the names of a program, by the gate check mode runs, and
/// whether the lowering replaced a read or declared an element.
fn gate(a: LamArena, root: Lam, what: &str) -> bool {
    let unit = a.clone();
    let mut compiler = LambdaCompiler::new();
    // The module the units read has a path, as in a build.
    let mut resolver = crate::js_ir::ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
    resolver.set_module_path_override("M", "./M.js".to_string());
    compiler.module_path_resolver = Some(resolver);
    let (_, check) = compiler.compile_deps_program_with_lower_check::<true>(a, root, Default::default());
    let check = check.expect("check mode");
    let crate::bir::shadow::LowerCheck::Supported(pair) = &check else { panic!("{what}: not supported") };
    let (names, projected) = (pair.stats.names, pair.stats.projected);
    if names.name_differences != 0 {
        // Prints the names of both sides.
        names_agree_printing(unit, root, None, false, false);
        println!("{}", crate::js_ir::print_deps_program_with_directives_and_options(&pair.programs[1], None, &[], false, false, false));
    }
    assert_eq!((pair.stats.names_compared, names.name_differences, names.finish_differences, names.free_differences), (1, 0, 0, 0), "{what}");
    crate::bir::shadow::check_lower(check, "Program.res", false).unwrap_or_else(|error| panic!("{what}: {error:#}"));
    projected.projected_reads + projected.projected_bound != 0
}

/// `let t0 = [..]; let run = (a, b) => ..; ...; export {..}`: the seed's
/// functions and blocks at the top level, some of them exported.
fn random_program(seed: u64) -> bool {
    let mut a = LamArena::new();
    let mut exported = Vec::new();
    let mut declared = Vec::new();
    let mut values = Vec::new();
    for at in 0..1 + seed % 4 {
        let bits = seed / 4 + at * 7;
        let value = unit_from(&mut a, seed.wrapping_mul(31).wrapping_add(at), 2 + (seed % 7) as i32, true, 10_000 * at as i32);
        let shape = Shape::ALL[(bits % 6) as usize];
        let var = id(["run", "t", "x"][(bits % 3) as usize], 100_000 + at as i32);
        let value = if bits.is_multiple_of(2) {
            let read = match declared.last() {
                Some(&(before, shape)) => field(&mut a, before, shape, (bits / 2 % 4) as usize),
                None => int(&mut a, 1),
            };
            let made = ext_call(&mut a, &[]);
            shape.make(&mut a, &[value, read, made])
        } else {
            value
        };
        if bits % 5 < 3 {
            exported.push(var);
        }
        declared.push((var, shape));
        values.push((var, value));
    }
    let reads: Vec<_> = exported.iter().map(|&var| a.var(var)).collect();
    use crate::lambda::lam_primitive::{Mutable, Primitive};
    let mut root = a.prim_raw(Primitive::Pmakeblock(crate::lambda::TagInfo::ModuleExport(exported), Mutable::Immutable), &reads, LamLoc::NONE);
    for (var, value) in values.into_iter().rev() {
        root = a.let_(LetKind::Strict, var, value, root);
    }
    // `let ext = globalThis.ext`: a program binds what it reads.
    let global = js_global(&mut a, "globalThis");
    let value = member(&mut a, global, "ext");
    root = a.let_(LetKind::Strict, Ident::new("ext", 13, IdentFlags::NONE), value, root);
    gate(a, root, &format!("program {seed}"))
}

/// Two thousand random units with block literals of every type, elements of
/// every class, reads and writes of them everywhere, blocks of recursive
/// groups, and what the units of the splice have: functions that are
/// spliced, rests, loops, both switches. Every eighth is compared once more
/// with its function copied, and every fourth seed makes a program with
/// blocks and functions at the top level, some exported.
///
/// `PROJECT_SEEDS` and `PROJECT_FROM` give another range.
#[test]
fn random_units_with_blocks_print_as_the_backend_in_use_prints_them() {
    let read = |name: &str, default: u64| std::env::var(name).ok().and_then(|value| value.parse().ok()).unwrap_or(default);
    let (seeds, from) = (read("PROJECT_SEEDS", 2_000), read("PROJECT_FROM", 0));
    let (mut compared, mut reads, mut bound, mut programs) = (0, 0, 0, 0);
    let mut failures = Failures::default();
    for seed in from..from + seeds {
        if let Some(unit) = failures.of(seed, || random_unit(seed, false, true)) {
            compared += 1;
            reads += usize::from(unit.projected.projected_reads != 0);
            bound += usize::from(unit.projected.projected_bound != 0);
        }
        if seed % 8 == 0 {
            failures.of(seed, || random_unit(seed, true, true));
        }
        if seed % 4 == 0 {
            programs += usize::from(failures.of(seed, || random_program(seed)));
        }
    }
    failures.none();
    println!("{seeds} units: {compared} compared, {reads} with a read replaced, {bound} with an element declared; {programs} programs of {} changed", seeds.div_ceil(4));
    assert!(reads * 4 > seeds as usize && bound * 4 > seeds as usize && programs * 16 > seeds as usize, "{reads} {bound} {programs}");
}

/// What one unit cost the rule, and its replay.
fn steps(lowered: &Lowered) -> [usize; 3] {
    let stats = &lowered.switch_stats;
    [stats.projected.steps(), stats.name_log_steps, stats.name_replay_steps]
}
/// Ten times the units cost ten times the steps, but for a constant (some of a first and a last).
fn linear(build: impl Fn(&mut LamArena, usize) -> Lam) -> [Lowered; 2] {
    let units = at_two_sizes(build);
    let (small, large) = (steps(&units[0]), steps(&units[1]));
    for (small, large) in small.into_iter().zip(large) {
        assert!(large <= 10 * small + 200, "{small} {large}");
    }
    units
}

#[test]
fn ten_thousand_elements_of_one_block_cost_one_step_each() {
    // Half of them are declared before it, and each is read once.
    let t = id("t", 10);
    let units = linear(|a, count| {
        let elements: Vec<_> = (0..count).map(|at| if at % 2 == 0 { a.var(first()) } else { ext_call(a, &[]) }).collect();
        let reads: Vec<_> = (0..count).map(|at| item(a, t, at)).collect();
        let body = ext_call(a, &reads);
        let body = let_block(a, LetKind::Strict, t, Shape::Tuple, &elements, body);
        lambda(a, &[first()], body)
    });
    let done = units[1].switch_stats.projected;
    assert_eq!((done.projected_elements, done.projected_sites, done.projected_reads, done.projected_bound), (10_000, 10_000, 10_000, 5_000));
    assert_eq!(done.steps(), 20_001);
}

#[test]
fn ten_thousand_fields_of_a_sparse_record_cost_one_step_each() {
    use crate::lambda::{FieldDbgInfo, lam_primitive::{Mutable, Primitive}};
    let t = id("t", 10);
    let units = linear(|a, count| {
        let elements = vec![a.var(first()); count];
        let mut tag = crate::lambda::TagInfo::record((0..count).map(|at| (format!("f{}", 2 * at), false)).collect(), crate::parser::ast::MutableFlag::Immutable);
        let crate::lambda::TagInfo::Record(record) = &mut tag else { unreachable!() };
        record.sparse = Some(crate::lambda::lam_tag_info::SparseFields::for_test(2 * count, (0..count as u32).map(|at| 2 * at).collect()));
        let block = a.prim_raw(Primitive::Pmakeblock(tag, Mutable::Immutable), &elements, LamLoc::NONE);
        let reads: Vec<_> = (0..count).map(|at| {
            let object = a.var(t);
            let name = crate::name::Name::new(&format!("f{at}"));
            a.prim_raw(Primitive::Pfield(at as i32, FieldDbgInfo::Record { name }), &[object], LamLoc::NONE)
        }).collect();
        let body = ext_call(a, &reads);
        let body = a.let_(LetKind::Strict, t, block, body);
        lambda(a, &[first()], body)
    });
    let done = units[1].switch_stats.projected;
    assert_eq!((done.steps(), done.projected_reads), (20_001, 10_000));
}

#[test]
fn ten_thousand_blocks_in_blocks_cost_one_step_each() {
    // `let t_i = [t_(i-1)[0], ext()]`, each in the function of the one
    // before: `() => { let t_i = ..; ext(t_i); ext(() => ..) }`. Nothing
    // reads the last one, which is dead when its list closes.
    for nested in [false, true] {
        let units = linear(|a, count| {
            let mut body = a.const_(C::JsNull);
            for at in (1..=count as i32).rev() {
                let (before, t) = (id("t", 100 + at - 1), id("t", 100 + at));
                let elements = [if at == 1 { a.var(first()) } else { item(a, before, 0) }, ext_call(a, &[])];
                if nested && at != count as i32 {
                    let inner = lambda(a, &[], body);
                    body = ext_call(a, &[inner]);
                }
                body = let_block(a, LetKind::Strict, t, Shape::Tuple, &elements, body);
            }
            lambda(a, &[first()], body)
        });
        let done = units[1].switch_stats.projected;
        assert_eq!((done.projected_blocks, done.projected_elements, done.projected_reads), (9_999, 19_998, 9_999), "{nested}");
        assert_eq!(done.steps(), 39_996, "{nested}");
    }
}

#[test]
fn the_functions_around_the_reads_of_a_recursive_block_are_passed_once() {
    // `let rec x = [() => 1, () => 2] in () => { ext(x[0]); () => { ext(x[0]);
    // ... } }`, and the same in the function of the block itself.
    let (x, f) = (id("x", 10), id("f", 11));
    for before in [false, true] {
        let units = linear(|a, count| {
            let mut body = a.const_(C::JsNull);
            for _ in 0..count {
                let inner = lambda(a, &[], body);
                let args = [item(a, x, 0), inner];
                body = ext_call(a, &args);
            }
            let deep = lambda(a, &[], body);
            let one = int(a, 1);
            let constant = lambda(a, &[], one);
            let two = int(a, 2);
            let other = lambda(a, &[], two);
            let block = Shape::Tuple.make(a, &[constant, other]);
            let body = if before {
                let used = ext_of(a, &[f, x]);
                a.letrec(&[(f, deep), (x, block)], used)
            } else {
                let used = a.var(x);
                let body = ext_call(a, &[deep, used]);
                a.letrec(&[(x, block)], body)
            };
            lambda(a, &[first()], body)
        });
        let done = units[1].switch_stats.projected;
        assert_eq!(done.projected_reads, if before { 0 } else { 10_000 });
        assert_eq!(done.projected_climbed, 10_000);
    }
}

#[test]
fn ten_thousand_declarations_without_a_block_cost_the_rule_nothing() {
    // `let x_i = ext(); ext(x_i)`: the replay reads the count of each where
    // it is, and takes the steps it took.
    let units = linear(|a, count| {
        let mut body = a.const_(C::JsNull);
        for at in 0..count as i32 {
            let x = id("x", 100 + at);
            let used = ext_of(a, &[x]);
            let rest = a.seq_raw(used, body);
            let value = ext_call(a, &[]);
            body = a.let_(LetKind::Strict, x, value, rest);
        }
        lambda(a, &[], body)
    });
    assert_eq!(units.each_ref().map(|unit| unit.switch_stats.projected), [Default::default(); 2]);
}

#[test]
fn a_warm_unit_allocates_only_its_new_variables() {
    // The second unit of the storage, with no element that needs a variable;
    // then with one per block, whose names are interned the first time.
    for own in [false, true] {
        let mut a = LamArena::new();
        let mut body = a.const_(C::JsNull);
        for at in 0..1_000 {
            let t = id("t", 100 + at);
            let elements = [a.var(first()), if own { ext_call(&mut a, &[]) } else { int(&mut a, 1) }];
            let args = [item(&mut a, t, 0), item(&mut a, t, 1), a.var(t)];
            let used = ext_call(&mut a, &args);
            let rest = a.seq_raw(used, body);
            body = let_block(&mut a, LetKind::Strict, t, Shape::Tuple, &elements, rest);
        }
        let root = lambda(&mut a, &[first()], body);
        let again = warm_end(&a, root)[1][4];
        if own {
            assert!(again < 40, "the columns of the variables grow by doubling: {again}");
        } else {
            assert_eq!(again, 0);
        }
    }
}

#[test]
fn a_global_in_a_declaration_that_is_not_printed_is_decided() {
    // `let {location, ...r} = a; switch (r) { .. let x = location; .. }`,
    // where nothing reads `x`: the field keeps its name, because the global
    // below it is `globalThis.location` in the pass too, and the same with
    // the reference in a function.
    let (t, x) = (id("location", 10), id("x", 11));
    for nested in [false, true] {
        let build = |a: &mut LamArena| {
            let (p, f) = (id("p", 12), id("f", 14));
            let mut argument = js_global(a, "location");
            if nested {
                let read = ext_call(a, &[argument]);
                argument = lambda(a, &[], read);
            }
            // The splice declares the argument that `f` does not read.
            let two = int(a, 2);
            let function = lambda(a, &[p], two);
            let applied = call_of(a, f, &[argument]);
            let body = a.let_(LetKind::Strict, f, function, applied);
            let used = ext_of(a, &[t, t, x]);
            let body = a.seq_raw(used, body);
            let (one, two) = (ext_call(a, &[]), ext_call(a, &[]));
            let body = a.let_(LetKind::Strict, x, two, body);
            let body = a.let_(LetKind::Strict, t, one, body);
            lambda(a, &[first()], body)
        };
        rule(build);
        let (text, marked) = new_text(build, None, &[2, 6]);
        super::splice_tests::on_both(build);
        assert!(marked == 1 && text.contains("let location = ext();"), "{text}");
    }
}
