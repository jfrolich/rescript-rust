//! The shake (`shake.rs`) against the pass of the backend in use,
//! `lambda/js_shake.rs`, on whole programs: declarations and statements at the
//! top level, some exported.
use super::splice_tests::{Failures, Shape, call_of, ext_of, id, int, lambda, unit_from, warm_end};
use super::super::shake::Shaken;
use super::*;
use crate::lambda::LamLoc;
use crate::lambda::lam_primitive::{Mutable, Primitive};

/// An item of the top level.
enum Top {
    Let(LetKind, Ident, Lam),
    Rec(Vec<(Ident, Lam)>),
    Do(Lam),
}
use Top::{Do, Rec};
fn declare(var: Ident, value: Lam) -> Top {
    Top::Let(LetKind::Strict, var, value)
}

/// `let ext = globalThis.ext; items; export {exports}`.
fn program(a: &mut LamArena, items: Vec<Top>, exports: &[Ident]) -> Lam {
    let reads: Vec<_> = exports.iter().map(|&var| a.var(var)).collect();
    let mut root = a.prim_raw(Primitive::Pmakeblock(crate::lambda::TagInfo::ModuleExport(exports.to_vec()), Mutable::Immutable), &reads, LamLoc::NONE);
    for item in items.into_iter().rev() {
        root = match item {
            Top::Let(kind, var, value) => a.let_(kind, var, value, root),
            Rec(group) => a.letrec(&group, root),
            Do(value) => a.seq_raw(value, root),
        };
    }
    let global = js_global(a, "globalThis");
    let value = super::splice_tests::member(a, global, "ext");
    a.let_(LetKind::Strict, Ident::new("ext", 13, IdentFlags::NONE), value, root)
}

/// The module `M` has a path and an effect, `Pure` a path and none.
fn resolver() -> crate::js_ir::ModulePathResolver {
    let mut resolver = crate::js_ir::ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
    resolver.set_module_path_override("M", "./M.js".to_string());
    resolver.set_module_path_override("Pure", "./Pure.js".to_string());
    resolver.set_bir_test_pure("Pure");
    resolver
}

/// The programs of both backends for the unit `build` gives, by the gate of
/// check mode: equal texts, imports, names and free lists. Returns the text and
/// what the shake did.
fn shaken_unit(build: impl Fn(&mut LamArena) -> Lam, what: &str) -> (String, Shaken) {
    shaken_pair(build, what).unwrap_or_else(|[text, in_use]| panic!("{what}\n--- new\n{text}\n--- in use\n{in_use}"))
}
/// `shaken_unit`, or the two texts when they differ: that of the lowering first.
fn shaken_pair(build: impl Fn(&mut LamArena) -> Lam, what: &str) -> Result<(String, Shaken), [String; 2]> {
    let mut a = LamArena::new();
    let root = build(&mut a);
    let required = crate::lambda::lam_compile::collect_possible_required_modules_in_arena(&a, root);
    let mut compiler = LambdaCompiler::new();
    compiler.module_path_resolver = Some(resolver());
    // Not simplified: the passes on the Lambda term remove most of what the
    // shake is asked about (lam_compile_main.ml:372).
    compiler.awaited_units = crate::lambda::lam_compile_main::awaited_units(&a, root);
    compiler.assignable = crate::lambda::lambda_traverse::arena_assigned_variables(&a, root);
    let (_, check) = compiler.compile_simplified::<true>(a, root, required);
    let check = check.expect("check mode");
    let crate::bir::shadow::LowerCheck::Supported(pair) = &check else {
        panic!("{what}: {:?}", crate::bir::shadow::check_lower(check, "Program.res", false))
    };
    let resolver = resolver();
    let print = |p: &JsDepsProgram| crate::js_ir::print_deps_program_with_directives_and_options(p, Some(&resolver), &[], false, false, false);
    let (in_use, text) = (print(&pair.programs[0]), print(&pair.programs[1]));
    if text != in_use {
        return Err([text, in_use]);
    }
    let modules = |at: usize| pair.programs[at].modules.iter().map(|module| (module.id.name().to_owned(), module.dynamic_import)).collect::<Vec<_>>();
    assert_eq!(modules(1), modules(0), "{what}");
    let names = pair.stats.names;
    assert_eq!((pair.stats.names_compared, names.name_differences, names.finish_differences, names.free_differences), (1, 0, 0, 0), "{what}\n{text}");
    assert_eq!(pair.stats.replayed.unnamed_references, 0, "{what}\n{text}");
    let shaken = pair.stats.shaken;
    crate::bir::shadow::check_lower(check, "Program.res", false).unwrap_or_else(|error| panic!("{what}: {error:#}"));
    Ok((text, shaken))
}
/// `shaken_unit` of `program`.
fn shaken(build: impl Fn(&mut LamArena) -> (Vec<Top>, Vec<Ident>), what: &str) -> (String, usize) {
    let (text, done) = shaken_unit(|a| {
        let (items, exports) = build(a);
        program(a, items, &exports)
    }, what);
    (text, done.shaken_removed)
}
/// `() => ext(vars)`.
fn reads(a: &mut LamArena, vars: &[Ident]) -> Lam {
    let body = ext_of(a, vars);
    lambda(a, &[], body)
}
fn has(text: &str, name: &str) -> bool {
    text.contains(&format!("function {name}(")) || text.contains(&format!("let {name} ")) || text.contains(&format!("let {name};"))
}
fn module(a: &mut LamArena, name: &str) -> Lam {
    let module = a.global_module(Ident::create_persistent(name));
    a.prim_raw(Primitive::Pfield(0, crate::lambda::FieldDbgInfo::Module { name: crate::name::Name::new("m") }), &[module], LamLoc::NONE)
}

const F: fn() -> [Ident; 5] = || [id("f", 20), id("g", 21), id("h", 22), id("x", 23), id("y", 24)];

#[test]
fn exports_effects_and_what_they_read_stay() {
    // A chain `f` -> `g` -> `h`, read by nothing, by an export, by a
    // declaration with an effect, by a statement with one.
    let [f, g, h, x, _] = F();
    for by in 0..4 {
        let (text, removed) = shaken(|a| {
            let (three, two, one) = (reads(a, &[]), reads(a, &[h, h]), reads(a, &[g, g]));
            let mut items = vec![declare(h, three), declare(g, two), declare(f, one)];
            let mut exports = vec![x];
            match by {
                0 => { let value = int(a, 1); items.push(declare(x, value)) }
                1 => exports = vec![f],
                2 => { let value = ext_of(a, &[f, f]); items.push(declare(x, value)) }
                _ => {
                    let value = ext_of(a, &[f, f]);
                    let one = int(a, 1);
                    items.extend([Do(value), declare(x, one)]);
                }
            }
            (items, exports)
        }, "a chain");
        assert_eq!((has(&text, "f"), has(&text, "g"), has(&text, "h")), (by != 0, by != 0, by != 0), "{by} {text}");
        assert!((removed == 0) == (by != 0), "{by} {removed}");
    }
}

#[test]
fn a_declaration_read_only_by_its_own_function_leaves() {
    // `let rec f = () => ext(f, f)`; `ext`, which only it calls, leaves too.
    let [f, g, _, x, _] = F();
    let (text, removed) = shaken(|a| {
        let own = reads(a, &[f, f]);
        let one = int(a, 1);
        (vec![Rec(vec![(f, own)]), declare(x, one)], vec![x])
    }, "itself");
    assert!(!has(&text, "f") && removed == 2, "{text}");
    let (text, _) = shaken(|a| {
        let (own, read) = (reads(a, &[f, f]), reads(a, &[f, f]));
        (vec![Rec(vec![(f, own)]), declare(g, read)], vec![g])
    }, "itself, and an export");
    assert!(has(&text, "f"), "{text}");
}

#[test]
fn a_cycle_lives_when_one_of_it_does() {
    // `f` -> `g` -> `h` -> `f`: read by nothing, and entered at each of the
    // three by an export of its own; a cycle of two beside it never.
    let [f, g, h, x, y] = F();
    for entered in 0..4 {
        for exported in [false, true] {
            let (text, _) = shaken(|a| {
                let group = vec![(f, reads(a, &[g, g])), (g, reads(a, &[h, h])), (h, reads(a, &[f, f]))];
                let (p, q) = (id("p", 40), id("q", 41));
                let other = vec![(p, reads(a, &[q, q])), (q, reads(a, &[p, p]))];
                let mut items = vec![Rec(group), Rec(other)];
                let mut exports = vec![x];
                let value = int(a, 1);
                items.push(declare(x, value));
                if entered > 0 {
                    let of = [f, g, h][entered - 1];
                    if exported {
                        exports.push(of);
                    } else {
                        let read = reads(a, &[of, of]);
                        items.push(declare(y, read));
                        exports.push(y);
                    }
                }
                (items, exports)
            }, "a cycle");
            for name in ["f", "g", "h"] {
                assert_eq!(has(&text, name), entered != 0, "{entered} {name} {text}");
            }
            assert!(!has(&text, "p") && !has(&text, "q"), "{text}");
        }
    }
}

#[test]
fn an_assignment_keeps_the_variable_it_writes() {
    // `let x = 1; x = 2`, and the assignment in a function nothing needs.
    let [f, _, _, x, y] = F();
    for inside in [false, true] {
        let (text, _) = shaken(|a| {
            let (one, two, three) = (int(a, 1), int(a, 2), int(a, 3));
            let write = a.assign(x, two);
            let item = if inside { let f_ = lambda(a, &[], write); declare(f, f_) } else { Do(write) };
            (vec![Top::Let(LetKind::Variable, x, one), item, declare(y, three)], vec![y])
        }, "an assignment");
        assert_eq!(has(&text, "x"), !inside, "{text}");
        assert!(!has(&text, "f"), "{text}");
    }
}

#[test]
fn a_statement_goes_when_nothing_in_it_has_an_effect() {
    // Each kind of statement at the top, without an effect and with one, and
    // the function `f` it reads.
    let [f, _, _, x, y] = F();
    let i = id("i", 50);
    let mut left = Vec::new();
    for kind in 0..10 {
        for effect in [false, true] {
            let (text, _) = shaken(|a| {
                let function = reads(a, &[]);
                let part = |a: &mut LamArena| if effect { ext_of(a, &[f, f]) } else { a.var(f) };
                let item = match kind {
                    0 => part(a),
                    1 => { let (test, no) = (a.var(y), a.unit()); let yes = part(a); a.if_raw(test, yes, no) }
                    2 => { let (from, to) = (int(a, 0), int(a, 3)); let body = part(a); a.for_(i, from, to, crate::lambda::DirectionFlag::Upto, body) }
                    3 => { let of = a.var(y); let body = part(a); a.for_of(i, of, body) }
                    4 => { let (test, body) = (a.false_(), part(a)); a.while_(test, body) }
                    5 => { let (body, no) = (part(a), a.unit()); a.try_(body, i, no) }
                    // A declaration in a branch, read or not.
                    6 | 7 => {
                        let (test, no) = (a.var(y), a.unit());
                        let value = part(a);
                        let rest = if kind == 6 { ext_of(a, &[i, i]) } else { a.unit() };
                        let yes = a.let_(LetKind::Strict, i, value, rest);
                        a.if_raw(test, yes, no)
                    }
                    // The bound of a loop is read.
                    8 => { let (from, to, body) = (int(a, 0), a.var(y), part(a)); a.for_(i, from, to, crate::lambda::DirectionFlag::Downto, body) }
                    // The first value is held before the statements of the
                    // bound: a declaration that only the loop refers to.
                    _ => { let body = part(a); held_loop(a, i, y, body) }
                };
                let (test, one) = (ext_call(a, &[]), int(a, 1));
                (vec![declare(y, test), declare(f, function), Do(item), declare(x, one)], vec![x])
            }, "a statement");
            left.push((kind, effect, has(&text, "f")));
        }
    }
    assert!(left.iter().any(|&(_, effect, stays)| effect && stays) && left.iter().any(|&(_, effect, stays)| !effect && !stays), "{left:?}");
}

/// `for i in of.a to (try of catch { | _ => 1 }) { body }`, which prints as `let
/// i = of.a; .. for (; i <= tmp; ++i) ..`.
fn held_loop(a: &mut LamArena, i: Ident, of: Ident, body: Lam) -> Lam {
    let (record, tried, caught) = (a.var(of), a.var(of), int(a, 1));
    let from = super::splice_tests::member(a, record, "a");
    let to = a.try_(tried, id("e", i.stamp() + 500_000), caught);
    a.for_(i, from, to, crate::lambda::DirectionFlag::Upto, body)
}

/// `x => switch x { | Number(_) => ext("n") | Object(_) => ext("o") | _ =>
/// other }` over a variant without tags whose literal 42 no clause names: `other`
/// prints under `x === 42` and at the end.
fn printed_twice(a: &mut LamArena, x: Ident, other: Lam) -> Lam {
    use crate::types::{VariantBlockType as Kind, VariantLiteralTag};
    let kinds = vec![Kind::Number, Kind::Object];
    untagged_switch(a, x, (vec![VariantLiteralTag::Int(42)], kinds.clone()), kinds, other)
}

/// `switch x { | named[0](_) => ext("n") | named[1](_) => ext("o") | _ => other }`
/// over the variant without tags that has `literals` and `kinds`.
fn untagged_switch(
    a: &mut LamArena,
    x: Ident,
    (literal_tags, block_types): (Vec<crate::types::VariantLiteralTag>, Vec<crate::types::VariantBlockType>),
    named: Vec<crate::types::VariantBlockType>,
    other: Lam,
) -> Lam {
    use crate::lambda::lam_constant::Constant;
    use crate::lambda::{SwitchDispatch, SwitchKey};
    use crate::types::{VariantBlock, VariantConstructorCase as Case, VariantLiteralTag, VariantMatchingFacts, VariantTag};
    let blocks: Vec<_> = named
        .into_iter()
        .map(|block_type| {
            let name = format!("{block_type:?}");
            let tag = VariantTag { name: crate::name::Name::new(&name), literal: VariantLiteralTag::String(name) };
            SwitchKey::Constructor(Case::Block(VariantBlock::Untagged { tag, block_type }))
        })
        .collect();
    let clauses = ["n", "o"].map(|text| {
        let argument = a.const_(Constant::String(text.into()));
        ext_call(a, &[argument])
    });
    let actions = a.add_list(&[clauses[0], clauses[1], other]);
    let facts = VariantMatchingFacts { tag_name: None, literal_tags, block_types };
    let header = a.add_switch(false, [], false, blocks, true, SwitchDispatch::Variant(facts));
    let scrutinee = a.var(x);
    a.switch_raw(scrutinee, actions, header)
}

/// The copies of a clause share its identifiers in the backend in use, so both
/// print the same names, and a function each calls once is called twice, which
/// keeps its declaration.
#[test]
fn a_clause_that_prints_twice_prints_the_same_names() {
    let [f, _, _, x, _] = F();
    let (i, k, g, z) = (id("i", 60), id("k", 61), id("g", 62), id("z", 63));
    let texts = ["a variable", "a held loop", "a function that keeps it", "a function called once"].map(|what| {
        let (text, _) = shaken(|a| {
            let value = ext_call(a, &[]);
            let other = match what {
                "a variable" => {
                    let read = ext_of(a, &[k, k]);
                    a.let_(LetKind::Strict, k, value, read)
                }
                "a held loop" => {
                    let read = ext_of(a, &[i]);
                    let held = held_loop(a, i, k, read);
                    a.let_(LetKind::Strict, k, value, held)
                }
                "a function that keeps it" => {
                    let read = ext_of(a, &[k, z]);
                    let function = lambda(a, &[z], read);
                    let given = ext_call(a, &[function]);
                    a.let_(LetKind::Strict, k, value, given)
                }
                _ => {
                    let read = ext_of(a, &[z, z]);
                    let function = lambda(a, &[z], read);
                    let argument = a.var(x);
                    let called = call_of(a, g, &[argument]);
                    a.let_(LetKind::Strict, g, function, called)
                }
            };
            let body = printed_twice(a, x, other);
            let function = lambda(a, &[x], body);
            (vec![declare(f, function)], vec![f])
        }, what);
        text
    });
    for (text, twice) in texts.iter().zip(["let k = ext();", "let i = k.a;", "let k = ext();", "let g = "]) {
        assert_eq!(text.matches(twice).count(), 2, "{text}");
        assert!(["i$1", "k$1", "g$1"].iter().all(|name| !text.contains(name)), "{text}");
    }
}

/// A reference that is written `globalThis.location` reserves the name
/// `globalThis` and not `location`: OCaml qualifies before it names
/// (js_pass_external_shadow.ml), so the local that shadows the global keeps its
/// name in the function with the reference, and one named `globalThis` does not.
#[test]
fn a_local_keeps_the_name_of_the_global_it_shadows() {
    let [f, _, _, x, _] = F();
    let (location, p) = (id("location", 60), id("p", 61));
    for (outer, printed) in [("k", "let k = "), ("globalThis", "let $$globalThis$1 = ")] {
        let outer = id(outer, 62);
        let (text, _) = shaken(|a| {
            // `x => { let outer = ext(); let location = ext();
            // ext(p => ext(<the global>, p, outer), location, location, outer) }`
            let (global, read, kept) = (js_global(a, "location"), a.var(p), a.var(outer));
            let inner = ext_call(a, &[global, read, kept]);
            let function = lambda(a, &[p], inner);
            let (one, two, three) = (a.var(location), a.var(location), a.var(outer));
            let last = ext_call(a, &[function, one, two, three]);
            let (value, other) = (ext_call(a, &[]), ext_call(a, &[]));
            let body = a.let_(LetKind::Strict, location, value, last);
            let body = a.let_(LetKind::Strict, outer, other, body);
            let function = lambda(a, &[x], body);
            (vec![declare(f, function)], vec![f])
        }, "a global a local shadows");
        assert!(text.contains("(globalThis.location,") && text.contains("let location = ") && text.contains(printed), "{text}");
    }
}

/// `location => { for i in 0 to <the global> { ext(i, location) } }`: the bound
/// prints as `globalThis.location`, a read of a member, which the loop computes
/// once under a name of its own.
#[test]
fn a_bound_read_from_global_this_has_a_name() {
    let [f, ..] = F();
    let (location, i) = (id("location", 60), id("i", 61));
    let (text, _) = shaken(|a| {
        let (from, to) = (int(a, 0), js_global(a, "location"));
        let body = ext_of(a, &[i, location]);
        let body = a.for_(i, from, to, crate::lambda::DirectionFlag::Upto, body);
        let function = lambda(a, &[location], body);
        (vec![declare(f, function)], vec![f])
    }, "a bound a parameter shadows");
    assert!(text.contains("i_finish = globalThis.location; i <= i_finish;"), "{text}");
}

/// A clause that stands once as the default and once for a literal is compiled
/// for each (compiler/core/lam_compile.ml:983), so the variable the lowering
/// makes in it is another one in each place. Sharing it fails.
#[test]
fn a_clause_for_a_literal_and_the_default_has_two_temporaries() {
    let [f, _, _, x, y] = F();
    let (text, _) = shaken(|a| {
        let (tried, caught) = (ext_call(a, &[]), int(a, 1));
        let value = a.try_(tried, id("e", 60), caught);
        let other = ext_call(a, &[value]);
        let body = printed_twice(a, x, other);
        let function = lambda(a, &[x], body);
        let one = int(a, 1);
        (vec![declare(y, one), declare(f, function)], vec![f, y])
    }, "a clause with a temporary");
    assert!(["let tmp;", "let tmp$1;"].iter().all(|name| text.matches(name).count() == 1), "{text}");
}

/// A default that is reached by two checks is one block in OCaml
/// (compiler/core/lam_compile.ml:983), so the variable the lowering makes in it
/// is one in both places, and the two branches are one. Another variable in each
/// place prints the default twice.
#[test]
fn a_default_behind_two_checks_has_one_temporary() {
    use crate::types::{ClassBlocks, ShapeAllocation, VariantBlockType as Kind, VariantInstance};
    let [f, _, _, x, _] = F();
    let (text, _) = shaken(|a| {
        let (tried, caught) = (ext_call(a, &[]), int(a, 1));
        let value = a.try_(tried, id("e", 60), caught);
        let other = ext_call(a, &[value]);
        let array = Kind::Instance(VariantInstance::Array(ShapeAllocation::TUPLE_ARRAY));
        let class = Kind::Instance(VariantInstance::Class { name: "Date".into(), ancestors: vec![], blocks: ClassBlocks::fresh(0) });
        let named = vec![class, Kind::Function];
        // An array goes to the default before the class is asked for, an object
        // behind the function.
        let kinds = vec![array, named[0].clone(), named[1].clone(), Kind::Object];
        let body = untagged_switch(a, x, (vec![], kinds), named, other);
        let function = lambda(a, &[x], body);
        (vec![declare(f, function)], vec![f])
    }, "a default behind two checks");
    assert_eq!((text.matches("let tmp;").count(), text.matches("tmp$1").count()), (1, 0), "{text}");
}

#[test]
fn a_loop_keeps_the_declaration_of_its_variable() {
    // One loop after the other and one in the bound of the other; the body is
    // an effect, or nothing and all of it goes.
    let [f, _, _, x, y] = F();
    let (i, k) = (id("i", 60), id("k", 61));
    for nested in [false, true] {
        for effect in [false, true] {
            let (text, _) = shaken(|a| {
                let value = ext_call(a, &[]);
                let part = |a: &mut LamArena| if effect { ext_call(a, &[]) } else { a.unit() };
                let (one, two) = (part(a), part(a));
                let (first, second) = (held_loop(a, i, y, one), held_loop(a, k, y, two));
                let mut items = vec![declare(y, value)];
                if nested {
                    // `for f in y.a to { first; second; 3 }`.
                    let three = int(a, 3);
                    let rest = a.seq_raw(second, three);
                    let to = a.seq_raw(first, rest);
                    let record = a.var(y);
                    let from = super::splice_tests::member(a, record, "a");
                    let body = part(a);
                    items.push(Do(a.for_(f, from, to, crate::lambda::DirectionFlag::Upto, body)));
                } else {
                    items.extend([Do(first), Do(second)]);
                }
                let one = int(a, 1);
                items.push(declare(x, one));
                (items, vec![x])
            }, "held loops");
            assert_eq!((has(&text, "i"), has(&text, "k"), has(&text, "f")), (effect, effect, effect && nested), "{text}");
        }
    }
}

#[test]
fn a_dead_declaration_reserves_a_name_in_a_function_and_none_at_the_top() {
    // Two `f` and two `x`, of which the first or the second is needed by
    // nothing, and a function that has one of its own.
    let [f, g, _, x, y] = F();
    let (f2, x2, x3) = (id("f", 60), id("x", 61), id("x", 62));
    for first in [false, true] {
        let (text, removed) = shaken(|a| {
            let dead = { let body = ext_of(a, &[x3, x3]); let value = ext_call(a, &[]); let body = a.let_(LetKind::Strict, x3, value, body); let own = ext_of(a, &[f2, f2]); let body = a.seq_raw(own, body); lambda(a, &[], body) };
            let live = reads(a, &[x, x]);
            let (value, inner) = (ext_call(a, &[]), ext_call(a, &[]));
            let own = { let used = ext_of(a, &[x2, x2, y]); let body = a.let_(LetKind::Strict, x2, inner, used); lambda(a, &[], body) };
            let mut items = vec![declare(x, value), declare(y, own)];
            items.insert(usize::from(!first), Rec(vec![(f2, dead)]));
            items.insert(if first { 2 } else { 1 }, declare(f, live));
            let read = reads(a, &[f, f]);
            items.push(declare(g, read));
            (items, vec![g, y])
        }, "equal names");
        assert!(removed == 1 && !text.contains("f$1") && !text.contains("x$1"), "{text}");
    }
}

#[test]
fn a_function_literal_that_was_dropped_reserves_no_name() {
    // THREE_TREES 11.4, "T6u: the seal", decision 12: `let g = c => { c ? (()
    // => ext(x)) : ext(); let x' = ext(); ext(x', x') }` under a top-level
    // `x`: `x'` keeps its name.
    let [_, g, _, x, _] = F();
    let (c, x2) = (id("c", 60), id("x", 61));
    for exported in [false, true] {
        let (text, _) = shaken(|a| {
            let value = ext_call(a, &[]);
            let (test, dropped, effect) = (a.var(c), reads(a, &[x, x]), ext_call(a, &[]));
            let choice = a.if_raw(test, dropped, effect);
            let inner = ext_call(a, &[]);
            let used = ext_of(a, &[x2, x2]);
            let body = a.let_(LetKind::Strict, x2, inner, used);
            let body = a.seq_raw(choice, body);
            let function = lambda(a, &[c], body);
            (vec![declare(x, value), declare(g, function)], if exported { vec![g, x] } else { vec![g] })
        }, "a dropped literal");
        assert!(!text.contains("x$1"), "{text}");
    }
}

#[test]
fn a_module_that_only_a_removed_statement_names_is_imported_for_its_effect() {
    // `let f = () => ext(M.m)`; in a function that stays, a declaration that
    // is dead names its module all the same.
    let [f, _, _, x, y] = F();
    for (name, effect) in [("M", true), ("Pure", false)] {
        for (at, imported) in [("removed", effect), ("exported", true), ("dead inside", true)] {
            let (text, _) = shaken(|a| {
                let member = module(a, name);
                let body = if at == "dead inside" {
                    // `let y = [M.m, ext()]; ext(y[1])`.
                    let elements = [member, ext_call(a, &[])];
                    let read = { let block = a.var(y); Shape::Tuple.read(a, block, 1) };
                    let used = ext_call(a, &[read]);
                    let block = Shape::Tuple.make(a, &elements);
                    a.let_(LetKind::Strict, y, block, used)
                } else {
                    ext_call(a, &[member])
                };
                let function = lambda(a, &[], body);
                let one = int(a, 1);
                (vec![declare(f, function), declare(x, one)], if at == "removed" { vec![x] } else { vec![x, f] })
            }, at);
            assert_eq!(text.contains(&format!("\"./{name}.js\"")), imported, "{name} {at} {text}");
        }
    }
}

#[test]
fn a_module_of_the_unit_named_like_a_runtime_module_is_an_import_of_its_own() {
    // The file `Primitive_option.res`, in a unit that also unwraps an option:
    // `let x = Primitive_option.m(); let y = <valFromOption>(ext())`. OCaml writes
    // one import for both, and the program calls a function the import does
    // not have ("forms where OCaml's program does not run", 12). The names of
    // the imports are the replay's, which no printer reads yet: they are
    // written into the program here, and the program is run.
    let name = "Primitive_option";
    let [_, _, _, x, y] = F();
    let files = [("./Own.js", "exports.m = () => 1;\n"), ("./Runtime.js", "exports.valFromOption = value => value + 1;\n")];
    for own_first in [true, false] {
        let mut a = LamArena::new();
        let member = module(&mut a, name);
        let own = call(&mut a, member, &[]);
        let option = ext_call(&mut a, &[]);
        let unwrapped = a.prim_raw(Primitive::PvalFromOption, &[option], LamLoc::NONE);
        let mut items = vec![declare(x, own), declare(y, unwrapped)];
        if !own_first { items.reverse() }
        let root = program(&mut a, items, &[x, y]);
        let mut paths = resolver();
        paths.set_bir_test_path(name, files[0].0);
        let input = bridge::import_for_lowering(&a, root).unwrap();
        let mut lowered = lower_with(input, Options { resolver: Some(&paths), ..Options::default() }).unwrap();
        assert_eq!(lowered.modules.len(), 2);
        let mut names: Vec<_> = Vec::new();
        for (at, given) in lowered.printed.modules.iter().enumerate() {
            let module = &mut lowered.program.arena.pools.j_modules[at];
            let given = given.as_ref().expect("both are named").to_string();
            let runtime = matches!(module.kind, crate::js_ir::Kind::Runtime);
            paths.set_module_path_override(&given, files[usize::from(runtime)].0.to_string());
            module.id = Ident::create_persistent(&given);
            names.push(given);
        }
        names.sort();
        assert_eq!(names, [name, "Primitive_option$1"]);
        let modules = lowered.modules.iter().map(|import| lowered.program.arena.pools.j_modules[import.index()].clone()).collect();
        let exported = bridge_j::export_lowered(&lowered.program).unwrap().program;
        let mut unit = LambdaCompiler::bir_unit_program(exported.program.arena, exported.program.block, lowered.exports.clone());
        unit.modules = modules;
        let text = crate::js_ir::print_deps_program_with_directives_and_options(&unit, Some(&paths), &[], false, false, false);
        let main = "globalThis.ext = () => 5;\nconst unit = require(\"./Unit.js\");\nconsole.log(unit.x, unit.y);\n";
        let directory = std::env::temp_dir().join(format!("rescript-own-module-{}-{own_first}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        let written = [files[0], files[1], ("./Unit.js", text.as_str()), ("./main.js", main)];
        for (file, text) in written {
            std::fs::write(directory.join(file), text).unwrap();
        }
        let run = std::process::Command::new("node").arg(directory.join("main.js")).output().expect("node runs");
        for (file, _) in written {
            std::fs::remove_file(directory.join(file)).unwrap();
        }
        std::fs::remove_dir(&directory).unwrap();
        assert_eq!(String::from_utf8_lossy(&run.stdout), "1 6\n", "{text}\n{}", String::from_utf8_lossy(&run.stderr));
    }
}

/// `Primitive_option` as the source names it (`own`), as the compiler asks
/// for it to unwrap an option (`unwrap`) and for `Some(value)` (`some`), in the
/// order of `parts`, each the value of a declaration of its own that is
/// exported, or of a dead one (`dead`). The kind of the one entry.
fn kind_of_shared(parts: &[&str]) -> crate::js_ir::Kind {
    let mut a = LamArena::new();
    let (mut items, mut exports) = (vec![], vec![]);
    for (at, part) in parts.iter().enumerate() {
        let argument = ext_call(&mut a, &[]);
        let value = match *part {
            "own" => { let member = module(&mut a, "Primitive_option"); call(&mut a, member, &[]) }
            "dead" => { let member = module(&mut a, "Primitive_option"); lambda(&mut a, &[], member) }
            "unwrap" => a.prim_raw(Primitive::PvalFromOption, &[argument], LamLoc::NONE),
            "some" => a.prim_raw(Primitive::Psome, &[argument], LamLoc::NONE),
            other => panic!("{other}"),
        };
        let name = id("p", 70 + at as i32);
        items.push(declare(name, value));
        if *part != "dead" { exports.push(name) }
    }
    let root = program(&mut a, items, &exports);
    let required = crate::lambda::lam_compile::collect_possible_required_modules_in_arena(&a, root);
    let mut compiler = LambdaCompiler::new();
    let paths = resolver();
    paths.set_bir_test_path("Primitive_option", &paths.resolve_module_path(&crate::lambda::lam_compile::runtime_module_id("Primitive_option")).unwrap());
    compiler.module_path_resolver = Some(paths);
    let (_, check) = compiler.compile_simplified::<true>(a, root, required);
    let check = check.expect("check mode");
    let crate::bir::shadow::LowerCheck::Supported(pair) = &check else { panic!("{parts:?}") };
    let [module] = &pair.programs[1].modules[..] else { panic!("{parts:?} {:?}", pair.programs[1].modules) };
    let kind = module.kind.clone();
    crate::bir::shadow::check_lower(check, "Program.res", false).unwrap_or_else(|error| panic!("{parts:?}: {error:#}"));
    kind
}

#[test]
fn the_first_reference_decides_how_a_module_asked_for_twice_is_listed() {
    // js_fold_basic.ml:31-49: the set keeps the first of two equal modules.
    use crate::js_ir::Kind;
    for asked in ["unwrap", "some"] {
        assert_eq!(kind_of_shared(&["own", asked]), Kind::Ml, "{asked}");
        assert_eq!(kind_of_shared(&[asked, "own"]), Kind::Runtime, "{asked}");
        // The source names it, but nothing that is left refers to it.
        assert_eq!(kind_of_shared(&["dead", asked]), Kind::Runtime, "{asked}");
        assert_eq!(kind_of_shared(&["dead", asked, "own"]), Kind::Runtime, "{asked}");
        assert_eq!(kind_of_shared(&["dead", "own", asked]), Kind::Ml, "{asked}");
    }
}

#[test]
fn what_is_removed_shadows_a_global_all_the_same() {
    // js_pass_external_shadow.ml runs before the shake: a binding `location`,
    // or a module of that name, that only a removed function has.
    let [f, g, _, x, _] = F();
    let own = id("location", 60);
    for of_module in [false, true] {
        for after in [false, true] {
            let (text, removed) = shaken_unit(|a| {
                let global = js_global(a, if of_module { "M" } else { "location" });
                let body = ext_call(a, &[global]);
                let read = lambda(a, &[], body);
                // It reads itself: the splice drops a function without a use.
                let dead = if of_module { f } else { own };
                let mut args = vec![a.var(dead), a.var(dead)];
                if of_module { args.push(module(a, "M")) }
                let body = ext_call(a, &args);
                let function = lambda(a, &[], body);
                let one = int(a, 1);
                let mut items = vec![declare(g, read), declare(x, one)];
                items.insert(usize::from(after), Rec(vec![(dead, function)]));
                program(a, items, &[g, x])
            }, "a shadowed global");
            assert_eq!(removed.shaken_removed, 1, "{text}");
            assert!(text.contains(if of_module { "globalThis.M" } else { "globalThis.location" }), "{text}");
        }
    }
}

#[test]
fn a_body_that_waits_for_its_call_goes_with_it() {
    // `let f = p => ext(p, p, x); let rec g = () => f(g)`, and once more around
    // it: the statements of `f` are taken out of the list of the top level
    // and stand in `g` only when its list is opened. `g` reads itself: a
    // function nothing reads is not mapped, and takes no other. `ext`, which
    // only `f` and `g` read, leaves with them.
    let [f, g, h, x, y] = F();
    let (p, q) = (id("p", 60), id("q", 61));
    for depth in 0..3 {
        for live in [false, true] {
            let (text, done) = shaken_unit(|a| {
                let value = reads(a, &[]);
                let callee = { let body = ext_of(a, &[p, p, x]); lambda(a, &[p], body) };
                let mut items = vec![declare(x, value), declare(f, callee)];
                let itself = a.var(g);
                let call = if depth == 2 {
                    let read = a.var(q);
                    let call = call_of(a, f, &[read]);
                    let middle = lambda(a, &[q], call);
                    items.push(declare(h, middle));
                    call_of(a, h, &[itself])
                } else {
                    call_of(a, f, &[itself])
                };
                let mut caller = lambda(a, &[], call);
                if depth == 1 {
                    // In a function of `g`.
                    let body = ext_call(a, &[caller]);
                    caller = lambda(a, &[], body);
                }
                items.push(Rec(vec![(g, caller)]));
                let one = int(a, 1);
                items.push(declare(y, one));
                let exports = if live { vec![g, y] } else { vec![y] };
                program(a, items, &exports)
            }, "a spliced body");
            assert!(!has(&text, "f") && !has(&text, "h"), "{text}");
            assert_eq!((has(&text, "g"), has(&text, "x")), (live, live), "{text}");
            assert_eq!(done.shaken_removed, if live { 0 } else { 3 }, "{text}");
        }
    }
}

#[test]
fn an_argument_of_a_spliced_call_in_a_closed_list_is_no_reference() {
    // `let f = (p, q) => ext(p, q); let rec g = () => f(x, g)`: the list of
    // `g` is opened after the shake, so the call still stands in it, and its
    // `x` and `g` are read by the statements of `f` (`ScopeRow::GONE`). `ext`,
    // which only `f` calls, leaves with them.
    let [f, g, _, x, y] = F();
    let (p, q) = (id("p", 60), id("q", 61));
    for live in [false, true] {
        let (text, removed) = shaken(|a| {
            let value = reads(a, &[]);
            let callee = { let body = ext_of(a, &[p, q]); lambda(a, &[p, q], body) };
            let args = [a.var(x), a.var(g)];
            let caller = { let call = call_of(a, f, &args); lambda(a, &[], call) };
            let one = int(a, 1);
            let items = vec![declare(x, value), declare(f, callee), Rec(vec![(g, caller)]), declare(y, one)];
            (items, if live { vec![g, y] } else { vec![y] })
        }, "an argument");
        assert_eq!((has(&text, "g"), has(&text, "x"), removed), (live, live, if live { 0 } else { 3 }), "{text}");
        assert!(!has(&text, "f"), "{text}");
    }
}

#[test]
fn a_module_that_only_a_waiting_body_names_goes_with_it() {
    // `let f = p => ext(p, p, Pure.m); let rec g = () => f(g)`, where nothing
    // else reads `g`: the statements of `f` stand in no list when `g` goes.
    let [f, g, _, x, _] = F();
    let p = id("p", 60);
    for live in [false, true] {
        let (text, _) = shaken(|a| {
            let args = [a.var(p), a.var(p), module(a, "Pure")];
            let callee = { let body = ext_call(a, &args); lambda(a, &[p], body) };
            let own = a.var(g);
            let caller = { let call = call_of(a, f, &[own]); lambda(a, &[], call) };
            let one = int(a, 1);
            (vec![declare(f, callee), Rec(vec![(g, caller)]), declare(x, one)], if live { vec![g, x] } else { vec![x] })
        }, "a module of a waiting body");
        assert_eq!((has(&text, "g"), text.contains("\"./Pure.js\"")), (live, live), "{text}");
        assert!(!has(&text, "f"), "{text}");
    }
}

#[test]
fn a_record_rest_is_a_call_and_stays() {
    // `let {a, ...x} = y`, read by nothing, and by `let rec g = () => ext(x,
    // g)`, which nothing else reads: js_shake.ml:42-59 keeps a declaration
    // whose value has an effect, and OCaml's rest is a call.
    let [f, g, _, x, y] = F();
    for read in [false, true] {
        let (text, removed) = shaken(|a| {
            let value = ext_call(a, &[]);
            let source = a.var(y);
            let rest = super::splice_tests::rest_of(a, source, &["a"]);
            let mut items = vec![declare(y, value), declare(x, rest)];
            if read { let function = reads(a, &[x, g]); items.push(Rec(vec![(g, function)])) }
            let one = int(a, 1);
            items.push(declare(f, one));
            (items, vec![f])
        }, "a rest");
        assert_eq!(removed, usize::from(read), "{text}");
        assert!(!has(&text, "g") && text.contains(if read { "...x}" } else { "...__rest}" }), "{text}");
    }
}

#[test]
fn a_global_that_only_a_removed_function_reads_keeps_no_name_from_a_local() {
    // Two `x` in nested functions, the inner one `x$1`, unless the program
    // reads the JavaScript global `x$1`: a reference in a function that left
    // is none, since the names are given after the shake.
    let [f, g, _, _, y] = F();
    let (outer, inner) = (id("x", 60), id("x", 61));
    for live in [false, true] {
        let (text, _) = shaken(|a| {
            let global = js_global(a, "x$1");
            let read = { let body = ext_call(a, &[global]); lambda(a, &[], body) };
            let nested = { let body = ext_of(a, &[outer, inner]); lambda(a, &[inner], body) };
            let nested = { let body = ext_call(a, &[nested]); lambda(a, &[outer], body) };
            let one = int(a, 1);
            (vec![declare(f, read), declare(g, nested), declare(y, one)], if live { vec![f, g, y] } else { vec![g, y] })
        }, "a raw name");
        assert!(text.contains(if live { "ext(x, x$2)" } else { "ext(x, x$1)" }), "{text}");
    }
}

#[test]
fn the_elements_of_a_block_are_rows_of_their_own() {
    // `let t = [() => ext(f), () => ext(g), ext()]; ext(t[0])`: `t_1` and `g`
    // go with `t`, `t_2` has an effect.
    let [f, g, _, x, _] = F();
    let t = id("t", 60);
    for whole in [false, true] {
        let (text, _) = shaken(|a| {
            let (one, two) = (reads(a, &[]), reads(a, &[]));
            let elements = [reads(a, &[f, f]), reads(a, &[g, g]), ext_call(a, &[])];
            let block = Shape::Tuple.make(a, &elements);
            let read = { let block = a.var(t); Shape::Tuple.read(a, block, 0) };
            let used = if whole { let block = a.var(t); ext_call(a, &[read, block]) } else { ext_call(a, &[read]) };
            let three = int(a, 3);
            (vec![declare(f, one), declare(g, two), declare(t, block), Do(used), declare(x, three)], vec![x])
        }, "a block");
        assert!(has(&text, "f") && has(&text, "t_0"), "{text}");
        assert_eq!((has(&text, "g"), has(&text, "t_1"), has(&text, "t")), (whole, whole, whole), "{text}");
    }
}

#[test]
fn a_reference_in_a_literal_of_a_statement_that_leaves_keeps_nothing() {
    // `let x = [() => ext(f), .., () => ext(() => ext(g))]; let rec h = () =>
    // ext(x, h)`: `f` is read in a literal of `x`, `g` in a literal of one.
    // `y` is read in both, and by a statement with an effect. For each reader of
    // `h`: none, the export.
    let [f, g, h, x, y] = F();
    for live in [false, true] {
        let (text, removed) = shaken(|a| {
            let functions = [reads(a, &[]), reads(a, &[]), reads(a, &[])];
            let mut items: Vec<_> = [f, g, y].into_iter().zip(functions).map(|(var, value)| declare(var, value)).collect();
            let inner = reads(a, &[g, g, y]);
            let body = ext_call(a, &[inner]);
            let elements = [reads(a, &[f, f, y]), lambda(a, &[], body)];
            // Of a block each element would be a declaration.
            let array = a.prim_raw(Primitive::Pmakearray, &elements, LamLoc::NONE);
            items.push(declare(x, array));
            let function = reads(a, &[x, h]);
            items.push(Rec(vec![(h, function)]));
            let used = ext_of(a, &[y, y]);
            items.push(Do(used));
            (items, if live { vec![h] } else { vec![] })
        }, "references in literals");
        assert_eq!([f, g, h, x].map(|var| has(&text, var.name())), [live; 4], "{text}");
        assert!(has(&text, "y"), "{text}");
        assert_eq!(removed, if live { 0 } else { 4 }, "{text}");
    }
}

#[test]
fn two_declarations_of_one_identifier_live_together() {
    // No unit has a copy of a declaration at the top: written by hand. `let h
    // = () => 1; let x = () => () => [h]; let x' = () => () => [h]; throw [x];
    // [x']`, where `x'` prints as `x` and `h` is read in a copied literal of a
    // copied one:
    // `live` are the variables a `throw` reads, `dead` those a statement
    // without an effect does.
    use super::super::{js::Js, js_stmt::JsStmt};
    for (live, dead, exported) in [(&[][..], &[0, 1][..], false), (&[0], &[1], false), (&[1], &[0], false), (&[0, 1], &[], false), (&[], &[0, 1], true)] {
        let build = |keep: bool| {
            let mut a = LamArena::new();
            let x = id("x", 23);
            let one = int(&mut a, 1);
            let h = id("h", 22);
            let held = lambda(&mut a, &[], one);
            let read = a.var(h);
            let block = Shape::Tuple.make(&mut a, &[read, one]);
            let inner = lambda(&mut a, &[], block);
            let function = lambda(&mut a, &[], inner);
            let root = a.let_(LetKind::Strict, x, function, one);
            let root = a.let_(LetKind::Strict, h, held, root);
            let input = bridge::import_lambda(&a, root).unwrap();
            let source_root = input.root;
            let mut state = State::new(input);
            state.names.shake.keep = keep;
            let probed = state.probe(Cx::effect(), source_root).unwrap();
            let out = state.realize(Cx::effect(), probed);
            let run = state.statements.since(Span { start: out.stmts.start, len: 0 });
            let list = state.statements.take_list(&mut state.js, &mut state.arena, run);
            let mut statements: Vec<_> = (0..state.js.len(&state.arena, list)).map(|at| state.js.take_at(&mut state.arena, list, at)).collect();
            let var = state.js.declared(&state.arena, &statements[1]).unwrap();
            let mut fresh = Vec::new();
            let copy = state.js.copy_stmt(&mut state.arena, &statements[1], &mut fresh);
            let copied = fresh.iter().find(|(_, source)| *source == var).unwrap().0;
            state.name_fresh(&mut fresh, true);
            statements.push(copy);
            for (readers, throws) in [(live, true), (dead, false)] {
                for &reader in readers {
                    let read = state.js.var(&mut state.arena, [var, copied][reader]);
                    let mark = state.js.mark();
                    state.js.push(read);
                    let array = state.js.array(&mut state.arena, mark, 0);
                    statements.push(if throws { state.js.throw(&mut state.arena, array) } else { state.js.exp(&mut state.arena, array) });
                }
            }
            if exported {
                let origin = state.arena.vars.j_origin[var.index()];
                state.arena.js_scope.as_mut().unwrap().facts[origin.index()].state |= super::super::scope::VarFacts::EXPORTED;
            }
            let len = statements.len() as u32;
            let list = state.js.list(&mut state.arena, len, statements.into_iter());
            let lowered = state.finish(list, out.finished, Default::default());
            let done = lowered.switch_stats.shaken;
            lowered.program.arena.validate(Some(lowered.program.root)).unwrap();
            let program = bridge_j::export_lowered(&lowered.program).unwrap().program;
            let exports = if exported { vec![x] } else { vec![] };
            (JsDepsProgram { program: JsProgram::new_in(program.program.block, exports, program.program.arena), modules: vec![], side_effect: None }, done)
        };
        let (program, done) = build(false);
        assert_eq!(printed(&program), printed(&crate::lambda::js_shake::apply_js_shake_pass(build(true).0)));
        assert_eq!(done.shaken_removed, dead.len() + if live.is_empty() && !exported { 3 } else { 0 });
    }
}

/// A program of the seed: declarations of functions, blocks and values,
/// chains and cycles, statements with an effect and without, equal names,
/// names of globals, modules, assignments.
fn random_program(a: &mut LamArena, seed: u64) -> Lam {
    let mut state = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
    let mut next = |bound: u64| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state >> 11) % bound
    };
    const NAMES: [&str; 7] = ["f", "x", "t", "location", "a", "Pure", "t_0"];
    let count = 3 + next(12) as usize;
    let vars: Vec<_> = (0..count).map(|at| id(NAMES[next(7) as usize], 100_000 + at as i32)).collect();
    let mut shapes: Vec<Option<Shape>> = vec![None; count];
    let mut mutable = vec![false; count];
    let mut items = Vec::new();
    let mut units = 0;
    let mut at = 0;
    // A value that reads some of `near`; blocks of `shapes` by element too.
    fn value(a: &mut LamArena, next: &mut impl FnMut(u64) -> u64, vars: &[Ident], shapes: &[Option<Shape>], near: std::ops::Range<usize>, seed: u64, units: &mut i32) -> Lam {
        let mut args = Vec::new();
        for _ in 0..next(3) {
            if near.is_empty() { break }
            let of = near.start + next(near.len() as u64) as usize;
            let read = a.var(vars[of]);
            args.push(match shapes[of] {
                Some(shape) if next(4) != 0 => { let index = next(3) as usize; shape.read(a, read, index) }
                _ => read,
            });
        }
        match next(8) {
            0 => args.push(js_global(a, "location")),
            1 => args.push(module(a, "Pure")),
            2 => args.push(module(a, "M")),
            3 => {
                // Its own range of stamps: a binder is bound once.
                *units += 1;
                args.push(unit_from(a, seed.wrapping_mul(31).wrapping_add(*units as u64), 2 + next(4) as i32, true, 1_000_000 + 10_000 * *units));
            }
            _ => {}
        }
        ext_call(a, &args)
    }
    while at < count {
        match next(12) {
            // A cycle of one to three.
            0..=2 => {
                let len = (1 + next(3) as usize).min(count - at);
                let group = (0..len).map(|i| {
                    let target = a.var(vars[at + (i + 1) % len]);
                    let inner = value(a, &mut next, &vars, &shapes, 0..at + len, seed, &mut units);
                    let body = ext_call(a, &[target, inner]);
                    (vars[at + i], lambda(a, &[], body))
                }).collect();
                items.push(Rec(group));
                at += len;
            }
            3 | 4 => {
                let shape = Shape::ALL[next(6) as usize];
                let elements = [0, 1, 2].map(|_| {
                    let inner = value(a, &mut next, &vars, &shapes, 0..at, seed, &mut units);
                    if next(3) != 0 { lambda(a, &[], inner) } else { inner }
                });
                let block = shape.make(a, &elements);
                shapes[at] = Some(shape);
                items.push(declare(vars[at], block));
                at += 1;
            }
            5 => {
                let value = if next(2) == 0 { int(a, 1) } else { ext_call(a, &[]) };
                mutable[at] = true;
                items.push(Top::Let(LetKind::Variable, vars[at], value));
                at += 1;
            }
            6 => {
                // A tail call: the function goes where it is called.
                let called = a.var(vars[at.saturating_sub(1)]);
                let body = if at > 0 && shapes[at - 1].is_none() && !mutable[at - 1] { call(a, called, &[]) } else { int(a, 2) };
                let function = lambda(a, &[], body);
                items.push(declare(vars[at], function));
                at += 1;
            }
            7 => {
                let test = value(a, &mut next, &vars, &shapes, 0..at, seed, &mut units);
                let (yes, no) = (value(a, &mut next, &vars, &shapes, 0..at, seed, &mut units), a.unit());
                let pure = lambda(a, &[], yes);
                items.push(Do(match next(4) {
                    0 => test,
                    // A statement of no effect, or of one, in a loop whose
                    // variable is declared before it.
                    3 if at > 0 => {
                        let body = if next(2) == 0 { pure } else { ext_call(a, &[]) };
                        held_loop(a, id("i", 250_000 + items.len() as i32 * 100), vars[next(at as u64) as usize], body)
                    }
                    1 => { let test = a.var(Ident::new("ext", 13, IdentFlags::NONE)); a.if_raw(test, pure, no) }
                    _ => { let (from, to) = (int(a, 0), int(a, 2)); a.for_(id("i", 200_000 + at as i32 + items.len() as i32 * 100), from, to, crate::lambda::DirectionFlag::Upto, pure) }
                }));
            }
            8 if at > 0 => {
                if let Some(of) = (0..at).find(|&of| mutable[of]) {
                    let two = int(a, 2);
                    let write = a.assign(vars[of], two);
                    items.push(if next(2) == 0 { Do(write) } else {
                        let function = lambda(a, &[], write);
                        let item = declare(vars[at], function);
                        at += 1;
                        item
                    });
                }
            }
            kind => {
                let inner = value(a, &mut next, &vars, &shapes, 0..at, seed, &mut units);
                let value = if kind == 9 { inner } else { lambda(a, &[], inner) };
                items.push(declare(vars[at], value));
                at += 1;
            }
        }
    }
    let exports: Vec<_> = vars.iter().zip(&mutable).filter(|&(_, &mutable)| !mutable && next(4) == 0).map(|(&var, _)| var).collect();
    // One export of each name.
    let mut names = std::collections::HashSet::new();
    let exports: Vec<_> = exports.into_iter().filter(|var| names.insert(var.name().to_owned())).collect();
    program(a, items, &exports)
}

/// `SHAKE_SEEDS` and `SHAKE_FROM` give another range. A program that differs
/// has to be alike once the tail-call pass leaves nothing dead in the arguments
/// of a call it inlines (`WITHOUT_DEAD`), and few differ.
#[test]
fn random_programs_print_as_the_backend_in_use_prints_them() {
    let read = |name: &str, default: u64| std::env::var(name).ok().and_then(|value| value.parse().ok()).unwrap_or(default);
    let (seeds, from) = (read("SHAKE_SEEDS", 1_000), read("SHAKE_FROM", 0));
    use crate::lambda::js_pass_tailcall_inline::WITHOUT_DEAD;
    let (mut removing, mut statements, mut edges, mut differ) = (0, 0, 0, 0);
    let mut failures = Failures::default();
    for seed in from..from + seeds {
        let (build, what) = (|a: &mut LamArena| random_program(a, seed), format!("seed {seed}"));
        let done = failures.of(seed, || {
            let (_, done) = shaken_pair(build, &what).unwrap_or_else(|_| {
                differ += 1;
                WITHOUT_DEAD.set(true);
                let alike = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| shaken_unit(build, &what)));
                WITHOUT_DEAD.set(false);
                alike.unwrap_or_else(|failed| std::panic::resume_unwind(failed))
            });
            done
        });
        removing += usize::from(done.shaken_removed != 0);
        statements += done.shaken_removed;
        edges += usize::from(done.shaken_edges != 0);
    }
    failures.none();
    println!("{seeds} programs: {removing} lose a statement, {statements} in all, {edges} with an edge followed, {differ} differ by what is left dead");
    assert!(removing * 2 > seeds as usize && edges * 8 > seeds as usize && differ * 100 <= seeds as usize, "{removing} {edges} {differ}");
}

/// The steps of the shake of a program at 1,000 and at 10,000, and how many
/// statements left.
fn steps_of(build: impl Fn(&mut LamArena, usize) -> (Vec<Top>, Vec<Ident>)) -> [(Shaken, usize); 2] {
    [1_000, 10_000].map(|count| {
        let mut a = LamArena::new();
        let (items, exports) = build(&mut a, count);
        let root = program(&mut a, items, &exports);
        let input = bridge::import_for_lowering(&a, root).unwrap();
        let lowered = lower(input, None, false).unwrap();
        lowered.program.arena.validate(Some(lowered.program.root)).unwrap();
        let done = lowered.switch_stats.shaken;
        (done, done.steps())
    })
}
fn linear(steps: [(Shaken, usize); 2]) -> [Shaken; 2] {
    let [(small, first), (large, second)] = steps;
    assert!(second <= 10 * first + 100, "{first} {second}");
    [small, large]
}
fn nth(at: usize) -> Ident {
    id("n", 1_000 + at as i32)
}

#[test]
fn a_chain_and_a_cycle_of_ten_thousand_cost_a_few_steps_each() {
    // `n_i` reads `n_(i-1)`, or all of them are one recursive group.
    for cycle in [false, true] {
        for live in [false, true] {
            let [_, large] = linear(steps_of(|a, count| {
                let values: Vec<_> = (0..count).map(|at| {
                    let before = if at > 0 { nth(at - 1) } else if cycle { nth(count - 1) } else { id("ext", 13) };
                    (nth(at), reads(a, &[before, before]))
                }).collect();
                let items = if cycle { vec![Rec(values)] } else { values.into_iter().map(|(var, value)| declare(var, value)).collect() };
                (items, if live { vec![nth(count / 2)] } else { vec![] })
            }));
            let kept = if !live { 0 } else if cycle { 10_000 } else { 5_001 };
            // `let ext` goes when nothing calls it; the end of the chain is
            // a function without a use, which the splice drops.
            let shaken = 10_000 - kept + usize::from(!live) - usize::from(!cycle);
            assert_eq!(large.shaken_removed, shaken, "{cycle} {live}");
        }
    }
}

#[test]
fn ten_thousand_readers_of_one_declaration_and_one_reader_of_ten_thousand() {
    // Of the references to a declaration only those up to the first in a
    // live statement are read. One more is to `ext`.
    let [_, large] = linear(steps_of(|a, count| {
        let one = reads(a, &[]);
        let mut items = vec![declare(nth(0), one)];
        items.extend((1..count).map(|at| { let value = ext_of(a, &[nth(0), nth(0)]); declare(nth(at), value) }));
        (items, vec![])
    }));
    assert_eq!((large.shaken_removed, large.shaken_sites), (0, 2));
    let [_, large] = linear(steps_of(|a, count| {
        let vars: Vec<_> = (0..count).map(nth).collect();
        let mut items: Vec<_> = vars.iter().map(|&var| { let value = reads(a, &[]); declare(var, value) }).collect();
        let all = ext_of(a, &vars);
        items.push(Do(all));
        (items, vec![])
    }));
    assert_eq!((large.shaken_removed, large.shaken_sites, large.shaken_edges), (0, 10_001, 0));
}

#[test]
fn a_reference_at_each_of_ten_thousand_levels_passes_each_level_once() {
    // `let n_0 = ..; .. ; let f = () => ext(n_0, () => ext(n_1, ..))`, and in
    // calls, `ext(n_0, ext(n_1, ..))`, which nest nodes and no function.
    for functions in [false, true] {
        for live in [false, true] {
            let steps = steps_of(|a, count| {
                let mut items: Vec<_> = (0..count).map(|at| { let value = reads(a, &[]); declare(nth(at), value) }).collect();
                let mut deep = a.const_(C::JsNull);
                for at in (0..count).rev() {
                    let read = a.var(nth(at));
                    deep = ext_call(a, &[read, deep]);
                    if functions { deep = lambda(a, &[], deep) }
                }
                let f = id("f", 20);
                let deep = if functions { deep } else { lambda(a, &[], deep) };
                items.push(declare(f, deep));
                (items, if live { vec![f] } else { vec![] })
            });
            let [_, large] = linear(steps);
            assert!(large.shaken_passed <= 30_010, "{functions} {live} {}", large.shaken_passed);
        }
    }
    // And in a statement of the top level, in no function.
    let [_, large] = linear(steps_of(|a, count| {
        let mut items: Vec<_> = (0..count).map(|at| { let value = reads(a, &[]); declare(nth(at), value) }).collect();
        let mut deep = a.const_(C::JsNull);
        for at in (0..count).rev() {
            let read = a.var(nth(at));
            deep = ext_call(a, &[read, deep]);
        }
        items.push(Do(deep));
        (items, vec![])
    }));
    assert!(large.shaken_passed <= 30_010, "{}", large.shaken_passed);
}

#[test]
fn ten_thousand_loops_over_a_held_variable_cost_a_few_steps_each() {
    let [_, large] = linear(steps_of(|a, count| {
        let y = id("y", 24);
        let value = ext_call(a, &[]);
        let mut items = vec![declare(y, value)];
        items.extend((0..count).map(|at| { let body = ext_call(a, &[]); Do(held_loop(a, nth(at), y, body)) }));
        (items, vec![])
    }));
    assert_eq!(large.shaken_removed, 0);
}

#[test]
fn a_large_unit_pays_for_the_one_declaration_that_is_no_root() {
    // Ten thousand statements with an effect, and one function read once.
    let [_, large] = linear(steps_of(|a, count| {
        let f = id("f", 20);
        let value = reads(a, &[]);
        let mut items = vec![declare(f, value)];
        items.extend((0..count).map(|at| if at == count / 2 { Do(ext_of(a, &[f, f])) } else { Do(ext_call(a, &[])) }));
        (items, vec![])
    }));
    assert!(large.shaken_sites <= 2 && large.shaken_passed <= 8, "{large:?}");
}

#[test]
fn the_shake_of_a_warm_unit_allocates_nothing() {
    let mut a = LamArena::new();
    let mut body = a.const_(C::JsNull);
    for at in 0..1_000 {
        // Two functions of which one goes, and a statement.
        let (one, two) = (reads(&mut a, &[]), reads(&mut a, &[nth(2 * at)]));
        let used = if at % 2 == 0 { ext_of(&mut a, &[nth(2 * at), nth(2 * at)]) } else { ext_call(&mut a, &[]) };
        body = a.seq_raw(used, body);
        body = a.let_(LetKind::Strict, nth(2 * at + 1), two, body);
        body = a.let_(LetKind::Strict, nth(2 * at), one, body);
    }
    assert_eq!(warm_end(&a, body)[1][5], 0);
}
