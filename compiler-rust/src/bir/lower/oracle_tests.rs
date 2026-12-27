use super::*;
use crate::bir::{bridge, bridge_j};
use crate::ident::IdentFlags;
use crate::js_ir::arena::{JsDepsProgram, JsProgram, StmtKind};
use crate::lambda::arena::{Lam, LamArena};
use crate::lambda::lam_compile::LambdaCompiler;
use crate::lambda::lam_constant::{Constant as C, PointerInfo};

/// The tail-call inlining pass on a module that assigns no variable.
fn inline(program: JsDepsProgram) -> JsDepsProgram {
    crate::lambda::js_pass_tailcall_inline::apply_js_tailcall_inline_pass(program, &Default::default(), &Default::default())
}

/// The substitution and dead-mark pass on a module that assigns no variable.
fn dead(program: JsDepsProgram, jsx_preserve: bool) -> JsDepsProgram {
    crate::lambda::js_pass_flatten_and_mark_dead::apply_js_flatten_and_mark_dead_pass(program, &Default::default(), jsx_preserve)
}

pub(super) fn compare(arena: LamArena, root: Lam) {
    compare_with_resolver(arena, root, None);
}

pub(super) fn compare_with_resolver(arena: LamArena, root: Lam, resolver: Option<&crate::js_ir::ModulePathResolver>) {
    compare_with_options(arena, root, resolver, true);
}

pub(super) fn compare_with_checks(arena: LamArena, root: Lam, checks: bool) {
    compare_with_options(arena, root, None, checks);
}

fn compare_with_options(arena: LamArena, root: Lam, resolver: Option<&crate::js_ir::ModulePathResolver>, checks: bool) {
    compare_in_contexts(arena, root, resolver, checks, &[0, 1, 2, 3, 4]);
}

pub(super) fn compare_in_contexts(arena: LamArena, root: Lam, resolver: Option<&crate::js_ir::ModulePathResolver>, checks: bool, contexts: &[u8]) {
    compare_oracle(arena, root, resolver, checks, contexts, None, false);
}

pub(super) fn compare_mapped(arena: LamArena, root: Lam, locations: &crate::lambda::LamLocTable) {
    compare_oracle(arena, root, None, true, &[0,1,2,3,4], Some(locations), false);
}

fn compare_oracle(mut arena: LamArena, root: Lam, resolver: Option<&crate::js_ir::ModulePathResolver>, checks: bool, contexts: &[u8], locations: Option<&crate::lambda::LamLocTable>, inline: bool) {
    // THREE_TREES 11.4, "T5 part B as redesigned": the naming log against
    // the pass, on the root lowered as a unit (`unit_of`).
    // A unit the pass does not support is not compared, as check mode
    // counts it in `names_uncompared`.
    let (unit, unit_root) = unit_of(arena.clone(), root);
    // Both ways of printing JSX: a unit that preserves it does not print
    // the runtime callee of an element.
    for jsx_preserve in [false, true] {
        if compared_names(
            unit.clone(),
            unit_root,
            resolver,
            inline,
            jsx_preserve,
            locations,
        )
        .is_some()
        {
            names_agree_printing(unit.clone(), unit_root, resolver, inline, jsx_preserve);
        }
    }
    // On the builder over oxc nodes, whose text is that of a unit: the other
    // contexts too. `unit_of` returns the value.
    for &context in contexts.iter().filter(|&&context| context != 4) {
        let (unit, root) = unit_in(arena.clone(), root, context);
        compared_names(unit, root, resolver, inline, false, locations);
    }
    let target = Ident::new("result", arena.ident_stamp_bound() + 1, IdentFlags::NONE);
    for direct in [false, true] {
        for &context in contexts {
            let mut input = bridge::import_lambda(&arena, root).unwrap();
            let var = input
                .arena
                .new_var_id(target.name_atom(), target.stamp() as u32);
            input.idents.push(target);
            let cx = match context {
                0 => Cx::value(),
                1 => Cx::effect(),
                2 => Cx::declare(LetKind::Strict, var),
                3 => Cx::assign(var),
                4 => Cx::returning(),
                _ => unreachable!(),
            };
            let source_root = input.root;
            let mut state = State::new(input);
            state.direct = direct;
            state.cross_module_inline = inline;
            let mut table = locations.cloned();
            state.locations = table.as_mut();
            state.check_div_by_zero = checks;
            state.resolver = resolver;
            let probed = state.probe(cx, source_root).unwrap();
            let lowered = state.complete(cx, probed);
            lowered
                .program
                .arena
                .validate(Some(lowered.program.root))
                .unwrap();
            let actual = bridge_j::export_js(&lowered.program).unwrap();
            let mut counts = crate::lambda::js_pass_tailcall_inline::UseCounts::default();
            crate::js_ir::walk::walk_block(&mut counts, &actual.program.arena, &actual.program.block);
            let scope = lowered.program.arena.js_scope.as_ref().unwrap();
            // A copy of a source has variables of its own under the identifiers
            // of the first (`State::copy_source`): one count for them all.
            let mut remaining = std::collections::HashMap::<Ident, usize>::new();
            for (index, row) in scope.uses.iter().enumerate() {
                *remaining.entry(lowered.program.idents[index]).or_default() += row.remaining as usize;
            }
            for (ident, remaining) in remaining {
                assert_eq!(remaining, counts.counts.get(&ident).copied().unwrap_or(0),
                    "occurrences of {ident:?}, context {cx:?}");
            }
            let mut compiler = LambdaCompiler::new();
            compiler.cross_module_inline = inline;
            compiler.module_path_resolver = resolver.cloned();
            if let Some(locations) = locations {
                compiler.set_source_map_enabled(true);
                compiler.set_lam_locs(locations.clone());
            }
            compiler.check_div_by_zero = checks;
            compiler.awaited_units = crate::lambda::lam_compile_main::awaited_units(&arena, root);
            let compiled = compiler.bir_lower_oracle(&mut arena, root, cx.cont, target);
            assert_eq!(lowered.error, compiler.diagnostic, "the first error and its place, context {cx:?}");
            use crate::lambda::lam_compile::OutputFinished;
            let expected_finished = match compiled.finished {
                OutputFinished::True => Finished::True,
                OutputFinished::False => Finished::False,
                OutputFinished::Dummy => Finished::Dummy,
            };
            // The legacy output says the same with an empty block list.
            let finished = if lowered.finished == Finished::Empty { Finished::False } else { lowered.finished };
            assert_eq!(finished, expected_finished);
            let mut block = compiled.prelude;
            block.push(compiler.j.stmt(StmtKind::Exp(compiled.expr)));
            let expected = JsDepsProgram {
                program: JsProgram::new_in(block, vec![], compiler.j),
                modules: vec![],
                side_effect: None,
            };
            // The lowering seals and splices its lists, writes its rests,
            // replaces the reads of its blocks and marks its dead
            // declarations, so the legacy program is compared after its
            // passes for all of these.
            let expected = crate::lambda::js_pass_flatten_and_mark_dead::apply_js_flatten_pass(expected);
            let assignable = crate::lambda::lambda_traverse::arena_assigned_variables(&arena, root);
            let expected = crate::lambda::js_pass_tailcall_inline::apply_js_tailcall_inline_pass(expected, &assignable, &Default::default());
            let expected = crate::lambda::js_pass_record_rest::apply_js_record_rest_pass(expected);
            let expected = crate::lambda::js_pass_flatten_and_mark_dead::apply_js_flatten_and_mark_dead_pass(expected, &assignable, false);
            for preserve in [false, true] {
            let print = |p: &JsDepsProgram| {
                crate::js_ir::print_deps_program_with_directives_and_options(
                    p,
                    None,
                    &[],
                    false,
                    preserve,
                    false,
                )
            };
            assert_eq!(print(&actual), print(&expected), "context {cx:?}, preserve {preserve}");
            if let Some(locations) = locations {
                let locations = std::sync::Arc::new(locations.clone());
                let mapped = |p| crate::js_ir::print_deps_program_with_source_map(
                    p,None,&[],false,preserve,false,std::path::Path::new("Mapping.js"),
                    std::path::Path::new("Mapping.res"),crate::js_ir::source_map::SourceMapMode::Hidden,
                    false,"",locations.clone());
                assert_eq!(mapped(&actual),mapped(&expected),"mappings, context {cx:?}");
            }
            }
        }
    }
}

#[test]
fn var_and_global_in_all_five_contexts() {
    let id = Ident::new("value", 10, IdentFlags::NONE);
    let mut a = LamArena::new();
    let root = a.var(id);
    compare(a, root);
    let mut a = LamArena::new();
    let root = a.global_module(Ident::create_persistent("Module"));
    compare(a, root);
}

#[test]
fn constants_in_all_five_contexts() {
    let constants = vec![
        C::JsNull,
        C::JsUndefined { is_unit: false },
        C::JsUndefined { is_unit: true },
        C::JsTrue,
        C::JsFalse,
        C::Int {
            i: i32::MIN,
            comment: None,
        },
        C::Int {
            i: 0,
            comment: Some(Box::new(PointerInfo::AssertFalse)),
        },
        C::NativeInt {
            i: i64::MAX,
            comment: None,
        },
        C::Char(65),
        C::Float("-0.".into()),
        C::Float("1e999".into()),
        C::BigInt {
            negative: true,
            value: "123456789012345678901".into(),
        },
        C::String("a\n\"b".into()),
        C::ImmString("immutable".into()),
        C::Pointer("pointer".into()),
        C::Some(Box::new(C::JsUndefined { is_unit: true })),
        C::Some(Box::new(C::Some(Box::new(C::ModuleAlias)))),
        C::Some(Box::new(C::Int {
            i: 7,
            comment: None,
        })),
        C::Block {
            tag_info: Box::new(crate::lambda::lam_tag_info::TagInfo::Tuple),
            elements: vec![C::JsTrue, C::JsNull],
        },
        C::ModuleAlias,
    ];
    for constant in constants {
        let mut a = LamArena::new();
        let root = a.const_(constant);
        compare(a, root);
    }
}

#[test]
fn decorated_and_nominal_constructors_in_all_contexts() {
    use crate::lambda::lam_constant::{ConstructorRuntimeTag as R, ConstructorTag};
    use crate::types::{VariantLiteralTag as L, VariantTag};
    for literal in [
        L::Int(9),
        L::String("tag".into()),
        L::Float("1.25".into()),
        L::BigInt("-123".into()),
        L::Bool(false),
        L::Null,
        L::Undefined,
    ] {
        let mut a = LamArena::new();
        let root = a.const_(C::Constructor(VariantTag {
            name: "Name".into(),
            literal,
        }));
        compare(a, root);
    }
    for runtime_tag in [
        None,
        Some(R::Int(i64::MAX)),
        Some(R::String("text".into())),
        Some(R::Float("2.".into())),
        Some(R::BigInt("123".into())),
        Some(R::Bool(true)),
        Some(R::Null),
        Some(R::Undefined),
    ] {
        let mut a = LamArena::new();
        let root = a.const_(C::Int {
            i: 0,
            comment: Some(Box::new(PointerInfo::Constructor(ConstructorTag {
                name: "[]".into(),
                const_: 1,
                non_const: 0,
                runtime_tag,
            }))),
        });
        compare(a, root);
    }
}

#[test]
fn strict_and_delay_safe_flags_use_variable_facts() {
    let mut a = LamArena::new();
    let id = Ident::new("assigned", 1, IdentFlags::NONE);
    let root = a.var(id);
    let mut input = bridge::import_lambda(&a, root).unwrap();
    let source_root = input.root;
    input.arena.vars.flags[0].0 |= crate::bir::VarFlags::ASSIGNED;
    let mut state = State::new(input);
    let probed = state.probe(Cx::value(), source_root).unwrap();
    let out = state.realize(Cx::value(), probed);
    let flags = state.arena.node(crate::bir::lower::out::row(out.value.unwrap())).flags();
    assert!(flags.contains(crate::bir::NodeFlags::PURE));
    assert!(flags.contains(crate::bir::NodeFlags::STRICT));
    assert!(!flags.contains(crate::bir::NodeFlags::DELAY_SAFE));
}

#[test]
fn lets_and_sequences_in_all_contexts() {
    for kind in [
        LetKind::Strict,
        LetKind::Alias,
        LetKind::StrictOpt,
        LetKind::Variable,
    ] {
        let mut a = LamArena::new();
        let x = Ident::new("x", 10, IdentFlags::NONE);
        let y = Ident::new("y", 11, IdentFlags::NONE);
        let z = Ident::new("z", 12, IdentFlags::NONE);
        let one = a.const_(C::Int {
            i: 1,
            comment: None,
        });
        let y_use = a.var(y);
        let nested = a.let_(LetKind::Strict, y, one, y_use);
        let two = a.const_(C::Int {
            i: 2,
            comment: None,
        });
        let x_use = a.var(x);
        let tail = a.let_(LetKind::Alias, z, two, x_use);
        let root = a.let_(kind, x, nested, tail);
        compare(a, root);
    }
    for first_position in [false, true] {
        let mut a = LamArena::new();
        let x = Ident::new("x", 10, IdentFlags::NONE);
        let value = a.const_(C::JsTrue);
        let body = a.var(x);
        let binding = a.let_(LetKind::Strict, x, value, body);
        let constant = a.const_(C::String("discarded".into()));
        let inner = if first_position {
            a.seq_raw(binding, constant)
        } else {
            a.seq_raw(constant, binding)
        };
        let tail = a.const_(C::Int {
            i: 9,
            comment: None,
        });
        let root = a.seq_raw(inner, tail);
        compare(a, root);
    }
}

/// Every nesting of `parts` as a sequence, in the order given.
fn nestings(a: &mut LamArena, parts: &[Lam]) -> Vec<Lam> {
    if let [part] = parts {
        return vec![*part];
    }
    let mut all = vec![];
    for split in 1..parts.len() {
        let (heads, tails) = (nestings(a, &parts[..split]), nestings(a, &parts[split..]));
        for head in &heads {
            for tail in &tails {
                all.push(a.seq_raw(*head, *tail));
            }
        }
    }
    all
}

/// `if x {A} else if y {B} else {C}`, where A and B have the same parts in
/// every pair of nestings. `S.if_` compares the statement lists of A and B,
/// so a value that follows a statement may not be joined to the next one
/// (compiler/core/js_output.ml:127-137). A plain `if` compares no lists.
#[test]
fn branches_of_an_else_if_are_one_only_with_the_same_nesting() {
    // Bit `i` of a mask: part `i` is a conditional with pure arms, a statement.
    for (len, count, masks) in [(3, 2, 0..8_u32), (4, 5, 2..3)] {
        for statements in masks {
            for pair in 0..count * count {
                let mut a = LamArena::new();
                let mut var = |name, stamp| a.var(Ident::new(name, stamp, IdentFlags::NONE));
                let (x, y, f) = (var("x", 10), var("y", 11), var("f", 12));
                let mut branch = |nesting: usize| {
                    let parts: Vec<_> = (0..len)
                        .map(|i| {
                            let effect = call(&mut a, f, &[]);
                            if statements >> i & 1 == 0 {
                                return effect;
                            }
                            let one = a.const_(C::Int { i: 1, comment: None });
                            let two = a.const_(C::Int { i: 2, comment: None });
                            a.if_raw(effect, one, two)
                        })
                        .collect();
                    nestings(&mut a, &parts)[nesting]
                };
                let (first, second) = (branch(pair / count), branch(pair % count));
                let last = call(&mut a, f, &[x]);
                let inner = a.if_raw(y, second, last);
                let root = a.if_raw(x, first, inner);
                compare(a, root);
            }
        }
    }
}

#[test]
fn functions_and_function_attributes_in_all_contexts() {
    use crate::lambda::{FunctionAttribute, LamLoc};
    for return_unit in [false, true] {
        for async_ in [false, true] {
            for one_unit_arg in [false, true] {
                let mut a = LamArena::new();
                let param = Ident::new("arg", 10, IdentFlags::NONE);
                let body = if return_unit || one_unit_arg {
                    a.const_(C::JsUndefined {
                        is_unit: return_unit,
                    })
                } else {
                    a.var(param)
                };
                let attr = FunctionAttribute {
                    return_unit,
                    async_,
                    one_unit_arg,
                    directive: Some("'use test'".into()),
                    ..Default::default()
                };
                let root = a.function_(1, &[param], body, attr, LamLoc::NONE);
                compare(a, root);
            }
        }
    }
    let mut a = LamArena::new();
    let outer = Ident::new("x", 10, IdentFlags::NONE);
    let inner = Ident::new("x", 11, IdentFlags::NONE);
    let value = a.const_(C::Int {
        i: 1,
        comment: None,
    });
    let read = a.var(outer);
    let fun = a.function_(
        1,
        &[inner],
        read,
        FunctionAttribute::default(),
        LamLoc::NONE,
    );
    let root = a.let_(LetKind::Strict, outer, value, fun);
    compare(a, root);
}

#[test]
fn supported_constructs_preserve_identities_without_touching_the_legacy_counter() {
    let mut a = LamArena::new();
    let id = Ident::new("preserved", 50_000, IdentFlags::NONE);
    let value = a.const_(C::JsNull);
    let body = a.var(id);
    let root = a.let_(LetKind::Strict, id, value, body);
    let input = bridge::import_lambda(&a, root).unwrap();
    let source_root = input.root;
    let identities = input.idents.clone();
    let stamp = Ident::current_local_stamp();
    let mut state = State::new(input);
    let probed = state.probe(Cx::value(), source_root).unwrap();
    assert_eq!(state.idents, identities);
    assert_eq!(state.arena.vars.order(VarId(0)), 50_000);
    state.complete(Cx::value(), probed);
    assert_eq!(Ident::current_local_stamp(), stamp);
}

#[test]
fn ten_thousand_deep_supported_nodes_use_linear_work() {
    for shape in 0..4 {
        let mut source = LamArena::new();
        let mut root = source.const_(C::JsNull);
        let mut nodes = 1;
        for i in 0..10_000 {
            root = if shape == 3 {
                nodes += 1;
                source.function_(
                    0,
                    &[],
                    root,
                    Default::default(),
                    crate::lambda::LamLoc::NONE,
                )
            } else {
                let leaf = source.const_(C::JsTrue);
                nodes += 2;
                match shape {
                    0 => source.seq_raw(leaf, root),
                    1 => source.seq_raw(root, leaf),
                    2 => source.let_(
                        LetKind::Strict,
                        Ident::new("binding", i + 1, IdentFlags::NONE),
                        leaf,
                        root,
                    ),
                    _ => unreachable!(),
                }
            };
        }
        let input = bridge::import_lambda(&source, root).unwrap();
        let root = input.root;
        let mut state = State::new(input);
        let probed = state.probe(Cx::value(), root).unwrap();
        let out = state.realize(Cx::value(), probed);
        assert_eq!(state.source_steps, nodes);
        assert!(state.free.realized <= nodes);
        assert!(state.statements.copied <= state.statements.pushed);
        let lowered = state.complete(Cx::value(), Probed::Out(out));
        lowered
            .program
            .arena
            .validate(Some(lowered.program.root))
            .unwrap();
    }
}

#[test]
fn located_functions_match_mapping_sequences() {
    for application in [false, true] {
    use crate::js_ir::source_map::SourceMapMode;
    use crate::lambda::{FunctionAttribute, LamLocTable};
    use std::sync::Arc;
    let mut locations = LamLocTable::located(Default::default());
    let loc = locations.intern(crate::location::Location::new(Default::default(), 1, 8));
    let mut source = LamArena::new();
    let body = source.const_(C::JsTrue);
    let root = if application {
        let callee = source.var(Ident::new("call", 10, IdentFlags::NONE));
        source.apply_raw(callee, &[body], crate::lambda::ApInfo { loc })
    } else {
        source.function_(0, &[], body, FunctionAttribute::default(), loc)
    };
    // The unit exports the value, so that it is printed. The gate compares
    // both texts and their mapping sequences.
    let value = Ident::new("value", 11, IdentFlags::NONE);
    let block = export_of(&mut source, value);
    let root = source.let_(LetKind::Strict, value, root, block);
    let mut compiler = LambdaCompiler::new();
    compiler.set_source_map_enabled(true);
    compiler.set_lam_locs(locations.clone());
    let (deps, check) = compiler.compile_deps_program_with_lower_check::<true>(source, root, Default::default());
    let check = check.unwrap();
    assert!(matches!(check, crate::bir::shadow::LowerCheck::Supported(_)));
    crate::bir::shadow::check_lower(check, "Mapping.res", false).unwrap();
    let locations = Arc::new(locations);
    let actual = crate::js_ir::print_deps_program_with_source_map(
        &deps,
        None,
        &[],
        false,
        false,
        false,
        std::path::Path::new("Mapping.js"),
        std::path::Path::new("Mapping.res"),
        SourceMapMode::Hidden,
        false,
        "",
        locations.clone(),
    );
    let map: serde_json::Value = serde_json::from_str(actual.1.as_ref().unwrap()).unwrap();
    assert_ne!(map["mappings"], "");
    }
}

#[test]
fn local_applications_in_all_five_contexts() {
    use crate::lambda::{ApInfo, LamLoc};
    for nested in [false, true] {
        let mut a = LamArena::new();
        let f = Ident::new("f", 10, IdentFlags::NONE);
        let mut func = a.var(f);
        if nested {
            let one = a.const_(C::Int { i: 1, comment: None });
            func = a.apply_raw(func, &[one], ApInfo { loc: LamLoc::NONE });
        }
        let arg = a.const_(C::Int { i: 2, comment: None });
        let root = a.apply_raw(func, &[arg], ApInfo { loc: LamLoc::NONE });
        compare(a, root);
    }
}

#[test]
fn cross_module_applications_without_summary_in_all_contexts() {
    use crate::lambda::{ApInfo, FieldDbgInfo, LamLoc, lam_primitive::Primitive};
    let mut a = LamArena::new();
    let global = a.global_module(Ident::create_persistent("Other"));
    let callee = a.prim_raw(Primitive::Pfield(0, FieldDbgInfo::Module { name: crate::name::Name::new("run") }), &[global], LamLoc::NONE);
    let arg = a.const_(C::JsNull);
    let root = a.apply_raw(callee, &[arg], ApInfo { loc: LamLoc::NONE });
    compare(a, root);
}

#[test]
fn call_effects_and_statement_arguments_in_all_contexts() {
    use crate::lambda::{ApInfo, LamLoc};
    for shape in 0..8 {
        let mut a = LamArena::new();
        let f = Ident::new("f", 10, IdentFlags::NONE);
        let x = Ident::new("x", 11, IdentFlags::NONE);
        let callee = a.var(f);
        let call = a.apply_raw(callee, &[], ApInfo { loc: LamLoc::NONE });
        let value = a.const_(C::Int { i: 42, comment: None });
        let read = a.var(x);
        let binding = a.let_(LetKind::Strict, x, value, read);
        let root = match shape {
            0 => a.seq_raw(call, value),
            1 => a.seq_raw(value, call),
            2 => a.seq_raw(call, binding),
            3 => a.seq_raw(binding, call),
            4 => { let seq = a.seq_raw(call, value); a.seq_raw(seq, binding) },
            5 => { let seq = a.seq_raw(binding, call); a.seq_raw(value, seq) },
            6 => { let func = a.var(f); a.apply_raw(func, &[call, binding], ApInfo { loc: LamLoc::NONE }) },
            7 => { let func = a.var(f); a.apply_raw(func, &[binding, call], ApInfo { loc: LamLoc::NONE }) },
            _ => unreachable!(),
        };
        compare(a, root);
    }
}

#[test]
fn application_width_and_nested_calls_have_linear_step_counts() {
    use crate::lambda::{ApInfo, LamLoc};
    for shape in 0..3 {
        let mut source = LamArena::new();
        let f = Ident::new("f", 1, IdentFlags::NONE);
        let mut root = source.var(f);
        let mut args = Vec::new();
        for i in 0..10_000 {
            let mut arg = source.const_(C::JsNull);
            if shape == 1 && i == 9_999 {
                let var = Ident::new("last", 2, IdentFlags::NONE);
                let value = source.var(var);
                arg = source.let_(LetKind::Strict, var, arg, value);
            }
            if shape == 2 {
                root = source.apply_raw(root, &[arg], ApInfo { loc: LamLoc::NONE });
            } else { args.push(arg); }
        }
        if shape != 2 {
            root = source.apply_raw(root, &args, ApInfo { loc: LamLoc::NONE });
        }
        let input = bridge::import_lambda(&source, root).unwrap();
        let root = input.root;
        let mut state = State::new(input);
        let probed = state.probe(Cx::value(), root).unwrap();
        let nodes = if shape == 2 { 20_001 } else if shape == 1 { 10_004 } else { 10_002 };
        assert_eq!(state.source_steps, nodes);
        assert_eq!(state.sequence_steps, if shape == 0 { 10_001 } else { 20_001 - usize::from(shape == 2) });
        let lowered = state.complete(Cx::value(), probed);
        lowered.program.arena.validate(Some(lowered.program.root)).unwrap();
    }
}

/// `f(null)(null)..`: the arity of each callee is asked for, and the one inside it
/// was found before. Without that the steps grow with the square of the depth.
#[test]
fn the_arity_of_a_callee_that_is_a_call_is_found_once() {
    use crate::lambda::{ApInfo, LamLoc};
    for calls in [1_000, 10_000] {
        let mut source = LamArena::new();
        let mut root = source.var(Ident::new("f", 1, IdentFlags::NONE));
        for _ in 0..calls {
            let arg = source.const_(C::JsNull);
            root = source.apply_raw(root, &[arg], ApInfo { loc: LamLoc::NONE });
        }
        let input = bridge::import_lambda(&source, root).unwrap();
        let root = input.root;
        let mut state = State::new(input);
        let steps = crate::tc::steps::scope(|| {
            let probed = state.probe(Cx::value(), root).unwrap();
            state.complete(Cx::value(), probed);
        });
        // Every callee but the first is a call: itself, and what it leaves of its own
        // callee, which the first of them reads.
        assert!((calls..=4 * calls).contains(&steps), "{calls} calls, {steps} steps");
    }
}

#[test]
fn method_receiver_is_held_without_detaching_method() {
    use crate::lambda::{ApInfo, LamLoc, lam_primitive::Primitive};
    let mut a = LamArena::new();
    let object = a.var(Ident::new("object", 1, IdentFlags::NONE));
    let callee = a.prim_raw(Primitive::PjsObjectGet("m".into()), &[object], LamLoc::NONE);
    let one = a.const_(C::int(1));
    let arg = a.assign(Ident::new("state", 2, IdentFlags::NONE), one);
    let root = a.apply_raw(callee, &[arg], ApInfo { loc: LamLoc::NONE });
    compare(a, root);
}

#[test]
fn loop_arguments_match_legacy() {
    use crate::lambda::{ApInfo, LamLoc};
    let mut source = LamArena::new();
    let f = source.var(Ident::new("f", 1, IdentFlags::NONE));
    let a = source.const_(C::JsNull);
    let b = source.const_(C::JsTrue);
    let arg = source.while_(b, a);
    let root = source.apply_raw(f, &[arg], ApInfo { loc: LamLoc::NONE });
    compare(source, root);
}

#[test]
fn export_summaries_and_partial_calls_in_all_five_contexts() {
    use crate::cmi::persistent_env::CmjExportArity;
    use crate::js_ir::ModulePathResolver;
    use crate::lambda::{ApInfo, FieldDbgInfo, LamLoc, lam_arity::Arity, lam_primitive::Primitive};
    for groups in [vec![], vec![0], vec![2], vec![1, 2], vec![2, 1, 3], vec![1, 1, 1, 1, 2, 1]] {
        for count in 0..7 {
            for effectful in [false, true] {
                let resolver = ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
                resolver.set_bir_test_export("Other", "run", CmjExportArity::Single(Arity::info(groups.clone(), false)), None);
                let mut a = LamArena::new();
                let global = a.global_module(Ident::create_persistent("Other"));
                let callee = a.prim_raw(Primitive::Pfield(0, FieldDbgInfo::Module { name: crate::name::Name::new("run") }), &[global], LamLoc::NONE);
                let mut args = Vec::new();
                for _ in 0..count {
                    let mut arg = a.const_(C::JsNull);
                    if effectful {
                        arg = a.apply_raw(arg, &[], ApInfo { loc: LamLoc::NONE });
                    }
                    args.push(arg);
                }
                let root = a.apply_raw(callee, &args, ApInfo { loc: LamLoc::NONE });
                compare_with_resolver(a, root, Some(&resolver));
            }
        }
    }
}

#[test]
fn eligible_cross_module_inline_matches_legacy() {
    use crate::cmi::persistent_env::CmjExportArity;
    use crate::js_ir::ModulePathResolver;
    use crate::lambda::{ApInfo, FieldDbgInfo, LamLoc, Lambda, lam_arity::Arity, lam_primitive::Primitive};
    let resolver = ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
    let param = Ident::new("arg", 100, IdentFlags::NONE);
    resolver.set_bir_test_export("Other", "run", CmjExportArity::Single(Arity::info(vec![1], false)),
        Some(Lambda::function_(1, vec![param], Lambda::var(param), Default::default(), LamLoc::NONE)));
    let mut a = LamArena::new();
    let global = a.global_module(Ident::create_persistent("Other"));
    let callee = a.prim_raw(Primitive::Pfield(0, FieldDbgInfo::Module { name: crate::name::Name::new("run") }), &[global], LamLoc::NONE);
    let arg = a.const_(C::JsNull);
    let root = a.apply_raw(callee, &[arg], ApInfo { loc: LamLoc::NONE });
    compare_with_resolver(a.clone(), root, Some(&resolver));
    compare_oracle(a, root, Some(&resolver), true, &[0,1,2,3,4], None, true);
}

#[test]
fn inline_body_with_effectful_argument_matches_legacy() {
    use crate::cmi::persistent_env::CmjExportArity;
    use crate::js_ir::ModulePathResolver;
    use crate::lambda::{ApInfo, FieldDbgInfo, LamLoc, Lambda, lam_arity::Arity, lam_primitive::Primitive};
    let resolver = ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
    let param = Ident::new("arg", 100, IdentFlags::NONE);
    let mut body = LamArena::new();
    let arg = body.var(param);
    let root = body.prim_raw(Primitive::Pmakearray, &[arg, arg], LamLoc::NONE);
    resolver.set_bir_test_export("Other", "run", CmjExportArity::Single(Arity::info(vec![1], false)),
        Some(Lambda::function_(1, vec![param], body.export(root), Default::default(), LamLoc::NONE)));
    let mut a = LamArena::new();
    let global = a.global_module(Ident::create_persistent("Other"));
    let callee = a.prim_raw(Primitive::Pfield(0, FieldDbgInfo::Module { name: crate::name::Name::new("run") }), &[global], LamLoc::NONE);
    let arg = a.prim_raw(Primitive::PinitMod, &[], LamLoc::NONE);
    let root = a.apply_raw(callee, &[arg], ApInfo { loc: LamLoc::NONE });
    compare_oracle(a.clone(), root, Some(&resolver), true, &[0,1,2,3,4], None, true);
    resolver.set_bir_test_export("Other", "run", CmjExportArity::Single(Arity::info(vec![1], false)),
        Some(Lambda::function_(1, vec![param], Lambda::Lwhile(Box::new(Lambda::var(param)), Box::new(Lambda::var(param))), Default::default(), LamLoc::NONE)));
    compare_oracle(a, root, Some(&resolver), true, &[0,1,2,3,4], None, true);
}

#[test]
fn block_substitution_and_dead_removal_do_not_commute_with_tailcall_inlining() {
    // THREE_TREES.md T1/T4 boundary: the old tailcall pass counts the original tree.
    // Substituting pair[0] and physically dropping pair first removes a use of
    // pair_0, so rerunning the unchanged counter enables an additional inline.
    // This is a pass-order probe, not a replacement for the byte-exact gate.
    use crate::lambda::{ApInfo, LamLoc, TagInfo};
    use crate::lambda::lam_primitive::{Primitive, Mutable};
    use crate::lambda::lam_compat::FieldDbgInfo;
    use crate::lambda::js_shake::apply_js_shake_pass as shake;
    let mut a = LamArena::new();
    let p = Ident::new("pair", 10, IdentFlags::NONE);
    let x = Ident::new("x", 11, IdentFlags::NONE);
    let exported = Ident::new("run", 12, IdentFlags::NONE);
    let arg = a.var(x);
    let fun = a.function_(1, &[x], arg, Default::default(), LamLoc::NONE);
    let one = a.const_(C::Int { i: 1, comment: None });
    let block = a.prim_raw(Primitive::Pmakeblock(TagInfo::Tuple, Mutable::Immutable), &[fun, one], LamLoc::NONE);
    let target = a.var(p);
    let field = a.prim_raw(Primitive::Pfield(0, FieldDbgInfo::Tuple), &[target], LamLoc::NONE);
    let arg = a.const_(C::Int { i: 2, comment: None });
    let call = a.apply_raw(field, &[arg], ApInfo { loc: LamLoc::NONE });
    let wrapper = a.function_(0, &[], call, Default::default(), LamLoc::NONE);
    let root = a.let_(LetKind::Strict, p, block, wrapper);
    let mut compiler = LambdaCompiler::new();
    let compiled = compiler.bir_lower_oracle(&mut a, root, Cont::Declare(LetKind::Strict, VarId(0)), exported);
    let program = JsDepsProgram { program: JsProgram::new_in(compiled.prelude, vec![exported], compiler.j), modules: vec![], side_effect: None };
    let old = shake(dead(inline(program.clone()), false));
    let mut moved = crate::lambda::js_pass_flatten_and_mark_dead::apply_js_flatten_pass(dead(program, false));
    let j = &moved.program.arena;
    moved.program.block.retain(|&stmt| !matches!(j.sk(stmt), StmtKind::Variable(v)
        if j.var(v).ident_info.used_stats == crate::js_ir::op::UsedStats::DeadPure));
    let new = shake(inline(moved));
    let print = |p: &JsDepsProgram| crate::js_ir::print_deps_program_with_directives_and_options(p, None, &[], false, false, false);
    assert_eq!(print(&old), "\n\n\nfunction pair_0(x) {\n  return x;\n}\n\nfunction run() {\n  return pair_0(2);\n}\n\nexport {\n  run,\n}\n/* No side effect */\n");
    assert_eq!(print(&new), "\n\n\nfunction run() {\n  return 2;\n}\n\nexport {\n  run,\n}\n/* No side effect */\n");
}

#[test]
fn a_return_conditional_does_not_fold_over_a_statement_form() {
    // compiler/core/lam_compile.ml:1708-1716: the branch is a string
    // switch of one complete case, lowered to its body `e; return 5`. The
    // conditional stays a statement instead of `return x ? (e, 5) : 2`.
    use crate::lambda::LamLoc;
    use crate::lambda::lam_primitive::Primitive as P;
    let mut a = LamArena::new();
    let one = a.const_(C::Int { i: 1, comment: None });
    let effect = a.prim_raw(P::PinitMod, &[one], LamLoc::NONE);
    let five = a.const_(C::Int { i: 5, comment: None });
    let body = a.seq_raw(effect, five);
    let y = a.var(Ident::new("y", 11, IdentFlags::NONE));
    let branch = a.string_switch(y, &[("a", body)], None);
    let x = a.var(Ident::new("x", 10, IdentFlags::NONE));
    let two = a.const_(C::Int { i: 2, comment: None });
    let root = a.if_(x, branch, two);
    compare(a, root);
}

/// js_stmt_make.ml:132 (`string_switch`): a switch on a text is the statements
/// of its clause, or of the default; a text gets there through an external that
/// is the identity.
#[test]
fn a_switch_on_a_text_is_the_statements_of_its_clause() {
    use crate::lambda::LamLoc;
    use crate::lambda::lam_primitive::Primitive as P;
    for taken in ["a", "b", "c"] {
        let mut a = LamArena::new();
        let clause = |a: &mut LamArena, at: i32| {
            let value = a.const_(C::Int { i: at, comment: None });
            let effect = a.prim_raw(P::PinitMod, &[value], LamLoc::NONE);
            let value = a.const_(C::Int { i: 10 * at, comment: None });
            a.seq_raw(effect, value)
        };
        let [first, second, other] = [1, 2, 3].map(|at| clause(&mut a, at));
        let text = a.const_(C::String(taken.into()));
        let root = a.string_switch(text, &[("a", first), ("b", second)], Some(other));
        compare(a, root);
    }
}

/// `x && throw 1`, `x || throw 1`: the value of a throw is `undefined`, which is
/// assigned behind it (compiler/core/lam_compile.ml:1856).
#[test]
fn a_throw_on_the_right_of_a_short_circuit_assigns_undefined() {
    use crate::lambda::LamLoc;
    use crate::lambda::lam_primitive::Primitive as P;
    for kind in [P::Psequand, P::Psequor] {
        let mut a = LamArena::new();
        let x = a.var(Ident::new("x", 10, IdentFlags::NONE));
        let one = a.const_(C::Int { i: 1, comment: None });
        let thrown = a.prim_raw(P::Praise, &[one], LamLoc::NONE);
        let root = a.prim_raw(kind, &[x, thrown], LamLoc::NONE);
        compare(a, root);
    }
}

/// `f({init(1); {let q = throw 2; init(q)}; 5})`: the sequence ends in the
/// binding, which has no value of its own, and the call takes one.
#[test]
fn a_sequence_that_ends_in_a_binding_that_throws_has_a_value() {
    use crate::lambda::lam_primitive::Primitive as P;
    use crate::lambda::{ApInfo, LamLoc};
    let mut a = LamArena::new();
    let q = Ident::new("q", 10, IdentFlags::NONE);
    let [one, two, five] = [1, 2, 5].map(|i| a.const_(C::Int { i, comment: None }));
    let first = a.prim_raw(P::PinitMod, &[one], LamLoc::NONE);
    let thrown = a.prim_raw(P::Praise, &[two], LamLoc::NONE);
    let read = a.var(q);
    let used = a.prim_raw(P::PinitMod, &[read], LamLoc::NONE);
    let bound = a.let_(LetKind::Strict, q, thrown, used);
    let tail = a.seq_raw(bound, five);
    let argument = a.seq_raw(first, tail);
    let f = a.var(Ident::new("f", 30, IdentFlags::NONE));
    let root = a.apply_raw(f, &[argument], ApInfo { loc: LamLoc::NONE });
    compare(a, root);
}

#[test]
fn a_result_the_lowering_assigns_is_not_held_before_a_statement_argument() {
    // A:28 delay_safe reads C:404 `assignable`, the targets of level-L
    // assignments: the temporary of the first argument is passed as it is.
    use crate::lambda::lam_primitive::Primitive as P;
    use crate::lambda::{ApInfo, LamLoc};
    let mut a = LamArena::new();
    let arg = |a: &mut LamArena, name: &str, stamp: i32| {
        let test = a.var(Ident::new(name, stamp, IdentFlags::NONE));
        let thrown = a.const_(C::Int { i: stamp, comment: None });
        let yes = a.prim_raw(P::Praise, &[thrown], LamLoc::NONE);
        let value = a.const_(C::Int { i: stamp + 1, comment: None });
        let no = a.prim_raw(P::PinitMod, &[value], LamLoc::NONE);
        a.if_(test, yes, no)
    };
    let first = arg(&mut a, "x", 10);
    let second = arg(&mut a, "y", 20);
    let f = a.var(Ident::new("f", 30, IdentFlags::NONE));
    let info = ApInfo { loc: LamLoc::NONE };
    let root = a.apply_raw(f, &[first, second], info);
    compare(a, root);
}

#[test]
fn a_result_the_lowering_assigns_is_not_held_before_a_statement_argument_of_an_external() {
    // The same arguments through the external argument holding: a result
    // temporary the lowering assigned stays delay-safe there as well.
    use crate::lambda::lam_primitive::{DeclKind, ExternalDecl, JsCall, Param, Primitive as P};
    use crate::lambda::LamLoc;
    for (kind, count) in [
        (DeclKind::DeclVal { name: "f".into() }, 2),
        (DeclKind::DeclVal { name: "f".into() }, 3),
        (DeclKind::DeclNew { name: "F".into() }, 2),
        (DeclKind::DeclSend { name: "f".into() }, 3),
    ] {
        let mut a = LamArena::new();
        let args: Vec<_> = (0..count)
            .map(|i| {
                let stamp = 10 * (i + 1);
                let test = a.var(Ident::new("x", stamp, IdentFlags::NONE));
                let thrown = a.const_(C::Int { i: stamp, comment: None });
                let yes = a.prim_raw(P::Praise, &[thrown], LamLoc::NONE);
                let value = a.const_(C::Int { i: stamp + 1, comment: None });
                let no = a.prim_raw(P::PinitMod, &[value], LamLoc::NONE);
                a.if_(test, yes, no)
            })
            .collect();
        let call = JsCall {
            prim_name: "f".into(),
            arg_types: vec![Param::dummy(); count as usize],
            ffi: ExternalDecl {
                kind,
                module_: None,
                scopes: vec![],
                variadic: false,
                effective_arity: count as _,
            },
        };
        let root = a.prim_raw(P::PjsCall(Box::new(call)), &args, LamLoc::NONE);
        compare(a, root);
    }
}

#[test]
fn an_inlined_function_that_holds_a_catch_is_lowered_after_a_catch_of_the_unit() {
    // The inlined body brings a catch header the unit did not have when its
    // first catch sized the jump table.
    use crate::cmi::persistent_env::CmjExportArity;
    use crate::js_ir::ModulePathResolver;
    use crate::lambda::lam_primitive::Primitive as P;
    use crate::lambda::{ApInfo, FieldDbgInfo, LamLoc, Lambda, lam_arity::Arity};
    let effect = |a: &mut LamArena, i: i32| {
        let value = a.const_(C::Int { i, comment: None });
        a.prim_raw(P::PinitMod, &[value], LamLoc::NONE)
    };
    let catch = |a: &mut LamArena, test: Ident, label: i32| {
        let test = a.var(test);
        let (exit, other) = (a.static_raise(label, &[]), effect(a, label));
        let body = a.if_(test, exit, other);
        let first = effect(a, label + 1);
        let second = effect(a, label + 2);
        let handler = a.seq_raw(first, second);
        a.static_catch(body, label, &[], handler)
    };
    let resolver = ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
    let param = Ident::new("arg", 100, IdentFlags::NONE);
    let mut body = LamArena::new();
    let root = catch(&mut body, param, 50);
    resolver.set_bir_test_export("Other", "run", CmjExportArity::Single(Arity::info(vec![1], false)),
        Some(Lambda::function_(1, vec![param], body.export(root), Default::default(), LamLoc::NONE)));
    let mut a = LamArena::new();
    let own = catch(&mut a, Ident::new("x", 10, IdentFlags::NONE), 1);
    let global = a.global_module(Ident::create_persistent("Other"));
    let callee = a.prim_raw(P::Pfield(0, FieldDbgInfo::Module { name: crate::name::Name::new("run") }), &[global], LamLoc::NONE);
    let arg = a.var(Ident::new("y", 11, IdentFlags::NONE));
    let call = a.apply_raw(callee, &[arg], ApInfo { loc: LamLoc::NONE });
    let root = a.seq_raw(own, call);
    compare_oracle(a, root, Some(&resolver), true, &[0, 1, 2, 3, 4], None, true);
}

#[test]
fn cross_module_inline_after_lowering_a_closure_with_assignment() {
    use crate::cmi::persistent_env::CmjExportArity;
    use crate::js_ir::ModulePathResolver;
    use crate::lambda::{ApInfo, FieldDbgInfo, LamLoc, Lambda, lam_arity::Arity, lam_primitive::Primitive};
    let resolver = ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
    let param = Ident::new("arg", 100, IdentFlags::NONE);
    resolver.set_bir_test_export("Other", "run", CmjExportArity::Single(Arity::info(vec![1], false)),
        Some(Lambda::function_(1, vec![param], Lambda::var(param), Default::default(), LamLoc::NONE)));
    let mut a = LamArena::new();
    let global = a.global_module(Ident::create_persistent("Other"));
    let callee = a.prim_raw(Primitive::Pfield(0, FieldDbgInfo::Module { name: crate::name::Name::new("run") }), &[global], LamLoc::NONE);
    let arg = a.const_(C::JsNull);
    let call = a.apply_raw(callee, &[arg], ApInfo { loc: LamLoc::NONE });
    let mutable = Ident::new("mutable", 10, IdentFlags::NONE);
    let assignment = a.assign(mutable, arg);
    let unit = Ident::new("unit", 11, IdentFlags::NONE);
    let attr = crate::lambda::FunctionAttribute { one_unit_arg: true, ..Default::default() };
    let closure = a.function_(1, &[unit], assignment, attr, LamLoc::NONE);
    let root = a.seq_raw(closure, call);
    compare_oracle(a, root, Some(&resolver), true, &[0,1,2,3,4], None, true);
}

#[test]
fn cross_module_inline_of_a_body_that_holds_a_function() {
    // The function inside the inlined body gets its header while the fragment
    // is imported, after the unit's own header (the closure's). The lowering
    // reads headers from its own arena, so that header must be made there: a
    // header left in the source's table is read out of bounds, or as the
    // closure's.
    use crate::cmi::persistent_env::CmjExportArity;
    use crate::js_ir::ModulePathResolver;
    use crate::lambda::{ApInfo, FieldDbgInfo, LamLoc, Lambda, lam_arity::Arity, lam_primitive::Primitive};
    let resolver = ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
    let param = Ident::new("arg", 100, IdentFlags::NONE);
    let first = Ident::new("first", 101, IdentFlags::NONE);
    let second = Ident::new("second", 102, IdentFlags::NONE);
    let inner = Lambda::function_(2, vec![first, second], Lambda::var(param), Default::default(), LamLoc::NONE);
    resolver.set_bir_test_export("Other", "run", CmjExportArity::Single(Arity::info(vec![1], false)),
        Some(Lambda::function_(1, vec![param], inner, Default::default(), LamLoc::NONE)));
    let mut a = LamArena::new();
    let global = a.global_module(Ident::create_persistent("Other"));
    let callee = a.prim_raw(Primitive::Pfield(0, FieldDbgInfo::Module { name: crate::name::Name::new("run") }), &[global], LamLoc::NONE);
    let arg = a.const_(C::JsNull);
    let call = a.apply_raw(callee, &[arg], ApInfo { loc: LamLoc::NONE });
    let mutable = Ident::new("mutable", 10, IdentFlags::NONE);
    let assignment = a.assign(mutable, arg);
    let unit = Ident::new("unit", 11, IdentFlags::NONE);
    let attr = crate::lambda::FunctionAttribute { one_unit_arg: true, ..Default::default() };
    let closure = a.function_(1, &[unit], assignment, attr, LamLoc::NONE);
    let root = a.seq_raw(closure, call);
    compare_oracle(a, root, Some(&resolver), true, &[0,1,2,3,4], None, true);
}

/// The legacy pipeline on one function bound to an exported `run`, with the
/// passes `order` names (1 flatten, 2 external shadow, 3 tail-call inlining,
/// 4 record rest, 5 substitution and dead marks, 6 shake), printed. For the T4
/// ordering findings below.
fn legacy_text(build: impl Fn(&mut LamArena) -> Lam, order: &[u8]) -> String {
    legacy_text_assigning(build, order, &Default::default())
}

/// `legacy_text` with `assignable`, the variables the module assigns, given
/// to P3 and P5 as the backend in use gives them (`LambdaCompiler::assignable`).
fn legacy_text_assigning(build: impl Fn(&mut LamArena) -> Lam, order: &[u8], assignable: &ahash::AHashSet<Ident>) -> String {
    let mut a = LamArena::new();
    let root = build(&mut a);
    let exported = Ident::new("run", 900, IdentFlags::NONE);
    let mut compiler = LambdaCompiler::new();
    let compiled = compiler.bir_lower_oracle(&mut a, root, Cont::Declare(LetKind::Strict, VarId(0)), exported);
    let program = JsDepsProgram { program: JsProgram::new_in(compiled.prelude, vec![exported], compiler.j), modules: vec![], side_effect: None };
    legacy_passes(program, order, assignable)
}

/// The text of `program` after the passes `order` of the backend in use, by
/// their numbers in THREE_TREES 11.4; 7 empties the declarations pass 3 left
/// dead, as check mode does before it compares (`before`); 8 makes a dead
/// record rest the statement of its value; 10 is pass 5 in a unit that preserves JSX.
fn legacy_passes(mut program: JsDepsProgram, order: &[u8], assignable: &ahash::AHashSet<Ident>) -> String {
    use crate::lambda::js_pass_flatten_and_mark_dead::apply_js_flatten_pass as flatten;
    use crate::lambda::js_shake::apply_js_shake_pass as shake;
    for pass in order {
        program = match pass {
            1 => flatten(program),
            2 => crate::lambda::js_pass_external_shadow::apply_external_shadow_pass(program),
            3 => crate::lambda::js_pass_tailcall_inline::apply_js_tailcall_inline_pass(program, assignable, &Default::default()),
            4 => crate::lambda::js_pass_record_rest::apply_js_record_rest_pass(program),
            5 => crate::lambda::js_pass_flatten_and_mark_dead::apply_js_flatten_and_mark_dead_pass(program, assignable, false),
            10 => crate::lambda::js_pass_flatten_and_mark_dead::apply_js_flatten_and_mark_dead_pass(program, assignable, true),
            6 => shake(program),
            7 => {
                crate::lambda::js_pass_tailcall_inline::empty_dead_declarations(&mut program.program);
                program
            }
            8 => {
                crate::lambda::js_pass_tailcall_inline::state_dead_rests(&mut program.program);
                program
            }
            _ => unreachable!("pass number"),
        };
    }
    crate::js_ir::print_deps_program_with_directives_and_options(&program, None, &[], false, false, false)
}

fn call(a: &mut LamArena, callee: Lam, args: &[Lam]) -> Lam {
    use crate::lambda::{ApInfo, LamLoc};
    a.apply_raw(callee, args, ApInfo { loc: LamLoc::NONE })
}

#[test]
fn a_tail_call_site_inside_a_returned_conditional_exists_only_after_the_flatten_pass() {
    // THREE_TREES.md 11.4, finding 1. `run = c => { let f = p => ext(p, p); return c ? f(1) : 2 }`.
    use crate::lambda::LamLoc;
    let build = |a: &mut LamArena| {
        let (f, p, c) = (Ident::new("f", 10, IdentFlags::NONE), Ident::new("p", 11, IdentFlags::NONE), Ident::new("c", 12, IdentFlags::NONE));
        let ext = a.var(Ident::new("ext", 13, IdentFlags::NONE));
        let (p1, p2) = (a.var(p), a.var(p));
        let body = call(a, ext, &[p1, p2]);
        let function = a.function_(1, &[p], body, Default::default(), LamLoc::NONE);
        let one = a.const_(C::Int { i: 1, comment: None });
        let two = a.const_(C::Int { i: 2, comment: None });
        let callee = a.var(f);
        let applied = call(a, callee, &[one]);
        let test = a.var(c);
        let branch = a.if_(test, applied, two);
        let inner = a.let_(LetKind::Strict, f, function, branch);
        a.function_(1, &[c], inner, Default::default(), LamLoc::NONE)
    };
    // The lowering hands over one `return` of a conditional: no block ends
    // in `return f(1)`.
    assert!(legacy_text(build, &[]).contains("  return c ? f(1) : 2;\n"));
    // The flatten pass splits it; the tail-call pass then finds the site.
    let legacy = legacy_text(build, &[1, 3, 5, 6]);
    assert!(legacy.contains("  if (c) {\n    return ext(1, 1);\n  } else {\n    return 2;\n  }\n"), "{legacy}");
    assert!(!legacy.contains("let f"));
    // Deciding on the shape the lowering wrote keeps the function.
    let early = legacy_text(build, &[3, 1, 5, 6]);
    assert!(early.contains("  let f = p => ext(p, p);\n  if (c) {\n    return f(1);\n"), "{early}");
}

#[test]
fn inlining_from_an_outer_scope_takes_the_last_use_of_a_variable_of_a_closed_scope() {
    // THREE_TREES.md 11.4, finding 3 (late zero).
    // `run = () => { let f = p => 1; return () => { let y = ext(); return f(y) } }`.
    use crate::lambda::LamLoc;
    let build = |a: &mut LamArena| {
        let (f, p, y) = (Ident::new("f", 10, IdentFlags::NONE), Ident::new("p", 11, IdentFlags::NONE), Ident::new("y", 12, IdentFlags::NONE));
        let one = a.const_(C::Int { i: 1, comment: None });
        let function = a.function_(1, &[p], one, Default::default(), LamLoc::NONE);
        let ext = a.var(Ident::new("ext", 13, IdentFlags::NONE));
        let value = call(a, ext, &[]);
        let callee = a.var(f);
        let arg = a.var(y);
        let applied = call(a, callee, &[arg]);
        let body = a.let_(LetKind::Strict, y, value, applied);
        let inner = a.function_(0, &[], body, Default::default(), LamLoc::NONE);
        let outer = a.let_(LetKind::Strict, f, function, inner);
        a.function_(0, &[], outer, Default::default(), LamLoc::NONE)
    };
    assert!(legacy_text(build, &[]).contains("    let y = ext();\n    return f(y);\n"));
    // `p` is renamed to `y` and the body never reads it: the dead marks, which
    // run after every inlining, turn `let y = ext()` into `ext()`.
    let legacy = legacy_text(build, &[1, 3, 5, 6]);
    assert!(legacy.contains("  return () => {\n    ext();\n    return 1;\n  };\n"), "{legacy}");
    // The splice takes the use of `y`; its declaration stays (P5 makes it
    // the statement `ext()`), and the text is the legacy one.
    assert_eq!(new_text(build, None, &[2, 6]).0, legacy_text(build, &[1, 3, 4, 5, 2, 6]));
    splice_tests::on_both(build);
    let mut a = LamArena::new();
    let root = build(&mut a);
    let input = bridge::import_lambda(&a, root).unwrap();
    let source_root = input.root;
    let mut state = State::new(input);
    let probed = state.probe(Cx::value(), source_root).unwrap();
    let lowered = state.complete(Cx::value(), probed);
    let y = lowered.program.idents.iter().position(|ident| ident.name() == "y").unwrap();
    let uses = lowered.program.arena.js_scope.as_ref().unwrap().uses[y];
    assert_eq!(uses.remaining, 0);
}

#[test]
fn a_declaration_the_tail_call_pass_finds_dead_is_not_materialised() {
    // THREE_TREES.md 11.4, finding 5. `run = () => { let x = (ext(1), ext(2)); 3 }`.
    use crate::lambda::{LamLoc, TagInfo};
    use crate::lambda::lam_primitive::{Primitive, Mutable};
    let build = |a: &mut LamArena| {
        let x = Ident::new("x", 10, IdentFlags::NONE);
        let ext = Ident::new("ext", 13, IdentFlags::NONE);
        let one = a.const_(C::Int { i: 1, comment: None });
        let two = a.const_(C::Int { i: 2, comment: None });
        let (e1, e2) = (a.var(ext), a.var(ext));
        let first = call(a, e1, &[one]);
        let second = call(a, e2, &[two]);
        let block = a.prim_raw(Primitive::Pmakeblock(TagInfo::Tuple, Mutable::Immutable), &[first, second], LamLoc::NONE);
        let three = a.const_(C::Int { i: 3, comment: None });
        let body = a.let_(LetKind::Strict, x, block, three);
        a.function_(0, &[], body, Default::default(), LamLoc::NONE)
    };
    // The tail-call pass counts no use of `x` and turns the declaration into
    // an expression statement before the substitution sees a block binding.
    let legacy = legacy_text(build, &[1, 3, 5, 6]);
    assert!(legacy.contains("  [\n    ext(1),\n    ext(2)\n  ];\n  return 3;\n"), "{legacy}");
    // Materialising where the declaration is lowered hoists the fields.
    let early = legacy_text(build, &[1, 5, 6]);
    assert!(early.contains("  let x_0 = ext(1);\n  let x_1 = ext(2);\n  return 3;\n"), "{early}");
}

#[test]
fn the_export_block_is_no_use_of_an_export() {
    // Reduced from Dom_storage.getItem. The export block refers to `f` once.
    // The lowering releases the block, so `built` is the count the tail-call
    // pass reads.
    use crate::lambda::{LamLoc, TagInfo};
    use crate::lambda::lam_primitive::{Mutable, Primitive};
    use crate::lambda::js_pass_external_shadow::apply_external_shadow_pass;
    use crate::lambda::js_pass_tailcall_inline::UseCounts;
    use crate::bir::shadow::LowerCheck;
    let mut a = LamArena::new();
    let f = Ident::new("f", 10, IdentFlags::NONE);
    let one = a.const_(C::Int { i: 1, comment: None });
    let function = a.function_(0, &[], one, Default::default(), LamLoc::NONE);
    let reference = a.var(f);
    let exports = a.prim_raw(Primitive::Pmakeblock(TagInfo::ModuleExport(vec![f]), Mutable::Immutable), &[reference], LamLoc::NONE);
    let root = a.let_(LetKind::Strict, f, function, exports);
    // The lowering reads the variables the importer records for an export
    // block, so the unit is imported the way the gate imports it.
    let input = bridge::import_for_lowering(&a, root).unwrap();
    let lowered = lower(input, None, false).unwrap();
    let var = lowered.program.idents.iter().position(|&id| id == f).unwrap();
    let built = lowered.program.arena.js_scope.as_ref().unwrap().uses[var].remaining;
    assert_eq!(built, 0);

    let mut compiler = LambdaCompiler::new();
    let (_, check) = compiler.compile_deps_program_with_lower_check::<true>(a, root, Default::default());
    let Some(LowerCheck::Supported(pair)) = check else { panic!("supported export tuple") };
    let legacy = apply_external_shadow_pass(pair.programs[0].clone());
    let mut counts = UseCounts::default();
    crate::js_ir::walk::walk_block(&mut counts, &legacy.program.arena, &legacy.program.block);
    assert_eq!(counts.counts.get(&f).copied().unwrap_or(0), 0);
    let print = |p: &JsDepsProgram| crate::js_ir::print_deps_program_with_directives_and_options(p, None, &[], false, false, false);
    let expected = "\n\n\nfunction f() {\n  return 1;\n}\n\nexport {\n  f,\n}\n/* No side effect */\n";
    assert_eq!(print(&pair.programs[0]), expected);
    assert_eq!(print(&pair.programs[1]), expected);
}

#[test]
fn flattening_a_copied_return_branch_changes_the_simplify_if_head_reader() {
    // Reduced from Primitive_object.res, lower mismatch at line 75. A one-case
    // string switch lowers via State::if_statement: take_list, then J-S3.
    // R5 changes its last then-statement from Return(Cond) to If. The
    // simplify_if_head exit test stops recognizing it as a return and keeps
    // the else branch, whereas the legacy order moves that branch after it.
    use crate::js_ir::arena::ExprKind;
    use crate::js_ir::build::stmt;
    use crate::lambda::{LamLoc, lam_primitive::Primitive};
    use crate::lambda::js_pass_flatten_and_mark_dead::apply_js_flatten_pass as flatten;
    use crate::lambda::js_pass_external_shadow::apply_external_shadow_pass as shadow;
    use crate::lambda::js_pass_record_rest::apply_js_record_rest_pass as rest;
    use crate::lambda::js_shake::apply_js_shake_pass as shake;
    let mut a = LamArena::new();
    let x = Ident::new("x", 10, IdentFlags::NONE);
    let y = Ident::new("y", 11, IdentFlags::NONE);
    let exported = Ident::new("run", 900, IdentFlags::NONE);
    let test = a.var(y);
    let one = a.const_(C::Int { i: 1, comment: None });
    let two = a.const_(C::Int { i: 2, comment: None });
    let yes = a.if_(test, one, two);
    let effect = a.prim_raw(Primitive::PinitMod, &[], LamLoc::NONE);
    let three = a.const_(C::Int { i: 3, comment: None });
    let no = a.seq_raw(effect, three);
    let test = a.var(x);
    let switch = a.string_switch(test, &[("a", yes)], Some(no));
    let root = a.function_(2, &[x, y], switch, Default::default(), LamLoc::NONE);
    let mut compiler = LambdaCompiler::new();
    let compiled = compiler.bir_lower_oracle(&mut a, root, Cont::Declare(LetKind::Strict, VarId(0)), exported);
    let raw = JsDepsProgram { program: JsProgram::new_in(compiled.prelude, vec![exported], compiler.j), modules: vec![], side_effect: None };
    let mut early = raw.clone();
    let j = &early.program.arena;
    let StmtKind::Variable(declaration) = j.sk(early.program.block[0]) else { panic!("run declaration") };
    let mut declaration = j.var(declaration).clone();
    let ExprKind::Fun(function) = j.ek(declaration.value.unwrap()) else { panic!("run function") };
    let mut function = j.fun(function);
    let mut body = j.stmts(function.body).to_vec();
    while let [statement] = body.as_slice() {
        let StmtKind::Block(inner) = j.sk(*statement) else { break; };
        body = j.stmts(inner).to_vec();
    }
    let StmtKind::If(test, yes, no) = j.sk(body[0]) else { panic!("switch guard") };
    assert!(j.stmts(no).is_empty());
    let &[returned] = j.stmts(yes) else { panic!("one returned conditional") };
    let StmtKind::Return(value) = j.sk(returned) else { panic!("R5 input") };
    assert!(matches!(j.ek(value), ExprKind::Cond(..)));
    assert_eq!(body.len(), 3);

    // Recreate exactly the copied-branch boundary, not a new production path.
    // The legacy Flatten is the oracle for R5; all other input is unchanged.
    early.program.block = j.stmts(yes).to_vec();
    early = flatten(early);
    let yes = std::mem::take(&mut early.program.block);
    assert!(matches!(early.program.arena.sk(yes[0]), StmtKind::If(..)));
    let j = &mut early.program.arena;
    let statement = stmt::if_(test, &yes, &body[1..], j);
    function.body = j.stmt_list(&[statement]);
    let function = j.fun_id(function);
    declaration.value = Some(j.expr(ExprKind::Fun(function)));
    let declaration = j.var_id(declaration);
    early.program.block = vec![j.stmt(StmtKind::Variable(declaration))];
    let finish = |p| shake(dead(rest(inline(shadow(p))), false));
    let legacy = finish(flatten(raw));
    let moved = finish(early);
    let print = |p: &JsDepsProgram| crate::js_ir::print_deps_program_with_directives_and_options(p, None, &[], false, false, false);
    assert_eq!(print(&legacy), "\n\n\nfunction run(x, y) {\n  if (x === \"a\") {\n    if (y) {\n      return 1;\n    } else {\n      return 2;\n    }\n  }\n  Primitive_module.init();\n  return 3;\n}\n\nexport {\n  run,\n}\n/* No side effect */\n");
    assert_eq!(print(&moved), "\n\n\nfunction run(x, y) {\n  if (x === \"a\") {\n    if (y) {\n      return 1;\n    } else {\n      return 2;\n    }\n  } else {\n    Primitive_module.init();\n    return 3;\n  }\n}\n\nexport {\n  run,\n}\n/* No side effect */\n");
}

#[test]
fn inlining_before_the_external_shadow_pass_hides_the_binding_that_shadows_a_global() {
    // THREE_TREES.md 11.4, "T4c design" (c), first counterexample.
    // `run = a => { let g = location => ext(location, <global location>); return g(a) }`.
    // P2 qualifies a global that a binding of its scope shadows. With P3 after
    // it, P2 sees the parameter `location` around the reference. With the
    // splice before it, the parameter was renamed to `a` and is gone.
    use crate::lambda::LamLoc;
    let build = |a: &mut LamArena| {
        let (g, p, arg) = (Ident::new("g", 10, IdentFlags::NONE), Ident::new("location", 11, IdentFlags::NONE), Ident::new("a", 12, IdentFlags::NONE));
        let ext = a.var(Ident::new("ext", 13, IdentFlags::NONE));
        let (read, global) = (a.var(p), a.var(Ident::create_js("location")));
        let body = call(a, ext, &[read, global]);
        let function = a.function_(1, &[p], body, Default::default(), LamLoc::NONE);
        let callee = a.var(g);
        let x = a.var(arg);
        let applied = call(a, callee, &[x]);
        let inner = a.let_(LetKind::Strict, g, function, applied);
        a.function_(1, &[arg], inner, Default::default(), LamLoc::NONE)
    };
    let text = |value: &str| format!("\n\n\nfunction run(a) {{\n  return ext(a, {value});\n}}\n\nexport {{\n  run,\n}}\n/* No side effect */\n");
    // The legacy order.
    assert_eq!(legacy_text(build, &[1, 2, 3, 4, 5, 6]), text("globalThis.location"));
    // Step A in the lowering: the inlining decided before P1 and P2 run.
    assert_eq!(legacy_text(build, &[3, 1, 2, 4, 5, 6]), text("location"));
}

#[test]
fn flattening_after_a_site_in_a_returned_conditional_was_spliced_maps_its_predicate() {
    // THREE_TREES.md 11.4, "T4c design" (c), second counterexample.
    // `run = c => { let f = p => ext(p, p); return ext(z => z ? 1 : 2) ? f(c) : 3 }`.
    // The site is inside a returned conditional, so the statement has to
    // become an `if` before the callee's statements can stand in a branch.
    // P1's own rule for a returned conditional leaves the predicate as it
    // is; P1 run on the `if` maps the predicate and flattens the callback.
    use crate::lambda::LamLoc;
    let build = |a: &mut LamArena| {
        let (f, p, c, z) = (Ident::new("f", 10, IdentFlags::NONE), Ident::new("p", 11, IdentFlags::NONE), Ident::new("c", 12, IdentFlags::NONE), Ident::new("z", 14, IdentFlags::NONE));
        let ext = Ident::new("ext", 13, IdentFlags::NONE);
        let callee = a.var(ext);
        let (p1, p2) = (a.var(p), a.var(p));
        let body = call(a, callee, &[p1, p2]);
        let function = a.function_(1, &[p], body, Default::default(), LamLoc::NONE);
        let one = a.const_(C::Int { i: 1, comment: None });
        let two = a.const_(C::Int { i: 2, comment: None });
        let three = a.const_(C::Int { i: 3, comment: None });
        let test = a.var(z);
        let chosen = a.if_(test, one, two);
        let callback = a.function_(1, &[z], chosen, Default::default(), LamLoc::NONE);
        let callee = a.var(ext);
        let test = call(a, callee, &[callback]);
        let callee = a.var(f);
        let arg = a.var(c);
        let applied = call(a, callee, &[arg]);
        let branch = a.if_(test, applied, three);
        let inner = a.let_(LetKind::Strict, f, function, branch);
        a.function_(1, &[c], inner, Default::default(), LamLoc::NONE)
    };
    assert!(legacy_text(build, &[]).contains("  return ext(z => z ? 1 : 2) ? f(c) : 3;\n"));
    let text = |predicate: &str| format!("\n\n\nfunction run(c) {{\n  if (ext({predicate})) {{\n    return ext(c, c);\n  }} else {{\n    return 3;\n  }}\n}}\n\nexport {{\n  run,\n}}\n/* No side effect */\n");
    // The legacy order: the callback keeps its returned conditional.
    assert_eq!(legacy_text(build, &[1, 2, 3, 4, 5, 6]), text("z => z ? 1 : 2"));
    // The `if` exists before P1 runs: the first flatten stands for the
    // reshaping of the path to the site, the second is P1 after step A.
    assert_eq!(
        legacy_text(build, &[1, 3, 1, 2, 4, 5, 6]),
        text("z => {\n      if (z) {\n        return 1;\n      } else {\n        return 2;\n      }\n    }"),
    );
}

/// Step A's decisions for one Lambda (not simplified first) against the
/// legacy tail-call pass on the same program after P1: the comparison
/// counters, and `(name, status, inline, built)` per decided declaration.
fn step_a(build: impl Fn(&mut LamArena) -> Lam) -> (DecisionStats, Vec<(String, crate::js_ir::op::UsedStats, bool, u32)>) {
    use crate::js_ir::op::UsedStats;
    let mut a = LamArena::new();
    let root = build(&mut a);
    let input = bridge::import_lambda(&a, root).unwrap();
    let source_root = input.root;
    let mut state = State::new(input);
    state.keep_unsealed = true;
    let probed = state.probe(Cx::value(), source_root).unwrap();
    let lowered = state.complete(Cx::value(), probed);
    let program = crate::lambda::js_pass_flatten_and_mark_dead::apply_js_flatten_pass(lowered.unsealed.unwrap().unwrap());
    let scope = lowered.program.arena.js_scope.as_ref().unwrap();
    let decisions: Vec<_> = scope.decisions.iter().map(|decision| (lowered.program.idents[decision.var.index()], *decision)).collect();
    let stats = crate::bir::shadow::compare_decisions(&decisions, &Default::default(), &program.program);
    let status = |bits| [UsedStats::DeadPure, UsedStats::DeadNonPure, UsedStats::Exported, UsedStats::OncePure, UsedStats::Used]
        .into_iter().find(|status| *status as u32 == bits).unwrap();
    let rows = decisions.iter().map(|(ident, d)| (ident.name().to_string(), status(d.status()), d.inline(), d.built())).collect();
    (stats, rows)
}

fn agrees(stats: &DecisionStats) {
    assert_eq!(
        (stats.decision_extra, stats.decision_missing, stats.decision_copied, stats.decision_count_differences, stats.decision_status_differences, stats.decision_site_differences),
        (0, 0, 0, 0, 0, 0)
    );
    assert_eq!(stats.decision_rows, stats.decision_legacy);
    assert_eq!(stats.decision_inline, stats.decision_legacy_inline);
}

/// `c => { let f = p => ext(p, p); <body(f, c)> }`.
fn with_local_function(a: &mut LamArena, body: impl Fn(&mut LamArena, Ident, Ident) -> Lam) -> Lam {
    use crate::lambda::LamLoc;
    let (f, p, c) = (Ident::new("f", 10, IdentFlags::NONE), Ident::new("p", 11, IdentFlags::NONE), Ident::new("c", 12, IdentFlags::NONE));
    let ext = a.var(Ident::new("ext", 13, IdentFlags::NONE));
    let (p1, p2) = (a.var(p), a.var(p));
    let value = call(a, ext, &[p1, p2]);
    let function = a.function_(1, &[p], value, Default::default(), LamLoc::NONE);
    let body = body(a, f, c);
    let inner = a.let_(LetKind::Strict, f, function, body);
    a.function_(1, &[c], inner, Default::default(), LamLoc::NONE)
}

#[test]
fn step_a_decides_as_the_tail_call_pass_does() {
    // THREE_TREES.md 11.4, "T4c design" (a) and (b): the decisions only.
    use crate::js_ir::op::UsedStats;
    use crate::lambda::LamLoc;
    use crate::lambda::lam_primitive::Primitive;
    let int = |a: &mut LamArena, i| a.const_(C::Int { i, comment: None });
    let apply_f = |a: &mut LamArena, f: Ident, i: i32| {
        let callee = a.var(f);
        let arg = a.const_(C::Int { i, comment: None });
        call(a, callee, &[arg])
    };
    let row = |rows: &[(String, UsedStats, bool, u32)], name: &str| rows.iter().find(|row| row.0 == name).cloned().unwrap();
    // A function called once, by the `return` that ends its scope.
    let (stats, rows) = step_a(|a| with_local_function(a, |a, f, _| apply_f(a, f, 1)));
    agrees(&stats);
    assert_eq!(row(&rows, "f"), ("f".into(), UsedStats::OncePure, true, 1));
    // The same call in a branch of a returned conditional (finding 1).
    let (stats, rows) = step_a(|a| with_local_function(a, |a, f, c| {
        let applied = apply_f(a, f, 1);
        let (test, two) = (a.var(c), int(a, 2));
        a.if_(test, applied, two)
    }));
    agrees(&stats);
    assert_eq!(row(&rows, "f"), ("f".into(), UsedStats::OncePure, true, 1));
    // Below two conditionals and as the last operand of a sequence.
    let (stats, rows) = step_a(|a| with_local_function(a, |a, f, c| {
        let applied = apply_f(a, f, 1);
        let effect = a.prim_raw(Primitive::PinitMod, &[], LamLoc::NONE);
        let sequence = a.seq_raw(effect, applied);
        let (test, two) = (a.var(c), int(a, 2));
        let inner = a.if_(test, sequence, two);
        let (test, three) = (a.var(c), int(a, 3));
        a.if_(test, three, inner)
    }));
    agrees(&stats);
    assert_eq!(row(&rows, "f"), ("f".into(), UsedStats::OncePure, true, 1));
    // Two calls: used, no candidate.
    let (stats, rows) = step_a(|a| with_local_function(a, |a, f, c| {
        let (first, second, test) = (apply_f(a, f, 1), apply_f(a, f, 2), a.var(c));
        a.if_(test, first, second)
    }));
    agrees(&stats);
    assert_eq!(row(&rows, "f"), ("f".into(), UsedStats::Used, false, 2));
    // One use that is no tail call: an argument.
    let (stats, rows) = step_a(|a| with_local_function(a, |a, f, _| {
        let (ext, argument) = (a.var(Ident::new("ext", 13, IdentFlags::NONE)), a.var(f));
        call(a, ext, &[argument])
    }));
    agrees(&stats);
    assert_eq!(row(&rows, "f"), ("f".into(), UsedStats::OncePure, false, 1));
    // The call is a predicate, or the head of a sequence: no site.
    let (stats, rows) = step_a(|a| with_local_function(a, |a, f, _| {
        let (test, one, two) = (apply_f(a, f, 1), int(a, 1), int(a, 2));
        a.if_(test, one, two)
    }));
    agrees(&stats);
    assert_eq!(row(&rows, "f"), ("f".into(), UsedStats::OncePure, false, 1));
    // Never used: dead and pure.
    let (stats, rows) = step_a(|a| with_local_function(a, |a, _, _| int(a, 3)));
    agrees(&stats);
    assert_eq!(row(&rows, "f"), ("f".into(), UsedStats::DeadPure, false, 0));
}

#[test]
fn step_a_finds_a_dead_block_binding_and_no_site_in_the_boundary_shape() {
    use crate::js_ir::op::UsedStats;
    use crate::lambda::{LamLoc, TagInfo};
    use crate::lambda::lam_compat::FieldDbgInfo;
    use crate::lambda::lam_primitive::{Mutable, Primitive};
    // Finding 5: `() => { let x = (ext(1), ext(2)); 3 }`.
    let (stats, rows) = step_a(|a| {
        let x = Ident::new("x", 10, IdentFlags::NONE);
        let ext = Ident::new("ext", 13, IdentFlags::NONE);
        let (one, two) = (a.const_(C::Int { i: 1, comment: None }), a.const_(C::Int { i: 2, comment: None }));
        let (e1, e2) = (a.var(ext), a.var(ext));
        let (first, second) = (call(a, e1, &[one]), call(a, e2, &[two]));
        let block = a.prim_raw(Primitive::Pmakeblock(TagInfo::Tuple, Mutable::Immutable), &[first, second], LamLoc::NONE);
        let three = a.const_(C::Int { i: 3, comment: None });
        let body = a.let_(LetKind::Strict, x, block, three);
        a.function_(0, &[], body, Default::default(), LamLoc::NONE)
    });
    agrees(&stats);
    assert_eq!(rows, vec![("x".to_string(), UsedStats::DeadNonPure, false, 0)]);
    // The boundary shape: `() => { let pair = (x => x, 1); pair[0](2) }`.
    let (stats, rows) = step_a(|a| {
        let (pair, x) = (Ident::new("pair", 10, IdentFlags::NONE), Ident::new("x", 11, IdentFlags::NONE));
        let read = a.var(x);
        let function = a.function_(1, &[x], read, Default::default(), LamLoc::NONE);
        let one = a.const_(C::Int { i: 1, comment: None });
        let block = a.prim_raw(Primitive::Pmakeblock(TagInfo::Tuple, Mutable::Immutable), &[function, one], LamLoc::NONE);
        let target = a.var(pair);
        let field = a.prim_raw(Primitive::Pfield(0, FieldDbgInfo::Tuple), &[target], LamLoc::NONE);
        let two = a.const_(C::Int { i: 2, comment: None });
        let applied = call(a, field, &[two]);
        let body = a.let_(LetKind::Strict, pair, block, applied);
        a.function_(0, &[], body, Default::default(), LamLoc::NONE)
    });
    agrees(&stats);
    assert_eq!(rows, vec![("pair".to_string(), UsedStats::OncePure, false, 1)]);
    assert_eq!(stats.decision_inline, 0);
}

#[test]
fn step_a_reads_the_export_set_at_the_top_level() {
    // The unit path: `let f = () => 1` exported, and `g` called once by the
    // exported `h`. Lambda simplification is skipped by lowering directly.
    use crate::bir::shadow::LowerCheck;
    use crate::lambda::{LamLoc, TagInfo};
    use crate::lambda::lam_primitive::{Mutable, Primitive};
    let mut a = LamArena::new();
    let f = Ident::new("f", 10, IdentFlags::NONE);
    let one = a.const_(C::Int { i: 1, comment: None });
    let function = a.function_(0, &[], one, Default::default(), LamLoc::NONE);
    let reference = a.var(f);
    let exports = a.prim_raw(Primitive::Pmakeblock(TagInfo::ModuleExport(vec![f]), Mutable::Immutable), &[reference], LamLoc::NONE);
    let root = a.let_(LetKind::Strict, f, function, exports);
    let mut compiler = LambdaCompiler::new();
    let (_, check) = compiler.compile_deps_program_with_lower_check::<true>(a, root, Default::default());
    let Some(LowerCheck::Supported(pair)) = check else { panic!("supported unit") };
    let stats = pair.stats.decisions;
    agrees(&stats);
    assert_eq!((stats.decision_rows, stats.decision_inline), (1, 0));
}

#[test]
fn ten_thousand_declarations_are_recorded_in_linear_steps() {
    // A run of 10,000 declarations: `f_i = p => ext(p)` and
    // `g_i = () => f_i(1)`, alternating; every `f_i` has one use, the tail
    // call of `g_i`. One step per statement of a list, one per decision, one
    // per tail call and one per argument recorded.
    use crate::lambda::LamLoc;
    let mut a = LamArena::new();
    let mut root = a.const_(C::JsNull);
    for i in (0..5_000).rev() {
        let (f, g, p) = (Ident::new("f", 3 * i + 1, IdentFlags::NONE), Ident::new("g", 3 * i + 2, IdentFlags::NONE), Ident::new("p", 3 * i + 3, IdentFlags::NONE));
        let (ext, read) = (a.var(Ident::new("ext", 20_000, IdentFlags::NONE)), a.var(p));
        let value = call(&mut a, ext, &[read]);
        let callee_function = a.function_(1, &[p], value, Default::default(), LamLoc::NONE);
        let (callee, one) = (a.var(f), a.const_(C::Int { i: 1, comment: None }));
        let applied = call(&mut a, callee, &[one]);
        let caller = a.function_(0, &[], applied, Default::default(), LamLoc::NONE);
        root = a.let_(LetKind::Strict, g, caller, root);
        root = a.let_(LetKind::Strict, f, callee_function, root);
    }
    let input = bridge::import_lambda(&a, root).unwrap();
    let source_root = input.root;
    let mut state = State::new(input);
    let probed = state.probe(Cx::value(), source_root).unwrap();
    let lowered = state.complete(Cx::value(), probed);
    let scope = lowered.program.arena.js_scope.as_ref().unwrap();
    assert_eq!(scope.decisions.len(), 10_000);
    assert_eq!(scope.decisions.iter().filter(|decision| decision.inline()).count(), 5_000);
    // 10,000 declarations and the sentinel, 10,000 bodies of one `return`;
    // 10,000 decisions, 10,000 tail calls, 5,000 arguments (the callee of
    // the other 5,000 is `ext`, which nothing binds).
    assert_eq!(lowered.switch_stats.close_steps, 10_001 + 10_000 + 10_000 + 10_000 + 5_000);
}

#[test]
fn a_pure_branch_the_flatten_rules_drop_takes_an_occurrence() {
    // THREE_TREES.md 11.4, "T4c design" (b), first hazard.
    // `c => { let x = ext(); ignore(c ? x : ext()); 3 }`: the lowering writes
    // the expression statement `c ? x : ext();`. P1 drops the branch `x`
    // (`if (!c) { ext(); }`), so P3 counts no use of `x` and makes the
    // declaration an expression statement. The status is read where the
    // seal closes the list, so the lowering counts zero too.
    use crate::js_ir::op::UsedStats;
    use crate::lambda::LamLoc;
    use crate::lambda::lam_primitive::Primitive;
    let build = |a: &mut LamArena| {
        let (c, x) = (Ident::new("c", 12, IdentFlags::NONE), Ident::new("x", 14, IdentFlags::NONE));
        let ext = Ident::new("ext", 13, IdentFlags::NONE);
        let callee = a.var(ext);
        let effect = call(a, callee, &[]);
        let (test, read) = (a.var(c), a.var(x));
        let chosen = a.if_(test, read, effect);
        let ignored = a.prim_raw(Primitive::Pignore, &[chosen], LamLoc::NONE);
        let three = a.const_(C::Int { i: 3, comment: None });
        let body = a.seq_raw(ignored, three);
        let callee = a.var(ext);
        let value = call(a, callee, &[]);
        let body = a.let_(LetKind::Strict, x, value, body);
        a.function_(1, &[c], body, Default::default(), LamLoc::NONE)
    };
    assert!(legacy_text(build, &[]).contains("  let x = ext();\n  c ? x : ext();\n  return 3;\n"));
    assert!(legacy_text(build, &[1, 2, 3, 4, 5, 6]).contains("  ext();\n  if (!c) {\n    ext();\n  }\n  return 3;\n"));
    let (stats, rows) = step_a(build);
    assert_eq!(rows, vec![("x".to_string(), UsedStats::DeadNonPure, false, 0)]);
    agrees(&stats);
    assert_eq!(new_text(build, None, &[2]).0, legacy_text(build, &[1, 3, 4, 5]));
}

#[test]
fn a_copied_function_doubles_the_legacy_count_of_the_variables_declared_inside_it() {
    // THREE_TREES.md 11.4, "T4c design" (b), second hazard.
    // `() => { let g = p => ext(p); g(1) }`, then the function value copied
    // as the J normaliser copies a repeated pure function (`copy_j`): the
    // copy's `g` is a variable of its own that prints as the original. P3
    // counts the identifier: two uses, so neither call is spliced
    // (`Plan::count_copies`).
    use crate::js_ir::op::UsedStats;
    use crate::lambda::LamLoc;
    let mut a = LamArena::new();
    let (g, p) = (Ident::new("g", 10, IdentFlags::NONE), Ident::new("p", 11, IdentFlags::NONE));
    let (ext, read) = (a.var(Ident::new("ext", 13, IdentFlags::NONE)), a.var(p));
    let value = call(&mut a, ext, &[read]);
    let function = a.function_(1, &[p], value, Default::default(), LamLoc::NONE);
    let (callee, one) = (a.var(g), a.const_(C::Int { i: 1, comment: None }));
    let applied = call(&mut a, callee, &[one]);
    let body = a.let_(LetKind::Strict, g, function, applied);
    let root = a.function_(0, &[], body, Default::default(), LamLoc::NONE);
    let input = bridge::import_lambda(&a, root).unwrap();
    let source_root = input.root;
    let mut state = State::new(input);
    state.keep_unsealed = true;
    let probed = state.probe(Cx::value(), source_root).unwrap();
    let out = state.realize(Cx::value(), probed);
    let row = crate::bir::lower::out::row_of(&state.arena, out.value.as_ref().unwrap());
    let copy = crate::bir::j::logic::copy_j(&mut state.arena, row);
    let statement = state.arena.new_node(View::SExp { value: copy }, 0);
    state.statements.push(crate::bir::j::rows::Rows::stmt_from_node(statement));
    let lowered = state.complete(Cx::value(), Probed::Out(out));
    lowered.program.arena.validate(Some(lowered.program.root)).unwrap();
    let scope = lowered.program.arena.js_scope.as_ref().unwrap();
    let origin = |var: usize| lowered.program.arena.vars.j_origin[var].index();
    let copies: Vec<usize> = (0..scope.uses.len()).filter(|&var| lowered.program.idents[origin(var)] == g).collect();
    // Two variables print as `g`; each has one occurrence.
    assert_eq!(copies.len(), 2);
    assert!(copies.iter().all(|&var| scope.uses[var].remaining == 1));
    // One decision per copy, neither an inline candidate.
    let decisions: Vec<_> = scope.decisions.iter().map(|decision| (lowered.program.idents[origin(decision.var.index())], *decision)).collect();
    assert_eq!(decisions.len(), 2);
    for (_, decision) in &decisions {
        assert_eq!((decision.status(), decision.inline(), decision.built()), (UsedStats::Used as u32, false, 1));
    }
    assert_eq!(lowered.switch_stats.splice.spliced, 0);
    // The legacy pass on the same program: `g` is used twice, no candidate.
    let program = crate::lambda::js_pass_flatten_and_mark_dead::apply_js_flatten_pass(lowered.unsealed.unwrap().unwrap());
    let legacy = crate::lambda::js_pass_tailcall_inline::decisions(&program.program, &Default::default());
    assert_eq!(legacy[&g], (UsedStats::Used, 2, false));
    let stats = crate::bir::shadow::compare_decisions(&decisions, &Default::default(), &program.program);
    assert_eq!((stats.decision_count_differences, stats.decision_status_differences, stats.decision_inline, stats.decision_legacy_inline), (0, 0, 0, 0));
}

#[test]
fn ten_thousand_return_sites_are_read_in_three_steps_each() {
    // One `return` of 10,000 nested conditionals, each with a call of its own
    // callee in one branch. The seal makes each a list of its own, which is
    // closed once.
    use crate::lambda::LamLoc;
    let mut a = LamArena::new();
    let callee = a.var(Ident::new("f", 1, IdentFlags::NONE));
    let mut root = call(&mut a, callee, &[]);
    for i in 0..10_000 {
        let test = a.var(Ident::new("c", 20_000, IdentFlags::NONE));
        let callee = a.var(Ident::new("f", i + 2, IdentFlags::NONE));
        let applied = call(&mut a, callee, &[]);
        root = a.if_(test, applied, root);
    }
    let root = a.function_(0, &[], root, Default::default(), LamLoc::NONE);
    let input = bridge::import_lambda(&a, root).unwrap();
    let source_root = input.root;
    let mut state = State::new(input);
    let probed = state.probe(Cx::value(), source_root).unwrap();
    let lowered = state.complete(Cx::value(), probed);
    let scope = lowered.program.arena.js_scope.as_ref().unwrap();
    assert!(scope.decisions.is_empty());
    // One `return` or `if` a list (F5 makes two lists of a conditional),
    // the sentinel, and one read per recorded tail call.
    assert_eq!(lowered.switch_stats.close_steps, 20_001 + 1 + 10_001);
    assert_eq!(lowered.switch_stats.statements_copied, 2);
}

#[test]
fn a_declaration_is_decided_once() {
    // The status is read where the seal closes a list, and a list closes
    // once, however often the lowering moved its statements. 10,000 nested
    // `if c { let y = ext(); y } else { ... }`.
    use crate::lambda::LamLoc;
    let mut a = LamArena::new();
    let ext = Ident::new("ext", 6, IdentFlags::NONE);
    let mut root = a.const_(C::Int { i: 1, comment: None });
    for i in 0..10_000 {
        let test = a.var(Ident::new("c", 5, IdentFlags::NONE));
        let callee = a.var(ext);
        let effect = call(&mut a, callee, &[]);
        let y = Ident::new("y", 1000 + i, IdentFlags::NONE);
        let read = a.var(y);
        let yes = a.let_(LetKind::Strict, y, effect, read);
        root = a.if_(test, yes, root);
    }
    let root = a.function_(0, &[], root, Default::default(), LamLoc::NONE);
    let input = bridge::import_lambda(&a, root).unwrap();
    let source_root = input.root;
    let mut state = State::new(input);
    let probed = state.probe(Cx::value(), source_root).unwrap();
    let lowered = state.complete(Cx::value(), probed);
    let scope = lowered.program.arena.js_scope.as_ref().unwrap();
    let stats = lowered.switch_stats;
    assert_eq!(scope.decisions.len(), 10_000);
    let mut decided: Vec<_> = scope.decisions.iter().map(|decision| decision.var).collect();
    decided.sort_unstable_by_key(|var| var.0);
    decided.dedup();
    assert_eq!(decided.len(), 10_000);
    // One step per statement where its list closes (three a level, the last
    // `return` and the function's) and one per decision, however many times a
    // statement was copied on the way.
    assert_eq!(stats.close_steps, 3 * 10_000 + 2 + scope.decisions.len());
}

#[test]
fn cached_external_templates_keep_fresh_binders_and_import_once() {
    use crate::cmi::persistent_env::CmjExportArity;
    use crate::lambda::{ApInfo, FieldDbgInfo, LamLoc, Lambda, lam_arity::Arity, lam_primitive::Primitive};
    for (copied, width) in [(false, 1), (true, 1), (true, 16)] {
        let params: Vec<_> = (0..width).map(|i| Ident::new("arg", 100 + i, IdentFlags::NONE)).collect();
        let local = Ident::new("local", 200, IdentFlags::NONE);
        let mut body = LamArena::new();
        let value = body.var(params[0]);
        let body_root = if copied {
            let init = body.prim_raw(Primitive::PinitMod, &[value], LamLoc::NONE);
            let mut uses = vec![body.var(local), body.var(local)];
            uses.extend(params[1..].iter().map(|&p| body.var(p)));
            let result = body.prim_raw(Primitive::Pmakearray, &uses, LamLoc::NONE);
            body.let_(LetKind::Strict, local, init, result)
        } else { value };
        let resolver = crate::js_ir::ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
        resolver.set_bir_test_export("Other", "run", CmjExportArity::Single(Arity::info(vec![width], false)),
            Some(Lambda::function_(width, params, body.export(body_root), Default::default(), LamLoc::NONE)));
        for count in [2, 10_000] {
            let mut a = LamArena::new();
            let calls: Vec<_> = (0..count).map(|i| {
                let module = a.global_module(Ident::create_persistent("Other"));
                let callee = a.prim_raw(Primitive::Pfield(0, FieldDbgInfo::Module { name: "run".into() }), &[module], LamLoc::NONE);
                let args: Vec<_> = (0..width).map(|j| {
                    let arg = a.const_(C::Int { i: i + j, comment: None });
                    if width > 1 && j % 3 == 0 { a.prim_raw(Primitive::PinitMod, &[arg], LamLoc::NONE) } else { arg }
                }).collect();
                a.apply_raw(callee, &args, ApInfo { loc: LamLoc::NONE })
            }).collect();
            let root = a.prim_raw(Primitive::Pmakearray, &calls, LamLoc::NONE);
            if count == 2 { compare_oracle(a.clone(), root, Some(&resolver), true, &[0,1,2,3,4], None, true); }
            let input = bridge::import_lambda(&a, root).unwrap(); let root = input.root;
            let mut state = State::new(input); state.cross_module_inline = true; state.resolver = Some(&resolver);
            let out = state.probe(Cx::returning(), root).unwrap(); let out = state.realize(Cx::returning(), out);
            assert_eq!(state.inline_imports, 1); assert_eq!(state.inline_reductions, count as usize);
            assert_eq!(state.inline_templates.len(), 1); assert_eq!(state.inline_param_stats.len(), width as usize);
            assert!(state.inline_foreign.is_empty() && state.inline_engine.stats.renames.is_empty());
            for node in state.statements.statements(out.stmts) { state.arena.release(node); }
            if let Some(value) = out.value { state.arena.release(crate::bir::lower::out::row(value)); }
            state.statements.kill(out.stmts);
        }
    }
}

/// The new side of the gate on the function `build` gives, bound to an
/// exported `run`: lowered and printed, after what `order` says beside
/// passes 1, 3, 4 and 5 (as `legacy_text`): 2 writes the references the
/// lowering marked as `globalThis.name` (`bridge_j::qualify`), and without 6
/// its shake keeps what nothing needs.
fn new_text(build: impl Fn(&mut LamArena) -> Lam, resolver: Option<&crate::js_ir::ModulePathResolver>, order: &[u8]) -> (String, usize) {
    let mut a = LamArena::new();
    let root = build(&mut a);
    let exported = Ident::new("run", 900, IdentFlags::NONE);
    let mut input = bridge::import_lambda(&a, root).unwrap();
    let var = input.arena.new_var_id(exported.name_atom(), exported.stamp() as u32);
    input.idents.push(exported);
    let source_root = input.root;
    let mut state = State::new(input);
    state.resolver = resolver;
    state.names.shake.keep = !order.contains(&6);
    state.arena.js_scope.as_mut().unwrap().facts[var.index()].state |= super::scope::VarFacts::EXPORTED;
    let cx = Cx::declare(LetKind::Strict, var);
    let probed = state.probe(cx, source_root).unwrap();
    // As `bir_lower_oracle`: the statements, without a value.
    let out = state.realize(cx, probed);
    let run = state.statements.since(Span { start: out.stmts.start, len: 0 });
    let list = crate::bir::j::rows::Rows::list_id(state.statements.take_list(&mut state.js, &mut state.arena, run));
    let lowered = state.finish(list, out.finished);
    lowered.program.arena.validate(Some(lowered.program.root)).unwrap();
    let bridge_j::Exported { mut program, qualified } = bridge_j::export_lowered(&lowered.program).unwrap();
    if order.first() == Some(&2) {
        bridge_j::qualify(&mut program, &qualified);
    }
    let program = JsDepsProgram { program: JsProgram::new_in(program.program.block, vec![exported], program.program.arena), modules: vec![], side_effect: None };
    (printed(&program), qualified.len())
}

/// The text of `program`.
fn printed(program: &JsDepsProgram) -> String {
    crate::js_ir::print_deps_program_with_directives_and_options(program, None, &[], false, false, false)
}

/// The oracle form of one external-shadow rule: the new side without pass 2
/// prints what the legacy side prints with it, after the flatten pass alone
/// and after all passes. Returns the final text and the number of
/// references the lowering marked.
fn shadow_rule(build: impl Fn(&mut LamArena) -> Lam + Copy) -> (String, usize) {
    assert_eq!(new_text(build, None, &[2]).0, legacy_text(build, &[1, 3, 4, 5, 2]));
    let (text, marked) = new_text(build, None, &[2, 6]);
    splice_tests::on_both(build);
    assert_eq!(text, legacy_text(build, &[1, 3, 4, 5, 2, 6]));
    (text, marked)
}

fn js_global(a: &mut LamArena, name: &str) -> Lam {
    a.var(Ident::create_js(name))
}

fn ext_call(a: &mut LamArena, args: &[Lam]) -> Lam {
    let ext = a.var(Ident::new("ext", 13, IdentFlags::NONE));
    call(a, ext, args)
}

#[test]
fn a_parameter_the_splice_replaces_shadows_no_global() {
    // THREE_TREES.md 11.4, "T4c design" (c), first counterexample: `run = a
    // => { let g = location => ext(location, <global location>); return
    // g(a) }`. The parameter `location` is replaced by `a`, so nothing
    // around the reference shadows it when it is decided, as in the legacy
    // order.
    use crate::lambda::LamLoc;
    let build = |a: &mut LamArena| {
        let (g, p, arg) = (Ident::new("g", 10, IdentFlags::NONE), Ident::new("location", 11, IdentFlags::NONE), Ident::new("a", 12, IdentFlags::NONE));
        let (read, global) = (a.var(p), js_global(a, "location"));
        let body = ext_call(a, &[read, global]);
        let function = a.function_(1, &[p], body, Default::default(), LamLoc::NONE);
        let callee = a.var(g);
        let x = a.var(arg);
        let applied = call(a, callee, &[x]);
        let inner = a.let_(LetKind::Strict, g, function, applied);
        a.function_(1, &[arg], inner, Default::default(), LamLoc::NONE)
    };
    let (text, marked) = new_text(build, None, &[2, 6]);
    splice_tests::on_both(build);
    assert_eq!(text, "\n\n\nfunction run(a) {\n  return ext(a, location);\n}\n\nexport {\n  run,\n}\n/* No side effect */\n");
    assert_eq!(marked, 0);
    assert_eq!(text, legacy_text(build, &[1, 3, 4, 5, 2, 6]));
}

#[test]
fn a_declaration_the_splice_moves_into_the_list_of_a_global_reference_shadows_it() {
    // The second counterexample: `run = a => { let g = p => { let location =
    // ext(p); ext(location, p) }; ext(<global location>); return g(a) }`.
    // The splice moves the declaration into the caller's list before the
    // reference is decided: qualified, as in the legacy order.
    use crate::lambda::LamLoc;
    let build = |a: &mut LamArena| {
        let (g, p, arg, local) = (Ident::new("g", 10, IdentFlags::NONE), Ident::new("p", 11, IdentFlags::NONE), Ident::new("a", 12, IdentFlags::NONE), Ident::new("location", 14, IdentFlags::NONE));
        let read = a.var(p);
        let value = ext_call(a, &[read]);
        let (first, second) = (a.var(local), a.var(p));
        let result = ext_call(a, &[first, second]);
        let body = a.let_(LetKind::Strict, local, value, result);
        let function = a.function_(1, &[p], body, Default::default(), LamLoc::NONE);
        let global = js_global(a, "location");
        let effect = ext_call(a, &[global]);
        let callee = a.var(g);
        let x = a.var(arg);
        let applied = call(a, callee, &[x]);
        let rest = a.seq_raw(effect, applied);
        let inner = a.let_(LetKind::Strict, g, function, rest);
        a.function_(1, &[arg], inner, Default::default(), LamLoc::NONE)
    };
    let (text, marked) = shadow_rule(build);
    assert_eq!(marked, 1);
    assert_eq!(text, "\n\n\nfunction run(a) {\n  ext(globalThis.location);\n  let location = ext(a);\n  return ext(location, a);\n}\n\nexport {\n  run,\n}\n/* No side effect */\n");
}

#[test]
fn a_declaration_after_the_reference_in_the_same_list_shadows_it() {
    // `run = () => { ext(<global location>); let location = ext(); return ext(location) }`.
    use crate::lambda::LamLoc;
    let build = |a: &mut LamArena| {
        let local = Ident::new("location", 14, IdentFlags::NONE);
        let global = js_global(a, "location");
        let effect = ext_call(a, &[global]);
        let value = ext_call(a, &[]);
        let read = a.var(local);
        let result = ext_call(a, &[read]);
        let declared = a.let_(LetKind::Strict, local, value, result);
        let body = a.seq_raw(effect, declared);
        a.function_(0, &[], body, Default::default(), LamLoc::NONE)
    };
    let (text, marked) = shadow_rule(build);
    assert_eq!(marked, 1);
    assert!(text.contains("  ext(globalThis.location);\n  let location = ext();\n"), "{text}");
}

#[test]
fn a_parameter_shadows_the_global_in_the_function_and_not_beside_it() {
    // `run = () => { ext(location => ext(location, <global location>)); return ext(<global location>) }`.
    use crate::lambda::LamLoc;
    let build = |a: &mut LamArena| {
        let p = Ident::new("location", 11, IdentFlags::NONE);
        let (read, global) = (a.var(p), js_global(a, "location"));
        let inner = ext_call(a, &[read, global]);
        let function = a.function_(1, &[p], inner, Default::default(), LamLoc::NONE);
        let effect = ext_call(a, &[function]);
        let global = js_global(a, "location");
        let result = ext_call(a, &[global]);
        let body = a.seq_raw(effect, result);
        a.function_(0, &[], body, Default::default(), LamLoc::NONE)
    };
    let (text, marked) = shadow_rule(build);
    assert_eq!(marked, 1);
    assert!(text.contains("ext(location, globalThis.location)"), "{text}");
    assert!(text.contains("  return ext(location);\n"), "{text}");
}

#[test]
fn a_loop_variable_shadows_the_global_in_the_loop() {
    // `run = () => { for location = 0 to ext(<global location>) { ext(<global location>) }; return ext(<global location>) }`.
    use crate::lambda::{DirectionFlag, LamLoc};
    let build = |a: &mut LamArena| {
        let index = Ident::new("location", 11, IdentFlags::NONE);
        let start = a.const_(C::Int { i: 0, comment: None });
        let bound = js_global(a, "location");
        let finish = ext_call(a, &[bound]);
        let inside = js_global(a, "location");
        let effect = ext_call(a, &[inside]);
        let looped = a.for_(index, start, finish, DirectionFlag::Upto, effect);
        let after = js_global(a, "location");
        let result = ext_call(a, &[after]);
        let body = a.seq_raw(looped, result);
        a.function_(0, &[], body, Default::default(), LamLoc::NONE)
    };
    let (text, marked) = shadow_rule(build);
    assert!(marked >= 1, "{text}");
    assert!(text.contains("    ext(globalThis.location);\n"), "{text}");
    assert!(text.contains("  return ext(location);\n"), "{text}");
}

#[test]
fn a_catch_variable_shadows_the_global_in_the_handler() {
    // `run = () => { try { ext(<global location>) } catch location { ext(location, <global location>) } }`.
    use crate::lambda::LamLoc;
    let build = |a: &mut LamArena| {
        let exception = Ident::new("location", 11, IdentFlags::NONE);
        let tried = js_global(a, "location");
        let body = ext_call(a, &[tried]);
        let (read, global) = (a.var(exception), js_global(a, "location"));
        let handler = ext_call(a, &[read, global]);
        let whole = a.try_(body, exception, handler);
        a.function_(0, &[], whole, Default::default(), LamLoc::NONE)
    };
    let (text, marked) = shadow_rule(build);
    assert_eq!(marked, 1);
    assert!(text.contains("ext(location);\n"), "{text}");
    assert!(text.contains(", globalThis.location)"), "{text}");
}

#[test]
fn a_declaration_in_one_case_of_a_switch_shadows_the_global_in_its_sibling_cases_and_not_in_the_discriminant() {
    // `run = x => switch ext(x, <global location>) { | 0 => { let location = ext(); ext(location, location) }
    // | 1 => ext(<global location>) | 2 => 2 | 3 => 3 }`.
    use crate::lambda::{LamLoc, SwitchDispatch, SwitchKey};
    let build = |a: &mut LamArena| {
        let (x, local) = (Ident::new("x", 10, IdentFlags::NONE), Ident::new("location", 14, IdentFlags::NONE));
        let (read, global) = (a.var(x), js_global(a, "location"));
        let scrutinee = ext_call(a, &[read, global]);
        let value = ext_call(a, &[]);
        let (first, second) = (a.var(local), a.var(local));
        let used = ext_call(a, &[first, second]);
        let zero = a.let_(LetKind::Strict, local, value, used);
        let sibling = js_global(a, "location");
        let one = ext_call(a, &[sibling]);
        let two = a.const_(C::Int { i: 2, comment: None });
        let three = a.const_(C::Int { i: 3, comment: None });
        let actions = a.add_list(&[zero, one, two, three]);
        let info = a.add_switch(true, (0..4).map(SwitchKey::Int), false, std::iter::empty(), false, SwitchDispatch::Direct);
        let body = a.switch_raw(scrutinee, actions, info);
        a.function_(1, &[x], body, Default::default(), LamLoc::NONE)
    };
    let (text, marked) = shadow_rule(build);
    assert_eq!(marked, 1, "{text}");
    assert!(text.contains("switch (ext(x, location)) {"), "{text}");
    assert!(text.contains("return ext(globalThis.location);"), "{text}");
}

#[test]
fn an_imported_module_shadows_the_global_of_its_name_everywhere() {
    // `run = () => ext(Other.run, <global Other>)`.
    use crate::cmi::persistent_env::CmjExportArity;
    use crate::js_ir::ModulePathResolver;
    use crate::lambda::{FieldDbgInfo, LamLoc, lam_arity::Arity, lam_primitive::Primitive};
    let resolver = ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
    resolver.set_bir_test_export("Other", "run", CmjExportArity::Single(Arity::info(vec![1], false)), None);
    let build = |a: &mut LamArena| {
        let module = a.global_module(Ident::create_persistent("Other"));
        let field = a.prim_raw(Primitive::Pfield(0, FieldDbgInfo::Module { name: crate::name::Name::new("run") }), &[module], LamLoc::NONE);
        let global = js_global(a, "Other");
        let body = ext_call(a, &[field, global]);
        a.function_(0, &[], body, Default::default(), LamLoc::NONE)
    };
    let (text, marked) = new_text(build, Some(&resolver), &[2, 6]);
    assert_eq!(marked, 1);
    assert!(text.contains("return ext(Other.run, globalThis.Other);"), "{text}");
}

#[test]
fn a_module_whose_only_reference_the_flatten_rules_drop_does_not_shadow_the_global_of_its_name() {
    // THREE_TREES.md 11.4, "T5 design" (a): `run = c => { ignore(c ?
    // Other.run : ext()); return ext(<global Other>) }`. F3 drops the pure
    // branch `Other.run`, the one reference to the module, so the global
    // is not shadowed. The decision reads the counts after the seal; before
    // "T4g: the splice" it read them before and qualified the global.
    use crate::cmi::persistent_env::CmjExportArity;
    use crate::js_ir::ModulePathResolver;
    use crate::lambda::{FieldDbgInfo, LamLoc, lam_arity::Arity, lam_primitive::Primitive};
    let resolver = ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
    resolver.set_bir_test_export("Other", "run", CmjExportArity::Single(Arity::info(vec![1], false)), None);
    let build = |a: &mut LamArena| {
        let c = Ident::new("c", 12, IdentFlags::NONE);
        let module = a.global_module(Ident::create_persistent("Other"));
        let field = a.prim_raw(Primitive::Pfield(0, FieldDbgInfo::Module { name: crate::name::Name::new("run") }), &[module], LamLoc::NONE);
        let test = a.var(c);
        let other = ext_call(a, &[]);
        let chosen = a.if_(test, field, other);
        let ignored = a.prim_raw(Primitive::Pignore, &[chosen], LamLoc::NONE);
        let global = js_global(a, "Other");
        let result = ext_call(a, &[global]);
        let body = a.seq_raw(ignored, result);
        a.function_(1, &[c], body, Default::default(), LamLoc::NONE)
    };
    let (new, marked) = new_text(build, Some(&resolver), &[2, 6]);
    assert_eq!(marked, 0);
    assert_eq!(new, legacy_text(build, &[1, 3, 4, 5, 2, 6]));
    assert_eq!(new, "\n\n\nfunction run(c) {\n  if (!c) {\n    ext();\n  }\n  return ext(Other);\n}\n\nexport {\n  run,\n}\n/* No side effect */\n");
}

/// THREE_TREES 11.4, "T5 part B as redesigned": the naming log of the unit
/// `root` against the pass. Lowers the Lambda as a unit (`inline` as
/// `compare_oracle` takes it), replays the log (`names::replay`, at
/// `State::finish`), and compares with `emit::naming::compare_with_pass` on
/// the lowering's own exported program. Returns the comparison and what the
/// replay did. Panics when the lowering or the pass does not support the
/// unit.
fn names_of(arena: LamArena, root: Lam, resolver: Option<&crate::js_ir::ModulePathResolver>, inline: bool, jsx_preserve: bool) -> (crate::emit::NameStats, names::Replayed) {
    compared_names(arena, root, resolver, inline, jsx_preserve, None).expect("the pass supports the unit")
}

/// `names_of`, or `None` when the pass does not support the unit. Every
/// module the unit reads gets a path, as in a build: the default resolver
/// of a test resolves no module of its own, and the pass names a module
/// that is not imported where it is used, which a built unit does not
/// have. With `locations` the source maps of the unit are compared too.
fn compared_names(
    arena: LamArena,
    root: Lam,
    resolver: Option<&crate::js_ir::ModulePathResolver>,
    inline: bool,
    jsx_preserve: bool,
    locations: Option<&crate::lambda::LamLocTable>,
) -> Option<(crate::emit::NameStats, names::Replayed)> {
    let mut resolver = resolver.cloned().unwrap_or_else(|| {
        crate::js_ir::ModulePathResolver::from_compile_options(None, None, None, None, None, None, false)
    });
    let globals = bridge::import_for_lowering(&arena, root).expect("lowering input").into_imported().globals;
    for id in globals {
        let module = crate::js_ir::ModuleId { id, kind: crate::js_ir::op::Kind::Ml, dynamic_import: false };
        if resolver.resolve_module_path(&module).is_none() {
            resolver.set_module_path_override(id.name(), format!("./{}.js", id.name()));
        }
    }
    let resolver = &resolver;
    let mut table = locations.cloned();
    let mut lowered = lower_for_names(&arena, root, resolver, inline, jsx_preserve, table.as_mut());
    // The variables' names are in the arena's column (`State::replay_names`).
    lowered.printed.names = lowered.program.arena.vars.printed.clone();
    let bir = &lowered.program.arena;
    let idents: Vec<Ident> = (0..bir.vars.len())
        .map(|var| lowered.program.idents[bir.vars.j_origin[var].index()])
        .collect();
    let modules: Vec<Ident> = bir.pools.j_modules.iter().map(|module| module.id).collect();
    let free = names::free_lists(&crate::bir::j::rows::Rows::default(), bir, &lowered.program.idents);
    let bridge_j::Exported { program: exported, qualified } = bridge_j::export_lowered(&lowered.program).expect("lowered program exports");
    let mut program = LambdaCompiler::bir_unit_program(
        exported.program.arena,
        exported.program.block,
        lowered.exported_idents(),
    );
    program.modules = lowered.modules.iter().map(|import| bir.pools.j_modules[import.index()].clone()).collect();
    // The pass runs on qualified references, as in check mode.
    bridge_j::qualify(&mut program, &qualified);
    // The same unit on the builder over oxc nodes.
    let mut shadowed = program.clone();
    shadowed.side_effect = crate::bir::shadow_oxc::side_effect(&arena, root, Some(resolver), &shadowed.modules);
    let options = Options { locations: table.as_mut(), resolver: Some(resolver), cross_module_inline: inline, jsx_preserve, ..Options::default() };
    let outcome = crate::bir::shadow_oxc::run(&arena, root, options).expect("a test asks");
    crate::bir::shadow_oxc::compare("_none_", &outcome, &shadowed, resolver, jsx_preserve, table.map(std::sync::Arc::new)).unwrap();
    let stats = match crate::emit::compare_with_pass(&lowered.printed, &idents, &modules, &free, &program, resolver, jsx_preserve) {
        Ok(stats) => stats,
        Err(reason) => {
            println!("{reason:?}\n{}", crate::js_ir::print_deps_program_with_directives_and_options(&program, None, &[], false, false, false));
            return None;
        }
    };
    // Shown when an assertion of the caller fails: the text the pass names
    // and the replay's names by variable and by import.
    println!("{}", crate::js_ir::print_deps_program_with_directives_and_options(&program, None, &[], false, false, false));
    for (var, name) in lowered.printed.names.iter().enumerate() {
        println!("replay: {:?} -> {name:?}", idents[var]);
    }
    for (import, name) in lowered.printed.modules.iter().enumerate() {
        println!("replay: {:?} -> {name:?}", modules[import]);
    }
    let mut start = 0;
    for &end in &free.ends {
        println!("replay free: {:?}", &free.idents[start..end as usize]);
        start = end as usize;
    }
    if let Ok((pass_free, pass_names)) = crate::emit::pass_tables(&program, resolver, jsx_preserve) {
        for list in pass_free {
            println!("pass free: {list:?}");
        }
        for (ident, name) in pass_names {
            println!("pass: {ident:?} -> {name:?}");
        }
    }
    Some((stats, lowered.switch_stats.replayed))
}

/// The export block `{ id }` that ends a unit.
fn export_of(a: &mut LamArena, id: Ident) -> Lam {
    use crate::lambda::lam_primitive::{Mutable, Primitive};
    use crate::lambda::{LamLoc, TagInfo};
    let reference = a.var(id);
    a.prim_raw(Primitive::Pmakeblock(TagInfo::ModuleExport(vec![id]), Mutable::Immutable), &[reference], LamLoc::NONE)
}

/// [`unit_of`] of a function that has `root` in `context`, by the numbers of
/// [`compare_oracle`]: as an argument, for its effect, as the value of a
/// declaration or of an assignment.
fn unit_in(mut a: LamArena, root: Lam, context: u8) -> (LamArena, Lam) {
    let next = a.ident_stamp_bound() + 10;
    let (hold, held) = (Ident::new("hold", next, IdentFlags::NONE), Ident::new("held", next + 1, IdentFlags::NONE));
    let body = match context {
        0 => {
            let callee = a.var(hold);
            call(&mut a, callee, &[root])
        }
        1 => {
            let unit = a.unit();
            a.seq_raw(root, unit)
        }
        2 => {
            let (callee, first, second) = (a.var(hold), a.var(held), a.var(held));
            let read = call(&mut a, callee, &[first, second]);
            a.let_(LetKind::Strict, held, root, read)
        }
        3 => {
            let (initial, read) = (a.const_(C::JsNull), a.var(held));
            let assignment = a.assign(held, root);
            let rest = a.seq_raw(assignment, read);
            a.let_(LetKind::Variable, held, initial, rest)
        }
        _ => unreachable!("a context of its own"),
    };
    unit_of(a, body)
}

/// `root` as a unit: a rule test's root reads variables it does not bind,
/// which no unit does (the pass names such a variable where it is used;
/// the replay names binders only, `names::replay`). The root becomes the
/// body of `let unit = (free...) => root`, its free variables with a stamp
/// (in `Ident`'s order) the parameters; a root without one is a unit as it
/// is. Stamp zero (JavaScript globals, modules) stays free. The function is
/// exported, or it would be dead.
fn unit_of(mut arena: LamArena, root: Lam) -> (LamArena, Lam) {
    let mut free: Vec<Ident> = crate::lambda::lam_analysis::free_variables(&arena, root)
        .into_iter()
        .filter(|ident| ident.stamp() != 0)
        .collect();
    if free.is_empty() {
        return (arena, root);
    }
    free.sort();
    let unit = Ident::new("unit", arena.ident_stamp_bound() + 2, IdentFlags::NONE);
    let function = arena.function_(free.len() as i32, &free, root, Default::default(), crate::lambda::LamLoc::NONE);
    let end = export_of(&mut arena, unit);
    let closed = arena.let_(LetKind::Strict, unit, function, end);
    (arena, closed)
}

/// `root` lowered as a unit (`lower_with`), as `names_of` and
/// `adopted_nodes_of` read it.
fn lower_for_names(
    arena: &LamArena,
    root: Lam,
    resolver: &crate::js_ir::ModulePathResolver,
    inline: bool,
    jsx_preserve: bool,
    locations: Option<&mut crate::lambda::LamLocTable>,
) -> Lowered {
    let input = bridge::import_for_lowering(arena, root).expect("lowering input");
    lower_with(
        input,
        Options {
            locations,
            resolver: Some(resolver),
            cross_module_inline: inline,
            jsx_preserve,
            ..Options::default()
        },
    )
    .expect("the lowering supports the unit")
}

/// `Log::adopted_nodes` of `root` lowered as a unit: whether an input
/// reaches a site of G10 (`names::adopt`).
fn adopted_nodes_of(arena: LamArena, root: Lam, resolver: Option<&crate::js_ir::ModulePathResolver>) -> usize {
    let default = crate::js_ir::ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
    let lowered = lower_for_names(&arena, root, resolver.unwrap_or(&default), false, false, None);
    lowered.program.arena.js_scope.as_ref().expect("lowering scope").names.adopted_nodes
}

/// The log and the pass agree on `root`: every name, every cached bound,
/// every free list; no reference the replay left unnamed.
fn names_agree(arena: LamArena, root: Lam, resolver: Option<&crate::js_ir::ModulePathResolver>, inline: bool) -> crate::emit::NameStats {
    names_agree_printing(arena, root, resolver, inline, false)
}

/// `names_agree` for a unit that prints JSX through the runtime
/// (`jsx_preserve` false) or preserves it.
fn names_agree_printing(arena: LamArena, root: Lam, resolver: Option<&crate::js_ir::ModulePathResolver>, inline: bool, jsx_preserve: bool) -> crate::emit::NameStats {
    let (stats, replayed) = names_of(arena, root, resolver, inline, jsx_preserve);
    assert_eq!((stats.name_differences, stats.finish_differences, stats.free_differences), (0, 0, 0), "{stats:?}");
    assert_eq!(replayed.unnamed_references, 0, "{replayed:?}");
    assert_eq!(stats.names_replayed, stats.names_pass, "{stats:?}");
    stats
}

#[test]
fn the_naming_log_agrees_on_a_function_whose_unit_parameter_is_dropped() {
    // Gap 2: `let f = (unit) => { mutable = null }` with `one_unit_arg`: the
    // literal gets a header without the parameter after its body was
    // lowered (`finish_expression`). `f` and nothing else is named.
    use crate::lambda::LamLoc;
    let mut a = LamArena::new();
    let (f, unit, mutable) = (Ident::new("f", 1, IdentFlags::NONE), Ident::new("unit", 2, IdentFlags::NONE), Ident::new("mutable", 3, IdentFlags::NONE));
    let null = a.const_(C::JsNull);
    let assignment = a.assign(mutable, null);
    let attr = crate::lambda::FunctionAttribute { one_unit_arg: true, ..Default::default() };
    let function = a.function_(1, &[unit], assignment, attr, LamLoc::NONE);
    let end = export_of(&mut a, f);
    let body = a.let_(LetKind::Strict, f, function, end);
    let initial = a.const_(C::JsNull);
    let root = a.let_(LetKind::Variable, mutable, initial, body);
    let stats = names_agree(a, root, None, false);
    assert_eq!(stats.names_pass, 2);
}

#[test]
fn the_naming_log_agrees_on_the_aliases_of_a_tail_call_loop() {
    // Gap 2: `let rec loop = (i, acc) => { later(() => i + acc); loop(i + 1, acc) }`.
    // The closure captures the parameters, so the tail-call rewrite gives
    // the header copies of them and declares the originals inside the loop
    // (`loop_function_body`), after the body was lowered.
    use crate::lambda::lam_primitive::Primitive as P;
    use crate::lambda::LamLoc;
    let mut a = LamArena::new();
    let ident = |name: &str, stamp: i32| Ident::new(name, stamp, IdentFlags::NONE);
    let (f, i, acc, later) = (ident("loop", 1), ident("i", 2), ident("acc", 3), ident("later", 4));
    let (left, right) = (a.var(i), a.var(acc));
    let captured = a.prim_raw(P::Paddint, &[left, right], LamLoc::NONE);
    let closure = a.function_(0, &[], captured, Default::default(), LamLoc::NONE);
    let callee = a.var(later);
    let effect = call(&mut a, callee, &[closure]);
    let (left, one) = (a.var(i), a.const_(C::Int { i: 1, comment: None }));
    let next = a.prim_raw(P::Paddint, &[left, one], LamLoc::NONE);
    let (callee, same) = (a.var(f), a.var(acc));
    let again = call(&mut a, callee, &[next, same]);
    let body = a.seq_raw(effect, again);
    let function = a.function_(2, &[i, acc], body, Default::default(), LamLoc::NONE);
    let end = export_of(&mut a, f);
    let root = a.letrec(&[(f, function)], end);
    names_agree(a, root, None, false);
}

#[test]
fn the_naming_log_agrees_on_a_body_imported_from_another_module() {
    // (c): `Other.run(null)` with `run = arg => (first, second) => arg`
    // inlined: the function inside the imported body is lowered here, after
    // a closure of the unit, with variables and a header made during the
    // import (`inline_external_function`, `swap_fragment_tables`).
    use crate::cmi::persistent_env::CmjExportArity;
    use crate::js_ir::ModulePathResolver;
    use crate::lambda::{ApInfo, FieldDbgInfo, LamLoc, Lambda, lam_arity::Arity, lam_primitive::Primitive};
    let resolver = ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
    let param = Ident::new("arg", 100, IdentFlags::NONE);
    let first = Ident::new("first", 101, IdentFlags::NONE);
    let second = Ident::new("second", 102, IdentFlags::NONE);
    let inner = Lambda::function_(2, vec![first, second], Lambda::var(param), Default::default(), LamLoc::NONE);
    resolver.set_bir_test_export("Other", "run", CmjExportArity::Single(Arity::info(vec![1], false)),
        Some(Lambda::function_(1, vec![param], inner, Default::default(), LamLoc::NONE)));
    let mut a = LamArena::new();
    let global = a.global_module(Ident::create_persistent("Other"));
    let callee = a.prim_raw(Primitive::Pfield(0, FieldDbgInfo::Module { name: crate::name::Name::new("run") }), &[global], LamLoc::NONE);
    let arg = a.const_(C::JsNull);
    let call = a.apply_raw(callee, &[arg], ApInfo { loc: LamLoc::NONE });
    let mutable = Ident::new("mutable", 10, IdentFlags::NONE);
    let assignment = a.assign(mutable, arg);
    let unit = Ident::new("unit", 11, IdentFlags::NONE);
    let attr = crate::lambda::FunctionAttribute { one_unit_arg: true, ..Default::default() };
    let closure = a.function_(1, &[unit], assignment, attr, LamLoc::NONE);
    let root = a.seq_raw(closure, call);
    names_agree(a, root, Some(&resolver), true);
}

#[test]
fn the_naming_log_agrees_on_a_partial_application_whose_argument_reads_a_local() {
    // `let f = param => Other.run(param)` with `run` of arity 2 is written as
    // it is: the arity only says whether the call is full.
    use crate::cmi::persistent_env::CmjExportArity;
    use crate::js_ir::ModulePathResolver;
    use crate::lambda::{ApInfo, FieldDbgInfo, LamLoc, lam_arity::Arity, lam_primitive::Primitive};
    let resolver = ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
    resolver.set_bir_test_export("Other", "run", CmjExportArity::Single(Arity::info(vec![2], false)), None);
    let mut a = LamArena::new();
    let (f, param) = (Ident::new("f", 1, IdentFlags::NONE), Ident::new("param", 2, IdentFlags::NONE));
    let global = a.global_module(Ident::create_persistent("Other"));
    let callee = a.prim_raw(Primitive::Pfield(0, FieldDbgInfo::Module { name: crate::name::Name::new("run") }), &[global], LamLoc::NONE);
    let arg = a.var(param);
    let applied = a.apply_raw(callee, &[arg], ApInfo { loc: LamLoc::NONE });
    let function = a.function_(1, &[param], applied, Default::default(), LamLoc::NONE);
    let end = export_of(&mut a, f);
    let root = a.let_(LetKind::Strict, f, function, end);
    names_agree(a, root, Some(&resolver), false);
}

#[test]
fn the_naming_log_agrees_on_a_dispatch_function_whose_scrutinee_reads_a_local() {
    // G10: `let g = value => f(value)` with `f` an external whose argument
    // is a polymorphic variant mapped to strings: the argument becomes the
    // scrutinee of `(() => { switch (value) { ... } })()`
    // (`external_dispatch`), lowered before that function existed.
    use crate::lambda::lam_primitive::{Attr, DeclKind, ExternalDecl, JsCall, LabelNoname, Param, Primitive as P};
    use crate::lambda::LamLoc;
    let mut a = LamArena::new();
    let (g, value) = (Ident::new("g", 1, IdentFlags::NONE), Ident::new("value", 2, IdentFlags::NONE));
    let arg = a.var(value);
    let call = JsCall {
        prim_name: "f".into(),
        arg_types: vec![Param { arg_label: LabelNoname::ArgEmpty, arg_type: Attr::PolyVarString { descr: vec![("tag".into(), "mapped".into())] } }],
        ffi: ExternalDecl { kind: DeclKind::DeclVal { name: "f".into() }, module_: None, scopes: vec![], variadic: false, effective_arity: 1 },
    };
    let applied = a.prim_raw(P::PjsCall(Box::new(call)), &[arg], LamLoc::NONE);
    let function = a.function_(1, &[value], applied, Default::default(), LamLoc::NONE);
    let end = export_of(&mut a, g);
    let root = a.let_(LetKind::Strict, g, function, end);
    names_agree(a, root, None, false);
}

#[test]
fn a_dispatch_function_whose_scrutinee_reads_a_local_reaches_the_adoption() {
    // The input of `the_naming_log_agrees_on_a_dispatch_function_whose_scrutinee_reads_a_local`:
    // the dispatch function is built, so `names::adopt` reads its scrutinee.
    use crate::lambda::lam_primitive::{Attr, DeclKind, ExternalDecl, JsCall, LabelNoname, Param, Primitive as P};
    use crate::lambda::LamLoc;
    let mut a = LamArena::new();
    let (g, value) = (Ident::new("g", 1, IdentFlags::NONE), Ident::new("value", 2, IdentFlags::NONE));
    let arg = a.var(value);
    let call = JsCall {
        prim_name: "f".into(),
        arg_types: vec![Param { arg_label: LabelNoname::ArgEmpty, arg_type: Attr::PolyVarString { descr: vec![("tag".into(), "mapped".into())] } }],
        ffi: ExternalDecl { kind: DeclKind::DeclVal { name: "f".into() }, module_: None, scopes: vec![], variadic: false, effective_arity: 1 },
    };
    let applied = a.prim_raw(P::PjsCall(Box::new(call)), &[arg], LamLoc::NONE);
    let function = a.function_(1, &[value], applied, Default::default(), LamLoc::NONE);
    let end = export_of(&mut a, g);
    let root = a.let_(LetKind::Strict, g, function, end);
    assert!(adopted_nodes_of(a, root, None) > 0);
}

#[test]
fn the_naming_log_agrees_on_a_function_the_printer_eta_reduces() {
    // `let f = x => Other.g(x)` with `g` of arity 1 prints as
    // `let f = Other.g`: neither side names `x`, which still has a reference.
    // With another arity the function stays, and `x` has a name. Of a function
    // that returns one, the first number counts.
    // Reduced from `inventory_tests::pintmax`
    // (`let unit = (arg0, arg1) => Primitive_int.max(arg0, arg1)`).
    use crate::lambda::{FieldDbgInfo, LamLoc, lam_arity::Arity, lam_primitive::Primitive};
    for (arity, names) in [(vec![1], 2), (vec![2], 3), (vec![1, 2], 2), (vec![2, 1], 3)] {
        let mut a = LamArena::new();
        let (f, x) = (Ident::new("f", 1, IdentFlags::NONE), Ident::new("x", 2, IdentFlags::NONE));
        let resolver = crate::js_ir::ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
        let arity = crate::cmi::persistent_env::CmjExportArity::Single(Arity::info(arity, false));
        resolver.set_bir_test_export("Other", "g", arity, None);
        let other = a.global_module(Ident::create_persistent("Other"));
        let field = Primitive::Pfield(0, FieldDbgInfo::Module { name: crate::name::Name::new("g") });
        let callee = a.prim_raw(field, &[other], LamLoc::NONE);
        let arg = a.var(x);
        let applied = call(&mut a, callee, &[arg]);
        let function = a.function_(1, &[x], applied, Default::default(), LamLoc::NONE);
        let end = export_of(&mut a, f);
        let root = a.let_(LetKind::Strict, f, function, end);
        let stats = names_agree(a, root, Some(&resolver), false);
        assert_eq!(stats.names_pass, names);
    }
}

#[test]
fn the_naming_log_agrees_on_a_function_whose_module_reference_folds_away() {
    // `let f = (left, right) => Primitive_int.compare(left, right) == 0`
    // prints `left === right`: the comparison builds a reference to
    // `Primitive_int`, which the constructor of `===` releases before `f`
    // closes. The reference has a site, the release clears it, and the
    // close of `f` skips it: the free list is empty, as the pass's is.
    // Reduced from `prim_cmp::tests::integer_comparison_strips_runtime_compare_before_zero`.
    use crate::lambda::lam_compat::Comparison;
    use crate::lambda::lam_primitive::Primitive as P;
    use crate::lambda::LamLoc;
    let mut a = LamArena::new();
    let (f, left, right) = (Ident::new("f", 1, IdentFlags::NONE), Ident::new("left", 2, IdentFlags::NONE), Ident::new("right", 3, IdentFlags::NONE));
    let (l, r) = (a.var(left), a.var(right));
    let order = a.prim_raw(P::Pintorder, &[l, r], LamLoc::NONE);
    let zero = a.const_(C::Int { i: 0, comment: None });
    let equal = a.prim_raw(P::Pintcomp(Comparison::Eq), &[order, zero], LamLoc::NONE);
    let function = a.function_(2, &[left, right], equal, Default::default(), LamLoc::NONE);
    let end = export_of(&mut a, f);
    let root = a.let_(LetKind::Strict, f, function, end);
    names_agree(a, root, None, false);
}

#[test]
fn the_naming_log_agrees_on_a_function_whose_option_wrapper_folds_away() {
    // `let f = value => isNotNone(Some(Primitive_module.init(value)))`:
    // `Some` builds `Primitive_option.some(...)`, and the test for `None`
    // releases that call with its module reference before `f` closes
    // (`prim.rs`, `PisNotNone`). The free list of `f` holds
    // `Primitive_module` only. Reduced from
    // `prim::tests::option_arms_match_legacy` (`PisNotNone`, shape 8).
    use crate::lambda::lam_primitive::Primitive as P;
    use crate::lambda::LamLoc;
    let mut a = LamArena::new();
    let (f, value) = (Ident::new("f", 1, IdentFlags::NONE), Ident::new("value", 2, IdentFlags::NONE));
    let read = a.var(value);
    let module = a.prim_raw(P::PinitMod, &[read], LamLoc::NONE);
    let some = a.prim_raw(P::Psome, &[module], LamLoc::NONE);
    let test = a.prim_raw(P::PisNotNone, &[some], LamLoc::NONE);
    let function = a.function_(1, &[value], test, Default::default(), LamLoc::NONE);
    let end = export_of(&mut a, f);
    let root = a.let_(LetKind::Strict, f, function, end);
    names_agree(a, root, None, false);
}

#[test]
fn the_naming_log_agrees_on_the_order_of_a_free_list_with_a_javascript_name() {
    // `let f = value => new F(Primitive_module.init(value))` with `F` an
    // external: the free list of `f` is `[F, Primitive_module]` in
    // `Ident`'s order (both stamp zero, then the name). The variable the
    // lowering makes for `F` has an order of its own, which is not its
    // stamp, so the list is sorted by the identifiers, as the pass sorts
    // it. Reduced from
    // `a_result_the_lowering_assigns_is_not_held_before_a_statement_argument_of_an_external`
    // (`DeclNew`).
    use crate::lambda::lam_primitive::{DeclKind, ExternalDecl, JsCall, Param, Primitive as P};
    use crate::lambda::LamLoc;
    let mut a = LamArena::new();
    let (f, value) = (Ident::new("f", 1, IdentFlags::NONE), Ident::new("value", 2, IdentFlags::NONE));
    let read = a.var(value);
    let module = a.prim_raw(P::PinitMod, &[read], LamLoc::NONE);
    let call = JsCall {
        prim_name: "F".into(),
        arg_types: vec![Param::dummy()],
        ffi: ExternalDecl { kind: DeclKind::DeclNew { name: "F".into() }, module_: None, scopes: vec![], variadic: false, effective_arity: 1 },
    };
    let made = a.prim_raw(P::PjsCall(Box::new(call)), &[module], LamLoc::NONE);
    let function = a.function_(1, &[value], made, Default::default(), LamLoc::NONE);
    let end = export_of(&mut a, f);
    let root = a.let_(LetKind::Strict, f, function, end);
    names_agree(a, root, None, false);
}

#[test]
fn the_naming_log_agrees_on_a_function_made_a_method_after_its_close() {
    // `let m = function (o, x) { return o + x }` as a method (`@this`):
    // the lowering closes the function and then makes it a method
    // (`prim.rs`, `PjsFnMethod`), which prints `let o = this;` when the
    // body reads `o`. Whether the body reads the first parameter is so
    // recorded for every function (`ScopeRow::FIRST_READ`); a method that
    // does not read it names no `this`. Reduced from
    // tests/tests/src/test_bs_this.res (`name_differences: 6`,
    // `unnamed_references: 6`).
    use crate::lambda::lam_primitive::Primitive as P;
    use crate::lambda::LamLoc;
    for reads_this in [true, false] {
        let mut a = LamArena::new();
        let ident = |name: &str, stamp: i32| Ident::new(name, stamp, IdentFlags::NONE);
        let (m, o, x) = (ident("m", 1), ident("o", 2), ident("x", 3));
        let (left, right) = (a.var(if reads_this { o } else { x }), a.var(x));
        let sum = a.prim_raw(P::Paddint, &[left, right], LamLoc::NONE);
        let function = a.function_(2, &[o, x], sum, Default::default(), LamLoc::NONE);
        let method = a.prim_raw(P::PjsFnMethod, &[function], LamLoc::NONE);
        let end = export_of(&mut a, m);
        let root = a.let_(LetKind::Strict, m, method, end);
        let stats = names_agree(a, root, None, false);
        assert_eq!(stats.names_pass, if reads_this { 3 } else { 2 });
    }
}

#[test]
fn the_naming_log_agrees_on_a_method_with_the_shape_the_printer_eta_reduces() {
    // `let m = function (o, x) { return g(o, x) }` as a method: at its
    // close the function has the eta shape and is no method yet. The
    // printer does not eta-reduce a method (`walk::eta_target`), so the
    // replay reads the header's method flag when it reaches the literal
    // and names the parameters.
    use crate::lambda::lam_primitive::Primitive as P;
    use crate::lambda::LamLoc;
    let mut a = LamArena::new();
    let ident = |name: &str, stamp: i32| Ident::new(name, stamp, IdentFlags::NONE);
    let (m, o, x) = (ident("m", 1), ident("o", 2), ident("x", 3));
    let callee = js_global(&mut a, "g");
    let (first, second) = (a.var(o), a.var(x));
    let applied = call(&mut a, callee, &[first, second]);
    let function = a.function_(2, &[o, x], applied, Default::default(), LamLoc::NONE);
    let method = a.prim_raw(P::PjsFnMethod, &[function], LamLoc::NONE);
    let end = export_of(&mut a, m);
    let root = a.let_(LetKind::Strict, m, method, end);
    let stats = names_agree(a, root, None, false);
    assert_eq!(stats.names_pass, 3);
}

#[test]
fn the_naming_log_agrees_on_a_function_that_reads_one_module_through_two_imports() {
    // `let f = value => ext(Primitive_module.run, Primitive_module.init(value))`:
    // the unit reads the module `Primitive_module` (an import of kind
    // `Ml`) and the lowering reads the runtime module of that name (an
    // import of its own, kind `Runtime`). Both have one identifier; the
    // pass keeps a set of identifiers, so the free list of `f` has one
    // entry for it. Reduced from tests/tests/src/exception_raise_test.res
    // (`[Primitive_exceptions, Primitive_exceptions]`, `free_differences: 2`).
    use crate::cmi::persistent_env::CmjExportArity;
    use crate::js_ir::ModulePathResolver;
    use crate::lambda::{FieldDbgInfo, LamLoc, lam_arity::Arity, lam_primitive::Primitive as P};
    let resolver = ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
    resolver.set_bir_test_export("Primitive_module", "run", CmjExportArity::Single(Arity::info(vec![1], false)), None);
    let mut a = LamArena::new();
    let (f, value) = (Ident::new("f", 1, IdentFlags::NONE), Ident::new("value", 2, IdentFlags::NONE));
    let module = a.global_module(Ident::create_persistent("Primitive_module"));
    let field = a.prim_raw(P::Pfield(0, FieldDbgInfo::Module { name: crate::name::Name::new("run") }), &[module], LamLoc::NONE);
    let read = a.var(value);
    let made = a.prim_raw(P::PinitMod, &[read], LamLoc::NONE);
    let applied = ext_call(&mut a, &[field, made]);
    let function = a.function_(1, &[value], applied, Default::default(), LamLoc::NONE);
    let end = export_of(&mut a, f);
    let root = a.let_(LetKind::Strict, f, function, end);
    names_agree(a, root, Some(&resolver), false);
}

#[test]
fn the_naming_log_agrees_on_a_function_that_reads_a_module_and_the_global_of_its_name() {
    // `let run = () => ext(Other.run, <global Other>)`: the module and the
    // global have one identifier, so the free list of `run` has one entry
    // for both. Reduced from tests/tests/src/external_shadow_test.res
    // (`[Test_utils, Test_utils]`, `free_differences: 4`).
    use crate::cmi::persistent_env::CmjExportArity;
    use crate::js_ir::ModulePathResolver;
    use crate::lambda::{FieldDbgInfo, LamLoc, lam_arity::Arity, lam_primitive::Primitive as P};
    let resolver = ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
    resolver.set_bir_test_export("Other", "run", CmjExportArity::Single(Arity::info(vec![1], false)), None);
    let mut a = LamArena::new();
    let run = Ident::new("run", 1, IdentFlags::NONE);
    let module = a.global_module(Ident::create_persistent("Other"));
    let field = a.prim_raw(P::Pfield(0, FieldDbgInfo::Module { name: crate::name::Name::new("run") }), &[module], LamLoc::NONE);
    let global = js_global(&mut a, "Other");
    let body = ext_call(&mut a, &[field, global]);
    let function = a.function_(0, &[], body, Default::default(), LamLoc::NONE);
    let end = export_of(&mut a, run);
    let root = a.let_(LetKind::Strict, run, function, end);
    names_agree(a, root, Some(&resolver), false);
}

#[test]
fn the_naming_log_agrees_on_a_preserved_element_whose_runtime_callee_is_not_printed() {
    // `let f = label => <div title={label} />` in a unit that preserves
    // JSX: the lowering builds `JsxRuntime.jsx("div", {title: label})`, and
    // the printer writes the element and no callee, so `JsxRuntime` is not
    // free in `f` (naming.rs `children`, `ExprKind::Jsx`: the callee is
    // visited for the runtime form only). Printed through the runtime, it
    // is. The fragment `<></>` prints neither its callee nor its tag.
    // Reduced from tests/tests/src/jsx_preserve_test.res
    // (`free_differences: 3`).
    use crate::lambda::lam_primitive::{DeclKind, ExternalDecl, ExternalModuleName, JsxElement, ModuleBindName, ModuleSource, Primitive as P};
    use crate::lambda::LamLoc;
    let runtime = || ModuleSource::ModuleNamed(ExternalModuleName { bundle: "react/jsx-runtime".into(), module_bind_name: ModuleBindName::PhintNothing, import_attributes: None });
    for fragment in [false, true] {
        for jsx_preserve in [false, true] {
            let mut a = LamArena::new();
            let (f, label) = (Ident::new("f", 1, IdentFlags::NONE), Ident::new("label", 2, IdentFlags::NONE));
            let tag = if fragment {
                let decl = ExternalDecl { kind: DeclKind::DeclVal { name: "Fragment".into() }, module_: Some(runtime()), scopes: vec![], variadic: false, effective_arity: 0 };
                let call = crate::lambda::lam_primitive::JsCall { prim_name: "Fragment".into(), arg_types: vec![], ffi: decl };
                a.prim_raw(P::PjsCall(Box::new(call)), &[], LamLoc::NONE)
            } else {
                a.const_(C::String("div".into()))
            };
            let jsx = JsxElement {
                jsx_name: "jsx".into(),
                jsx_ffi: ExternalDecl { kind: DeclKind::DeclVal { name: "jsx".into() }, module_: Some(runtime()), scopes: vec![], variadic: false, effective_arity: 2 },
                jsx_multi: false,
                jsx_fragment: fragment,
                jsx_spread: false,
                jsx_props: if fragment { vec![] } else { vec![("title".into(), false)] },
                jsx_children: None,
                jsx_key: false,
            };
            let mut args = vec![tag];
            if !fragment {
                args.push(a.var(label));
            }
            let element = a.prim_raw(P::Pjsx(Box::new(jsx)), &args, LamLoc::NONE);
            let function = a.function_(1, &[label], element, Default::default(), LamLoc::NONE);
            let end = export_of(&mut a, f);
            let root = a.let_(LetKind::Strict, f, function, end);
            names_agree_printing(a, root, None, false, jsx_preserve);
        }
    }
}

#[test]
fn the_naming_log_agrees_on_the_import_of_a_dropped_external_value() {
    // `let \"Ext" = () => { ignore(ev); 1 }` with `ev` from the module `ext`:
    // no reference to the module is left, but its import takes the name
    // (compiler/core/lam_compile_env.ml:65-95), so the function is `Ext$1`.
    use crate::lambda::lam_primitive::{DeclKind, ExternalDecl, ExternalModuleName, ModuleBindName, ModuleSource, Primitive as P};
    use crate::lambda::LamLoc;
    let mut a = LamArena::new();
    let f = Ident::new("Ext", 1, IdentFlags::NONE);
    let module = ExternalModuleName { bundle: "ext".into(), module_bind_name: ModuleBindName::PhintNothing, import_attributes: None };
    let decl = ExternalDecl { kind: DeclKind::DeclVal { name: "ev".into() }, module_: Some(ModuleSource::ModuleNamed(module)), scopes: vec![], variadic: false, effective_arity: 0 };
    let call = crate::lambda::lam_primitive::JsCall { prim_name: "ev".into(), arg_types: vec![], ffi: decl };
    let value = a.prim_raw(P::PjsCall(Box::new(call)), &[], LamLoc::NONE);
    let one = a.const_(C::Int { i: 1, comment: None });
    let body = a.seq_raw(value, one);
    let function = a.function_(0, &[], body, Default::default(), LamLoc::NONE);
    let end = export_of(&mut a, f);
    let root = a.let_(LetKind::Strict, f, function, end);
    let resolver = crate::js_ir::ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
    let lowered = lower_for_names(&a, root, &resolver, false, false, None);
    assert_eq!(lowered.modules.len(), 1);
    let names: Vec<_> = lowered.program.arena.vars.printed.iter().flatten().map(|name| name.to_string()).collect();
    assert_eq!(names, ["Ext$1"]);
    names_agree(a, root, None, false);
}

#[test]
fn an_import_without_a_reference_shadows_no_global() {
    // `ignore(ev); log(Ext)`, with `ev` from the module `ext` and `Ext` a
    // global: only a module that the program reads shadows a global
    // (compiler/core/js_pass_external_shadow.ml:60-75). With `log(ev)` before
    // it the module is read, and the global is written `globalThis.Ext`.
    use crate::lambda::lam_primitive::{DeclKind, ExternalDecl, ExternalModuleName, ModuleBindName, ModuleSource, Primitive as P};
    use crate::lambda::LamLoc;
    for read in [false, true] {
        let mut a = LamArena::new();
        let value = |a: &mut LamArena, name: &str, module: Option<&str>| {
            let module_ = module.map(|bundle| ModuleSource::ModuleNamed(ExternalModuleName { bundle: bundle.into(), module_bind_name: ModuleBindName::PhintNothing, import_attributes: None }));
            let decl = ExternalDecl { kind: DeclKind::DeclVal { name: name.into() }, module_, scopes: vec![], variadic: false, effective_arity: 0 };
            let call = crate::lambda::lam_primitive::JsCall { prim_name: name.into(), arg_types: vec![], ffi: decl };
            a.prim_raw(P::PjsCall(Box::new(call)), &[], LamLoc::NONE)
        };
        let log = |a: &mut LamArena, x| {
            let f = value(a, "log", None);
            a.apply_raw(f, &[x], crate::lambda::ApInfo { loc: LamLoc::NONE })
        };
        let of_module = value(&mut a, "ev", Some("ext"));
        let first = if read { log(&mut a, of_module) } else { of_module };
        let global = value(&mut a, "Ext", None);
        let (second, end) = (log(&mut a, global), a.unit());
        let rest = a.seq_raw(second, end);
        let root = a.seq_raw(first, rest);
        let resolver = crate::js_ir::ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
        let lowered = lower_for_names(&a, root, &resolver, false, false, None);
        assert_eq!(lowered.modules.len(), 1);
        assert_eq!(lowered.switch_stats.globals_qualified, usize::from(read), "read={read}");
    }
}

#[test]
fn the_naming_log_agrees_on_a_preserved_element_whose_tag_is_an_alias() {
    // In a unit that preserves JSX, whether JSX can name the tag of an
    // element is read where the element is built (THREE_TREES 11.4, T6r
    // decision 4), and the log must agree with the pass on the element as
    // it is printed. (1) In
    // `let f = label => { let C = Other.make; <C title={label} /> }` the tag is
    // an alias of a module member declared before the element and used once;
    // the lowering keeps it, and the close of `f` reads the element's form for
    // its runtime callee. (2) In `let X = Other.X; ext(<X title="a" />); export
    // X` the alias is the export's own variable.
    use crate::lambda::lam_primitive::{DeclKind, ExternalDecl, ExternalModuleName, JsxElement, ModuleBindName, ModuleSource, Primitive as P};
    use crate::lambda::{FieldDbgInfo, LamLoc};
    let element = |a: &mut LamArena, tag: Lam, title: Lam| {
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
        a.prim_raw(P::Pjsx(Box::new(jsx)), &[tag, title], LamLoc::NONE)
    };
    let member = |a: &mut LamArena, name: &str| {
        let module = a.global_module(Ident::create_persistent("Other"));
        a.prim_raw(P::Pfield(0, FieldDbgInfo::Module { name: crate::name::Name::new(name) }), &[module], LamLoc::NONE)
    };
    let mut a = LamArena::new();
    let (f, label, alias) = (Ident::new("f", 1, IdentFlags::NONE), Ident::new("label", 2, IdentFlags::NONE), Ident::new("C", 3, IdentFlags::NONE));
    let (tag, title) = (a.var(alias), a.var(label));
    let built = element(&mut a, tag, title);
    let value = member(&mut a, "make");
    let body = a.let_(LetKind::Alias, alias, value, built);
    let function = a.function_(1, &[label], body, Default::default(), LamLoc::NONE);
    let end = a.var(f);
    let root = a.let_(LetKind::Strict, f, function, end);
    names_agree_printing(a, root, None, false, true);

    let mut a = LamArena::new();
    let x = Ident::new("X", 10, IdentFlags::NONE);
    let (tag, title) = (a.var(x), a.const_(C::String("a".into())));
    let built = element(&mut a, tag, title);
    let ext = js_global(&mut a, "ext");
    let effect = call(&mut a, ext, &[built]);
    let end = export_of(&mut a, x);
    let tail = a.seq_raw(effect, end);
    let value = member(&mut a, "X");
    let root = a.let_(LetKind::Alias, x, value, tail);
    names_agree_printing(a, root, None, false, true);
}

#[test]
fn the_naming_log_agrees_on_a_closure_dropped_before_the_function_around_it_closes() {
    // `let f = c => { ignore(() => Primitive_module.init(c)); 3 }`: the
    // closure closes with `Primitive_module` free, and the lowering drops
    // it as a pure effect before `f` closes. A closed child gives its free
    // entries to the function around it when that function closes, and
    // only when its literal is still there, so `f` has an empty free list,
    // as the pass's `f` has. Reduced from a unit of the application corpus
    // (a closure in a branch the lowering dropped; `free_differences: 2`).
    use crate::lambda::lam_primitive::Primitive as P;
    use crate::lambda::LamLoc;
    let mut a = LamArena::new();
    let (f, c) = (Ident::new("f", 1, IdentFlags::NONE), Ident::new("c", 2, IdentFlags::NONE));
    let read = a.var(c);
    let made = a.prim_raw(P::PinitMod, &[read], LamLoc::NONE);
    let closure = a.function_(0, &[], made, Default::default(), LamLoc::NONE);
    let ignored = a.prim_raw(P::Pignore, &[closure], LamLoc::NONE);
    let three = a.const_(C::Int { i: 3, comment: None });
    let body = a.seq_raw(ignored, three);
    let function = a.function_(1, &[c], body, Default::default(), LamLoc::NONE);
    let end = export_of(&mut a, f);
    let root = a.let_(LetKind::Strict, f, function, end);
    names_agree(a, root, None, false);
}

/// The new side, lowered, sealed and run through P3, P4, P5 and P6, against the
/// backend in use, which runs P2 after P5 (`finish_spliced_output`:
/// P1, P3, P4, P5, P2, P6). Returns the text.
fn shadow_after_substitution(build: impl Fn(&mut LamArena) -> Lam + Copy) -> String {
    let (text, _) = new_text(build, None, &[2, 6]);
    splice_tests::on_both(build);
    assert_eq!(text, legacy_text(build, &[1, 3, 4, 5, 2, 6]));
    text
}

/// `let t = [element, second]; return ext(t[0], <global global>)`, in `run`.
fn block_then_global(a: &mut LamArena, tag: crate::lambda::TagInfo, kind: LetKind, element: Lam, second: Lam, global: &str, read: bool) -> Lam {
    use crate::lambda::LamLoc;
    use crate::lambda::lam_compat::FieldDbgInfo;
    use crate::lambda::lam_primitive::{Mutable, Primitive};
    let t = Ident::new("t", 10, IdentFlags::NONE);
    let block = a.prim_raw(Primitive::Pmakeblock(tag, Mutable::Immutable), &[element, second], LamLoc::NONE);
    let reference = js_global(a, global);
    let body = if read {
        let target = a.var(t);
        let field = a.prim_raw(Primitive::Pfield(0, FieldDbgInfo::Tuple), &[target], LamLoc::NONE);
        ext_call(a, &[field, reference])
    } else {
        ext_call(a, &[reference])
    };
    let inner = a.let_(kind, t, block, body);
    a.function_(0, &[], inner, Default::default(), LamLoc::NONE)
}

#[test]
fn an_element_the_substitution_pass_binds_shadows_the_global_it_reads() {
    // `run = () => { let t = [<global t_0>, "b"]; return ext(t[0], <global t_0>) }`.
    // P5 binds the global element to `t_0`, which P2, after it, sees around
    // both references.
    use crate::lambda::TagInfo;
    let build = |a: &mut LamArena| {
        let element = js_global(a, "t_0");
        let second = a.const_(C::String("b".into()));
        block_then_global(a, TagInfo::Tuple, LetKind::Strict, element, second, "t_0", true)
    };
    let text = shadow_after_substitution(build);
    assert!(text.contains("  let t_0 = globalThis.t_0;
"), "{text}");
    assert!(text.contains("ext(t_0, globalThis.t_0)"), "{text}");
}

#[test]
fn an_assigned_element_the_substitution_pass_binds_shadows_the_global() {
    // `run = () => { let x = 1; let t = [x, "b"]; x = 2; return ext(t[0], <global t_0>) }`:
    // P5 binds the element `x`, which an assignment changes, to `t_0`.
    use crate::lambda::{LamLoc, TagInfo};
    use crate::lambda::lam_compat::FieldDbgInfo;
    use crate::lambda::lam_primitive::{Mutable, Primitive};
    let x = Ident::new("x", 20, IdentFlags::NONE);
    let build = |a: &mut LamArena| {
        let t = Ident::new("t", 10, IdentFlags::NONE);
        let read = a.var(x);
        let second = a.const_(C::String("b".into()));
        let block = a.prim_raw(Primitive::Pmakeblock(TagInfo::Tuple, Mutable::Immutable), &[read, second], LamLoc::NONE);
        let two = a.const_(C::Int { i: 2, comment: None });
        let assign = a.assign(x, two);
        let target = a.var(t);
        let field = a.prim_raw(Primitive::Pfield(0, FieldDbgInfo::Tuple), &[target], LamLoc::NONE);
        let reference = js_global(a, "t_0");
        let result = ext_call(a, &[field, reference]);
        let body = a.seq_raw(assign, result);
        let declared = a.let_(LetKind::Strict, t, block, body);
        let one = a.const_(C::Int { i: 1, comment: None });
        let variable = a.let_(LetKind::Variable, x, one, declared);
        a.function_(0, &[], variable, Default::default(), LamLoc::NONE)
    };
    let assignable = std::iter::once(x).collect();
    let (text, _) = new_text(build, None, &[2, 6]);
    splice_tests::on_both(build);
    assert_eq!(text, legacy_text_assigning(build, &[1, 3, 4, 5, 2, 6], &assignable));
    assert!(text.contains("  let t_0 = x;\n"), "{text}");
    assert!(text.contains("ext(t_0, globalThis.t_0)"), "{text}");
}

#[test]
fn a_record_element_the_substitution_pass_binds_takes_the_field_name() {
    // `let t = {a: ext(), b: 1}` with the global `t_a`: P5 binds the call to
    // `t_a`; a global `t_0` is not shadowed.
    use crate::lambda::TagInfo;
    for (global, qualified) in [("t_a", true), ("t_0", false)] {
        let build = |a: &mut LamArena| {
            let element = ext_call(a, &[]);
            let second = a.const_(C::Int { i: 1, comment: None });
            let tag = TagInfo::Record(Box::new(crate::lambda::lam_tag_info::RecordTag {
                fields: vec![("a".into(), false), ("b".into(), false)],
                sparse: None,
                mutable_flag: crate::parser::ast::MutableFlag::Immutable,
                array: false,
            }));
            block_then_global(a, tag, LetKind::Strict, element, second, global, true)
        };
        let text = shadow_after_substitution(build);
        assert_eq!(text.contains(&format!("globalThis.{global}")), qualified, "{text}");
    }
}

#[test]
fn a_dead_block_binds_no_element_and_an_alias_of_constants_does() {
    // A block that is never read becomes its effect: no `t_0` shadows the
    // global. One that is read has its nested block in `t_0`, bound as an
    // alias or strictly (js_pass_flatten_and_mark_dead.ml:203).
    use crate::lambda::TagInfo;
    use crate::lambda::lam_primitive::{Mutable, Primitive};
    use crate::lambda::LamLoc;
    let nested = |a: &mut LamArena| {
        let (one, two) = (a.const_(C::Int { i: 1, comment: None }), a.const_(C::Int { i: 2, comment: None }));
        a.prim_raw(Primitive::Pmakeblock(TagInfo::Tuple, Mutable::Immutable), &[one, two], LamLoc::NONE)
    };
    for (kind, read, qualified) in [(LetKind::Strict, false, false), (LetKind::Alias, true, true), (LetKind::Strict, true, true)] {
        let build = |a: &mut LamArena| {
            let element = if read { nested(a) } else { ext_call(a, &[]) };
            let second = a.const_(C::Int { i: 3, comment: None });
            block_then_global(a, TagInfo::Tuple, kind, element, second, "t_0", read)
        };
        let text = shadow_after_substitution(build);
        assert_eq!(text.contains("globalThis.t_0"), qualified, "{kind:?} {read}: {text}");
    }
}

#[test]
fn a_declaration_in_an_explicit_block_shadows_the_global_in_the_list_the_block_is_spliced_into() {
    // `run = x => { let t = ext(<global location>); if (ext(t, t)) { return 1 }
    // let location = ext(); return ext(location, location) }`. The lowering
    // writes the conditional and what follows it as one explicit block after
    // the statements of its test; the flatten pass splices the block, so
    // `let location` stands in the list of the reference before it.
    use crate::lambda::LamLoc;
    let build = |a: &mut LamArena| {
        let (x, t, local) = (Ident::new("x", 10, IdentFlags::NONE), Ident::new("t", 11, IdentFlags::NONE), Ident::new("location", 14, IdentFlags::NONE));
        let global = js_global(a, "location");
        let held = ext_call(a, &[global]);
        let (first, second) = (a.var(t), a.var(t));
        let tested = ext_call(a, &[first, second]);
        let test = a.let_(LetKind::Strict, t, held, tested);
        let yes = a.const_(C::Int { i: 1, comment: None });
        let value = ext_call(a, &[]);
        let (first, second) = (a.var(local), a.var(local));
        let used = ext_call(a, &[first, second]);
        let no = a.let_(LetKind::Strict, local, value, used);
        let body = a.if_raw(test, yes, no);
        a.function_(1, &[x], body, Default::default(), LamLoc::NONE)
    };
    let (text, marked) = shadow_rule(build);
    assert_eq!(marked, 1, "{text}");
    assert!(text.contains("  let t = ext(globalThis.location);\n"), "{text}");
    assert!(text.contains("  let location = ext();\n"), "{text}");
}

#[test]
fn a_loop_over_a_variable_declared_before_it_binds_nothing_and_the_declaration_covers_what_follows() {
    // `run = () => { for location = ext() to (let t = ext(); ext(t, t)) {
    // ext(location, <global location>) }; return ext(<global location>) }`. The
    // bound needs a statement and the first value is not safe to delay, so
    // the lowering declares the variable before the loop, in the function's
    // list (`finish_loop`, the loop without a first value): the loop binds
    // nothing, and the declaration covers the reference after the loop too,
    // which a loop that declares its own variable does not
    // (`a_loop_variable_shadows_the_global_in_the_loop`).
    use crate::lambda::{DirectionFlag, LamLoc};
    let build = |a: &mut LamArena| {
        let (index, t) = (Ident::new("location", 11, IdentFlags::NONE), Ident::new("t", 12, IdentFlags::NONE));
        let start = ext_call(a, &[]);
        let held = ext_call(a, &[]);
        let (first, second) = (a.var(t), a.var(t));
        let bound = ext_call(a, &[first, second]);
        let finish = a.let_(LetKind::Strict, t, held, bound);
        let (read, inside) = (a.var(index), js_global(a, "location"));
        let effect = ext_call(a, &[read, inside]);
        let looped = a.for_(index, start, finish, DirectionFlag::Upto, effect);
        let after = js_global(a, "location");
        let result = ext_call(a, &[after]);
        let body = a.seq_raw(looped, result);
        a.function_(0, &[], body, Default::default(), LamLoc::NONE)
    };
    let (text, marked) = shadow_rule(build);
    assert_eq!(marked, 2, "{text}");
    assert!(text.contains("  let location = ext();\n"), "{text}");
    assert!(text.contains("  for (let location_finish = ext(t, t); location <= location_finish; ++location) {\n"), "{text}");
    assert!(text.contains("    ext(location, globalThis.location);\n"), "{text}");
    assert!(text.contains("  return ext(globalThis.location);\n"), "{text}");
}

/// What the lowering's external-shadow decision did on the unit `let run =
/// ext => body`, `body` built by `build` from `count`: the references it
/// qualified and its steps (`SwitchStats::{globals_qualified,
/// global_steps}`).
fn shadow_counts(count: usize, build: impl Fn(&mut LamArena, usize) -> Lam) -> (usize, usize) {
    use crate::lambda::LamLoc;
    let mut a = LamArena::new();
    let body = build(&mut a, count);
    let ext = Ident::new("ext", 13, IdentFlags::NONE);
    let run = Ident::new("run", 900, IdentFlags::NONE);
    let function = a.function_(1, &[ext], body, Default::default(), LamLoc::NONE);
    let end = export_of(&mut a, run);
    let root = a.let_(LetKind::Strict, run, function, end);
    let resolver = crate::js_ir::ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
    let stats = lower_for_names(&a, root, &resolver, false, false, None).switch_stats;
    (stats.globals_qualified, stats.global_steps)
}

/// The decision's steps on `build` grow by the same amount for each
/// statement added: at 10,000 they are those at 1,000 plus nine times the
/// difference between 2,000 and 1,000. Returns the references qualified at
/// 10,000.
fn shadow_steps_are_linear(build: impl Fn(&mut LamArena, usize) -> Lam + Copy) -> usize {
    let [small, middle, large] = [1_000, 2_000, 10_000].map(|count| shadow_counts(count, build));
    assert!(middle.1 > small.1, "{small:?} {middle:?}");
    assert_eq!(large.1 - small.1, 9 * (middle.1 - small.1), "{small:?} {middle:?} {large:?}");
    assert_eq!(large.0, 10 * small.0, "{small:?} {large:?}");
    large.0
}

/// `ext(<global location>); ... (count times); last`.
fn global_effects(a: &mut LamArena, count: usize, last: Lam) -> Lam {
    let mut body = last;
    for _ in 0..count {
        let global = js_global(a, "location");
        let effect = ext_call(a, &[global]);
        body = a.seq_raw(effect, body);
    }
    body
}

#[test]
fn the_decision_on_a_function_without_a_shadowing_binding_qualifies_nothing_in_linear_steps() {
    // `let x = ext(<global location>); ext(x, x); ... (count times)`: no
    // variable has the global's name, so no reference is walked.
    let build = |a: &mut LamArena, count: usize| {
        let mut body = a.const_(C::Int { i: 0, comment: None });
        for i in 0..count {
            let x = Ident::new("x", 1_000 + i as i32, IdentFlags::NONE);
            let (first, second) = (a.var(x), a.var(x));
            let used = ext_call(a, &[first, second]);
            let rest = a.seq_raw(used, body);
            let global = js_global(a, "location");
            let value = ext_call(a, &[global]);
            body = a.let_(LetKind::Strict, x, value, rest);
        }
        body
    };
    assert_eq!(shadow_steps_are_linear(build), 0);
    // No reference is walked: at most two steps for each statement added
    // (on trunk its variable and its binder).
    let [small, large] = [1_000, 10_000].map(|count| shadow_counts(count, build).1);
    assert!(large - small <= 2 * 9_000, "{small} {large}");
}

#[test]
fn ten_thousand_references_under_one_declaration_are_qualified_in_linear_steps() {
    // `let location = ext(); ext(<global location>); ...; return ext(location, location)`.
    let build = |a: &mut LamArena, count: usize| {
        let local = Ident::new("location", 14, IdentFlags::NONE);
        let (first, second) = (a.var(local), a.var(local));
        let last = ext_call(a, &[first, second]);
        let effects = global_effects(a, count, last);
        let value = ext_call(a, &[]);
        a.let_(LetKind::Strict, local, value, effects)
    };
    assert_eq!(shadow_steps_are_linear(build), 10_000);
}

#[test]
fn ten_thousand_declarations_each_in_its_own_function_are_decided_in_linear_steps() {
    // `ext(() => { let location = ext(); return ext(location, location, <global location>) }); ...`.
    use crate::lambda::LamLoc;
    let build = |a: &mut LamArena, count: usize| {
        let mut body = a.const_(C::Int { i: 0, comment: None });
        for i in 0..count {
            let local = Ident::new("location", 1_000 + i as i32, IdentFlags::NONE);
            let (first, second, global) = (a.var(local), a.var(local), js_global(a, "location"));
            let used = ext_call(a, &[first, second, global]);
            let value = ext_call(a, &[]);
            let inner = a.let_(LetKind::Strict, local, value, used);
            let function = a.function_(0, &[], inner, Default::default(), LamLoc::NONE);
            let effect = ext_call(a, &[function]);
            body = a.seq_raw(effect, body);
        }
        body
    };
    assert_eq!(shadow_steps_are_linear(build), 10_000);
}

#[test]
fn ten_thousand_references_below_ten_thousand_conditionals_are_decided_in_linear_steps() {
    // `if (ext()) { if (ext()) { ... ext(<global location>); ... } }` with
    // the references at the bottom, and `let location` in a function
    // beside the conditionals: it covers none of them.
    use crate::lambda::LamLoc;
    let build = |a: &mut LamArena, count: usize| {
        let unit = a.const_(C::Int { i: 0, comment: None });
        let mut inner = global_effects(a, count, unit);
        for _ in 0..count {
            let (test, unit) = (ext_call(a, &[]), a.const_(C::Int { i: 0, comment: None }));
            inner = a.if_raw(test, inner, unit);
        }
        let local = Ident::new("location", 14, IdentFlags::NONE);
        let (first, second) = (a.var(local), a.var(local));
        let used = ext_call(a, &[first, second]);
        let value = ext_call(a, &[]);
        let declared = a.let_(LetKind::Strict, local, value, used);
        let function = a.function_(0, &[], declared, Default::default(), LamLoc::NONE);
        let beside = ext_call(a, &[function]);
        a.seq_raw(inner, beside)
    };
    assert_eq!(shadow_steps_are_linear(build), 0);
}

/// `let t = [ext(), "b"]; ext(t[0], <global global>); ...`, `count` times,
/// each `t` a variable of its own: the substitution pass binds the first
/// element of each block as `t_0`, so every declaration shadows a global
/// `t_0` in the list they all stand in.
fn block_declarations(a: &mut LamArena, count: usize, global: &str) -> Lam {
    use crate::lambda::lam_compat::FieldDbgInfo;
    use crate::lambda::lam_primitive::{Mutable, Primitive};
    use crate::lambda::{LamLoc, TagInfo};
    let mut body = a.const_(C::Int { i: 0, comment: None });
    for i in 0..count {
        // Names of more than eight bytes at any count: the buffer they are
        // spelled in then grows as often.
        let t = Ident::new("tuple", 1_000 + i as i32, IdentFlags::NONE);
        let (element, second) = (ext_call(a, &[]), a.const_(C::String("b".into())));
        let block = a.prim_raw(Primitive::Pmakeblock(TagInfo::Tuple, Mutable::Immutable), &[element, second], LamLoc::NONE);
        let target = a.var(t);
        let field = a.prim_raw(Primitive::Pfield(0, FieldDbgInfo::Tuple), &[target], LamLoc::NONE);
        let reference = js_global(a, global);
        let used = ext_call(a, &[field, reference]);
        let rest = a.seq_raw(used, body);
        body = a.let_(LetKind::Strict, t, block, rest);
    }
    body
}

#[test]
fn ten_thousand_block_declarations_are_decided_in_linear_steps() {
    // Every reference stands in the list of every declaration: all are
    // qualified, and each declaration costs the same steps (its
    // statement read where the list is entered, its two elements, the
    // binding entered and left, the nodes the descent reads).
    assert_eq!(shadow_steps_are_linear(|a, count| block_declarations(a, count, "tuple_0")), 10_000);
}

/// `let location = ext(); ext(<global global>); ...; return ext(location, location)`.
fn references_under_one_declaration(a: &mut LamArena, count: usize, global: &str) -> Lam {
    let local = Ident::new("location", 14, IdentFlags::NONE);
    let (first, second) = (a.var(local), a.var(local));
    let mut body = ext_call(a, &[first, second]);
    for _ in 0..count {
        let global = js_global(a, global);
        let effect = ext_call(a, &[global]);
        body = a.seq_raw(effect, body);
    }
    let value = ext_call(a, &[]);
    a.let_(LetKind::Strict, local, value, body)
}

#[test]
fn the_decision_allocates_the_same_at_a_thousand_and_at_ten_thousand_bindings_and_references() {
    // The decision's tables are sized once a unit. A unit of `count`
    // references under one binding of their name, and one of `count`
    // block declarations that each bind an element with the global's
    // name, is lowered with as many allocations more than the same unit
    // with a global nothing shadows (where no decision is taken) at
    // 10,000 as at 1,000.
    use crate::lambda::LamLoc;
    type Shape = fn(&mut LamArena, usize, &str) -> Lam;
    let shapes: [(Shape, &str); 2] = [(references_under_one_declaration, "location"), (block_declarations, "tuple_0")];
    let allocations = |build: Shape, count: usize, global: &str, qualified: usize| {
        let mut a = LamArena::new();
        let body = build(&mut a, count, global);
        let ext = Ident::new("ext", 13, IdentFlags::NONE);
        let run = Ident::new("run", 900, IdentFlags::NONE);
        let function = a.function_(1, &[ext], body, Default::default(), LamLoc::NONE);
        let end = export_of(&mut a, run);
        let root = a.let_(LetKind::Strict, run, function, end);
        let resolver = crate::js_ir::ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
        // Both imports are outside the interval, as in `unit.rs`.
        let warm = bridge::import_for_lowering(&a, root).expect("lowering input");
        let input = bridge::import_for_lowering(&a, root).expect("lowering input");
        drop(lower_with(warm, Options { resolver: Some(&resolver), ..Options::default() }).expect("the lowering supports the unit"));
        let mut lowered = None;
        let allocations = allocation_counter::measure(|| {
            lowered = Some(lower_with(input, Options { resolver: Some(&resolver), ..Options::default() }).expect("the lowering supports the unit"));
        });
        assert_eq!(lowered.expect("lowered").switch_stats.globals_qualified, qualified);
        allocations.count_total as i64
    };
    for (build, global) in shapes {
        let more = [1_000, 10_000].map(|count| allocations(build, count, global, count) - allocations(build, count, "plain", 0));
        assert!(more[0] > 0, "{more:?}");
        assert_eq!(more[0], more[1], "the allocations of the decision rise with the unit");
    }
}

/// `run = c => { let location = ext(); return c ? ext(<global location>) :
/// ext(location) }`: the seal's F5 writes the returned conditional as an
/// `if`, so the reference to the global stands in a list of its own when
/// the walk decides it. That list binds nothing, and the declaration of
/// the function's list covers it as it covered the `return`: the
/// reference is qualified, as the backend in use qualifies it after its
/// flatten pass.
#[test]
fn a_global_in_a_branch_the_seal_makes_a_list_of_is_covered_by_the_list_around_it() {
    use crate::lambda::LamLoc;
    let build = |a: &mut LamArena| {
        let (c, local) = (Ident::new("c", 12, IdentFlags::NONE), Ident::new("location", 14, IdentFlags::NONE));
        let global = js_global(a, "location");
        let yes = ext_call(a, &[global]);
        let read = a.var(local);
        let no = ext_call(a, &[read]);
        let test = a.var(c);
        let chosen = a.if_(test, yes, no);
        let value = ext_call(a, &[]);
        let body = a.let_(LetKind::Strict, local, value, chosen);
        a.function_(1, &[c], body, Default::default(), LamLoc::NONE)
    };
    // The lowering writes one `return` of a conditional: the `if` is the
    // seal's.
    assert!(legacy_text(build, &[]).contains("  return c ? ext(location) : ext(location$1);\n"), "{}", legacy_text(build, &[]));
    let (text, marked) = shadow_rule(build);
    assert_eq!(marked, 1);
    assert!(text.contains("  if (c) {\n    return ext(globalThis.location);\n  } else {\n    return ext(location);\n  }\n"), "{text}");
}

/// `run = c => { let location = ext(); ignore(c ? ext(<global location>)
/// : ext(location)); return 3 }`: the same for the seal's F3, which writes
/// a conditional used for its effect as an `if`.
#[test]
fn a_global_in_a_branch_of_a_conditional_used_for_its_effect_is_covered_by_the_list_around_it() {
    use crate::lambda::LamLoc;
    use crate::lambda::lam_primitive::Primitive;
    let build = |a: &mut LamArena| {
        let (c, local) = (Ident::new("c", 12, IdentFlags::NONE), Ident::new("location", 14, IdentFlags::NONE));
        let global = js_global(a, "location");
        let yes = ext_call(a, &[global]);
        let read = a.var(local);
        let no = ext_call(a, &[read]);
        let test = a.var(c);
        let chosen = a.if_(test, yes, no);
        let ignored = a.prim_raw(Primitive::Pignore, &[chosen], LamLoc::NONE);
        let three = a.const_(C::Int { i: 3, comment: None });
        let rest = a.seq_raw(ignored, three);
        let value = ext_call(a, &[]);
        let body = a.let_(LetKind::Strict, local, value, rest);
        a.function_(1, &[c], body, Default::default(), LamLoc::NONE)
    };
    assert!(legacy_text(build, &[]).contains("  c ? ext(location) : ext(location$1);\n"), "{}", legacy_text(build, &[]));
    let (text, marked) = shadow_rule(build);
    assert_eq!(marked, 1);
    assert!(text.contains("  if (c) {\n    ext(globalThis.location);\n  } else {\n    ext(location);\n  }\n  return 3;\n"), "{text}");
}

/// `min(2, 3)`, `max(2, 3)` and `min(7, 3)`, located, in every context:
/// the primitive of two literals compiles to the conditional `2 < 3 ? 2 :
/// 3`, which carries the primitive's location on both sides (C:1930,
/// `prim.rs`). Returned it is the conditional of an F5: the `if` the pass
/// writes takes the conditional's location (`j.expr_loc(expr)`), and so
/// does the seal's. The mappings are compared (`compare_mapped`); a seal
/// that leaves the `if` without the location gives no mapping where the
/// pass gives one.
#[test]
fn a_located_conditional_gives_its_location_to_the_if_the_seal_writes() {
    use crate::lambda::LamLocTable;
    use crate::lambda::lam_primitive::Primitive;
    for (primitive, both) in [(Primitive::Pintmin, false), (Primitive::Pintmax, false), (Primitive::Pintmin, true)] {
        let mut locations = LamLocTable::located(Default::default());
        let loc = locations.intern(crate::location::Location::new(Default::default(), 4, 12));
        let mut a = LamArena::new();
        let x = a.const_(C::Int { i: if both { 7 } else { 2 }, comment: None });
        let other = a.const_(C::Int { i: 3, comment: None });
        let root = a.prim_raw(primitive, &[x, other], loc);
        compare_mapped(a, root, &locations);
    }
}

#[path = "splice_tests.rs"]
mod splice_tests;
#[path = "rest_tests.rs"]
mod rest_tests;
#[path = "project_tests.rs"]
mod project_tests;
#[path = "shake_tests.rs"]
mod shake_tests;

/// js_exp_make.ml:530 `array_index`: the element of an array literal without
/// effect replaces the read as it is built, so the addition sees a literal.
/// It stays where the literal has an effect or no such element.
#[test]
fn an_element_of_an_array_literal_replaces_its_read() {
    use crate::lambda::lam_primitive::Primitive;
    use crate::lambda::{ApInfo, LamLoc};
    let sum = |effect: bool, position: i32| {
        let mut a = LamArena::new();
        let callee = a.var(Ident::new("f", 1, IdentFlags::NONE));
        let first = if effect {
            a.apply_raw(callee, &[], ApInfo { loc: LamLoc::NONE })
        } else {
            a.const_(C::int(1))
        };
        let (second, position) = (a.const_(C::int(2)), a.const_(C::int(position)));
        let array = a.prim_raw(Primitive::Pmakearray, &[first, second], LamLoc::NONE);
        let read = a.prim_raw(Primitive::Parrayrefu, &[array, position], LamLoc::NONE);
        let root = a.prim_raw(Primitive::Paddint, &[read, second], LamLoc::NONE);
        compare(a.clone(), root);
        let mut compiler = LambdaCompiler::new();
        let value = compiler.compile_expr(&mut a, root).expr;
        crate::js_ir::build::int_of(&compiler.j, value)
    };
    assert_eq!(sum(false, 1), Some(4));
    assert_eq!(sum(false, 2), None);
    assert_eq!(sum(true, 1), None);
}

/// An item of an array literal that is assigned stays a place, where OCaml
/// writes `1 = 5` and `n = 5` (js_of_lam_array.ml:30).
#[test]
fn an_assigned_item_of_an_array_literal_is_not_read() {
    use crate::js_ir::arena::ExprKind;
    use crate::lambda::LamLoc;
    use crate::lambda::lam_primitive::Primitive;
    let mut a = LamArena::new();
    let (zero, five) = (a.const_(C::int(0)), a.const_(C::int(5)));
    let n = a.var(Ident::new("n", 1, IdentFlags::NONE));
    let array = a.prim_raw(Primitive::Pmakearray, &[n], LamLoc::NONE);
    let root = a.prim_raw(Primitive::Parraysetu, &[array, zero, five], LamLoc::NONE);
    compare(a.clone(), root);
    let mut compiler = LambdaCompiler::new();
    let value = compiler.compile_expr(&mut a, root).expr;
    let j = &compiler.j;
    let ExprKind::Seq(assignment, _) = j.ek(value) else { panic!("an assignment and its unit") };
    let ExprKind::Bin(_, target, _) = j.ek(assignment) else { panic!("an assignment") };
    assert!(matches!(j.ek(target), ExprKind::ArrayIndex(..)));
}

/// js_exp_make.ml:1524 reads the left constant as unsigned, and gives the
/// opposite of each of these.
#[test]
fn a_comparison_of_a_negative_constant_is_signed() {
    use crate::js_ir::arena::ExprKind;
    use crate::lambda::lam_primitive::Primitive;
    use crate::lambda::{Comparison, LamLoc};
    for (comparison, left, right, expected) in [
        (Comparison::Lt, -1, 1, true),
        (Comparison::Le, -1, 1, true),
        (Comparison::Gt, -1, 1, false),
        (Comparison::Ge, -1, 0, false),
        (Comparison::Eq, -1, -1, true),
        (Comparison::Neq, -1, -1, false),
        (Comparison::Lt, 2, 3, true),
        (Comparison::Ge, 2, 3, false),
    ] {
        let mut a = LamArena::new();
        let args = [left, right].map(|value| a.const_(C::int(value)));
        let root = a.prim_raw(Primitive::Pintcomp(comparison), &args, LamLoc::NONE);
        compare(a.clone(), root);
        let mut compiler = LambdaCompiler::new();
        let value = compiler.compile_expr(&mut a, root).expr;
        assert!(matches!(compiler.j.ek(value), ExprKind::Bool(value) if value == expected));
    }
}

/// The text of `root` where its value is used for its effect, by the
/// backend in use after its flatten pass, compared with the lowering.
fn effect_text(arena: LamArena, root: Lam) -> String {
    compare(arena.clone(), root);
    let mut arena = arena;
    let mut compiler = LambdaCompiler::new();
    let block = compiler.compile_effect_block(&mut arena, root);
    let program = JsDepsProgram {
        program: JsProgram::new_in(block, vec![], compiler.j),
        modules: vec![],
        side_effect: None,
    };
    let program = crate::lambda::js_pass_flatten_and_mark_dead::apply_js_flatten_pass(program);
    let text = crate::js_ir::print_deps_program_with_directives_and_options(&program, None, &[], false, false, false);
    text.split_whitespace().collect::<Vec<_>>().join(" ").replace(" /* No side effect */", "")
}

/// js_output.ml:42 and 64 and lam_compile.ml:1455-1465: what is left of a
/// value that nothing reads.
#[test]
fn an_unused_value_leaves_what_it_leaves_in_ocaml() {
    use crate::lambda::lam_primitive::Primitive;
    use crate::lambda::{ApInfo, LamLoc};
    let call = |a: &mut LamArena, name: &str, args: &[Lam]| {
        let callee = a.var(Ident::new(name, i32::from(name.as_bytes()[0]), IdentFlags::NONE));
        a.apply_raw(callee, args, ApInfo { loc: LamLoc::NONE })
    };
    let x = |a: &mut LamArena| a.var(Ident::new("x", 2, IdentFlags::NONE));
    let not_x = |a: &mut LamArena| {
        let x = x(a);
        a.prim_raw(Primitive::Pnot, &[x], LamLoc::NONE)
    };

    // A pure value after an effect stays with it; alone it goes.
    let mut a = LamArena::new();
    let (first, pure) = (call(&mut a, "f", &[]), not_x(&mut a));
    let root = a.seq_raw(first, pure);
    assert_eq!(effect_text(a, root), "f(); !x;");
    let mut a = LamArena::new();
    let (first, pure, last) = (call(&mut a, "f", &[]), not_x(&mut a), call(&mut a, "g", &[]));
    let head = a.seq_raw(first, pure);
    let root = a.seq_raw(head, last);
    assert_eq!(effect_text(a, root), "f(); !x; g();");
    let mut a = LamArena::new();
    let root = not_x(&mut a);
    assert!(!effect_text(a, root).contains('!'));

    // A variable is no value at all: it is not in the sequence.
    let mut a = LamArena::new();
    let (first, var, last) = (call(&mut a, "f", &[]), x(&mut a), call(&mut a, "g", &[]));
    let head = a.seq_raw(first, var);
    let value = a.seq_raw(head, last);
    let root = call(&mut a, "h", &[value]);
    assert_eq!(effect_text(a, root), "h((f(), g()));");

    // Neither is a member of another module, nor a flat `make`
    // (lam_compile.ml:424-430 and 1829-1832); any other member of a module is
    // a value (1840-1842).
    let member = |a: &mut LamArena, name: &str, of: Lam| {
        let field = crate::lambda::FieldDbgInfo::Module { name: crate::name::Name::new(name) };
        a.prim_raw(Primitive::Pfield(0, field), &[of], LamLoc::NONE)
    };
    for (names, global, expected) in [
        (&["v"][..], true, "f();"),
        (&["N", "make"][..], true, "f();"),
        (&["N", "w"][..], true, "f(); Other.N.w;"),
        (&["v"][..], false, "f(); x.v;"),
        (&["N", "w"][..], false, "f(); x.N.w;"),
        (&["N", "make"][..], false, "f(); x.N.make;"),
    ] {
        let mut a = LamArena::new();
        let first = call(&mut a, "f", &[]);
        let mut value = if global {
            a.global_module(Ident::create_persistent("Other"))
        } else {
            x(&mut a)
        };
        for name in names {
            value = member(&mut a, name, value);
        }
        let root = a.seq_raw(first, value);
        assert_eq!(effect_text(a, root), expected);
    }

    // A conditional with nothing in its branches is a statement.
    let mut a = LamArena::new();
    let (first, test, last) = (call(&mut a, "f", &[]), call(&mut a, "c", &[]), call(&mut a, "g", &[]));
    let (yes, no) = (x(&mut a), x(&mut a));
    let nothing = a.if_raw(test, yes, no);
    let head = a.seq_raw(first, nothing);
    let value = a.seq_raw(head, last);
    let root = call(&mut a, "h", &[value]);
    assert_eq!(effect_text(a, root), "f(); c(); h(g());");

    // One with a pure test leaves nothing, not even the end of a comma.
    let mut a = LamArena::new();
    let (first, test, last) = (call(&mut a, "f", &[]), x(&mut a), call(&mut a, "g", &[]));
    let (one, two) = (x(&mut a), x(&mut a));
    let nothing = a.if_raw(test, one, two);
    let tail = a.seq_raw(nothing, last);
    let value = a.seq_raw(first, tail);
    let root = call(&mut a, "h", &[value]);
    assert_eq!(effect_text(a, root), "h((f(), g()));");

    // Its empty block is a statement: a value without an effect before it is
    // not the value of a loop's body (js_output.ml:131-137).
    let mut a = LamArena::new();
    let (first, test, one, two) = (not_x(&mut a), x(&mut a), x(&mut a), x(&mut a));
    let nothing = a.if_raw(test, one, two);
    let unit = a.const_(crate::lambda::lam_constant::Constant::JsUndefined { is_unit: true });
    let nothing = a.seq_raw(nothing, unit);
    let rest = a.seq_raw(first, nothing);
    let effect = call(&mut a, "f", &[]);
    let body = a.seq_raw(effect, rest);
    let test = call(&mut a, "g", &[]);
    let root = a.while_(test, body);
    assert_eq!(effect_text(a, root), "while (g()) { f(); };");

    // The block of a guard is opened after a value, so its last `throw` ends
    // the branch, which needs no `else` (js_output.ml:131-137).
    let mut a = LamArena::new();
    let throw = |a: &mut LamArena| {
        let value = x(a);
        a.prim_raw(Primitive::Praise, &[value], LamLoc::NONE)
    };
    let (test, inner, first) = (x(&mut a), x(&mut a), call(&mut a, "f", &[]));
    let (yes, last, effect) = (throw(&mut a), throw(&mut a), call(&mut a, "g", &[]));
    let no = a.seq_raw(effect, last);
    let guard = a.if_raw(inner, yes, no);
    let then_ = a.seq_raw(first, guard);
    let else_ = call(&mut a, "h", &[]);
    let root = a.if_raw(test, then_, else_);
    assert_eq!(effect_text(a, root), "if (x) { f(); if (x) { throw x; } g(); throw x; } h();");

    // Read for its value such a sequence is its unit, so a conditional of two
    // is a value as well (lam_compile.ml:1645-1662).
    let mut a = LamArena::new();
    let (test, inner, one, two, last) =
        (call(&mut a, "f", &[]), x(&mut a), x(&mut a), x(&mut a), call(&mut a, "g", &[]));
    let nothing = a.if_raw(inner, one, two);
    let unit = crate::lambda::lam_constant::Constant::JsUndefined { is_unit: true };
    let (yes, no) = (a.const_(unit.clone()), a.const_(unit));
    let yes = a.seq_raw(nothing, yes);
    let first = a.if_raw(test, yes, no);
    let value = a.seq_raw(first, last);
    let root = call(&mut a, "h", &[value]);
    assert_eq!(effect_text(a, root), "h((f(), g()));");

    // js_output.ml:117-138, arm by arm, on what prints nothing: a pure value,
    // or an empty block, before an empty block leaves neither a value nor a
    // statement, so an effect before them stays in the comma. An empty block
    // alone, or before a variable, is a statement.
    for (parts, expected) in [
        ("e (p b)", "h((f(), g()));"),
        ("e (b b)", "h((f(), g()));"),
        ("e (b (p b))", "h((f(), g()));"),
        ("e ((p b) d)", "h((f(), g()));"),
        ("(e p) (p b)", "h((f(), !x, g()));"),
        ("e b", "f(); h(g());"),
        ("e (b d)", "f(); h(g());"),
        ("e (d b)", "f(); h(g());"),
        ("(e b) b", "f(); h(g());"),
        ("(p b) e", "h((f(), g()));"),
    ] {
        fn build(a: &mut LamArena, text: &mut std::iter::Peekable<std::str::Chars<'_>>) -> Lam {
            let mut parts = vec![];
            while let Some(part) = text.next() {
                let var = |a: &mut LamArena| a.var(Ident::new("x", 1, IdentFlags::NONE));
                parts.push(match part {
                    '(' => build(a, text),
                    ')' => break,
                    'e' => {
                        let callee = a.var(Ident::new("f", i32::from(b'f'), IdentFlags::NONE));
                        a.apply_raw(callee, &[], ApInfo { loc: LamLoc::NONE })
                    }
                    'p' => {
                        let value = var(a);
                        a.prim_raw(Primitive::Pnot, &[value], LamLoc::NONE)
                    }
                    'd' => var(a),
                    'b' => {
                        let (test, yes, no) = (var(a), var(a), var(a));
                        a.if_raw(test, yes, no)
                    }
                    _ => continue,
                });
            }
            parts.into_iter().reduce(|first, second| a.seq_raw(first, second)).expect("a part")
        }
        let mut a = LamArena::new();
        let unused = build(&mut a, &mut parts.chars().peekable());
        let last = call(&mut a, "g", &[]);
        let value = a.seq_raw(unused, last);
        let root = call(&mut a, "h", &[value]);
        assert_eq!(effect_text(a, root), expected, "{parts}");
    }

    // A pure branch beside a statement is dropped, whatever it holds: no
    // function stays (lam_compile.ml:1663-1700).
    for flipped in [false, true] {
        let mut a = LamArena::new();
        let (test, inner) = (x(&mut a), x(&mut a));
        let constant = x(&mut a);
        let function = a.function_(0, &[], constant, Default::default(), LamLoc::NONE);
        let one = x(&mut a);
        let pure = a.if_raw(inner, function, one);
        let bound = call(&mut a, "g", &[]);
        let id = Ident::new("b", 77, IdentFlags::NONE);
        let read = a.var(id);
        let used = call(&mut a, "f", &[read, read]);
        let statements = a.let_(LetKind::Strict, id, bound, used);
        let root = if flipped {
            a.if_raw(test, pure, statements)
        } else {
            a.if_raw(test, statements, pure)
        };
        let test = if flipped { "!x" } else { "x" };
        assert_eq!(effect_text(a, root), format!("if ({test}) {{ let b = g(); f(b, b); }}"));
    }

    // The branches of a conditional are read for their value first.
    let mut a = LamArena::new();
    let (test, first) = (call(&mut a, "c", &[]), call(&mut a, "f", &[]));
    let (unit, no) = (a.const_(C::JsUndefined { is_unit: true }), a.const_(C::JsUndefined { is_unit: true }));
    let yes = a.seq_raw(first, unit);
    let head = a.if_raw(test, yes, no);
    let last = call(&mut a, "g", &[]);
    let value = a.seq_raw(head, last);
    let root = call(&mut a, "h", &[value]);
    assert_eq!(effect_text(a, root), "h((c() ? (f(), undefined) : undefined, g()));");
}

#[test]
fn the_first_error_is_the_legacy_one() {
    use crate::lambda::{ApInfo, LamLoc, SwitchDispatch, SwitchKey, lam_primitive::Primitive};
    // OCaml stops at the first error it compiles, so of two in one term the
    // order of lowering decides which is reported. `compare` compares the
    // errors and their places in every context.
    let mut table = crate::lambda::LamLocTable::located(Default::default());
    let mut place = |at| table.intern(crate::location::Location::new(Default::default(), at, at + 1));
    let places = [place(1), place(3)];
    let import = |a: &mut LamArena| {
        // No resolver finds the module.
        let source = crate::lambda::lam_primitive::ImportSource::ImportModule { module_: Ident::create_persistent("Other"), path: vec!["Inner".into(), "value".into()] };
        a.prim_raw(Primitive::Pimport(Box::new(source)), &[], places[0])
    };
    let has = |a: &mut LamArena| {
        let dict = a.var(Ident::new("dict", 30, IdentFlags::NONE));
        a.prim_raw(Primitive::PdictHas, &[dict], places[1])
    };
    let id = |name: &str, stamp| Ident::new(name, stamp, IdentFlags::NONE);
    type Form<'a> = dyn Fn(&mut LamArena, Lam, Lam) -> Lam + 'a;
    let forms: &[(&str, &Form<'_>)] = &[
        ("sequence", &|a, x, y| a.seq_raw(x, y)),
        ("declaration", &|a, x, y| a.let_(LetKind::Strict, id("b", 31), x, y)),
        ("alias", &|a, x, y| a.let_(LetKind::Alias, id("b", 31), x, y)),
        ("mutable", &|a, x, y| a.let_(LetKind::Variable, id("b", 31), x, y)),
        ("arguments", &|a, x, y| { let f = a.var(id("f", 32)); a.apply_raw(f, &[x, y], ApInfo { loc: LamLoc::NONE }) }),
        ("callee", &|a, x, y| a.apply_raw(x, &[y], ApInfo { loc: LamLoc::NONE })),
        ("block", &|a, x, y| a.prim_raw(Primitive::Pmakeblock(crate::lambda::TagInfo::Tuple, crate::lambda::lam_primitive::Mutable::Immutable), &[x, y], LamLoc::NONE)),
        ("comparison", &|a, x, y| a.prim_raw(Primitive::Pjscomp(crate::lambda::Comparison::Eq), &[x, y], LamLoc::NONE)),
        ("and", &|a, x, y| a.prim_raw(Primitive::Psequand, &[x, y], LamLoc::NONE)),
        ("or", &|a, x, y| a.prim_raw(Primitive::Psequor, &[x, y], LamLoc::NONE)),
        ("test and branch", &|a, x, y| { let z = a.const_(C::JsTrue); a.if_raw(x, y, z) }),
        ("test and other branch", &|a, x, y| { let z = a.const_(C::JsTrue); a.if_raw(x, z, y) }),
        ("branches", &|a, x, y| { let c = a.var(id("c", 33)); a.if_raw(c, x, y) }),
        ("branches with statements", &|a, x, y| {
            let c = a.var(id("c", 33));
            let f = a.var(id("f", 32));
            let call = a.apply_raw(f, &[], ApInfo { loc: LamLoc::NONE });
            let x = a.let_(LetKind::Strict, id("b", 31), call, x);
            a.if_raw(c, x, y)
        }),
        ("while", &|a, x, y| a.while_(x, y)),
        ("bounds of a loop", &|a, x, y| { let z = a.const_(C::JsTrue); a.for_(id("i", 36), x, y, crate::lambda::DirectionFlag::Upto, z) }),
        ("bound and body of a loop", &|a, x, y| { let z = a.const_(C::Int { i: 1, comment: None }); a.for_(id("i", 36), z, x, crate::lambda::DirectionFlag::Upto, y) }),
        ("for of", &|a, x, y| a.for_of(id("i", 36), x, y)),
        ("cases", &|a, x, y| {
            let c = a.var(id("c", 33));
            let actions = a.add_list(&[x, y]);
            let info = a.add_switch(true, (0..2).map(SwitchKey::Int), false, std::iter::empty(), false, SwitchDispatch::Direct);
            a.switch_raw(c, actions, info)
        }),
        ("string cases", &|a, x, y| { let c = a.var(id("c", 33)); a.string_switch(c, &[("k", x)], Some(y)) }),
        ("string scrutinee", &|a, x, y| { let z = a.const_(C::JsTrue); a.string_switch(x, &[("k", y)], Some(z)) }),
        ("handler", &|a, x, y| a.try_(x, id("e", 34), y)),
        ("catch", &|a, x, y| {
            let c = a.var(id("c", 33));
            let exit = a.static_raise(1, &[]);
            let body = a.if_raw(c, exit, x);
            a.static_catch(body, 1, &[], y)
        }),
        ("function", &|a, x, y| { let f = a.function_(0, &[], x, Default::default(), LamLoc::NONE); a.seq_raw(f, y) }),
        ("recursive", &|a, x, y| {
            let x = a.function_(0, &[], x, Default::default(), LamLoc::NONE);
            let y = a.function_(0, &[], y, Default::default(), LamLoc::NONE);
            let end = a.var(id("f", 32));
            a.letrec(&[(id("f", 32), x), (id("g", 35), y)], end)
        }),
        ("dropped value", &|a, x, y| { let x = a.prim_raw(Primitive::Pignore, &[x], LamLoc::NONE); a.seq_raw(x, y) }),
    ];
    for (name, form) in forms {
        println!("{name}");
        for flipped in [false, true] {
            let mut a = LamArena::new();
            let (x, y) = if flipped { (has(&mut a), import(&mut a)) } else { (import(&mut a), has(&mut a)) };
            let root = form(&mut a, x, y);
            compare(a, root);
        }
    }
}

#[test]
fn a_function_of_more_than_65535_parameters_is_lowered() {
    let count = usize::from(u16::MAX) + 2;
    let params: Vec<_> = (0..count).map(|i| Ident::new("p", 100 + i as i32, IdentFlags::NONE)).collect();
    let mut a = LamArena::new();
    let body = a.var(params[count - 1]);
    let function = a.function_(count as i32, &params, body, Default::default(), crate::lambda::LamLoc::NONE);
    let input = bridge::import_for_lowering(&a, function).unwrap().into_imported();
    let View::Fun { header, .. } = input.arena.view(input.root) else { panic!("a function") };
    assert_eq!(input.arena.function(header).params.iter().count(), count);
}

/// `switch x { .. }` in the form `kind`, over the variable `x`; `other` is its
/// last clause.
fn switch_of(a: &mut LamArena, kind: usize, x: Lam, other: Lam) -> Lam {
    use crate::lambda::{SwitchDispatch, SwitchKey};
    use crate::types::variant_runtime::TaggedBlock;
    use crate::types::{VariantBlock, VariantBlockType, VariantConstructorCase as Case, VariantLiteralTag as Literal, VariantMatchingFacts, VariantTag};
    let one = a.const_(C::Int { i: 1, comment: None });
    let first = a.prim_raw(crate::lambda::lam_primitive::Primitive::PinitMod, &[one], crate::lambda::LamLoc::NONE);
    let actions = a.add_list(&[first, x, other]);
    let tag = |name: &str, literal: Literal| VariantTag { name: crate::name::Name::new(name), literal };
    let constant = |literal: &Literal| SwitchKey::Constructor(Case::Constant(tag("C", literal.clone())));
    let tagged = |literal: &Literal| SwitchKey::Constructor(Case::Block(VariantBlock::Tagged(TaggedBlock { tag: tag("K", literal.clone()), tag_name: Some("kind".into()) })));
    let untagged = |block_type: VariantBlockType| {
        SwitchKey::Constructor(Case::Block(VariantBlock::Untagged { tag: tag("U", Literal::String("U".into())), block_type }))
    };
    let facts = |tagged: bool, literal_tags: Vec<Literal>, block_types: Vec<VariantBlockType>| {
        SwitchDispatch::Variant(VariantMatchingFacts { tag_name: tagged.then(|| "kind".into()), literal_tags, block_types })
    };
    let info = match kind {
        0 => a.add_switch(false, [SwitchKey::Int(0), SwitchKey::Int(7)], false, [], true, SwitchDispatch::Direct),
        1 => {
            let info = a.add_str_switch(["a", "b"], true);
            return a.string_switch_raw(x, actions, info);
        }
        // Tags that are strings, numbers and big integers.
        2..=4 => {
            let literal = [Literal::String("other".into()), Literal::Float("2.5".into()), Literal::BigInt("12".into())][kind - 2].clone();
            let block = Literal::String("K".into());
            a.add_switch(false, [constant(&literal)], false, [tagged(&block)], true, facts(true, vec![literal.clone(), block.clone()], vec![]))
        }
        // Variants without tags: payloads only, and a literal beside a payload.
        5 => a.add_switch(false, [], false, [untagged(VariantBlockType::Number), untagged(VariantBlockType::Object)], true,
            facts(false, vec![Literal::Null], vec![VariantBlockType::Number, VariantBlockType::Object, VariantBlockType::String])),
        _ => {
            let literal = Literal::BigInt("34".into());
            a.add_switch(false, [constant(&literal)], false, [untagged(VariantBlockType::Function)], true,
                facts(false, vec![literal.clone(), Literal::Undefined], vec![VariantBlockType::Function, VariantBlockType::Boolean]))
        }
    };
    a.switch_raw(x, actions, info)
}

/// `run` of module `name`: `x => switch x { .. }`, the switch in the last clause
/// `inner` when there is one.
fn export_switch(resolver: &crate::js_ir::ModulePathResolver, name: &str, kind: usize, inner: Option<usize>) {
    use crate::cmi::persistent_env::CmjExportArity;
    use crate::lambda::{LamLoc, Lambda, lam_arity::Arity};
    let param = Ident::new("arg", 100, IdentFlags::NONE);
    let mut body = LamArena::new();
    let x = body.var(param);
    let two = body.const_(C::Int { i: 2, comment: None });
    let mut other = body.prim_raw(crate::lambda::lam_primitive::Primitive::PinitMod, &[two], LamLoc::NONE);
    if let Some(inner) = inner {
        other = switch_of(&mut body, inner, x, other);
    }
    let root = switch_of(&mut body, kind, x, other);
    resolver.set_bir_test_export(name, "run", CmjExportArity::Single(Arity::info(vec![1], false)),
        Some(Lambda::function_(1, vec![param], body.export(root), Default::default(), LamLoc::NONE)));
}

/// `name.run(arg)`.
fn call_run(a: &mut LamArena, name: &str, arg: Lam) -> Lam {
    use crate::lambda::{FieldDbgInfo, LamLoc, lam_primitive::Primitive};
    let global = a.global_module(Ident::create_persistent(name));
    let callee = a.prim_raw(Primitive::Pfield(0, FieldDbgInfo::Module { name: crate::name::Name::new("run") }), &[global], LamLoc::NONE);
    call(a, callee, &[arg])
}

/// The switches of an inlined body are planned like those of the unit: each
/// form, in another, from two modules, twice, in a callback, and beside a
/// switch the unit has itself.
#[test]
fn cross_module_inlined_switches_match_the_backend_in_use() {
    use crate::lambda::LamLoc;
    for first in 0..7 {
        for second in 0..7 {
            let resolver = crate::js_ir::ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
            export_switch(&resolver, "Other", first, Some(second));
            export_switch(&resolver, "Third", second, None);
            for own in [false, true] {
                let mut a = LamArena::new();
                let [x, y, z] = [("x", 10), ("y", 11), ("z", 12)].map(|(name, stamp)| Ident::new(name, stamp, IdentFlags::NONE));
                let (vx, vy, vz) = (a.var(x), a.var(y), a.var(z));
                let mut parts = vec![call_run(&mut a, "Other", vx), call_run(&mut a, "Third", vy), call_run(&mut a, "Other", vy)];
                let inner = call_run(&mut a, "Third", vz);
                let callback = a.function_(1, &[z], inner, Default::default(), LamLoc::NONE);
                let apply = a.var(Ident::new("apply", 13, IdentFlags::NONE));
                parts.push(call(&mut a, apply, &[callback]));
                if own {
                    parts.insert(0, switch_of(&mut a, second, vx, vy));
                }
                let mut root = call_run(&mut a, "Third", vx);
                for part in parts.into_iter().rev() {
                    root = a.seq_raw(part, root);
                }
                compare_oracle(a, root, Some(&resolver), true, &[0, 1, 2, 3, 4], None, true);
            }
        }
    }
}

/// An inlined body that itself holds two copies of a catch: which catches
/// share a `switch (exit)` goes by their label in Lambda, so the labels of the
/// body are recorded with it.
#[test]
fn cross_module_inlined_copies_of_a_catch_match_the_backend_in_use() {
    use crate::cmi::persistent_env::CmjExportArity;
    use crate::lambda::{LamLoc, Lambda, lam_arity::Arity};
    for case in 0..6 {
        let param = Ident::new("arg", 100, IdentFlags::NONE);
        let mut a = LamArena::new();
        let x = a.var(param);
        let [e2, e3, e4] = [2, 3, 4].map(|i| {
            let value = a.const_(C::Int { i, comment: None });
            a.prim_raw(crate::lambda::lam_primitive::Primitive::PinitMod, &[value], LamLoc::NONE)
        });
        let (out, other) = (a.static_raise(1, &[]), a.static_raise(2, &[]));
        let body = match case {
            // Two copies in one chain, the inner one left by an exit or not.
            0 | 1 => {
                let test = a.if_(x, out, e2);
                let body = if case == 0 { test } else { a.seq_raw(e4, test) };
                a.static_catch(body, 1, &[], e3)
            }
            // A chain of another label between the copies.
            2 => {
                let test = a.if_(x, out, other);
                let inner = a.static_catch(test, 1, &[], e2);
                let handler = a.if_(x, out, e3);
                a.static_catch(inner, 2, &[], handler)
            }
            // The handler of the inner copy exits to the outer one.
            3 => {
                let test = a.if_(x, e2, out);
                let handler = a.if_(x, out, e3);
                a.static_catch(test, 1, &[], handler)
            }
            // The inner copy, with an exit to it, stands in the handler of a
            // third catch: by the label that handler exits to the outer copy.
            4 => {
                let test = a.if_(x, other, out);
                let inner = a.if_(x, out, e2);
                let handler = a.static_catch(inner, 1, &[], e3);
                a.static_catch(test, 2, &[], handler)
            }
            // A catch inside a chain of two copies: numbered after one label.
            _ => {
                let third = a.static_raise(3, &[]);
                let test = a.if_(x, third, e2);
                let inside = a.static_catch(test, 3, &[], e3);
                let body = a.seq_raw(inside, out);
                a.static_catch(body, 1, &[], e2)
            }
        };
        let root = a.static_catch(body, 1, &[], e4);
        let resolver = crate::js_ir::ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
        resolver.set_bir_test_export("Other", "run", CmjExportArity::Single(Arity::info(vec![1], false)),
            Some(Lambda::function_(1, vec![param], a.export(root), Default::default(), LamLoc::NONE)));
        let mut a = LamArena::new();
        let [x, y] = [("x", 10), ("y", 11)].map(|(name, stamp)| a.var(Ident::new(name, stamp, IdentFlags::NONE)));
        let (first, second) = (call_run(&mut a, "Other", x), call_run(&mut a, "Other", y));
        let root = a.seq_raw(first, second);
        compare_oracle(a, root, Some(&resolver), true, &[0, 1, 2, 3, 4], None, true);
    }
}

/// A copy of an inlined body has the switches of the body: a call adds no row
/// but for the headers the lowering made, and no literal.
#[test]
fn ten_thousand_inlined_switches_are_imported_once() {
    for kind in [2, 6] {
        let resolver = crate::js_ir::ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
        export_switch(&resolver, "Other", kind, None);
        let steps = [1_000, 10_000].map(|count| {
            let mut a = LamArena::new();
            let x = a.var(Ident::new("x", 10, IdentFlags::NONE));
            let mut root = x;
            for _ in 0..count {
                let one = call_run(&mut a, "Other", x);
                root = a.seq_raw(one, root);
            }
            let input = bridge::import_lambda(&a, root).unwrap();
            let root = input.root;
            let mut state = State::new(input);
            state.cross_module_inline = true;
            state.resolver = Some(&resolver);
            let out = state.probe(Cx::returning(), root).unwrap();
            state.realize(Cx::returning(), out);
            assert_eq!((state.inline_imports, state.inline_reductions), (1, count));
            let (rows, planned, literals) = state.switch_rows();
            assert_eq!(planned, 1, "one switch was imported");
            assert!(rows <= state.arena.pools.switches.len());
            assert!(rows <= 4 * count, "{rows} rows for {count} calls");
            literals
        });
        assert_eq!(steps[0], steps[1]);
    }
}
