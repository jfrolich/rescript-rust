//! The end of a unit's top level. Which variables a unit exports is known
//! before it is lowered: `bind_exports` of `lambda/lam_compile_main.rs` does
//! what `Lam_coercion.handle_exports` (compiler/core/lam_coercion.ml:82-156)
//! does, and the importer records the variables of the export block it leaves
//! (`bridge::Imported::exports`). The lowering reads no value for them and
//! chooses, moves and makes no binding, and a throw at the top level takes no
//! export away (THREE_TREES 11.4, "The exports of a unit").
use super::*;
use crate::emit::row;
use crate::lambda::TagInfo;

impl<B: super::js_stmt::JsStmt> State<'_, B> {
    /// The last value of the unit, `value`, for its effects: the export block
    /// is released, the heads of a comma that ends in it become effect
    /// statements, and any other value is one effect. Cost: one step per comma
    /// on the right spine of the value, one per comma operand of a head, and
    /// one per export released.
    pub(super) fn end_value(&mut self, value: Option<B::E>) {
        let Some(mut value) = value else { return };
        let block = {
            let mut end = B::of(&value);
            while self.js.kind(&self.arena, end) == row::Kind::Seq {
                end = self.js.operand(&self.arena, end, 1);
            }
            self.js.kind(&self.arena, end) == row::Kind::BlockLit
                && self
                    .js
                    .info_of(&self.arena, end)
                    .is_some_and(|info| matches!(self.arena.block_tag(info), TagInfo::ModuleExport(_)))
        };
        if !block {
            return self.push_effect(value);
        }
        while self.js.kind(&self.arena, B::of(&value)) == row::Kind::Seq {
            self.js.unpack_rev(&mut self.arena, value);
            let first = self.js.pop();
            value = self.js.pop();
            self.push_effect(first);
        }
        debug_assert!(
            self.js.arity(&self.arena, B::of(&value)) as usize == self.exported.len()
                && (0u32..).zip(&self.exported).all(|(at, &export)| {
                    let read = self.js.operand(&self.arena, B::of(&value), at);
                    self.js.var_of(&self.arena, read).is_some_and(|var| self.origin(var) == export)
                }),
            "an export whose value is not its own variable"
        );
        self.js.release(&mut self.arena, value);
    }

    /// O:339 push_effect_expression onto the top-level run (J-M14,
    /// `JsStmt::effect`): each statement is pushed as the rule gives it.
    /// Cost: the rule's, one visit per comma operand of `value`; no
    /// allocation once the stack has its capacity.
    fn push_effect(&mut self, mut value: B::E) {
        self.js.effect_value(&mut self.arena, &mut value);
        let statements = &mut self.statements;
        self.js.effect(&mut self.arena, value, |s| statements.push(s));
    }

    /// The identity the legacy identifiers have: a variable the lowering
    /// copied stands for its origin. One read.
    fn origin(&self, var: VarId) -> VarId {
        self.arena.vars.j_origin[var.index()]
    }

    /// The exported identifiers. Marks their variables, which the top-level
    /// statuses read, and, after a top level that always throws, declares those
    /// that no statement of the top-level run `run` declares. Cost: one write
    /// and one read per export; `declare_undeclared` for a finished unit only.
    /// One allocation, the list.
    pub(super) fn export(&mut self, run: Span, finished: Finished) -> Vec<Ident> {
        if finished == Finished::True {
            self.declare_undeclared(run);
        }
        let scope = self.arena.js_scope.as_mut().expect("lowering scope");
        for var in &self.exported {
            let origin = self.arena.vars.j_origin[var.index()];
            scope.facts[origin.index()].state |= super::scope::VarFacts::EXPORTED;
        }
        self.exported.iter().map(|var| self.idents[var.index()]).collect()
    }

    /// lam_compile_main.ml `declare_undeclared_exports`: the groups after the
    /// throw are dropped with what they bind, so `let export;` is pushed for
    /// each export the statements before it do not declare. Such a variable has
    /// no declaration left: a top-level binding is a statement of the run
    /// (`toplevel_groups`), and what the throw drops is released. Cost: one
    /// step per statement of the run and per
    /// export, and one allocation of a byte per variable.
    fn declare_undeclared(&mut self, run: Span) {
        let mut declared = vec![false; self.arena.vars.len()];
        for statement in self.statements.statement_refs(run) {
            if let Some(var) = self.js.declared(&self.arena, statement) {
                declared[self.origin(var).index()] = true;
            }
        }
        for index in 0..self.exported.len() {
            let var = self.exported[index];
            if declared[var.index()] {
                continue;
            }
            assert!(self.arena.vars.binder(var).is_none(), "an export declared below a statement of the top level");
            let declaration = self.js.declare(&mut self.arena, LetKind::Strict, var, None);
            self.statements.push(declaration);
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::ident::{Ident, IdentFlags};
    use crate::lambda::arena::{Lam, LamArena};
    use crate::lambda::lam_compat::LetKind;
    use crate::lambda::lam_compile::LambdaCompiler;
    use crate::lambda::lam_constant::Constant as C;
    use crate::lambda::lam_primitive::{Mutable, Primitive as P};
    use crate::lambda::{ApInfo, LamLoc, TagInfo};

    fn id(name: &str, stamp: i32) -> Ident {
        Ident::new(name, stamp, IdentFlags::NONE)
    }
    fn exports(a: &mut LamArena, ids: &[Ident], values: &[Lam]) -> Lam {
        a.prim_raw(
            P::Pmakeblock(TagInfo::ModuleExport(ids.to_vec()), Mutable::Immutable),
            values,
            LamLoc::NONE,
        )
    }
    fn call(a: &mut LamArena, name: &str, stamp: i32) -> Lam {
        let callee = a.var(id(name, stamp));
        let unit = a.const_(C::JsUndefined { is_unit: true });
        a.apply_raw(
            callee,
            &[unit],
            ApInfo {
                loc: LamLoc::NONE,
            },
        )
    }
    /// The oracle form: the same Lambda through the legacy pipeline and
    /// through the new lowering, both printed texts compared by the gate.
    /// Returns the legacy text after the passes.
    fn gate(a: LamArena, root: Lam) -> String {
        let mut compiler = LambdaCompiler::new();
        let (deps, check) =
            compiler.compile_deps_program_with_lower_check::<true>(a, root, Default::default());
        let check = check.unwrap();
        assert!(matches!(
            check,
            crate::bir::shadow::LowerCheck::Supported(_)
        ));
        crate::bir::shadow::check_lower(check, "Export.res", false).unwrap();
        crate::js_ir::print_deps_program_with_directives_and_options(
            &deps,
            None,
            &[],
            false,
            false,
            false,
        )
    }

    /// The rule form (BACKEND_LOWERING 8.3): the same Lambda, not simplified,
    /// through the old lowering and through the new one. Both printed texts
    /// (before and after the JS passes) must be equal. Returns the text before
    /// the passes.
    fn rule(a: LamArena, root: Lam) -> String {
        let print = |deps: &crate::js_ir::arena::JsDepsProgram| {
            crate::js_ir::print_deps_program_with_directives_and_options(
                deps,
                None,
                &[],
                false,
                false,
                false,
            )
        };
        let input = crate::bir::bridge::import_for_lowering(&a, root).unwrap();
        let lowered = super::super::lower(input, None, false).unwrap();
        lowered
            .program
            .arena
            .validate(Some(lowered.program.root))
            .unwrap();
        let crate::bir::bridge_j::Exported { program: exported, qualified } = crate::bir::bridge_j::export_lowered(&lowered.program).unwrap();
        let mut new = LambdaCompiler::bir_unit_program(
            exported.program.arena,
            exported.program.block,
            lowered.exports.clone(),
        );
        let mut a = a;
        let mut compiler = LambdaCompiler::new();
        let before = compiler.bir_export_oracle(&mut a, root);
        crate::bir::bridge_j::qualify(&mut new, &qualified);
        new.modules = lowered.modules.iter().map(|import| lowered.program.arena.pools.j_modules[import.index()].clone()).collect();
        new.side_effect = crate::lambda::lam_compile::required_module_side_effect_reason(None, &new.modules);
        // `text`, what the tests read, is the program before its unused
        // statements are removed; the comparison is of what is printed.
        let before = crate::lambda::js_pass_flatten_and_mark_dead::apply_js_flatten_pass(before);
        let before = crate::lambda::js_pass_tailcall_inline::apply_js_tailcall_inline_pass(before, &Default::default(), &Default::default());
        let before = crate::lambda::js_pass_record_rest::apply_js_record_rest_pass(before);
        let before = crate::lambda::js_pass_flatten_and_mark_dead::apply_js_flatten_and_mark_dead_pass(before, &Default::default(), false);
        let text = print(&before);
        assert_eq!(print(&new), print(&compiler.bir_passes_oracle(before)));
        text
    }
    fn call_with(a: &mut LamArena, name: &str, stamp: i32, arg: Lam) -> Lam {
        let callee = a.var(id(name, stamp));
        a.apply_raw(
            callee,
            &[arg],
            ApInfo {
                loc: LamLoc::NONE,
            },
        )
    }

    #[test]
    fn a_plain_export_keeps_its_declaration() {
        let mut a = LamArena::new();
        let x = id("x", 10);
        let value = call(&mut a, "ext", 1);
        let read = a.var(x);
        let block = exports(&mut a, &[x], &[read]);
        let root = a.let_(LetKind::Strict, x, value, block);
        let text = rule(a, root);
        assert!(text.contains("let x = ext();"), "{text}");
    }

    #[test]
    fn an_export_used_internally_keeps_its_declaration() {
        let mut a = LamArena::new();
        let x = id("x", 10);
        let value = call(&mut a, "ext", 1);
        let read = a.var(x);
        let used = call_with(&mut a, "use", 2, read);
        let read = a.var(x);
        let block = exports(&mut a, &[x], &[read]);
        let tail = a.seq_raw(used, block);
        let root = a.let_(LetKind::Strict, x, value, tail);
        let text = rule(a, root);
        assert!(text.contains("use(x);"), "{text}");
    }

    #[test]
    fn an_export_shadowing_a_javascript_global() {
        let mut a = LamArena::new();
        let export = id("parseInt", 10);
        let global = a.var(Ident::create_persistent("parseInt"));
        let read = a.var(export);
        let block = exports(&mut a, &[export], &[read]);
        let root = a.let_(LetKind::Alias, export, global, block);
        let text = rule(a, root);
        assert!(text.contains("parseInt"), "{text}");
    }

    #[test]
    fn a_finished_top_level_declares_its_undeclared_exports() {
        let mut a = LamArena::new();
        let (x, y) = (id("x", 10), id("y", 11));
        let payload = a.const_(C::JsNull);
        let raised = a.prim_raw(P::Praise, &[payload], LamLoc::NONE);
        let (rx, ry) = (a.var(x), a.var(y));
        let block = exports(&mut a, &[x, y], &[rx, ry]);
        let bound = call(&mut a, "ext", 1);
        let inner = a.let_(LetKind::Strict, y, raised, block);
        let root = a.let_(LetKind::Strict, x, bound, inner);
        let text = rule(a, root);
        assert!(text.contains("let y;"), "{text}");
    }

    #[test]
    fn a_plain_export_is_extracted() {
        let mut a = LamArena::new();
        let x = id("x", 10);
        let value = call(&mut a, "ext", 1);
        let read = a.var(x);
        let block = exports(&mut a, &[x], &[read]);
        let root = a.let_(LetKind::Strict, x, value, block);
        let text = gate(a, root);
        assert!(text.contains("let x = ext();"), "{text}");
        assert!(text.contains("x,"), "{text}");
    }

    #[test]
    fn an_export_of_a_value_that_is_not_a_variable_is_extracted() {
        let mut a = LamArena::new();
        let value = a.const_(C::Int { i: 42, comment: None });
        let root = exports(&mut a, &[id("answer", 10)], &[value]);
        let text = gate(a, root);
        assert!(text.contains("let answer = 42;"), "{text}");
    }

    #[test]
    fn a_unit_without_exports_has_no_export_block() {
        let mut a = LamArena::new();
        let root = exports(&mut a, &[], &[]);
        gate(a, root);
        let mut a = LamArena::new();
        let root = a.const_(C::JsUndefined { is_unit: true });
        let block = exports(&mut a, &[], &[]);
        let root = a.seq_raw(root, block);
        gate(a, root);
    }

    #[test]
    fn a_unit_whose_only_statement_is_an_effect() {
        let mut a = LamArena::new();
        let root = call(&mut a, "ext", 1);
        let block = exports(&mut a, &[], &[]);
        let root = a.seq_raw(root, block);
        let text = gate(a, root);
        assert!(text.contains("ext();"), "{text}");
    }

    #[test]
    fn the_heads_of_a_comma_before_the_export_block_are_effects() {
        let mut a = LamArena::new();
        let first = call(&mut a, "first", 1);
        let second = call(&mut a, "second", 2);
        let value = a.const_(C::JsTrue);
        let block = exports(&mut a, &[id("flag", 10)], &[value]);
        let tail = a.seq_raw(second, block);
        let root = a.seq_raw(first, tail);
        let text = gate(a, root);
        let (first, second) = (text.find("first();").unwrap(), text.find("second();").unwrap());
        assert!(first < second, "{text}");
        assert!(text.contains("let flag = true;"), "{text}");

        // The unit loop takes the heads above one by one. The body of a `let
        // rec` is lowered as one value, so here they reach `end_value` as a
        // comma: `let rec f = () => f(); first(); second(); export f`.
        let mut a = LamArena::new();
        let f = id("f", 10);
        let callee = a.var(f);
        let body = a.apply_raw(callee, &[], ApInfo { loc: LamLoc::NONE });
        let function = a.function_(0, &[], body, Default::default(), LamLoc::NONE);
        let (first, second) = (call(&mut a, "first", 1), call(&mut a, "second", 2));
        let read = a.var(f);
        let block = exports(&mut a, &[f], &[read]);
        let tail = a.seq_raw(second, block);
        let tail = a.seq_raw(first, tail);
        let root = a.letrec(&[(f, function)], tail);
        let text = rule(a, root);
        let (first, second) = (text.find("first();").unwrap(), text.find("second();").unwrap());
        assert!(first < second, "{text}");
    }

    #[test]
    fn a_finished_unit_exports_undefined_values() {
        let mut a = LamArena::new();
        let x = id("x", 10);
        let payload = a.const_(C::JsNull);
        let raised = a.prim_raw(P::Praise, &[payload], LamLoc::NONE);
        let read = a.var(x);
        let block = exports(&mut a, &[x], &[read]);
        let root = a.let_(LetKind::Strict, x, raised, block);
        let text = gate(a, root);
        assert!(text.contains("throw null;"), "{text}");
        assert!(text.contains("let x;"), "{text}");
    }

    /// `let n = seed; let n = {n := ..; n}; export n`: the export is its own
    /// variable, not the source of the aliases of its name, which holds the
    /// value before the assignments.
    #[test]
    fn an_export_is_not_followed_to_the_source_of_its_aliases() {
        let mut a = LamArena::new();
        let (source, cell, export) = (id("n", 10), id("n", 11), id("n", 12));
        let read = a.var(export);
        let block = exports(&mut a, &[export], &[read]);
        let bound = a.var(cell);
        let inner = a.let_(LetKind::Alias, export, bound, block);
        let next = call(&mut a, "next", 1);
        let assigned = a.assign(cell, next);
        let tail = a.seq_raw(assigned, inner);
        let start = a.var(source);
        let looped = a.let_(LetKind::Variable, cell, start, tail);
        let seed = call(&mut a, "seed", 2);
        let root = a.let_(LetKind::Strict, source, seed, looped);
        let text = rule(a, root);
        assert!(text.contains("let n$2 = n$1;") && text.contains("n$2 as n"), "{text}");
    }

    /// `let a = ext(); throw null; let b = ext(); export {a, b}`: OCaml
    /// declares and exports every name (lam_compile_main.ml,
    /// `declare_undeclared_exports`), wherever the throw stands.
    #[test]
    fn a_throw_that_is_a_statement_keeps_the_exports() {
        for bound in [false, true] {
            let mut a = LamArena::new();
            let (first, unit, last) = (id("a", 10), id("u", 11), id("b", 12));
            let reads = [a.var(first), a.var(last)];
            let block = exports(&mut a, &[first, last], &reads);
            let value = call(&mut a, "ext", 1);
            let after = a.let_(LetKind::Strict, last, value, block);
            let payload = a.const_(C::JsNull);
            let raised = a.prim_raw(P::Praise, &[payload], LamLoc::NONE);
            let thrown = if bound {
                a.let_(LetKind::Strict, unit, raised, after)
            } else {
                a.seq_raw(raised, after)
            };
            let value = call(&mut a, "ext", 1);
            let root = a.let_(LetKind::Strict, first, value, thrown);
            for text in [rule(a.clone(), root), gate(a, root)] {
                assert!(text.contains("let a = ext();\n\nthrow null;\n\nlet b;"), "{text}");
                assert!(text.contains("export {\n  a,\n  b,\n}"), "{text}");
            }
        }
    }
}
