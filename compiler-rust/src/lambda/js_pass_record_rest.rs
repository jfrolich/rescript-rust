//! Materialize `RecordRest` expressions as object destructuring declarations.
//! Port of `compiler/core/js_pass_record_rest.ml`.

use ahash::AHashMap as HashMap;

use crate::ident::Ident;
use crate::js_ir::RecordRestField;
use crate::js_ir::arena::{
    Expr, ExprKind, JsArena, JsDepsProgram as DepsProgram, Stmt, StmtKind, StmtList, VarDecl,
};
use crate::js_ir::build::{exp as E, stmt as S};
use crate::js_ir::op::UsedStats;
use crate::js_ir::walk::{
    Mapper, map_block_with_items, map_expression_children, map_statement_children,
};
use crate::lambda::LetKind;

pub(crate) fn apply_js_record_rest_pass(mut deps: DepsProgram) -> DepsProgram {
    // Without a `RecordRest` expression the rewrite rebuilds the program
    // unchanged and creates no identifiers. The flatten-and-mark-dead pass
    // that runs next raises the identifier counter past the same program, so
    // the counter only needs raising here before a rewrite.
    let mut finder = RecordRestFinder::default();
    crate::js_ir::walk::walk_block(&mut finder, &deps.program.arena, &deps.program.block);
    if !finder.found {
        return deps;
    }
    let start_stamp =
        crate::lambda::js_pass_flatten_and_mark_dead::max_ident_stamp_in_program(&deps.program)
            .max(Ident::current_local_stamp());
    Ident::set_current_time(start_stamp);
    let program = &mut deps.program;
    let block = std::mem::take(&mut program.block);
    program.block = RecordRest.block_items(&mut program.arena, &block);
    deps
}

#[derive(Default)]
struct RecordRestFinder {
    found: bool,
}

impl crate::js_ir::walk::Visitor for RecordRestFinder {
    fn visit_expression(&mut self, a: &JsArena, expression: Expr) {
        if matches!(a.ek(expression), ExprKind::RecordRest(_, _)) {
            self.found = true;
        }
    }

    fn done(&self) -> bool {
        self.found
    }
}

/// The name of the variable a removed field is read through: its label when
/// `Js_dump_property.property_key` prints the label as it is. A reserved word
/// is one of those (`{class: $$class}`: the printer mangles the variable); a
/// `__proto__` key is computed, and any other label is quoted.
fn field_ident_name(index: usize, label: &str) -> String {
    let printed_as_is = label != "__proto__"
        && !label.starts_with('\\')
        && crate::js_ir::printer::property_access_uses_dot(label);
    if printed_as_is {
        label.to_string()
    } else {
        format!("__rest_field{index}")
    }
}

/// `materialize_fields` (js_pass_record_rest.ml:11-69): every removed field
/// gets a variable. When `source` is a variable, a field that `tail` reads
/// gets the variable those reads become; the others are `__unused<i>`.
/// Cost: one step per field and one visit of every node of `tail`.
fn materialize_fields(
    j: &mut JsArena,
    source: Expr,
    fields: &mut [RecordRestField],
    tail: &mut [Stmt],
) {
    if let ExprKind::Var(source) = j.ek(source) {
        let source = j.ident(source);
        let mut indices = HashMap::with_capacity(fields.len());
        for (index, field) in fields.iter().enumerate() {
            indices.entry(field.label.clone()).or_insert(index);
        }
        let mut reads = SourceReads {
            source,
            indices,
            fields,
        };
        for statement in tail {
            *statement = reads.statement(j, *statement);
        }
    }
    for (index, field) in fields.iter_mut().enumerate() {
        if field.ident.is_none() {
            field.ident = Some(Ident::create_local(format!("__unused{index}")));
        }
    }
}

/// Replaces every `source.label` of a removed field, at any depth and in any
/// kind of statement and expression, by the variable of the field. The
/// target of an assignment is one of them, as it is for OCaml's
/// `Js_record_map`.
struct SourceReads<'a> {
    source: Ident,
    /// The first field with each label (`List.assoc_opt`).
    indices: HashMap<String, usize>,
    fields: &'a mut [RecordRestField],
}

impl Mapper for SourceReads<'_> {
    fn expression(&mut self, j: &mut JsArena, expr: Expr) -> Expr {
        if let ExprKind::StaticIndex(target, label, _) = j.ek(expr)
            && let ExprKind::Var(id) = j.ek(target)
            && j.ident(id).same(&self.source)
            && let Some(&index) = self.indices.get(j.text(label))
        {
            let field = &mut self.fields[index];
            let label = &field.label;
            let ident = *field
                .ident
                .get_or_insert_with(|| Ident::create_local(field_ident_name(index, label)));
            return E::var(ident, j);
        }
        map_expression_children(self, j, expr)
    }
}

/// The value of `statement` when that is a record rest the pass rewrites: a
/// declaration of one or a `return` of one.
fn record_rest_value(j: &JsArena, statement: Stmt) -> Option<Expr> {
    let value = match j.sk(statement) {
        StmtKind::Variable(declaration) => j.var(declaration).value?,
        StmtKind::Return(value) => value,
        _ => return None,
    };
    matches!(j.ek(value), ExprKind::RecordRest(_, _)).then_some(value)
}

/// `js_pass_record_rest.ml` `pass`: a statement is rewritten after those that
/// follow it, so each record rest reads its already rewritten tail.
struct RecordRest;

impl Mapper for RecordRest {
    /// OCaml's tail-call pass has replaced the declaration of a function it
    /// inlined by an empty block (js_pass_tailcall_inline.ml:189); the Rust
    /// pass left the declaration, marked dead. What it reads is no read of a
    /// removed field.
    fn statement(&mut self, j: &mut JsArena, statement: Stmt) -> Stmt {
        if let StmtKind::Variable(declaration) = j.sk(statement)
            && j.var(declaration).ident_info.used_stats == UsedStats::DeadPure
        {
            let empty = j.stmt_list(&[]);
            return j.rekind_stmt(statement, StmtKind::Block(empty));
        }
        map_statement_children(self, j, statement)
    }

    fn block(&mut self, j: &mut JsArena, block: StmtList) -> StmtList {
        map_block_with_items(self, j, block)
    }

    fn block_items(&mut self, j: &mut JsArena, block: &[Stmt]) -> Vec<Stmt> {
        // OCaml rewrites the source of a record rest before the tail, and
        // names the variable of a returned one before that. The order is the
        // order of the stamps, which a printed number can show.
        let mut sources = Vec::new();
        for &statement in block {
            if let Some(value) = record_rest_value(j, statement)
                && let ExprKind::RecordRest(fields, source) = j.ek(value)
            {
                let returned = matches!(j.sk(statement), StmtKind::Return(_))
                    .then(|| Ident::create_local("rest"));
                let source = self.expression(j, source);
                sources.push((value, fields, source, returned));
            }
        }
        // Last statement first.
        let mut reversed: Vec<Stmt> = Vec::with_capacity(block.len() + sources.len());
        for &statement in block.iter().rev() {
            if record_rest_value(j, statement).is_none() {
                reversed.push(self.statement(j, statement));
                continue;
            }
            let (value, fields, source, returned) =
                sources.pop().expect("a source per record rest");
            let mut fields = j.rest(fields).to_vec();
            let declaration = if let Some(rest) = returned {
                let rest_var = E::var(rest, j);
                let mut tail = [j.rekind_stmt(statement, StmtKind::Return(rest_var))];
                materialize_fields(j, source, &mut fields, &mut tail);
                reversed.extend(tail);
                let value = rest_expression(j, value, fields, source);
                S::define(rest, Some(value), LetKind::Strict, j)
            } else {
                // The reads get their variables in the order they are
                // written.
                reversed.reverse();
                materialize_fields(j, source, &mut fields, &mut reversed);
                reversed.reverse();
                let StmtKind::Variable(declaration) = j.sk(statement) else {
                    unreachable!()
                };
                let value = rest_expression(j, value, fields, source);
                let declaration = VarDecl {
                    value: Some(value),
                    ..j.var(declaration).clone()
                };
                let declaration = j.var_id(declaration);
                j.rekind_stmt(statement, StmtKind::Variable(declaration))
            };
            reversed.push(declaration);
        }
        reversed.reverse();
        reversed
    }
}

/// `value` with `fields` and `source` in place of its own.
fn rest_expression(
    j: &mut JsArena,
    value: Expr,
    fields: Vec<RecordRestField>,
    source: Expr,
) -> Expr {
    let fields = j.rest_id(fields);
    j.rekind_expr(value, ExprKind::RecordRest(fields, source))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::js_ir::arena::JsProgram;

    fn rest_of(j: &mut JsArena, source: Expr) -> Expr {
        let fields = j.rest_id(vec![RecordRestField {
            label: "a".into(),
            ident: None,
        }]);
        j.expr(ExprKind::RecordRest(fields, source))
    }

    fn run(j: JsArena, block: Vec<Stmt>) -> DepsProgram {
        let program = JsProgram::new_in(block, vec![], j);
        apply_js_record_rest_pass(DepsProgram {
            program,
            modules: vec![],
            side_effect: None,
        })
    }

    fn print(deps: &DepsProgram) -> String {
        crate::js_ir::print_deps_program_with_directives_and_options(
            deps,
            None,
            &[],
            false,
            false,
            false,
        )
    }

    /// `() => <value>`.
    fn returning(j: &mut JsArena, value: Expr) -> Expr {
        let body = vec![S::return_(value, j)];
        crate::js_ir::test_util::test_fun(false, &[], &body, false, false, None, j)
    }

    /// The source of a rest is rewritten once: in OCaml's `pass` too it is
    /// mapped where the rest stands and nowhere else. Twice at each level
    /// would be 2^60 times at the innermost.
    #[test]
    fn a_source_inside_a_source_is_rewritten_once() {
        let mut j = JsArena::new();
        let mut source = E::var(Ident::create_local("s"), &mut j);
        for _ in 0..60 {
            let value = rest_of(&mut j, source);
            source = returning(&mut j, value);
        }
        let value = rest_of(&mut j, source);
        let statement = S::define(
            Ident::create_local("top"),
            Some(value),
            LetKind::Strict,
            &mut j,
        );
        let text = print(&run(j, vec![statement]));
        assert_eq!(text.matches("...rest}").count(), 60, "{text}");
        assert_eq!(text.matches("...top}").count(), 1, "{text}");
    }

    /// The order in which js_pass_record_rest.ml creates the identifiers: the
    /// variable of a returned rest, what its source creates, what the
    /// statements after it create, then the fields.
    #[test]
    fn identifiers_are_created_in_the_order_ocaml_creates_them() {
        let mut j = JsArena::new();
        let (s, t) = (Ident::create_local("s"), Ident::create_local("t"));
        let inner = E::var(t, &mut j);
        let inner = rest_of(&mut j, inner);
        let source = returning(&mut j, inner);
        let first = rest_of(&mut j, source);
        let first = S::define(
            Ident::create_local("first"),
            Some(first),
            LetKind::Strict,
            &mut j,
        );
        let last = E::var(s, &mut j);
        let last = rest_of(&mut j, last);
        let last = S::return_(last, &mut j);
        let deps = run(j, vec![first, last]);
        // Every identifier the pass created, by the text it stands in.
        let j = &deps.program.arena;
        let block = &deps.program.block;
        let rest = |statement: Stmt| {
            let StmtKind::Variable(v) = j.sk(statement) else {
                panic!("a declaration")
            };
            let v = j.var(v);
            let Some(ExprKind::RecordRest(fields, source)) = v.value.map(|value| j.ek(value))
            else {
                panic!("a rest")
            };
            (
                v.ident.stamp(),
                j.rest(fields)[0].ident.expect("a variable").stamp(),
                source,
            )
        };
        let (_, first_field, source) = rest(block[0]);
        let ExprKind::Fun(f) = j.ek(source) else {
            panic!("a function")
        };
        let (inner_rest, inner_field, _) = rest(j.stmts(j.fun(f).body)[0]);
        let (last_rest, last_field, _) = rest(block[1]);
        let order = [inner_rest, inner_field, last_rest, last_field, first_field];
        assert!(order.is_sorted(), "{order:?}");
    }
}
