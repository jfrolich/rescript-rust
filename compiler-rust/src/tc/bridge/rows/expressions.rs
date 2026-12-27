//! The expressions of a unit as today's lowering reads them (R5c, CHECKER_REWRITE.md
//! 10.24, decision 166): syntax from the parse tree, facts from `walk::rows::Rows`.

use super::super::super::decl::{MEMBER_ARGS_SHIFT, MEMBER_OPTIONAL, predefined_index};
use super::super::super::graph::NONE;
use super::super::super::pattern::literal;
use super::super::super::scope::{Binder, Resolved};
use super::super::super::walk::rows::{CallRow, DEFAULTED, OMITTED, WRAPPED};
use super::super::forms::{self, Form, PatForm, asked};
use super::builder::{Builder, noloc};
use crate::parse_arena::{ExprIdx, LidentIdx, LocIdx, Located, PosIdx};
use crate::parser::ast::{
    self, DictEntry, ExpressionDesc as Parsed, FunParam, PexpFun, RecFlag, SpreadElement,
    SpreadKind,
};
use crate::parser::parsetree_viewer::{boolean_match_arms, single_record_binding};
use crate::string_literal::template_from_source;
use crate::types::asttypes::ArgLabel;
use crate::types::decl_loc::DeclLoc;
use crate::types::path::Path;
use crate::types::tast_arena::{TCaseList, TExprList};
use crate::types::type_expr::TypeExprRef;
use crate::types::typecore::{
    convert_arg_label_for_ctx, make_none_constructor, make_some_constructor,
};
use crate::types::typedtree::{
    ApplyArg, Case, DictEntry as TypedDictEntry, Expression, ExpressionDesc, FunctionParam,
    Partial, Pattern, PatternDesc, TExprIdx, TPatIdx, TVbList, ValueBinding,
};
use std::sync::Arc;

const OPTION: u32 = predefined_index("option");
const LIST: u32 = predefined_index("list");
/// The bit of `ExprRow::resolved` of a match (`walk::cases::switch_row`).
const PARTIAL: u32 = 1 << 31;

/// A node to enter, or one whose children are made, from this place in
/// [`Builder::exprs`] on.
pub(super) enum Task {
    Enter(ExprIdx),
    Leave(ExprIdx, usize),
}

impl<'b, 'a: 'b> Builder<'b, 'a> {
    /// The typed expression of `root`, which the walk has left. A loop, no recursion:
    /// 1 step a node and 1 a child, and the types, patterns and descriptions that
    /// nobody asked for before.
    pub(super) fn expression(&mut self, root: ExprIdx) -> TExprIdx {
        debug_assert!(self.expr_tasks.is_empty() && self.exprs.is_empty());
        self.expr_tasks.push(Task::Enter(root));
        while let Some(task) = self.expr_tasks.pop() {
            match task {
                Task::Enter(node) => {
                    #[cfg(test)]
                    crate::tc::steps::tick();
                    self.expr_tasks.push(Task::Leave(node, self.exprs.len()));
                    let first = self.expr_tasks.len();
                    self.open(node);
                    // The first child is entered first.
                    self.expr_tasks[first..].reverse();
                }
                Task::Leave(node, first) => {
                    let made = std::mem::take(&mut self.exprs);
                    #[cfg(test)]
                    made[first..].iter().for_each(|_| crate::tc::steps::tick());
                    let done = self.close(node, &made[first..]);
                    self.exprs = made;
                    self.exprs.truncate(first);
                    self.exprs.push(done);
                }
            }
        }
        self.exprs.pop().expect("the root")
    }

    fn child(&mut self, node: ExprIdx) {
        self.expr_tasks.push(Task::Enter(node));
    }

    fn children(&mut self, nodes: impl IntoIterator<Item = ExprIdx>) {
        self.expr_tasks.extend(nodes.into_iter().map(Task::Enter));
    }

    /// The children of `node`, in the order [`Builder::close`] takes them. O(children).
    fn open(&mut self, node: ExprIdx) {
        let parsed = self.parsed;
        let expression = parsed.get_expanded_expr(node);
        match asked(forms::expression(parsed, &expression.pexp_desc)) {
            Form::Ident(_) | Form::Constant(_) => {}
            Form::Braces(braces) => self.child(braces.expr),
            Form::Constraint(inner) => self.child(inner),
            Form::Let(_, bindings, below) => {
                let bindings = parsed.vb_list(bindings);
                self.children(bindings.iter().map(|binding| binding.pvb_expr));
                self.child(below);
            }
            Form::Function(fun) => {
                let params = parsed.nary_fun_params(fun);
                self.children(params.iter().filter_map(|param| param.p_default));
                self.child(parsed.nary_fun_body(fun));
            }
            Form::Apply(apply) => {
                self.child(apply.funct);
                let args = parsed.apply_args(apply.args);
                match self.call(node) {
                    None => self.children(args.iter().map(|arg| arg.1)),
                    // The `()` of `f()` whose parameters are all `None` has no row.
                    Some(row) => {
                        for at in 0..row.len {
                            let (place, _) = self.entry(row, at);
                            if place < DEFAULTED {
                                self.child(args[(place & !WRAPPED) as usize].1);
                            }
                        }
                    }
                }
            }
            Form::If(condition, yes, no) => {
                self.children([condition, yes]);
                self.children(no);
            }
            Form::Match(matched, cases) => {
                self.child(matched);
                if let Some((yes, no)) = boolean_match_arms(parsed, cases) {
                    return self.children([yes, no]);
                }
                for case in parsed.case_list(cases) {
                    self.children(case.pc_guard);
                    self.child(case.pc_rhs);
                }
            }
            Form::Construct(_, parts) => {
                let (parts, _) = self.arguments(node, parsed.expr_list(parts.txt));
                self.children(parts.iter().copied());
            }
            Form::Record(fields, spread) => {
                self.children(spread);
                let fields = parsed.expr_field_list(fields);
                for at in 0..fields.len() {
                    let (_, place) = self.written(node, at);
                    self.child(fields[place].expr);
                }
            }
            Form::Field(record, _) => self.child(record),
            Form::SetField(record, _, value) => self.children([record, value]),
            Form::Tuple(parts) | Form::Array(parts) => {
                self.children(parsed.expr_list(parts).iter().copied());
            }
            Form::Break | Form::Continue => {}
            Form::Sequence(first, second) | Form::While(first, second) => {
                self.children([first, second]);
            }
            Form::For(_, [low, high], _, body) => self.children([low, high, body]),
            Form::ForOf(_, collection, body, _) => self.children([collection, body]),
            Form::Template(template) => self.children(template.values.iter().copied()),
            Form::Tagged(template) => {
                self.child(template.tag);
                self.children(template.values.iter().copied());
            }
            Form::Dict(entries) => self.children(entries.iter().map(|entry| match entry {
                DictEntry::Pdict_entry(_, value) | DictEntry::Pdict_spread(value) => *value,
            })),
            Form::Spread(_, elements) => {
                let elements = parsed.spread_element_list(elements);
                self.children(elements.iter().map(|element| element.expr()));
            }
            Form::Assert(condition) => self.child(condition),
            Form::Try(body, cases, finally) => {
                self.child(body);
                for case in parsed.case_list(cases) {
                    self.children(case.pc_guard);
                    self.child(case.pc_rhs);
                }
                self.children(finally);
            }
            Form::LetException(_, below) => self.child(below),
            // The walk typed the whole and nothing in it.
            Form::Raw(..) => {}
        }
    }

    /// The typed node of `node`, whose children are `made`. O(children) and, for a node
    /// that binds, [`Builder::pattern`].
    fn close(&mut self, node: ExprIdx, made: &[TExprIdx]) -> TExprIdx {
        let parsed = self.parsed;
        let expression = parsed.get_expanded_expr(node);
        let row = self.held.w.rows.expr(node);
        let ty = self.types.convert(row.ty);
        let mut attributes = expression.pexp_attributes.clone();
        let desc = match asked(forms::expression(parsed, &expression.pexp_desc)) {
            // Both are the expression in them (compiler/ml/typecore.ml:2627, 3561). The
            // annotation goes to `exp_extra`, which the lowering does not read.
            Form::Braces(_) => {
                if !attributes.is_empty() {
                    let inner = self.typed.expr(made[0]).clone();
                    attributes.extend(self.typed.exp_attributes(&inner).iter().cloned());
                    let inner = self.typed.with_exp_attributes(inner, attributes);
                    *self.typed.expr_mut(made[0]) = inner;
                }
                return made[0];
            }
            Form::Constraint(_) => {
                self.typed.expr_mut(made[0]).exp_type = ty;
                return made[0];
            }
            Form::Ident(lid) => {
                let (path, value) = self.value(Resolved(row.resolved), lid.txt);
                ExpressionDesc::Texp_ident(path, lid, value)
            }
            Form::Constant(constant) => {
                let Ok((_, constant)) = literal(parsed, constant) else {
                    unreachable!("the walk refused the literal");
                };
                ExpressionDesc::Texp_constant(self.constant(constant))
            }
            Form::Let(recursive, bindings, _) => {
                if let Some(binding) = single_record_binding(parsed, recursive, bindings) {
                    // compiler/frontend/bs_builtin_ppx.ml:373-400.
                    attributes.extend(binding.pvb_attributes.iter().cloned());
                    let root = self.root(binding.pvb_pat);
                    let case = Case {
                        c_lhs: self.pattern(root),
                        c_guard: None,
                        c_rhs: made[1],
                    };
                    let cases = self.typed.push_cases([case]);
                    let partial = partial(row.resolved & PARTIAL != 0);
                    ExpressionDesc::Texp_match(made[0], cases, TCaseList::EMPTY, partial)
                } else {
                    let written = parsed.vb_list(bindings);
                    let bindings = self.bindings(written, &made[..written.len()]);
                    ExpressionDesc::Texp_let(recursive, bindings, made[written.len()])
                }
            }
            Form::Function(fun) => self.function(expression.pexp_loc, fun, row.resolved, made),
            Form::Apply(apply) => ExpressionDesc::Texp_apply {
                funct: made[0],
                args: match self.call(node) {
                    Some(call) => self.moved_arguments(call, &made[1..]),
                    None => {
                        let args = parsed.apply_args(apply.args).iter().zip(&made[1..]);
                        let args = args.map(|((label, _), &made)| ApplyArg {
                            label: convert_arg_label_for_ctx(label, parsed, self.ctx),
                            expression: Some(made),
                        });
                        self.typed.push_apply_args(args)
                    }
                },
                partial: apply.partial,
                transformed_jsx: apply.transformed_jsx,
            },
            Form::If(..) => ExpressionDesc::Texp_ifthenelse(made[0], made[1], made.get(2).copied()),
            Form::Match(_, cases) if boolean_match_arms(parsed, cases).is_some() => {
                ExpressionDesc::Texp_ifthenelse(made[0], made[1], Some(made[2]))
            }
            Form::Match(_, cases) => {
                let [values, exceptions] = self.cases(parsed.case_list(cases), &made[1..]);
                let partial = partial(row.resolved & PARTIAL != 0);
                ExpressionDesc::Texp_match(made[0], values, exceptions, partial)
            }
            Form::Construct(lid, parts) => {
                let (_, tuple) = self.arguments(node, parsed.expr_list(parts.txt));
                let args = if tuple {
                    let types = made.iter().map(|&part| self.typed.expr(part).exp_type);
                    let ty = self.ctx.new_tuple(types.collect());
                    let list = self.typed.push_expr_list(made);
                    let tuple = ExpressionDesc::Texp_tuple(list);
                    let tuple = self.node(tuple, parts.loc, ty);
                    self.typed.push_expr_list(&[tuple])
                } else {
                    self.typed.push_expr_list(made)
                };
                ExpressionDesc::Texp_construct(lid, self.constructor(row.resolved), args)
            }
            Form::Record(fields, spread) => {
                if let Some(spread) = spread {
                    // OCaml's own shadowing (compiler/ml/typecore.ml:3107-3180): the
                    // attributes are those of what is spread.
                    let spread = parsed.get_expanded_expr(spread);
                    attributes = spread.pexp_attributes.clone();
                }
                self.record(node, row.resolved, fields, spread.is_some(), made)
            }
            Form::Field(_, lid) => {
                ExpressionDesc::Texp_field(made[0], lid, self.label(row.resolved))
            }
            Form::SetField(_, lid, _) => {
                let label = self.label(row.resolved);
                ExpressionDesc::Texp_setfield(made[0], lid, label, made[1])
            }
            Form::Tuple(_) => ExpressionDesc::Texp_tuple(self.typed.push_expr_list(made)),
            Form::Array(_) => ExpressionDesc::Texp_array(self.typed.push_expr_list(made)),
            Form::Sequence(..) => ExpressionDesc::Texp_sequence(made[0], made[1]),
            Form::Break => ExpressionDesc::Texp_break,
            Form::Continue => ExpressionDesc::Texp_continue,
            Form::While(..) => ExpressionDesc::Texp_while(made[0], made[1]),
            Form::For(index, _, direction, _) => {
                let index = self.root(index);
                let ident = self.loop_variable(index, "_for");
                let index = self.pattern(index);
                ExpressionDesc::Texp_for(ident, index, made[0], made[1], direction, made[2])
            }
            Form::ForOf(variable, _, _, awaits) => {
                let written = Box::new(parsed.get_pat(variable).clone());
                let root = self.root(variable);
                if awaits {
                    let ident = self.loop_variable(root, "_for_await_of");
                    ExpressionDesc::Texp_for_await_of(ident, written, made[0], made[1])
                } else {
                    let ident = self.loop_variable(root, "_for_of");
                    ExpressionDesc::Texp_for_of(ident, written, made[0], made[1])
                }
            }
            Form::Template(template) => {
                let segments = template.source_segments.iter().map(|source| {
                    template_from_source(parsed.get_string(source.txt))
                        .expect("the walk refused the text")
                });
                ExpressionDesc::Texp_template {
                    segments: segments.collect(),
                    values: self.typed.push_expr_list(made),
                }
            }
            Form::Tagged(template) => {
                let sources = template.raw_sources.iter();
                ExpressionDesc::Texp_tagged_template {
                    tag: made[0],
                    raw_sources: sources
                        .map(|source| parsed.get_string(source.txt).to_string())
                        .collect(),
                    values: self.typed.push_expr_list(&made[1..]),
                }
            }
            Form::Dict(entries) => {
                let entries = entries.iter().zip(made).map(|(entry, &value)| match entry {
                    DictEntry::Pdict_entry(key, _) => TypedDictEntry::Tdict_entry(
                        Located {
                            txt: parsed.get_string(key.txt).to_string(),
                            loc: key.loc,
                        },
                        value,
                    ),
                    DictEntry::Pdict_spread(_) => TypedDictEntry::Tdict_spread(value),
                });
                ExpressionDesc::Texp_dict(self.typed.push_dict_entries(entries))
            }
            Form::Spread(kind, elements) => {
                let elements = parsed.spread_element_list(elements);
                let parts = self.spread_parts(kind, elements, made, ty);
                ExpressionDesc::Texp_spread(kind, self.typed.push_expr_list(&parts))
            }
            Form::Assert(_) => ExpressionDesc::Texp_assert(made[0]),
            Form::Try(_, cases, finally) => {
                let [handlers, _] = self.cases(parsed.case_list(cases), &made[1..]);
                let finally = finally.map(|_| *made.last().expect("a finally"));
                ExpressionDesc::Texp_try(made[0], handlers, finally)
            }
            Form::LetException(declared, _) => {
                let declared = self.local_exception(declared, row.resolved);
                ExpressionDesc::Texp_letexception(declared, made[0])
            }
            Form::Raw(module, code) => self.raw(module, code, ty),
        };
        let typed = Expression::new(desc, expression.pexp_loc, ty, self.env);
        let typed = self.typed.with_exp_attributes(typed, attributes);
        self.typed.push_expr(typed)
    }

    /// A node without attributes. O(1).
    pub(super) fn node(&mut self, desc: ExpressionDesc, loc: LocIdx, ty: TypeExprRef) -> TExprIdx {
        let typed = Expression::new(desc, loc, ty, self.env);
        self.typed.push_expr(typed)
    }

    /// The cases of a `switch` or a `try`, whose guards and bodies `made` starts with: those
    /// of the values and those of the exceptions (`split_cases`,
    /// compiler/ml/typecore.ml:2870-2876). 1 step a case and [`Builder::pattern`].
    fn cases(&mut self, written: &[ast::Case], made: &[TExprIdx]) -> [TCaseList; 2] {
        let mut values = Vec::with_capacity(written.len());
        let mut exceptions = Vec::new();
        let mut made = made.iter().copied();
        for case in written {
            #[cfg(test)]
            crate::tc::steps::tick();
            let (pattern, list) = match self.parsed.get_pat(case.pc_lhs).ppat_desc {
                ast::PatternDesc::Ppat_exception(below) => (below, &mut exceptions),
                _ => (case.pc_lhs, &mut values),
            };
            let root = self.root(pattern);
            list.push(Case {
                c_lhs: self.pattern(root),
                c_guard: case.pc_guard.map(|_| made.next().expect("a guard")),
                c_rhs: made.next().expect("a body"),
            });
        }
        [values, exceptions].map(|cases| self.typed.push_cases(cases))
    }

    /// The variable of a loop, at `root` of the pool; `_` is a new one named `unnamed`
    /// (compiler/ml/typecore.ml:3441, 3506). O(1).
    fn loop_variable(&self, root: u32, unnamed: &str) -> crate::ident::Ident {
        let pat = self.held.w.pats.rows[root as usize];
        match asked(forms::pattern(pat)) {
            PatForm::Variable => self.types.ident(Binder(pat.a)),
            _ => self.ctx.create_ident(unnamed),
        }
    }

    /// The arrays or lists of type `ty` that a literal with spreads concatenates
    /// (`Ast_spread.parts`, compiler/ml/ast_spread.ml:47): what is spread, and between
    /// them a literal of the items, which a list puts before the next spread. `made` are the
    /// elements. The walk typed those and none of these literals, whose places are
    /// ghosts. 1 step an element.
    fn spread_parts(
        &mut self,
        kind: SpreadKind,
        elements: &[SpreadElement],
        made: &[TExprIdx],
        ty: TypeExprRef,
    ) -> Vec<TExprIdx> {
        let parsed = self.parsed;
        let place = |element: &SpreadElement| parsed.get_expr(element.expr()).pexp_loc;
        let mut parts = Vec::new();
        // The first item since the last spread.
        let mut from = 0;
        for (at, element) in elements.iter().enumerate() {
            #[cfg(test)]
            crate::tc::steps::tick();
            let spread = matches!(element, SpreadElement::Pspread(_));
            if !spread && at + 1 < elements.len() {
                continue;
            }
            let end = if spread { at } else { at + 1 };
            let items = &made[from..end];
            match kind {
                SpreadKind::Spread_array => {
                    if let ([first, ..], [.., last]) = (&elements[from..end], &elements[from..end])
                    {
                        let (start, _) = self.span(place(first));
                        let (_, stop) = self.span(place(last));
                        let desc = ExpressionDesc::Texp_array(self.typed.push_expr_list(items));
                        let loc = parsed.push_typecheck_ghost_span(start, stop);
                        parts.push(self.node(desc, loc, ty));
                    }
                    if spread {
                        parts.push(made[at]);
                    }
                }
                SpreadKind::Spread_list => {
                    let (_, stop) = self.span(place(element));
                    let mut tail = if spread {
                        made[at]
                    } else {
                        let loc = parsed.push_typecheck_ghost_span(stop, stop);
                        self.list_part(parsed.expr_nil(), 0, &[], loc, ty)
                    };
                    for (item, &value) in elements[from..end].iter().zip(items).rev() {
                        let (start, _) = self.span(place(item));
                        let loc = parsed.push_typecheck_ghost_span(start, stop);
                        tail = self.list_part(parsed.expr_cons(), 1, &[value, tail], loc, ty);
                    }
                    parts.push(tail);
                }
            }
            from = at + 1;
        }
        parts
    }

    /// Where a location starts and ends. O(1).
    fn span(&self, loc: LocIdx) -> (PosIdx, PosIdx) {
        (self.parsed.loc_start_idx(loc), self.parsed.loc_end_idx(loc))
    }

    /// `[]` or `::`, the constructor at `position` of a list, of `parts`. O(1).
    fn list_part(
        &mut self,
        lid: LidentIdx,
        position: u32,
        parts: &[TExprIdx],
        loc: LocIdx,
        ty: TypeExprRef,
    ) -> TExprIdx {
        let constructor = self.constructor_of(LIST, position);
        let parts = self.typed.push_expr_list(parts);
        let desc = ExpressionDesc::Texp_construct(Located { txt: lid, loc }, constructor, parts);
        self.node(desc, loc, ty)
    }

    /// The bindings of an item, bodies included.
    pub(super) fn items(&mut self, written: &'b [ast::ValueBinding]) -> TVbList {
        let bodies: Vec<_> = written
            .iter()
            .map(|binding| self.expression(binding.pvb_expr))
            .collect();
        self.bindings(written, &bodies)
    }

    /// The bindings of a `let` and their bodies. 1 step each and [`Builder::pattern`].
    fn bindings(&mut self, written: &[ast::ValueBinding], made: &[TExprIdx]) -> TVbList {
        let mut bindings = Vec::with_capacity(written.len());
        for (binding, &body) in written.iter().zip(made) {
            #[cfg(test)]
            crate::tc::steps::tick();
            let root = self.root(binding.pvb_pat);
            bindings.push(ValueBinding::new(
                self.pattern(root),
                body,
                binding.pvb_loc,
                crate::ast_jsx_component::binding_attributes(self.parsed, binding),
            ));
        }
        self.typed.push_value_bindings(bindings)
    }

    /// The arguments of the constructor `node` as the walk typed them
    /// (`normalize_constructor_expr_args`, compiler/ml/typecore.ml:1311-1315), and whether
    /// they are one, a tuple nobody wrote. O(1).
    fn arguments(&self, node: ExprIdx, written: &'b [ExprIdx]) -> (&'b [ExprIdx], bool) {
        let member = self.held.w.rows.expr(node).resolved;
        let arity = self.held.decls.members[member as usize].flags >> MEMBER_ARGS_SHIFT;
        match written {
            [one] if arity > 1 => match &self.parsed.get_expanded_expr(*one).pexp_desc {
                Parsed::Pexp_tuple(parts) => (self.parsed.expr_list(*parts), false),
                _ => unreachable!("the arguments were counted"),
            },
            written => (written, written.len() > 1 && arity == 1),
        }
    }

    /// Field `at` of the record `node` in the order of the declaration: its member and
    /// its place among those written. O(1).
    fn written(&self, node: ExprIdx, at: usize) -> (u32, usize) {
        let rows = &self.held.w.rows;
        let first = rows.expr(node).resolved as usize + 2 * at;
        (rows.fields[first], rows.fields[first + 1] as usize)
    }

    /// `{l: e, ..}`, `{...e, l: e, ..}` and `{}` (compiler/ml/typecore.ml:3017-3180).
    /// 1 step a field.
    fn record(
        &mut self,
        node: ExprIdx,
        resolved: u32,
        fields: crate::parse_arena::ExprFieldList,
        spread: bool,
        made: &[TExprIdx],
    ) -> ExpressionDesc {
        let fields = self.parsed.expr_field_list(fields);
        if fields.is_empty() {
            let path = self.types.path(resolved);
            return ExpressionDesc::Texp_record {
                fields: self.typed.push_record_fields([]),
                empty_representation: Some(Box::new(self.descriptions.representation(path))),
                extended_expression: None,
            };
        }
        let values = &made[spread as usize..];
        let mut entries = Vec::with_capacity(fields.len());
        for (at, &value) in values.iter().enumerate() {
            let (member, place) = self.written(node, at);
            let field = &fields[place];
            let optional = self.held.decls.members[member as usize].flags & MEMBER_OPTIONAL != 0;
            let value = if optional && !field.opt {
                // `process_optional_label` (2609-2623).
                let loc = self.parsed.get_expanded_expr(field.expr).pexp_loc;
                self.some(value, loc)
            } else {
                value
            };
            entries.push((self.label(member), field.lid, value));
        }
        // 3172-3177: a spread whose every field is written too is dropped.
        let (member, _) = self.written(node, 0);
        let (owner, _) = self.owner(member);
        let whole = self.held.decls.known_members(owner).len as usize == fields.len();
        ExpressionDesc::Texp_record {
            fields: self.typed.push_record_fields(entries),
            empty_representation: None,
            extended_expression: (spread && !whole).then(|| made[0]),
        }
    }

    /// `option_some` (compiler/ml/typecore.ml:298-302): `value` in a `Some`. O(1).
    fn some(&mut self, value: TExprIdx, loc: LocIdx) -> TExprIdx {
        let ty = self.typed.expr(value).exp_type;
        let ty = self.initial.type_option(self.ctx, ty);
        let desc = ExpressionDesc::Texp_construct(
            noloc(self.parsed.plain_some_lid()),
            Arc::new(make_some_constructor(self.ctx)),
            self.typed.push_expr_list(&[value]),
        );
        self.node(desc, loc, ty)
    }

    /// Entry `at` of a call. O(1).
    fn entry(&self, row: CallRow, at: u32) -> (u32, u32) {
        let args = &self.held.w.rows.call_args;
        let first = (row.first + 2 * at) as usize;
        (args[first], args[first + 1])
    }

    /// The arguments of a call by its row, one a parameter
    /// (compiler/ml/typecore.ml:4547-4650). 1 step each.
    fn moved_arguments(
        &mut self,
        row: CallRow,
        made: &[TExprIdx],
    ) -> crate::types::tast_arena::TArgList {
        let mut args = Vec::with_capacity(row.len as usize);
        let mut made = made.iter().copied();
        for at in 0..row.len {
            #[cfg(test)]
            crate::tc::steps::tick();
            let (place, label) = self.entry(row, at);
            let expression = match place {
                OMITTED => None,
                DEFAULTED => {
                    // Its type is a part of the callee's, which says it already.
                    let (_, ty) = self.ctx.predef_option_scheme();
                    let desc = ExpressionDesc::Texp_construct(
                        noloc(self.parsed.none_lid()),
                        Arc::new(make_none_constructor(self.ctx)),
                        TExprList::EMPTY,
                    );
                    Some(self.node(desc, LocIdx(0), ty))
                }
                place => {
                    let value = made.next().expect("an argument");
                    let loc = self.typed.expr(value).exp_loc;
                    Some(match place & WRAPPED {
                        0 => value,
                        _ => self.some(value, loc),
                    })
                }
            };
            let label = self.parameter_label(label);
            args.push(ApplyArg { label, expression });
        }
        self.typed.push_apply_args(args)
    }

    /// The label of a parameter as `graph::Param` has it. One copy of the name.
    fn parameter_label(&self, label: u32) -> ArgLabel {
        if label == NONE {
            return ArgLabel::Nolabel;
        }
        let name = super::super::super::name_table::Name(label >> 1);
        let name = self.held.scopes.names.text(name).to_string();
        match label & 1 {
            0 => ArgLabel::labelled(name, DeclLoc::none()),
            _ => ArgLabel::optional(name, DeclLoc::none()),
        }
    }

    /// `Pexp_fun` (compiler/ml/typecore.ml:3888-4250) at `loc`. `partial` is its first
    /// entry in `Rows::partial`; `made` the defaults in their order, then the body. 1 step
    /// a parameter and [`Builder::pattern`].
    fn function(
        &mut self,
        loc: LocIdx,
        fun: &'b PexpFun,
        mut partial_at: u32,
        made: &[TExprIdx],
    ) -> ExpressionDesc {
        let written = self.parsed.nary_fun_params(fun);
        let prepared = self.parsed.nary_fun_default_bindings(fun);
        let (&body, defaults) = made.split_last().expect("a body");
        let mut defaults = defaults.iter().copied();
        let mut params = Vec::with_capacity(written.len());
        let mut lets = Vec::new();
        for (at, param) in written.iter().enumerate() {
            #[cfg(test)]
            crate::tc::steps::tick();
            let root = self.root(param.p_pat);
            let pattern = self.pattern(root);
            let label = convert_arg_label_for_ctx(&param.p_lbl, self.parsed, self.ctx);
            if param.p_default.is_some() {
                let prepared = &prepared.expect("prepared before the walk")[at];
                let default = defaults.next().expect("a default");
                let (carrier, binding) = self.default(loc, param, prepared, pattern, default);
                lets.push(binding);
                params.push(FunctionParam {
                    fp_lbl: label,
                    fp_param: self.bound_by(carrier).expect("a variable"),
                    fp_pat: carrier,
                    fp_partial: Partial::Total,
                    fp_has_default: true,
                });
                continue;
            }
            let fails = partial_at != NONE
                && self.held.w.rows.partial.get(partial_at as usize) == Some(&param.p_pat);
            partial_at = partial_at.saturating_add(fails as u32);
            let ident = match self.bound_by(pattern) {
                Some(ident) => ident,
                None => self.parameter_below(pattern),
            };
            params.push(FunctionParam {
                fp_lbl: label,
                fp_param: ident,
                fp_pat: pattern,
                fp_partial: partial(fails),
                fp_has_default: false,
            });
        }
        // 4178-4190: the first default is the outermost.
        let mut body = body;
        for binding in lets.into_iter().rev() {
            let ty = self.typed.expr(body).exp_type;
            let bindings = self.typed.push_value_bindings([binding]);
            let desc = ExpressionDesc::Texp_let(RecFlag::Nonrecursive, bindings, body);
            body = self.node(desc, loc, ty);
        }
        ExpressionDesc::Texp_function {
            params: self.typed.push_function_params(params),
            body,
            async_: false,
        }
    }

    /// The variable a pattern is, or its alias. O(1).
    fn bound_by(&self, pattern: TPatIdx) -> Option<crate::ident::Ident> {
        match &self.typed.pattern(pattern).pat_desc {
            PatternDesc::Tpat_var(ident, _) | PatternDesc::Tpat_alias(_, ident, _) => Some(*ident),
            _ => None,
        }
    }

    /// `id_of_pattern` (compiler/ml/typecore.ml:2469-2477) of a pattern that is no
    /// variable: a new identifier with the name of the one argument of a constructor, else
    /// `param`. O(1).
    fn parameter_below(&self, pattern: TPatIdx) -> crate::ident::Ident {
        if let PatternDesc::Tpat_construct(_, _, args) = &self.typed.pattern(pattern).pat_desc
            && let &[only] = self.typed.pattern_list(*args)
            && let Some(ident) = self.bound_by(only)
        {
            return self.ctx.rename_ident(&ident);
        }
        self.ctx.create_ident("param")
    }

    /// What `~l: pattern = default` is (compiler/ml/typecore.ml:3899-3947, 4087-4097): the
    /// parameter, a variable `<l>Opt`, and
    /// `let pattern = switch lOpt { | Some(sth) => sth | None => default }`. The locations
    /// are those of `typecore::prepare_typecheck_arena`, whose nodes the walk did not type.
    /// O(1).
    fn default(
        &mut self,
        function: LocIdx,
        param: &FunParam,
        prepared: &(FunParam, Option<ast::ValueBinding>),
        pattern: TPatIdx,
        default: TExprIdx,
    ) -> (TPatIdx, ValueBinding) {
        let ast::ArgLabel::Optional(label) = &param.p_lbl else {
            unreachable!("a default is an optional parameter's");
        };
        let name = format!("{}Opt", self.parsed.get_string(label.txt));
        let given = self.typed.pattern(pattern).pat_type;
        let option = self.initial.type_option(self.ctx, given);
        let source = param.p_default.expect("a default");
        let default_loc = self.parsed.get_expanded_expr(source).pexp_loc;
        let whole = self.parsed.get_pat(prepared.0.p_pat).ppat_loc;

        let carrier = self.ctx.create_ident(name.clone());
        let desc = PatternDesc::Tpat_var(carrier, noloc(name));
        let variable = self.push_pattern(desc, whole, option);
        // Never written: neither name can be found.
        let lid = noloc(self.parsed.none_lid());
        let matched = ExpressionDesc::Texp_ident(Path::pident(carrier), lid, self.made());
        let matched = self.node(matched, function, option);

        let sth = self.ctx.create_ident("*sth*");
        let desc = PatternDesc::Tpat_var(sth, noloc(sth.name().to_string()));
        let part = self.push_pattern(desc, default_loc, given);
        let [none, some] = [&[][..], &[part]].map(|parts: &[TPatIdx]| {
            let constructor = self.constructor_of(OPTION, parts.len() as u32);
            let parts = self.typed.push_pattern_list(parts);
            let desc = PatternDesc::Tpat_construct(lid, constructor, parts);
            self.push_pattern(desc, default_loc, option)
        });
        let sth = ExpressionDesc::Texp_ident(Path::pident(sth), lid, self.made());
        let sth = self.node(sth, default_loc, given);
        let cases = [(some, sth), (none, default)].map(|(c_lhs, c_rhs)| Case {
            c_lhs,
            c_guard: None,
            c_rhs,
        });
        let cases = self.typed.push_cases(cases);
        let choice = ExpressionDesc::Texp_match(matched, cases, TCaseList::EMPTY, Partial::Total);
        let choice = self.node(choice, whole, given);
        let binding = ValueBinding::new(pattern, choice, LocIdx(0), ast::Attributes::EMPTY);
        (variable, binding)
    }

    fn push_pattern(&mut self, desc: PatternDesc, loc: LocIdx, ty: TypeExprRef) -> TPatIdx {
        self.typed
            .push_pattern(Pattern::new(desc, loc, ty, self.env))
    }
}

fn partial(fails: bool) -> Partial {
    match fails {
        true => Partial::Partial,
        false => Partial::Total,
    }
}
