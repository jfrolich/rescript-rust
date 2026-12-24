//! The file of a unit, against `emit::program` and the legacy printer
//! (THREE_TREES 11.4, "T6d: statements, functions, JSX and the program").
//!
//! [`Walk`] builds a program of JS IR through the constructors of the builder,
//! from the leaves up, and takes the decisions the seal will take (T6e): the
//! form of a function, `else if`, what is left out, flat chains, the
//! indentation of JSX. `emit::program::emit` gives every file of a unit test
//! to [`compare`], written or refused, so each oracle test of `emit/` is a
//! test of the builder too.
use super::super::builder::{Builder, J, Kind, List, Mark, S, var};
use super::super::builder_jsx::Element;
use super::super::builder_program::{Arrow, Bound, Case, fun};
use super::super::builder_shape::{Key, Scalar};
use super::super::naming::Names;
use super::super::program::{FileOptions, emit};
use super::super::sourcemap::{Options, Spans};
use super::super::{Unsupported, walk};
use super::{Export, File, Import};
use crate::ident::Ident;
use crate::js_ir::arena::{Expr, ExprKind, FunId, JsArena, JsDepsProgram, JsProgram, JsxId, PropName, Stmt, StmtKind, StmtList};
use crate::js_ir::op::{BinOp, Kind as Module, MutableFlag};
use crate::js_ir::{ModuleFormat, ModulePathResolver, printer};
use ahash::AHashMap;
use js_reformat::{ReformatOptions, reformat};
use oxc_allocator::Allocator;
use oxc_ast::ast::{Expression, Statement};
use oxc_span::SPAN;
use std::collections::BTreeMap;

type Result<T> = std::result::Result<T, Unsupported>;

/// The names of the variables a walk made, by index.
#[derive(Default)]
struct Variables {
    index: AHashMap<Ident, u32>,
    printed: Vec<String>,
    /// JSX can name the variable ([`Builder::write_element`]).
    component: Vec<bool>,
}

impl Variables {
    fn add(&mut self, printed: &str, component: bool) -> u32 {
        self.printed.push(printed.into());
        self.component.push(component);
        self.printed.len() as u32 - 1
    }
}

pub(crate) struct Walk<'a, 'r> {
    pub b: Builder<'a>,
    a: &'r JsArena,
    names: &'r Names,
    variables: Variables,
    headers: u32,
    spans: Option<&'r Spans>,
    /// Levels of indentation around the node, and whether a call is the
    /// target of a member read (`Build::jsx_indent`, `suppress_call_indent`).
    indent: usize,
    member_target: bool,
}

impl<'a, 'r> Walk<'a, 'r> {
    fn new(allocator: &'a Allocator, a: &'r JsArena, names: &'r Names, spans: Option<&'r Spans>) -> Self {
        let b = Builder::new(allocator);
        Walk { b, a, names, variables: Variables::default(), headers: 0, spans, indent: 0, member_target: false }
    }

    fn variable(&mut self, id: &Ident) -> u32 {
        if let Some(index) = self.variables.index.get(id) {
            return *index;
        }
        let spelled = if id.is_js() { id.name().to_string() } else { printer::convert_ident_name(id.name()) };
        let index = self.variables.add(self.names.get(id), printer::is_jsx_value_name(&spelled));
        self.variables.index.insert(*id, index);
        index
    }

    fn inner<T>(&mut self, levels: usize, f: impl FnOnce(&mut Self) -> T) -> T {
        self.indent += levels;
        let result = f(self);
        self.indent -= levels;
        result
    }

    /// `Build::expr_at`.
    fn expr(&mut self, e: Expr, level: u8) -> Result<J<'a>> {
        let levels = match self.a.ek(e) {
            ExprKind::Cond(..) => usize::from(level > 2),
            ExprKind::CamlBlock(items, _, tag)
                if self.a.exprs(items).len() == 2
                    && matches!(self.a.tag(tag), crate::lambda::TagInfo::Constructor(c) if c.name == "::") =>
            {
                0
            }
            ExprKind::Array(..) | ExprKind::CamlBlock(..) => 1,
            ExprKind::Object(props) => usize::from(!self.a.props(props).iter().all(|(key, _)| key.is_spread())),
            _ => 0,
        };
        let mut value = self.inner(levels, |w| w.bare(e, level))?;
        if let Some(spans) = self.spans
            && spans.is_located(self.a.expr_loc(e))
        {
            self.b.locate(&mut value, spans.span(self.a.expr_loc(e))?)?;
        }
        Ok(value)
    }

    fn argument(&mut self, e: Expr, level: u8) -> Result<J<'a>> {
        if let ExprKind::Spread(inner) = self.a.ek(e) {
            let value = self.expr(inner, 3)?;
            return Ok(self.b.spread(value));
        }
        let extra = !self.member_target && printer::call_argument_needs_extra_group_indent(self.a, e, level, self.indent);
        self.inner(usize::from(extra), |w| w.expr(e, 0))
    }

    fn arguments(&mut self, list: &[Expr], level: u8) -> Result<Mark> {
        let mark = self.b.mark();
        for e in list {
            let value = self.argument(*e, level)?;
            self.b.push(value);
        }
        Ok(mark)
    }

    fn target(&mut self, e: Expr) -> Result<J<'a>> {
        let before = std::mem::replace(&mut self.member_target, true);
        let value = self.expr(e, 15);
        self.member_target = before;
        value
    }

    fn leaves(&self, e: Expr, out: &mut Vec<Expr>) {
        if let ExprKind::Seq(l, r) = self.a.ek(e) {
            self.leaves(l, out);
            self.leaves(r, out);
        } else {
            out.push(e);
        }
    }

    fn bin(&mut self, op: BinOp, l: Expr, r: Expr) -> Result<J<'a>> {
        if let Some(target) = walk::nullish_target(self.a, op, l, r)? {
            let kept = self.expr(target, 3)?;
            if !matches!(kept.row.kind, Kind::Var | Kind::Qualified) {
                // Two uses of one node, which the lowering does not make.
                return Ok(self.b.is_nullish(kept));
            }
            // The spans of the two tests go with them.
            let spans = self.spans.take();
            let dropped = self.expr(target, 3)?;
            self.spans = spans;
            let (null, undefined) = (self.b.null(), self.b.undefined(false));
            let left = self.b.bin(BinOp::EqEqEq, kept, null)?;
            let right = self.b.bin(BinOp::EqEqEq, dropped, undefined)?;
            return self.b.bin(op, left, right);
        } else if matches!(op, BinOp::And | BinOp::Or | BinOp::Bor) {
            // The seal's flat chain.
            let mut pending = vec![r, l];
            let mut chain = None;
            while let Some(e) = pending.pop() {
                if let Some((l, r)) = walk::chain_children(self.a, op, e)? {
                    pending.extend([r, l]);
                    continue;
                }
                let right = self.expr(e, 3)?;
                chain = Some(match chain {
                    None => right,
                    Some(left) => self.b.bin(op, left, right)?,
                });
            }
            return Ok(chain.expect("an operand"));
        }
        if op == BinOp::Eq {
            walk::assignment_target(self.a, l)?;
        }
        let level = if op == BinOp::Eq { 0 } else { 3 };
        let (l, r) = (self.expr(l, level)?, self.expr(r, level)?);
        self.b.bin(op, l, r)
    }

    fn string_append(&mut self, root: Expr) -> Result<J<'a>> {
        if self.spans.is_some() {
            return Err(Unsupported("source map: string concatenation"));
        }
        let (mut tasks, mut values) = (vec![(root, false)], Vec::new());
        while let Some((e, finish)) = tasks.pop() {
            walk::expression_comment(self.a, e)?;
            match walk::string_children(self.a, e) {
                Some(_) if finish => {
                    let (right, left) = (values.pop().unwrap(), values.pop().unwrap());
                    values.push(self.b.str_append(left, right));
                }
                Some((l, r)) => tasks.extend([(e, true), (r, false), (l, false)]),
                None => values.push(self.expr(e, 3)?),
            }
        }
        Ok(values.pop().unwrap())
    }

    fn bare(&mut self, e: Expr, level: u8) -> Result<J<'a>> {
        let a = self.a;
        walk::expression_comment(a, e)?;
        Ok(match a.ek(e) {
            ExprKind::Var(id) => {
                let variable = self.variable(&a.ident(id));
                self.b.reference(variable, if a.ident(id).is_js() { var::GLOBAL } else { 0 })
            }
            ExprKind::Qualified(q) => {
                let (module, member) = a.qual(q);
                let variable = self.variable(&module.id);
                self.b.qualified(variable, &module.kind, member, 0)
            }
            ExprKind::Number(n) => self.b.number(a.number(n))?,
            ExprKind::Str(s) => self.b.string(a.text(s), 0),
            ExprKind::Bool(value) => self.b.boolean(value),
            ExprKind::Null => self.b.null(),
            ExprKind::Undefined { is_unit } => self.b.undefined(is_unit),
            ExprKind::Bin(op, l, r) => self.bin(op, l, r)?,
            ExprKind::StringAppend(..) => self.string_append(e)?,
            ExprKind::In(l, r) => {
                let (l, r) = (self.expr(l, 0)?, self.expr(r, 0)?);
                self.b.in_(l, r)
            }
            ExprKind::IsNullOrUndefined(e) => {
                let value = self.expr(e, 3)?;
                self.b.is_nullish(value)
            }
            ExprKind::JsNot(e) => {
                let value = self.expr(e, 3)?;
                self.b.not(value)
            }
            ExprKind::JsBnot(e) => {
                let value = self.expr(e, 3)?;
                self.b.bnot(value)
            }
            ExprKind::Typeof(e) => {
                let value = self.expr(e, 3)?;
                self.b.typeof_(value)
            }
            ExprKind::Cond(test, yes, no) => {
                let test = self.expr(test, 3)?;
                let (yes, no) = self.inner(1, |w| Ok((w.expr(yes, 3)?, w.expr(no, 3)?)))?;
                self.b.cond(test, yes, no)
            }
            ExprKind::Seq(..) => {
                let mut leaves = Vec::new();
                self.leaves(e, &mut leaves);
                let mut all = Vec::new();
                for leaf in leaves {
                    all.push(self.expr(leaf, 0)?);
                }
                // The seal's flat list.
                let last = all.pop().unwrap();
                let first = all.remove(0);
                let mut sequence = self.b.seq(first, last);
                let Expression::SequenceExpression(node) = &mut sequence.expr else { unreachable!() };
                let last = node.expressions.pop().unwrap();
                node.expressions.extend(all.into_iter().map(|value| value.expr));
                node.expressions.push(last);
                sequence
            }
            ExprKind::Call(callee, args, _) => {
                let callee = self.expr(callee, 15)?;
                let mark = self.arguments(a.exprs(args), level)?;
                self.b.call(callee, mark, 0, walk::pure_call(a, e))
            }
            ExprKind::New(callee, args) => {
                let callee = self.expr(callee, 16)?;
                let mark = self.arguments(args.map_or(&[], |args| a.exprs(args)), level)?;
                self.b.new_(callee, mark)
            }
            ExprKind::StaticIndex(object, name, position) => {
                let object = self.target(object)?;
                self.b.dot(object, a.text(name), position.get().map(|p| p as u32), false)
            }
            ExprKind::CamlBlockTag(object, name) => {
                let object = self.inner(1, |w| w.expr(object, 15))?;
                self.b.dot(object, a.text(name), None, true)
            }
            ExprKind::Length(value, _) => {
                let value = self.target(value)?;
                self.b.length(value)
            }
            ExprKind::ArrayIndex(object, index) => {
                let object = self.inner(1, |w| w.expr(object, 15))?;
                let index = self.inner(2, |w| w.expr(index, 0))?;
                self.b.index(object, index)
            }
            ExprKind::Array(items, mutability) => {
                let mark = self.arguments(a.exprs(items), 0)?;
                self.b.array(mark, u8::from(mutability == MutableFlag::Mutable))
            }
            ExprKind::Object(props) => {
                let props = a.props(props);
                let mark = self.b.mark();
                for (_, value) in props {
                    let value = self.expr(*value, 0)?;
                    self.b.push(value);
                }
                self.b.object(mark, keys(props), |at| name(a, props, at), 0)?
            }
            ExprKind::Fun(f) => self.function(f)?,
            ExprKind::Await(e) => {
                let value = self.expr(e, 3)?;
                self.b.await_(value)
            }
            ExprKind::OptionalBlock(value, identity) => {
                let value = self.expr(value, if identity { level } else { 0 })?;
                self.b.optional(value, identity)
            }
            ExprKind::CamlBlock(items, mutability, tag) => {
                let mark = self.b.mark();
                for item in a.exprs(items) {
                    let value = if let ExprKind::Spread(inner) = a.ek(*item) {
                        let value = self.expr(inner, 0)?;
                        self.b.spread(value)
                    } else {
                        self.expr(*item, 0)?
                    };
                    self.b.push(value);
                }
                self.b.block_literal(mark, a.tag(tag), 0, u8::from(mutability == MutableFlag::Mutable))?
            }
            ExprKind::RawJsCode(id) => {
                if self.spans.is_some() {
                    return Err(Unsupported("source map: verbatim raw JavaScript"));
                }
                let info = a.raw(id);
                let variable = self.variables.add("", false);
                self.b.raw(&info.code, 0, info.is_stmt, variable)
            }
            ExprKind::Jsx(id) => self.jsx(id, level)?,
            ExprKind::TemplateLiteral(segment) => {
                let mark = self.b.mark();
                self.b.template(std::iter::once(a.template(segment).source()), mark, 0)?
            }
            ExprKind::InterpolatedTemplate(segments, values) => {
                let mark = self.arguments_plain(a.exprs(values))?;
                self.b.template(a.segments(segments).iter().map(|s| s.source()), mark, 0)?
            }
            ExprKind::TaggedTemplate(tag, strings, values) => {
                let tag = self.expr(tag, 0)?;
                let mark = self.arguments_plain(a.exprs(values))?;
                self.b.tagged(tag, a.tagged(strings).iter().map(|s| s.as_str()), mark, 0)?
            }
            ExprKind::JsonLiteral(source) => self.b.json(a.text(source), 0)?,
            ExprKind::FlatCall(callee, args) => {
                let (callee, args) = (self.expr(callee, 15)?, self.expr(args, 0)?);
                self.b.flat_call(callee, args)
            }
            ExprKind::Spread(_) => return Err(Unsupported("standalone spread")),
            ExprKind::RecordRest(fields, source) => {
                let source = self.expr(source, 0)?;
                self.b.record_rest(source, a.rest(fields).iter().map(|field| field.label.as_str()), 0)
            }
        })
    }

    fn arguments_plain(&mut self, values: &[Expr]) -> Result<Mark> {
        let mark = self.b.mark();
        for value in values {
            let value = self.expr(*value, 0)?;
            self.b.push(value);
        }
        Ok(mark)
    }

    fn jsx(&mut self, id: JsxId, level: u8) -> Result<J<'a>> {
        let a = self.a;
        let (jsx, form) = walk::jsx_form(a, id, self.b.preserve);
        let runtime = matches!(form, walk::JsxForm::Runtime);
        let extra = usize::from(runtime && level == 15 && self.indent == 0 && !self.member_target);
        let props = a.props(jsx.props);
        let children = jsx.children.map(|children| a.exprs(children));
        let callee = self.expr(jsx.callee, 15)?;
        let mark = self.b.mark();
        let tag = if runtime { self.argument(jsx.tag, level)? } else { self.expr(jsx.tag, 0)? };
        self.b.push(tag);
        let bare = props.is_empty() && children.is_none();
        if let Some(spread) = jsx.spread {
            let spread = if runtime && bare { self.argument(spread, level)? } else { self.inner(1 + extra, |w| w.expr(spread, 3))? };
            self.b.push(spread);
        }
        for (_, value) in props {
            let value = self.inner(1 + extra, |w| w.expr(*value, 0))?;
            self.b.push(value);
        }
        let array = children.is_some_and(|children| children.len() != 1 || jsx.multi);
        for child in children.unwrap_or(&[]) {
            let child = self.inner(1 + usize::from(runtime && array) + extra, |w| w.expr(*child, 0))?;
            self.b.push(child);
        }
        if let Some(key) = jsx.key {
            let key = if runtime { self.argument(key, level)? } else { self.inner(1, |w| w.expr(key, 0))? };
            self.b.push(key);
        }
        let element = Element {
            children: children.map(|children| children.len() as u32),
            spread: jsx.spread.is_some(),
            key: jsx.key.is_some(),
            multi: jsx.multi,
            fragment: jsx.fragment,
        };
        let mut value = self.b.jsx(callee, mark, element, keys(props), |at| name(a, props, at), 0)?;
        let component = &self.variables.component;
        let written = self.b.write_element(&mut value.expr, self.indent, |variable| component[variable as usize])?;
        assert_eq!(written, !runtime, "the element is JSX where today's emitter writes JSX");
        Ok(value)
    }

    /// The literal of `f` over `body`, and the header it has.
    fn literal(&mut self, f: FunId, body: List) -> Result<(J<'a>, u32)> {
        let info = self.a.fun(f);
        let parameters: Vec<u32> = self.a.ident_slice(info.params).iter().map(|id| self.variable_or_unused(id)).collect();
        let mut form = 0;
        for (is, bit) in [(info.is_method, fun::METHOD), (info.async_, fun::ASYNC), (info.return_unit, fun::RETURN_UNIT)] {
            form |= if is { bit } else { 0 };
        }
        let directive = info.directive.map(|directive| self.a.text(directive));
        let header = self.headers;
        self.headers += 1;
        Ok((self.b.function(header, parameters.into_iter(), form, directive, body)?, header))
    }

    /// The `this` of a method whose body does not use it has no name.
    fn variable_or_unused(&mut self, id: &Ident) -> u32 {
        if self.names.is_named(id) { self.variable(id) } else { self.variables.add("", false) }
    }

    fn this(&mut self, f: FunId) -> Option<u32> {
        let info = self.a.fun(f);
        (info.is_method && self.names.method_this_used(f)).then(|| self.variable(&self.a.ident_slice(info.params)[0]))
    }

    fn body(&mut self, f: FunId) -> Result<List> {
        let info = self.a.fun(f);
        let body = walk::function_body(self.a, self.a.stmts(info.body));
        self.inner(1, |w| {
            let mark = w.b.stage_mark();
            for (index, s) in body.iter().enumerate() {
                w.statement(*s, false, (index + 1 == body.len()).then_some(info.return_unit))?;
            }
            Ok(w.b.list(mark))
        })
    }

    /// `Build::function_expr`.
    fn function(&mut self, f: FunId) -> Result<J<'a>> {
        if self.spans.is_some() {
            return Err(Unsupported("source map: transformed function body"));
        }
        let form = walk::function_form(self.a, f, false)?;
        if let walk::FunctionForm::Eta(e) = form {
            return self.expr(e, 0);
        }
        if let walk::FunctionForm::ArrowExpression(e) = form {
            let value = self.expr(e, 0)?;
            let (mut literal, _) = self.literal(f, List::EMPTY)?;
            self.b.write_arrow(&mut literal.expr, Arrow::Value(value))?;
            return Ok(literal);
        }
        let body = if matches!(form, walk::FunctionForm::ArrowEmpty) { List::EMPTY } else { self.body(f)? };
        let (mut literal, header) = self.literal(f, body)?;
        let body = self.b.literal_body(header);
        if matches!(form, walk::FunctionForm::Method) {
            let this = self.this(f);
            self.b.write_method(&mut literal.expr, this, body)?;
        } else {
            self.b.write_arrow(&mut literal.expr, Arrow::Block(body))?;
        }
        Ok(literal)
    }

    fn block(&mut self, block: &[Stmt], top: bool) -> Result<List> {
        let mark = self.b.stage_mark();
        for s in block {
            self.statement(*s, top, None)?;
        }
        Ok(self.b.list(mark))
    }

    fn braces(&mut self, list: StmtList, levels: usize) -> Result<List> {
        self.inner(levels, |w| w.block(w.a.stmts(list), false))
    }

    fn effect(&mut self, e: Expr) -> Result<()> {
        if !walk::omitted_expression(self.a, e) {
            let value = self.expr(e, 0)?;
            let statement = self.b.exp(value);
            if !self.b.is_omitted_raw(&statement) {
                self.b.stage(statement);
            }
        }
        Ok(())
    }

    fn statement(&mut self, s: Stmt, top: bool, tail: Option<bool>) -> Result<()> {
        if self.spans.is_some() && matches!(self.a.sk(s), StmtKind::IntSwitch(..) | StmtKind::StringSwitch(..)) {
            return Err(Unsupported("source map: switch clause markers"));
        }
        let mark = self.b.stage_mark();
        self.bare_statement(s, top, tail)?;
        let Some(spans) = self.spans else { return Ok(()) };
        let loc = self.a.stmt_loc(s);
        if spans.is_located(loc) {
            let list = self.b.list(mark);
            if list.len() != 1 {
                return Err(Unsupported("source map: expanded or omitted statement"));
            }
            let mut statement = self.b.take(list, 0);
            self.b.locate_statement(&mut statement, spans.span(loc)?)?;
            self.b.stage(statement);
        }
        Ok(())
    }

    fn label(&mut self, label: Option<crate::js_ir::arena::StrId>, statement: &mut S<'a>) {
        if let Some(label) = label {
            let text = self.a.text(label);
            self.b.write_label(&mut statement.stmt, |id| {
                assert_eq!(id, LABEL);
                text
            });
        }
    }

    fn switch<'t>(
        &mut self,
        scrutinee: Expr,
        clauses: impl ExactSizeIterator<Item = (Scalar<'t>, crate::js_ir::arena::Clause)>,
        default: Option<StmtList>,
        string: bool,
    ) -> Result<S<'a>> {
        let scrutinee = self.expr(scrutinee, 0)?;
        let mark = self.b.stage_mark();
        let mut cases = Vec::new();
        for (test, clause) in clauses {
            let body = self.braces(clause.body, 2)?;
            let action = self.b.block(body);
            self.b.stage(action);
            cases.push(Case { test: Some(test), breaks: clause.should_break });
        }
        if let Some(default) = default {
            let body = self.braces(default, 2)?;
            let action = self.b.block(body);
            self.b.stage(action);
            cases.push(Case { test: None, breaks: false });
        }
        let actions = self.b.list(mark);
        self.b.switch(scrutinee, cases.into_iter(), actions, 0, string)
    }

    fn bare_statement(&mut self, s: Stmt, top: bool, tail: Option<bool>) -> Result<()> {
        let a = self.a;
        if a.stmt_comment(s).is_some() {
            return Err(Unsupported("statement comment"));
        }
        let statement = match a.sk(s) {
            StmtKind::Block(list) => {
                for s in a.stmts(list) {
                    self.statement(*s, top, None)?;
                }
                return Ok(());
            }
            StmtKind::Variable(v) => {
                let decl = a.var(v);
                match walk::prints_declaration(decl) {
                    walk::Declaration::Omit => return Ok(()),
                    walk::Declaration::Effect(e) => return self.effect(e),
                    walk::Declaration::Binding => {}
                }
                let variable = self.variable(&decl.ident);
                if let Some((fields, source)) = walk::rest_declaration(a, decl) {
                    let source = self.expr(source, 0)?;
                    let fields: Vec<_> = a
                        .rest(fields)
                        .iter()
                        .map(|field| (field.label.as_str(), field.ident.as_ref().map(|id| self.variable(id))))
                        .collect();
                    let statement = self.b.rest(variable, 0, fields.into_iter(), source);
                    self.b.stage(statement);
                    return Ok(());
                }
                if let Some(e) = decl.value
                    && let ExprKind::Fun(f) = a.ek(e)
                    && top
                    && let walk::FunctionForm::Declaration = walk::function_form(a, f, top)?
                {
                    let body = self.body(f)?;
                    let (mut literal, header) = self.literal(f, body)?;
                    if let Some(spans) = self.spans {
                        self.b.locate(&mut literal, spans.span(a.expr_loc(e))?)?;
                    }
                    let mut statement = self.b.declare(variable, 0, Some(literal));
                    let (this, body) = (self.this(f), self.b.literal_body(header));
                    self.b.write_declaration(&mut statement.stmt, this, body);
                    self.b.stage(statement);
                    return Ok(());
                }
                let value = decl.value.filter(|e| !walk::undefined(a, *e)).map(|e| self.expr(e, 0)).transpose()?;
                self.b.declare(variable, 0, value)
            }
            StmtKind::Exp(e) => return self.effect(e),
            StmtKind::Return(e) if tail.is_some() && walk::undefined(a, e) => return Ok(()),
            StmtKind::Return(e) if tail == Some(true) => {
                return walk::tail_effect(a, e).map_or(Ok(()), |e| self.effect(e));
            }
            StmtKind::Return(e) => {
                let value = self.expr(e, 0)?;
                let mut statement = self.b.return_(value);
                if walk::undefined(a, e)
                    && let Statement::ReturnStatement(node) = &mut statement.stmt
                {
                    node.argument = None;
                }
                statement
            }
            StmtKind::If(test, yes, no) => {
                let test = self.inner(1, |w| w.expr(test, 0))?;
                let yes = self.braces(yes, 1)?;
                let no = a.stmts(no);
                let omit = walk::else_omitted(a, no) || (tail.is_some() && matches!(no, [s] if walk::return_undefined(a, *s)));
                let nested = if omit { None } else { walk::else_if(a, no) };
                let otherwise = match nested {
                    Some(s) => {
                        let mark = self.b.stage_mark();
                        self.statement(s, false, None)?;
                        self.b.list(mark)
                    }
                    None if omit => List::EMPTY,
                    None => self.inner(1, |w| w.block(no, false))?,
                };
                let mut statement = self.b.if_(test, yes, otherwise);
                let Statement::IfStatement(node) = &mut statement.stmt else { unreachable!() };
                if omit {
                    node.alternate = None;
                } else if nested.is_some()
                    && let Some(Statement::BlockStatement(block)) = &mut node.alternate
                {
                    let inner = block.body.pop();
                    node.alternate = inner;
                }
                statement
            }
            StmtKind::Debugger => self.b.debugger(),
            StmtKind::While(label, test, body) => {
                let test = if crate::js_ir::printer::is_one(a, test) { self.b.boolean(true) } else { self.inner(1, |w| w.expr(test, 0))? };
                let body = self.braces(body, 1)?;
                let mut statement = self.b.while_(label.map(|_| LABEL), test, body);
                self.label(label, &mut statement);
                self.b.stage(statement);
                // The `;` after a `while` is the seal's.
                let stmt = Statement::new_empty_statement(SPAN, &self.b.ast);
                S { stmt, row: Builder::statement(Kind::Exp, 0) }
            }
            StmtKind::ForRange(id) => {
                let info = a.for_range(id);
                let variable = self.variable(&a.ident(info.ident));
                let init = info.init.map(|e| self.expr(e, 0)).transpose()?;
                let end = self.expr(info.end, 0)?;
                let computed = walk::finish_binding(a, info.end);
                let finish = if computed { self.names.finish(s) } else { "" };
                let finish = self.variables.add(finish, false);
                let body = self.braces(info.body, 1)?;
                let bound = Bound { end, direction: info.direction, finish };
                let label = info.label.map(|_| LABEL);
                let mut statement = match init {
                    Some(init) => self.b.for_range(label, variable, Some(init), bound, body),
                    None => {
                        let target = self.b.reference(variable, var::ASSIGNED);
                        self.b.for_range_existing(label, target, bound, body)?
                    }
                };
                assert_eq!(self.b.finish_of(&statement), computed.then_some(finish));
                self.label(info.label, &mut statement);
                statement
            }
            StmtKind::ForOf(id) | StmtKind::ForAwaitOf(id) => {
                let info = a.for_of(id);
                let variable = self.variable(&a.ident(info.ident));
                let iterable = self.inner(1, |w| w.expr(info.iterable, 0))?;
                let body = self.braces(info.body, 1)?;
                let awaited = matches!(a.sk(s), StmtKind::ForAwaitOf(_));
                let mut statement = self.b.for_of(info.label.map(|_| LABEL), variable, iterable, body, awaited);
                self.label(info.label, &mut statement);
                statement
            }
            StmtKind::IntSwitch(e, id) => {
                let info = a.int_switch(id);
                let clauses = info.clauses.iter().map(|(value, clause)| (Scalar::Int(i64::from(*value)), *clause));
                self.switch(e, clauses, info.default, false)?
            }
            StmtKind::StringSwitch(e, id) => {
                let info = a.string_switch(id);
                let clauses = info.clauses.iter().map(|clause| (Scalar::from(&clause.tag_type), clause.clause));
                self.switch(e, clauses, info.default, true)?
            }
            StmtKind::Try(id) => {
                let info = a.try_info(id);
                let body = self.braces(info.body, 1)?;
                let handler = match info.catch {
                    Some((id, list)) => Some((self.variable(&a.ident(id)), self.braces(list, 1)?)),
                    None => None,
                };
                let finaliser = info.finally.map(|list| self.braces(list, 1)).transpose()?;
                self.b.try_(body, handler, finaliser)
            }
            StmtKind::Throw(e) => {
                let value = self.expr(e, 0)?;
                self.b.throw(value)
            }
            StmtKind::Break(label) | StmtKind::Continue(label) => {
                let id = label.map(|_| LABEL);
                let mut statement = if matches!(a.sk(s), StmtKind::Break(_)) { self.b.break_(id) } else { self.b.continue_(id) };
                self.label(label, &mut statement);
                statement
            }
        };
        self.b.stage(statement);
        Ok(())
    }
}

/// The id every label of a walk is built with.
const LABEL: u32 = 3;

fn keys(props: &[(PropName, Expr)]) -> impl ExactSizeIterator<Item = Key> {
    props.iter().enumerate().map(|(at, (key, _))| match key {
        PropName::Lit(_) => Key::Name(at as u32),
        PropName::Symbol => Key::Symbol,
        PropName::Spread => Key::Spread,
        PropName::RecordSpread => Key::RecordSpread,
    })
}

fn name<'r>(a: &'r JsArena, props: &[(PropName, Expr)], at: u32) -> &'r str {
    let PropName::Lit(name) = props[at as usize].0 else { unreachable!("a name") };
    a.text(name)
}

/// The file of `program`, through the builder.
pub(in crate::emit) fn built(
    program: &JsDepsProgram,
    resolver: &ModulePathResolver,
    directives: &[String],
    options: FileOptions,
    source_map: Option<&Options<'_>>,
) -> Result<(String, Option<String>)> {
    let p = &program.program;
    let empty = program.modules.is_empty()
        && program.side_effect.is_none()
        && p.block.is_empty()
        && p.exports.is_empty()
        && p.name_reservations.is_empty();
    let names = Names::collect(program, resolver, options.jsx_preserve)?;
    let spans = source_map.map(|m| Spans::new(m.locations.clone(), m.source));
    let allocator = Allocator::default();
    let mut walk = Walk::new(&allocator, &p.arena, &names, spans.as_ref());
    walk.b.debug = options.debug;
    walk.b.preserve = options.jsx_preserve;
    let modules: Vec<_> = program
        .modules
        .iter()
        .filter(|module| !module.dynamic_import)
        .filter_map(|module| Some((module, resolver.resolve_module_path(module)?)))
        .collect();
    let mut imports = Vec::new();
    for (module, path) in &modules {
        let (default, attributes) = match &module.kind {
            Module::External { default, import_attributes, .. } => {
                (*default, import_attributes.as_ref().map_or(&[][..], |attributes| &attributes.entries[..]))
            }
            _ => (false, &[][..]),
        };
        imports.push(Import { variable: walk.variable(&module.id), path, default, attributes });
    }
    let body = walk.block(&p.block, true)?;
    let exports: Vec<_> = p.exports.iter().map(|id| Export { variable: walk.variable(id), name: id.name() }).collect();
    let file = File {
        directives,
        header: options.header,
        commonjs: resolver.module_format() == ModuleFormat::CommonJs,
        imports: &imports,
        exports: &exports,
        side_effect: program.side_effect.as_deref(),
        empty,
    };
    let Walk { mut b, variables, .. } = walk;
    b.print(body, &file, variables.printed.iter().map(String::as_str), source_map.zip(spans.as_ref()))
}

/// What [`compare`] did in this thread.
#[derive(Clone, Default)]
struct Outcomes {
    /// Compared with today's emitter, text and source map.
    emitter: usize,
    /// Refused by today's emitter and compared with the legacy printer, text
    /// only, by the reason of the refusal.
    legacy: BTreeMap<&'static str, usize>,
    /// Refused by today's emitter, and the legacy printer's text is no
    /// JavaScript while the builder's is: the builder's texts.
    mended: BTreeMap<&'static str, Vec<String>>,
    /// Refused by the builder too, or by [`Walk`] for it.
    neither: BTreeMap<&'static str, usize>,
}

thread_local! {
    static OUTCOMES: std::cell::RefCell<Outcomes> = std::cell::RefCell::default();
}

/// Give a file of `emit::program` to the builder: the same text and the same
/// source map. A file today's emitter refuses is compared with the legacy
/// printer after `reformat`, without its source map, when the builder writes
/// it.
pub(in crate::emit) fn compare(
    program: &JsDepsProgram,
    resolver: &ModulePathResolver,
    directives: &[String],
    options: FileOptions,
    source_map: Option<&Options<'_>>,
    expected: &Result<(String, Option<String>)>,
) {
    let reason = match expected {
        Ok(expected) => {
            let actual = built(program, resolver, directives, options, source_map);
            assert_eq!(actual.as_ref(), Ok(expected), "the builder's file is not today's");
            return OUTCOMES.with_borrow_mut(|outcomes| outcomes.emitter += 1);
        }
        Err(reason) => reason.0,
    };
    match built(program, resolver, directives, options, None) {
        Ok((text, _)) => {
            let FileOptions { debug, jsx_preserve, header } = options;
            let legacy = crate::js_ir::program_printer::print_deps_program_with_directives_and_options(
                program,
                Some(resolver),
                directives,
                debug,
                jsx_preserve,
                header,
            );
            let mode = ReformatOptions { split_file: true, drop_decoration_comments: true, ..Default::default() };
            let (written, legacy) = (reformat(&text, mode), reformat(&legacy, mode));
            if written.is_ok() && legacy.is_err() {
                return OUTCOMES.with_borrow_mut(|outcomes| outcomes.mended.entry(reason).or_default().push(text));
            }
            assert_eq!(written, legacy, "{reason}: the builder's file is not the legacy printer's");
            OUTCOMES.with_borrow_mut(|outcomes| *outcomes.legacy.entry(reason).or_default() += 1);
        }
        Err(reason) => OUTCOMES.with_borrow_mut(|outcomes| *outcomes.neither.entry(reason.0).or_default() += 1),
    }
}

/// The file of `statements` in both module formats, given to [`compare`].
fn compare_statements(statements: Vec<Stmt>, a: JsArena, jsx_preserve: bool) -> [Result<(String, Option<String>)>; 2] {
    let program = JsDepsProgram { program: JsProgram::new_in(statements, vec![], a), modules: vec![], side_effect: None };
    [ModuleFormat::EsModule, ModuleFormat::CommonJs].map(|format| {
        let resolver = ModulePathResolver::from_compile_options(None, None, Some(format), None, None, None, false);
        emit(&program, &resolver, &[], FileOptions { debug: false, jsx_preserve, header: false }, None, None)
    })
}

/// The forms today's emitter refuses and the builder writes, against the
/// legacy printer.
#[test]
fn what_today_s_emitter_refuses_is_the_legacy_printer_s() {
    use crate::ident::IdentFlags;
    use crate::js_ir::arena::{Clause, FieldPos, StringClauseInfo, StringSwitchInfo};
    use crate::js_ir::{CallInfo, JsRawInfo};
    use crate::lambda::SwitchCaseTag;
    fn raw(a: &mut JsArena, code: &str, is_stmt: bool) -> Expr {
        let raw = a.raw_id(JsRawInfo { code: code.into(), is_stmt });
        a.expr(ExprKind::RawJsCode(raw))
    }
    fn var(a: &mut JsArena, name: &str) -> Expr {
        let id = a.ident_id(Ident::new(name, 0, IdentFlags::JS));
        a.expr(ExprKind::Var(id))
    }
    fn compared(statements: Vec<Stmt>, a: JsArena, preserve: bool, refused: Option<&'static str>) {
        for result in compare_statements(statements, a, preserve) {
            assert_eq!(result.err().map(|reason| reason.0), refused);
        }
        let Outcomes { emitter, legacy, mended, neither } = OUTCOMES.take();
        assert_eq!((emitter, mended, neither), (if refused.is_none() { 2 } else { 0 }, BTreeMap::new(), BTreeMap::new()));
        assert_eq!(legacy, refused.map(|reason| (reason, 2)).into_iter().collect());
    }

    // Raw JavaScript as a statement: a literal prints its comment or nothing.
    const ELISION: Option<&str> = Some("raw literal expression statement elision");
    for (code, is_stmt, refused) in [
        ("12", false, ELISION),
        ("/* c */ 12", false, ELISION),
        ("// c\n12", false, ELISION),
        ("\"text\"", false, ELISION),
        ("a + b", false, None),
        ("name", false, None),
        ("function f() {}", false, None),
        ("x => x", false, None),
        ("x();\n  y()", true, None),
    ] {
        let mut a = JsArena::default();
        let (raw, name) = (raw(&mut a, code, is_stmt), var(&mut a, "name"));
        let new = a.expr(ExprKind::New(name, None));
        let statements = vec![a.stmt(StmtKind::Exp(new)), a.stmt(StmtKind::Exp(raw)), a.stmt(StmtKind::Exp(new))];
        compared(statements, a, false, refused);
    }

    // The operator `delete`, which the lowering calls as a function.
    let mut a = JsArena::default();
    let (callee, object, field) = (var(&mut a, "delete"), var(&mut a, "object"), a.str("field"));
    let member = a.expr(ExprKind::StaticIndex(object, field, FieldPos::new(None)));
    let (args, info) = (a.expr_list(&[member]), a.call_id(CallInfo::default()));
    let call = a.expr(ExprKind::Call(callee, args, info));
    let statements = vec![a.stmt(StmtKind::Exp(call))];
    compared(statements, a, false, Some("delete call syntax"));

    // A bigint case in another radix or with separators.
    const RADIX: Option<&str> = Some("switch bigint radix");
    for (digits, refused) in [("0x1F", RADIX), ("-0x1F", RADIX), ("1_000", RADIX), ("007", None)] {
        let mut a = JsArena::default();
        let scrutinee = var(&mut a, "n");
        let clause = Clause { body: a.stmt_list(&[]), should_break: true, comment: None, source_loc: None };
        let clauses = vec![StringClauseInfo { tag_type: SwitchCaseTag::BigInt(digits.into()), clause }];
        let switch = a.string_switch_id(StringSwitchInfo { clauses, default: None });
        let statements = vec![a.stmt(StmtKind::StringSwitch(scrutinee, switch))];
        compared(statements, a, false, refused);
    }
}

/// "Forms where OCaml's program does not run" (THREE_TREES), from source: the
/// legacy printer writes OCaml's text, which does not parse, and the builder
/// writes the program that was meant.
#[test]
fn where_ocaml_writes_no_javascript_the_builder_does() {
    use crate::driver::{CompilerOptions, compile_source_to_js_with_options};
    use crate::emit::{PrinterMode, PrinterStats};
    const RANGE: &str = "range initializer sequence without cached bound";
    for (source, ocaml, expected) in [
        ("let f = (g, n) => for i in {g(); 1} to n { g() }", "let i = g(), 1;", "for (let i = (g(), 1); i <= n; ++i) {"),
        ("let f = (g, n) => for i in {g(); 9} downto 0 { n(i) }", "let i = g(), 9;", "for (let i = (g(), 9); i >= 0; --i) {"),
    ] {
        let compiled = |js_printer| {
            let options = CompilerOptions { js_printer, nopervasives: true, ..CompilerOptions::default() };
            compile_source_to_js_with_options(source, "Form.res", &options).unwrap()
        };
        let legacy = compiled(PrinterMode::Legacy);
        assert!(legacy.contains(ocaml), "{legacy}");
        OUTCOMES.take();
        let stats = std::sync::Arc::new(PrinterStats::default());
        assert_eq!(compiled(PrinterMode::Oxc(stats)), legacy, "today's emitter falls back");
        let Outcomes { emitter, legacy, mended, neither } = OUTCOMES.take();
        assert_eq!((emitter, legacy, neither), (0, BTreeMap::new(), BTreeMap::new()));
        let [text] = mended[RANGE].as_slice() else { panic!("one output: {mended:?}") };
        assert!(text.contains(expected), "{text}");
    }
}

/// The tag of an element decides between JSX and a call by how its name is
/// spelled, and by whether it is read as a member or as the tag of a variant.
#[test]
fn the_tag_of_an_element_is_that_of_today_s_emitter() {
    use crate::ident::IdentFlags;
    use crate::js_ir::arena::{FieldPos, JsxInfo};
    use crate::js_ir::ModuleId;
    for (name, component) in [("component", false), ("Component", true), ("$component", true)] {
        for (module, read) in [(false, None), (false, Some(false)), (false, Some(true)), (true, None), (true, Some(false))] {
            let mut a = JsArena::default();
            let id = Ident::new(name, 0, IdentFlags::JS);
            let mut tag = if module {
                let external = Module::External { name: "m".into(), default: false, import_attributes: None };
                let module = a.qual_id(ModuleId { id, kind: external, dynamic_import: false }, None);
                a.expr(ExprKind::Qualified(module))
            } else {
                let id = a.ident_id(id);
                a.expr(ExprKind::Var(id))
            };
            if let Some(of_variant) = read {
                let field = a.str("field");
                tag = a.expr(match of_variant {
                    true => ExprKind::CamlBlockTag(tag, field),
                    false => ExprKind::StaticIndex(tag, field, FieldPos::new(None)),
                });
            }
            let (callee, child) = (a.expr(ExprKind::Null), a.expr(ExprKind::Bool(true)));
            let (props, children) = (a.prop_list(&[]), Some(a.expr_list(&[child])));
            let element = JsxInfo { callee, tag, spread: None, props, children, key: None, multi: false, fragment: false };
            let element = a.jsx_id(element);
            let element = a.expr(ExprKind::Jsx(element));
            let statements = vec![a.stmt(StmtKind::Exp(element))];
            for result in compare_statements(statements, a, true) {
                let (text, _) = result.unwrap();
                // A member is a component whatever its object is called.
                let jsx = match read {
                    None => component,
                    Some(of_variant) => !of_variant,
                };
                assert_eq!(text.contains("</"), jsx, "{name} {module} {read:?}: {text}");
            }
        }
    }
}

/// `let self = this;` stands after the directive of a method and the empty
/// statement of a `;` that is written in it.
#[test]
fn this_stands_after_the_directive_of_a_method() {
    use crate::ident::IdentFlags;
    use crate::js_ir::arena::FunInfo;
    for directive in [None, Some("'use x'"), Some("'use x';"), Some("'use x';;")] {
        let mut a = JsArena::default();
        let this = Ident::new("self", 7, IdentFlags::NONE);
        let (params, text, read) = (a.ident_list(&[this]), directive.map(|text| a.str(text)), a.ident_id(this));
        let read = a.expr(ExprKind::Var(read));
        let new = a.expr(ExprKind::New(read, None));
        let body = [a.stmt(StmtKind::Exp(new)), a.stmt(StmtKind::Return(read))];
        let body = a.stmt_list(&body);
        let method =
            FunInfo { is_method: true, params, loop_params: None, body, return_unit: false, async_: false, directive: text };
        let method = a.fun_id(method);
        let method = a.expr(ExprKind::Fun(method));
        let new = a.expr(ExprKind::New(method, None));
        let statements = vec![a.stmt(StmtKind::Exp(new))];
        for result in compare_statements(statements, a, false) {
            let (text, _) = result.unwrap();
            assert!(text.contains("let self = this;\n"), "{directive:?}: {text}");
        }
    }
}

/// An element of every header: with and without a spread, a key and named
/// props, of every kind of name JSX can and cannot write, with no children and
/// with up to two, one of them alone or in an array, and as a fragment. JSX
/// where today's emitter writes JSX, and its text, by [`compare`].
#[test]
fn an_element_of_every_header_is_that_of_today_s_emitter() {
    use crate::js_ir::arena::JsxInfo;
    let (mut kept, mut called) = (0, 0);
    let names = [None, Some("a"), Some("\\\"Data-x\""), Some("data-x"), Some("\\\"aria-label\""), Some("a b"), Some("Symbol")];
    let children = [(None, false), (Some(0), true), (Some(0), false), (Some(1), false), (Some(1), true), (Some(2), true), (Some(2), false)];
    for header in 0..names.len() * children.len() * 16 {
        let (bits, rest) = (header % 16, header / 16);
        let (name, (count, multi)) = (names[rest % names.len()], children[rest / names.len()]);
        let mut a = JsArena::default();
        let (callee, value) = (a.expr(ExprKind::Null), a.expr(ExprKind::Bool(true)));
        let text = a.str("p");
        let tag = a.expr(ExprKind::Str(text));
        let props = match name {
            None => vec![],
            Some("Symbol") => vec![(PropName::Symbol, value)],
            Some(name) => vec![(PropName::Lit(a.str(name)), value)],
        };
        let props = a.prop_list(&props);
        let children = count.map(|count| a.expr_list(&vec![value; count]));
        let [spread, key, fragment, preserve] = [0, 1, 2, 3].map(|bit| bits & 1 << bit != 0);
        let element =
            JsxInfo { callee, tag, spread: spread.then_some(value), props, children, key: key.then_some(value), multi, fragment };
        let element = a.jsx_id(element);
        let element = a.expr(ExprKind::Jsx(element));
        let statement = a.stmt(StmtKind::Exp(element));
        for result in compare_statements(vec![statement], a, preserve) {
            match result {
                Ok((text, _)) if text.contains("null(") => called += 1,
                Ok(_) => kept += 1,
                Err(reason) => assert_eq!((name, reason.0), (Some("Symbol"), "symbol JSX key")),
            }
        }
    }
    // JSX: preserved, one of the names it can write (or none), and one of the
    // four lists of children it can hold. In two module formats.
    assert_eq!((kept, called), (2 * 5 * 4 * 8, 2 * (6 * 7 * 16 - 5 * 4 * 8)));
    let Outcomes { emitter, legacy, mended, neither } = OUTCOMES.take();
    // The builder writes the key today's emitter refuses.
    assert_eq!((emitter, legacy), (kept + called, BTreeMap::from([("symbol JSX key", 2 * 7 * 16)])));
    assert_eq!((mended, neither), (BTreeMap::new(), BTreeMap::new()));
}

/// The reasons today's emitter refuses outputs of the corpora.
const REFUSED: [&str; 10] = [
    "JSX sequence container",
    "delete call syntax",
    "raw literal expression statement elision",
    "source map: eta-reduced declaration",
    "source map: located compound expression",
    "source map: statement without start token",
    "source map: string concatenation",
    "source map: switch clause markers",
    "source map: transformed function body",
    "source map: verbatim raw JavaScript",
];
/// Those the builder refuses too: nothing is compared.
const NEITHER: [&str; 1] = ["JSX sequence container"];

/// Every source of `tests/tests` and of the runtime in three outputs: an ES
/// module with JSX kept, CommonJS (of the runtime), and an ES module with a
/// source map and JSX called. Each is compared with today's emitter, or with
/// the legacy printer (its text) where today's emitter refuses it. Needs the
/// reference build of both.
#[test]
fn the_outputs_of_the_corpora_are_those_of_the_other_printers() {
    use crate::driver::{CompilerOptions, compile_file_to_js_with_options};
    use crate::emit::{PrinterMode, PrinterStats};
    use crate::js_ir::source_map::SourceMapMode;
    use std::path::{Path, PathBuf};
    fn sources(dir: &Path, out: &mut Vec<PathBuf>) {
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                sources(&path, out);
            } else if path.extension().is_some_and(|extension| extension == "res") {
                out.push(path);
            }
        }
    }
    let run = || {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let runtime = root.join("packages/@rescript/runtime");
        let mut files = Vec::new();
        sources(&root.join("tests/tests/src"), &mut files);
        let library = std::fs::read_dir(&runtime).unwrap().map(|entry| entry.unwrap().path());
        files.extend(library.filter(|path| path.extension().is_some_and(|extension| extension == "res")));
        files.sort();
        let directories: std::collections::BTreeSet<_> = files.iter().map(|path| path.parent().unwrap().to_path_buf()).collect();
        let output = tempfile::tempdir().unwrap();
        let stats = std::sync::Arc::new(PrinterStats::default());
        let mut outputs = 0;
        for path in &files {
            let library = path.parent() == Some(runtime.as_path());
            let module = path.file_stem().unwrap().to_str().unwrap();
            // CommonJS for the runtime only: the reference build of
            // `tests/tests` has no CommonJS output its modules could require.
            for (format, preserve, map) in [
                (ModuleFormat::EsModule, true, SourceMapMode::None),
                (ModuleFormat::CommonJs, false, SourceMapMode::None),
                (ModuleFormat::EsModule, false, SourceMapMode::Hidden),
            ] {
                if format == ModuleFormat::CommonJs && !library {
                    continue;
                }
                outputs += 1;
                let options = CompilerOptions {
                    js_printer: PrinterMode::Oxc(stats.clone()),
                    runtime_path: Some(runtime.clone()),
                    include_paths: [
                        root.join("tests/tests/lib/rescript"),
                        root.join("tests/dependencies/rescript-react/lib/rescript"),
                        runtime.join("lib/rescript"),
                    ]
                    .into_iter()
                    .chain(directories.iter().cloned())
                    .collect(),
                    source_filename: Some(path.to_string_lossy().into_owned()),
                    source_map: map,
                    output_path: Some(output.path().join(module).with_extension("mjs")),
                    output_module_format: Some(format),
                    module_name: Some(format!("{}{}", module[..1].to_ascii_uppercase(), &module[1..])),
                    warning_specs: vec!["-a".into()],
                    jsx_preserve: preserve,
                    make_runtime: library,
                    nopervasives: library,
                    open_modules: if library { vec!["Pervasives".into()] } else { vec![] },
                    no_version_header: library,
                    experimental_let_unwrap: true,
                    check_div_by_zero: !library,
                    ..CompilerOptions::default()
                };
                compile_file_to_js_with_options(path, &options).unwrap_or_else(|error| panic!("{}: {error:#}", path.display()));
            }
        }
        let coverage = stats.snapshot();
        let Outcomes { emitter, legacy, mended, neither } = OUTCOMES.take();
        println!("{emitter} with today's emitter, {legacy:?} with the legacy printer, {neither:?} with neither");
        assert_eq!(emitter, coverage.supported, "every file written is compared");
        assert!(emitter > 1_000);
        // Why today's emitter refuses an output: a new reason is looked at.
        assert_eq!(coverage.unsupported.keys().copied().collect::<Vec<_>>(), REFUSED);
        assert_eq!(neither.into_keys().collect::<Vec<_>>(), NEITHER);
        assert_eq!(mended, BTreeMap::new(), "the legacy printer writes JavaScript for every program of the corpora");
        assert_eq!(coverage.unsupported.values().sum::<usize>(), outputs - emitter);
    };
    std::thread::Builder::new().stack_size(64 << 20).spawn(run).unwrap().join().unwrap();
}
