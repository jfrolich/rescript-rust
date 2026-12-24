//! The walk of the JS IR into the builder (THREE_TREES 11.4, "T6f: the opt-in
//! printer on the builder"): one constructor per node, from the leaves up, as
//! the node is given. Every decision of the printed form is the builder's or
//! the seal's; the text around the tree is `emit/program.rs`.
use super::builder::{Builder, J, Kind, List, Mark, S, recycle, var};
use super::builder_jsx::Element;
use super::builder_program::{Bound, Case, fun};
use super::builder_seal::Unit;
use super::builder_shape::{Key, Scalar};
use super::naming::Names;
use super::sourcemap::Spans;
use super::{Unsupported, walk};
use crate::js_ir::arena::{Clause, Expr, ExprKind, FunId, JsArena, JsxId, PropName, Stmt, StmtKind, StmtList, StrId};
use crate::js_ir::op::{BinOp, MutableFlag};
use crate::js_ir::{CallArity, CallInfo, CallKind, printer};
use crate::lambda::TagInfo;

type Result<T> = std::result::Result<T, Unsupported>;

/// What the seal asks of the calls, blocks, functions and labels of a unit,
/// each by the id its constructor was given.
#[derive(Default)]
pub(super) struct Facts<'r> {
    labels: Vec<&'r str>,
    full_calls: Vec<bool>,
    list_cells: Vec<bool>,
    /// The variable of a method's first parameter when its body reads it, by
    /// the header of the literal.
    this: Vec<Option<u32>>,
}

/// Room in `ids` for `value`, and its index. O(1).
fn next<T>(ids: &mut Vec<T>, value: T) -> u32 {
    ids.push(value);
    ids.len() as u32 - 1
}

impl<'r> Facts<'r> {
    pub(super) fn label(&mut self, label: &'r str) -> u32 {
        next(&mut self.labels, label)
    }
    fn call(&mut self, info: &CallInfo) -> u32 {
        let full = matches!(info.kind, CallKind::MlCall | CallKind::BuiltinRuntime) && info.arity == CallArity::Full;
        next(&mut self.full_calls, full)
    }
    fn block(&mut self, tag: &TagInfo, count: usize) -> u32 {
        next(&mut self.list_cells, count == 2 && matches!(tag, TagInfo::Constructor(c) if c.name == "::"))
    }
    pub(super) fn function(&mut self, this: Option<u32>) -> u32 {
        next(&mut self.this, this)
    }
    /// The same facts without any, over the same storage. O(1).
    pub(super) fn emptied<'s>(mut self) -> Facts<'s> {
        self.full_calls.clear();
        self.list_cells.clear();
        self.this.clear();
        Facts { labels: recycle(self.labels), full_calls: self.full_calls, list_cells: self.list_cells, this: self.this }
    }
}

/// The facts of a unit and its names, which the seal reads.
pub(super) struct Printed<'u, 'r> {
    pub facts: &'u Facts<'r>,
    pub names: &'u Names,
}

impl Unit for Printed<'_, '_> {
    fn name(&self, variable: u32) -> &str {
        self.names.name(variable)
    }
    fn label(&self, label: u32) -> &str {
        self.facts.labels[label as usize]
    }
    fn is_full_call(&self, info: u32) -> bool {
        self.facts.full_calls[info as usize]
    }
    fn this(&self, header: u32) -> Option<u32> {
        self.facts.this[header as usize]
    }
    fn is_cons(&self, info: u32) -> bool {
        self.facts.list_cells[info as usize]
    }
}

/// The walk of one unit. The stacks are empty between expressions and kept
/// between units.
pub(super) struct Build<'u, 'a, 'r> {
    pub b: &'u mut Builder<'a>,
    pub a: &'r JsArena,
    pub names: &'u mut Names,
    pub facts: &'u mut Facts<'r>,
    pub spans: Option<&'u Spans>,
    /// The nodes of string chains still to read, and whether their parts are.
    pub chain: Vec<(Expr, bool)>,
    /// The parts of those chains that are built.
    pub values: Vec<J<'a>>,
}

impl<'a, 'r> Build<'_, 'a, 'r> {
    /// The expression `e` with its position in the source map. The walk recurses
    /// on the nesting of the tree, as the naming pass before it and
    /// `oxc_codegen` after it do.
    fn expr(&mut self, e: Expr) -> Result<J<'a>> {
        let mut value = self.bare(e)?;
        if let Some(spans) = self.spans
            && spans.is_located(self.a.expr_loc(e))
        {
            self.b.locate(&mut value, spans.span(self.a.expr_loc(e))?)?;
        }
        Ok(value)
    }

    /// The values of `list` as the operands of the next constructor. One step
    /// per value.
    fn operands(&mut self, list: impl IntoIterator<Item = Expr>) -> Result<Mark> {
        let mark = self.b.mark();
        for e in list {
            let value = if let ExprKind::Spread(inner) = self.a.ek(e) {
                let value = self.expr(inner)?;
                self.b.spread(value)
            } else {
                self.expr(e)?
            };
            self.b.push(value);
        }
        Ok(mark)
    }

    /// Two strict nullish tests of one name are given as two: the naming pass
    /// meets the name once, and the seal prints one test.
    fn bin(&mut self, op: BinOp, l: Expr, r: Expr) -> Result<J<'a>> {
        if let Some(target) = walk::nullish_target(self.a, op, l, r)? {
            let kept = self.expr(target)?;
            if !matches!(kept.row.kind, Kind::Var | Kind::Qualified) {
                // Two uses of one node, which the lowering does not make.
                return Ok(self.b.is_nullish(kept));
            }
            // The spans of the two tests go with them.
            let spans = self.spans.take();
            let dropped = self.expr(target)?;
            self.spans = spans;
            let (null, undefined) = (self.b.null(), self.b.undefined(false));
            let left = self.b.bin(BinOp::EqEqEq, kept, null);
            let right = self.b.bin(BinOp::EqEqEq, dropped, undefined);
            return Ok(self.b.bin(op, left, right));
        }
        let (l, r) = (self.expr(l)?, self.expr(r)?);
        Ok(self.b.bin(op, l, r))
    }

    /// A chain of string concatenations of any depth, without recursion on the
    /// native stack. One step per node of the chain.
    fn string_append(&mut self, root: Expr) -> Result<J<'a>> {
        if self.spans.is_some() {
            return Err(Unsupported("source map: string concatenation"));
        }
        let start = self.chain.len();
        self.chain.push((root, false));
        while self.chain.len() > start
            && let Some((e, finish)) = self.chain.pop()
        {
            walk::expression_comment(self.a, e)?;
            let value = match walk::string_children(self.a, e) {
                Some(_) if finish => {
                    let right = self.values.pop().expect("the right part");
                    let left = self.values.pop().expect("the left part");
                    self.b.str_append(left, right)
                }
                Some((l, r)) => {
                    self.chain.extend([(e, true), (r, false), (l, false)]);
                    continue;
                }
                None => self.expr(e)?,
            };
            self.values.push(value);
        }
        Ok(self.values.pop().expect("the value of the chain"))
    }

    fn bare(&mut self, e: Expr) -> Result<J<'a>> {
        let a = self.a;
        walk::expression_comment(a, e)?;
        Ok(match a.ek(e) {
            ExprKind::Var(id) => {
                let id = a.ident(id);
                let variable = self.names.variable(&id);
                let operator = if printer::is_operator_name(a, e) { var::OPERATOR } else { 0 };
                let known = operator | if id.is_js() { var::GLOBAL } else { 0 };
                self.b.reference(variable, known)
            }
            ExprKind::Qualified(q) => {
                let (module, member) = a.qual(q);
                let variable = self.names.variable(&module.id);
                self.b.qualified(variable, &module.kind, member, 0)
            }
            ExprKind::Number(n) => self.b.number(a.number(n)),
            ExprKind::Str(s) => self.b.string(a.text(s), 0),
            ExprKind::Bool(value) => self.b.boolean(value),
            ExprKind::Null => self.b.null(),
            ExprKind::Undefined { is_unit } => self.b.undefined(is_unit),
            ExprKind::Bin(op, l, r) => self.bin(op, l, r)?,
            ExprKind::StringAppend(..) => self.string_append(e)?,
            ExprKind::In(l, r) => {
                let (l, r) = (self.expr(l)?, self.expr(r)?);
                self.b.in_(l, r)
            }
            ExprKind::IsNullOrUndefined(e) => {
                let value = self.expr(e)?;
                self.b.is_nullish(value)
            }
            ExprKind::JsNot(e) => {
                let value = self.expr(e)?;
                self.b.not(value)
            }
            ExprKind::JsBnot(e) => {
                let value = self.expr(e)?;
                self.b.bnot(value)
            }
            ExprKind::Typeof(e) => {
                let value = self.expr(e)?;
                self.b.typeof_(value)
            }
            ExprKind::Cond(test, yes, no) => {
                let (test, yes, no) = (self.expr(test)?, self.expr(yes)?, self.expr(no)?);
                self.b.cond(test, yes, no)
            }
            ExprKind::Seq(first, second) => {
                let (first, second) = (self.expr(first)?, self.expr(second)?);
                self.b.seq(first, second)
            }
            ExprKind::Call(callee, args, info) => {
                let info = self.facts.call(a.call_info(info));
                let callee = self.expr(callee)?;
                let mark = self.operands(a.exprs(args).iter().copied())?;
                self.b.call(callee, mark, info, walk::pure_call(a, e))
            }
            ExprKind::New(callee, args) => {
                let callee = self.expr(callee)?;
                let mark = self.operands(args.map_or(&[][..], |args| a.exprs(args)).iter().copied())?;
                self.b.new_(callee, mark)
            }
            ExprKind::StaticIndex(object, name, position) => {
                let object = self.expr(object)?;
                self.b.dot(object, a.text(name), position.get().map(|p| p as u32), false)
            }
            ExprKind::CamlBlockTag(object, name) => {
                let object = self.expr(object)?;
                self.b.dot(object, a.text(name), None, true)
            }
            ExprKind::Length(value, _) => {
                let value = self.expr(value)?;
                self.b.length(value)
            }
            ExprKind::ArrayIndex(object, index) => {
                let (object, index) = (self.expr(object)?, self.expr(index)?);
                self.b.index(object, index)
            }
            ExprKind::Array(items, mutability) => {
                let mark = self.operands(a.exprs(items).iter().copied())?;
                self.b.array(mark, u8::from(mutability == MutableFlag::Mutable))
            }
            ExprKind::Object(props) => {
                let props = a.props(props);
                let mark = self.operands(props.iter().map(|(_, value)| *value))?;
                self.b.object(mark, keys(props), |at| name(a, props, at), 0)
            }
            ExprKind::Fun(f) => self.function(f)?,
            ExprKind::Await(e) => {
                let value = self.expr(e)?;
                self.b.await_(value)
            }
            ExprKind::OptionalBlock(value, identity) => {
                let value = self.expr(value)?;
                self.b.optional(value, identity)
            }
            ExprKind::CamlBlock(items, mutability, tag) => {
                let tag = a.tag(tag);
                let info = self.facts.block(tag, a.exprs(items).len());
                let mark = self.operands(a.exprs(items).iter().copied())?;
                self.b.block_literal(mark, tag, info, u8::from(mutability == MutableFlag::Mutable))
            }
            ExprKind::RawJsCode(id) => {
                if self.spans.is_some() {
                    return Err(Unsupported("source map: verbatim raw JavaScript"));
                }
                let info = a.raw(id);
                let variable = self.names.unbound(None);
                self.b.raw(&info.code, 0, info.is_stmt, variable)
            }
            ExprKind::Jsx(id) => self.jsx(id)?,
            ExprKind::TemplateLiteral(segment) => {
                let mark = self.b.mark();
                self.b.template(std::iter::once(a.template(segment).source()), mark, 0)
            }
            ExprKind::InterpolatedTemplate(segments, values) => {
                let mark = self.operands(a.exprs(values).iter().copied())?;
                self.b.template(a.segments(segments).iter().map(|s| s.source()), mark, 0)
            }
            ExprKind::TaggedTemplate(tag, strings, values) => {
                let tag = self.expr(tag)?;
                let mark = self.operands(a.exprs(values).iter().copied())?;
                self.b.tagged(tag, a.tagged(strings).iter().map(|s| s.as_str()), mark, 0)
            }
            ExprKind::JsonLiteral(source) => self.b.json(a.text(source), 0),
            ExprKind::FlatCall(callee, args) => {
                let (callee, args) = (self.expr(callee)?, self.expr(args)?);
                self.b.flat_call(callee, args)
            }
            ExprKind::Spread(_) => unreachable!("the lowering makes a spread as an element or an argument"),
            ExprKind::RecordRest(fields, source) => {
                let source = self.expr(source)?;
                self.b.record_rest(source, a.rest(fields).iter().map(|field| field.label.as_str()), 0)
            }
        })
    }

    fn jsx(&mut self, id: JsxId) -> Result<J<'a>> {
        let a = self.a;
        let jsx = a.jsx(id);
        let props = a.props(jsx.props);
        let children = jsx.children.map(|children| a.exprs(children));
        let callee = self.expr(jsx.callee)?;
        let values = props.iter().map(|(_, value)| *value);
        let children_list = children.unwrap_or(&[]).iter().copied();
        let mark = self.operands([jsx.tag].into_iter().chain(jsx.spread).chain(values).chain(children_list).chain(jsx.key))?;
        let element = Element {
            children: children.map(|children| children.len() as u32),
            spread: jsx.spread.is_some(),
            key: jsx.key.is_some(),
            multi: jsx.multi,
            fragment: jsx.fragment,
        };
        Ok(self.b.jsx(callee, mark, element, keys(props), |at| name(a, props, at), 0))
    }

    fn function(&mut self, f: FunId) -> Result<J<'a>> {
        let info = self.a.fun(f);
        let body = self.block(self.a.stmts(info.body))?;
        let mut form = 0;
        for (is, bit) in [(info.is_method, fun::METHOD), (info.async_, fun::ASYNC), (info.return_unit, fun::RETURN_UNIT)] {
            form |= if is { bit } else { 0 };
        }
        let directive = info.directive.map(|directive| self.a.text(directive));
        let parameters = self.a.ident_slice(info.params);
        let this = (info.is_method && self.names.method_this_used(f)).then(|| self.names.variable(&parameters[0]));
        let header = self.facts.function(this);
        let parameters = parameters.iter().map(|id| self.names.variable(id));
        self.b.function(header, parameters, form, directive, body)
    }

    /// The statements of `block`. One step per statement beside what is in it.
    pub(super) fn block(&mut self, block: &[Stmt]) -> Result<List> {
        let mark = self.b.stage_mark();
        for s in block {
            let statement = self.statement(*s)?;
            self.b.stage(statement);
        }
        Ok(self.b.list(mark))
    }

    fn list(&mut self, list: StmtList) -> Result<List> {
        self.block(self.a.stmts(list))
    }

    fn statement(&mut self, s: Stmt) -> Result<S<'a>> {
        if self.a.stmt_comment(s).is_some() {
            return Err(Unsupported("statement comment"));
        }
        let mut statement = self.bare_statement(s)?;
        if let Some(spans) = self.spans
            && spans.is_located(self.a.stmt_loc(s))
        {
            self.b.locate_statement(&mut statement, spans.span(self.a.stmt_loc(s))?)?;
        }
        Ok(statement)
    }

    fn label(&mut self, label: Option<StrId>) -> Option<u32> {
        Some(self.facts.label(self.a.text(label?)))
    }

    /// A `switch` of `count` clauses, `clause` one by its index. One step per
    /// clause beside what is in it.
    fn switch<'t>(
        &mut self,
        scrutinee: Expr,
        count: usize,
        clause: impl Fn(usize) -> (Scalar<'t>, Clause),
        default: Option<StmtList>,
        string: bool,
    ) -> Result<S<'a>> {
        if self.spans.is_some_and(|spans| (0..count).any(|at| spans.is_located(clause(at).1.source_loc))) {
            return Err(Unsupported("source map: switch clause markers"));
        }
        let scrutinee = self.expr(scrutinee)?;
        let mark = self.b.stage_mark();
        for list in (0..count).map(|at| clause(at).1.body).chain(default) {
            let body = self.list(list)?;
            let action = self.b.block(body);
            self.b.stage(action);
        }
        let actions = self.b.list(mark);
        let cases = (0..actions.len()).map(|at| match at < count {
            true => {
                let (test, clause) = clause(at);
                Case { test: Some(test), breaks: clause.should_break }
            }
            false => Case { test: None, breaks: false },
        });
        Ok(self.b.switch(scrutinee, cases, actions, 0, string))
    }

    fn bare_statement(&mut self, s: Stmt) -> Result<S<'a>> {
        let a = self.a;
        Ok(match a.sk(s) {
            StmtKind::Block(list) => {
                let list = self.list(list)?;
                self.b.block(list)
            }
            StmtKind::Variable(v) => {
                let decl = a.var(v);
                let variable = self.names.variable(&decl.ident);
                let kind = (decl.ident_info.used_stats as u8) << 2;
                if let Some((fields, source)) = walk::rest_declaration(a, decl) {
                    let source = self.expr(source)?;
                    let names = &mut *self.names;
                    let fields = a.rest(fields).iter().map(|field| (field.label.as_str(), field.ident.as_ref().map(|id| names.variable(id))));
                    return Ok(self.b.rest(variable, kind, fields, source));
                }
                let value = decl.value.map(|e| self.expr(e)).transpose()?;
                self.b.declare(variable, kind, value)
            }
            StmtKind::Exp(e) => {
                let value = self.expr(e)?;
                self.b.exp(value)
            }
            StmtKind::Return(e) => {
                let value = self.expr(e)?;
                self.b.return_(value)
            }
            StmtKind::If(test, yes, no) => {
                let (test, yes, no) = (self.expr(test)?, self.list(yes)?, self.list(no)?);
                self.b.if_(test, yes, no)
            }
            StmtKind::Debugger => self.b.debugger(),
            StmtKind::While(label, test, body) => {
                let (label, test, body) = (self.label(label), self.expr(test)?, self.list(body)?);
                self.b.while_(label, test, body)
            }
            StmtKind::ForRange(id) => {
                let info = a.for_range(id);
                let variable = self.names.variable(&a.ident(info.ident));
                let init = info.init.map(|e| self.expr(e)).transpose()?;
                let end = self.expr(info.end)?;
                // The builder says whether the loop has it; the naming pass named
                // it then, if the loop is printed.
                let finish = self.names.finish(s);
                let finish = self.names.unbound(finish);
                let body = self.list(info.body)?;
                let bound = Bound { end, direction: info.direction, finish };
                let label = self.label(info.label);
                match init {
                    Some(init) => self.b.for_range(label, variable, Some(init), bound, body),
                    None => {
                        let target = self.b.reference(variable, var::ASSIGNED);
                        self.b.for_range_existing(label, target, bound, body)?
                    }
                }
            }
            StmtKind::ForOf(id) | StmtKind::ForAwaitOf(id) => {
                let info = a.for_of(id);
                let variable = self.names.variable(&a.ident(info.ident));
                let iterable = self.expr(info.iterable)?;
                let body = self.list(info.body)?;
                let awaited = matches!(a.sk(s), StmtKind::ForAwaitOf(_));
                let label = self.label(info.label);
                self.b.for_of(label, variable, iterable, body, awaited)
            }
            StmtKind::IntSwitch(e, id) => {
                let info = a.int_switch(id);
                let clause = |at: usize| (Scalar::Int(i64::from(info.clauses[at].0)), info.clauses[at].1);
                self.switch(e, info.clauses.len(), clause, info.default, false)?
            }
            StmtKind::StringSwitch(e, id) => {
                let info = a.string_switch(id);
                let clause = |at: usize| (Scalar::from(&info.clauses[at].tag_type), info.clauses[at].clause);
                self.switch(e, info.clauses.len(), clause, info.default, true)?
            }
            StmtKind::Try(id) => {
                let info = a.try_info(id);
                let body = self.list(info.body)?;
                let handler = match info.catch {
                    Some((id, list)) => Some((self.names.variable(&a.ident(id)), self.list(list)?)),
                    None => None,
                };
                let finaliser = info.finally.map(|list| self.list(list)).transpose()?;
                self.b.try_(body, handler, finaliser)
            }
            StmtKind::Throw(e) => {
                let value = self.expr(e)?;
                self.b.throw(value)
            }
            StmtKind::Break(label) => {
                let label = self.label(label);
                self.b.break_(label)
            }
            StmtKind::Continue(label) => {
                let label = self.label(label);
                self.b.continue_(label)
            }
        })
    }
}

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

#[cfg(test)]
#[path = "build_tests.rs"]
pub(in crate::emit) mod tests;
