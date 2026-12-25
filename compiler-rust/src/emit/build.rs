//! The walk of the JS IR into the builder (THREE_TREES 11.4, "The opt-in
//! printer on the builder"): one constructor per node, from the leaves up, as
//! the node is given. Every decision of the printed form is the builder's or
//! the seal's; the text around the tree is `emit/program.rs`.
use super::builder::{Builder, J, List, Mark, S, recycle, var};
use super::builder_jsx::Element;
use super::builder_program::{Bound, Case, fun};
use super::builder_equal::Shared;
use super::builder_seal::Unit;
use super::builder_shape::{Key, Scalar};
use super::naming::Names;
use super::sourcemap::Spans;
use super::{Unsupported, walk};
use crate::name::Name;
use crate::js_ir::arena::{CallId, Clause, Expr, ExprKind, ExprList, FunId, JsArena, JsxId, PropList, PropName, RestId, Stmt, StmtKind, StmtList, StrId, TagId};
use crate::js_ir::op::{BinOp, MutableFlag};
use crate::js_ir::{CallArity, CallKind, printer};
use crate::lambda::TagInfo;

type Result<T> = std::result::Result<T, Unsupported>;

/// What the seal asks of the calls, blocks, functions and labels of a unit,
/// each by the id its constructor was given.
#[derive(Default)]
pub(super) struct Facts<'r> {
    labels: Vec<&'r str>,
    calls: Vec<CallId>,
    blocks: Vec<BlockFacts>,
    functions: Vec<Header>,
    keys: Vec<PropList>,
    fields: Vec<RestId>,
    json: Vec<StrId>,
    comments: Vec<StrId>,
    switches: Vec<Stmt>,
}

#[derive(Clone, Copy)]
struct BlockFacts {
    tag: TagId,
    mutability: MutableFlag,
    /// A list cell.
    cons: bool,
}

/// The header of a function literal.
#[derive(Clone, Copy)]
pub(super) struct Header {
    pub source: FunId,
    /// The variable of a method's first parameter when its body reads it.
    pub this: Option<u32>,
}

/// The `aux` of an array or block literal. O(1).
pub(super) fn mutability_of(flag: MutableFlag) -> u8 {
    match flag {
        MutableFlag::Immutable => 0,
        MutableFlag::Mutable => 1,
        MutableFlag::NA => 2,
    }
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
    fn call(&mut self, info: CallId) -> u32 {
        next(&mut self.calls, info)
    }
    fn block(&mut self, a: &JsArena, items: ExprList, mutability: MutableFlag, tag: TagId) -> u32 {
        let cons = a.exprs(items).len() == 2 && matches!(a.tag(tag), TagInfo::Constructor(c) if c.name == "::");
        next(&mut self.blocks, BlockFacts { tag, mutability, cons })
    }
    pub(super) fn function(&mut self, header: Header) -> u32 {
        next(&mut self.functions, header)
    }
    fn keys(&mut self, keys: PropList) -> u32 {
        next(&mut self.keys, keys)
    }
    fn fields(&mut self, fields: RestId) -> u32 {
        next(&mut self.fields, fields)
    }
    fn json(&mut self, text: StrId) -> u32 {
        next(&mut self.json, text)
    }
    fn comment(&mut self, comment: StrId) -> u32 {
        next(&mut self.comments, comment)
    }
    fn switch(&mut self, switch: Stmt) -> u32 {
        next(&mut self.switches, switch)
    }
    /// The same facts without any, over the same storage. O(1).
    pub(super) fn emptied<'s>(mut self) -> Facts<'s> {
        self.calls.clear();
        self.blocks.clear();
        self.functions.clear();
        self.keys.clear();
        self.fields.clear();
        self.json.clear();
        self.comments.clear();
        self.switches.clear();
        Facts { labels: recycle(self.labels), ..self }
    }
}

/// The facts of a unit and its names, which the seal reads.
pub(super) struct Printed<'u, 'r> {
    pub a: &'r JsArena,
    pub facts: &'u Facts<'r>,
    pub names: &'u Names,
    /// With a source map.
    pub spans: Option<&'u Spans>,
}

impl Unit for Printed<'_, '_> {
    fn name(&self, variable: u32) -> &str {
        self.names.name(variable)
    }
    fn label(&self, label: u32) -> &str {
        self.facts.labels[label as usize]
    }
    fn is_full_call(&self, info: u32) -> bool {
        let info = self.a.call_info(self.facts.calls[info as usize]);
        matches!(info.kind, CallKind::MlCall | CallKind::BuiltinRuntime) && info.arity == CallArity::Full
    }
    fn this(&self, header: u32) -> Option<u32> {
        self.facts.functions[header as usize].this
    }
    fn is_cons(&self, info: u32) -> bool {
        self.facts.blocks[info as usize].cons
    }
    fn is_one_position(&self, left: oxc_span::Span, right: oxc_span::Span) -> bool {
        left == right || self.spans.is_some_and(|spans| spans.is_one(left, right))
    }
    fn is_one(&self, what: Shared, left: u32, right: u32) -> bool {
        let Self { a, facts, .. } = self;
        let (l, r) = (left as usize, right as usize);
        match what {
            Shared::Call => a.call_info(facts.calls[l]).kind == a.call_info(facts.calls[r]).kind,
            Shared::Tag => {
                let (l, r) = (facts.blocks[l], facts.blocks[r]);
                l.mutability == r.mutability && a.tag(l.tag) == a.tag(r.tag)
            }
            Shared::This => {
                let this = |at: usize| a.ident_slice(a.fun(facts.functions[at].source).params)[0];
                this(l) == this(r)
            }
            Shared::Keys => {
                let (l, r) = (a.props(facts.keys[l]), a.props(facts.keys[r]));
                l.len() == r.len() && l.iter().zip(r).all(|((l, _), (r, _))| crate::js_ir::equal::same_key(a, *l, *r))
            }
            Shared::Fields => {
                let labels = |at: usize| a.rest(facts.fields[at]).iter().map(|field| &field.label);
                labels(l).eq(labels(r))
            }
            Shared::Json => a.text(facts.json[l]) == a.text(facts.json[r]),
            Shared::Comment => a.text(facts.comments[l]) == a.text(facts.comments[r]),
            Shared::Clauses => {
                let comment = |at: usize, clause: usize| {
                    let clause = match a.sk(facts.switches[at]) {
                        StmtKind::IntSwitch(_, info) => a.int_switch(info).clauses.get(clause).map(|clause| clause.1),
                        StmtKind::StringSwitch(_, info) => a.string_switch(info).clauses.get(clause).map(|clause| clause.clause),
                        _ => unreachable!("a switch"),
                    };
                    clause.map(|clause| clause.comment.map(|comment| a.text(comment)))
                };
                (0..).map(|clause| (comment(l, clause), comment(r, clause))).take_while(|pair| pair.0.is_some()).all(|(l, r)| l == r)
            }
        }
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
        let value = self.bare(e)?;
        self.located(value, e)
    }

    fn located(&mut self, mut value: J<'a>, e: Expr) -> Result<J<'a>> {
        if let Some(spans) = self.spans
            && spans.is_located(self.a.expr_loc(e))
        {
            self.b.locate(&mut value, spans.span(self.a.expr_loc(e))?);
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

    fn bin(&mut self, op: BinOp, l: Expr, r: Expr) -> Result<J<'a>> {
        let (l, r) = (self.expr(l)?, self.expr(r)?);
        Ok(self.b.bin(op, l, r))
    }

    /// A chain of string concatenations of any depth, without recursion on the
    /// native stack. One step per node of the chain.
    fn string_append(&mut self, root: Expr) -> Result<J<'a>> {
        let start = self.chain.len();
        self.chain.push((root, false));
        while self.chain.len() > start
            && let Some((e, finish)) = self.chain.pop()
        {
            let value = match walk::string_children(self.a, e) {
                Some(_) if finish => {
                    let right = self.values.pop().expect("the right part");
                    let left = self.values.pop().expect("the left part");
                    let value = self.b.str_append(left, right);
                    // The root is given its position by the caller.
                    if e == root { value } else { self.located(value, e)? }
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
            ExprKind::Number(n) => {
                let number = self.b.number(a.number(n));
                match a.expr_cold(e).comment {
                    Some(comment) => self.b.commented(number, self.facts.comment(comment)),
                    None => number,
                }
            }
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
                let info = self.facts.call(info);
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
                self.b.array(mark, mutability_of(mutability))
            }
            ExprKind::Object(props) => {
                let info = self.facts.keys(props);
                let props = a.props(props);
                let mark = self.operands(props.iter().map(|(_, value)| *value))?;
                self.b.object(mark, keys(props), |at| name(a, props, at), info)
            }
            ExprKind::Fun(f) => self.function(f)?,
            ExprKind::Await(e) => {
                let value = self.expr(e)?;
                self.b.await_(value)
            }
            ExprKind::OptionalBlock(value, identity) => {
                let value = self.expr(value)?;
                // Not named by the pass: the legacy printer writes this text.
                let module = (!identity).then(|| self.names.unbound(Some(Name::new("Primitive_option"))));
                self.b.optional(value, module)
            }
            ExprKind::CamlBlock(items, mutability, tag) => {
                let info = self.facts.block(a, items, mutability, tag);
                let mark = self.operands(a.exprs(items).iter().copied())?;
                self.b.block_literal(mark, a.tag(tag), info, mutability_of(mutability))
            }
            ExprKind::RawJsCode(id) => {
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
            ExprKind::JsonLiteral(source) => self.b.json(a.text(source), self.facts.json(source)),
            ExprKind::FlatCall(callee, args) => {
                let (callee, args) = (self.expr(callee)?, self.expr(args)?);
                self.b.flat_call(callee, args)
            }
            ExprKind::Spread(_) => unreachable!("the lowering makes a spread as an element or an argument"),
            ExprKind::RecordRest(fields, source) => {
                let (info, source) = (self.facts.fields(fields), self.expr(source)?);
                self.b.record_rest(source, a.rest(fields).iter().map(|field| field.label.as_str()), info)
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
        let info = self.facts.keys(jsx.props);
        Ok(self.b.jsx(callee, mark, element, keys(props), |at| name(a, props, at), info))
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
        let header = self.facts.function(Header { source: f, this });
        let parameters = parameters.iter().map(|id| self.names.variable(id));
        Ok(self.b.function(header, parameters, form, directive, body))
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
            self.b.locate_statement(&mut statement, spans.span(self.a.stmt_loc(s))?);
        }
        Ok(statement)
    }

    fn label(&mut self, label: Option<StrId>) -> Option<u32> {
        Some(self.facts.label(self.a.text(label?)))
    }

    /// The `switch` statement of `count` clauses, `clause` one by its index. One step per
    /// clause beside what is in it.
    fn switch<'t>(
        &mut self,
        scrutinee: Expr,
        count: usize,
        clause: impl Fn(usize) -> (Scalar<'t>, Clause),
        default: Option<StmtList>,
        (switch, string): (Stmt, bool),
    ) -> Result<S<'a>> {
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
        let mut statement = self.b.switch(scrutinee, cases, actions, self.facts.switch(switch), string);
        if let Some(spans) = self.spans {
            for at in 0..count {
                self.b.locate_clause(&mut statement, at, spans.span(clause(at).1.source_loc)?);
            }
        }
        Ok(statement)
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
                        self.b.for_range_existing(label, target, bound, body)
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
                self.switch(e, info.clauses.len(), clause, info.default, (s, false))?
            }
            StmtKind::StringSwitch(e, id) => {
                let info = a.string_switch(id);
                let clause = |at: usize| (Scalar::from(&info.clauses[at].tag_type), info.clauses[at].clause);
                self.switch(e, info.clauses.len(), clause, info.default, (s, true))?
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
