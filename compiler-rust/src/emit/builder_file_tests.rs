//! The file of a unit, against `emit::program` and the legacy printer
//! (THREE_TREES 11.4, "T6d: statements, functions, JSX and the program").
//!
//! [`Walk`] builds a program of JS IR through the constructors of the builder,
//! from the leaves up: one call per node, as it is given. The print forms are
//! the seal's, `emit/builder_seal.rs`, which [`built`] runs. `emit::program::emit` gives every file of a unit test
//! to [`compare`], written or refused, so each oracle test of `emit/` is a
//! test of the builder too.
use super::super::builder::{Builder, J, Kind, List, Mark, S, var};
use super::super::builder_jsx::Element;
use super::super::builder_program::{Bound, Case, fun};
use super::super::builder_copy::{Fresh, Released};
use super::super::builder_seal::{Unit, is_operator_name};
use super::super::builder_shape::{Key, Scalar};
use super::super::naming::Names;
use super::super::program::{FileOptions, emit};
use super::super::sourcemap::{Options, Spans};
use super::super::{Unsupported, walk};
use super::{Export, File, Import};
use crate::ident::Ident;
use crate::lambda::TagInfo;
use crate::js_ir::arena::{Expr, ExprKind, FunId, JsArena, JsDepsProgram, JsProgram, JsxId, PropName, Stmt, StmtKind, StmtList, StrId};
use crate::js_ir::op::{BinOp, Kind as Module, MutableFlag};
use crate::js_ir::{CallArity, CallKind, ModuleFormat, ModulePathResolver};
use ahash::AHashMap;
use js_reformat::{ReformatOptions, reformat};
use oxc_allocator::Allocator;
use std::collections::BTreeMap;

type Result<T> = std::result::Result<T, Unsupported>;

/// What a walk made for the seal to read, each by its index.
#[derive(Default)]
struct Tables<'r> {
    index: AHashMap<Ident, u32>,
    printed: Vec<String>,
    labels: Vec<&'r str>,
    full_calls: Vec<bool>,
    list_cells: Vec<bool>,
    /// By header.
    this: Vec<Option<u32>>,
    /// The variables a copy made its own of.
    asked: Vec<u32>,
}

impl Tables<'_> {
    fn add(&mut self, printed: &str) -> u32 {
        self.printed.push(printed.into());
        self.printed.len() as u32 - 1
    }
}

impl Unit for Tables<'_> {
    fn name(&self, variable: u32) -> &str {
        &self.printed[variable as usize]
    }
    fn label(&self, label: u32) -> &str {
        self.labels[label as usize]
    }
    fn is_full_call(&self, info: u32) -> bool {
        self.full_calls[info as usize]
    }
    fn this(&self, header: u32) -> Option<u32> {
        self.this[header as usize]
    }
    fn is_cons(&self, info: u32) -> bool {
        self.list_cells[info as usize]
    }
}

pub(crate) struct Walk<'a, 'r> {
    pub b: Builder<'a>,
    a: &'r JsArena,
    names: &'r Names,
    tables: Tables<'r>,
    spans: Option<&'r Spans>,
}

impl<'a, 'r> Walk<'a, 'r> {
    fn new(allocator: &'a Allocator, a: &'r JsArena, names: &'r Names, spans: Option<&'r Spans>) -> Self {
        Walk { b: Builder::new(allocator), a, names, tables: Tables::default(), spans }
    }

    /// A variable that is not printed has no name.
    fn variable(&mut self, id: &Ident) -> u32 {
        if let Some(index) = self.tables.index.get(id) {
            return *index;
        }
        let index = self.tables.add(if self.names.is_named(id) { self.names.get(id) } else { "" });
        self.tables.index.insert(*id, index);
        index
    }

    fn expr(&mut self, e: Expr) -> Result<J<'a>> {
        let mut value = self.bare(e)?;
        if let Some(spans) = self.spans
            && spans.is_located(self.a.expr_loc(e))
        {
            self.b.locate(&mut value, spans.span(self.a.expr_loc(e))?)?;
        }
        Ok(value)
    }

    /// The values of `list` as the operands of the next constructor.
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
            let left = self.b.bin(BinOp::EqEqEq, kept, null)?;
            let right = self.b.bin(BinOp::EqEqEq, dropped, undefined)?;
            return self.b.bin(op, left, right);
        }
        if op == BinOp::Eq {
            walk::assignment_target(self.a, l)?;
        }
        let (l, r) = (self.expr(l)?, self.expr(r)?);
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
                None => values.push(self.expr(e)?),
            }
        }
        Ok(values.pop().unwrap())
    }

    fn bare(&mut self, e: Expr) -> Result<J<'a>> {
        let a = self.a;
        walk::expression_comment(a, e)?;
        Ok(match a.ek(e) {
            ExprKind::Var(id) => {
                let (id, variable) = (a.ident(id), self.variable(&a.ident(id)));
                let known = match id.is_js() {
                    true if is_operator_name(id.name()) => var::GLOBAL | var::OPERATOR,
                    true => var::GLOBAL,
                    false => 0,
                };
                self.b.reference(variable, known)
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
                let info = a.call_info(info);
                let full = matches!(info.kind, CallKind::MlCall | CallKind::BuiltinRuntime) && info.arity == CallArity::Full;
                self.tables.full_calls.push(full);
                let info = self.tables.full_calls.len() as u32 - 1;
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
                self.b.object(mark, keys(props), |at| name(a, props, at), 0)?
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
                self.tables.list_cells.push(matches!(tag, TagInfo::Constructor(c) if c.name == "::") && a.exprs(items).len() == 2);
                let info = self.tables.list_cells.len() as u32 - 1;
                let mark = self.operands(a.exprs(items).iter().copied())?;
                self.b.block_literal(mark, tag, info, u8::from(mutability == MutableFlag::Mutable))?
            }
            ExprKind::RawJsCode(id) => {
                if self.spans.is_some() {
                    return Err(Unsupported("source map: verbatim raw JavaScript"));
                }
                let info = a.raw(id);
                let variable = self.tables.add("");
                self.b.raw(&info.code, 0, info.is_stmt, variable)
            }
            ExprKind::Jsx(id) => self.jsx(id)?,
            ExprKind::TemplateLiteral(segment) => {
                let mark = self.b.mark();
                self.b.template(std::iter::once(a.template(segment).source()), mark, 0)?
            }
            ExprKind::InterpolatedTemplate(segments, values) => {
                let mark = self.operands(a.exprs(values).iter().copied())?;
                self.b.template(a.segments(segments).iter().map(|s| s.source()), mark, 0)?
            }
            ExprKind::TaggedTemplate(tag, strings, values) => {
                let tag = self.expr(tag)?;
                let mark = self.operands(a.exprs(values).iter().copied())?;
                self.b.tagged(tag, a.tagged(strings).iter().map(|s| s.as_str()), mark, 0)?
            }
            ExprKind::JsonLiteral(source) => self.b.json(a.text(source), 0)?,
            ExprKind::FlatCall(callee, args) => {
                let (callee, args) = (self.expr(callee)?, self.expr(args)?);
                self.b.flat_call(callee, args)
            }
            ExprKind::Spread(_) => return Err(Unsupported("standalone spread")),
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
        self.b.jsx(callee, mark, element, keys(props), |at| name(a, props, at), 0)
    }

    fn function(&mut self, f: FunId) -> Result<J<'a>> {
        let info = self.a.fun(f);
        let parameters: Vec<u32> = self.a.ident_slice(info.params).iter().map(|id| self.variable(id)).collect();
        let this = (info.is_method && self.names.method_this_used(f)).then(|| parameters[0]);
        let body = self.block(self.a.stmts(info.body))?;
        let mut form = 0;
        for (is, bit) in [(info.is_method, fun::METHOD), (info.async_, fun::ASYNC), (info.return_unit, fun::RETURN_UNIT)] {
            form |= if is { bit } else { 0 };
        }
        let directive = info.directive.map(|directive| self.a.text(directive));
        let header = self.tables.this.len() as u32;
        self.tables.this.push(this);
        self.b.function(header, parameters.into_iter(), form, directive, body)
    }

    fn block(&mut self, block: &[Stmt]) -> Result<List> {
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
        let label = self.a.text(label?);
        self.tables.labels.push(label);
        Some(self.tables.labels.len() as u32 - 1)
    }

    fn switch<'t>(
        &mut self,
        scrutinee: Expr,
        clauses: impl ExactSizeIterator<Item = (Scalar<'t>, crate::js_ir::arena::Clause)>,
        default: Option<StmtList>,
        string: bool,
    ) -> Result<S<'a>> {
        let scrutinee = self.expr(scrutinee)?;
        let mark = self.b.stage_mark();
        let mut cases = Vec::new();
        for (test, clause) in clauses {
            let body = self.list(clause.body)?;
            let action = self.b.block(body);
            self.b.stage(action);
            cases.push(Case { test: Some(test), breaks: clause.should_break });
        }
        if let Some(default) = default {
            let body = self.list(default)?;
            let action = self.b.block(body);
            self.b.stage(action);
            cases.push(Case { test: None, breaks: false });
        }
        let actions = self.b.list(mark);
        self.b.switch(scrutinee, cases.into_iter(), actions, 0, string)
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
                let variable = self.variable(&decl.ident);
                let kind = (decl.ident_info.used_stats as u8) << 2;
                if let Some((fields, source)) = walk::rest_declaration(a, decl) {
                    let source = self.expr(source)?;
                    let fields: Vec<_> = a
                        .rest(fields)
                        .iter()
                        .map(|field| (field.label.as_str(), field.ident.as_ref().map(|id| self.variable(id))))
                        .collect();
                    return Ok(self.b.rest(variable, kind, fields.into_iter(), source));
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
                let variable = self.variable(&a.ident(info.ident));
                let init = info.init.map(|e| self.expr(e)).transpose()?;
                let end = self.expr(info.end)?;
                let computed = walk::finish_binding(a, info.end);
                // A loop that is not printed has no name for it.
                let finish = if computed { self.names.finish_named(s).unwrap_or("") } else { "" };
                let finish = self.tables.add(finish);
                let body = self.list(info.body)?;
                let bound = Bound { end, direction: info.direction, finish };
                let label = self.label(info.label);
                let statement = match init {
                    Some(init) => self.b.for_range(label, variable, Some(init), bound, body),
                    None => {
                        let target = self.b.reference(variable, var::ASSIGNED);
                        self.b.for_range_existing(label, target, bound, body)?
                    }
                };
                assert_eq!(self.b.finish_of(&statement), computed.then_some(finish));
                statement
            }
            StmtKind::ForOf(id) | StmtKind::ForAwaitOf(id) => {
                let info = a.for_of(id);
                let variable = self.variable(&a.ident(info.ident));
                let iterable = self.expr(info.iterable)?;
                let body = self.list(info.body)?;
                let awaited = matches!(a.sk(s), StmtKind::ForAwaitOf(_));
                let label = self.label(info.label);
                self.b.for_of(label, variable, iterable, body, awaited)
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
                let body = self.list(info.body)?;
                let handler = match info.catch {
                    Some((id, list)) => Some((self.variable(&a.ident(id)), self.list(list)?)),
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

/// What the copy of a unit asks for, from the tables of the unit: a name, a
/// label and a header like those of its original.
impl Fresh for Tables<'_> {
    fn variable(&mut self, source: u32) -> u32 {
        self.asked.push(source);
        let name = self.printed[source as usize].clone();
        self.add(&name)
    }
    fn label(&mut self, source: u32) -> u32 {
        self.labels.push(self.labels[source as usize]);
        self.labels.len() as u32 - 1
    }
    fn this(&self, source: u32) -> Option<u32> {
        self.this[source as usize]
    }
    fn function(&mut self, source: u32, this: Option<u32>) -> u32 {
        assert_eq!(this.is_some(), self.this[source as usize].is_some());
        self.this.push(this);
        self.this.len() as u32 - 1
    }
}

/// What a release says of `list`, sorted.
fn released(b: &mut Builder<'_>, list: List) -> (u32, Vec<Released>) {
    let mut given = Vec::new();
    let count = b.release_list(list, |released| given.push(released));
    given.sort_unstable();
    (count, given)
}

/// A copy of the statements of a unit, after two checks of
/// [`Builder::release`]: it gives back every reference, binder and header the
/// walk made, and of a copy as much as of its original.
fn copied<'a>(b: &mut Builder<'a>, tables: &mut Tables<'_>, list: List) -> List {
    let bound = tables.printed.len();
    let (nodes, rows) = (b.nodes(), |b: &Builder<'a>, from: usize| {
        let mut kinds = b.rows[from + 1..].iter().map(|row| row.kind as u8).collect::<Vec<_>>();
        kinds.sort_unstable();
        kinds
    });
    let made = rows(b, 0);
    let copy = b.copy_list(list, tables);
    let copy_rows = rows(b, nodes);
    let (count, given) = released(b, list);
    let vars = given.iter().filter(|given| matches!(given, Released::Var { .. })).count();
    let of = |kinds: &[u8], kind: Kind| kinds.iter().filter(|k| **k == kind as u8).count();
    assert_eq!(vars, of(&copy_rows, Kind::Var), "the references of a copy are those released");
    assert!(of(&made, Kind::Var) >= vars);
    // The names of a copy are its original's, so the text does not tell.
    let mut own = vec![true; bound];
    tables.asked.drain(..).for_each(|source| own[source as usize] = false);
    for row in b.rows[nodes + 1..].iter().filter(|row| row.kind == Kind::Var) {
        assert!(own.get(row.payload as usize) != Some(&false), "a reference of the copy to a variable its original binds");
    }
    assert_eq!(given.iter().filter(|given| matches!(given, Released::Function(_))).count(), of(&copy_rows, Kind::Fun));
    assert!(b.literals[..].iter().filter(|body| **body == List::TAKEN).count() >= of(&copy_rows, Kind::Fun));
    assert!(count as usize <= copy_rows.len());
    copy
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
    let body = walk.block(&p.block)?;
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
    let Walk { mut b, mut tables, .. } = walk;
    let body = copied(&mut b, &mut tables, body);
    let body = b.seal(body, &tables)?;
    b.print(body, &file, tables.printed.iter().map(String::as_str), source_map.zip(spans.as_ref()))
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
    /// Refused by the builder too, or by [`Walk`] for it: compared with nothing.
    neither: BTreeMap<&'static str, usize>,
}

thread_local! {
    static OUTCOMES: std::cell::RefCell<Outcomes> = std::cell::RefCell::default();
}

/// The legacy printer's text of the file of `program`.
pub(in crate::emit) fn legacy_text(
    program: &JsDepsProgram,
    resolver: &ModulePathResolver,
    directives: &[String],
    options: FileOptions,
) -> String {
    let FileOptions { debug, jsx_preserve, header } = options;
    crate::js_ir::program_printer::print_deps_program_with_directives_and_options(
        program,
        Some(resolver),
        directives,
        debug,
        jsx_preserve,
        header,
    )
}

/// `text` as `reformat` writes it; `Err` when it is no JavaScript.
pub(in crate::emit) fn reformatted(text: &str) -> std::result::Result<String, String> {
    reformat(text, ReformatOptions { split_file: true, drop_decoration_comments: true, ..Default::default() })
}

/// Why today's emitter refuses a range loop whose first value is a sequence.
const RANGE: &str = "range initializer sequence without cached bound";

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
            let (written, legacy) = (reformatted(&text), reformatted(&legacy_text(program, resolver, directives, options)));
            // The legacy text of a range loop whose first value is a sequence
            // is JavaScript when the sequence ends in a name: another program.
            if written.is_ok() && (legacy.is_err() || reason == RANGE && written != legacy) {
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

    // A bigint case with separators or zeros in front, which it writes too.
    for digits in ["1_000", "-1_000", "007", "0"] {
        let mut a = JsArena::default();
        let scrutinee = var(&mut a, "n");
        let clause = Clause { body: a.stmt_list(&[]), should_break: true, comment: None, source_loc: None };
        let clauses = vec![StringClauseInfo { tag_type: SwitchCaseTag::BigInt(digits.into()), clause }];
        let switch = a.string_switch_id(StringSwitchInfo { clauses, default: None });
        let statements = vec![a.stmt(StmtKind::StringSwitch(scrutinee, switch))];
        compared(statements, a, false, None);
    }
}

/// "Forms where OCaml's program does not run" (THREE_TREES), from source: the
/// legacy printer writes OCaml's text, which does not parse, and the builder
/// writes the program that was meant.
#[test]
fn where_ocaml_writes_no_javascript_the_builder_does() {
    use crate::driver::{CompilerOptions, compile_source_to_js_with_options};
    use crate::emit::{PrinterMode, PrinterStats};
    for (source, ocaml, expected) in [
        ("let f = (g, n) => for i in {g(); 1} to n { g() }", "let i = g(), 1;", "for (let i = (g(), 1); i <= n; ++i) {"),
        ("let f = (g, n) => for i in {g(); n} to 3 { g() }", "let i = g(), n;", "for (let i = (g(), n); i <= 3; ++i) {"),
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

/// The forms of the last statement of a function, or of the function an
/// argument is, that the design lists: what OCaml writes (the legacy printer
/// writes it too), and what the builder and today's emitter write.
#[test]
fn where_the_builder_departs_from_ocaml_s_text() {
    use crate::driver::{CompilerOptions, compile_source_to_js_with_options};
    use crate::emit::{PrinterMode, PrinterStats};
    const EXTERNALS: &str = "external num: unit => int = \"num\"\nexternal use: 'a => unit = \"use\"\n\
        external ignore: 'a => unit = \"%ignore\"\nexternal pow: (float, float) => float = \"%pow\"\n\
        external neg: float => float = \"%negfloat\"\nexternal subf: (float, float) => float = \"%subfloat\"\n\
        external isTrue: float => bool = \"%identity\"\nexternal not: bool => bool = \"%boolnot\"\n\
        external typeof: 'a => string = \"%typeof\"\n";
    let forms = [
        // "Forms where OCaml's program does not run".
        ("let f = () => use(() => Some({ignore(num()); num()}))", "use(() => num(), num());", "use(() => (num(), num()));"),
        ("let f = () => { ignore(Some({\"a\": num(), \"b\": num()})); num() }", " { a: num(), b: num() };", "({ a: num(), b: num() });"),
        ("let f = (x, y) => neg(pow(x, y))", "return - x ** y;", "return -(x ** y);"),
        ("let f = (x, y) => subf(0., pow(x, y))", "return - x ** y;", "return -(x ** y);"),
        ("let f = (x, y) => not(isTrue(pow(x, y)))", "return !x ** y;", "return !(x ** y);"),
        ("let f = (x, y) => typeof(pow(x, y))", "return typeof x ** y;", "return typeof (x ** y);"),
        // "Accepted departures where OCaml's program runs".
        ("let f = () => { ignore(Some({\"a\": num()})); num() }", " { a: num() };", "({ a: num() });"),
        ("let f = () => { ignore((Some(\"use strict\"), num())); num() }", " \"use strict\";", "(\"use strict\");"),
    ];
    for (source, ocaml, expected) in forms {
        let compiled = |js_printer| {
            let options = CompilerOptions { js_printer, nopervasives: true, ..CompilerOptions::default() };
            let text = compile_source_to_js_with_options(&format!("{EXTERNALS}{source}"), "Form.res", &options).unwrap();
            text.split_whitespace().collect::<Vec<_>>().join(" ")
        };
        let legacy = compiled(PrinterMode::Legacy);
        assert!(legacy.contains(ocaml), "{legacy}");
        OUTCOMES.take();
        let text = compiled(PrinterMode::Oxc(std::sync::Arc::new(PrinterStats::default())));
        assert!(text.contains(expected), "{text}");
        assert!(reformatted(&text).is_ok(), "{text}");
        assert_eq!(OUTCOMES.take().emitter, 1, "the builder writes what is returned here");
    }
}

/// A call of `delete` is OCaml's text even where a member is read of it.
#[test]
fn a_member_of_a_call_of_an_operator_is_ocaml_s_text() {
    use crate::driver::{CompilerOptions, compile_source_to_js_with_options};
    use crate::emit::{PrinterMode, PrinterStats};
    let source = "type box = {content: int}\nexternal remove: 'a => box = \"delete\"\nlet f = x => remove(x).content";
    OUTCOMES.take();
    let js_printer = PrinterMode::Oxc(std::sync::Arc::new(PrinterStats::default()));
    let options = CompilerOptions { js_printer, nopervasives: true, ..CompilerOptions::default() };
    let text = compile_source_to_js_with_options(source, "Form.res", &options).unwrap();
    assert!(text.contains("return delete(x).content;"), "{text}");
    let Outcomes { emitter, legacy, mended, neither } = OUTCOMES.take();
    assert_eq!((emitter + legacy.values().sum::<usize>(), mended.len(), neither.len()), (1, 0, 0), "compared once");
}

/// Two sources that reach the decisions of the seal, against what the OCaml
/// compiler itself writes of them (`tests/fixtures/seal`). [`compare`] says the
/// builder's file is the one returned here.
#[test]
fn the_seal_decides_as_the_ocaml_compiler_does() {
    use crate::driver::{CompilerOptions, compile_source_to_js_with_options};
    use crate::emit::{PrinterMode, PrinterStats};
    let sources = [
        ("Seal", include_str!("../../tests/fixtures/seal/Seal.res"), include_str!("../../tests/fixtures/seal/Seal.ocaml.js")),
        ("SealJsx", include_str!("../../tests/fixtures/seal/SealJsx.res"), include_str!("../../tests/fixtures/seal/SealJsx.ocaml.js")),
    ];
    for (name, source, ocaml) in sources {
        let jsx = name == "SealJsx";
        let options = CompilerOptions {
            js_printer: PrinterMode::Oxc(std::sync::Arc::new(PrinterStats::default())),
            nopervasives: true,
            output_module_format: Some(ModuleFormat::CommonJs),
            jsx_version: jsx.then_some(4),
            jsx_module: jsx.then(|| "Gen".into()),
            jsx_preserve: jsx,
            ..CompilerOptions::default()
        };
        OUTCOMES.take();
        let written = compile_source_to_js_with_options(source, &format!("{name}.res"), &options).unwrap();
        let Outcomes { emitter, legacy, mended, neither } = OUTCOMES.take();
        assert_eq!((emitter + legacy.values().sum::<usize>(), mended.len(), neither.len()), (1, 0, 0), "compared once");
        assert_eq!(reformatted(&written).unwrap(), reformatted(ocaml).unwrap(), "{name}");
    }
}

/// An imported component below a `@scope` that is no name cannot be a tag. OCaml
/// takes a component directly below it for one and writes `<X["a-b"].c />`, which
/// is no JavaScript; one name further down it writes the call, as the builder
/// does for both ("Forms where OCaml's program does not run", 9).
#[test]
fn a_component_below_a_scope_that_is_no_name_is_a_call() {
    use crate::driver::{CompilerOptions, compile_source_to_js_with_options};
    use crate::emit::{PrinterMode, PrinterStats};
    const REACT: &str = "module React = { type element\ntype component<'p>\ntype componentLike<'p, 'r> = 'p => 'r\n\
        external component: componentLike<'p, element> => component<'p> = \"%identity\"\n\
        @module(\"react/jsx-runtime\") external jsx: (component<'p>, 'p) => element = \"jsx\" }\n\
        module JsxC = { type props = {} }\n";
    for (scope, call, ocaml_has_it) in [
        ("\"a-b\"", "JsxRuntime.jsx(X[\"a-b\"].c, {})", false),
        ("(\"a-b\", \"d\")", "JsxRuntime.jsx(X[\"a-b\"].d.c, {})", false),
        ("(\"d\", \"a-b\")", "JsxRuntime.jsx(X.d[\"a-b\"].c, {})", true),
    ] {
        let source = format!(
            "{REACT}module C = {{ type props = {{}}\n\
             @module(\"x\") @scope({scope}) external make: React.component<props> = \"c\" }}\nlet e = <C />"
        );
        let options = CompilerOptions {
            js_printer: PrinterMode::Oxc(std::sync::Arc::new(PrinterStats::default())),
            nopervasives: true,
            jsx_version: Some(4),
            jsx_module: Some("React".into()),
            jsx_preserve: true,
            ..CompilerOptions::default()
        };
        OUTCOMES.take();
        let written = compile_source_to_js_with_options(&source, "Form.res", &options).unwrap();
        let Outcomes { emitter, legacy, mended, neither } = OUTCOMES.take();
        assert_eq!((legacy, neither), (BTreeMap::new(), BTreeMap::new()));
        if ocaml_has_it {
            assert_eq!(emitter, 1, "today's emitter writes OCaml's text, and the builder the same");
            assert!(written.contains(call), "{written}");
        } else {
            let [text] = mended["JSX computed tag"].as_slice() else { panic!("one output: {mended:?}") };
            assert!(text.contains(call), "{text}");
        }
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
        assert_eq!(neither, BTreeMap::new(), "every output is compared");
        assert_eq!(mended, BTreeMap::new(), "the legacy printer writes JavaScript for every program of the corpora");
        assert_eq!(coverage.unsupported.values().sum::<usize>(), outputs - emitter);
    };
    std::thread::Builder::new().stack_size(64 << 20).spawn(run).unwrap().join().unwrap();
}
