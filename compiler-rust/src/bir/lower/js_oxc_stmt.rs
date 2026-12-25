//! The statement half of the builder behind the interface (`js_oxc.rs` has the
//! expression half and says what is translated here). A statement in flight is
//! the builder's [`S`], a list in flight its [`List`]: a statement keeps its
//! lists as lists until the seal, so taking and putting back one is O(1).
use super::js::{Found, Js, Pools};
use super::js_oxc::{Oxc, Subject, Tables, place_site, with_tables};
use super::js_stmt::{Below, IfHead, Import, JsStmt, Range, Runs};
use super::splice::{Argument, Substitution, decided};
use super::scope::Scope;
use crate::bir::{CaseKey, FuncHeader, FuncId, ImportId, JsId, JsPayload, StrId, SwitchId, VarFlags, VarId};
use crate::emit::builder::{Below as Seen, Builder, J, List, Parameters, Reference, S};
use crate::emit::builder_copy::Released;
use crate::emit::builder_lower::Module;
use crate::emit::builder_program::{Bound, Case, fun};
use crate::emit::builder_shape::{Operand, Scalar};
use crate::emit::row::{Kind, Row};
use crate::emit::rules_s;
use crate::js_ir::op::UsedStats;
use crate::js_ir::{BinOp, ForDirection};
use crate::lambda::lam_compat::LetKind;
use crate::lambda::{LamLoc, SwitchKey};
use oxc_ast::ast::{AssignmentTarget, Expression};
use oxc_span::{GetSpan, GetSpanMut};

/// Cost: O(1).
fn scope(a: &mut Pools) -> &mut Scope {
    a.js_scope.as_mut().expect("lowering scope")
}

impl<'a> Oxc<'a> {
    /// `variable` is bound in the innermost open function; its number in the
    /// builder. O(1).
    fn binds(&mut self, a: &mut Pools, variable: VarId) -> u32 {
        scope(a).names.bind(variable);
        self.variables.of_var(variable)
    }
    /// The bound of a range loop, with a variable to hold it. O(1).
    fn bound(&mut self, end: J<'a>, direction: u16) -> Bound<'a> {
        let direction = match direction {
            d if d == ForDirection::Upto as u16 => ForDirection::Upto,
            d if d == ForDirection::Downto as u16 => ForDirection::Downto,
            _ => ForDirection::Up,
        };
        Bound { end, direction, finish: self.variables.add(Subject::Finish) }
    }
    /// The status a declaration starts with, beside its `kind`.
    /// Cost: O(1).
    fn used(kind: LetKind) -> u8 {
        kind as u8 | (UsedStats::Used as u8) << 2
    }
    /// Cost: O(1).
    fn declared_as(&mut self, a: &mut Pools, kind: LetKind, var: VarId, value: Option<J<'a>>) -> S<'a> {
        let variable = self.binds(a, var);
        self.b.declare(variable, Self::used(kind), value)
    }
}

/// The literal a clause of a `switch` is for. O(1).
fn case<'t>(a: &'t Pools, key: &'t CaseKey) -> Scalar<'t> {
    match key {
        CaseKey::Lambda(SwitchKey::Int(value)) => Scalar::Int(i64::from(*value)),
        CaseKey::JavaScript(tag) => Scalar::from(tag),
        CaseKey::String(text) => Scalar::String(a.text(*text)),
        CaseKey::Float(text) => Scalar::Float(a.text(*text)),
        CaseKey::BigInt(text) => Scalar::BigInt(a.text(*text)),
        CaseKey::Lambda(_) => unreachable!("a constructor in a lowered switch"),
    }
}

impl<'a> JsStmt for Oxc<'a> {
    type S = S<'a>;
    type L = List;

    /// Cost: O(1).
    fn stmt_kind(&self, _: &Pools, s: &S<'a>) -> Kind {
        s.row.kind
    }
    /// A block of the builder does not say whether it is explicit: the seal
    /// splices by the list a block stands in, and nothing asks.
    /// Cost: O(1).
    fn stmt_aux(&self, _: &Pools, s: &S<'a>) -> u8 {
        match s.row.kind {
            Kind::Declare => s.row.aux & 0b11,
            Kind::Switch => s.row.aux,
            Kind::Block => panic!("whether a block is explicit"),
            _ => 0,
        }
    }
    /// Cost: O(1).
    fn value_of<'r>(&self, _: &Pools, s: &'r S<'a>) -> Option<Operand<'r, 'a>> {
        s.value().map(Operand::Node)
    }
    /// Cost: O(1).
    fn stmt_located(&self, _: &Pools, s: &S<'a>) -> bool {
        s.stmt.span().start != 0
    }
    /// Cost: O(1).
    fn stmt_location(&self, _: &Pools, s: &S<'a>) -> Option<LamLoc> {
        s.stmt.span().start.checked_sub(1).map(|at| self.locations[at as usize])
    }
    /// Cost: O(1).
    fn stmt_id(&self, _: &Pools, s: &S<'a>) -> u32 {
        s.stmt.node_id().index() as u32
    }

    /// Cost: one step per statement.
    fn list(&mut self, _: &mut Pools, len: u32, statements: impl Iterator<Item = S<'a>>) -> List {
        let mark = self.b.stage_mark();
        statements.for_each(|statement| self.b.stage(statement));
        let list = self.b.list(mark);
        assert_eq!(list.len(), len as usize, "the statements of a list");
        list
    }
    /// Cost: O(1).
    fn len(&self, _: &Pools, list: List) -> u32 {
        list.len() as u32
    }
    /// Cost: O(1).
    fn kind_at(&self, _: &Pools, list: List, index: u32) -> Kind {
        self.b.row_at(list, index as usize).kind
    }
    /// Cost: O(1).
    fn take_at(&mut self, _: &mut Pools, list: List, index: u32) -> S<'a> {
        self.b.take(list, index as usize)
    }
    /// Cost: O(1), and that of `read`.
    fn with_stmt_at<R>(&self, _: &Pools, list: List, index: u32, read: impl FnOnce(&S<'a>) -> R) -> R {
        read(self.b.statement_at(list, index as usize))
    }

    /// Cost: O(1).
    fn exp(&mut self, _: &mut Pools, value: J<'a>) -> S<'a> {
        self.b.exp(value)
    }
    /// Cost: O(1): three nodes, one count and one push of a site.
    fn assign(&mut self, a: &mut Pools, var: VarId, value: J<'a>) -> S<'a> {
        let target = self.var(a, var);
        let assignment = self.b.bin(BinOp::Eq, target, value);
        self.b.exp(assignment)
    }
    /// Cost: O(1).
    fn declare(&mut self, a: &mut Pools, kind: LetKind, var: VarId, value: Option<J<'a>>) -> S<'a> {
        // `undefined` names nothing: dropping it gives nothing back.
        let value = value.filter(|value| value.row.kind != Kind::Undefined);
        self.declared_as(a, kind, var, value)
    }
    /// Cost: O(1).
    fn declare_replaced(&mut self, a: &mut Pools, kind: LetKind, var: VarId, value: J<'a>) -> S<'a> {
        self.declared_as(a, kind, var, Some(value))
    }
    /// Cost: O(1).
    fn return_(&mut self, _: &mut Pools, value: J<'a>) -> S<'a> {
        self.b.return_(value)
    }
    /// Cost: O(1).
    fn throw(&mut self, _: &mut Pools, value: J<'a>) -> S<'a> {
        self.b.throw(value)
    }
    /// Cost: O(1).
    fn debugger(&mut self, _: &mut Pools) -> S<'a> {
        self.b.debugger()
    }
    /// Cost: O(1).
    fn break_(&mut self, _: &mut Pools, label: Option<StrId>) -> S<'a> {
        self.b.break_(label.map(|label| label.0))
    }
    /// Cost: O(1).
    fn continue_(&mut self, _: &mut Pools, label: Option<StrId>) -> S<'a> {
        self.b.continue_(label.map(|label| label.0))
    }
    /// Cost: that of `Builder::block`.
    fn block_of(&mut self, _: &mut Pools, list: List) -> S<'a> {
        self.b.block(list)
    }
    /// Cost: that of `Builder::block`.
    fn explicit_block(&mut self, _: &mut Pools, list: List) -> S<'a> {
        self.b.block(list)
    }
    /// Cost: that of `Builder::if_`.
    fn if_plain(&mut self, _: &mut Pools, test: J<'a>, yes: List, no: List) -> S<'a> {
        self.b.if_(test, yes, no)
    }
    /// Cost: that of `Builder::while_`.
    fn while_(&mut self, _: &mut Pools, condition: J<'a>, body: List, label: Option<StrId>) -> S<'a> {
        self.b.while_(label.map(|label| label.0), condition, body)
    }
    /// The loop reads and writes its variable (js_record_iter.ml:171-176).
    /// Cost: that of `Builder::for_range`.
    fn for_range(&mut self, a: &mut Pools, var: VarId, range: Range<J<'a>>, body: List, label: Option<StrId>) -> S<'a> {
        scope(a).occurrence(var, true);
        // A variable held before the loop is bound by its declaration.
        let variable = if range.init.is_some() { self.binds(a, var) } else { self.variables.of_var(var) };
        let bound = self.bound(range.end, range.direction);
        self.b.for_range(label.map(|label| label.0), variable, range.init, bound, body)
    }
    /// Cost: that of `Builder::for_of`.
    fn for_of(&mut self, a: &mut Pools, var: VarId, iterable: J<'a>, body: List, label: Option<StrId>, awaited: bool) -> S<'a> {
        let variable = self.binds(a, var);
        self.b.for_of(label.map(|label| label.0), variable, iterable, body, awaited)
    }
    /// Cost: one step per clause; for a literal also the length of the texts it
    /// is compared with (`Builder::clause_of`) and the release of the clauses
    /// not taken.
    fn switch(&mut self, a: &mut Pools, scrutinee: J<'a>, actions: List, header: SwitchId, string: bool) -> S<'a> {
        let pools = &*a;
        let switch = pools.switch(header);
        let (keys, clauses) = (switch.keys, switch.clauses);
        let cases = (0..keys.len() + usize::from(switch.has_default)).map(|at| match keys.get(at) {
            Some(key) => Case { test: Some(case(pools, key)), breaks: clauses[at].should_break },
            None => Case { test: None, breaks: false },
        });
        if !rules_s::is_known(scrutinee.row, string) {
            let mut statement = self.b.switch(scrutinee, cases, actions, header.0, string);
            for (at, clause) in clauses.iter().enumerate() {
                if let Some(loc) = clause.loc.filter(|&loc| loc != LamLoc::NONE) {
                    let span = self.at(loc);
                    self.b.locate_clause(&mut statement, at, span);
                }
            }
            return statement;
        }
        let found = self.b.clause_of(scrutinee.row, cases, |id| pools.text(StrId(id)));
        with_tables!(self, a, |b, tables| b.take_clause(scrutinee, actions, found, tables))
    }
    /// Cost: that of `Builder::try_`.
    fn try_(&mut self, a: &mut Pools, body: List, handler: Option<(VarId, List)>, finaliser: Option<List>) -> S<'a> {
        let handler = handler.map(|(exception, list)| (self.binds(a, exception), list));
        self.b.try_(body, handler, finaliser)
    }
    /// The parameters get their home where the scope of the function closes.
    /// Cost: one step per parameter, and the length of the directive.
    fn function(&mut self, a: &mut Pools, header: FuncId, body: List) -> J<'a> {
        let a = &*a;
        let (row, attributes) = (*a.function(header), a.function_attributes(header));
        let mut form = 0;
        for (is, bit) in [(row.flags & FuncHeader::METHOD != 0, fun::METHOD), (attributes.async_, fun::ASYNC), (attributes.return_unit, fun::RETURN_UNIT)] {
            form |= if is { bit } else { 0 };
        }
        let Self { b, variables, .. } = self;
        let parameters = (0..row.params.len()).map(|at| variables.of_var(a.function_parameter(header, at)));
        b.function(header.0, parameters, form, attributes.directive.as_deref(), body)
    }

    /// Cost: O(1): one push of a location.
    fn locate_stmt(&mut self, _: &mut Pools, s: &mut S<'a>, loc: LamLoc) {
        let span = self.at(loc);
        self.b.locate_statement(s, span);
    }
    /// Cost: one step.
    fn take_value(&mut self, _: &mut Pools, s: S<'a>) -> J<'a> {
        self.b.take_value(s)
    }
    /// Cost: one step per statement of the block, and that of `sink`.
    fn unblock(&mut self, _: &mut Pools, mut s: S<'a>, mut sink: impl FnMut(S<'a>)) {
        assert!(s.row.kind == Kind::Block, "not a block statement");
        let list = self.b.take_body(&mut s, 0);
        for index in 0..list.len() {
            sink(self.b.take(list, index));
        }
        self.b.steps += list.len() as u64;
    }
    /// Cost: O(1).
    fn is_empty_block(&self, _: &Pools, s: &S<'a>) -> bool {
        s.row.kind == Kind::Block && self.b.is_empty_block(s)
    }
    /// Cost: O(1).
    fn declared(&self, _: &Pools, s: &S<'a>) -> Option<VarId> {
        matches!(s.row.kind, Kind::Declare | Kind::Rest).then(|| self.variables.var(s.row.payload))
    }
    /// Cost: O(1).
    fn binder(&self, _: &Pools, s: &S<'a>) -> Option<VarId> {
        self.b.binder(s).map(|variable| self.variables.var(variable))
    }
    /// Cost: O(1).
    fn status(&self, _: &Pools, s: &S<'a>) -> u8 {
        self.b.status(s)
    }
    /// Cost: O(1).
    fn range_of(&self, _: &Pools, s: &S<'a>) -> Option<(Option<VarId>, Kind)> {
        let (variable, bound) = self.b.range_of(s)?;
        Some((variable.map(|variable| self.variables.var(variable)), bound))
    }
    /// Cost: one push.
    fn keep_finish(&mut self, _: &Pools, s: &S<'a>, name: crate::name::Name) {
        let variable = self.b.finish_of(s).expect("a loop that computes its bound once");
        self.finishes.push((variable, name));
    }
    /// Cost: that of `Builder::bodies`.
    fn bodies(&self, _: &Pools, s: &S<'a>) -> u32 {
        self.b.bodies(s)
    }
    /// Cost: O(1).
    fn body(&mut self, _: &mut Pools, s: &mut S<'a>, index: u32) -> List {
        self.b.take_body(s, index as usize)
    }
    /// Cost: O(1).
    fn set_body(&mut self, _: &mut Pools, s: &mut S<'a>, index: u32, body: List) {
        self.b.set_body(s, index as usize, body);
    }
    /// Cost: O(1).
    fn literal_body(&mut self, _: &mut Pools, header: FuncId) -> List {
        self.b.literal_body(header.0)
    }
    /// Cost: O(1).
    fn set_literal_body(&mut self, _: &mut Pools, header: FuncId, body: List) {
        self.b.set_literal_body(header.0, body);
    }
    /// Cost: that of `Builder::below`, and that of `visit`.
    fn below(&mut self, _: &mut Pools, s: &mut S<'a>, want: u16, mut visit: impl FnMut(Below) -> bool) -> u32 {
        let Self { b, variables, .. } = self;
        let read = b.below(s, want, |seen| {
            visit(match seen {
                Seen::Function(header) => Below::Function(FuncId(header)),
                Seen::Global(variable, site) => Below::Global(variables.var(variable), site),
            })
        });
        b.place_bound(s);
        read
    }
    /// The nodes hold every fact as they are built.
    /// Cost: O(1): nothing.
    fn complete(&mut self, _: &mut Pools, _: &S<'a>) {}
    /// Cost: that of `Builder::reserve_below`.
    fn reserve_below(&mut self, _: &Pools) {
        self.b.reserve_below();
    }
    /// Cost: that of `Builder::own_statement`.
    fn own(&mut self, _: &mut Pools, s: &mut S<'a>) {
        self.b.own_statement(s);
    }
    /// Cost: that of `Builder::set_body_adopting`.
    fn set_body_adopting(&mut self, _: &mut Pools, s: &mut S<'a>, index: u32, body: List) {
        self.b.set_body_adopting(s, index as usize, body);
    }
    /// Cost: that of `Builder::set_literal_body_adopting`.
    fn set_literal_body_adopting(&mut self, _: &mut Pools, header: FuncId, body: List) {
        self.b.set_literal_body_adopting(header.0, body);
    }
    /// Cost: O(1).
    fn set_status(&mut self, _: &mut Pools, s: &mut S<'a>, status: UsedStats) {
        self.b.set_status(s, status as u8);
    }
    /// The declaration of `var` by the value, and `return var;` where the
    /// `return` stood.
    /// Cost: O(1): two statements and one reference.
    fn declare_returned(&mut self, a: &mut Pools, s: S<'a>, kind: LetKind, var: VarId) -> (S<'a>, S<'a>) {
        assert!(s.row.kind == Kind::Return, "not a return");
        let span = s.stmt.span();
        let value = self.b.take_value(s);
        let declaration = self.declare(a, kind, var, Some(value));
        let value = self.var(a, var);
        let mut returned = self.b.return_(value);
        *returned.stmt.span_mut() = span;
        (declaration, returned)
    }
    /// Cost: that of `Builder::copy`, one step per node, with the lists of the
    /// statement.
    fn copy_stmt(&mut self, a: &mut Pools, s: &S<'a>, fresh: &mut Vec<(VarId, VarId)>) -> S<'a> {
        std::mem::swap(&mut self.fresh, fresh);
        let copy = with_tables!(self, a, |b, tables| b.copy_statement_whole(s, tables));
        std::mem::swap(&mut self.fresh, fresh);
        copy
    }
    /// Cost: that of `Builder::release`, one step per node, with the lists of
    /// the statement.
    fn release_stmt(&mut self, a: &mut Pools, s: S<'a>) {
        with_tables!(self, a, |b, tables| {
            b.release_statement(s, |given| tables.take_back(given));
        });
    }
    #[cfg(test)]
    fn block_ids(&self, _: &Pools, s: &S<'a>, mut sink: impl FnMut(u32)) {
        let list = self.b.list_of(s, 0);
        (0..list.len()).for_each(|at| sink(self.b.statement_at(list, at).stmt.node_id().index() as u32));
    }
    /// Cost: O(1).
    fn literal(&self, _: &Pools, header: FuncId) -> Option<u32> {
        self.b.literal(header.0)
    }
    /// Cost: one step per node of the statement and its lists, function
    /// literals not entered, and that of `visit`.
    fn references_in(&mut self, _: &Pools, s: &S<'a>, mut visit: impl FnMut(Found)) -> u32 {
        let Self { b, variables, .. } = self;
        b.references_of(s, |reference| {
            visit(match reference {
                Reference::Var { variable, id } => Found::Var { var: variables.var(variable), id },
                Reference::Import { import, id } => Found::Module { module: ImportId(import), id },
                Reference::Function(header) => Found::Function(FuncId(header)),
                Reference::Named { .. } => unreachable!("the lowering has a variable for every name"),
            });
        })
    }
    /// Cost: one step per statement of the unit, each with a search among
    /// `values`, O(log), and one per node read in those found.
    fn inside(&mut self, _: &Pools, values: (&[u32], &[VarId]), visit: impl FnMut(u32) -> bool) -> u32 {
        let Self { b, variables, .. } = self;
        let is = |s: &S<'a>| {
            values.0.binary_search(&(s.stmt.node_id().index() as u32)).is_ok()
                || matches!(s.row.kind, Kind::Declare | Kind::Rest) && values.1.binary_search(&variables.var(s.row.payload)).is_ok()
        };
        b.inside(is, visit)
    }
    /// Cost: one step per node read, in lists and function literals too, until
    /// `visit` stops it.
    fn imports(&mut self, _: &Pools, s: &S<'a>, mut visit: impl FnMut(Import) -> bool) -> u32 {
        self.b.imports(s, |module| {
            visit(match module {
                Module::Import(import) => Import::Module(ImportId(import)),
                Module::Option => Import::Option,
            })
        })
    }
    /// Cost: one step per statement of the list and of the blocks spliced into
    /// it, and that of `visit`; no recursion.
    fn declarations(&mut self, a: &Pools, list: List, mut visit: impl FnMut(&Self, &Pools, &S<'a>)) -> u32 {
        // `visit` reads the whole of `self`, so the walk is here.
        let mut work = std::mem::take(&mut self.lists);
        let mut read = 0;
        work.push((list, 0));
        while let Some((list, at)) = work.pop() {
            if at as usize == list.len() {
                continue;
            }
            work.push((list, at + 1));
            read += 1;
            let statement = self.b.statement_at(list, at as usize);
            match statement.row.kind {
                Kind::Declare | Kind::Rest => visit(self, a, statement),
                Kind::Block => work.push((self.b.list_of(statement, 0), 0)),
                _ => {}
            }
        }
        self.lists = work;
        read
    }
    /// Cost: O(1), and that of `read`.
    fn declared_block<R>(&self, a: &Pools, var: VarId, read: impl for<'r> FnOnce(&Self, &'r Pools, Operand<'r, 'a>) -> R) -> Option<R> {
        let block = self.b.declared_block(self.variables.met(var)?)?;
        Some(read(self, a, Operand::Block(block)))
    }
    /// Cost: one step per element, and that of `named`.
    fn name_elements(&mut self, a: &mut Pools, s: &mut S<'a>, mut named: impl FnMut(u32) -> Option<VarId>, out: &mut Vec<(VarId, J<'a>)>) {
        let Some(value @ Operand::Node(_)) = self.value_of(a, s) else { panic!("not the declaration of a block literal") };
        for index in 0..self.arity(a, value) {
            match named(index) {
                Some(var) => {
                    let reference = self.var(a, var);
                    out.push((var, self.b.exchange_element(s, index as usize, reference)));
                }
                None => self.b.steps += 1,
            }
        }
    }
    /// Cost: that of `Builder::take_initialiser`.
    fn take_initialiser(&mut self, _: &mut Pools, s: &mut S<'a>) -> Option<J<'a>> {
        self.b.take_initialiser(s)
    }
    /// Cost: that of `Builder::take_function`.
    fn take_function(&mut self, _: &mut Pools, header: FuncId) -> List {
        self.b.take_function(header.0)
    }
    /// Cost: that of `Builder::substitute_parameters`.
    fn substitute_parameters(&mut self, a: &mut Pools, s: &mut S<'a>, substitution: &Substitution<J<'a>>) {
        with_tables!(self, a, |b, tables| {
            b.substitute_parameters(s, &mut Splice { tables, substitution });
        });
    }
    /// Cost: that of `Builder::substitute_parameters`, and that of `read` per
    /// read of a member.
    fn replace_members(&mut self, a: &mut Pools, s: &mut S<'a>, read: impl FnMut(&mut Pools, VarId, StrId) -> Option<VarId>) -> u32 {
        let from = self.b.steps;
        with_tables!(self, a, |b, tables| {
            b.substitute_parameters(s, &mut Members { tables, read });
        });
        (self.b.steps - from) as u32
    }
    /// Cost: one step per field, and the length of their names.
    fn rest_pattern(&mut self, a: &mut Pools, s: &mut S<'a>) {
        let Some(value) = self.value_of(a, s) else { panic!("not a declaration with a value") };
        let info = self.info_of(a, value).expect("the declaration of a record rest");
        let var = self.declared(a, s).expect("a declaration declares");
        let &JsPayload::Rest(fields) = a.javascript(info) else { unreachable!("the information of a rest is its fields") };
        self.binds(a, var);
        for at in 0..fields.len as usize {
            if let Some(field) = a.rest_fields(fields)[at].binding {
                self.binds(a, field);
            }
        }
        let Self { b, variables, .. } = self;
        let fields = a.rest_fields(fields).iter().map(|field| (a.text(field.name), field.binding.map(|field| variables.of_var(field))));
        b.rest_pattern(s, fields, info.0);
    }
    /// Cost: O(1).
    fn rest_info(&self, _: &Pools, s: &S<'a>) -> JsId {
        JsId(self.b.rest_info(s))
    }
    /// Cost: that of `Builder::effect_free`, and that of `gone` per variable.
    fn effect_free(&mut self, a: &Pools, s: &S<'a>, gone: impl Fn(&Pools, VarId) -> bool) -> bool {
        let Self { b, variables, .. } = self;
        b.effect_free(s, |variable| gone(a, variables.var(variable)))
    }
    /// Cost: that of `Builder::take_branches`.
    fn take_if(&mut self, _: &mut Pools, s: S<'a>) -> (J<'a>, S<'a>, Option<S<'a>>) {
        self.b.take_branches(s)
    }

    /// Cost: that of `Builder::exp_rule`.
    fn exp_rule(&mut self, a: &mut Pools, value: J<'a>) -> S<'a> {
        with_tables!(self, a, |b, tables| b.exp_rule(value, tables))
    }
    /// Cost: that of `Builder::if_rule`.
    fn if_(&mut self, a: &mut Pools, test: J<'a>, yes: List, no: List) -> S<'a> {
        with_tables!(self, a, |b, tables| b.if_rule(test, yes, no, tables))
    }
    /// Cost: that of `rules_s::if_head`, O(1) beside it.
    fn if_head<R: Runs<Self>>(&mut self, a: &mut Pools, runs: &mut R, test: &mut J<'a>, yes: &mut R::Run, no: &mut R::Run) -> Option<IfHead<S<'a>, R::Run>> {
        // The rule takes the test, and gives back what it made of it.
        let taken = std::mem::replace(test, self.b.nothing());
        match rules_s::if_head(&mut Branches { js: self, a, runs }, taken, *yes, *no) {
            Ok(rules_s::IfHead { statement, tail }) => Some(IfHead { statement, tail }),
            Err(left) => {
                (*test, *yes, *no) = left;
                None
            }
        }
    }
    /// Cost: that of `Builder::effect_rule`, and that of `sink`.
    fn effect(&mut self, a: &mut Pools, value: J<'a>, sink: impl FnMut(S<'a>)) {
        with_tables!(self, a, |b, tables| b.effect_rule(value, tables)).into_iter().for_each(sink);
    }
}

/// The branches of [`JsStmt::if_head`], which stay the lowering's.
struct Branches<'t, 'a, R> {
    js: &'t mut Oxc<'a>,
    a: &'t mut Pools,
    runs: &'t mut R,
}
impl<'a, R: Runs<Oxc<'a>>> rules_s::Runs<'a> for Branches<'_, 'a, R> {
    type Run = R::Run;
    type Ground<'g>
        = Tables<'g>
    where
        Self: 'g;
    /// Cost: O(1).
    fn lend(&mut self) -> (&mut Builder<'a>, Tables<'_>) {
        let Oxc { b, variables, fresh, .. } = &mut *self.js;
        (b, Tables { segments: self.a.pools.template_parts.len() as u32, a: self.a, variables, fresh })
    }
    /// Cost: that of the lowering's `Runs::trim`, O(1) beside it.
    fn trim(&mut self, run: R::Run) -> R::Run {
        self.runs.trim(self.js, self.a, run);
        run
    }
    /// Cost: O(1).
    fn empty(&mut self) -> R::Run {
        self.runs.empty()
    }
    /// Cost: that of the lowering's `Runs::last`, O(1) beside it.
    fn last(&mut self, run: R::Run) -> Option<Row> {
        self.runs.last(run).map(|s| s.row)
    }
    /// Cost: that of the lowering's `Runs::only`, O(1) beside it.
    fn only(&mut self, run: R::Run) -> Option<Row> {
        self.runs.only(run).map(|s| s.row)
    }
    /// Cost: that of the lowering's `Runs::release`, O(1) beside it.
    fn release(&mut self, run: R::Run) {
        self.runs.release(self.js, self.a, run);
    }
    /// Cost: that of the lowering's `Runs::take`, O(1) beside it.
    fn take(&mut self, run: R::Run) -> List {
        self.runs.take(self.js, self.a, run)
    }
}

/// The parameters of a spliced function ([`JsStmt::substitute_parameters`]).
struct Splice<'s, 't, 'a> {
    tables: &'s mut Tables<'t>,
    substitution: &'s Substitution<J<'a>>,
}
impl<'a> Parameters<'a> for Splice<'_, '_, 'a> {
    /// Cost: O(1), and the length of a constant's text; the argument is found
    /// by `Substitution::of`.
    fn replaced(&mut self, b: &mut Builder<'a>, old: &Expression<'a>) -> Option<J<'a>> {
        let (row, site) = b.entry(old.node_id().index() as u32);
        let copy = match self.substitution.of(self.tables.variables.var(row.payload))? {
            Argument::Bound => return None,
            &Argument::Var(var, _) => {
                let mut copy = self.tables.reference(b, var);
                *copy.expr.span_mut() = old.span();
                place_site(self.tables.a, b.entry(copy.expr.node_id().index() as u32).1, site, Some(var));
                copy
            }
            Argument::Constant(constant) => b.copy_leaf(&constant.expr, 0),
        };
        self.tables.take_back(Released::Var { variable: row.payload, site });
        Some(copy)
    }
    /// Cost: one step per `!` above the reference; the argument is found by
    /// `Substitution::of`.
    fn truth(&mut self, b: &Builder<'a>, mut test: &Expression<'a>) -> Option<bool> {
        let mut negated = false;
        while b.row(test).kind == Kind::Not {
            let Expression::UnaryExpression(node) = test else { return None };
            (test, negated) = (&node.argument, !negated);
        }
        let row = b.row(test);
        if row.kind != Kind::Var {
            return None;
        }
        let Some(Argument::Constant(constant)) = self.substitution.of(self.tables.variables.var(row.payload)) else { return None };
        let row = constant.row;
        Some(decided(row.kind, row.aux, row.int())? != negated)
    }
    /// Cost: O(1).
    fn released(&mut self, given: Released) {
        self.tables.take_back(given);
    }
}

/// The member reads of [`JsStmt::replace_members`].
struct Members<'s, 't, F> {
    tables: &'s mut Tables<'t>,
    read: F,
}
impl<F: FnMut(&mut Pools, VarId, StrId) -> Option<VarId>> Members<'_, '_, F> {
    /// What takes the place of the read `id` of `object`.
    /// Cost: O(1), and that of `read`.
    fn field<'a>(&mut self, b: &mut Builder<'a>, id: u32, object: &Expression<'a>, written: bool) -> Option<J<'a>> {
        let (row, name) = b.entry(id);
        let (of, site) = b.entry(object.node_id().index() as u32);
        if row.kind != Kind::Dot || row.aux != 0 || of.kind != Kind::Var {
            return None;
        }
        let field = (self.read)(self.tables.a, self.tables.variables.var(of.payload), StrId(name))?;
        if written {
            self.tables.a.vars.flags[field.0 as usize].0 |= VarFlags::ASSIGNED;
        }
        let copy = self.tables.reference(b, field);
        place_site(self.tables.a, b.entry(copy.expr.node_id().index() as u32).1, site, Some(field));
        self.tables.take_back(Released::Var { variable: of.payload, site });
        Some(copy)
    }
}
impl<'a, F: FnMut(&mut Pools, VarId, StrId) -> Option<VarId>> Parameters<'a> for Members<'_, '_, F> {
    /// Cost: O(1).
    fn replaces(&self, row: Row) -> bool {
        row.kind == Kind::Dot && row.aux == 0
    }
    /// Cost: O(1).
    fn in_order(&self) -> bool {
        true
    }
    /// Cost: O(1), and that of `read`.
    fn replaced(&mut self, b: &mut Builder<'a>, old: &Expression<'a>) -> Option<J<'a>> {
        let object = match old {
            Expression::StaticMemberExpression(node) => &node.object,
            Expression::ComputedMemberExpression(node) => &node.object,
            _ => unreachable!("a member read"),
        };
        self.field(b, old.node_id().index() as u32, object, false)
    }
    /// Cost: O(1), and that of `read`.
    fn target(&mut self, b: &mut Builder<'a>, target: &AssignmentTarget<'a>) -> Option<J<'a>> {
        let (id, object) = match target {
            AssignmentTarget::StaticMemberExpression(node) => (node.node_id.get(), &node.object),
            AssignmentTarget::ComputedMemberExpression(node) => (node.node_id.get(), &node.object),
            _ => return None,
        };
        self.field(b, id.index() as u32, object, true)
    }
    /// Cost: O(1).
    fn truth(&mut self, _: &Builder<'a>, _: &Expression<'a>) -> Option<bool> {
        None
    }
    /// Cost: O(1).
    fn released(&mut self, given: Released) {
        self.tables.take_back(given);
    }
}
