//! The lowering's interface on the builder over oxc nodes (THREE_TREES 11.4,
//! "T6v: the builder behind the interface, design"): the second
//! implementation of `Js` and `JsStmt`, compiled for tests and for check
//! mode's switch until the flip.
//!
//! [`Oxc`] decides nothing. A plain function calls the plain constructor of
//! `emit/builder*.rs`, a rule function the rule of `emit/rules_*.rs`; what is
//! here translates the lowering's ids to what the builder takes, and gives the
//! lowering's counts and sites what a node adds or takes away.
//!
//! # Two numberings of variables
//!
//! `oxc_codegen` prints a reference through a table that is dense by its id,
//! and the unit has names that are no variable of the lowering: an import, the
//! hole of raw JavaScript, the cached bound of a range loop. So the builder's
//! variables are numbered here, in the order they are met ([`Variables`]). A
//! variable of the lowering's pools for each of those would be a row its dense
//! tables do not know (`State::idents` is one longer for each it makes itself).
use super::js::{Found, Js, JsxHead, Mark, Pools, Read, Replacement, TagStep};
use crate::bir::{ConstId, Constant, FuncHeader, FuncId, ImportId, JsId, JsPayload, NodeId, PropertyKey, StrId, TemplatePart, TemplateSpan, VarFlags, VarId};
use crate::bir::j::norm::integer_runtime;
use crate::emit::Unsupported;
use crate::emit::builder::{Builder, J, List, Mark as Since, Reference};
use crate::emit::builder_copy::{Fresh, Named, Released};
use crate::emit::builder_jsx::{Element, jsx};
use crate::emit::builder_program::Imported;
use crate::emit::builder_shape::{Key, Operand};
use crate::emit::entry::Place;
use crate::emit::row::{Kind, Row, flag, num, var};
use crate::lambda::lam_compat::FieldRef;
use crate::emit::rules_e::Ground;
use crate::emit::rules_m::RuntimeCall;
use crate::js_ir::arena::FieldPos;
use crate::js_ir::op::{BigIntLit, BinOp, FloatLit, LengthObject, Number};
use crate::lambda::LamLoc;
use oxc_ast::ast::{AssignmentTarget, Expression};
use oxc_span::{GetSpan, GetSpanMut, Span};

/// What a variable of the builder is. 8 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Subject {
    Var(VarId),
    Import(ImportId),
    /// The hole of raw JavaScript, whose name the text pass writes.
    Hole,
    /// The cached bound of a range loop.
    Finish,
    /// The module of `Some(value)` that prints as a call.
    Options,
}

/// The variables of the builder and what they are.
#[derive(Default)]
pub(crate) struct Variables {
    subjects: Vec<Subject>,
    /// By variable of the lowering its number plus one, 0 until it is met.
    of_var: Vec<u32>,
    of_import: Vec<u32>,
}

impl Variables {
    /// Cost: one push.
    pub(super) fn add(&mut self, subject: Subject) -> u32 {
        self.subjects.push(subject);
        self.subjects.len() as u32 - 1
    }
    /// O(1) amortized: the table grows with the variables of the lowering.
    pub(super) fn of_var(&mut self, variable: VarId) -> u32 {
        let at = variable.0 as usize;
        if self.of_var.len() <= at {
            self.of_var.resize(at + 1, 0);
        }
        if self.of_var[at] == 0 {
            self.of_var[at] = self.add(Subject::Var(variable)) + 1;
        }
        self.of_var[at] - 1
    }
    /// As [`Variables::of_var`].
    /// Cost: O(1) amortized: the table grows with the imports.
    pub(super) fn of_import(&mut self, import: ImportId) -> u32 {
        let at = import.0 as usize;
        if self.of_import.len() <= at {
            self.of_import.resize(at + 1, 0);
        }
        if self.of_import[at] == 0 {
            self.of_import[at] = self.add(Subject::Import(import)) + 1;
        }
        self.of_import[at] - 1
    }
    /// The number of `variable`, `None` before it is met. O(1).
    pub(super) fn met(&self, variable: VarId) -> Option<u32> {
        self.of_var.get(variable.0 as usize)?.checked_sub(1)
    }
    /// The variable of the lowering that `variable` is. O(1). Panics on a name
    /// that is none.
    pub(super) fn var(&self, variable: u32) -> VarId {
        let Subject::Var(variable) = self.subjects[variable as usize] else { panic!("a name that is no variable of the lowering") };
        variable
    }
    /// What each is, by its number.
    /// Cost: O(1).
    pub(super) fn subjects(&self) -> &[Subject] {
        &self.subjects
    }
}

/// The builder behind the interface.
pub(crate) struct Oxc<'a> {
    pub(super) b: Builder<'a>,
    pub(super) variables: Variables,
    /// Why the unit is given up: the first refusal (decision 7).
    refused: Option<Unsupported>,
    /// The variable of the module of `Some(value)`, made at the unit's first
    /// that prints as a call and named after the naming replay, from the
    /// module's entry in `Lowered::modules`.
    options: Option<u32>,
    /// The binders a copy freshened, `(fresh, source)`.
    pub(super) fresh: Vec<(VarId, VarId)>,
    /// The open lists of [`JsStmt::declarations`]; empty between calls and
    /// kept.
    pub(super) lists: Vec<(List, u32)>,
    /// The locations given so far: a node's span starts at the index of its
    /// location plus one. The seal makes them the spans of the source map.
    pub(super) locations: Vec<LamLoc>,
    /// What a walk found; empty between calls and kept.
    found: Vec<Reference>,
    /// The names of the cached bounds of range loops ([`JsStmt::keep_finish`]).
    pub(super) finishes: Vec<(u32, crate::name::Name)>,
}

/// What the builder asks of the lowering while it copies, releases or applies a
/// rule: borrows, made per call.
pub(super) struct Tables<'t> {
    pub(super) a: &'t mut Pools,
    pub(super) variables: &'t mut Variables,
    pub(super) fresh: &'t mut Vec<(VarId, VarId)>,
    /// Where the segments of the template that is being made start in the pool.
    pub(super) segments: u32,
}

impl Tables<'_> {
    /// Cost: O(1).
    fn scope(&mut self) -> &mut super::scope::Scope {
        self.a.js_scope.as_mut().expect("lowering scope")
    }
    /// A reference to `variable` is node `id` of the builder: count it and
    /// record its site. O(1).
    fn var_site(&mut self, variable: VarId, id: u32) -> u32 {
        let scope = self.scope();
        scope.occurrence(variable, true);
        scope.site(variable, NodeId(id))
    }
    /// A new reference to `variable`. O(1).
    pub(super) fn reference<'a>(&mut self, b: &mut Builder<'a>, variable: VarId) -> J<'a> {
        let known = Oxc::known(self.a, variable);
        let site = self.var_site(variable, b.next_id());
        b.reference_at(self.variables.of_var(variable), known, site)
    }
    /// As [`Tables::var_site`], of an imported module.
    /// Cost: O(1): one count and one push of a site.
    fn import_site(&mut self, import: ImportId, id: u32) -> u32 {
        let scope = self.scope();
        scope.import_reference(import, true);
        scope.import_site(import, NodeId(id))
    }
    /// What `given` says is gone, taken back from the counts
    /// (`Bir::register_kind`). O(1).
    pub(super) fn take_back(&mut self, given: Released) {
        match given {
            Released::Var { variable, site } => {
                let variable = self.variables.var(variable);
                self.scope().released(variable, site);
            }
            Released::Import { import, site } => {
                let scope = self.scope();
                scope.import_reference(ImportId(import), false);
                scope.sites[site as usize].node = NodeId(u32::MAX);
            }
            Released::Wrapped => self.scope().wrapped_option(false),
            Released::Counter(variable) => {
                let variable = self.variables.var(variable);
                self.scope().occurrence(variable, false);
            }
            // The binder table is written when a variable is declared; a
            // literal's body went with it.
            Released::Binder(_) | Released::Function(_) => {}
        }
    }
}

impl Fresh for Tables<'_> {
    /// As `Bir::copy_subtree_with_scratch` makes it: the name and the flags of
    /// `source` but for the export, and its origin.
    /// Cost: O(1): a push to each table of the variables and one to `fresh`.
    fn variable(&mut self, source: u32) -> u32 {
        let source = match self.variables.subjects[source as usize] {
            Subject::Var(source) => source,
            // The hole of a copied piece, the bound of a copied loop.
            other => return self.variables.add(other),
        };
        let (name, order) = (self.a.vars.name(source), self.a.vars.len() as u32);
        let fresh = self.a.new_var_id(name, order);
        self.a.vars.flags[fresh.0 as usize].0 = self.a.vars.flags(source).0 & !VarFlags::EXPORTED;
        self.fresh.push((fresh, source));
        // A parameter is bound in its literal, by `function`.
        self.scope().names.bind(fresh);
        self.variables.of_var(fresh)
    }
    /// The label of a loop is a text, the same in a copy.
    /// Cost: O(1).
    fn label(&mut self, source: u32) -> u32 {
        source
    }
    /// Cost: O(1).
    fn this(&self, source: u32) -> Option<u32> {
        let header = FuncId(source);
        let this = self.a.function(header).flags & FuncHeader::METHOD != 0 && !self.a.function(header).params.is_empty();
        // It was numbered when the literal was built.
        this.then(|| self.variables.of_var[self.a.function_parameter(header, 0).0 as usize] - 1)
    }
    /// Cost: one step per parameter of the source, and one push of a scope.
    fn function(&mut self, source: u32, _: Option<u32>) -> u32 {
        // The parameters are the variables made just before.
        let count = self.a.function(FuncId(source)).params.len();
        let first = self.a.vars.len() - count;
        let copy = self.a.function_copy(FuncId(source), VarId(first as u32), count as u32);
        let log = &mut self.scope().names;
        log.enter_copy(copy);
        // It stands in a recursive group where its source does.
        log.set_source(copy, FuncId(source));
        for parameter in first..first + count {
            log.bind(VarId(parameter as u32));
        }
        copy.0
    }
    /// Cost: O(1).
    fn enter(&mut self, header: u32) {
        self.scope().names.enter_again(FuncId(header));
    }
    /// Cost: O(1).
    fn leave(&mut self) {
        self.scope().names.leave_copy();
    }
    /// Cost: O(1): one count and one push of a site.
    fn site(&mut self, named: Named, id: u32) -> u32 {
        match named {
            Named::Var(variable) => {
                let variable = self.variables.var(variable);
                self.var_site(variable, id)
            }
            Named::Import(import) => self.import_site(ImportId(import), id),
        }
    }
    /// Cost: O(1).
    fn wrapped(&mut self) {
        self.scope().wrapped_option(true);
    }
    /// Cost: O(1).
    fn counter(&mut self, variable: u32) {
        let variable = self.variables.var(variable);
        self.scope().occurrence(variable, true);
    }
}

impl Ground for Tables<'_> {
    /// Cost: O(1).
    fn text(&self, id: u32) -> &str {
        self.a.text(StrId(id))
    }
    /// Cost: the length of the text, which is hashed: O(length).
    fn intern(&mut self, text: &str) -> u32 {
        self.a.intern_text(text).0
    }
    /// Cost: O(1).
    fn cooked(&self, template: u32) -> &str {
        cooked(self.a, JsId(template)).unwrap_or("")
    }
    /// Cost: O(1).
    fn source(&self, template: u32) -> &str {
        let JsPayload::Template(parts) = self.a.javascript(JsId(template)) else { unreachable!("a template's parts") };
        self.a.text(self.a.template_parts(*parts)[0].raw)
    }
    /// Cost: O(length of the two texts), which are interned, and one push.
    fn segment(&mut self, source: &str, semantic: &str) {
        let (raw, cooked) = (self.a.intern_text(source), Some(self.a.intern_text(semantic)));
        self.a.pools.template_parts.push(TemplatePart { raw, cooked });
    }
    /// Cost: one push of a payload.
    fn end_template(&mut self) -> u32 {
        let end = self.a.pools.template_parts.len() as u32;
        let start = std::mem::replace(&mut self.segments, end);
        self.a.js_info(JsPayload::Template(TemplateSpan { start, len: end - start })).0
    }
    /// Cost: O(1), and O(1) per part the caller asks for.
    fn sources(&self, template: u32) -> impl ExactSizeIterator<Item = &str> {
        Oxc::segments(self.a, JsId(template))
    }
    /// Cost: O(1).
    fn tag(&self, id: u32) -> &crate::lambda::TagInfo {
        self.a.block_tag(JsId(id))
    }
    /// Cost: that of `integer_runtime`: one step per import of the unit, O(1)
    /// beside it.
    fn int_call(&mut self, modulo: bool) -> RuntimeCall {
        let (import, member, info) = integer_runtime(self.a, modulo);
        RuntimeCall { module: self.variables.of_import(import), import: Imported { import: import.0, member: member.0 + 1 }, info: info.0 }
    }
    /// Cost: O(1).
    fn is_one_variable(&self, x: u32, y: u32) -> bool {
        x == y || self.a.vars.j_origin[self.variables.var(x).0 as usize] == self.a.vars.j_origin[self.variables.var(y).0 as usize]
    }
    /// Cost: O(1), and one comparison of two tags when their ids differ.
    fn is_one_tag(&self, x: u32, y: u32) -> bool {
        x == y || self.a.block_tag(JsId(x)) == self.a.block_tag(JsId(y))
    }
    /// Cost: O(1).
    fn released(&mut self, given: Released) {
        self.take_back(given);
    }
}

/// The text of a template without interpolation, `None` when it has an escape
/// that is not valid. O(1).
fn cooked(a: &Pools, template: JsId) -> Option<&str> {
    let JsPayload::Template(parts) = a.javascript(template) else { unreachable!("a template's parts") };
    a.template_parts(*parts)[0].cooked.map(|text| a.text(text))
}

/// `$body` with the builder and the [`Tables`] over the pools `$a`, both
/// borrowed out of `$self`.
macro_rules! with_tables {
    ($self:ident, $a:ident, |$b:ident, $tables:ident| $body:expr) => {{
        let Oxc { b: $b, variables, fresh, .. } = $self;
        let $tables = &mut Tables { segments: $a.pools.template_parts.len() as u32, a: $a, variables, fresh };
        $body
    }};
}
pub(super) use with_tables;

/// What the readers share.
impl<'a> Oxc<'a> {
    /// Over `b`, in which nothing is built.
    /// Cost: O(1).
    pub(super) fn over(b: Builder<'a>) -> Self {
        Self {
            b,
            variables: Variables::default(),
            refused: None,
            options: None,
            fresh: Vec::new(),
            lists: Vec::new(),
            locations: Vec::new(),
            found: Vec::new(),
            finishes: Vec::new(),
        }
    }
    /// Why the unit is given up.
    /// Cost: O(1).
    pub(super) fn refused(&mut self) -> Option<Unsupported> {
        self.refused.take()
    }
    /// Cost: O(1).
    pub(super) fn refuse(&mut self, why: Unsupported) {
        self.refused.get_or_insert(why);
    }
    /// The span that stands for `loc`: one more location. O(1).
    pub(super) fn at(&mut self, loc: LamLoc) -> Span {
        self.locations.push(loc);
        let at = self.locations.len() as u32;
        Span::new(at, at)
    }
    /// The id and the row of an operand read where it is; no id for one the
    /// print form leaves out. O(1).
    fn node(&self, r: Operand<'_, 'a>) -> (u32, Row) {
        let id = match r {
            Operand::Node(expr) => expr.node_id().index() as u32,
            Operand::Written(target) => target_id(target),
            Operand::Block(block) => self.b.literal_of(block).0,
            Operand::Item { id, .. } => id,
            Operand::Undefined { unit } => {
                let flags = flag::PURE | flag::STRICT | flag::DELAY_SAFE | flag::DUPLICABLE;
                return (u32::MAX, Row { flags, kind: Kind::Undefined, aux: u8::from(unit), payload: 0 });
            }
        };
        (id, self.b.entry(id).0)
    }
    /// Operand `index` of `r`. O(1); of a block O(log of the elements not
    /// written).
    fn part<'r>(&self, r: Operand<'r, 'a>, index: u32) -> Operand<'r, 'a> {
        match (r, index) {
            (Operand::Node(expr), _) => self.b.operand(expr, index as usize),
            (Operand::Block(block), _) => self.b.item(block, index),
            (Operand::Written(AssignmentTarget::StaticMemberExpression(node)), 0) => Operand::Node(&node.object),
            (Operand::Written(AssignmentTarget::ComputedMemberExpression(node)), 0) => Operand::Node(&node.object),
            (Operand::Written(AssignmentTarget::ComputedMemberExpression(node)), 1) => Operand::Node(&node.expression),
            _ => panic!("operand {index} of a leaf"),
        }
    }
    /// The span that holds the location of an operand: a parenthesized
    /// expression has its value's ([`Builder::locate`]). O(1).
    fn span(r: Operand<'_, 'a>) -> Span {
        match r {
            Operand::Node(expr) => expr.without_parentheses().span(),
            Operand::Written(target) => target.span(),
            Operand::Item { span, .. } => Span::new(span, span),
            Operand::Block(_) | Operand::Undefined { .. } => Span::default(),
        }
    }
    /// The flags of a variable as [`Builder::reference`] takes them. O(1), and
    /// the length of its name for a JavaScript global.
    pub(super) fn known(a: &Pools, variable: VarId) -> u8 {
        let flags = a.vars.flags(variable);
        let mut known = 0;
        if flags.contains(VarFlags::ASSIGNED) {
            known |= var::ASSIGNED;
        }
        if flags.contains(VarFlags::JS_GLOBAL) {
            known |= var::GLOBAL;
            if crate::js_ir::printer::is_prefix_operator(a.vars.name(variable).as_str()) {
                known |= var::OPERATOR;
            }
        }
        if flags.contains(VarFlags::JS_IDENT) && a.vars.name(variable).as_str() == "Array" {
            known |= var::ARRAY;
        }
        known
    }
    /// The parts of the template `info`, as they are spelled.
    /// Cost: O(1), and O(1) per part the caller asks for.
    fn segments(a: &Pools, info: JsId) -> impl ExactSizeIterator<Item = &str> {
        let (JsPayload::Template(parts) | JsPayload::Tagged(parts)) = a.javascript(info) else { unreachable!("a template's parts") };
        a.template_parts(*parts).iter().map(|part| a.text(part.raw))
    }
    /// Cost: O(1).
    fn key(key: &PropertyKey) -> Key {
        match key {
            PropertyKey::Literal(name) => Key::Name(name.0),
            PropertyKey::Symbol => Key::Symbol,
            PropertyKey::Spread => Key::Spread,
            PropertyKey::RecordSpread => Key::RecordSpread,
        }
    }
    /// A node of the row `row` is gone and its operands are not: what it
    /// counted itself. O(1).
    fn unwrapped(a: &mut Pools, row: Row) {
        if row.kind == Kind::Optional && row.aux == 0 {
            a.js_scope.as_mut().expect("lowering scope").wrapped_option(false);
        }
    }
    /// The node of `r` for a copy, or the omitted operand built again.
    /// Cost: O(1).
    fn whole<'r>(&mut self, r: Operand<'r, 'a>) -> Result<&'r Expression<'a>, J<'a>> {
        match r {
            Operand::Node(expr) => Ok(expr),
            Operand::Undefined { unit } => Err(self.b.undefined(unit)),
            Operand::Written(_) | Operand::Block(_) | Operand::Item { .. } => panic!("a copy of what is no operand in hand"),
        }
    }
    /// The site of a copy of the leaf `row`, 0 for one that is no reference.
    /// The copy is the next node. O(1).
    fn leaf_site(&mut self, a: &mut Pools, row: Row) -> u32 {
        let named = match row.kind {
            Kind::Var => Named::Var(row.payload),
            Kind::Qualified => Named::Import(self.b.imported(row).import),
            _ => return 0,
        };
        with_tables!(self, a, |b, tables| tables.site(named, b.next_id()))
    }
    /// A copy of a leaf with its location. O(1), and the length of a text.
    fn leaf(&mut self, a: &mut Pools, leaf: &Expression<'a>) -> J<'a> {
        let row = self.b.row(leaf);
        if row.kind == Kind::Raw {
            let mut copy = self.raw(a, StrId(self.b.raw_id(row)), row.aux == 1);
            *copy.expr.span_mut() = leaf.span();
            return copy;
        }
        let site = self.leaf_site(a, row);
        self.b.copy_leaf(leaf, site)
    }
}

/// The id of the node an assignment writes. O(1).
fn target_id(target: &AssignmentTarget<'_>) -> u32 {
    use AssignmentTarget as T;
    let id = match target {
        T::AssignmentTargetIdentifier(node) => node.node_id.get(),
        T::StaticMemberExpression(node) => node.node_id.get(),
        T::ComputedMemberExpression(node) => node.node_id.get(),
        _ => unreachable!("an assignment target no constructor of the builder makes"),
    };
    id.index() as u32
}

impl<'a> Js for Oxc<'a> {
    type E = J<'a>;
    type Ref<'r>
        = Operand<'r, 'a>
    where
        Self: 'r;

    /// Cost: at most one allocation, O(1) when the room is there.
    fn reserve(&mut self, operands: usize) {
        self.b.reserve(0, operands);
    }
    /// Cost: O(1).
    fn steps(&self) -> u64 {
        self.b.steps
    }

    /// Cost: O(1).
    fn of<'r>(e: &'r J<'a>) -> Operand<'r, 'a> {
        Operand::Node(&e.expr)
    }
    /// Cost: O(1).
    fn id(&self, _: &Pools, r: Operand<'_, 'a>) -> u32 {
        self.node(r).0
    }
    /// Cost: O(1).
    fn kind(&self, _: &Pools, r: Operand<'_, 'a>) -> Kind {
        self.node(r).1.kind
    }
    /// Cost: O(1).
    fn has(&self, _: &Pools, r: Operand<'_, 'a>, flags: u16) -> bool {
        self.node(r).1.has(flags)
    }
    /// The builder keeps something of its own there for some kinds: a call, an
    /// index, an object, a number and a reference say 0 as rows do, a JSX
    /// element its bit for children.
    /// Cost: O(1).
    fn aux(&self, _: &Pools, r: Operand<'_, 'a>) -> u8 {
        let row = self.node(r).1;
        match row.kind {
            Kind::Call | Kind::Index | Kind::Object | Kind::Number | Kind::Var => 0,
            Kind::Jsx => row.aux & jsx::CHILDREN,
            _ => row.aux,
        }
    }
    /// Cost: O(1).
    fn int(&self, _: &Pools, r: Operand<'_, 'a>) -> Option<i32> {
        self.node(r).1.int()
    }
    /// Cost: O(1).
    fn is_float(&self, _: &Pools, r: Operand<'_, 'a>) -> bool {
        let row = self.node(r).1;
        row.kind == Kind::Number && row.aux & num::CLASS == num::FLOAT
    }
    /// Cost: O(1).
    fn make_method(&mut self, a: &mut Pools, value: &mut J<'a>) {
        assert!(value.row.kind == Kind::Fun, "not a function literal");
        a.vars.funcs[value.row.payload as usize].flags |= FuncHeader::METHOD;
        self.b.make_method(value);
    }
    /// Cost: O(1).
    fn bigint<'r>(&self, a: &'r Pools, r: Operand<'r, 'a>) -> Option<&'r str> {
        let row = self.node(r).1;
        (row.kind == Kind::Number && row.aux & num::CLASS == num::BIGINT).then(|| a.text(StrId(row.payload)))
    }
    /// Cost: O(1).
    fn text<'r>(&self, a: &'r Pools, r: Operand<'r, 'a>) -> Option<&'r str> {
        let row = self.node(r).1;
        match row.kind {
            Kind::Str => Some(a.text(StrId(row.payload))),
            Kind::Template if row.aux == 1 => cooked(a, JsId(row.payload)),
            _ => None,
        }
    }
    /// Cost: O(1).
    fn str_of(&self, _: &Pools, r: Operand<'_, 'a>) -> Option<StrId> {
        let row = self.node(r).1;
        (row.kind == Kind::Str).then_some(StrId(row.payload))
    }
    /// Cost: O(1).
    fn var_of(&self, _: &Pools, r: Operand<'_, 'a>) -> Option<VarId> {
        let row = self.node(r).1;
        (row.kind == Kind::Var).then(|| self.variables.var(row.payload))
    }
    /// Cost: O(1).
    fn qualified_of(&self, _: &Pools, r: Operand<'_, 'a>) -> Option<(ImportId, Option<StrId>)> {
        let row = self.node(r).1;
        (row.kind == Kind::Qualified).then(|| {
            let Imported { import, member } = self.b.imported(row);
            (ImportId(import), member.checked_sub(1).map(StrId))
        })
    }
    /// Cost: O(1).
    fn member_of(&self, _: &Pools, r: Operand<'_, 'a>) -> Option<(StrId, FieldPos)> {
        let (id, row) = self.node(r);
        (row.kind == Kind::Dot).then(|| (StrId(self.b.entry(id).1), position(row)))
    }
    /// Cost: O(1).
    fn function_of(&self, _: &Pools, r: Operand<'_, 'a>) -> Option<FuncId> {
        let row = self.node(r).1;
        (row.kind == Kind::Fun).then_some(FuncId(row.payload))
    }
    /// Cost: O(1).
    fn info_of(&self, _: &Pools, r: Operand<'_, 'a>) -> Option<JsId> {
        let row = self.node(r).1;
        match row.kind {
            Kind::Call | Kind::Object | Kind::Template | Kind::Tagged | Kind::Jsx | Kind::RecordRest => Some(JsId(row.payload)),
            Kind::BlockLit => Some(JsId(self.b.shape(row).info)),
            _ => None,
        }
    }
    /// Cost: that of `Builder::arity`.
    fn arity(&self, _: &Pools, r: Operand<'_, 'a>) -> u32 {
        match r {
            Operand::Node(expr) => self.b.arity(expr) as u32,
            Operand::Undefined { .. } | Operand::Item { .. } => 0,
            Operand::Block(block) => self.b.literal_of(block).1,
            Operand::Written(target) => match target {
                AssignmentTarget::StaticMemberExpression(_) => 1,
                AssignmentTarget::ComputedMemberExpression(_) => 2,
                _ => 0,
            },
        }
    }
    /// Cost: O(1); of a block O(log of the elements not written).
    fn operand<'r>(&self, _: &'r Pools, r: Operand<'r, 'a>, index: u32) -> Operand<'r, 'a> {
        self.part(r, index)
    }
    /// Cost: O(1).
    fn located(&self, _: &Pools, r: Operand<'_, 'a>) -> bool {
        Self::span(r).start != 0
    }
    /// Cost: O(1).
    fn location(&self, _: &Pools, r: Operand<'_, 'a>) -> Option<LamLoc> {
        Self::span(r).start.checked_sub(1).map(|at| self.locations[at as usize])
    }
    /// Cost: one step per read of a member in the chain, and the length of the
    /// name of a JavaScript global.
    fn runs_no_code(&self, a: &Pools, r: Operand<'_, 'a>) -> bool {
        let mut at = r;
        loop {
            let row = self.node(at).1;
            match row.kind {
                Kind::Var => {
                    let variable = self.variables.var(row.payload);
                    return !a.vars.flags(variable).contains(VarFlags::JS_GLOBAL) || !a.vars.name(variable).as_str().contains('.');
                }
                Kind::Qualified | Kind::Bool | Kind::Str | Kind::Number => return true,
                Kind::Template => return row.aux == 1,
                Kind::Dot if row.payload != 0 => at = self.operand(a, at, 0),
                _ => return false,
            }
        }
    }

    /// Cost: O(1).
    fn jsx_head(&self, _: &Pools, id: u32) -> Option<(JsxHead, JsId)> {
        let (place, element) = self.b.above(id)?;
        let head = match place {
            Place::Callee => JsxHead::Callee,
            Place::Tag => JsxHead::Tag,
            Place::Object | Place::Target | Place::InTag => return None,
        };
        Some((head, JsId(self.b.entry(element).0.payload)))
    }
    /// Cost: O(1).
    fn dot_above(&self, _: &Pools, id: u32) -> Option<u32> {
        let (Place::Object, read) = self.b.above(id)? else { return None };
        (self.b.entry(read).0.kind == Kind::Dot).then_some(read)
    }
    /// What stands in a computed key of a tag was told so by the element.
    /// Cost: O(1).
    fn toward_tag(&self, _: &Pools, id: u32) -> TagStep {
        match self.b.above(id) {
            Some((Place::Object, read)) => TagStep::Up(read),
            Some((Place::Tag, _)) if matches!(self.b.entry(id).0.kind, Kind::Dot | Kind::Index) => TagStep::InTag,
            Some((Place::InTag, _)) => TagStep::InTag,
            _ => TagStep::Outside,
        }
    }
    /// Cost: O(1).
    fn read_of(&self, _: &Pools, reference: u32) -> Option<Read> {
        let Some((Place::Object, read)) = self.b.above(reference) else { return None };
        let (row, fact) = self.b.entry(read);
        match row.kind {
            // `aux` 1: the index is an integer literal, and the fact is it.
            Kind::Index => (row.aux == 1).then_some(Read::Index(fact as i32)),
            // `aux` 1: a block's tag.
            Kind::Dot => (row.aux == 0).then(|| Read::Field(StrId(fact), position(row))),
            kind => unreachable!("the object of a {kind:?}"),
        }
    }
    /// Cost: O(1).
    fn read_is_target(&self, _: &Pools, reference: u32) -> bool {
        let Some((Place::Object, read)) = self.b.above(reference) else { return false };
        matches!(self.b.above(read), Some((Place::Target, _)))
    }
    /// The value is a node at once, and counted; it is written in place of the
    /// read by [`Js::write_reads`].
    /// Cost: one step, and the length of a text that takes the place of the
    /// read.
    fn replace_read(&mut self, a: &mut Pools, reference: u32, with: Replacement) {
        let Some((Place::Object, read)) = self.b.above(reference) else { panic!("no read around its object") };
        let (row, site) = self.b.entry(reference);
        assert!(row.kind == Kind::Var, "the object of a read of a block is a reference");
        let object = self.variables.var(row.payload);
        let value = match with {
            Replacement::Var(var) => self.var(a, var),
            Replacement::Element(index) => {
                let block = self.b.declared_block(row.payload).expect("a declared block literal");
                self.copy_operand(a, Operand::Block(block), index)
            }
            Replacement::Undefined => self.b.undefined(false),
        };
        if value.row.kind == Kind::Var {
            let captured = a.vars.flags(object).0 & VarFlags::CAPTURED;
            a.vars.flags[self.variables.var(value.row.payload).0 as usize].0 |= captured;
        }
        if matches!(value.row.kind, Kind::Var | Kind::Qualified) {
            self.stands_with(a, &value, site);
        }
        self.b.replace_read(read, value);
        with_tables!(self, a, |_b, tables| tables.take_back(Released::Var { variable: row.payload, site }));
        self.b.steps += 1;
    }
    /// Cost: that of `Builder::write_reads`.
    fn write_reads(&mut self, _: &mut Pools) {
        self.b.write_reads();
    }
    /// Cost: O(1).
    fn site_of(&self, _: &Pools, reference: u32) -> u32 {
        self.b.entry(reference).1
    }
    /// Cost: O(1).
    fn id_bound(&self, _: &Pools) -> u32 {
        self.b.next_id()
    }

    /// Cost: O(1): one node, one count and one push of a site.
    fn var(&mut self, a: &mut Pools, var: VarId) -> J<'a> {
        with_tables!(self, a, |b, tables| tables.reference(b, var))
    }
    /// Cost: O(1): one node, one count and one push of a site; and the length
    /// of the name of the member.
    fn qualified(&mut self, a: &mut Pools, module: ImportId, member: Option<StrId>) -> J<'a> {
        with_tables!(self, a, |b, tables| {
            let site = tables.import_site(module, b.next_id());
            let imported = Imported { import: module.0, member: member.map_or(0, |member| member.0 + 1) };
            let variable = tables.variables.of_import(module);
            let a = &*tables.a;
            b.qualified(variable, &a.pools.j_modules[module.0 as usize].kind, member.map(|member| a.text(member)), imported, site)
        })
    }
    /// Cost: O(1): one node.
    fn int_literal(&mut self, _: &mut Pools, value: i32) -> J<'a> {
        self.b.int(value)
    }
    /// O(length) for a float and a bigint.
    fn number(&mut self, a: &mut Pools, value: ConstId) -> J<'a> {
        match a.constant(value) {
            Constant::Float(float) => self.b.number(&Number::Float(FloatLit { f: a.text(float.spelling).into() })),
            &Constant::BigInt(digits) => self.bigint_of(a, digits),
            Constant::Int(value) | Constant::NativeInt(value) | Constant::DecoratedInt { value, .. } => self.b.int(*value as i32),
            &Constant::Char(code) => self.b.number(&Number::Int { i: code as i32, c: Some(code as i32) }),
            other => unreachable!("a number: {other:?}"),
        }
    }
    /// Cost: O(length of `text`): it is interned and copied into the node.
    fn string(&mut self, a: &mut Pools, text: &str) -> J<'a> {
        let id = a.intern_text(text);
        self.b.string(text, id.0)
    }
    /// Cost: that of `Builder::string`.
    fn str(&mut self, a: &mut Pools, text: StrId) -> J<'a> {
        self.b.string(a.text(text), text.0)
    }
    /// Cost: O(1): one node.
    fn boolean(&mut self, _: &mut Pools, value: bool) -> J<'a> {
        self.b.boolean(value)
    }
    /// Cost: O(1): one node.
    fn null(&mut self, _: &mut Pools) -> J<'a> {
        self.b.null()
    }
    /// Cost: O(1): one node.
    fn undefined(&mut self, _: &mut Pools, unit: bool) -> J<'a> {
        self.b.undefined(unit)
    }
    /// Cost: that of `Builder::json`.
    fn json(&mut self, a: &mut Pools, text: StrId) -> J<'a> {
        self.b.json(a.text(text), text.0)
    }
    /// Cost: that of `Builder::raw`, and one push of the variable of its hole.
    fn raw(&mut self, a: &mut Pools, text: StrId, statement: bool) -> J<'a> {
        let hole = self.variables.add(Subject::Hole);
        self.b.raw(a.text(text), text.0, statement, hole)
    }

    /// Cost: that of `Builder::bin`.
    fn bin_plain(&mut self, _: &mut Pools, op: BinOp, left: J<'a>, right: J<'a>) -> J<'a> {
        self.b.bin(op, left, right)
    }
    /// Cost: that of `Builder::seq`.
    fn seq(&mut self, _: &mut Pools, first: J<'a>, second: J<'a>) -> J<'a> {
        self.b.seq(first, second)
    }
    /// Cost: that of `Builder::typeof_`.
    fn typeof_plain(&mut self, _: &mut Pools, value: J<'a>) -> J<'a> {
        self.b.typeof_(value)
    }
    /// Cost: that of `Builder::in_`.
    fn in_(&mut self, _: &mut Pools, left: J<'a>, right: J<'a>) -> J<'a> {
        self.b.in_(left, right)
    }
    /// Cost: that of `Builder::index`.
    fn index(&mut self, _: &mut Pools, object: J<'a>, index: J<'a>) -> J<'a> {
        self.b.index(object, index)
    }
    /// Cost: that of `Builder::dot_of`.
    fn dot(&mut self, a: &mut Pools, object: J<'a>, name: StrId, position: FieldPos, tag: bool) -> J<'a> {
        self.b.dot_of(object, a.text(name), name.0, position.get().map(|at| at as u32), tag)
    }
    /// Cost: that of `Builder::await_`.
    fn await_(&mut self, _: &mut Pools, value: J<'a>) -> J<'a> {
        self.b.await_(value)
    }
    /// Cost: that of `Builder::spread`.
    fn spread(&mut self, _: &mut Pools, value: J<'a>) -> J<'a> {
        self.b.spread(value)
    }
    /// One that prints as a call is counted.
    /// Cost: that of `Builder::optional`.
    fn optional(&mut self, a: &mut Pools, value: J<'a>, identity: bool) -> J<'a> {
        let module = (!identity).then(|| {
            a.js_scope.as_mut().expect("lowering scope").wrapped_option(true);
            *self.options.get_or_insert_with(|| self.variables.add(Subject::Options))
        });
        self.b.optional(value, module)
    }
    /// Cost: that of `Builder::record_rest`.
    fn record_rest(&mut self, a: &mut Pools, value: J<'a>, info: JsId) -> J<'a> {
        let JsPayload::Rest(fields) = a.javascript(info) else { unreachable!("the fields of a rest") };
        self.b.record_rest(value, a.rest_fields(*fields).iter().map(|field| a.text(field.name)), info.0)
    }
    /// Cost: that of `Builder::flat_call`.
    fn flat_call(&mut self, _: &mut Pools, callee: J<'a>, args: J<'a>) -> J<'a> {
        self.b.flat_call(callee, args)
    }

    /// Cost: O(1).
    fn mark(&self) -> Mark {
        Mark(self.b.mark().0)
    }
    /// Cost: one push.
    fn push(&mut self, operand: J<'a>) {
        self.b.push(operand);
    }
    /// Cost: O(1).
    fn pop(&mut self) -> J<'a> {
        self.b.pop()
    }
    /// The pure annotation is the comment of the call ([`Js::comment`]).
    /// Cost: that of `Builder::call`.
    fn call(&mut self, _: &mut Pools, callee: J<'a>, mark: Mark, info: JsId) -> J<'a> {
        self.b.call(callee, Since(mark.0), info.0, false)
    }
    /// Cost: that of `Builder::new_`.
    fn new_(&mut self, _: &mut Pools, callee: J<'a>, mark: Mark) -> J<'a> {
        self.b.new_(callee, Since(mark.0))
    }
    /// Cost: that of `Builder::tagged`.
    fn tagged(&mut self, a: &mut Pools, tag: J<'a>, mark: Mark, info: JsId) -> J<'a> {
        self.b.tagged(tag, Self::segments(a, info), Since(mark.0), info.0)
    }
    /// Cost: that of `Builder::array`.
    fn array(&mut self, _: &mut Pools, mark: Mark, mutability: u8) -> J<'a> {
        self.b.array(Since(mark.0), mutability)
    }
    /// Cost: that of `Builder::block_literal`.
    fn block(&mut self, a: &mut Pools, mark: Mark, info: JsId, mutability: u8) -> J<'a> {
        self.b.block_literal(Since(mark.0), a.block_tag(info), info.0, mutability)
    }
    /// Cost: that of `Builder::object`.
    fn object(&mut self, a: &mut Pools, mark: Mark, info: JsId) -> J<'a> {
        let JsPayload::Object(keys) = a.javascript(info) else { panic!("an object's keys") };
        self.b.object(Since(mark.0), a.property_keys(*keys).iter().map(Self::key), |name| a.text(StrId(name)), info.0)
    }
    /// Cost: that of `Builder::jsx`.
    fn jsx_element(&mut self, a: &mut Pools, callee: J<'a>, mark: Mark, info: JsId, has_children: bool) -> J<'a> {
        let JsPayload::Jsx(header) = a.javascript(info) else { panic!("a JSX header") };
        let element = Element {
            spread: header.spread,
            children: has_children.then_some(header.children),
            multi: header.multi,
            key: header.key,
            fragment: header.fragment,
        };
        let keys = a.property_keys(header.props).iter().map(Self::key);
        self.b.jsx(callee, Since(mark.0), element, keys, |name| a.text(StrId(name)), info.0)
    }

    /// Cost: that of `Builder::keep_operand`.
    fn keep_operand(&mut self, a: &mut Pools, e: J<'a>, index: u32) -> J<'a> {
        with_tables!(self, a, |b, tables| b.keep_operand(e, index as usize, tables))
    }
    /// Cost: that of `Builder::unpack_rev`.
    fn unpack_rev(&mut self, a: &mut Pools, e: J<'a>) -> u32 {
        Self::unwrapped(a, e.row);
        self.b.unpack_rev(e)
    }
    /// Cost: that of `Builder::take_operands`.
    fn take_operands(&mut self, _: &mut Pools, e: &mut J<'a>) -> u32 {
        self.b.take_operands(e)
    }
    /// Cost: that of the constructor of the kind again: one step per operand
    /// since `mark`.
    fn refill(&mut self, a: &mut Pools, e: J<'a>, mark: Mark) -> J<'a> {
        let (row, span) = (e.row, e.expr.span());
        Self::unwrapped(a, row);
        let mut again = match row.kind {
            Kind::Optional => {
                let value = self.pop();
                self.optional(a, value, row.aux == 1)
            }
            Kind::Array => self.array(a, mark, row.aux),
            Kind::BlockLit => self.block(a, mark, JsId(self.b.shape(row).info), row.aux),
            Kind::Object => self.object(a, mark, JsId(row.payload)),
            Kind::Dot => {
                let (name, object) = (StrId(self.b.entry(e.expr.node_id().index() as u32).1), self.pop());
                self.dot(a, object, name, position(row), row.aux == 1)
            }
            kind => panic!("refill of a {kind:?}"),
        };
        assert_eq!(self.b.mark().0, mark.0, "as many operands as were taken");
        *again.expr.span_mut() = span;
        again
    }
    /// Cost: that of `Builder::copy`.
    fn copy(&mut self, a: &mut Pools, r: Operand<'_, 'a>) -> J<'a> {
        let e = match self.whole(r) {
            Ok(e) => e,
            Err(undefined) => return undefined,
        };
        let copy = with_tables!(self, a, |b, tables| b.copy(e, tables));
        self.fresh.clear();
        copy
    }
    /// Cost: that of `Builder::copy`.
    fn copy_fresh(&mut self, a: &mut Pools, r: Operand<'_, 'a>, fresh: &mut Vec<(VarId, VarId)>) -> J<'a> {
        let e = match self.whole(r) {
            Ok(e) => e,
            Err(undefined) => return undefined,
        };
        std::mem::swap(&mut self.fresh, fresh);
        let copy = with_tables!(self, a, |b, tables| b.copy(e, tables));
        std::mem::swap(&mut self.fresh, fresh);
        copy
    }
    /// Cost: O(1), and the length of a text.
    fn copy_leaf(&mut self, a: &mut Pools, r: Operand<'_, 'a>) -> J<'a> {
        let mut copy = self.copy_operand_at(a, r);
        *copy.expr.span_mut() = Span::default();
        copy
    }
    /// Cost: O(1), and the length of a text; of a block O(log of the elements
    /// not written) to find it.
    fn copy_operand(&mut self, a: &mut Pools, r: Operand<'_, 'a>, index: u32) -> J<'a> {
        let operand = self.part(r, index);
        self.copy_operand_at(a, operand)
    }
    /// A read has no location in the copy: a unit with a source map refuses one
    /// on a compound expression, and no other unit reads it.
    /// Cost: that of `Builder::copy_members`, and one read per member of the
    /// chain to find its leaf.
    fn copy_members(&mut self, a: &mut Pools, r: Operand<'_, 'a>, made: impl FnMut(u32)) -> J<'a> {
        let chain = match self.whole(r) {
            Ok(e) => e,
            Err(undefined) => return undefined,
        };
        let mut leaf = Operand::Node(chain);
        while self.node(leaf).1.kind == Kind::Dot {
            leaf = self.part(leaf, 0);
        }
        let row = self.node(leaf).1;
        let site = self.leaf_site(a, row);
        self.b.copy_members(chain, site, made)
    }
    /// What the walk finds is kept until it is done, since `visit` reads the
    /// whole of `self`.
    /// Cost: that of `Builder::references`, and one push and one call of
    /// `visit` per reference.
    fn references(&mut self, a: &Pools, e: &J<'a>, mut visit: impl FnMut(&Self, &Pools, Found)) -> u32 {
        let mut found = std::mem::take(&mut self.found);
        let read = self.b.references(e, |_, reference| found.push(reference));
        for reference in found.drain(..) {
            let reference = match reference {
                Reference::Var { variable, id } => Found::Var { var: self.variables.var(variable), id },
                Reference::Import { import, id } => Found::Module { module: ImportId(import), id },
                Reference::Function(header) => Found::Function(FuncId(header)),
                Reference::Named { .. } => unreachable!("the lowering has a variable for every name"),
            };
            visit(self, a, reference);
        }
        self.found = found;
        read
    }
    /// Cost: that of `Builder::release`.
    fn release(&mut self, a: &mut Pools, e: J<'a>) {
        with_tables!(self, a, |b, tables| {
            b.release(e, |given| tables.take_back(given));
        });
    }
    /// Cost: one step per node of the operands since `mark`
    /// (`Builder::release`).
    fn drop_operands(&mut self, a: &mut Pools, mark: Mark) {
        while self.b.mark().0 > mark.0 {
            let operand = self.b.pop();
            self.release(a, operand);
        }
    }

    /// Cost: O(1).
    fn assume_strict(&mut self, _: &mut Pools, e: &mut J<'a>) {
        self.b.assume(e, flag::STRICT);
    }
    /// One more location; a refusal is that of a unit with a source map.
    /// Cost: O(1): one push of a location.
    fn locate(&mut self, _: &mut Pools, e: &mut J<'a>, loc: LamLoc) {
        let span = self.at(loc);
        if let Err(why) = self.b.locate(e, span) {
            self.refuse(why);
        }
    }
    /// The one comment that prints is the annotation of a call that is pure;
    /// that of a number tells it from its value.
    /// Cost: O(1).
    fn comment(&mut self, a: &mut Pools, e: &mut J<'a>, text: StrId) {
        match e.row.kind {
            Kind::Call if a.text(text) == "@__PURE__" => self.b.annotate(e),
            Kind::Number => self.b.comment_number(e, text.0),
            _ => {}
        }
    }
    /// Cost: O(1).
    fn copy_cold(&mut self, _: &mut Pools, from: Operand<'_, 'a>, to: &mut J<'a>) {
        let span = Self::span(from);
        if span.start != 0
            && let Err(why) = self.b.locate(to, span)
        {
            self.refuse(why);
        }
        // A copied leaf has its comment (`Builder::copy_leaf`), and no caller
        // gives a node the comment of a number it is no copy of.
    }

    /// Cost: that of `Builder::append_rule`.
    fn append(&mut self, a: &mut Pools, left: J<'a>, right: J<'a>) -> J<'a> {
        with_tables!(self, a, |b, tables| b.append_rule(left, right, tables))
    }
    /// Cost: that of `Builder::length_rule`.
    fn length(&mut self, a: &mut Pools, value: J<'a>, of: LengthObject) -> J<'a> {
        with_tables!(self, a, |b, tables| b.length_rule(value, of, tables))
    }
    /// Cost: that of `Builder::is_nullish_rule`.
    fn is_nullish(&mut self, a: &mut Pools, value: J<'a>) -> J<'a> {
        with_tables!(self, a, |b, tables| b.is_nullish_rule(value, tables))
    }
    /// Cost: that of `Builder::bin_rule`.
    fn bin(&mut self, a: &mut Pools, op: BinOp, left: J<'a>, right: J<'a>) -> J<'a> {
        with_tables!(self, a, |b, tables| b.bin_rule(op, left, right, tables))
    }
    /// Cost: that of `Builder::and_rule`.
    fn and(&mut self, a: &mut Pools, left: J<'a>, right: J<'a>) -> J<'a> {
        with_tables!(self, a, |b, tables| b.and_rule(left, right, tables))
    }
    /// Cost: that of `Builder::or_rule`.
    fn or(&mut self, a: &mut Pools, left: J<'a>, right: J<'a>) -> J<'a> {
        with_tables!(self, a, |b, tables| b.or_rule(left, right, tables))
    }
    /// Cost: that of `Builder::cond_rule`.
    fn cond(&mut self, a: &mut Pools, test: J<'a>, then: J<'a>, otherwise: J<'a>) -> J<'a> {
        with_tables!(self, a, |b, tables| b.cond_rule(test, then, otherwise, tables))
    }
    /// Cost: that of `Builder::not_rule`.
    fn not(&mut self, _: &mut Pools, value: J<'a>) -> J<'a> {
        self.b.not_rule(value)
    }
    /// Cost: that of `Builder::effect_value`.
    fn effect_value(&mut self, _: &mut Pools, value: &mut J<'a>) {
        self.b.effect_value(value);
    }
    /// Cost: that of `Builder::seq_rule`.
    fn seq_rule(&mut self, a: &mut Pools, first: J<'a>, second: J<'a>) -> J<'a> {
        with_tables!(self, a, |b, tables| b.seq_rule(first, second, tables))
    }
    /// Cost: that of `Builder::without_pure_rule`.
    fn without_pure(&mut self, a: &mut Pools, value: J<'a>) -> Option<J<'a>> {
        with_tables!(self, a, |b, tables| b.without_pure_rule(value, tables))
    }
    /// Cost: that of `Builder::nullish_eq_rule`.
    fn nullish_eq(&mut self, a: &mut Pools, neq: bool, left: J<'a>, right: J<'a>) -> J<'a> {
        with_tables!(self, a, |b, tables| b.nullish_eq_rule(neq, left, right, tables))
    }
    /// Cost: that of `Builder::int_eq_rule`.
    fn int_eq(&mut self, a: &mut Pools, left: J<'a>, right: J<'a>) -> J<'a> {
        with_tables!(self, a, |b, tables| b.int_eq_rule(left, right, tables))
    }
    /// Cost: O(1), one step per `| 0` or `>>> 0` taken away, and one per node
    /// released.
    fn to_int32(&mut self, a: &mut Pools, value: J<'a>) -> J<'a> {
        with_tables!(self, a, |b, tables| b.int32_rule(value, tables))
    }
    /// Cost: O(1), one step per `| 0` or `>>> 0` taken away, and one per node
    /// released.
    fn int_or(&mut self, a: &mut Pools, left: J<'a>, right: J<'a>) -> J<'a> {
        with_tables!(self, a, |b, tables| b.int_or_rule(left, right, tables))
    }
    /// Cost: O(1), one step per `| 0` or `>>> 0` taken away, and one per node
    /// released.
    fn int_add(&mut self, a: &mut Pools, subtract: bool, left: J<'a>, right: J<'a>) -> J<'a> {
        with_tables!(self, a, |b, tables| b.int_add_rule(subtract, left, right, tables))
    }
    /// Cost: O(1), one step per `| 0` or `>>> 0` taken away, and one per node
    /// released.
    fn int_mul(&mut self, a: &mut Pools, left: J<'a>, right: J<'a>) -> J<'a> {
        with_tables!(self, a, |b, tables| b.int_mul_rule(left, right, tables))
    }
    /// Cost: O(1), one step per `| 0` or `>>> 0` taken away, and one per node
    /// released.
    fn int_pow(&mut self, a: &mut Pools, left: J<'a>, right: J<'a>) -> J<'a> {
        with_tables!(self, a, |b, tables| b.int_pow_rule(left, right, tables))
    }
    /// Cost: O(1), one step per `| 0` or `>>> 0` taken away, and one per node
    /// released.
    fn int_lsl(&mut self, a: &mut Pools, left: J<'a>, right: J<'a>) -> J<'a> {
        with_tables!(self, a, |b, tables| b.int_lsl_rule(left, right, tables))
    }
    /// Cost: O(1), one step per `| 0` or `>>> 0` taken away, and one per node
    /// released.
    fn int_lsr(&mut self, a: &mut Pools, left: J<'a>, right: J<'a>) -> J<'a> {
        with_tables!(self, a, |b, tables| b.int_lsr_rule(left, right, tables))
    }
    /// Cost: O(1), one step per `| 0` or `>>> 0` taken away, and one per node
    /// released.
    fn int_xor(&mut self, a: &mut Pools, left: J<'a>, right: J<'a>) -> J<'a> {
        with_tables!(self, a, |b, tables| b.int_xor_rule(left, right, tables))
    }
    /// Cost: O(1), one step per `| 0` or `>>> 0` taken away, and one per node
    /// released.
    fn int_and(&mut self, a: &mut Pools, left: J<'a>, right: J<'a>) -> J<'a> {
        with_tables!(self, a, |b, tables| b.int_and_rule(left, right, tables))
    }
    /// Cost: that of `Builder::typeof_rule`.
    fn typeof_(&mut self, a: &mut Pools, value: J<'a>) -> J<'a> {
        with_tables!(self, a, |b, tables| b.typeof_rule(value, tables))
    }
    /// Cost: that of `Builder::int_bnot_rule`.
    fn bnot(&mut self, a: &mut Pools, value: J<'a>) -> J<'a> {
        with_tables!(self, a, |b, tables| b.int_bnot_rule(value, tables))
    }
    /// Cost: that of `Builder::project_rule`.
    fn project(&mut self, a: &mut Pools, value: J<'a>, field: FieldRef<'_>) -> Result<J<'a>, J<'a>> {
        with_tables!(self, a, |b, tables| b.project_rule(value, field, tables))
    }
    /// Cost: that of `Builder::poly_var_rule`.
    fn poly_var(&mut self, a: &mut Pools, value: J<'a>, payload: bool) -> J<'a> {
        with_tables!(self, a, |b, tables| b.poly_var_rule(value, payload, tables))
    }
    /// Cost: that of `Builder::template_rule`.
    fn template(&mut self, a: &mut Pools, segments: &[crate::string_literal::TemplateSegment], mark: Mark) -> J<'a> {
        with_tables!(self, a, |b, tables| b.template_rule(segments, Since(mark.0), tables))
    }
    /// Cost: O(1); a call of the runtime is that of `Ground::int_call` more.
    fn int_div(&mut self, a: &mut Pools, check: bool, left: J<'a>, right: J<'a>) -> J<'a> {
        with_tables!(self, a, |b, tables| b.int_div_rule(check, left, right, tables))
    }
    /// Cost: O(1); a call of the runtime is that of `Ground::int_call` more.
    fn int_mod(&mut self, a: &mut Pools, check: bool, left: J<'a>, right: J<'a>) -> J<'a> {
        with_tables!(self, a, |b, tables| b.int_mod_rule(check, left, right, tables))
    }
}

impl<'a> Oxc<'a> {
    /// [`Js::copy_operand`] of a leaf where it is.
    /// Cost: O(1), and the length of a text.
    fn copy_operand_at(&mut self, a: &mut Pools, r: Operand<'_, 'a>) -> J<'a> {
        if let Operand::Item { id, span } = r {
            let mut copy = self.leaf_of(a, id);
            *copy.expr.span_mut() = Span::new(span, span);
            return copy;
        }
        match self.whole(r) {
            Ok(leaf) => self.leaf(a, leaf),
            Err(undefined) => undefined,
        }
    }
}

impl<'a> Oxc<'a> {
    /// A leaf like node `id`, from its row, without a location. O(1), and the
    /// length of a text. Panics on a node that is none of the elements a read
    /// can become (`project.rs`, `element`).
    fn leaf_of(&mut self, a: &mut Pools, id: u32) -> J<'a> {
        let row = self.b.entry(id).0;
        let mut copy = match row.kind {
            Kind::Var => {
                let variable = self.variables.var(row.payload);
                return self.var(a, variable);
            }
            Kind::Qualified => {
                let Imported { import, member } = self.b.imported(row);
                return self.qualified(a, ImportId(import), member.checked_sub(1).map(StrId));
            }
            Kind::Undefined => return self.b.undefined(row.aux == 1),
            Kind::Str => return self.b.string(a.text(StrId(row.payload)), row.payload),
            Kind::Template if row.aux == 1 => {
                let since = self.b.mark();
                return self.b.template(Self::segments(a, JsId(row.payload)), since, row.payload);
            }
            Kind::Number => match row.aux & num::CLASS {
                num::FLOAT => {
                    let f = self.b.float_text(row).into();
                    self.b.number(&Number::Float(FloatLit { f }))
                }
                num::BIGINT => self.bigint_of(a, StrId(row.payload)),
                _ => self.b.int(row.int().expect("an integer")),
            },
            kind => panic!("a copy of a {kind:?} by its row"),
        };
        if row.has(flag::COMMENT) {
            let comment = self.b.comment_at(id);
            self.b.comment_number(&mut copy, comment);
        }
        copy
    }
    /// O(length).
    fn bigint_of(&mut self, a: &Pools, digits: StrId) -> J<'a> {
        let text = a.text(digits);
        let (positive, value) = text.strip_prefix('-').map_or((true, text.trim_start_matches('+')), |digits| (false, digits));
        self.b.number_of(&Number::BigInt(BigIntLit { positive, value: value.into() }), digits.0)
    }
    /// The reference `new` stands in the function the site `old` was recorded
    /// in. O(1).
    pub(super) fn stands_with(&self, a: &mut Pools, new: &J<'a>, old: u32) {
        let site = self.b.entry(new.expr.node_id().index() as u32).1;
        place_site(a, site, old, (new.row.kind == Kind::Var).then(|| self.variables.var(new.row.payload)));
    }
}

/// Record `site` in the scope row of the site `old`; `var` is the variable it is
/// a reference to, `None` for a module (`Bir::set_site_row`). O(1).
pub(super) fn place_site(a: &mut Pools, site: u32, old: u32, var: Option<VarId>) {
    let scope = a.js_scope.as_mut().expect("lowering scope");
    let row = scope.sites[old as usize].row;
    match var {
        Some(var) if row == super::names::ScopeRow::GONE => scope.gone(var, site),
        _ => scope.sites[site as usize].row = row,
    }
}

/// The position of the field a `Dot` reads: its payload, plus one. O(1).
fn position(row: Row) -> FieldPos {
    FieldPos::new(row.payload.checked_sub(1).map(|at| at as i32))
}
