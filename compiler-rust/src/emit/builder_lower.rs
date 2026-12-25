//! What the lowering reads and changes in statements that stand (its interface
//! `JsStmt`), beside the constructors: walks over a whole statement, the parts
//! it takes out of one, the block literals it finds by their variable, and the
//! member reads it replaces (THREE_TREES 11.4, "T6v: the builder behind the
//! interface, design"). Nothing here recurses; a walk uses the builder's kept
//! stacks.
use super::builder::{Builder, J, Kind, List, Parameters, Reference, Row, S, flag, recycle};
use super::builder_copy::{Fresh, Node, Released};
use super::builder_shape::{Operand, argument_value_mut, element_value_mut, property_value_mut};
use super::sourcemap::held;
use crate::lambda::LamLoc;
use oxc_ast::ast::*;
use oxc_span::{GetSpan, GetSpanMut, SPAN};

/// The immutable block literal a variable is declared by, by the ids of its
/// nodes: the literal itself stands in its statement. 12 bytes.
#[derive(Clone, Copy, Debug)]
struct Declared {
    literal: u32,
    first: u32,
    len: u32,
}

/// An element of a [`Declared`] literal. 12 bytes.
#[derive(Clone, Copy, Debug)]
enum Element {
    /// The node and its position.
    Node(u32, Option<LamLoc>),
    /// One that is not written, and whether it is the unit value.
    Undefined { unit: bool },
}

/// The block literals by the variable that declares them, and the reads to
/// write.
#[derive(Default)]
pub(super) struct Blocks<'a> {
    /// By variable its row of `declared` plus one, 0 for none.
    of_var: Vec<u32>,
    declared: Vec<Declared>,
    /// The elements, a run per block.
    elements: Vec<Element>,
    /// What [`Builder::replace_read`] put for a read, by the payload of its row.
    reads: Vec<Option<J<'a>>>,
}

impl Blocks<'_> {
    /// O(1): the capacity stays.
    pub(super) fn clear(&mut self) {
        self.of_var.clear();
        self.declared.clear();
        self.elements.clear();
        self.reads.clear();
    }
    /// For a builder of another arena. O(1).
    pub(super) fn emptied<'b>(self) -> Blocks<'b> {
        Blocks { of_var: self.of_var, declared: self.declared, elements: self.elements, reads: recycle(self.reads) }
    }
}

/// What an [`Builder::imports`] walk finds. 8 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Module {
    Import(u32),
    /// The module of a `Some(value)` that prints as a call.
    Option,
}

impl<'a> Builder<'a> {
    /// `call` prints with the annotation that it is pure. O(1).
    pub fn annotate(&mut self, call: &mut J<'a>) {
        let Expression::CallExpression(node) = &mut call.expr else { panic!("the annotation of a call") };
        node.pure = true;
    }

    /// The flags `flags` of `e`, which the caller knows it has. O(1).
    pub fn assume(&mut self, e: &mut J<'a>, flags: u16) {
        e.row.flags |= flags;
        self.rows[e.expr.node_id().index()] = e.row;
    }

    /// Write the status of a `Declare` or a `Rest` ([`Builder::status`]). O(1).
    pub fn set_status(&mut self, statement: &mut S<'a>, status: u8) {
        assert!(matches!(statement.row.kind, Kind::Declare | Kind::Rest), "not a declaration");
        statement.row.aux = statement.row.aux & 0b11 | status << 2;
        self.rows[statement.stmt.node_id().index()].aux = statement.row.aux;
    }

    /// [`Builder::copy`] of a statement.
    pub fn copy_statement_whole(&mut self, statement: &S<'a>, fresh: &mut impl Fresh) -> S<'a> {
        let copy = self.copy_nodes(Some(Node::Statement(&statement.stmt)), List::EMPTY, fresh);
        self.take(copy, 0)
    }

    /// [`Builder::references`] of a whole statement, its lists too; a function
    /// literal is not entered. Returns the nodes read, the statement counted.
    pub fn references_of(&mut self, statement: &S<'a>, mut visit: impl FnMut(Reference)) -> u32 {
        let mut work: Vec<Node<'_, 'a>> = recycle(std::mem::take(&mut self.tasks));
        let mut read = 0;
        work.push(Node::Statement(&statement.stmt));
        while let Some(node) = work.pop() {
            read += 1;
            if let Node::Expression(expr) = node {
                let id = expr.node_id().index() as u32;
                let row = self.rows[id as usize];
                match row.kind {
                    Kind::Var => visit(Reference::Var { variable: row.payload, id }),
                    Kind::Named => visit(Reference::Named { id }),
                    Kind::Fun => visit(Reference::Function(row.payload)),
                    Kind::Qualified => visit(Reference::Import { import: self.imported(row).import, id }),
                    _ => {}
                }
                if matches!(row.kind, Kind::Var | Kind::Named | Kind::Fun | Kind::Qualified | Kind::Json | Kind::Raw) {
                    continue;
                }
                if let Some(target) = self.assigned(expr, row) {
                    read += 1;
                    visit(Reference::Var { variable: self.rows[target as usize].payload, id: target });
                }
            }
            self.parts(node, |part| work.push(part));
        }
        self.tasks = recycle(work);
        read
    }

    /// The ids of the references and of the function literals in the statements
    /// that `is` accepts and in the bodies of those literals (the lowering's
    /// `JsStmt::inside`); `visit` says whether a literal is entered. Every list
    /// is in its place. One look at each statement of the unit, and one step per
    /// node read, which is returned.
    pub fn inside(&mut self, mut is: impl FnMut(&S<'a>) -> bool, mut visit: impl FnMut(u32) -> bool) -> u32 {
        let mut work: Vec<Node<'_, 'a>> = recycle(std::mem::take(&mut self.tasks));
        let mut read = 0;
        for statement in self.pool.iter().flatten() {
            if !is(statement) {
                continue;
            }
            work.push(Node::Statement(&statement.stmt));
            while let Some(node) = work.pop() {
                read += 1;
                if let Node::Expression(expr) = node {
                    let id = expr.node_id().index() as u32;
                    let row = self.rows[id as usize];
                    match row.kind {
                        Kind::Var => {
                            visit(id);
                            continue;
                        }
                        Kind::Fun => {
                            if visit(id) {
                                work.extend(self.body_in_flight(row.payload));
                            }
                            continue;
                        }
                        Kind::Named | Kind::Qualified | Kind::Json | Kind::Raw => continue,
                        _ => {}
                    }
                    if let Some(target) = self.assigned(expr, row) {
                        read += 1;
                        visit(target);
                    }
                }
                self.parts(node, |part| work.push(part));
            }
        }
        self.tasks = recycle(work);
        read
    }

    /// The references to imported modules in `statement`, in the order of print,
    /// in its lists and in the bodies of its function literals too, until
    /// `visit` returns true. Returns the nodes read.
    pub fn imports(&mut self, statement: &S<'a>, mut visit: impl FnMut(Module) -> bool) -> u32 {
        let mut work: Vec<Node<'_, 'a>> = recycle(std::mem::take(&mut self.tasks));
        let mut read = 0;
        work.push(Node::Statement(&statement.stmt));
        while let Some(node) = work.pop() {
            read += 1;
            let from = work.len();
            if let Node::Expression(expr) = node {
                let row = self.row(expr);
                let found = match row.kind {
                    Kind::Qualified => Some(Module::Import(self.imported(row).import)),
                    Kind::Optional if row.aux == 0 => Some(Module::Option),
                    Kind::Bin => match self.written(expr, row).map(|target| self.rows[target as usize]) {
                        Some(target) if target.kind == Kind::Qualified => Some(Module::Import(self.imported(target).import)),
                        _ => None,
                    },
                    _ => None,
                };
                if found.is_some_and(&mut visit) {
                    break;
                }
                match row.kind {
                    Kind::Qualified | Kind::Json | Kind::Raw => continue,
                    Kind::Fun => work.extend(self.body_in_flight(row.payload)),
                    _ => {}
                }
            }
            self.parts(node, |part| work.push(part));
            work[from..].reverse();
        }
        self.tasks = recycle(work);
        read
    }

    /// Whether `statement` runs no code that can be observed
    /// (`js_analyzer.ml`, `statement_no_side_effects`), read from the rows of its
    /// values: a statement's own row does not say it, since its lists change
    /// after it is made. `gone` is asked for the variable of each declaration.
    /// One step per node read, up to the first effect.
    pub fn effect_free(&mut self, statement: &S<'a>, mut gone: impl FnMut(u32) -> bool) -> bool {
        let mut work: Vec<Node<'_, 'a>> = recycle(std::mem::take(&mut self.tasks));
        let (mut steps, mut free) = (0, true);
        work.push(Node::Statement(&statement.stmt));
        while free && let Some(node) = work.pop() {
            steps += 1;
            free = match node {
                Node::Expression(value) => self.row(value).has(flag::STRICT),
                Node::Statement(stmt) => {
                    let row = self.statement_row(stmt);
                    match row.kind {
                        Kind::Exp | Kind::Return => {
                            let mut strict = true;
                            Self::each_own(stmt, |value| strict &= self.row(value).has(flag::STRICT));
                            strict
                        }
                        Kind::Declare => gone(row.payload),
                        Kind::Block | Kind::If | Kind::While | Kind::ForRange | Kind::ForRangeExisting | Kind::Switch | Kind::Try => {
                            self.parts(node, |part| work.push(part));
                            true
                        }
                        _ => false,
                    }
                }
                Node::End(_) => unreachable!("a node of a copy's list"),
            };
        }
        self.tasks = recycle(work);
        self.steps += steps;
        free
    }

    /// The value of the `Declare` `statement`, taken out: it declares its
    /// variable without one from here. One step.
    pub fn take_initialiser(&mut self, statement: &mut S<'a>) -> Option<J<'a>> {
        assert!(statement.row.kind == Kind::Declare, "not a declaration");
        let Statement::VariableDeclaration(node) = &mut statement.stmt else { unreachable!("a declaration") };
        self.steps += 1;
        let expr = node.declarations[0].init.take()?;
        self.forget_block(statement.row.payload);
        Some(J { row: self.row(&expr), expr })
    }

    /// The test and the two lists of an `if` as blocks, none for an else-list
    /// without a statement. One step for the `if` and one per block; no
    /// statement of a list is read, so a block holds what the `if` says it may.
    pub fn take_branches(&mut self, statement: S<'a>) -> (J<'a>, S<'a>, Option<S<'a>>) {
        let row = statement.row;
        let Statement::IfStatement(node) = statement.stmt else { panic!("not an if statement") };
        let node = node.unbox();
        self.steps += 1;
        let test = J { row: self.row(&node.test), expr: node.test };
        let block = Self::statement(Kind::Block, row.flags);
        let then = self.attach_statement(node.consequent, block);
        let otherwise = node.alternate.map(|branch| self.attach_statement(branch, block)).filter(|branch| !self.is_empty_block(branch));
        (test, then, otherwise)
    }

    /// The `Declare` `statement` of a [`Kind::RecordRest`] as the pattern
    /// `let {label: field, ...variable} = source` ([`Builder::rest`]), `fields`
    /// as that takes them; `info` is the lowering's id of them
    /// ([`Builder::rest_info`]). It keeps its kind, its status and its span.
    pub fn rest_pattern<'s>(&mut self, statement: &mut S<'a>, fields: impl ExactSizeIterator<Item = (&'s str, Option<u32>)>, info: u32) {
        let (row, span) = (statement.row, statement.stmt.span());
        let Statement::VariableDeclaration(node) = &mut statement.stmt else { panic!("not a declaration") };
        let value = node.declarations[0].init.take().expect("a declaration with a value");
        assert!(self.row(&value).kind == Kind::RecordRest, "not the declaration of a record rest");
        let Expression::CallExpression(call) = value else { unreachable!("a rest is a call") };
        let source = match call.unbox().arguments.pop() {
            Some(mut source) => {
                let slot = argument_value_mut(&mut source);
                let expr = std::mem::replace(slot, Expression::new_null_literal(SPAN, &self.ast));
                J { row: self.row(&expr), expr }
            }
            None => self.undefined(true),
        };
        *statement = self.rest(row.payload, row.aux, fields, source);
        *statement.stmt.span_mut() = span;
        self.rows.set_fact(statement.stmt.node_id().index(), info);
    }

    /// The lowering's id of the fields of a rest declaration. O(1).
    pub fn rest_info(&self, statement: &S<'a>) -> u32 {
        assert!(statement.row.kind == Kind::Rest, "not a record rest");
        self.rows.with_fact(statement.stmt.node_id().index()).1
    }

    /// The id of the function literal of `header` while it is live. O(1).
    pub fn literal(&self, header: u32) -> Option<u32> {
        self.literal_ids.get(header as usize).copied().filter(|id| *id != 0)
    }

    /// The body of the function literal of `header`, whose statements are the
    /// caller's: the literal stays, empty, to be released, and is not live from
    /// here. One step and one per statement.
    pub fn take_function(&mut self, header: u32) -> List {
        let body = self.literal_body(header);
        self.literals[header as usize] = List::EMPTY;
        self.literal_ids[header as usize] = 0;
        self.steps += body.len() as u64;
        body
    }

    /// Element `index` of the block literal the `Declare` `statement` declares,
    /// taken out for `with`, a reference to the variable that has it from here.
    /// O(log of the elements not written); no step. Panics on another statement
    /// and on an element that is not written.
    pub fn exchange_element(&mut self, statement: &mut S<'a>, index: usize, with: J<'a>) -> J<'a> {
        let Statement::VariableDeclaration(node) = &mut statement.stmt else { panic!("not a declaration") };
        let literal = node.declarations[0].init.as_mut().expect("a declaration with a value");
        let row = self.row(literal);
        assert!(row.kind == Kind::BlockLit, "not the declaration of a block literal");
        let slot = match literal {
            Expression::ArrayExpression(node) => element_value_mut(&mut node.elements[index]),
            Expression::ObjectExpression(node) => {
                let at = self.property_of(row, index).expect("an element that is written");
                property_value_mut(&mut node.properties[at])
            }
            _ => unreachable!("a block literal is an array or an object"),
        };
        let expr = std::mem::replace(slot, with.expr);
        // The literal has at least the facts it had: a reference has every one.
        let purity = self.purity(literal, row);
        self.rows[literal.node_id().index()].flags |= purity;
        J { row: self.row(&expr), expr }
    }

    /// `variable` is declared by `value`: a block literal nothing changes is
    /// found by it from here ([`Builder::declared_block`]). O(1) for another
    /// value, else one read per element.
    pub(super) fn hold_block(&mut self, variable: u32, value: &Expression<'a>) {
        let row = self.row(value);
        if row.kind != Kind::BlockLit || row.aux != 0 {
            return;
        }
        let (first, len) = (self.blocks.elements.len() as u32, self.arity(value) as u32);
        for index in 0..len {
            let element = match self.operand(value, index as usize) {
                Operand::Node(element) => {
                    Element::Node(element.node_id().index() as u32, self.position(element))
                }
                Operand::Undefined { unit } => Element::Undefined { unit },
                Operand::Written(_) | Operand::Block(_) | Operand::Item { .. } => unreachable!("an element of a block literal"),
            };
            self.blocks.elements.push(element);
        }
        let at = variable as usize;
        if self.blocks.of_var.len() <= at {
            self.blocks.of_var.resize(at + 1, 0);
        }
        self.blocks.declared.push(Declared { literal: value.node_id().index() as u32, first, len });
        self.blocks.of_var[at] = self.blocks.declared.len() as u32;
    }

    /// The declaration of `variable` or its value is gone. O(1).
    pub(super) fn forget_block(&mut self, variable: u32) {
        if let Some(block) = self.blocks.of_var.get_mut(variable as usize) {
            *block = 0;
        }
    }

    /// The block literal `variable` is declared by, for [`Builder::literal_of`]
    /// and [`Builder::item`]. O(1).
    pub fn declared_block(&self, variable: u32) -> Option<u32> {
        self.blocks.of_var.get(variable as usize)?.checked_sub(1)
    }
    /// The id of the literal `block` and the number of its elements. O(1).
    pub fn literal_of(&self, block: u32) -> (u32, u32) {
        let Declared { literal, len, .. } = self.blocks.declared[block as usize];
        (literal, len)
    }
    /// Element `index` of the literal `block`, as it is now: what was put in its
    /// place, when something was. O(1) and one read per replacement of it.
    pub fn item<'r>(&self, block: u32, index: u32) -> Operand<'r, 'a> {
        let Declared { first, len, .. } = self.blocks.declared[block as usize];
        assert!(index < len, "element {index} of a block of {len}");
        let (mut id, mut loc) = match self.blocks.elements[(first + index) as usize] {
            Element::Node(id, loc) => (id, loc),
            Element::Undefined { unit } => return Operand::Undefined { unit },
        };
        while let (row, now) = self.rows.with_fact(id as usize)
            && row.has(flag::MOVED)
        {
            (id, loc) = (now, None);
        }
        Operand::Item { id, loc }
    }
    /// The position of an operand read where it is. O(1).
    pub fn position_at(&self, operand: Operand<'_, 'a>) -> Option<LamLoc> {
        match operand {
            Operand::Node(expr) => self.position(expr),
            Operand::Written(target) => held(target.span()),
            Operand::Item { loc, .. } => loc,
            Operand::Block(_) | Operand::Undefined { .. } => None,
        }
    }

    /// The read of the node `read` becomes `with`, which nothing holds: written
    /// by [`Builder::write_reads`], known to [`Builder::item`] and to
    /// [`Builder::above`] at once. The caller gives back what the read held.
    /// O(1).
    pub fn replace_read(&mut self, read: u32, with: J<'a>) {
        let place = self.above(read);
        let id = with.expr.node_id().index();
        self.rows.put(id, place);
        self.forward(read, id as u32);
        self.rows[read as usize].payload = self.blocks.reads.len() as u32;
        self.blocks.reads.push(Some(with));
    }

    /// Node `new` stands where `old` stood ([`Builder::item`]). O(1).
    pub(super) fn forward(&mut self, old: u32, new: u32) {
        self.rows[old as usize].flags |= flag::MOVED;
        self.rows.set_fact(old as usize, new);
    }

    /// Write every read [`Builder::replace_read`] was given: nothing in a unit
    /// without one, else [`Builder::substitute_parameters`] of each statement in
    /// flight, so one step per node of the unit's expressions. Every list is in
    /// place.
    pub fn write_reads(&mut self) {
        if self.blocks.reads.is_empty() {
            return;
        }
        let mut written = 0;
        for at in 0..self.pool.len() {
            let Some(mut statement) = self.pool[at].take() else { continue };
            written += self.substitute_parameters(&mut statement, &mut Reads) as usize;
            self.pool[at] = Some(statement);
        }
        assert_eq!(written, self.blocks.reads.len(), "a replaced read that stands nowhere");
        self.blocks.reads.clear();
    }
}

/// The reads of [`Builder::write_reads`].
struct Reads;
impl<'a> Parameters<'a> for Reads {
    fn replaces(&self, row: Row) -> bool {
        matches!(row.kind, Kind::Dot | Kind::Index) && row.has(flag::MOVED)
    }
    fn replaced(&mut self, b: &mut Builder<'a>, old: &Expression<'a>) -> Option<J<'a>> {
        let at = b.row(old).payload as usize;
        Some(b.blocks.reads[at].take().expect("a read written twice"))
    }
    fn truth(&mut self, _: &Builder<'a>, _: &Expression<'a>) -> Option<bool> {
        None
    }
    fn released(&mut self, _: Released) {
        unreachable!("nothing is dropped")
    }
}
