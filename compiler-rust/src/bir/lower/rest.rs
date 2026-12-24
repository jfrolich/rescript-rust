//! The record rest (THREE_TREES 11.4, "T4d: the record rest"):
//! `let rest = {...source without its fields a and b}` becomes
//! `let {a, b: __unused1, ...rest} = source`, and every read of `source.a`
//! after it in its list, at any depth, becomes `a`. What the backend in use
//! does in `lambda/js_pass_record_rest.rs` (js_pass_record_rest.ml).
//!
//! One walk over the lists of the unit as the splice leaves them
//! ([`materialize`]), run only in a unit in which the lowering built a rest.
//! The pass rewrites a list from its last statement to its first, and reads
//! everything after each rest again; the rule goes forward. While the walk is
//! after a rest in its list, or below a statement that is, the rest captures
//! its fields: a read is answered by one lookup. Of two rests that both
//! capture a read the one opened last has it, as in the pass, which reaches
//! the last one first.
use super::js::Pools;
use super::js_stmt::JsStmt;
use super::names::ScopeId;
use super::splice::{self, Plan};
use super::walk::{self, Mode, Outcome, Pending, Rules, Stacks};
use crate::bir::{FuncId, JsId, JsPayload, StrId, VarFlags, VarId};
use crate::emit::row::Kind;
use crate::ident::Ident;
use crate::lambda::lam_compat::LetKind;
use crate::name::Name;

/// What the rule did in one unit. Check mode reports it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::Serialize)]
pub(crate) struct Rested {
    /// Statements offered to the rule, one step each.
    pub rest_statements: usize,
    /// Nodes read to find the reads and, by the walk, the function literals.
    pub rest_nodes: usize,
    /// Fields of the rests: one step where a rest opens and one where its
    /// list closes.
    pub rest_fields: usize,
    /// Rests that became a pattern.
    pub rests: usize,
    /// Reads that became the variable of a field.
    pub rest_reads: usize,
}
impl Rested {
    /// All steps. O(1).
    #[cfg(test)]
    pub(crate) fn steps(&self) -> usize {
        self.rest_statements + self.rest_nodes + 2 * self.rest_fields
    }
}

/// The removed field a read of `source.label` becomes. 8 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Capture {
    /// Its entry of `pools.rest_fields`, which holds its variable once a
    /// read needed one.
    field: u32,
    /// Its place among the fields of its rest.
    index: u32,
}

/// A read as it is looked up. The pass compares identifiers. A local has
/// one variable in the lowering, and so has a global a source can name
/// (`State::global_value`); the `Array` of an `Array.isArray` the lowering
/// writes itself (`State::untagged_instance`) is another variable each
/// time, and no pattern of a source has that global as its record.
type Read = (VarId, StrId);

/// A rest of an open list. 8 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Rest {
    /// Its statement, counted from the start of the list.
    at: u32,
    info: JsId,
}

/// An open list. 16 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct List {
    /// The scope row of the function it stands in.
    row: u32,
    /// Its final statements so far.
    len: u32,
    /// Where its part of `Storage::rests` and of `Storage::covered` starts.
    rests: u32,
    covered: u32,
}

/// The tables of the rule. One unit has them for itself; the tests give
/// them to a second one.
#[derive(Default)]
pub(crate) struct Storage {
    /// The fields the walk is after, by the read they answer. A hash map: a
    /// pair of a variable and a label has no index of its own, and a table
    /// by both would have their product as its size.
    captures: ahash::AHashMap<Read, Capture>,
    /// What each entry of `captures` was before the open lists changed it.
    covered: Vec<(Read, Option<Capture>)>,
    lists: Vec<List>,
    rests: Vec<Rest>,
    spelling: String,
    /// The unit in hand: `State::finish` resets it, with a rest or without.
    pub(crate) done: Rested,
}

/// Where the rule makes its variables: the identifiers of the unit, dense by
/// `VarId`, and the next naming order (`State::fresh_variable`).
pub(crate) struct Fresh<'a> {
    pub(crate) idents: &'a mut Vec<Ident>,
    pub(crate) next_order: &'a mut u32,
}
impl Fresh<'_> {
    /// The name `var` prints from: that of its origin. O(1).
    pub(crate) fn name(&self, a: &Pools, var: VarId) -> Name {
        self.idents[a.vars.j_origin[var.index()].index()].name_atom()
    }
    /// A new variable. A variable of a copied function literal has no
    /// identifier of its own until now: it prints as its origin. Amortized
    /// O(1).
    pub(crate) fn variable(&mut self, a: &mut Pools, name: Name) -> VarId {
        let order = *self.next_order;
        *self.next_order = order.checked_add(1).expect("identifier order capacity");
        let var = a.new_var_id(name, order);
        for copy in self.idents.len()..var.index() {
            self.idents.push(self.idents[a.vars.j_origin[copy].index()]);
        }
        self.idents.push(Ident::new(name, order as i32, crate::ident::IdentFlags::NONE));
        var
    }
}

/// Write every rest of the unit whose root block is `root`: call it after
/// [`splice::substitute`] and before the free lists are settled, in a unit in
/// which the lowering built a rest and in no other. The lists are the
/// splice's ([`splice::open_list`]): this is the walk that puts the spliced
/// statements in them, and the replay finds them there.
///
/// Cost, whatever the number of rests and the length of what follows them:
/// one read per function header of the unit; `walk::run` over the unit; per
/// statement after a rest one step per node of its own expressions
/// ([`JsStmt::replace_members`]) and one lookup per member read of a
/// variable; two steps per field of a rest. Nothing is allocated once the
/// storage has held a unit of this size, but for the variables.
pub(crate) fn materialize<B: JsStmt>(
    js: &mut B,
    a: &mut Pools,
    root: &mut B::S,
    plan: &mut Plan<B>,
    storage: &mut Storage,
    fresh: Fresh<'_>,
    stacks: (&mut Stacks<B>, &mut Vec<B::S>),
) {
    storage.captures.clear();
    storage.covered.clear();
    storage.lists.clear();
    storage.rests.clear();
    // A bound: the literal of a spliced function is among them and is never
    // found.
    let literals = a.func_owners.iter().flatten().count();
    if literals != 0 {
        js.reserve_below(a);
    }
    let list = js.body(a, root, 0);
    let mut rules = Materialize { plan, storage, fresh, literal: Some(ScopeId::PROGRAM.0) };
    let (list, changed) = walk::run(js, a, &mut rules, list, Mode::Seal, literals, (&mut *stacks.0, stacks.1));
    storage.done.rest_nodes += stacks.0.descended;
    debug_assert!(storage.captures.is_empty() && storage.lists.is_empty(), "a field captured after its list");
    if changed {
        js.set_body_adopting(a, root, 0, list);
    } else {
        js.set_body(a, root, 0, list);
    }
}

/// The rules of the walk.
struct Materialize<'a, B: JsStmt> {
    plan: &'a mut Plan<B>,
    storage: &'a mut Storage,
    fresh: Fresh<'a>,
    /// The scope row of the literal whose body is opened next.
    literal: Option<u32>,
}

impl<B: JsStmt> Rules<B> for Materialize<'_, B> {
    /// Cost: that of [`splice::open_list`], one push.
    fn open(&mut self, js: &mut B, a: &mut Pools, list: B::L) -> (B::L, bool) {
        let storage = &mut *self.storage;
        let row = self.literal.take().unwrap_or_else(|| storage.lists.last().expect("a list around it").row);
        storage.lists.push(List { row, len: 0, rests: index(storage.rests.len()), covered: index(storage.covered.len()) });
        splice::open_list(js, a, self.plan, list)
    }

    /// Cost: O(1).
    fn enter_literal(&mut self, a: &Pools, header: FuncId) {
        let scope = a.js_scope.as_ref().expect("lowering scope");
        self.literal = Some(scope.names.scope(header).expect("a function literal has a scope row").0);
    }

    /// Cost: O(1).
    fn enter(&mut self, _: &mut B, _: &mut Pools, _: &B::S) {
        self.storage.lists.last_mut().expect("an open list").len += 1;
    }

    /// The reads of the statement's own expressions, then the fields it
    /// removes itself. A `return` of a rest is the declaration of a variable
    /// `rest` and the `return` of that. The pass leaves the statements after
    /// it as they are (js_pass_record_rest.ml:103-118), so the declaration,
    /// which is offered as final (`Mode::Off`), captures nothing: a branch
    /// that the splice decided can stand before other statements.
    /// Cost: one step, those of [`JsStmt::replace_members`] when a field is
    /// captured, one per field of a rest.
    fn step(&mut self, js: &mut B, a: &mut Pools, mut statement: B::S, mode: Mode, pending: &mut Vec<Pending<B::S>>) -> Outcome<B::S> {
        self.storage.done.rest_statements += 1;
        // Statements leave the list around it, so nothing may read that list.
        js.own(a, &mut statement);
        let row = self.storage.lists.last().expect("an open list").row;
        let rest = rest_of(js, a, &statement);
        if rest.is_some() && js.stmt_kind(a, &statement) == Kind::Return {
            let var = self.fresh.variable(a, Name::new("rest"));
            let (declaration, returned) = js.declare_returned(a, statement, LetKind::Strict, var);
            // Recorded with no function open.
            let id = js.id(a, js.value_of(a, &returned).expect("a returned value"));
            let site = a.site_of(id) as usize;
            a.js_scope.as_mut().expect("lowering scope").sites[site].row = row;
            pending.push(Pending { statement: returned, mode: Mode::Off, group: false });
            pending.push(Pending { statement: declaration, mode: Mode::Off, group: false });
            return Outcome::Replaced;
        }
        if !self.storage.captures.is_empty() {
            let Storage { captures, spelling, done, .. } = &mut *self.storage;
            let fresh = &mut self.fresh;
            let read = js.replace_members(a, &mut statement, |a, object, label| {
                let &capture = captures.get(&(object, label))?;
                done.rest_reads += 1;
                Some(variable(a, fresh, spelling, object, label, capture))
            });
            done.rest_nodes += read as usize;
        }
        if let Some((info, source)) = rest {
            self.capture(a, info, source.filter(|_| mode != Mode::Off));
        }
        Outcome::Final { statement, literals: Mode::Seal, bodies: Mode::Seal, written: true }
    }

    /// The rests of the list become patterns, a field nothing read with the
    /// variable `__unused<i>`, and what they captured is given back. Cost:
    /// one step per field of a rest of the list, one write per capture.
    fn close(&mut self, js: &mut B, a: &mut Pools, statements: &mut [B::S]) -> bool {
        let storage = &mut *self.storage;
        let List { row, rests, covered, .. } = storage.lists.pop().expect("an open list");
        let changed = storage.rests.len() > rests as usize;
        for Rest { at, info } in storage.rests.drain(rests as usize..) {
            let fields = fields_of(a, info);
            for (index, field) in fields.enumerate() {
                if a.pools.rest_fields[field].binding.is_none() {
                    spell(&mut storage.spelling, "__unused", index);
                    let var = self.fresh.variable(a, Name::new(&storage.spelling));
                    a.pools.rest_fields[field].binding = Some(var);
                }
            }
            let statement = &mut statements[at as usize];
            let var = js.declared(a, statement).expect("a declaration declares");
            js.own(a, statement);
            js.rest_pattern(a, statement);
            // The binders were written with no function open.
            let mut names = std::mem::take(&mut a.js_scope.as_mut().expect("lowering scope").names);
            names.set_home(var, ScopeId(row));
            for field in fields_of(a, info) {
                names.set_home(a.pools.rest_fields[field].binding.expect("a variable per field"), ScopeId(row));
            }
            a.js_scope.as_mut().expect("lowering scope").names = names;
            storage.done.rests += 1;
        }
        for (read, before) in storage.covered.drain(covered as usize..).rev() {
            match before {
                Some(capture) => storage.captures.insert(read, capture),
                None => storage.captures.remove(&read),
            };
        }
        changed
    }
}

impl<B: JsStmt> Materialize<'_, B> {
    /// The rest `info` of the statement in hand is a rest of its list. With
    /// a variable as `source` it captures that variable's reads from here
    /// to the end of the list; the first of two fields with one label has
    /// them (`List.assoc_opt`). Cost: one step and one lookup per field.
    fn capture(&mut self, a: &Pools, info: JsId, source: Option<VarId>) {
        let storage = &mut *self.storage;
        let at = storage.lists.last().expect("an open list").len;
        let fields = fields_of(a, info);
        storage.done.rest_fields += fields.len();
        storage.rests.push(Rest { at, info });
        let Some(source) = source else { return };
        // The last first, so the first of two is the one that stays.
        for (index, field) in fields.enumerate().rev() {
            let read = (source, a.pools.rest_fields[field].name);
            let capture = Capture { field: self::index(field), index: self::index(index) };
            storage.covered.push((read, storage.captures.insert(read, capture)));
        }
    }
}

/// The rest `statement` declares or returns, and its source when that is a
/// variable. Whether it is asked before or after the reads in `statement` are
/// replaced makes no difference: a source that became a field's variable
/// would capture its members, but no member of such a variable is looked up.
/// `s.a.b` is visited from the outside in, once, and its object is a read and
/// not a variable then. O(1).
fn rest_of<B: JsStmt>(js: &B, a: &Pools, statement: &B::S) -> Option<(JsId, Option<VarId>)> {
    if !matches!(js.stmt_kind(a, statement), Kind::Declare | Kind::Return) {
        return None;
    }
    let value = js.value_of(a, statement)?;
    if js.kind(a, value) != Kind::RecordRest {
        return None;
    }
    Some((js.info_of(a, value).expect("a rest has fields"), js.var_of(a, js.operand(a, value, 0))))
}

/// The entries of `pools.rest_fields` of the rest `info`. O(1).
fn fields_of(a: &Pools, info: JsId) -> std::ops::Range<usize> {
    let JsPayload::Rest(fields) = a.javascript(info) else { unreachable!("the information of a rest is its fields") };
    fields.start as usize..(fields.start + fields.len) as usize
}

/// The variable of the field `capture`, which a read of `object.label`
/// becomes, made at the first read of it. O(1), and the bytes of the label
/// at that read.
fn variable(a: &mut Pools, fresh: &mut Fresh<'_>, spelling: &mut String, object: VarId, label: StrId, capture: Capture) -> VarId {
    // A function or a loop between the rest and the read is between the
    // source's binder and the read too.
    let captured = a.vars.flags(object).0 & VarFlags::CAPTURED;
    let var = match a.pools.rest_fields[capture.field as usize].binding {
        Some(var) => var,
        None => {
            // `field_ident_name`: a label that `Js_dump_property.property_key`
            // prints as it is.
            let text = a.text(label);
            let name = if text != "__proto__" && !text.starts_with('\\') && crate::js_ir::printer::property_access_uses_dot(text) {
                Name::new(text)
            } else {
                spell(spelling, "__rest_field", capture.index as usize);
                Name::new(spelling)
            };
            let var = fresh.variable(a, name);
            a.pools.rest_fields[capture.field as usize].binding = Some(var);
            var
        }
    };
    a.vars.flags[var.index()].0 |= captured;
    var
}

/// `<base><index>` in the kept buffer. O(digits).
fn spell(spelling: &mut String, base: &str, index: usize) {
    use std::fmt::Write;
    spelling.clear();
    write!(spelling, "{base}{index}").expect("a string takes every write");
}

/// A `u32` index. O(1).
fn index(len: usize) -> u32 {
    u32::try_from(len).expect("rest table capacity")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<Capture>(), 8);
        assert_eq!(std::mem::size_of::<Rest>(), 8);
        assert_eq!(std::mem::size_of::<List>(), 16);
    }
}
