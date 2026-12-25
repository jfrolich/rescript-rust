//! Tests of the statement functions THREE_TREES 11.4, "T6x-e and T6x-f:
//! the fold reads where its rows are" adds to the interface, on J rows.
//! Each builds a small tree, calls the function, and compares the result
//! with what the code of trunk gives for the same tree, run on the rows
//! themselves in a second arena that starts equal.
use super::S;
use crate::bir::j::rows::tests::{Unit, chain, copy_on_rows, unit};
use crate::bir::j::rows::{E, Rows};
use crate::bir::lower::js::Js;
use crate::bir::lower::js_stmt::JsStmt;
use crate::bir::{Bir, JsPayload, NodeId, VarId, View};
use crate::name::Name;
use crate::emit::row::Kind;
use crate::lambda::LamLoc;
use crate::lambda::lam_compat::LetKind;

/// A block of `width` statements: `x;` but for statement `width / 2`,
/// `let f = x;`.
fn block(r: &mut Rows, u: &mut Unit, width: u32) -> S {
    let a = &mut u.b;
    let mut statements = Vec::new();
    for index in 0..width {
        let x = r.var(a, u.x);
        statements.push(if index == width / 2 {
            r.declare(a, LetKind::Strict, u.f, Some(x))
        } else {
            r.exp(a, x)
        });
    }
    let list = r.list(a, width, statements.into_iter());
    r.block_of(a, list)
}

/// The rows of the statements of `block`, read from the arena.
fn rows(a: &Bir, block: &S) -> Vec<NodeId> {
    let View::SBlock { statements } = a.view(block.0) else { panic!("a block") };
    statements.to_vec()
}

/// What the fold reads of a statement: its id, kind, variable and the id
/// of its value.
fn read(r: &Rows, a: &Bir, s: &S) -> (u32, Kind, Option<VarId>, Option<u32>) {
    (
        r.stmt_id(a, s),
        r.stmt_kind(a, s),
        r.declared(a, s),
        r.value_of(a, s).map(|value| r.id(a, value)),
    )
}

/// The length of a block is the number of its statements, at any width,
/// and the read counts no step.
#[test]
fn the_length_of_a_block_is_the_number_of_its_statements() {
    for width in [0, 5, 1_000] {
        let mut u = unit();
        let mut r = Rows::default();
        let b = block(&mut r, &mut u, width);
        let steps = r.steps();
        assert_eq!(r.block_len(&u.b, &b), width);
        assert_eq!(r.steps(), steps);
        r.release_stmt(&mut u.b, b);
    }
}

/// A statement of a block read by its index is the statement at that row,
/// the read counts no step and reads the same number of rows at 1,000 and
/// at 10,000 statements, whatever the index.
#[test]
fn a_statement_of_a_block_is_read_by_its_index_where_it_is() {
    let mut reads = Vec::new();
    for width in [1_000u32, 10_000] {
        let mut u = unit();
        let mut r = Rows::default();
        let b = block(&mut r, &mut u, width);
        let rows = rows(&u.b, &b);
        let steps = r.steps();
        for index in [0, width / 2, width - 1] {
            u.b.steps.set(0);
            let ours = r.with_block_stmt(&u.b, &b, index, |s| read(&r, &u.b, s));
            reads.push(u.b.steps.get());
            assert_eq!(ours, read(&r, &u.b, &S(rows[index as usize])));
        }
        assert_eq!(r.steps(), steps);
        r.release_stmt(&mut u.b, b);
    }
    // A declaration reads one row more than an expression statement (its
    // value's); the position and the width change nothing.
    assert_eq!(reads[0], reads[2]);
    assert_eq!(reads[..3], reads[3..]);
}

/// A statement of a block lent with the implementation and the pools is
/// changed in place as trunk changed it at its row, and the lend counts no
/// step.
#[test]
fn a_statement_of_a_block_is_lent_to_an_edit_where_it_is() {
    let (mut left, mut right) = (unit(), unit());
    let (mut r, mut t) = (Rows::default(), Rows::default());
    let mut ours = block(&mut r, &mut left, 5);
    let theirs = block(&mut t, &mut right, 5);
    let steps = r.steps();
    let kind = r.lend_block_stmt(&mut left.b, &mut ours, 3, |js, a, s| {
        js.locate_stmt(a, s, LamLoc::NONE);
        js.stmt_kind(a, s)
    });
    assert_eq!(r.steps(), steps);
    let mut statement = S(rows(&right.b, &theirs)[3]);
    t.locate_stmt(&mut right.b, &mut statement, LamLoc::NONE);
    assert_eq!(kind, t.stmt_kind(&right.b, &statement));
    assert_eq!(left.b.dump(), right.b.dump());
    r.release_stmt(&mut left.b, ours);
    t.release_stmt(&mut right.b, theirs);
}

/// A statement taken out of a block by its index and released leaves the
/// arena as trunk's `release_row` left it (`Bir::detach` and
/// `Bir::release` of the row); the statements after it keep their
/// indexes; the take counts one step; the block is released with its hole.
#[test]
fn a_statement_taken_out_of_a_block_leaves_a_hole() {
    let (mut left, mut right) = (unit(), unit());
    let (mut r, t) = (Rows::default(), Rows::default());
    let mut ours = block(&mut r, &mut left, 5);
    let theirs = block(&mut Rows::default(), &mut right, 5);
    let before = rows(&left.b, &ours);
    let steps = r.steps();
    let taken = r.take_block_stmt(&mut left.b, &mut ours, 2);
    assert_eq!(r.steps(), steps + 1);
    assert_eq!(taken.0, before[2]);
    r.release_stmt(&mut left.b, taken);
    let row = rows(&right.b, &theirs)[2];
    right.b.detach(row);
    right.b.release(row);
    assert_eq!(left.b.dump(), right.b.dump());
    assert_eq!(r.block_len(&left.b, &ours), 5);
    for index in [3, 4] {
        let id = r.with_block_stmt(&left.b, &ours, index, |s| r.stmt_id(&left.b, s));
        assert_eq!(id, before[index as usize].0);
    }
    r.release_stmt(&mut left.b, ours);
    right.b.release(NodeId(t.stmt_id(&right.b, &theirs)));
    assert_eq!(left.b.dump(), right.b.dump());
}

/// A hole is not read: the two readers and a second take panic on it.
#[test]
#[should_panic(expected = "a statement taken out of its block")]
fn a_hole_of_a_block_is_not_read() {
    let mut u = unit();
    let mut r = Rows::default();
    let mut b = block(&mut r, &mut u, 3);
    let taken = r.take_block_stmt(&mut u.b, &mut b, 1);
    r.release_stmt(&mut u.b, taken);
    r.with_block_stmt(&u.b, &b, 1, |_| ());
}

/// `let t = x.name.name...`, `depth` reads deep, for a fresh variable `t`.
fn declaration(r: &mut Rows, u: &mut Unit, depth: u32) -> S {
    let value = chain(r, u, depth);
    let t = u.b.new_var_id(Name::new("t"), 3);
    r.declare(&mut u.b, LetKind::Strict, t, Some(value))
}

/// The value of a statement the caller holds is copied with the functions
/// of the expression half: the reference `value_of` gives borrows the
/// statement and not the pools. The copy is the one trunk made of the
/// initialiser at its row, and of a leaf without cold data `copy_leaf`.
#[test]
fn the_value_of_a_statement_in_hand_is_copied_without_a_function_of_its_own() {
    let (mut left, mut right) = (unit(), unit());
    let (mut r, mut t) = (Rows::default(), Rows::default());
    let ours = declaration(&mut r, &mut left, 7);
    let theirs = declaration(&mut t, &mut right, 7);
    let (mut made, mut expected) = (Vec::new(), Vec::new());
    let value = r.value_of(&left.b, &ours).expect("an initialiser");
    let copy = r.copy_members(&mut left.b, value, |id| made.push(id));
    let initialiser = t.value_of(&right.b, &theirs).expect("an initialiser");
    let trunk = copy_on_rows(&mut t, &mut right.b, initialiser, &mut expected);
    assert_eq!(made, expected);
    assert_eq!(left.b.dump(), right.b.dump());
    r.release(&mut left.b, copy);
    t.release(&mut right.b, trunk);
    let (ours, theirs) = (declaration(&mut r, &mut left, 0), declaration(&mut t, &mut right, 0));
    let value = r.value_of(&left.b, &ours).expect("an initialiser");
    let copy = r.copy_leaf(&mut left.b, value);
    let initialiser = t.value_of(&right.b, &theirs).expect("an initialiser");
    let trunk = t.copy_leaf(&mut right.b, initialiser);
    assert_eq!(left.b.dump(), right.b.dump());
    r.release(&mut left.b, copy);
    t.release(&mut right.b, trunk);
}

/// `f(x, x, ..)` with `uses` references to `x` as arguments, after `pad`
/// arguments that refer to `f`, as an expression statement.
fn call(r: &mut Rows, u: &mut Unit, pad: u32, uses: u32) -> S {
    let a = &mut u.b;
    let info = a.js_info(JsPayload::Call(Default::default()));
    let callee = r.var(a, u.f);
    let mark = r.mark();
    for _ in 0..pad {
        let value = r.var(a, u.f);
        r.push(value);
    }
    for _ in 0..uses {
        let value = r.var(a, u.x);
        r.push(value);
    }
    let call = r.call(a, callee, mark, info);
    r.exp(a, call)
}

/// The references a substitution finds, replaced by trunk's code: each
/// site of `x` that stands in the statement, from the last recorded, is
/// written over with a fresh reference to `f` (`Bir::replace`).
fn replace_at_sites(r: &mut Rows, u: &mut Unit) -> u32 {
    let scope = u.b.js_scope.as_ref().expect("sites");
    let mut at = scope.site_heads[u.x.index()];
    let mut nodes = Vec::new();
    while at != 0 {
        let site = scope.sites[at as usize - 1];
        at = site.next;
        if site.node != NodeId(u32::MAX) {
            nodes.push(site.node);
        }
    }
    for &node in &nodes {
        let copy: E = r.var(&mut u.b, u.f);
        u.b.replace(node, copy.0);
    }
    nodes.len() as u32
}

/// `substitute` replaces the references trunk replaced at their sites and
/// leaves the same arena; it returns their number; its steps are one a
/// node read, linear from 1,000 to 10,000 references, and it stops at the
/// last reference it was asked for.
#[test]
fn the_references_to_a_variable_in_a_statement_are_replaced_where_they_are() {
    let mut counts = [0; 2];
    for (at, uses) in [1_000u32, 10_000].into_iter().enumerate() {
        let (mut left, mut right) = (unit(), unit());
        let (mut r, mut t) = (Rows::default(), Rows::default());
        let mut ours = call(&mut r, &mut left, 3, uses);
        let theirs = call(&mut t, &mut right, 3, uses);
        let id = r.stmt_id(&left.b, &ours);
        let before = r.steps();
        let f = left.f;
        let replaced = r.substitute(&mut left.b, &mut ours, left.x, uses, |js, a| js.var(a, f));
        counts[at] = r.steps() - before;
        assert_eq!(replaced, uses);
        assert_eq!(r.stmt_id(&left.b, &ours), id);
        assert_eq!(replace_at_sites(&mut t, &mut right), uses);
        assert_eq!(left.b.dump(), right.b.dump());
        assert_eq!(left.b.js_scope.as_ref().unwrap().uses[left.x.index()].remaining, 0);
        r.release_stmt(&mut left.b, ours);
        t.release_stmt(&mut right.b, theirs);
    }
    // The statement and the call, then per reference its node and the
    // reference `make` builds; the callee and the padding are not reached.
    assert_eq!(counts[1] - 2, 10 * (counts[0] - 2));
    // Asked for fewer than there are, it stops there and leaves the rest.
    let mut u = unit();
    let mut r = Rows::default();
    let mut s = call(&mut r, &mut u, 0, 5);
    let f = u.f;
    assert_eq!(r.substitute(&mut u.b, &mut s, u.x, 2, |js, a| js.var(a, f)), 2);
    assert_eq!(u.b.js_scope.as_ref().unwrap().uses[u.x.index()].remaining, 3);
    // Asked for none, it reads nothing.
    let before = r.steps();
    assert_eq!(r.substitute(&mut u.b, &mut s, u.x, 0, |js, a| js.var(a, f)), 0);
    assert_eq!(r.steps(), before);
    r.release_stmt(&mut u.b, s);
}

/// `f(x, x.name, function () { return f(x, x); }, x);`: references to `x`
/// at two depths and inside a function literal. The references inside the
/// literal are built first, so the order of the sites (newest first: the
/// last argument, the object of the read, the first argument, then the
/// two of the literal) is not the order of the walk (the last argument,
/// the two of the literal, the object, the first argument).
fn nested(r: &mut Rows, u: &mut Unit) -> S {
    let a = &mut u.b;
    let header = a.function_header(crate::bir::VarSpan { start: 0, len: 0 }, Default::default(), LamLoc::NONE);
    let info = a.js_info(JsPayload::Call(Default::default()));
    let callee = r.var(a, u.f);
    let mark = r.mark();
    for _ in 0..2 {
        let value = r.var(a, u.x);
        r.push(value);
    }
    let inner = r.call(a, callee, mark, info);
    let returned = r.return_(a, inner);
    let body = r.list(a, 1, std::iter::once(returned));
    let function = r.function(a, header, body);
    let info = a.js_info(JsPayload::Call(Default::default()));
    let callee = r.var(a, u.f);
    let mark = r.mark();
    let first = r.var(a, u.x);
    r.push(first);
    let object = r.var(a, u.x);
    let read = r.dot(a, object, u.name, crate::js_ir::arena::FieldPos::NONE, false);
    r.push(read);
    r.push(function);
    let last = r.var(a, u.x);
    r.push(last);
    let call = r.call(a, callee, mark, info);
    r.exp(a, call)
}

/// THREE_TREES 11.4, "T6x-e and T6x-f: the fold reads where its rows are",
/// decision 16: where the order of the walk and the order of the sites
/// differ, `substitute` still leaves the arena trunk's replacement at the
/// sites leaves: every node at the same id, the same counts. What differs
/// is the site each copy got (a copy is a new `Var`, recorded when it is
/// made, so the copies' sites are in the order they were made): the two
/// site tables hold the same nodes for `f`, in another order.
#[test]
fn a_substitution_at_two_depths_and_inside_a_function_is_trunks_but_for_the_order_of_the_new_sites() {
    let (mut left, mut right) = (unit(), unit());
    let (mut r, mut t) = (Rows::default(), Rows::default());
    let mut ours = nested(&mut r, &mut left);
    let theirs = nested(&mut t, &mut right);
    let f = left.f;
    assert_eq!(r.substitute(&mut left.b, &mut ours, left.x, 5, |js, a| js.var(a, f)), 5);
    assert_eq!(replace_at_sites(&mut t, &mut right), 5);
    assert_eq!(left.b.dump(), right.b.dump());
    let sites = |u: &Unit, var: VarId| {
        let scope = u.b.js_scope.as_ref().expect("sites");
        let (mut at, mut nodes) = (scope.site_heads[var.index()], Vec::new());
        while at != 0 {
            let site = scope.sites[at as usize - 1];
            at = site.next;
            if site.node != NodeId(u32::MAX) {
                nodes.push(site.node);
            }
        }
        nodes
    };
    assert!(sites(&left, left.x).is_empty() && sites(&right, right.x).is_empty());
    let (ours_f, mut theirs_f) = (sites(&left, left.f), sites(&right, right.f));
    assert_eq!(ours_f.len(), 7);
    // The same nodes; the five copies in the order each side made them.
    assert_ne!(ours_f, theirs_f, "the walk and the sites agree on this shape: the test shows nothing");
    let mut sorted = ours_f.clone();
    sorted.sort();
    theirs_f.sort();
    assert_eq!(sorted, theirs_f);
    let scope = |u: &Unit| u.b.js_scope.as_ref().unwrap().uses[u.f.index()];
    assert_eq!(scope(&left), scope(&right));
    r.release_stmt(&mut left.b, ours);
    t.release_stmt(&mut right.b, theirs);
}

/// A call that is asked for fewer references than the statement holds
/// stops at the last it was asked for: its steps depend on what it was
/// asked for and not on what is left. With `asked` of `uses` references
/// in a flat call the walk reads the statement, the call and `asked`
/// arguments, and `make` builds `asked` references: asked for 100 it costs
/// the same with 1,000 and with 10,000 references, and each further
/// reference asked for costs two steps.
#[test]
fn a_substitution_that_stops_with_references_left_reads_no_further() {
    let steps = |uses: u32, asked: u32| {
        let mut u = unit();
        let mut r = Rows::default();
        let mut s = call(&mut r, &mut u, 3, uses);
        let f = u.f;
        let before = r.steps();
        assert_eq!(r.substitute(&mut u.b, &mut s, u.x, asked, |js, a| js.var(a, f)), asked);
        let steps = r.steps() - before;
        assert_eq!(u.b.js_scope.as_ref().unwrap().uses[u.x.index()].remaining, uses - asked);
        r.release_stmt(&mut u.b, s);
        steps
    };
    assert_eq!(steps(10_000, 100), steps(1_000, 100));
    assert_eq!(steps(10_000, 1_000) - steps(10_000, 100), 2 * 900);
    assert_eq!(steps(10_000, 10_000) - steps(10_000, 1_000), 2 * 9_000);
}

/// The stated cost: one call reads the nodes of the statement up to its
/// last reference, so a reference behind n other nodes costs n, at 1,000
/// and at 10,000, and a variable that is not there costs the statement.
#[test]
fn a_substitution_reads_the_statement_up_to_the_last_reference() {
    let mut counts = [0; 2];
    for (at, pad) in [1_000u32, 10_000].into_iter().enumerate() {
        let mut u = unit();
        let mut r = Rows::default();
        // The walk reads the arguments from the last: the one reference
        // comes first in the call and is read last.
        let a = &mut u.b;
        let callee = r.var(a, u.f);
        let mark = r.mark();
        let value = r.var(a, u.x);
        r.push(value);
        for _ in 0..pad {
            let value = r.var(a, u.f);
            r.push(value);
        }
        let info = a.js_info(JsPayload::Call(Default::default()));
        let value = r.call(a, callee, mark, info);
        let mut s = r.exp(a, value);
        let f = u.f;
        let before = r.steps();
        assert_eq!(r.substitute(&mut u.b, &mut s, u.x, 1, |js, a| js.var(a, f)), 1);
        counts[at] = r.steps() - before;
        r.release_stmt(&mut u.b, s);
    }
    assert_eq!(counts[1] - counts[0], 9_000);
}

/// What replaces a reference is a chain the implementation copies with its
/// own work stack while the walk's is in use.
#[test]
fn a_substitution_by_a_copied_chain_keeps_the_walk() {
    let mut u = unit();
    let mut r = Rows::default();
    let master = chain(&mut r, &mut u, 4);
    let mut s = call(&mut r, &mut u, 2, 3);
    let replaced = r.substitute(&mut u.b, &mut s, u.x, 3, |js, a| js.copy_members(a, Rows::of(&master), |_| {}));
    assert_eq!(replaced, 3);
    // The master's own leaf is the one reference to `x` left.
    assert_eq!(u.b.js_scope.as_ref().unwrap().uses[u.x.index()].remaining, 4);
    let value = r.value_of(&u.b, &s).expect("the call");
    for index in 3..6 {
        assert_eq!(r.kind(&u.b, r.operand(&u.b, value, index)), Kind::Dot);
    }
    r.release_stmt(&mut u.b, s);
    r.release(&mut u.b, master);
}

/// The alias of a declaration is read through its id: the variable of an
/// initialiser that is a reference, and nothing for any other statement.
#[test]
fn the_variable_a_declaration_aliases_is_read_through_its_id() {
    let mut u = unit();
    let mut r = Rows::default();
    let alias = declaration(&mut r, &mut u, 0);
    let member = declaration(&mut r, &mut u, 1);
    let t = u.b.new_var_id(Name::new("t"), 4);
    let bare = r.declare(&mut u.b, LetKind::Strict, t, None);
    let x = r.var(&mut u.b, u.x);
    let statement = r.exp(&mut u.b, x);
    assert_eq!(r.alias_at(&u.b, r.stmt_id(&u.b, &alias)), Some(u.x));
    for other in [&member, &bare, &statement] {
        assert_eq!(r.alias_at(&u.b, r.stmt_id(&u.b, other)), None);
    }
}

/// The statements of THREE_TREES 11.4, "T6r: the naming replay behind the
/// interface", slice T6r-c: what the replay reads of a statement in hand
/// and takes out of it.
mod replay {
    use super::*;
    use crate::bir::lower::js_stmt::Range;

    /// The list of one `x;`.
    pub(super) fn body(r: &mut Rows, u: &mut Unit) -> crate::bir::ListId {
        let x = r.var(&mut u.b, u.x);
        let statement = r.exp(&mut u.b, x);
        r.list(&mut u.b, 1, std::iter::once(statement))
    }

    /// A variable nothing binds yet.
    pub(super) fn fresh(u: &mut Unit) -> VarId {
        let order = u.b.vars.len() as u32 + 1;
        u.b.new_var_id(Name::new("v"), order)
    }

    /// `for (let var = x; var <= end; ++var) { x; }`, or without the first
    /// value.
    pub(super) fn range(r: &mut Rows, u: &mut Unit, var: VarId, init: bool, end: E) -> S {
        let init = init.then(|| r.var(&mut u.b, u.x));
        let list = body(r, u);
        r.for_range(&mut u.b, var, Range { init, end, direction: 0 }, list, None)
    }

    #[test]
    fn the_binder_of_a_statement_is_the_variable_it_binds() {
        let mut u = unit();
        let mut r = Rows::default();
        let steps = |r: &Rows| r.steps();
        // A declaration, with and without a value.
        let x = r.var(&mut u.b, u.x);
        let declaration = r.declare(&mut u.b, LetKind::Strict, u.f, Some(x));
        let var = fresh(&mut u);
        let bare = r.declare(&mut u.b, LetKind::Variable, var, None);
        let before = steps(&r);
        assert_eq!(r.binder(&u.b, &declaration), Some(u.f));
        assert_eq!(r.binder(&u.b, &bare), Some(var));
        // A range loop names its variable with and without a first value.
        for init in [true, false] {
            let (var, end) = (fresh(&mut u), r.var(&mut u.b, u.x));
            let looped = range(&mut r, &mut u, var, init, end);
            assert_eq!(r.binder(&u.b, &looped), Some(var));
        }
        // A loop over an iterable, awaited or not.
        for awaited in [false, true] {
            let iterable = r.var(&mut u.b, u.x);
            let (var, list) = (fresh(&mut u), body(&mut r, &mut u));
            let looped = r.for_of(&mut u.b, var, iterable, list, None, awaited);
            assert_eq!(r.binder(&u.b, &looped), Some(var));
        }
        // A `try`: the exception of its handler, nothing without one.
        let (tried, handler, finaliser) = (body(&mut r, &mut u), body(&mut r, &mut u), body(&mut r, &mut u));
        let var = fresh(&mut u);
        let caught = r.try_(&mut u.b, tried, Some((var, handler)), Some(finaliser));
        assert_eq!(r.binder(&u.b, &caught), Some(var));
        let (tried, finaliser) = (body(&mut r, &mut u), body(&mut r, &mut u));
        let uncaught = r.try_(&mut u.b, tried, None, Some(finaliser));
        assert_eq!(r.binder(&u.b, &uncaught), None);
        // The statements only the bridge makes: a rest declaration binds,
        // a range loop over an existing variable does not.
        let info = u.b.js_info(JsPayload::Rest(crate::bir::RestSpan { start: 0, len: 0 }));
        let value = u.b.new_node(View::Var { var: u.x }, 0);
        let var = fresh(&mut u);
        let rest = Rows::stmt_from_node(u.b.new_node(View::SRest { var, value, info }, 0));
        assert_eq!(r.binder(&u.b, &rest), Some(var));
        let variable = u.b.new_node(View::Var { var: u.f }, 0);
        let end = u.b.new_node(View::JNull, 0);
        let list = body(&mut r, &mut u);
        let block = Rows::stmt_node(r.block_of(&mut u.b, list));
        let existing =
            Rows::stmt_from_node(u.b.new_node(View::SForRangeExisting { variable, parts: &[end, block], label: None }, 0));
        assert_eq!(r.binder(&u.b, &existing), None);
        // Any other statement binds nothing, and no read counts a step.
        let before_other = steps(&r);
        let x = r.var(&mut u.b, u.x);
        let effect = r.exp(&mut u.b, x);
        let assigned = {
            let x = r.var(&mut u.b, u.x);
            r.assign(&mut u.b, u.f, x)
        };
        let after_other = steps(&r);
        assert_eq!(r.binder(&u.b, &effect), None);
        assert_eq!(r.binder(&u.b, &assigned), None);
        assert_eq!(steps(&r), after_other);
        assert!(before_other > before);
    }

    #[test]
    fn the_status_of_a_declaration_is_read_apart_from_its_kind() {
        use crate::js_ir::op::UsedStats;
        let mut u = unit();
        let mut r = Rows::default();
        // The interface writes every declaration as used, with a value or
        // without one.
        let x = r.var(&mut u.b, u.x);
        let declaration = r.declare(&mut u.b, LetKind::Alias, u.f, Some(x));
        let var = fresh(&mut u);
        let bare = r.declare(&mut u.b, LetKind::Variable, var, None);
        let steps = r.steps();
        assert_eq!(r.status(&u.b, &declaration), UsedStats::Used as u8);
        assert_eq!(r.stmt_aux(&u.b, &declaration), LetKind::Alias as u8);
        assert_eq!(r.status(&u.b, &bare), UsedStats::Used as u8);
        // A status a pass wrote is read whatever the kind is, and a rest
        // declaration's descriptor bit is not part of it.
        for (kind, status) in [(LetKind::Strict, UsedStats::DeadPure), (LetKind::Variable, UsedStats::DeadNonPure)] {
            let var = fresh(&mut u);
            let value = u.b.new_node(View::JNull, 0);
            let aux = kind as u16 | (status as u16) << 2;
            let dead = Rows::stmt_from_node(u.b.new_node(View::SDecl { var, value: Some(value) }, aux));
            assert_eq!(r.status(&u.b, &dead), status as u8);
            assert_eq!(r.stmt_aux(&u.b, &dead), kind as u8);
        }
        let info = u.b.js_info(JsPayload::Rest(crate::bir::RestSpan { start: 0, len: 0 }));
        let value = u.b.new_node(View::Var { var: u.x }, 0);
        let var = fresh(&mut u);
        let aux = (1 << 15) | (UsedStats::DeadNonPure as u16) << 2 | LetKind::Strict as u16;
        let rest = Rows::stmt_from_node(u.b.new_node(View::SRest { var, value, info }, aux));
        assert_eq!(r.status(&u.b, &rest), UsedStats::DeadNonPure as u8);
        assert_eq!(r.steps(), steps, "a reader counts no step");
    }

    #[test]
    #[should_panic(expected = "not a declaration")]
    fn the_status_of_a_statement_that_declares_nothing_is_not_read() {
        let mut u = unit();
        let mut r = Rows::default();
        let x = r.var(&mut u.b, u.x);
        let statement = r.exp(&mut u.b, x);
        r.status(&u.b, &statement);
    }

    #[test]
    fn a_range_loop_gives_its_variable_and_the_kind_of_its_bound() {
        let mut u = unit();
        let mut r = Rows::default();
        // The bound is read with a first value before it and without one.
        for init in [true, false] {
            let (var, end) = (fresh(&mut u), r.int_literal(&mut u.b, 3));
            let looped = range(&mut r, &mut u, var, init, end);
            let steps = r.steps();
            assert_eq!(r.range_of(&u.b, &looped), Some((Some(var), Kind::Number)));
            assert_eq!(r.steps(), steps, "a reader counts no step");
        }
        let (var, end) = (fresh(&mut u), r.var(&mut u.b, u.x));
        let looped = range(&mut r, &mut u, var, true, end);
        assert_eq!(r.range_of(&u.b, &looped), Some((Some(var), Kind::Var)));
        // A bound that is neither: the kind says so, the bound is not
        // handed out.
        let (var, object) = (fresh(&mut u), r.var(&mut u.b, u.x));
        let end = r.dot(&mut u.b, object, u.name, crate::js_ir::arena::FieldPos::NONE, false);
        let looped = range(&mut r, &mut u, var, false, end);
        assert_eq!(r.range_of(&u.b, &looped), Some((Some(var), Kind::Dot)));
        // A loop over an existing variable (the bridge's): the variable of
        // its target when that is a reference.
        for reference in [true, false] {
            let variable = if reference { u.b.new_node(View::Var { var: u.f }, 0) } else { u.b.new_node(View::JNull, 0) };
            let end = u.b.new_node(View::JNull, 0);
            let list = body(&mut r, &mut u);
            let block = Rows::stmt_node(r.block_of(&mut u.b, list));
            let existing =
                Rows::stmt_from_node(u.b.new_node(View::SForRangeExisting { variable, parts: &[end, block], label: None }, 0));
            assert_eq!(r.range_of(&u.b, &existing), Some((reference.then_some(u.f), Kind::Null)));
        }
        // No other statement is a range loop.
        let (var, iterable, list) = (fresh(&mut u), r.var(&mut u.b, u.x), body(&mut r, &mut u));
        let looped = r.for_of(&mut u.b, var, iterable, list, None, false);
        assert_eq!(r.range_of(&u.b, &looped), None);
        let x = r.var(&mut u.b, u.x);
        let statement = r.exp(&mut u.b, x);
        assert_eq!(r.range_of(&u.b, &statement), None);
    }

    /// `switch (x) { ...actions }` of `actions` actions, each the block of
    /// one `x;`.
    pub(super) fn switch(r: &mut Rows, u: &mut Unit, actions: u32) -> S {
        let mut blocks = Vec::new();
        for _ in 0..actions {
            let list = body(r, u);
            blocks.push(r.block_of(&mut u.b, list));
        }
        let list = r.list(&mut u.b, actions, blocks.into_iter());
        let header = u.b.switch_record(crate::bir::SwitchRecord {
            constants: 0,
            keys: crate::bir::KeySpan { start: 0, len: 0 },
            clauses: crate::bir::ClauseSpan { start: 0, len: 0 },
            has_default: false,
            consts_full: false,
            blocks_full: false,
            dispatch: crate::lambda::SwitchDispatch::Direct,
        });
        let scrutinee = r.var(&mut u.b, u.x);
        r.switch(&mut u.b, scrutinee, list, header, false)
    }

    /// `try { x; } catch (var) { x; } finally { x; }`, with the parts
    /// asked for.
    pub(super) fn tried(r: &mut Rows, u: &mut Unit, handler: bool, finaliser: bool) -> S {
        let list = body(r, u);
        let handler = handler.then(|| (fresh(u), body(r, u)));
        let finaliser = finaliser.then(|| body(r, u));
        r.try_(&mut u.b, list, handler, finaliser)
    }

    #[test]
    fn a_statement_says_how_many_lists_it_holds() {
        let mut u = unit();
        let mut r = Rows::default();
        let mut counts = Vec::new();
        let mut count = |r: &Rows, u: &Unit, s: &S| {
            let steps = r.steps();
            counts.push(r.bodies(&u.b, s));
            assert_eq!(r.steps(), steps, "a reader counts no step");
        };
        // A block, explicit or not, of any width.
        let list = body(&mut r, &mut u);
        let plain = r.block_of(&mut u.b, list);
        count(&r, &u, &plain);
        let list = r.list(&mut u.b, 0, std::iter::empty());
        let explicit = r.explicit_block(&mut u.b, list);
        count(&r, &u, &explicit);
        // An `if`: both lists as the interface builds it, one without an
        // else-block (the rules make that one).
        let (test, yes, no) = (r.var(&mut u.b, u.x), body(&mut r, &mut u), body(&mut r, &mut u));
        let both = r.if_plain(&mut u.b, test, yes, no);
        count(&r, &u, &both);
        let list = body(&mut r, &mut u);
        let then_ = Rows::stmt_node(r.block_of(&mut u.b, list));
        let condition = u.b.new_node(View::Var { var: u.x }, 0);
        let guard = Rows::stmt_from_node(u.b.new_node(View::SIf { condition, then_, else_: None }, 0));
        count(&r, &u, &guard);
        // The loops.
        let (condition, list) = (r.var(&mut u.b, u.x), body(&mut r, &mut u));
        let looped = r.while_(&mut u.b, condition, list, None);
        count(&r, &u, &looped);
        for init in [true, false] {
            let (var, end) = (fresh(&mut u), r.var(&mut u.b, u.x));
            let looped = range(&mut r, &mut u, var, init, end);
            count(&r, &u, &looped);
        }
        let (var, iterable, list) = (fresh(&mut u), r.var(&mut u.b, u.x), body(&mut r, &mut u));
        let looped = r.for_of(&mut u.b, var, iterable, list, None, true);
        count(&r, &u, &looped);
        // A `try`: the body, and the handler and the finaliser it has.
        for (handler, finaliser) in [(true, false), (false, true), (true, true)] {
            let statement = tried(&mut r, &mut u, handler, finaliser);
            count(&r, &u, &statement);
        }
        // A `switch`: one list an action.
        for actions in [0, 1, 5] {
            let statement = switch(&mut r, &mut u, actions);
            count(&r, &u, &statement);
        }
        // A statement without a list.
        let x = r.var(&mut u.b, u.x);
        let effect = r.exp(&mut u.b, x);
        count(&r, &u, &effect);
        let x = r.var(&mut u.b, u.x);
        let returned = r.return_(&mut u.b, x);
        count(&r, &u, &returned);
        assert_eq!(counts, [1, 1, 2, 1, 1, 1, 1, 1, 2, 2, 3, 0, 1, 5, 0, 0]);
    }

    /// Take list `index` of `s`, take each statement of it, list them
    /// again and put the list back, as the replay does. Returns the ids of
    /// the statements, in order.
    fn walk(r: &mut Rows, u: &mut Unit, s: &mut S, index: u32) -> Vec<u32> {
        let list = r.body(&mut u.b, s, index);
        let len = r.len(&u.b, list);
        let mut taken = Vec::new();
        for at in 0..len {
            taken.push(r.take_at(&mut u.b, list, at));
        }
        let ids: Vec<u32> = taken.iter().map(|statement| r.stmt_id(&u.b, statement)).collect();
        let rebuilt = r.list(&mut u.b, len, taken.into_iter());
        r.set_body(&mut u.b, s, index, rebuilt);
        ids
    }

    /// The ids of the children of the block that is list `index` of `s`,
    /// read from the arena.
    fn listed(u: &Unit, s: &S, index: u32) -> Vec<u32> {
        let View::SBlock { statements } = u.b.view(Rows::body_block(&u.b, s, index)) else { panic!("a block") };
        statements.iter().map(|statement| statement.0).collect()
    }

    #[test]
    fn the_lists_of_a_statement_are_taken_and_put_back_by_their_index() {
        let mut u = unit();
        let mut r = Rows::default();
        let mut statements = Vec::new();
        statements.push(block(&mut r, &mut u, 4));
        let (test, yes) = (r.var(&mut u.b, u.x), body(&mut r, &mut u));
        let no = {
            let (x, y) = (r.var(&mut u.b, u.x), r.var(&mut u.b, u.f));
            let (first, second) = (r.exp(&mut u.b, x), r.exp(&mut u.b, y));
            r.list(&mut u.b, 2, [first, second].into_iter())
        };
        statements.push(r.if_plain(&mut u.b, test, yes, no));
        let (condition, list) = (r.var(&mut u.b, u.x), body(&mut r, &mut u));
        statements.push(r.while_(&mut u.b, condition, list, None));
        for init in [true, false] {
            let (var, end) = (fresh(&mut u), r.var(&mut u.b, u.x));
            statements.push(range(&mut r, &mut u, var, init, end));
        }
        let (var, iterable, list) = (fresh(&mut u), r.var(&mut u.b, u.x), body(&mut r, &mut u));
        statements.push(r.for_of(&mut u.b, var, iterable, list, None, false));
        statements.push(tried(&mut r, &mut u, true, true));
        statements.push(switch(&mut r, &mut u, 3));
        for mut statement in statements {
            let id = r.stmt_id(&u.b, &statement);
            let kind = r.stmt_kind(&u.b, &statement);
            let count = r.bodies(&u.b, &statement);
            assert_ne!(count, 0, "{kind:?}");
            for index in 0..count {
                let before = listed(&u, &statement, index);
                let steps = r.steps();
                let ids = walk(&mut r, &mut u, &mut statement, index);
                // One step to take the list, one to put it back, and what
                // `take_at` and `list` count for its statements.
                assert_eq!(r.steps() - steps, 2 + 1 + 2 * before.len() as u64, "{kind:?}");
                assert_eq!(ids, before, "{kind:?}: the statements in order");
                assert_eq!(listed(&u, &statement, index), before, "{kind:?}: the list put back");
            }
            // The statement is the same statement, and whole.
            assert_eq!((r.stmt_id(&u.b, &statement), r.stmt_kind(&u.b, &statement)), (id, kind));
            assert_eq!(r.bodies(&u.b, &statement), count);
            r.release_stmt(&mut u.b, statement);
        }
    }

    #[test]
    fn a_block_keeps_its_braces_and_its_location_over_a_list_put_back() {
        let mut u = unit();
        let mut r = Rows::default();
        let list = body(&mut r, &mut u);
        let mut explicit = r.explicit_block(&mut u.b, list);
        r.locate_stmt(&mut u.b, &mut explicit, LamLoc::NONE);
        let list = body(&mut r, &mut u);
        let mut plain = r.block_of(&mut u.b, list);
        for (statement, aux) in [(&mut explicit, 1), (&mut plain, 0)] {
            walk(&mut r, &mut u, statement, 0);
            assert_eq!(r.stmt_kind(&u.b, statement), Kind::Block);
            assert_eq!(r.stmt_aux(&u.b, statement), aux);
        }
        assert!(r.stmt_located(&u.b, &explicit) && !r.stmt_located(&u.b, &plain));
    }

    /// The cost of a list taken and put back does not grow with the list:
    /// the same steps at 1,000 and at 10,000 statements when no statement
    /// is taken, and no allocation.
    #[test]
    fn a_list_taken_and_put_back_untouched_costs_two_steps_at_any_width() {
        let mut steps = Vec::new();
        for width in [1_000u32, 10_000] {
            let mut u = unit();
            let mut r = Rows::default();
            let mut b = block(&mut r, &mut u, width);
            let before = r.steps();
            let allocations = allocation_counter::measure(|| {
                let list = r.body(&mut u.b, &mut b, 0);
                assert_eq!(r.len(&u.b, list), width);
                r.set_body(&mut u.b, &mut b, 0, list);
            });
            assert_eq!(allocations.count_total, 0, "{allocations:?}");
            steps.push(r.steps() - before);
            assert_eq!(r.block_len(&u.b, &b), width);
        }
        assert_eq!(steps, [2, 2]);
    }

    #[test]
    #[should_panic(expected = "statement list 1 of a statement that has no such list")]
    fn a_list_a_statement_does_not_hold_is_not_taken() {
        let mut u = unit();
        let mut r = Rows::default();
        let mut b = block(&mut r, &mut u, 2);
        r.body(&mut u.b, &mut b, 1);
    }

    #[test]
    #[should_panic(expected = "a statement put back into a list it was not taken from")]
    fn a_statement_of_another_list_is_not_put_back() {
        let mut u = unit();
        let mut r = Rows::default();
        let mut b = block(&mut r, &mut u, 2);
        r.body(&mut u.b, &mut b, 0);
        let other = body(&mut r, &mut u);
        r.set_body(&mut u.b, &mut b, 0, other);
    }

    #[test]
    #[should_panic(expected = "an action of a switch that is no block")]
    fn an_action_of_a_switch_is_a_block() {
        let mut u = unit();
        let mut r = Rows::default();
        let actions = body(&mut r, &mut u);
        let header = u.b.switch_record(crate::bir::SwitchRecord {
            constants: 0,
            keys: crate::bir::KeySpan { start: 0, len: 0 },
            clauses: crate::bir::ClauseSpan { start: 0, len: 0 },
            has_default: false,
            consts_full: false,
            blocks_full: false,
            dispatch: crate::lambda::SwitchDispatch::Direct,
        });
        let scrutinee = r.var(&mut u.b, u.x);
        r.switch(&mut u.b, scrutinee, actions, header, false);
    }

    /// A function literal over `width` statements `x;`, as the value of
    /// `let var = function`, and its header.
    pub(super) fn literal(r: &mut Rows, u: &mut Unit, width: u32) -> (S, crate::bir::FuncId) {
        let header = u.b.function_header(crate::bir::VarSpan { start: 0, len: 0 }, Default::default(), LamLoc::NONE);
        let mut statements = Vec::new();
        for _ in 0..width {
            let x = r.var(&mut u.b, u.x);
            statements.push(r.exp(&mut u.b, x));
        }
        let list = r.list(&mut u.b, width, statements.into_iter());
        let function = r.function(&mut u.b, header, list);
        let var = fresh(u);
        (r.declare(&mut u.b, LetKind::Strict, var, Some(function)), header)
    }

    /// The ids of the statements of the body of the literal of `header`,
    /// read from the arena.
    fn body_of(u: &Unit, header: crate::bir::FuncId) -> Vec<u32> {
        let View::SBlock { statements } = u.b.view(Rows::literal_block(&u.b, header)) else { panic!("a block") };
        statements.iter().map(|statement| statement.0).collect()
    }

    #[test]
    fn the_body_of_a_function_literal_is_taken_and_put_back_by_its_header() {
        let mut u = unit();
        let mut r = Rows::default();
        // Two literals: a header names its own.
        let (first, one) = literal(&mut r, &mut u, 3);
        let (second, two) = literal(&mut r, &mut u, 2);
        for (header, width) in [(two, 2), (one, 3)] {
            let before = body_of(&u, header);
            assert_eq!(before.len(), width);
            let steps = r.steps();
            let list = r.literal_body(&mut u.b, header);
            assert_eq!(r.len(&u.b, list) as usize, width);
            let taken: Vec<S> = (0..width as u32).map(|at| r.take_at(&mut u.b, list, at)).collect();
            assert_eq!(taken.iter().map(|statement| r.stmt_id(&u.b, statement)).collect::<Vec<_>>(), before);
            let rebuilt = r.list(&mut u.b, width as u32, taken.into_iter());
            r.set_literal_body(&mut u.b, header, rebuilt);
            assert_eq!(r.steps() - steps, 2 + 1 + 2 * width as u64);
            assert_eq!(body_of(&u, header), before);
        }
        // The literals are where they were: the value of their statement.
        for (statement, header) in [(&first, one), (&second, two)] {
            let value = r.value_of(&u.b, statement).expect("a declaration with a value");
            assert_eq!(r.function_of(&u.b, value), Some(header));
        }
    }

    /// Taking the body of a literal and putting it back is O(1): the same
    /// two steps at 1,000 and at 10,000 statements, and no allocation.
    #[test]
    fn the_body_of_a_function_literal_costs_two_steps_at_any_width() {
        let mut steps = Vec::new();
        for width in [1_000u32, 10_000] {
            let mut u = unit();
            let mut r = Rows::default();
            let (_statement, header) = literal(&mut r, &mut u, width);
            let before = r.steps();
            let allocations = allocation_counter::measure(|| {
                let list = r.literal_body(&mut u.b, header);
                assert_eq!(r.len(&u.b, list), width);
                r.set_literal_body(&mut u.b, header, list);
            });
            assert_eq!(allocations.count_total, 0, "{allocations:?}");
            steps.push(r.steps() - before);
            assert_eq!(body_of(&u, header).len() as u32, width);
        }
        assert_eq!(steps, [2, 2]);
    }

    #[test]
    #[should_panic(expected = "a function literal that is not there")]
    fn the_body_of_a_header_without_a_literal_is_not_taken() {
        let mut u = unit();
        let mut r = Rows::default();
        let header = u.b.function_header(crate::bir::VarSpan { start: 0, len: 0 }, Default::default(), LamLoc::NONE);
        r.literal_body(&mut u.b, header);
    }

    #[test]
    #[should_panic(expected = "a statement put back into a list it was not taken from")]
    fn a_statement_of_another_list_is_not_put_back_into_a_literal() {
        let mut u = unit();
        let mut r = Rows::default();
        let (_statement, header) = literal(&mut r, &mut u, 2);
        r.literal_body(&mut u.b, header);
        let other = body(&mut r, &mut u);
        r.set_literal_body(&mut u.b, header, other);
    }

    use crate::bir::lower::js_stmt::Below;
    use crate::emit::row::flag;

    /// A variable that is a JavaScript global.
    fn global(u: &mut Unit) -> VarId {
        let var = fresh(u);
        u.b.mark_js_global(var);
        var
    }

    /// A function literal over one `x;`, or over one `inside;`.
    fn function(r: &mut Rows, u: &mut Unit, inside: Option<VarId>) -> (E, crate::bir::FuncId) {
        let header = u.b.function_header(crate::bir::VarSpan { start: 0, len: 0 }, Default::default(), LamLoc::NONE);
        let value = r.var(&mut u.b, inside.unwrap_or(u.x));
        let statement = r.exp(&mut u.b, value);
        let list = r.list(&mut u.b, 1, std::iter::once(statement));
        (r.function(&mut u.b, header, list), header)
    }

    /// `callee(...arguments)`.
    fn call(r: &mut Rows, u: &mut Unit, callee: E, arguments: Vec<E>) -> E {
        let info = u.b.js_info(JsPayload::Call(Default::default()));
        let mark = r.mark();
        for argument in arguments {
            r.push(argument);
        }
        r.call(&mut u.b, callee, mark, info)
    }

    /// What `below` gives for `s` with `want`, qualifying the globals of
    /// `qualify`, and the nodes it read. The site given with a global is that of a
    /// reference to it; 0 stands for it in what is returned.
    fn found(r: &mut Rows, u: &mut Unit, s: &mut S, want: u16, qualify: &[VarId]) -> (Vec<Below>, u32) {
        let mut found = Vec::new();
        let steps = r.steps();
        let read = r.below(&mut u.b, s, want, |below| {
            found.push(below);
            matches!(below, Below::Global(var, _) if qualify.contains(&var))
        });
        for below in &mut found {
            if let Below::Global(var, site) = below {
                if let Some(scope) = &u.b.js_scope {
                    let node = scope.sites[*site as usize].node;
                    assert!(matches!(u.b.view(node), View::Var { var: read } if read == *var), "the site of another reference");
                }
                *site = 0;
            }
        }
        assert_eq!(r.steps(), steps, "a reader counts no step");
        assert!(r.work.is_empty());
        (found, read)
    }

    #[test]
    fn the_literals_and_the_global_references_of_a_statement_are_found_in_operand_order() {
        assert_eq!(std::mem::size_of::<Below>(), 12);
        let mut u = unit();
        let mut r = Rows::default();
        let (g, h) = (global(&mut u), global(&mut u));
        // `x(g, function a { h; }, x + h, function b { x; }).name;`: the
        // global inside the first literal is the literal's, not the
        // statement's.
        let callee = r.var(&mut u.b, u.x);
        let first = r.var(&mut u.b, g);
        let (outer, a) = function(&mut r, &mut u, Some(h));
        let (left, right) = (r.var(&mut u.b, u.x), r.var(&mut u.b, h));
        let right_id = r.id(&u.b, Rows::of(&right));
        let sum = r.bin_plain(&mut u.b, crate::js_ir::BinOp::Plus, left, right);
        let (inner, b) = function(&mut r, &mut u, None);
        let first_id = r.id(&u.b, Rows::of(&first));
        let value = call(&mut r, &mut u, callee, vec![first, outer, sum, inner]);
        let value = r.dot(&mut u.b, value, u.name, crate::js_ir::arena::FieldPos::NONE, false);
        let mut statement = r.exp(&mut u.b, value);
        // The dot, the call, its callee, `g`, a literal, the sum and its
        // two operands, a literal: every expression node outside the
        // literals, whatever is wanted.
        let nodes = 9;
        let both = flag::HAS_FUN | flag::HAS_GLOBAL;
        assert_eq!(
            found(&mut r, &mut u, &mut statement, both, &[]),
            (vec![Below::Global(g, 0), Below::Function(a), Below::Global(h, 0), Below::Function(b)], nodes)
        );
        assert_eq!(
            found(&mut r, &mut u, &mut statement, flag::HAS_FUN, &[]),
            (vec![Below::Function(a), Below::Function(b)], nodes)
        );
        assert!(!u.b.global_qualified(NodeId(first_id)) && !u.b.global_qualified(NodeId(right_id)));
        // A reference the visitor says is shadowed is marked, another of
        // the same descent is not.
        assert_eq!(
            found(&mut r, &mut u, &mut statement, flag::HAS_GLOBAL, &[h]),
            (vec![Below::Global(g, 0), Below::Global(h, 0)], nodes)
        );
        assert!(!u.b.global_qualified(NodeId(first_id)) && u.b.global_qualified(NodeId(right_id)));
        // Nothing wanted: nothing read.
        assert_eq!(found(&mut r, &mut u, &mut statement, 0, &[]), (vec![], 0));
    }

    #[test]
    fn the_descent_reads_the_expressions_of_a_statement_and_not_its_lists() {
        let mut u = unit();
        let mut r = Rows::default();
        let g = global(&mut u);
        let both = flag::HAS_FUN | flag::HAS_GLOBAL;
        // A list whose one statement holds a global reference and a
        // literal: what a statement's list holds is not the statement's.
        let inside = |r: &mut Rows, u: &mut Unit| {
            let callee = r.var(&mut u.b, g);
            let (literal, _) = function(r, u, None);
            let value = call(r, u, callee, vec![literal]);
            let statement = r.exp(&mut u.b, value);
            r.list(&mut u.b, 1, std::iter::once(statement))
        };
        let mut statements = Vec::new();
        // Each with the expressions it has itself, a reference to `g`
        // each.
        let list = inside(&mut r, &mut u);
        statements.push((r.block_of(&mut u.b, list), 0));
        let (test, yes, no) = (r.var(&mut u.b, g), inside(&mut r, &mut u), inside(&mut r, &mut u));
        statements.push((r.if_plain(&mut u.b, test, yes, no), 1));
        let (condition, list) = (r.var(&mut u.b, g), inside(&mut r, &mut u));
        statements.push((r.while_(&mut u.b, condition, list, None), 1));
        let (var, init, end, list) = (fresh(&mut u), r.var(&mut u.b, g), r.var(&mut u.b, g), inside(&mut r, &mut u));
        let bounds = Range { init: Some(init), end, direction: 0 };
        statements.push((r.for_range(&mut u.b, var, bounds, list, None), 2));
        let (var, iterable, list) = (fresh(&mut u), r.var(&mut u.b, g), inside(&mut r, &mut u));
        statements.push((r.for_of(&mut u.b, var, iterable, list, None, false), 1));
        let (tried, handler) = (inside(&mut r, &mut u), inside(&mut r, &mut u));
        let var = fresh(&mut u);
        statements.push((r.try_(&mut u.b, tried, Some((var, handler)), None), 0));
        let value = r.var(&mut u.b, g);
        statements.push((r.return_(&mut u.b, value), 1));
        let value = r.var(&mut u.b, g);
        statements.push((r.throw(&mut u.b, value), 1));
        let (var, value) = (fresh(&mut u), r.var(&mut u.b, g));
        statements.push((r.declare(&mut u.b, LetKind::Strict, var, Some(value)), 1));
        let var = fresh(&mut u);
        statements.push((r.declare(&mut u.b, LetKind::Variable, var, None), 0));
        for (mut statement, own) in statements {
            let kind = r.stmt_kind(&u.b, &statement);
            let (given, read) = found(&mut r, &mut u, &mut statement, both, &[]);
            assert_eq!(given, vec![Below::Global(g, 0); own], "{kind:?}");
            assert_eq!(read as usize, own, "{kind:?}: its own expressions and no statement");
        }
        // A `switch`: its scrutinee, and no action.
        let mut blocks = Vec::new();
        for _ in 0..2 {
            let list = inside(&mut r, &mut u);
            blocks.push(r.block_of(&mut u.b, list));
        }
        let actions = r.list(&mut u.b, 2, blocks.into_iter());
        let header = u.b.switch_record(crate::bir::SwitchRecord {
            constants: 0,
            keys: crate::bir::KeySpan { start: 0, len: 0 },
            clauses: crate::bir::ClauseSpan { start: 0, len: 0 },
            has_default: false,
            consts_full: false,
            blocks_full: false,
            dispatch: crate::lambda::SwitchDispatch::Direct,
        });
        let scrutinee = r.var(&mut u.b, g);
        let mut statement = r.switch(&mut u.b, scrutinee, actions, header, false);
        assert_eq!(found(&mut r, &mut u, &mut statement, both, &[]), (vec![Below::Global(g, 0)], 1));
    }

    /// `(x, (x, ... (x, last)))`: `depth` sequences nested in their second
    /// operand, so `2 * depth + 1` nodes.
    fn nested(r: &mut Rows, u: &mut Unit, depth: u32, last: E) -> E {
        let mut value = last;
        for _ in 0..depth {
            let first = r.var(&mut u.b, u.x);
            value = r.seq(&mut u.b, first, value);
        }
        value
    }

    /// On rows the descent reads every expression node of the statement
    /// outside its literals, with or without anything to find and
    /// whatever is wanted (decision 1: rows keep no flag to prune by):
    /// ten times the reads at ten times the depth, without recursion, and
    /// a second descent as deep allocates nothing.
    #[test]
    fn the_descent_costs_one_read_a_node_at_any_depth_whatever_is_wanted() {
        let mut reads = Vec::new();
        for depth in [1_000u32, 10_000] {
            let mut u = unit();
            let mut r = Rows::default();
            let g = global(&mut u);
            for (with, want) in [(true, flag::HAS_FUN), (false, flag::HAS_FUN), (false, flag::HAS_GLOBAL)] {
                let last = if with { function(&mut r, &mut u, Some(g)).0 } else { r.var(&mut u.b, u.x) };
                let value = nested(&mut r, &mut u, depth, last);
                let mut statement = r.exp(&mut u.b, value);
                let (given, read) = found(&mut r, &mut u, &mut statement, want, &[]);
                assert_eq!(given.len(), usize::from(with));
                assert_eq!(read, 2 * depth + 1, "every node, with nothing to find too");
                reads.push(read);
                let allocations = allocation_counter::measure(|| {
                    r.below(&mut u.b, &mut statement, want, |_| false);
                });
                assert_eq!(allocations.count_total, 0, "{allocations:?}");
            }
        }
        assert_eq!(reads[3] - 1, 10 * (reads[0] - 1));
    }

    /// Of `count` statements of which every tenth holds a function
    /// literal, rows read the expressions of all of them: the cost
    /// decision 1 accepts until the flip, counted.
    #[test]
    fn the_descent_reads_every_statement_of_a_list_on_rows() {
        let mut reads = Vec::new();
        for count in [1_000u32, 10_000] {
            let mut u = unit();
            let mut r = Rows::default();
            let (mut read, mut literals) = (0, 0);
            for index in 0..count {
                let callee = r.var(&mut u.b, u.x);
                let argument = if index % 10 == 0 { function(&mut r, &mut u, None).0 } else { r.var(&mut u.b, u.f) };
                let value = call(&mut r, &mut u, callee, vec![argument]);
                let mut statement = r.exp(&mut u.b, value);
                read += r.below(&mut u.b, &mut statement, flag::HAS_FUN, |_| {
                    literals += 1;
                    false
                });
            }
            assert_eq!(literals, count / 10);
            // The call, its callee and its argument, of every statement.
            assert_eq!(read, 3 * count);
            reads.push(read);
        }
        assert_eq!(reads[1], 10 * reads[0]);
    }

    #[test]
    fn the_descent_leaves_what_the_work_stack_held() {
        let mut u = unit();
        let mut r = Rows::default();
        let (literal, header) = function(&mut r, &mut u, None);
        let value = nested(&mut r, &mut u, 3, literal);
        let mut statement = r.exp(&mut u.b, value);
        r.work.push(NodeId(7));
        let mut given = Vec::new();
        let read = r.below(&mut u.b, &mut statement, flag::HAS_FUN, |below| {
            given.push(below);
            false
        });
        assert_eq!((given, read), (vec![Below::Function(header)], 7));
        assert_eq!(r.work, [NodeId(7)]);
    }

    use crate::bir::ImportId;
    use crate::bir::lower::js::Found;
    use crate::bir::lower::js_stmt::Import;

    /// `if (x) { f; g(() => { x; }); } else { M1; }`: the references of the
    /// condition and of both lists and the literal, but not what the literal
    /// holds. The work stack keeps what it held.
    #[test]
    fn the_references_of_a_statement_are_those_of_its_lists_and_of_no_function() {
        let mut u = unit();
        let mut r = Rows::default();
        let m = module(&mut u, 1);
        let g = fresh(&mut u);
        let test = r.var(&mut u.b, u.x);
        let f = r.var(&mut u.b, u.f);
        let imported = r.qualified(&mut u.b, m, None);
        let callee = r.var(&mut u.b, g);
        let ids = [&test, &f, &callee, &imported].map(|value| r.id(&u.b, Rows::of(value)));
        let (literal, header) = function(&mut r, &mut u, None);
        let value = call(&mut r, &mut u, callee, vec![literal]);
        let (first, second) = (r.exp(&mut u.b, f), r.exp(&mut u.b, value));
        let yes = r.list(&mut u.b, 2, [first, second].into_iter());
        let other = r.exp(&mut u.b, imported);
        let no = r.list(&mut u.b, 1, std::iter::once(other));
        let statement = r.if_plain(&mut u.b, test, yes, no);
        r.work.push(NodeId(7));
        let steps = r.steps();
        let mut found = Vec::new();
        let read = r.references_in(&u.b, &statement, |at| found.push(at));
        let expected = [
            Found::Var { var: u.x, id: ids[0] },
            Found::Var { var: u.f, id: ids[1] },
            Found::Var { var: g, id: ids[2] },
            Found::Module { module: m, id: ids[3] },
            Found::Function(header),
        ];
        // The order of the visits is the implementation's.
        assert_eq!(found.len(), expected.len());
        assert!(expected.iter().all(|at| found.contains(at)), "{found:?}");
        // The `if`, its blocks, the condition; two statements, `f`, the call
        // with its callee and literal; a statement and `M1`.
        assert_eq!(read, 4 + 6 + 2);
        assert_eq!((r.steps(), &r.work[..]), (steps, &[NodeId(7)][..]));
    }

    #[test]
    fn the_references_of_a_statement_cost_one_read_a_node_at_any_depth() {
        for depth in [1_000u32, 10_000] {
            let mut u = unit();
            let mut r = Rows::default();
            let last = r.var(&mut u.b, u.f);
            let value = nested(&mut r, &mut u, depth, last);
            let statement = r.exp(&mut u.b, value);
            let mut found = 0;
            let read = r.references_in(&u.b, &statement, |_| found += 1);
            assert_eq!((found, read), (depth + 1, 2 * depth + 2));
            let again = allocation_counter::measure(|| {
                r.references_in(&u.b, &statement, |_| {});
            });
            assert_eq!(again.count_total, 0, "{again:?}");
        }
    }

    /// The entry of an imported module `M<stamp>`.
    fn module(u: &mut Unit, stamp: i32) -> ImportId {
        u.b.pools.j_modules.push(crate::js_ir::ModuleId {
            id: crate::ident::Ident::new("M", stamp, crate::ident::IdentFlags::NONE),
            kind: crate::js_ir::Kind::Ml,
            dynamic_import: false,
        });
        ImportId(u.b.pools.j_modules.len() as u32 - 1)
    }

    /// What `imports` gives for `s`, up to the first `stop`, and the nodes
    /// it read.
    fn imported(r: &mut Rows, u: &Unit, s: &S, stop: Option<Import>) -> (Vec<Import>, u32) {
        let mut found = Vec::new();
        let steps = r.steps();
        let read = r.imports(&u.b, s, |import| {
            found.push(import);
            Some(import) == stop
        });
        assert_eq!(r.steps(), steps, "a reader counts no step");
        (found, read)
    }

    /// `{ M1(Some(x), () => { M2; }); if (M3) { M4; } else { M5; } M1; }`
    /// is given in the order of print, the body of the literal where the
    /// literal stands and the lists after the condition. `Some(x)` that
    /// prints as `x` is no import. A visitor that has seen enough ends the
    /// walk, and what the work stack held stays.
    #[test]
    fn the_imports_of_a_statement_are_found_in_the_order_of_print() {
        let mut u = unit();
        let mut r = Rows::default();
        let m: Vec<ImportId> = (1..=5).map(|stamp| module(&mut u, stamp)).collect();
        let listed = |r: &mut Rows, u: &mut Unit, module: ImportId| {
            let value = r.qualified(&mut u.b, module, None);
            let statement = r.exp(&mut u.b, value);
            r.list(&mut u.b, 1, std::iter::once(statement))
        };
        let callee = r.qualified(&mut u.b, m[0], None);
        let x = r.var(&mut u.b, u.x);
        let wrapped = r.optional(&mut u.b, x, false);
        let x = r.var(&mut u.b, u.x);
        let identity = r.optional(&mut u.b, x, true);
        let header = u.b.function_header(crate::bir::VarSpan { start: 0, len: 0 }, Default::default(), LamLoc::NONE);
        let body = listed(&mut r, &mut u, m[1]);
        let function = r.function(&mut u.b, header, body);
        let value = call(&mut r, &mut u, callee, vec![wrapped, identity, function]);
        let first = r.exp(&mut u.b, value);
        let test = r.qualified(&mut u.b, m[2], None);
        let (yes, no) = (listed(&mut r, &mut u, m[3]), listed(&mut r, &mut u, m[4]));
        let second = r.if_plain(&mut u.b, test, yes, no);
        let last = r.qualified(&mut u.b, m[0], None);
        let last = r.exp(&mut u.b, last);
        let list = r.list(&mut u.b, 3, [first, second, last].into_iter());
        let block = r.block_of(&mut u.b, list);

        let module = |at: usize| Import::Module(m[at]);
        let all = [module(0), Import::Option, module(1), module(2), module(3), module(4), module(0)];
        r.work.push(NodeId(7));
        let (found, whole) = imported(&mut r, &u, &block, None);
        assert_eq!(found, all);
        let mut before = 0;
        for end in 1..all.len() {
            let (found, read) = imported(&mut r, &u, &block, Some(all[end - 1]));
            assert_eq!(found, all[..end]);
            assert!(before < read && read < whole, "{before} {read} {whole}");
            before = read;
        }
        assert_eq!(r.work, [NodeId(7)]);
    }

    /// One read a node at any depth, without recursion, and a second walk
    /// as deep allocates nothing.
    #[test]
    fn the_imports_of_a_statement_cost_one_read_a_node_at_any_depth() {
        for depth in [1_000u32, 10_000] {
            let mut u = unit();
            let mut r = Rows::default();
            let m = module(&mut u, 1);
            let last = r.qualified(&mut u.b, m, None);
            let value = nested(&mut r, &mut u, depth, last);
            let statement = r.exp(&mut u.b, value);
            // The statement, and the sequences with their operands.
            assert_eq!(imported(&mut r, &u, &statement, None), (vec![Import::Module(m)], 2 * depth + 2));
            let again = allocation_counter::measure(|| {
                r.imports(&u.b, &statement, |_| false);
            });
            assert_eq!(again.count_total, 0, "{again:?}");
        }
    }

    /// A header has a literal from its construction to its release. The id
    /// is that of the literal: its owner is the statement that holds it.
    #[test]
    fn a_live_literal_is_found_by_its_header() {
        let mut u = unit();
        let mut r = Rows::default();
        let (function, header) = function(&mut r, &mut u, None);
        let none = u.b.function_header(crate::bir::VarSpan { start: 0, len: 0 }, Default::default(), LamLoc::NONE);
        let id = r.id(&u.b, Rows::of(&function));
        assert_eq!(r.literal(&u.b, header), Some(id));
        assert_eq!(r.literal(&u.b, none), None);
        let statement = r.exp(&mut u.b, function);
        assert_eq!(r.literal(&u.b, header), Some(id));
        assert_eq!(r.owner(&u.b, id), Some(r.stmt_id(&u.b, &statement)));
        r.release_stmt(&mut u.b, statement);
        assert_eq!(r.literal(&u.b, header), None);
    }

    /// `complete` leaves the arena as `Bir::finish_bulk` does.
    #[test]
    fn a_complete_unit_is_the_one_bulk_construction_ends_with() {
        let build = || {
            let mut u = unit();
            let mut r = Rows::default();
            let inside = u.f;
            let (function, _) = function(&mut r, &mut u, Some(inside));
            let statement = r.exp(&mut u.b, function);
            let list = r.list(&mut u.b, 1, std::iter::once(statement));
            let block = r.block_of(&mut u.b, list);
            (u, r, block)
        };
        let ((mut left, mut r, block), (mut right, _, root)) = (build(), build());
        let bulk = left.b.dump();
        r.complete(&mut left.b, &block);
        right.b.finish_bulk(root.0);
        assert_eq!(left.b.dump(), right.b.dump());
        assert_ne!(left.b.dump(), bulk, "the pass has something to write");
    }

    #[test]
    #[should_panic(expected = "a descent for a flag that is neither HAS_FUN nor HAS_GLOBAL")]
    fn the_descent_is_asked_for_literals_and_globals_only() {
        let mut u = unit();
        let mut r = Rows::default();
        let x = r.var(&mut u.b, u.x);
        let mut statement = r.exp(&mut u.b, x);
        r.below(&mut u.b, &mut statement, flag::SEAL, |_| false);
    }

    /// `g = h + x;`: the variable an assignment writes is the `Var` child
    /// of the assignment, a reference like any other for the descent and
    /// for the walk of references (the builder reads it by its row:
    /// `emit::builder`,
    /// `the_variable_an_assignment_writes_is_found_as_on_rows`).
    #[test]
    fn the_variable_an_assignment_writes_is_a_reference() {
        let mut u = unit();
        let mut r = Rows::default();
        let (g, h) = (global(&mut u), global(&mut u));
        let target = r.var(&mut u.b, g);
        let target_id = r.id(&u.b, Rows::of(&target));
        let (left, right) = (r.var(&mut u.b, h), r.var(&mut u.b, u.x));
        let sum = r.bin_plain(&mut u.b, crate::js_ir::BinOp::Plus, left, right);
        let assignment = r.bin_plain(&mut u.b, crate::js_ir::BinOp::Eq, target, sum);
        let mut referenced = Vec::new();
        let read = r.references(&u.b, &assignment, |_, _, found| {
            if let crate::bir::lower::js::Found::Var { var, .. } = found {
                referenced.push(var);
            }
        });
        // The order of the visits is the implementation's.
        referenced.sort();
        assert_eq!((referenced, read), (vec![u.x, g, h], 5));
        let mut statement = r.exp(&mut u.b, assignment);
        let both = flag::HAS_FUN | flag::HAS_GLOBAL;
        assert_eq!(found(&mut r, &mut u, &mut statement, both, &[g]), (vec![Below::Global(g, 0), Below::Global(h, 0)], 5));
        assert!(u.b.global_qualified(NodeId(target_id)));
    }

    /// A range loop over a variable declared before it holds a reference
    /// to that variable, which is one of the statement's own expressions:
    /// the descent reads it before the bound (the trait's doc comment of
    /// `below` lists it; the builder has no range loop before T6d, whose
    /// constructor adds the same read to `Builder::own`).
    #[test]
    fn the_variable_of_a_loop_over_an_existing_variable_is_one_of_its_expressions() {
        let mut u = unit();
        let mut r = Rows::default();
        let (g, h) = (global(&mut u), global(&mut u));
        let (variable, end) = (u.b.new_node(View::Var { var: g }, 0), u.b.new_node(View::Var { var: h }, 0));
        let list = body(&mut r, &mut u);
        let block = Rows::stmt_node(r.block_of(&mut u.b, list));
        let mut statement =
            Rows::stmt_from_node(u.b.new_node(View::SForRangeExisting { variable, parts: &[end, block], label: None }, 0));
        assert_eq!(r.range_of(&u.b, &statement), Some((Some(g), Kind::Var)));
        let both = flag::HAS_FUN | flag::HAS_GLOBAL;
        // The variable and the bound; the body is the caller's to walk.
        assert_eq!(found(&mut r, &mut u, &mut statement, both, &[g]), (vec![Below::Global(g, 0), Below::Global(h, 0)], 2));
        assert!(u.b.global_qualified(variable) && !u.b.global_qualified(end));
    }

    /// A statement wider than any before it is descended without an
    /// allocation once the work stack was given room for the unit
    /// (`reserve_below`, one allocation, above what the stack holds);
    /// without the room its first descent grows the stack.
    #[test]
    fn the_descent_of_a_wide_statement_allocates_nothing_after_the_reservation() {
        let wide = |r: &mut Rows, u: &mut Unit| {
            let callee = r.var(&mut u.b, u.x);
            let arguments = (0..10_000).map(|_| r.var(&mut u.b, u.f)).collect();
            let value = call(r, u, callee, arguments);
            r.exp(&mut u.b, value)
        };
        let (mut r, mut u) = (Rows::default(), unit());
        let mut statement = wide(&mut r, &mut u);
        // A walk under way keeps what it has pending.
        r.work.push(NodeId(0));
        let reserved = allocation_counter::measure(|| r.reserve_below(&u.b));
        assert_eq!(reserved.count_total, 1, "{reserved:?}");
        assert!(r.work.capacity() > u.b.nodes.len());
        let descended = allocation_counter::measure(|| {
            assert_eq!(r.below(&mut u.b, &mut statement, flag::HAS_FUN, |_| false), 10_002);
        });
        assert_eq!(descended.count_total, 0, "{descended:?}");
        assert_eq!(r.work, [NodeId(0)]);
        let again = allocation_counter::measure(|| r.reserve_below(&u.b));
        assert_eq!(again.count_total, 0, "{again:?}");
        // Without it, the first descent of a wide statement allocates.
        let (mut r, mut u) = (Rows::default(), unit());
        let mut statement = wide(&mut r, &mut u);
        let grown = allocation_counter::measure(|| {
            r.below(&mut u.b, &mut statement, flag::HAS_FUN, |_| false);
        });
        assert!(grown.count_total > 0, "{grown:?}");
    }

    /// `x === null || x === undefined` on a global `g`.
    fn nullish(r: &mut Rows, u: &mut Unit, var: VarId) -> E {
        use crate::js_ir::BinOp;
        let (x, null) = (r.var(&mut u.b, var), r.null(&mut u.b));
        let left = r.bin_plain(&mut u.b, BinOp::EqEqEq, x, null);
        let (x, undefined) = (r.var(&mut u.b, var), r.undefined(&mut u.b, false));
        let right = r.bin_plain(&mut u.b, BinOp::EqEqEq, x, undefined);
        r.bin_plain(&mut u.b, BinOp::Or, left, right)
    }

    /// `g === null || g === undefined`: two references on rows, each
    /// found and each marked (the printer writes `g == null` from them;
    /// the builder keeps one node and gives it twice: `emit::builder`,
    /// `a_global_tested_for_null_and_undefined_is_two_references_of_the_descent`).
    #[test]
    fn a_global_tested_for_null_and_undefined_is_two_references() {
        let mut u = unit();
        let mut r = Rows::default();
        let g = global(&mut u);
        let test = nullish(&mut r, &mut u, g);
        let mut statement = r.exp(&mut u.b, test);
        let both = flag::HAS_FUN | flag::HAS_GLOBAL;
        // The `||`, two `===`, two references, `null` and `undefined`.
        assert_eq!(found(&mut r, &mut u, &mut statement, both, &[g]), (vec![Below::Global(g, 0), Below::Global(g, 0)], 7));
        let sites = &u.b.js_scope.as_ref().unwrap().sites;
        let marked = sites.iter().filter(|site| site.node != NodeId(u32::MAX) && u.b.global_qualified(site.node)).count();
        assert_eq!(marked, 2);
    }

    /// `let var = x;`.
    fn declaration(r: &mut Rows, u: &mut Unit, var: VarId) -> S {
        let value = r.var(&mut u.b, u.x);
        r.declare(&mut u.b, LetKind::Strict, var, Some(value))
    }

    /// The variables `declarations` gives for `list`, and the statements
    /// it read.
    fn declared_in(r: &mut Rows, u: &Unit, list: crate::bir::ListId) -> (Vec<u32>, u32) {
        let mut found = Vec::new();
        let steps = r.steps();
        let read = r.declarations(&u.b, list, |js, a, statement| {
            found.push(js.declared(a, statement).expect("a declaration").0);
        });
        assert_eq!(r.steps(), steps, "a reader counts no step");
        (found, read)
    }

    /// `x; let v2 = x; { let v3 = x; { let v4 = x; } x; } if (x) { let v5
    /// = x; } else { x; } let v6 = x;`: the declarations of the list and
    /// of the blocks among its statements, a block in a block too, in the
    /// order of print; the lists of the `if` are scopes of their own and
    /// are not read. Nine statements are read: five of the list, three of
    /// the outer block, one of the inner. What the work stack held is
    /// left.
    #[test]
    fn the_declarations_of_a_list_are_its_own_and_those_of_the_blocks_spliced_into_it() {
        let (mut r, mut u) = (Rows::default(), unit());
        let vars: Vec<VarId> = (0..5).map(|_| fresh(&mut u)).collect();
        let innermost = declaration(&mut r, &mut u, vars[2]);
        let innermost = r.list(&mut u.b, 1, std::iter::once(innermost));
        let inner = [declaration(&mut r, &mut u, vars[1]), r.explicit_block(&mut u.b, innermost)];
        let tail = body(&mut r, &mut u);
        let tail = r.take_at(&mut u.b, tail, 0);
        let inner = r.list(&mut u.b, 3, inner.into_iter().chain(std::iter::once(tail)));
        let yes = declaration(&mut r, &mut u, vars[3]);
        let yes = r.list(&mut u.b, 1, std::iter::once(yes));
        let no = body(&mut r, &mut u);
        let test = r.var(&mut u.b, u.x);
        let first = r.var(&mut u.b, u.x);
        let statements = [
            r.exp(&mut u.b, first),
            declaration(&mut r, &mut u, vars[0]),
            r.explicit_block(&mut u.b, inner),
            r.if_plain(&mut u.b, test, yes, no),
            declaration(&mut r, &mut u, vars[4]),
        ];
        let list = r.list(&mut u.b, 5, statements.into_iter());
        r.work.push(NodeId(0));
        assert_eq!(declared_in(&mut r, &u, list), (vec![2, 3, 4, 6], 9));
        assert_eq!(r.work, [NodeId(0)]);
    }

    /// `depth` blocks, each `{ let v = x; { ... } }`, beside `depth`
    /// declarations in the list itself.
    fn deep_and_wide_declarations(r: &mut Rows, u: &mut Unit, depth: u32) -> crate::bir::ListId {
        let mut inner: Option<S> = None;
        for _ in 0..depth {
            let var = fresh(u);
            let statements = [Some(declaration(r, u, var)), inner.take()];
            let len = statements.iter().flatten().count() as u32;
            let list = r.list(&mut u.b, len, statements.into_iter().flatten());
            inner = Some(r.explicit_block(&mut u.b, list));
        }
        let mut statements = Vec::new();
        for _ in 0..depth {
            let var = fresh(u);
            statements.push(declaration(r, u, var));
        }
        statements.extend(inner);
        r.list(&mut u.b, depth + 1, statements.into_iter())
    }

    /// The declarations of a list cost one read a statement, at any
    /// depth of blocks in blocks and at any width: 1,000 and 10,000
    /// declarations in the list beside as many blocks nested in each
    /// other, a declaration in each. Each declaration and each block is
    /// read once; nothing is allocated once the stack has the room of
    /// `reserve_below`, and the walk does not recurse (10,000 levels).
    #[test]
    fn the_declarations_of_a_list_cost_one_read_a_statement_at_any_depth_and_width() {
        let mut reads = Vec::new();
        for depth in [1_000u32, 10_000] {
            let (mut r, mut u) = (Rows::default(), unit());
            let list = deep_and_wide_declarations(&mut r, &mut u, depth);
            r.reserve_below(&u.b);
            let mut found = 0;
            let mut read = 0;
            let allocations = allocation_counter::measure(|| {
                read = r.declarations(&u.b, list, |_, _, _| found += 1);
            });
            assert_eq!(allocations.count_total, 0, "{allocations:?}");
            // In the list `depth` declarations and one block; in each
            // block one declaration, and one block in all but the last.
            assert_eq!((found, read), (2 * depth, 3 * depth));
            reads.push(read);
        }
        assert_eq!(reads[1], 10 * reads[0]);
    }

    /// A statement taken out of a list a block still holds keeps the
    /// block as its owner and cannot be released; once owned it is
    /// detached, costs no step, and is released like any statement in
    /// flight. A statement that has no owner stays as it is.
    #[test]
    fn a_statement_taken_out_of_a_list_is_released_once_it_is_owned() {
        let mut u = unit();
        let mut r = Rows::default();
        let mut b = block(&mut r, &mut u, 3);
        let before = listed(&u, &b, 0);
        let list = r.body(&mut u.b, &mut b, 0);
        let taken: Vec<S> = (0..3).map(|at| r.take_at(&mut u.b, list, at)).collect();
        let [first, mut second, third] = <[S; 3]>::try_from(taken).expect("three statements");
        assert_eq!(u.b.parents[second.0.index()], Some(b.0));
        let steps = r.steps();
        r.own(&mut u.b, &mut second);
        assert_eq!(r.steps(), steps, "owning counts no step");
        assert_eq!(u.b.parents[second.0.index()], None);
        assert_eq!(r.stmt_id(&u.b, &second), before[1]);
        // Owned twice, and a statement a constructor made: nothing to do.
        r.own(&mut u.b, &mut second);
        let x = r.var(&mut u.b, u.x);
        let mut made = r.exp(&mut u.b, x);
        r.own(&mut u.b, &mut made);
        assert_eq!(u.b.parents[made.0.index()], None);
        r.release_stmt(&mut u.b, second);
        // The others are the block's still, and the list goes back with
        // the statement made in place of the one released.
        let rebuilt = r.list(&mut u.b, 3, [first, made, third].into_iter());
        r.set_body_adopting(&mut u.b, &mut b, 0, rebuilt);
        let after = listed(&u, &b, 0);
        assert_eq!((after[0], after[2]), (before[0], before[2]));
        assert_ne!(after[1], before[1]);
    }

    /// `callee();` over the variable `f`: a statement with an effect.
    fn effect(r: &mut Rows, u: &mut Unit) -> S {
        let callee = r.var(&mut u.b, u.f);
        let value = call(r, u, callee, Vec::new());
        r.exp(&mut u.b, value)
    }

    /// A list the caller changed is put back: the statements made since
    /// it was taken get the block as their owner, those put back keep it,
    /// and the block's facts are computed again (two pure statements made
    /// a pure block; a call among them makes it one with an effect).
    #[test]
    fn a_changed_list_is_put_back_and_its_block_adopts_and_is_repaired() {
        use crate::bir::NodeFlags;
        let mut u = unit();
        let mut r = Rows::default();
        let mut b = block(&mut r, &mut u, 2);
        assert!(u.b.node(b.0).flags().contains(NodeFlags::PURE));
        // As the replay finds a unit: its construction finished, so the
        // arena keeps the use counts and the validation reads them.
        u.b.finish_bulk(b.0);
        u.b.validate(Some(b.0)).expect("the block as built");
        let list = r.body(&mut u.b, &mut b, 0);
        let (first, mut second) = (r.take_at(&mut u.b, list, 0), r.take_at(&mut u.b, list, 1));
        r.own(&mut u.b, &mut second);
        r.release_stmt(&mut u.b, second);
        let (called, last) = (effect(&mut r, &mut u), {
            let x = r.var(&mut u.b, u.x);
            r.exp(&mut u.b, x)
        });
        let expected = [first.0.0, called.0.0, last.0.0];
        let rebuilt = r.list(&mut u.b, 3, [first, called, last].into_iter());
        let steps = r.steps();
        r.set_body_adopting(&mut u.b, &mut b, 0, rebuilt);
        // One step, and one for each of the two statements adopted.
        assert_eq!(r.steps() - steps, 1 + 2);
        assert_eq!(listed(&u, &b, 0), expected);
        for id in expected {
            assert_eq!(u.b.parents[id as usize], Some(b.0));
        }
        assert!(!u.b.node(b.0).flags().contains(NodeFlags::PURE));
        u.b.validate(Some(b.0)).expect("the block with its changed list");
        assert_eq!((r.stmt_kind(&u.b, &b), r.bodies(&u.b, &b)), (Kind::Block, 1));
    }

    /// The changed body of a function literal is put back by its header,
    /// its block adopting as a statement's list does.
    #[test]
    fn the_changed_body_of_a_function_literal_is_put_back_by_its_header() {
        let mut u = unit();
        let mut r = Rows::default();
        use crate::bir::NodeFlags;
        let (declaration, header) = literal(&mut r, &mut u, 2);
        let body = Rows::literal_block(&u.b, header);
        assert!(u.b.node(body).flags().contains(NodeFlags::PURE));
        // As the replay finds a unit: its construction finished, so the
        // validation reads the facts and the use counts.
        u.b.finish_bulk(declaration.0);
        u.b.validate(Some(declaration.0)).expect("the literal as built");
        let list = r.literal_body(&mut u.b, header);
        let (first, mut second) = (r.take_at(&mut u.b, list, 0), r.take_at(&mut u.b, list, 1));
        r.own(&mut u.b, &mut second);
        r.release_stmt(&mut u.b, second);
        // `x();`: a statement with an effect over the variable the body
        // reads already (an adoption computes no capture).
        let callee = r.var(&mut u.b, u.x);
        let value = call(&mut r, &mut u, callee, Vec::new());
        let called = r.exp(&mut u.b, value);
        let expected = vec![first.0.0, called.0.0];
        let rebuilt = r.list(&mut u.b, 2, [first, called].into_iter());
        let steps = r.steps();
        r.set_literal_body_adopting(&mut u.b, header, rebuilt);
        assert_eq!(r.steps() - steps, 1 + 1);
        assert_eq!(body_of(&u, header), expected);
        assert_eq!(u.b.parents[expected[1] as usize], Some(body));
        // The body's facts are computed again: two pure statements made a
        // pure body, a call among them makes it one with an effect.
        assert!(!u.b.node(body).flags().contains(NodeFlags::PURE));
        u.b.validate(Some(declaration.0)).expect("the literal with its changed body");
    }

    /// A changed list put back costs one step a statement adopted, ten
    /// times as many at ten times the width, and allocates nothing: every
    /// statement of the list was made since the list was taken.
    #[test]
    fn a_changed_list_put_back_costs_one_step_a_statement_at_any_width() {
        let mut steps = Vec::new();
        for width in [1_000u32, 10_000] {
            let mut u = unit();
            let mut r = Rows::default();
            let mut b = block(&mut r, &mut u, width);
            let list = r.body(&mut u.b, &mut b, 0);
            for at in 0..width {
                let mut taken = r.take_at(&mut u.b, list, at);
                r.own(&mut u.b, &mut taken);
                r.release_stmt(&mut u.b, taken);
            }
            let made: Vec<S> = (0..width)
                .map(|_| {
                    let x = r.var(&mut u.b, u.x);
                    r.exp(&mut u.b, x)
                })
                .collect();
            let rebuilt = r.list(&mut u.b, width, made.into_iter());
            let before = r.steps();
            let allocations = allocation_counter::measure(|| r.set_body_adopting(&mut u.b, &mut b, 0, rebuilt));
            assert_eq!(allocations.count_total, 0, "{allocations:?}");
            steps.push(r.steps() - before);
            assert_eq!(r.block_len(&u.b, &b), width);
        }
        assert!(steps[0] >= 1_000, "{steps:?}");
        assert!(steps[1] <= 11 * steps[0], "{steps:?}");
    }

    /// The two implementations of the lowering's interface, given the
    /// same statement, find the same things: each test builds one form on
    /// rows and through the builder (`emit::builder`) and compares what
    /// the visitor of `below` was given, in order, and the set of
    /// variables `references` gives. The variables are numbered alike:
    /// on rows `u.x`, `u.f` and those made here, the last two JavaScript
    /// globals; on the builder the same numbers.
    mod both {
        use super::*;
        use crate::emit::builder::tests::replay::{found_here, referenced};
        use crate::emit::builder::{Builder, J, var};
        use oxc_allocator::Allocator;

        /// The arena of the rows with the variables 0 to 5, of which 4
        /// and 5 are JavaScript globals.
        fn arena() -> Unit {
            let mut u = unit();
            assert_eq!((u.x, u.f), (VarId(0), VarId(1)));
            assert_eq!((fresh(&mut u), fresh(&mut u)), (VarId(2), VarId(3)));
            assert_eq!((global(&mut u), global(&mut u)), (VarId(4), VarId(5)));
            u
        }

        /// A reference to variable `variable` of [`arena`] on the builder.
        fn reference<'a>(b: &mut Builder<'a>, variable: u32) -> J<'a> {
            b.reference(variable, if variable >= 4 { var::GLOBAL } else { 0 })
        }

        /// What `below` finds on rows, as (is a literal, header or
        /// variable), the globals of `qualify` answered "shadowed".
        fn found_on_rows(r: &mut Rows, u: &mut Unit, s: &mut S, want: u16, qualify: &[u32]) -> Vec<(bool, u32)> {
            let mut found = Vec::new();
            r.below(&mut u.b, s, want, |below| match below {
                Below::Function(header) => {
                    found.push((true, header.0));
                    false
                }
                Below::Global(var, _) => {
                    found.push((false, var.0));
                    qualify.contains(&var.0)
                }
            });
            found
        }

        /// The variables `references` gives on rows, sorted, one each.
        fn referenced_on_rows(r: &mut Rows, u: &Unit, e: &E) -> Vec<u32> {
            let mut found = Vec::new();
            r.references(&u.b, e, |_, _, reference| {
                if let crate::bir::lower::js::Found::Var { var, .. } = reference {
                    found.push(var.0);
                }
            });
            found.sort();
            found.dedup();
            found
        }

        const BOTH: u16 = flag::HAS_FUN | flag::HAS_GLOBAL;

        /// What each statement of `list` holds on rows, as the flags the
        /// builder keeps for it (`HAS_FUN`, `HAS_GLOBAL`): what a descent
        /// of the statement finds. The statements are taken and listed
        /// again; returns the list to put back.
        fn held_in(r: &mut Rows, u: &mut Unit, list: crate::bir::ListId) -> (Vec<u16>, crate::bir::ListId) {
            let len = r.len(&u.b, list);
            let mut held = Vec::new();
            let mut statements = Vec::new();
            for at in 0..len {
                let mut statement = r.take_at(&mut u.b, list, at);
                let found = found_on_rows(r, u, &mut statement, BOTH, &[]);
                held.push(found.iter().fold(0, |all, (function, _)| all | if *function { flag::HAS_FUN } else { flag::HAS_GLOBAL }));
                statements.push(statement);
            }
            (held, r.list(&mut u.b, len, statements.into_iter()))
        }

        /// [`held_in`] for the one list of the block `block`.
        fn held_on_rows(r: &mut Rows, u: &mut Unit, block: &mut S) -> Vec<u16> {
            let list = r.body(&mut u.b, block, 0);
            let (held, list) = held_in(r, u, list);
            r.set_body(&mut u.b, block, 0, list);
            held
        }

        /// The kind and the five flags of each expression of this slice, and what the
        /// readers of the lowering's interface say of each statement, are those of the
        /// rows for the same form.
        #[test]
        fn the_rows_and_the_readers_of_the_forms_that_hold_more() {
            use crate::bir::lower::js_stmt::Range;
            use crate::bir::{ImportId, JsxHeader, ListId, PropertySpan, SwitchInput, VarSpan};
            use crate::emit::builder::List;
            use crate::emit::builder_jsx::Element;
            use crate::emit::builder_program::{Bound, Case};
            use crate::emit::builder_shape::Scalar;
            use crate::js_ir::ForDirection;

            fn empty_list(r: &mut Rows, a: &mut Bir) -> ListId {
                r.list(a, 0, std::iter::empty())
            }
            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            let (mut r, mut u) = (Rows::default(), arena());
            let v = VarId;
            // The arena binds a variable once: each form has its own.
            let mut binders = (0..9).map(|_| fresh(&mut u)).collect::<Vec<_>>().into_iter();
            let mut bind = || binders.next().unwrap();
            let text_id = u.b.intern_text("a + b");

            let mut expressions = Vec::new();
            for member in [None, Some("make")] {
                let id = member.map(|member| u.b.intern_text(member));
                expressions.push((b.qualified(3, &crate::js_ir::Kind::Ml, member, crate::emit::builder_program::Imported { import: 0, member: id.map_or(0, |id| id.0 + 1) }, 0), r.qualified(&mut u.b, ImportId(0), id)));
            }
            for statement in [false, true] {
                expressions.push((b.raw("a + b", 0, statement, 99), r.raw(&mut u.b, text_id, statement)));
            }
            let header = u.b.function_header(VarSpan { start: 0, len: 0 }, Default::default(), LamLoc::NONE);
            let body = empty_list(&mut r, &mut u.b);
            expressions.push((b.plain(0, List::EMPTY), r.function(&mut u.b, header, body)));
            for preserve in [false, true] {
                b.preserve = preserve;
                let info = u.b.js_info(JsPayload::Jsx(JsxHeader { props: PropertySpan { start: 0, len: 0 }, children: 1, ..Default::default() }));
                let (mark, on_rows) = (b.mark(), r.mark());
                for _ in 0..2 {
                    let (ours, theirs) = (b.reference(1, 0), r.var(&mut u.b, v(1)));
                    b.push(ours);
                    r.push(theirs);
                }
                let (callee, theirs) = (b.reference(0, 0), r.var(&mut u.b, v(0)));
                let ours = b.jsx(callee, mark, Element { children: Some(1), spread: false, key: false, multi: false, fragment: false }, std::iter::empty(), |_| "", 0);
                expressions.push((ours, r.jsx_element(&mut u.b, theirs, on_rows, info, true)));
            }
            for (ours, theirs) in &expressions {
                let node = Rows::of(theirs);
                assert_eq!(ours.row.kind, r.kind(&u.b, node));
                for bit in [flag::PURE, flag::STRICT, flag::DELAY_SAFE, flag::SUBEXPR, flag::DUPLICABLE] {
                    assert_eq!(ours.row.has(bit), r.has(&u.b, node, bit), "{bit} of a {:?}", ours.row.kind);
                }
            }

            let mut statements = Vec::new();
            for (computed, init) in [(false, false), (false, true), (true, false), (true, true)] {
                let mut end = b.reference(1, 0);
                let mut theirs = r.var(&mut u.b, v(1));
                if computed {
                    end = b.length(end);
                    theirs = r.length(&mut u.b, theirs, crate::js_ir::op::LengthObject::Array);
                }
                let first = init.then(|| b.int(0));
                let var = bind();
                let ours = b.for_range(None, var.0, first, Bound { end, direction: ForDirection::Upto, finish: 90 }, List::EMPTY);
                let range = Range { init: init.then(|| r.int_literal(&mut u.b, 0)), end: theirs, direction: 0 };
                let body = empty_list(&mut r, &mut u.b);
                statements.push((ours, r.for_range(&mut u.b, var, range, body, None)));
            }
            for awaited in [false, true] {
                let (ours, theirs) = (b.reference(1, 0), r.var(&mut u.b, v(1)));
                let body = empty_list(&mut r, &mut u.b);
                let var = bind();
                statements.push((b.for_of(None, var.0, ours, List::EMPTY, awaited), r.for_of(&mut u.b, var, theirs, body, None, awaited)));
            }
            for (handler, finaliser) in [(true, false), (false, true), (true, true)] {
                let var = bind();
                let ours = b.try_(List::EMPTY, handler.then_some((var.0, List::EMPTY)), finaliser.then_some(List::EMPTY));
                let body = empty_list(&mut r, &mut u.b);
                let caught = handler.then(|| (var, empty_list(&mut r, &mut u.b)));
                let last = finaliser.then(|| empty_list(&mut r, &mut u.b));
                statements.push((ours, r.try_(&mut u.b, body, caught, last)));
            }
            let (scrutinee, mark) = (b.reference(1, 0), b.stage_mark());
            for _ in 0..3 {
                let block = b.block(List::EMPTY);
                b.stage(block);
            }
            let actions = b.list(mark);
            let cases = [Some(1), Some(2), None].map(|test| Case { test: test.map(Scalar::Int), breaks: true });
            let ours = b.switch(scrutinee, cases.into_iter(), actions, 0, false);
            let header = u.b.switch_header(SwitchInput {
                keys: Vec::new(),
                clauses: Vec::new(),
                constants: 0,
                consts_full: false,
                blocks_full: false,
                has_default: true,
                dispatch: crate::lambda::SwitchDispatch::Direct,
            });
            let blocks: Vec<_> = (0..3)
                .map(|_| {
                    let body = empty_list(&mut r, &mut u.b);
                    r.block_of(&mut u.b, body)
                })
                .collect();
            let actions = r.list(&mut u.b, 3, blocks.into_iter());
            let theirs = r.var(&mut u.b, v(1));
            statements.push((ours, r.switch(&mut u.b, theirs, actions, header, false)));
            for (ours, theirs) in &statements {
                assert_eq!(ours.row.kind, r.stmt_kind(&u.b, theirs));
                let binder = r.binder(&u.b, theirs).map(|variable| variable.0);
                assert_eq!(b.binder(ours), binder, "{:?}", ours.row.kind);
                let range = r.range_of(&u.b, theirs).map(|(variable, kind)| (variable.map(|variable| variable.0), kind));
                assert_eq!(b.range_of(ours), range);
                assert_eq!(b.bodies(ours), r.bodies(&u.b, theirs), "{:?}", ours.row.kind);
            }
        }

        /// `g4 = g5 + x;`: the variable an assignment writes.
        #[test]
        fn the_variable_an_assignment_writes() {
            let (mut r, mut u) = (Rows::default(), arena());
            let target = r.var(&mut u.b, VarId(4));
            let (left, right) = (r.var(&mut u.b, VarId(5)), r.var(&mut u.b, VarId(0)));
            let sum = r.bin_plain(&mut u.b, crate::js_ir::BinOp::Plus, left, right);
            let assignment = r.bin_plain(&mut u.b, crate::js_ir::BinOp::Eq, target, sum);
            let rows_referenced = referenced_on_rows(&mut r, &u, &assignment);
            let mut statement = r.exp(&mut u.b, assignment);
            let rows_found = found_on_rows(&mut r, &mut u, &mut statement, BOTH, &[4]);
            assert_eq!((&rows_found[..], &rows_referenced[..]), (&[(false, 4), (false, 5)][..], &[0, 4, 5][..]));

            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            let target = reference(&mut b, 4);
            let (left, right) = (reference(&mut b, 5), reference(&mut b, 0));
            let sum = b.bin(crate::js_ir::BinOp::Plus, left, right);
            let assignment = b.bin(crate::js_ir::BinOp::Eq, target, sum);
            assert_eq!(referenced(&mut b, &assignment), rows_referenced);
            let statement = b.exp(assignment);
            assert_eq!(found_here(&mut b, &statement, BOTH, &[4]), rows_found);
        }

        /// `g4 === null || g4 === undefined`: two references in the
        /// lowering, one node on the builder, two finds on both.
        #[test]
        fn a_global_tested_for_null_and_undefined() {
            let (mut r, mut u) = (Rows::default(), arena());
            let test = nullish(&mut r, &mut u, VarId(4));
            let rows_referenced = referenced_on_rows(&mut r, &u, &test);
            let mut statement = r.exp(&mut u.b, test);
            let rows_found = found_on_rows(&mut r, &mut u, &mut statement, BOTH, &[4]);
            assert_eq!((&rows_found[..], &rows_referenced[..]), (&[(false, 4), (false, 4)][..], &[4][..]));

            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            let test = crate::emit::builder::tests::replay::nullish(&mut b, 4, var::GLOBAL);
            assert_eq!(referenced(&mut b, &test), rows_referenced);
            let statement = b.exp(test);
            assert_eq!(found_here(&mut b, &statement, BOTH, &[4]), rows_found);
        }

        /// `g4();`, a call whose one argument is the unit value (the
        /// builder does not print it), and `while (g5) { x; }` without
        /// a label.
        #[test]
        fn a_call_with_a_unit_argument_and_a_loop_without_a_label() {
            let (mut r, mut u) = (Rows::default(), arena());
            let (callee, unit) = (r.var(&mut u.b, VarId(4)), r.undefined(&mut u.b, true));
            let value = call(&mut r, &mut u, callee, vec![unit]);
            let mut statement = r.exp(&mut u.b, value);
            let test = r.var(&mut u.b, VarId(5));
            let list = body(&mut r, &mut u);
            let mut looping = r.while_(&mut u.b, test, list, None);
            let rows_found = [
                found_on_rows(&mut r, &mut u, &mut statement, BOTH, &[]),
                found_on_rows(&mut r, &mut u, &mut looping, BOTH, &[]),
            ];
            assert_eq!(rows_found, [[(false, 4)], [(false, 5)]]);

            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            let statements = crate::emit::builder::tests::replay::unit_call_and_loop(&mut b);
            for (statement, on_rows) in statements.iter().zip(rows_found) {
                assert_eq!(found_here(&mut b, statement, BOTH, &[]), on_rows);
            }
        }

        type Built<'a> = crate::emit::builder::S<'a>;

        /// [`arena`] with the variable 6, a third JavaScript global: a
        /// form of three places has a global of its own in each.
        fn wide_arena() -> Unit {
            let mut u = arena();
            assert_eq!(global(&mut u), VarId(6));
            u
        }

        /// One form built on rows and on the builder: what `below` asked
        /// for `want` gives on each side (the finds, their order and how
        /// many), which is `expected` on both.
        fn alike(
            on_rows: fn(&mut Rows, &mut Unit) -> S,
            on_builder: for<'a> fn(&mut Builder<'a>) -> Built<'a>,
            want: u16,
            expected: &[(bool, u32)],
        ) {
            let (mut r, mut u) = (Rows::default(), wide_arena());
            let mut statement = on_rows(&mut r, &mut u);
            let rows_found = found_on_rows(&mut r, &mut u, &mut statement, want, &[]);
            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            let statement = on_builder(&mut b);
            let builder_found = found_here(&mut b, &statement, want, &[]);
            assert_eq!((&rows_found[..], &builder_found[..]), (expected, expected));
        }

        /// `v0;` on rows.
        fn body_statement(r: &mut Rows, u: &mut Unit) -> S {
            let value = r.var(&mut u.b, VarId(0));
            r.exp(&mut u.b, value)
        }

        /// A function literal of the next header over one `x;`, on rows.
        fn literal(r: &mut Rows, u: &mut Unit) -> E {
            function(r, u, None).0
        }

        /// The list of one `v0;` on the builder.
        fn effect<'a>(b: &mut Builder<'a>) -> crate::emit::builder::List {
            let mark = b.stage_mark();
            let value = reference(b, 0);
            let statement = b.exp(value);
            b.stage(statement);
            b.list(mark)
        }

        /// The function literal of `header` over one `v0;` on the builder.
        fn built_literal<'a>(b: &mut Builder<'a>, header: u32) -> J<'a> {
            let body = effect(b);
            b.plain(header, body)
        }

        /// `callee(...arguments)` on the builder.
        fn built_call<'a>(b: &mut Builder<'a>, callee: J<'a>, arguments: Vec<J<'a>>) -> J<'a> {
            let mark = b.mark();
            for argument in arguments {
                b.push(argument);
            }
            b.call(callee, mark, 0, false)
        }

        /// `v0; let v2 = v0; { let v3 = v0; { let v1 = v0; } } if (v0) {
        /// let v4 = v0; } else { v0; }`: the declarations a list binds are
        /// the same variables in the same order on both sides, and both
        /// read the same statements (four of the list, two of the outer
        /// block, one of the inner).
        #[test]
        fn the_declarations_of_a_list_and_of_the_blocks_spliced_into_it() {
            let (mut r, mut u) = (Rows::default(), arena());
            let innermost = declaration(&mut r, &mut u, VarId(1));
            let innermost = r.list(&mut u.b, 1, std::iter::once(innermost));
            let inner = [declaration(&mut r, &mut u, VarId(3)), r.explicit_block(&mut u.b, innermost)];
            let inner = r.list(&mut u.b, 2, inner.into_iter());
            let yes = declaration(&mut r, &mut u, VarId(4));
            let yes = r.list(&mut u.b, 1, std::iter::once(yes));
            let no = body(&mut r, &mut u);
            let (first, test) = (r.var(&mut u.b, u.x), r.var(&mut u.b, u.x));
            let statements = [
                r.exp(&mut u.b, first),
                declaration(&mut r, &mut u, VarId(2)),
                r.explicit_block(&mut u.b, inner),
                r.if_plain(&mut u.b, test, yes, no),
            ];
            let list = r.list(&mut u.b, 4, statements.into_iter());
            let on_rows = declared_in(&mut r, &u, list);
            assert_eq!(on_rows, (vec![2, 3, 1], 7));

            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            let declare = |b: &mut Builder<'_>, variable: u32| {
                let value = b.reference(0, 0);
                let statement = b.declare(variable, LetKind::Strict as u8, Some(value));
                b.stage(statement);
            };
            let innermost = b.stage_mark();
            declare(&mut b, 1);
            let innermost = b.list(innermost);
            let inner = b.stage_mark();
            declare(&mut b, 3);
            let block = b.block(innermost);
            b.stage(block);
            let inner = b.list(inner);
            let yes = b.stage_mark();
            declare(&mut b, 4);
            let yes = b.list(yes);
            let no = effect(&mut b);
            let mark = b.stage_mark();
            let first = b.reference(0, 0);
            let first = b.exp(first);
            b.stage(first);
            declare(&mut b, 2);
            let block = b.block(inner);
            b.stage(block);
            let test = b.reference(0, 0);
            let branch = b.if_(test, yes, no);
            b.stage(branch);
            let list = b.list(mark);
            let mut found = Vec::new();
            let read = b.declarations(list, |_, _, row| found.push(row.payload));
            assert_eq!((found, read), on_rows);
        }

        /// `(() => { x; });`: a function literal that is the whole value
        /// of its statement, asked for alone: its header, once. Asked
        /// for globals only, nothing.
        #[test]
        fn a_function_literal_alone() {
            fn on_rows(r: &mut Rows, u: &mut Unit) -> S {
                let value = literal(r, u);
                r.exp(&mut u.b, value)
            }
            fn on_builder<'a>(b: &mut Builder<'a>) -> Built<'a> {
                let value = built_literal(b, 0);
                b.exp(value)
            }
            alike(on_rows, on_builder, flag::HAS_FUN, &[(true, 0)]);
            alike(on_rows, on_builder, flag::HAS_GLOBAL, &[]);
        }

        /// `x(f(() => { x; }));`: a function literal two levels below the
        /// value of its statement.
        #[test]
        fn a_function_literal_two_levels_down() {
            fn on_rows(r: &mut Rows, u: &mut Unit) -> S {
                let (outer, inner) = (r.var(&mut u.b, u.x), r.var(&mut u.b, u.f));
                let value = literal(r, u);
                let inner = call(r, u, inner, vec![value]);
                let value = call(r, u, outer, vec![inner]);
                r.exp(&mut u.b, value)
            }
            fn on_builder<'a>(b: &mut Builder<'a>) -> Built<'a> {
                let (outer, inner) = (reference(b, 0), reference(b, 1));
                let value = built_literal(b, 0);
                let inner = built_call(b, inner, vec![value]);
                let value = built_call(b, outer, vec![inner]);
                b.exp(value)
            }
            alike(on_rows, on_builder, flag::HAS_FUN, &[(true, 0)]);
        }

        /// `x(() => { x; }, g4, () => { x; });`: two function literals in
        /// one statement come in operand order, which is the order they
        /// print in and the order the naming replay names them in
        /// (decision 24); with the globals asked for too, the global
        /// comes between them.
        #[test]
        fn two_function_literals_in_one_statement_come_in_operand_order() {
            fn on_rows(r: &mut Rows, u: &mut Unit) -> S {
                let callee = r.var(&mut u.b, u.x);
                let first = literal(r, u);
                let between = r.var(&mut u.b, VarId(4));
                let second = literal(r, u);
                let value = call(r, u, callee, vec![first, between, second]);
                r.exp(&mut u.b, value)
            }
            fn on_builder<'a>(b: &mut Builder<'a>) -> Built<'a> {
                let callee = reference(b, 0);
                let first = built_literal(b, 0);
                let between = reference(b, 4);
                let second = built_literal(b, 1);
                let value = built_call(b, callee, vec![first, between, second]);
                b.exp(value)
            }
            alike(on_rows, on_builder, flag::HAS_FUN, &[(true, 0), (true, 1)]);
            alike(on_rows, on_builder, BOTH, &[(true, 0), (false, 4), (true, 1)]);
        }

        /// `g4.name = g5;`: the object of a member that is written, then
        /// the value.
        #[test]
        fn an_assignment_to_a_member() {
            fn on_rows(r: &mut Rows, u: &mut Unit) -> S {
                let object = r.var(&mut u.b, VarId(4));
                let target = r.dot(&mut u.b, object, u.name, crate::js_ir::arena::FieldPos::NONE, false);
                let value = r.var(&mut u.b, VarId(5));
                let assignment = r.bin_plain(&mut u.b, crate::js_ir::BinOp::Eq, target, value);
                r.exp(&mut u.b, assignment)
            }
            fn on_builder<'a>(b: &mut Builder<'a>) -> Built<'a> {
                let object = reference(b, 4);
                let target = b.dot(object, "name", None, false);
                let value = reference(b, 5);
                let assignment = b.bin(crate::js_ir::BinOp::Eq, target, value);
                b.exp(assignment)
            }
            alike(on_rows, on_builder, flag::HAS_GLOBAL, &[(false, 4), (false, 5)]);
        }

        /// `g4[g5] = g6;`: the object, the index, the value.
        #[test]
        fn an_assignment_to_an_index() {
            fn on_rows(r: &mut Rows, u: &mut Unit) -> S {
                let (object, index) = (r.var(&mut u.b, VarId(4)), r.var(&mut u.b, VarId(5)));
                let target = r.index(&mut u.b, object, index);
                let value = r.var(&mut u.b, VarId(6));
                let assignment = r.bin_plain(&mut u.b, crate::js_ir::BinOp::Eq, target, value);
                r.exp(&mut u.b, assignment)
            }
            fn on_builder<'a>(b: &mut Builder<'a>) -> Built<'a> {
                let (object, index) = (reference(b, 4), reference(b, 5));
                let target = b.index(object, index);
                let value = reference(b, 6);
                let assignment = b.bin(crate::js_ir::BinOp::Eq, target, value);
                b.exp(assignment)
            }
            alike(on_rows, on_builder, flag::HAS_GLOBAL, &[(false, 4), (false, 5), (false, 6)]);
        }

        /// `g4 ? g5 : g6;`: the test, the value when it holds, the value
        /// when it does not.
        #[test]
        fn a_conditional() {
            fn on_rows(r: &mut Rows, u: &mut Unit) -> S {
                let (test, then) = (r.var(&mut u.b, VarId(4)), r.var(&mut u.b, VarId(5)));
                let otherwise = r.var(&mut u.b, VarId(6));
                let value = r.cond(&mut u.b, test, then, otherwise);
                assert_eq!(r.kind(&u.b, Rows::of(&value)), Kind::Cond, "the rule kept the conditional");
                r.exp(&mut u.b, value)
            }
            fn on_builder<'a>(b: &mut Builder<'a>) -> Built<'a> {
                let (test, then, otherwise) = (reference(b, 4), reference(b, 5), reference(b, 6));
                let value = b.cond(test, then, otherwise);
                b.exp(value)
            }
            alike(on_rows, on_builder, flag::HAS_GLOBAL, &[(false, 4), (false, 5), (false, 6)]);
        }

        /// `(g4, g5);`: a sequence, first then second.
        #[test]
        fn a_sequence() {
            fn on_rows(r: &mut Rows, u: &mut Unit) -> S {
                let (first, second) = (r.var(&mut u.b, VarId(4)), r.var(&mut u.b, VarId(5)));
                let value = r.seq(&mut u.b, first, second);
                r.exp(&mut u.b, value)
            }
            fn on_builder<'a>(b: &mut Builder<'a>) -> Built<'a> {
                let (first, second) = (reference(b, 4), reference(b, 5));
                let value = b.seq(first, second);
                b.exp(value)
            }
            alike(on_rows, on_builder, flag::HAS_GLOBAL, &[(false, 4), (false, 5)]);
        }

        /// `new g4(g5, g6);`: the callee, then the arguments in order.
        #[test]
        fn a_construction() {
            fn on_rows(r: &mut Rows, u: &mut Unit) -> S {
                let callee = r.var(&mut u.b, VarId(4));
                let mark = r.mark();
                for argument in [VarId(5), VarId(6)] {
                    let argument = r.var(&mut u.b, argument);
                    r.push(argument);
                }
                let value = r.new_(&mut u.b, callee, mark);
                r.exp(&mut u.b, value)
            }
            fn on_builder<'a>(b: &mut Builder<'a>) -> Built<'a> {
                let callee = reference(b, 4);
                let mark = b.mark();
                for argument in [5, 6] {
                    let argument = reference(b, argument);
                    b.push(argument);
                }
                let value = b.new_(callee, mark);
                b.exp(value)
            }
            alike(on_rows, on_builder, flag::HAS_GLOBAL, &[(false, 4), (false, 5), (false, 6)]);
        }

        /// `g4 == null;` written as the one test `is_nullish` builds: one
        /// reference on both sides, where the pair `g4 === null || g4 ===
        /// undefined` is two ([`a_global_tested_for_null_and_undefined`]).
        #[test]
        fn the_nullish_test_of_one_reference() {
            fn on_rows(r: &mut Rows, u: &mut Unit) -> S {
                let value = r.var(&mut u.b, VarId(4));
                let test = r.is_nullish(&mut u.b, value);
                r.exp(&mut u.b, test)
            }
            fn on_builder<'a>(b: &mut Builder<'a>) -> Built<'a> {
                let value = reference(b, 4);
                let test = b.is_nullish(value);
                b.exp(test)
            }
            alike(on_rows, on_builder, flag::HAS_GLOBAL, &[(false, 4)]);
        }

        /// `name: while (g4) { x; }`: the test of a loop under a label.
        #[test]
        fn a_loop_with_a_label() {
            fn on_rows(r: &mut Rows, u: &mut Unit) -> S {
                let test = r.var(&mut u.b, VarId(4));
                let list = body(r, u);
                r.while_(&mut u.b, test, list, Some(u.name))
            }
            fn on_builder<'a>(b: &mut Builder<'a>) -> Built<'a> {
                let test = reference(b, 4);
                let list = effect(b);
                b.while_(Some(1), test, list)
            }
            alike(on_rows, on_builder, flag::HAS_GLOBAL, &[(false, 4)]);
        }

        /// `return g4;` and `throw g5;`.
        #[test]
        fn a_return_and_a_throw() {
            fn returned(r: &mut Rows, u: &mut Unit) -> S {
                let value = r.var(&mut u.b, VarId(4));
                r.return_(&mut u.b, value)
            }
            fn built_return<'a>(b: &mut Builder<'a>) -> Built<'a> {
                let value = reference(b, 4);
                b.return_(value)
            }
            fn thrown(r: &mut Rows, u: &mut Unit) -> S {
                let value = r.var(&mut u.b, VarId(5));
                r.throw(&mut u.b, value)
            }
            fn built_throw<'a>(b: &mut Builder<'a>) -> Built<'a> {
                let value = reference(b, 5);
                b.throw(value)
            }
            alike(returned, built_return, flag::HAS_GLOBAL, &[(false, 4)]);
            alike(thrown, built_throw, flag::HAS_GLOBAL, &[(false, 5)]);
        }

        /// `let v2 = g4 + g5;`: the value of a declaration; the variable
        /// it binds is no reference.
        #[test]
        fn a_declaration_with_a_value() {
            fn on_rows(r: &mut Rows, u: &mut Unit) -> S {
                let (left, right) = (r.var(&mut u.b, VarId(4)), r.var(&mut u.b, VarId(5)));
                let value = r.bin_plain(&mut u.b, crate::js_ir::BinOp::Plus, left, right);
                r.declare(&mut u.b, LetKind::Strict, VarId(2), Some(value))
            }
            fn on_builder<'a>(b: &mut Builder<'a>) -> Built<'a> {
                let (left, right) = (reference(b, 4), reference(b, 5));
                let value = b.bin(crate::js_ir::BinOp::Plus, left, right);
                b.declare(2, LetKind::Strict as u8, Some(value))
            }
            alike(on_rows, on_builder, flag::HAS_GLOBAL, &[(false, 4), (false, 5)]);
        }

        /// `if (g4) { x; } else { x; }`: the test of an `if`; a global in
        /// one of its lists is the caller's to find (`body`), on both
        /// sides.
        #[test]
        fn the_test_of_an_if() {
            fn on_rows(r: &mut Rows, u: &mut Unit) -> S {
                let test = r.var(&mut u.b, VarId(4));
                let inside = r.var(&mut u.b, VarId(5));
                let inside = r.exp(&mut u.b, inside);
                let yes = r.list(&mut u.b, 1, std::iter::once(inside));
                let no = body(r, u);
                r.if_plain(&mut u.b, test, yes, no)
            }
            fn on_builder<'a>(b: &mut Builder<'a>) -> Built<'a> {
                let test = reference(b, 4);
                let mark = b.stage_mark();
                let inside = reference(b, 5);
                let inside = b.exp(inside);
                b.stage(inside);
                let yes = b.list(mark);
                let no = effect(b);
                b.if_(test, yes, no)
            }
            alike(on_rows, on_builder, flag::HAS_GLOBAL, &[(false, 4)]);
        }

        /// `{ v0; v0; }` with its second statement owned, dropped and
        /// replaced by `return v1;`, and a third `v0;` made: the list is
        /// put back as a changed list on both sides, and both give a
        /// block of the same three kinds in the same order whose first
        /// statement is the one that was taken.
        #[test]
        fn a_changed_list_put_back() {
            let (mut r, mut u) = (Rows::default(), arena());
            let statements = [body_statement(&mut r, &mut u), body_statement(&mut r, &mut u)];
            let list = r.list(&mut u.b, 2, statements.into_iter());
            let mut block = r.block_of(&mut u.b, list);
            let list = r.body(&mut u.b, &mut block, 0);
            let (first, mut second) = (r.take_at(&mut u.b, list, 0), r.take_at(&mut u.b, list, 1));
            let kept = r.stmt_id(&u.b, &first);
            r.own(&mut u.b, &mut second);
            r.release_stmt(&mut u.b, second);
            let value = r.var(&mut u.b, VarId(4));
            let replaced = r.return_(&mut u.b, value);
            let value = literal(&mut r, &mut u);
            let last = r.exp(&mut u.b, value);
            let rebuilt = r.list(&mut u.b, 3, [first, replaced, last].into_iter());
            r.set_body_adopting(&mut u.b, &mut block, 0, rebuilt);
            let on_rows: Vec<Kind> = (0..r.block_len(&u.b, &block)).map(|at| r.with_block_stmt(&u.b, &block, at, |s| r.stmt_kind(&u.b, s))).collect();
            assert_eq!(r.with_block_stmt(&u.b, &block, 0, |s| r.stmt_id(&u.b, s)), kept);
            let rows_hold = held_on_rows(&mut r, &mut u, &mut block);

            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            b.reserve_literals(1);
            let mark = b.stage_mark();
            for _ in 0..2 {
                let value = reference(&mut b, 0);
                let statement = b.exp(value);
                b.stage(statement);
            }
            let list = b.list(mark);
            let mut block = b.block(list);
            assert_eq!(block.row.flags & BOTH, 0);
            let list = b.take_body(&mut block, 0);
            let (first, mut second) = (b.take(list, 0), b.take(list, 1));
            let kept = first.stmt.node_id();
            b.own_statement(&mut second);
            let value = reference(&mut b, 4);
            let replaced = b.return_(value);
            let value = built_literal(&mut b, 0);
            let last = b.exp(value);
            let mark = b.stage_mark();
            for statement in [first, replaced, last] {
                b.stage(statement);
            }
            let rebuilt = b.list(mark);
            b.set_body_adopting(&mut block, 0, rebuilt);
            let list = b.take_body(&mut block, 0);
            let on_builder: Vec<Kind> = (0..list.len()).map(|at| b.row_at(list, at).kind).collect();
            assert_eq!(b.statement_at(list, 0).stmt.node_id(), kept);
            assert_eq!((&on_rows[..], &on_builder[..]), (&[Kind::Exp, Kind::Return, Kind::Exp][..], &[Kind::Exp, Kind::Return, Kind::Exp][..]));
            // What each statement holds, and the block over them: on rows
            // what a descent finds, on the builder the flags a descent
            // follows. The second holds a global, the third a function
            // literal, the block both.
            let builder_hold: Vec<u16> = (0..list.len()).map(|at| b.row_at(list, at).flags & BOTH).collect();
            assert_eq!(rows_hold, [0, flag::HAS_GLOBAL, flag::HAS_FUN]);
            assert_eq!(builder_hold, rows_hold);
            assert_eq!(block.row.flags & BOTH, rows_hold.iter().fold(0, |all, held| all | held));
            assert_eq!(b.statement_row(&block.stmt), block.row);
        }

        /// The body `v0; v0;` of a function literal with its second
        /// statement owned, dropped and replaced by `return g4;`: put back
        /// by the header as a changed list on both sides, and the body
        /// taken again is the same two kinds on both.
        #[test]
        fn the_changed_body_of_a_function_literal_put_back() {
            let (mut r, mut u) = (Rows::default(), arena());
            let header = u.b.function_header(crate::bir::VarSpan { start: 0, len: 0 }, Default::default(), LamLoc::NONE);
            let statements = [body_statement(&mut r, &mut u), body_statement(&mut r, &mut u)];
            let list = r.list(&mut u.b, 2, statements.into_iter());
            let function = r.function(&mut u.b, header, list);
            let _holder = r.exp(&mut u.b, function);
            let list = r.literal_body(&mut u.b, header);
            let (first, mut second) = (r.take_at(&mut u.b, list, 0), r.take_at(&mut u.b, list, 1));
            r.own(&mut u.b, &mut second);
            r.release_stmt(&mut u.b, second);
            let value = r.var(&mut u.b, VarId(4));
            let replaced = r.return_(&mut u.b, value);
            let rebuilt = r.list(&mut u.b, 2, [first, replaced].into_iter());
            r.set_literal_body_adopting(&mut u.b, header, rebuilt);
            let again = r.literal_body(&mut u.b, header);
            let on_rows: Vec<Kind> = (0..r.len(&u.b, again)).map(|at| r.kind_at(&u.b, again, at)).collect();
            let (rows_hold, again) = held_in(&mut r, &mut u, again);
            r.set_literal_body(&mut u.b, header, again);

            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            let mark = b.stage_mark();
            for _ in 0..2 {
                let value = reference(&mut b, 0);
                let statement = b.exp(value);
                b.stage(statement);
            }
            let list = b.list(mark);
            let _literal = b.plain(header.0, list);
            let list = b.literal_body(header.0);
            let (first, mut second) = (b.take(list, 0), b.take(list, 1));
            b.own_statement(&mut second);
            let value = reference(&mut b, 4);
            let replaced = b.return_(value);
            let mark = b.stage_mark();
            b.stage(first);
            b.stage(replaced);
            let rebuilt = b.list(mark);
            b.set_literal_body_adopting(header.0, rebuilt);
            let again = b.literal_body(header.0);
            let on_builder: Vec<Kind> = (0..again.len()).map(|at| b.row_at(again, at).kind).collect();
            assert_eq!((&on_rows[..], &on_builder[..]), (&[Kind::Exp, Kind::Return][..], &[Kind::Exp, Kind::Return][..]));
            // What each statement of the body holds: on rows what a
            // descent finds, on the builder the flags of its row.
            let builder_hold: Vec<u16> = (0..again.len()).map(|at| b.row_at(again, at).flags & BOTH).collect();
            assert_eq!(rows_hold, [0, flag::HAS_GLOBAL]);
            assert_eq!(builder_hold, rows_hold);
        }
    }
}

/// The functions of THREE_TREES 11.4, "T4g: the splice".
mod splice {
    use super::*;
    use crate::bir::j::plain;
    use crate::bir::lower::splice::{Argument, Substitution};
    use crate::bir::{FuncId, VarSpan};
    use crate::js_ir::BinOp;

    /// `let f = x`, or `let f`.
    fn declaration(r: &mut Rows, u: &mut Unit, valued: bool) -> S {
        let value = valued.then(|| r.var(&mut u.b, u.x));
        r.declare(&mut u.b, LetKind::Strict, u.f, value)
    }

    /// The value is the one that stood there, detached as `Bir::detach` does;
    /// what stays is the declaration `JsStmt::declare` makes without a value.
    #[test]
    fn the_value_of_a_declaration_is_taken_out() {
        let (mut left, mut right) = (unit(), unit());
        let (mut r, mut t) = (Rows::default(), Rows::default());
        let mut ours = declaration(&mut r, &mut left, true);
        let value = r.value_of(&left.b, &ours).map(|value| r.id(&left.b, value));
        let steps = r.steps();
        let taken = r.take_initialiser(&mut left.b, &mut ours).expect("a value");
        assert_eq!(r.steps(), steps + 1);
        assert_eq!(Some(taken.0.0), value);
        assert_eq!(left.b.parents[taken.0.index()], None);
        assert_eq!(r.declared(&left.b, &ours), Some(left.f));
        assert!(r.take_initialiser(&mut left.b, &mut ours).is_none());
        let theirs = declaration(&mut t, &mut right, false);
        assert_eq!(r.stmt_aux(&left.b, &ours), t.stmt_aux(&right.b, &theirs));
        assert_eq!(left.b.node(ours.0).flags(), right.b.node(theirs.0).flags());
    }

    /// `(p, q) => { x; ...; x; }` as the value of a declaration.
    fn literal(r: &mut Rows, u: &mut Unit, width: u32) -> (S, FuncId, [VarId; 2]) {
        let p = u.b.new_var_id(Name::new("p"), 20);
        let q = u.b.new_var_id(Name::new("q"), 21);
        let header = u.b.function_header(VarSpan { start: p.0, len: 2 }, Default::default(), LamLoc::NONE);
        let statements: Vec<_> = (0..width)
            .map(|_| {
                let x = r.var(&mut u.b, u.x);
                r.exp(&mut u.b, x)
            })
            .collect();
        let list = r.list(&mut u.b, width, statements.into_iter());
        let function = r.function(&mut u.b, header, list);
        (r.declare(&mut u.b, LetKind::Strict, u.f, Some(function)), header, [p, q])
    }

    /// The statements are those `Bir::detach` takes from the literal's
    /// block, in order, for one step each; the parameters are free to be
    /// declared, and the empty literal goes with its declaration.
    #[test]
    fn the_statements_of_a_function_are_taken() {
        let mut steps = Vec::new();
        for width in [1_000, 10_000] {
            let mut u = unit();
            let mut r = Rows::default();
            let (declaration, header, [p, q]) = literal(&mut r, &mut u, width);
            let before = rows(&u.b, &S(Rows::literal_block(&u.b, header)));
            let start = r.steps();
            let list = r.take_function(&mut u.b, header);
            steps.push(r.steps() - start);
            assert_eq!(u.b.lists.get(list), before);
            assert!(before.iter().all(|statement| u.b.parents[statement.index()].is_none()));
            for parameter in [p, q] {
                r.declare(&mut u.b, LetKind::Variable, parameter, None);
            }
            r.release_stmt(&mut u.b, declaration);
            assert!(u.b.func_owners.iter().all(Option::is_none));
        }
        assert_eq!(steps, [1_001, 10_001]);
    }

    /// `x + (p ? !q : x)`, with `true` for `p` and `y` for `q`, is `x + !y`:
    /// the branch that goes is released and the test is.
    #[test]
    fn a_conditional_on_a_replaced_parameter_is_its_branch() {
        let mut u = unit();
        let mut r = Rows::default();
        let [p, q, y] = [30, 31, 32].map(|stamp| u.b.new_var_id(Name::new("v"), stamp));
        let truth = r.boolean(&mut u.b, true);
        let substitution = Substitution::for_test(u.b.vars.len(), vec![(p, Argument::Constant(truth)), (q, Argument::Var(y, 0))]);
        let a = &mut u.b;
        let (left, test, q_read, no) = (r.var(a, u.x), r.var(a, p), r.var(a, q), r.var(a, u.x));
        let not = plain::node(a, View::JNot { value: q_read.0 }, 0);
        let right = plain::node(a, View::JCond { condition: test.0, then_: not, else_: no.0 }, 0);
        let sum = r.bin_plain(a, BinOp::Plus, left, E(right));
        let mut statement = r.exp(a, sum);
        r.substitute_parameters(a, &mut statement, &substitution);
        let View::SExp { value } = a.view(statement.0) else { panic!("an expression statement") };
        let View::JBin { right, .. } = a.view(value) else { panic!("the sum") };
        let View::JNot { value } = a.view(right) else { panic!("the negation") };
        assert_eq!(r.var_of(a, value), Some(y));
        let uses = &a.js_scope.as_ref().unwrap().uses;
        assert_eq!([p, q, y, u.x].map(|var| uses[var.index()].remaining), [0, 0, 1, 1]);
    }

    /// `f(p, ..., p)`: one step per argument replaced beside the constant
    /// ones, at 1,000 and at 10,000, and nothing in a function literal.
    #[test]
    fn a_replacement_costs_the_same_per_reference_at_any_width() {
        let steps = |width: u32| {
            let mut u = unit();
            let mut r = Rows::default();
            let p = u.b.new_var_id(Name::new("p"), 30);
            let header = u.b.function_header(VarSpan::default(), Default::default(), LamLoc::NONE);
            let inner = r.var(&mut u.b, p);
            let inner = r.exp(&mut u.b, inner);
            let list = r.list(&mut u.b, 1, std::iter::once(inner));
            let function = r.function(&mut u.b, header, list);
            let callee = r.var(&mut u.b, u.f);
            let info = u.b.js_info(JsPayload::Call(Default::default()));
            let mark = r.mark();
            r.push(function);
            for _ in 0..width {
                let p = r.var(&mut u.b, p);
                r.push(p);
            }
            let call = r.call(&mut u.b, callee, mark, info);
            let mut statement = r.exp(&mut u.b, call);
            let substitution = Substitution::for_test(u.b.vars.len(), vec![(p, Argument::Var(u.x, 0))]);
            let start = r.steps();
            r.substitute_parameters(&mut u.b, &mut statement, &substitution);
            // The reference in the literal is left to its body's walk.
            assert_eq!(u.b.js_scope.as_ref().unwrap().uses[p.index()].remaining, 1);
            assert_eq!(u.b.js_scope.as_ref().unwrap().uses[u.x.index()].remaining, width);
            r.steps() - start
        };
        let (one, ten) = (steps(1_000), steps(10_000));
        assert_eq!((ten - one) % 9_000, 0);
        assert!((ten - one) / 9_000 <= 3, "{one} {ten}");
    }

    /// The copy `Js::copy_leaf` and `Js::copy_cold` make of the operand.
    #[test]
    fn a_copy_of_an_operand_is_a_copy_of_the_leaf() {
        let mut u = unit();
        let mut r = Rows::default();
        let callee = r.var(&mut u.b, u.f);
        let info = u.b.js_info(JsPayload::Call(Default::default()));
        let mark = r.mark();
        let truth = r.boolean(&mut u.b, true);
        r.push(truth);
        let call = r.call(&mut u.b, callee, mark, info);
        let start = r.steps();
        let ours = r.copy_operand(&mut u.b, call.0, 1);
        assert_eq!(r.steps(), start + 1);
        let operand = r.operand(&u.b, call.0, 1);
        let theirs = r.copy_leaf(&mut u.b, operand);
        assert_ne!(ours.0, operand);
        assert!(plain::equal(&mut u.b, ours.0, theirs.0));
    }
}

/// The functions of THREE_TREES 11.4, "T4d: the record rest".
mod rest {
    use super::*;
    use crate::bir::{RestField, StrId, VarFlags, VarSpan};
    use crate::js_ir::BinOp;
    use crate::js_ir::arena::FieldPos;

    fn dot(r: &mut Rows, u: &mut Unit, label: StrId) -> E {
        let object = r.var(&mut u.b, u.x);
        r.dot(&mut u.b, object, label, FieldPos::NONE, false)
    }
    fn located(r: &mut Rows, u: &mut Unit, s: &mut S) {
        let loc = crate::lambda::LamLocTable::located(Default::default()).intern(crate::location::Location::new(Default::default(), 1, 8));
        r.locate_stmt(&mut u.b, s, loc);
    }

    /// `x.a = x.b + f(() => x.a)`: the target is replaced and its variable is
    /// assigned, `x.b` is asked for and stays, the tag beside it is not asked
    /// for, the literal is not entered.
    /// The new reference has the function of the old one.
    #[test]
    fn members_are_replaced_where_the_caller_says_so() {
        let mut u = unit();
        let mut r = Rows::default();
        let field = u.b.new_var_id(Name::new("a"), 30);
        let (a, b) = (u.b.intern_text("a"), u.b.intern_text("b"));
        let target = dot(&mut r, &mut u, a);
        let object = r.operand(&u.b, target.0, 0);
        u.b.set_site_row(object, 7);
        let kept = dot(&mut r, &mut u, b);
        let inner = dot(&mut r, &mut u, a);
        let inner = r.return_(&mut u.b, inner);
        let list = r.list(&mut u.b, 1, std::iter::once(inner));
        let header = u.b.function_header(VarSpan::default(), Default::default(), LamLoc::NONE);
        let function = r.function(&mut u.b, header, list);
        // The tag of a block is not asked for.
        let object = r.var(&mut u.b, u.x);
        let tag = r.dot(&mut u.b, object, a, FieldPos::NONE, true);
        let kept = r.bin_plain(&mut u.b, BinOp::Plus, kept, tag);
        let sum = r.bin_plain(&mut u.b, BinOp::Plus, kept, function);
        let write = r.bin_plain(&mut u.b, BinOp::Eq, target, sum);
        let mut statement = r.exp(&mut u.b, write);
        let mut asked = Vec::new();
        let start = r.steps();
        let read = r.replace_members(&mut u.b, &mut statement, |_, object, label| {
            asked.push((object, label));
            (label == a).then_some(field)
        });
        assert_eq!(asked, [(u.x, a), (u.x, b)]);
        // The assignment, its target, the two sums, `x.b`, the tag and its
        // object, and the literal; one
        // step more for the reference made.
        assert_eq!((read, r.steps() - start), (8, 9));
        let write = r.value_of(&u.b, &statement).expect("a value");
        let target = r.operand(&u.b, write, 0);
        assert_eq!((r.var_of(&u.b, target), u.b.site_row(target)), (Some(field), 7));
        assert!(u.b.vars.flags(field).contains(VarFlags::ASSIGNED));
        let uses = &u.b.js_scope.as_ref().unwrap().uses;
        assert_eq!([field, u.x].map(|var| uses[var.index()].remaining), [1, 3]);
    }

    /// `return x;` with a location: `let f = x;` without one and `return f;`
    /// with it.
    #[test]
    fn a_returned_value_is_declared() {
        let mut u = unit();
        let mut r = Rows::default();
        let value = r.var(&mut u.b, u.x);
        let id = value.0.0;
        let mut statement = r.return_(&mut u.b, value);
        located(&mut r, &mut u, &mut statement);
        let (declaration, returned) = r.declare_returned(&mut u.b, statement, LetKind::Strict, u.f);
        assert_eq!(read(&r, &u.b, &declaration), (declaration.0.0, Kind::Declare, Some(u.f), Some(id)));
        assert_eq!(r.var_of(&u.b, r.value_of(&u.b, &returned).unwrap()), Some(u.f));
        assert_eq!((r.stmt_kind(&u.b, &returned), r.stmt_located(&u.b, &declaration), r.stmt_located(&u.b, &returned)), (Kind::Return, false, true));
    }

    /// `let f = {...x} without a` as `let {a, ...f} = x`: a rest that binds
    /// both, with the location, the kind and the status of the declaration.
    #[test]
    fn a_declaration_of_a_rest_is_a_pattern() {
        let mut u = unit();
        let mut r = Rows::default();
        let field = u.b.new_var_id(Name::new("a"), 30);
        let name = u.b.intern_text("a");
        let info = u.b.rest_info([RestField { name, binding: Some(field) }]);
        let source = r.var(&mut u.b, u.x);
        let value = r.record_rest(&mut u.b, source, info);
        let mut statement = r.declare(&mut u.b, LetKind::Alias, u.f, Some(value));
        located(&mut r, &mut u, &mut statement);
        let (status, start) = (r.status(&u.b, &statement), r.steps());
        r.rest_pattern(&mut u.b, &mut statement);
        assert_eq!(r.steps(), start + 2);
        assert_eq!((r.stmt_kind(&u.b, &statement), r.rest_info(&u.b, &statement)), (Kind::Rest, info));
        assert_eq!((r.binder(&u.b, &statement), r.status(&u.b, &statement)), (Some(u.f), status));
        assert_eq!(u.b.node(statement.0).aux(), LetKind::Alias as u16 | u16::from(status) << 2 | 1 << 15);
        assert!(r.stmt_located(&u.b, &statement));
        assert_eq!([u.f, field].map(|var| u.b.vars.binder(var)), [Some(statement.0); 2]);
        // It is found among the declarations of its list.
        let list = r.list(&mut u.b, 1, std::iter::once(statement));
        let mut found = Vec::new();
        r.declarations(&u.b, list, |r, a, s| found.push(r.declared(a, s)));
        assert_eq!(found, [Some(u.f)]);
    }
}

/// The functions of THREE_TREES 11.4, "T4e: block projections and dead
/// declarations".
mod project {
    use super::*;
    use crate::bir::VarFlags;
    use crate::bir::lower::js::{Read, Replacement};
    use crate::js_ir::BinOp;
    use crate::js_ir::arena::FieldPos;
    use crate::js_ir::op::UsedStats;
    use crate::lambda::TagInfo;

    /// `let x = [f, 1];` with a location on the literal, on `f` and on the
    /// statement.
    fn declared(r: &mut Rows, u: &mut Unit) -> S {
        let loc = crate::lambda::LamLocTable::located(Default::default()).intern(crate::location::Location::new(Default::default(), 1, 8));
        let mark = r.mark();
        let mut element = r.var(&mut u.b, u.f);
        r.locate(&mut u.b, &mut element, loc);
        r.push(element);
        let one = r.int_literal(&mut u.b, 1);
        r.push(one);
        let info = u.b.block_info(&TagInfo::Tuple);
        let mut literal = r.block(&mut u.b, mark, info, 0);
        r.locate(&mut u.b, &mut literal, loc);
        let mut statement = r.declare(&mut u.b, LetKind::Strict, u.x, Some(literal));
        r.locate_stmt(&mut u.b, &mut statement, loc);
        statement
    }
    /// The id of a reference to `x`, and the read around it.
    fn read_x(r: &mut Rows, u: &mut Unit, make: impl FnOnce(&mut Rows, &mut Bir, E) -> E) -> (u32, E) {
        let object = r.var(&mut u.b, u.x);
        let id = object.0.0;
        (id, make(r, &mut u.b, object))
    }

    /// `x[0] = x[1]`: the first is the target, the second is read; so is the
    /// object of `x[1][0] = 1`.
    #[test]
    fn a_target_is_known_by_its_object() {
        let mut u = unit();
        let mut r = Rows::default();
        let item = |index: i32| move |r: &mut Rows, a: &mut Bir, x: E| {
            let index = r.int_literal(a, index);
            r.index(a, x, index)
        };
        let (target, left) = read_x(&mut r, &mut u, item(0));
        let (value, right) = read_x(&mut r, &mut u, item(1));
        let _write = r.bin_plain(&mut u.b, BinOp::Eq, left, right);
        let (object, inner) = read_x(&mut r, &mut u, item(1));
        let zero = r.int_literal(&mut u.b, 0);
        let outer = r.index(&mut u.b, inner, zero);
        let one = r.int_literal(&mut u.b, 1);
        let _write = r.bin_plain(&mut u.b, BinOp::Eq, outer, one);
        assert_eq!([target, value, object].map(|reference| r.read_is_target(&u.b, reference)), [true, false, false]);
    }

    /// `x[1]` and `x.a` are reads of `x`; `x[f]`, `y[x]`, the tag of a block
    /// and `x` alone are none.
    #[test]
    fn a_read_is_known_by_its_object() {
        let mut u = unit();
        let mut r = Rows::default();
        let name = u.b.intern_text("a");
        let f = u.f;
        let (item, _read) = read_x(&mut r, &mut u, |r, a, x| {
            let one = r.int_literal(a, 1);
            r.index(a, x, one)
        });
        assert_eq!(r.read_of(&u.b, item), Some(Read::Index(1)));
        let (field, _read) = read_x(&mut r, &mut u, |r, a, x| r.dot(a, x, name, FieldPos::new(Some(3)), false));
        assert_eq!(r.read_of(&u.b, field), Some(Read::Field(name, FieldPos::new(Some(3)))));
        let (other, _read) = read_x(&mut r, &mut u, |r, a, x| {
            let index = r.var(a, f);
            r.index(a, x, index)
        });
        let (index, _read) = read_x(&mut r, &mut u, |r, a, x| {
            let object = r.var(a, f);
            r.index(a, object, x)
        });
        let (tag, _read) = read_x(&mut r, &mut u, |r, a, x| r.dot(a, x, name, FieldPos::NONE, true));
        let (alone, _read) = read_x(&mut r, &mut u, |_, _, x| x);
        for reference in [other, index, tag, alone] {
            assert_eq!(r.read_of(&u.b, reference), None);
        }
    }

    /// `x[0] + (x[1] + x.a + x[0])` with a captured `x`: a copy of an element
    /// keeps its location, a reference has none, stands in the function of
    /// the read and is captured.
    #[test]
    fn a_read_becomes_what_the_caller_says() {
        let mut u = unit();
        let mut r = Rows::default();
        let own = u.b.new_var_id(Name::new("x_0"), 30);
        let (f, x) = (u.f, u.x);
        let _statement = declared(&mut r, &mut u);
        u.b.vars.flags[x.index()].0 |= VarFlags::CAPTURED;
        let item = |index: i32| move |r: &mut Rows, a: &mut Bir, x: E| {
            let index = r.int_literal(a, index);
            r.index(a, x, index)
        };
        let (target, first) = read_x(&mut r, &mut u, item(0));
        let (constant, second) = read_x(&mut r, &mut u, item(1));
        let name = u.b.intern_text("a");
        let (absent, third) = read_x(&mut r, &mut u, |r, a, x| r.dot(a, x, name, FieldPos::NONE, false));
        let (declared, fourth) = read_x(&mut r, &mut u, item(0));
        for reference in [target, declared] {
            u.b.set_site_row(NodeId(reference), 7);
        }
        let sum = r.bin_plain(&mut u.b, BinOp::Plus, second, third);
        let sum = r.bin_plain(&mut u.b, BinOp::Plus, sum, fourth);
        let write = r.bin_plain(&mut u.b, BinOp::Plus, first, sum);
        let statement = r.exp(&mut u.b, write);
        for (reference, with) in [(target, Replacement::Element(0)), (constant, Replacement::Element(1)), (absent, Replacement::Undefined), (declared, Replacement::Var(own))] {
            let start = r.steps();
            r.replace_read(&mut u.b, reference, with);
            assert!(r.steps() - start <= 3);
        }
        let write = r.value_of(&u.b, &statement).unwrap();
        let (target, sum) = (r.operand(&u.b, write, 0), r.operand(&u.b, write, 1));
        let (left, last) = (r.operand(&u.b, sum, 0), r.operand(&u.b, sum, 1));
        assert_eq!((r.var_of(&u.b, target), r.located(&u.b, target), u.b.site_row(target)), (Some(f), true, 7));
        assert_eq!((r.var_of(&u.b, last), r.located(&u.b, last), u.b.site_row(last)), (Some(own), false, 7));
        assert_eq!(r.int(&u.b, r.operand(&u.b, left, 0)), Some(1));
        assert_eq!(r.kind(&u.b, r.operand(&u.b, left, 1)), Kind::Undefined);
        let flags = |var| [VarFlags::CAPTURED, VarFlags::ASSIGNED].map(|flag| u.b.vars.flags(var).contains(flag));
        assert_eq!((flags(f), flags(own)), ([true, false], [true, false]));
        let uses = &u.b.js_scope.as_ref().unwrap().uses;
        assert_eq!([x, f, own].map(|var| uses[var.index()].remaining), [0, 2, 1]);
    }

    /// The literal of `let x = [f, 1]` is found by `x`, and that of no other
    /// variable; `f` is taken out for `x_0`. The literal, its position in the
    /// statement and the locations stay.
    #[test]
    fn elements_are_taken_out_of_a_declared_block() {
        let mut u = unit();
        let mut r = Rows::default();
        let own = u.b.new_var_id(Name::new("x_0"), 30);
        let (f, x) = (u.f, u.x);
        assert_eq!(r.declared_block(&u.b, x, |_, _, _| ()), None);
        let mut statement = declared(&mut r, &mut u);
        assert_eq!(r.declared_block(&u.b, x, |r, a, block| r.arity(a, block)), Some(2));
        assert_eq!(r.declared_block(&u.b, f, |_, _, _| ()), None);
        let (id, mut out, start) = (r.stmt_id(&u.b, &statement), Vec::new(), r.steps());
        r.name_elements(&mut u.b, &mut statement, |index| (index == 0).then_some(own), &mut out);
        assert_eq!((r.steps() - start, r.stmt_id(&u.b, &statement)), (2, id));
        let [(named, element)] = out.as_slice() else { panic!("one element") };
        assert_eq!((*named, r.var_of(&u.b, Rows::of(element)), r.located(&u.b, Rows::of(element))), (own, Some(f), true));
        let block = r.value_of(&u.b, &statement).unwrap();
        assert_eq!((r.kind(&u.b, block), r.aux(&u.b, block), r.arity(&u.b, block)), (Kind::BlockLit, 0, 2));
        assert_eq!((r.var_of(&u.b, r.operand(&u.b, block, 0)), r.int(&u.b, r.operand(&u.b, block, 1))), (Some(own), Some(1)));
        assert!(r.located(&u.b, block) && r.stmt_located(&u.b, &statement));
        assert_eq!(u.b.vars.binder(x), Some(statement.0));
    }

    /// `let f = undefined;` keeps its value, where `declare` writes `let f;`.
    #[test]
    fn a_replaced_value_is_declared_as_it_is() {
        let mut u = unit();
        let mut r = Rows::default();
        for replaced in [false, true] {
            let value = r.undefined(&mut u.b, false);
            let statement = if replaced { r.declare_replaced(&mut u.b, LetKind::Strict, u.f, value) } else { r.declare(&mut u.b, LetKind::Strict, u.f, Some(value)) };
            assert_eq!((r.value_of(&u.b, &statement).is_some(), r.binder(&u.b, &statement)), (replaced, Some(u.f)));
            r.release_stmt(&mut u.b, statement);
        }
    }

    /// A status replaces the last one and leaves the `LetKind`, also that of a
    /// rest with its descriptor bit.
    #[test]
    fn a_status_is_written_over_the_last_one() {
        let mut u = unit();
        let mut r = Rows::default();
        let info = u.b.rest_info([]);
        let source = r.var(&mut u.b, u.x);
        let value = r.record_rest(&mut u.b, source, info);
        let mut statement = r.declare(&mut u.b, LetKind::Alias, u.f, Some(value));
        for rest in [false, true] {
            if rest {
                r.rest_pattern(&mut u.b, &mut statement);
            }
            for status in [UsedStats::Exported, UsedStats::DeadNonPure, UsedStats::Used, UsedStats::DeadPure] {
                r.set_status(&mut u.b, &mut statement, status);
                assert_eq!(r.status(&u.b, &statement), status as u8);
                assert_eq!(u.b.node(statement.0).aux(), LetKind::Alias as u16 | (status as u16) << 2 | u16::from(rest) << 15);
            }
        }
    }

    /// A reference that goes with a spliced call is counted no more when it
    /// is marked, and not again when it is released.
    #[test]
    fn a_reference_that_is_gone_is_counted_once() {
        use crate::bir::lower::names::ScopeRow;
        let mut u = unit();
        let mut r = Rows::default();
        let (one, two) = (r.var(&mut u.b, u.x), r.var(&mut u.b, u.x));
        let uses = |u: &Unit| u.b.js_scope.as_ref().unwrap().uses[u.x.index()].remaining;
        u.b.set_site_row(one.0, ScopeRow::GONE);
        u.b.set_site_row(one.0, ScopeRow::GONE);
        assert_eq!(uses(&u), 1);
        r.release(&mut u.b, one);
        assert_eq!(uses(&u), 1);
        r.release(&mut u.b, two);
        assert_eq!(uses(&u), 0);
    }
}
