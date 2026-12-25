//! What a node knows beside its row, and that each function that builds,
//! moves or drops one leaves it right.
use super::Place;
use crate::emit::builder::{Builder, J, List, Reference, S, var};
use crate::emit::builder::tests::{replay::up_to, statements::substitute};
use crate::emit::builder_copy::{Fresh, Named, Released};
use crate::emit::builder_jsx::Element;
use crate::emit::builder_program::Imported;
use crate::js_ir::op::{BinOp, Kind as Module};
use oxc_allocator::Allocator;

/// `Fresh` that keeps what it is told; a site is the number of the reference.
#[derive(Default)]
struct Told {
    sites: Vec<(Named, u32)>,
    wrapped: u32,
    counters: Vec<u32>,
}
impl Fresh for Told {
    fn enter(&mut self, _: u32) {}
    fn leave(&mut self) {}
    fn variable(&mut self, source: u32) -> u32 {
        source + 50
    }
    fn label(&mut self, source: u32) -> u32 {
        source
    }
    fn this(&self, _: u32) -> Option<u32> {
        None
    }
    fn function(&mut self, _: u32, _: Option<u32>) -> u32 {
        unreachable!("no function here")
    }
    fn site(&mut self, named: Named, id: u32) -> u32 {
        self.sites.push((named, id));
        99 + self.sites.len() as u32
    }
    fn wrapped(&mut self) {
        self.wrapped += 1;
    }
    fn counter(&mut self, variable: u32) {
        self.counters.push(variable);
    }
}

fn id(value: &J<'_>) -> u32 {
    value.expr.node_id().index() as u32
}
/// The ids of the references to `variable` in `value`.
fn references<'a>(b: &mut Builder<'a>, value: &J<'a>, variable: u32) -> Vec<u32> {
    let mut found = Vec::new();
    b.references(value, |_, reference| match reference {
        Reference::Var { variable: of, id } if of == variable => found.push(id),
        _ => {}
    });
    found
}
/// `v1.f` with the site 11 and the name 7: the ids of the reference and the
/// read, and the read.
fn read<'a>(b: &mut Builder<'a>) -> (u32, u32, J<'a>) {
    let object = b.reference_at(1, 0, 11);
    let object_id = id(&object);
    let read = b.dot_of(object, "f", 7, Some(2), false);
    (object_id, id(&read), read)
}

#[test]
fn a_constructor_writes_the_fact_and_the_place() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let (object, dot, value) = read(&mut b);
    assert_eq!((b.entry(object).1, b.above(object)), (11, Some((Place::Object, dot))));
    assert_eq!((b.entry(dot).1, b.above(dot)), (7, None));
    let key = b.int(-3);
    let item = b.index(value, key);
    assert_eq!((b.entry(id(&item)).0.aux, b.entry(id(&item)).1 as i32), (1, -3));
    assert_eq!(b.above(dot), Some((Place::Object, id(&item))));
    let (item_id, right) = (id(&item), b.int(1));
    let assigned = b.bin(BinOp::Eq, item, right);
    assert_eq!(b.above(item_id), Some((Place::Target, id(&assigned))));
    // A key that is no literal, an identifier that is written: neither knows.
    let (x, y) = (b.reference(1, 0), b.reference(2, 0));
    let key = id(&y);
    let item = b.index(x, y);
    assert_eq!((b.entry(id(&item)).0.aux, b.above(key)), (0, None));
    let (x, one) = (b.reference(1, var::ASSIGNED), b.int(1));
    let target = id(&x);
    b.bin(BinOp::Eq, x, one);
    assert_eq!(b.above(target), None);
}

#[test]
fn an_operand_taken_out_stands_in_nothing() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let (object, dot, value) = read(&mut b);
    let one = b.int(1);
    let assigned = b.bin(BinOp::Eq, value, one);
    b.unpack_rev(assigned);
    assert_eq!(b.above(dot), None);
    // Its own object still stands in it.
    assert_eq!(b.above(object), Some((Place::Object, dot)));
    let mut value = b.pop();
    b.pop();
    b.take_operands(&mut value);
    assert_eq!(b.above(object), None);
    let (x, key) = (b.pop(), b.reference(2, 0));
    let item = b.index(x, key);
    b.unpack_rev(item);
    assert_eq!(b.above(object), None);
}

/// A rule that moves a member read moves its object with it, and the read
/// stands in nothing that it did not before.
#[test]
fn a_rule_that_moves_a_read_keeps_where_its_object_stands() {
    use crate::emit::rules_e::tests::Pool;
    type Rule = for<'a> fn(&mut Builder<'a>, J<'a>, &mut Pool) -> J<'a>;
    let rules: [(&str, Rule); 7] = [
        ("under a `!`", |b, read, _| {
            let not = b.not(read);
            b.not_rule(not)
        }),
        ("under a `!` in a junction that is turned", |b, read, _| {
            let (not, other) = (b.not(read), b.boolean(true));
            let both = b.bin(BinOp::And, not, other);
            b.not_rule(both)
        }),
        ("a branch, after the test lost its `!`", |b, read, pool| {
            let (x, other) = (b.reference(3, 0), b.reference(4, 0));
            let test = b.not(x);
            b.cond_rule(test, read, other, pool)
        }),
        ("a branch of the conditional in a branch", |b, read, pool| {
            let [t, u, other, same] = [3, 4, 5, 5].map(|variable| b.reference(variable, 0));
            let inner = b.cond(u, read, other);
            b.cond_rule(t, inner, same, pool)
        }),
        ("the last part of a sequence", |b, read, pool| {
            let (zero, x) = (b.int(0), b.reference(3, 0));
            let pair = b.seq(zero, read);
            b.seq_rule(x, pair, pool)
        }),
        ("beside a name the junction has twice", |b, read, pool| {
            let [x, y] = [3, 3].map(|variable| b.reference(variable, 0));
            let right = b.bin(BinOp::And, read, y);
            b.and_rule(x, right, pool)
        }),
        ("beside a literal that decides", |b, read, pool| {
            let yes = b.boolean(true);
            b.and_rule(yes, read, pool)
        }),
    ];
    for (name, rule) in rules {
        let allocator = Allocator::default();
        let (mut b, mut pool) = (Builder::new(&allocator), Pool::default());
        let (object, dot, value) = read(&mut b);
        let value = rule(&mut b, value, &mut pool);
        assert_eq!(references(&mut b, &value, 1), [object], "{name}");
        assert_eq!((b.above(object), b.above(dot)), (Some((Place::Object, dot)), None), "{name}");
        // The seal asks the same of the whole tree.
        let mark = b.stage_mark();
        let statement = b.exp(value);
        b.stage(statement);
        let list = b.list(mark);
        b.assert_placed(list);
    }
}

#[test]
fn a_substitution_puts_the_new_node_where_the_reference_stood() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    // `v1.f` with `v1` for `v2[v3]`; then `v2[v3]` with `v3` for `4`.
    let (_, dot, value) = read(&mut b);
    let mut statement = b.exp(value);
    let mut item = 0;
    substitute(&mut b, &mut statement, 1, 1, |b| {
        let (x, key) = (b.reference(2, 0), b.reference(3, 0));
        let made = b.index(x, key);
        item = id(&made);
        made
    });
    assert_eq!(b.above(item), Some((Place::Object, dot)));
    assert_eq!(b.entry(item).0.aux, 0);
    substitute(&mut b, &mut statement, 3, 1, |b| b.int(4));
    assert_eq!((b.entry(item).0.aux, b.entry(item).1), (1, 4));
    // An integer as the object is no key.
    substitute(&mut b, &mut statement, 2, 1, |b| b.int(5));
    assert_eq!(b.entry(item).1, 4);
}

fn copied<'a>(b: &mut Builder<'a>, statement: S<'a>, told: &mut Told) -> S<'a> {
    let mark = b.stage_mark();
    b.stage(statement);
    let list = b.list(mark);
    let copy = b.copy_list(list, told);
    b.assert_placed(copy);
    b.take(copy, 0)
}

#[test]
fn a_copy_has_sites_and_places_of_its_own_and_keeps_names_and_keys() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let (_, _, value) = read(&mut b);
    let key = b.int(3);
    let target = b.index(value, key);
    let import = Imported { import: 5, member: 9 };
    let imported = b.qualified(4, &Module::Ml, Some("make"), import, 12);
    let some = b.optional(imported, Some(30));
    let assigned = b.bin(BinOp::Eq, target, some);
    let mut told = Told::default();
    let copy = b.copy(&assigned.expr, &mut told);
    let [object] = references(&mut b, &copy, 1)[..] else { panic!("one reference") };
    assert_eq!(told.wrapped, 1);
    let site = |named, id| 100 + told.sites.iter().position(|site| *site == (named, id)).expect("a site") as u32;
    assert_eq!(b.entry(object).1, site(Named::Var(1), object));
    let imported = told.sites.iter().find(|site| site.0 == Named::Import(5)).expect("the import").1;
    assert_eq!(b.entry(imported).1, site(Named::Import(5), imported));
    // The read, the item, the assignment.
    let Some((Place::Object, dot)) = b.above(object) else { panic!("an object") };
    let Some((Place::Object, item)) = b.above(dot) else { panic!("an object") };
    assert_eq!(b.above(item), Some((Place::Target, id(&copy))));
    assert_eq!((b.entry(dot).1, b.entry(item).0.aux, b.entry(item).1), (7, 1, 3));
    // The chain alone, with the site it is given.
    let (_, _, chain) = read(&mut b);
    let mut made = Vec::new();
    b.copy_members(&chain.expr, 42, |id| made.push(id));
    assert_eq!((b.entry(made[0]).1, b.above(made[0]), b.entry(made[1]).1), (42, Some((Place::Object, made[1])), 7));
}

#[test]
fn a_release_tells_a_reference_by_its_site_and_what_else_is_counted() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let first = b.int(0);
    let (_, _, end) = read(&mut b);
    let import = Imported { import: 5, member: 0 };
    let module = b.qualified(4, &Module::Ml, None, import, 12);
    let some = b.optional(module, Some(30));
    let value = b.reference_at(2, 0, 13);
    let same = b.optional(value, None);
    let (written, both) = (b.reference_at(3, var::ASSIGNED, 14), b.seq(some, same));
    let assigned = b.bin(BinOp::Eq, written, both);
    let body = {
        let mark = b.stage_mark();
        let statement = b.exp(assigned);
        b.stage(statement);
        b.list(mark)
    };
    let counted = b.for_range(None, 6, Some(first), up_to(end), body);
    let mut told = Told::default();
    let counted = copied(&mut b, counted, &mut told);
    assert_eq!((told.wrapped, &told.counters[..]), (1, &[56][..]));
    let mut given = Vec::new();
    b.release_statement(counted, |released| given.push(released));
    given.sort_unstable();
    let mut wanted: Vec<_> = (100..)
        .zip(&told.sites)
        .map(|(site, (named, _))| match *named {
            Named::Var(variable) => Released::Var { variable, site },
            Named::Import(import) => Released::Import { import, site },
        })
        .collect();
    assert_eq!(wanted.len(), 4);
    wanted.extend([Released::Wrapped, Released::Binder(56), Released::Counter(56)]);
    wanted.sort_unstable();
    assert_eq!(given, wanted);
}

/// A range loop without a first value counts in a variable declared before it:
/// a copy keeps that variable and a release tells no binder, also when the loop
/// declares its bound.
#[test]
fn a_range_loop_without_a_first_value_binds_nothing() {
    for computed in [false, true] {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let end = b.reference_at(2, 0, 13);
        let end = if computed { b.length(end) } else { end };
        let counted = b.for_range(None, 6, None, up_to(end), List::EMPTY);
        let mut told = Told::default();
        let copy = copied(&mut b, counted, &mut told);
        assert_eq!(b.binder(&copy), Some(6), "{computed}");
        assert_eq!(told.counters, [6], "{computed}");
        let mut given = Vec::new();
        b.release_statement(copy, |released| given.push(released));
        given.sort_unstable();
        assert_eq!(given, [Released::Var { variable: 2, site: 100 }, Released::Counter(6)], "{computed}");
    }
}

/// `<v1[v2.f].make />`: the head knows the element, and so does each reference
/// in a key when the unit preserves JSX.
#[test]
fn the_head_of_an_element_and_the_keys_of_its_tag_know_it() {
    for preserve in [false, true] {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        b.preserve = preserve;
        let (callee, mark) = (b.reference(9, 0), b.mark());
        let (items, inner) = (b.reference(1, 0), b.reference(2, 0));
        let (callee_id, items_id, inner_id) = (id(&callee), id(&items), id(&inner));
        let key = b.dot(inner, "f", None, false);
        let key_id = id(&key);
        let item = b.index(items, key);
        let item_id = id(&item);
        let tag = b.dot(item, "make", None, false);
        let tag_id = id(&tag);
        b.push(tag);
        let shape = Element { spread: false, children: None, multi: false, key: false, fragment: false };
        let element = b.jsx(callee, mark, shape, std::iter::empty(), |_| "", 0);
        let check = |b: &Builder<'_>, [callee, items, inner, key, item, tag, element]: [u32; 7]| {
            assert_eq!(b.above(callee), Some((Place::Callee, element)));
            assert_eq!(b.above(tag), Some((Place::Tag, element)));
            assert_eq!(b.above(item), Some((Place::Object, tag)));
            assert_eq!(b.above(items), Some((Place::Object, item)));
            assert_eq!(b.above(inner), Some((Place::Object, key)));
            assert_eq!(b.above(key), preserve.then_some((Place::InTag, element)));
        };
        check(&b, [callee_id, items_id, inner_id, key_id, item_id, tag_id, id(&element)]);
        let copy = b.copy(&element.expr, &mut Told::default());
        let [callee, items, inner] = [9, 1, 2].map(|variable| references(&mut b, &copy, variable)[0]);
        let up = |id| b.above(id).expect("a place").1;
        check(&b, [callee, items, inner, up(inner), up(items), up(up(items)), id(&copy)]);
    }
}

/// The marks of the keys cost their nodes and their members, once.
#[test]
fn the_keys_of_a_tag_are_read_once() {
    for n in [1_000, 10_000] {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        b.preserve = true;
        let (callee, mark, mut tag) = (b.reference(9, 0), b.mark(), b.reference(1, 0));
        for _ in 0..n {
            let inner = b.reference(2, 0);
            let key = b.dot(inner, "f", None, false);
            tag = b.index(tag, key);
        }
        b.push(tag);
        let shape = Element { spread: false, children: None, multi: false, key: false, fragment: false };
        let before = b.steps;
        b.jsx(callee, mark, shape, std::iter::empty(), |_| "", 0);
        // Two nodes a key, one member above its reference; the tag, the element.
        assert_eq!(b.steps - before, 3 * n + 2);
    }
}

/// `<v1[() => v2.f].make />`: what a function literal in a key reads is below
/// the tag too, and so in a copy, whose bodies wait behind those of its source.
#[test]
fn a_function_in_the_key_of_a_tag_is_read_for_its_references() {
    use crate::emit::builder_copy::Node;
    struct Headers(Told);
    impl Fresh for Headers {
        fn enter(&mut self, _: u32) {}
        fn leave(&mut self) {}
        fn variable(&mut self, source: u32) -> u32 {
            self.0.variable(source)
        }
        fn label(&mut self, source: u32) -> u32 {
            source
        }
        fn this(&self, _: u32) -> Option<u32> {
            None
        }
        fn function(&mut self, source: u32, _: Option<u32>) -> u32 {
            source + 1
        }
        fn site(&mut self, named: Named, id: u32) -> u32 {
            self.0.site(named, id)
        }
        fn wrapped(&mut self) {}
        fn counter(&mut self, _: u32) {}
    }
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    b.preserve = true;
    let inner = b.reference(2, 0);
    let member = b.dot(inner, "f", None, false);
    let (statement, mark) = (b.return_(member), b.stage_mark());
    b.stage(statement);
    let body = b.list(mark);
    let key = b.function(0, std::iter::empty(), 0, None, body);
    let (callee, mark, items) = (b.reference(9, 0), b.mark(), b.reference(1, 0));
    let item = b.index(items, key);
    let tag = b.dot(item, "make", None, false);
    b.push(tag);
    let shape = Element { spread: false, children: None, multi: false, key: false, fragment: false };
    let element = b.jsx(callee, mark, shape, std::iter::empty(), |_| "", 0);
    let copy = b.copy(&element.expr, &mut Headers(Told::default()));
    for (header, element) in [(0, &element), (1, &copy)] {
        let Some(Node::Statement(statement)) = b.body_in_flight(header).next() else { panic!("the statement") };
        let oxc_ast::ast::Statement::ReturnStatement(node) = statement else { panic!("a return") };
        let member = node.argument.as_ref().expect("a value").node_id().index() as u32;
        assert_eq!(b.above(member), Some((Place::InTag, id(element))), "header {header}");
    }
}
