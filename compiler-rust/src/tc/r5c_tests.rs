//! Tests of the bridge from a checked unit to today's lowering (R5c,
//! CHECKER_REWRITE.md 10.24).

use super::bridge::members::{Descriptions, external};
use super::bridge::to_old::own_signature;
use super::bridge::types::{Types, next_stamp};
use super::decl::{self, MEMBER_ARGS_SHIFT, MEMBER_MUTABLE, MEMBER_OPTIONAL, NOT_LOCAL, RECORD};
use super::decl_oracle::{
    Library, NewSide, parsed, todays_answer_opened, unit_of, without_positions,
};
use super::foreign::ForeignType;
use super::graph::{ARROW, CONSTR, NONE, Ty, VAR};
use super::pattern;
use super::publication::publish_unit;
use super::scope::Binder;
use super::unit::{self, Item, Opens, Unit, Worker};
use super::walk_oracle::{self, Around, values_of};
use super::{Stop, member_oracle, steps};
use crate::cmi::persistent_env::{ModuleRegistry, PersistentEnv};
use crate::context::IdGenerator;
use crate::ident::Ident;
use crate::types::asttypes::MutableFlag;
use crate::types::context::TypeContext;
use crate::types::decl::{ConstructorKind, Signature, SignatureItem, ValueDescription, ValueKind};
use crate::types::decl_loc::DeclLoc;
use crate::types::env::{Env, initial_env};
use crate::types::path::{Path, PathView};
use crate::types::type_expr::{TypeDesc, TypeExprRef};
use crate::types::typecore::TypeCheckContext;
use std::collections::BTreeMap;
use std::sync::Arc;

fn context() -> TypeContext {
    TypeContext::new(Arc::new(IdGenerator::new()))
}

/// Walk `text` and hand its worker, still holding the unit, to `read`.
fn walked<T>(
    side: &mut NewSide,
    opens: &[String],
    text: &str,
    read: impl FnOnce(&mut NewSide) -> T,
) -> Result<T, Stop> {
    held(side, opens, text, |side, _| read(side))
}

/// [`walked`] for one that reads the unit too.
fn held<T>(
    side: &mut NewSide,
    opens: &[String],
    text: &str,
    read: impl FnOnce(&mut NewSide, &Unit<'_>) -> T,
) -> Result<T, Stop> {
    let (arena, structure) = parsed(text);
    let unit = Unit {
        opens: Opens {
            nopervasives: true,
            modules: opens,
        },
        ..unit_of(&arena, &structure)
    };
    let result = side.worker.walk(&unit, &mut side.units);
    let result = result.map(|()| read(side, &unit));
    side.worker.reset();
    result
}

/// A type of another unit has a path when modules alone are around its declaration; one of
/// a module type has none.
#[test]
fn a_type_declared_in_a_module_type_has_no_path() {
    let library = Library::new(&[(
        "Dep",
        "module type S = {type t = A\nmodule I: {type t = B}}\nmodule M = {module N = {type t = C}}\nmodule K = M.N",
    )]);
    let mut side = library.worker();
    for text in ["let a = Dep.M.N.C", "let a = Dep.K.C"] {
        let done = walked(&mut side, &[], text, |side| {
            let Worker {
                publisher,
                scopes,
                st,
                ..
            } = &mut side.worker;
            assert!(publisher.names_all(scopes, &st.foreign), "{text}");
            let row = *st.foreign.rows.last().expect("a type of Dep");
            let segment = scopes.units[row.unit as usize].segment.clone();
            let named = (0..segment.type_declarations.len() as u32).map(|declaration| {
                *st.foreign.rows.last_mut().expect("the same") = ForeignType {
                    declaration,
                    instance: NONE,
                    ..row
                };
                publisher.names_all(scopes, &st.foreign)
            });
            let named: Vec<bool> = named.collect();
            *st.foreign.rows.last_mut().expect("the same") = row;
            named
        });
        let named = done.expect(text);
        let count = |answer| named.iter().filter(|&&named| named == answer).count();
        assert_eq!([count(true), count(false)], [1, 2], "{text}");
    }
}

/// The modules around the types are walked once, not once a type, through an alias too.
#[test]
fn whether_types_have_a_path_is_linear() {
    let thread = std::thread::Builder::new().stack_size(1 << 30);
    thread.spawn(have_a_path).unwrap().join().unwrap();
}

fn have_a_path() {
    const DEPTH: usize = 50;
    for alias in [false, true] {
        for n in [1_000u64, 10_000] {
            let mut dep: String = (0..DEPTH)
                .map(|at| format!("module M{at} = {{\n"))
                .collect();
            dep.extend((0..n).map(|at| format!("type t{at}\n")));
            dep.push_str(&"}\n".repeat(DEPTH));
            dep.push_str("module K = M0\n");
            let library = Library::new(&[("Dep", &dep)]);
            let mut side = library.worker();
            let first = if alias { "K" } else { "M0" };
            let inner: String = (1..DEPTH).map(|at| format!(".M{at}")).collect();
            let mut text = format!("open Dep.{first}{inner}\n");
            text.extend((0..n).map(|at| format!("type u{at} = t{at}\n")));
            let asked = walked(&mut side, &[], &text, |side| {
                let worker = &mut side.worker;
                // One through an alias has a row for its declaration as well.
                let rows = worker.st.foreign.rows.len() as u64;
                assert!((n..=2 * n).contains(&rows), "{rows}");
                let steps = [(); 2].map(|()| {
                    steps::scope(|| {
                        let publisher = &mut worker.publisher;
                        assert!(publisher.names_all(&worker.scopes, &worker.st.foreign));
                    })
                });
                (rows, steps)
            });
            let (rows, [first, again]) = asked.expect("checked");
            println!("alias {alias}, {n}, {rows} rows: {first} {again}");
            let depth = DEPTH as u64;
            // `Places::new`, once a worker and unit: the types, the modules and the alias.
            let items = n + depth + 1;
            assert!(
                first <= items + rows + 4 * depth && again <= rows + 2 * depth,
                "{first} {again}"
            );
        }
    }
}

/// The exported values of the unit held, in order: binder and type.
fn exported(side: &NewSide) -> Vec<(Binder, Ty)> {
    let worker = &side.worker;
    (0..worker.w.exports.len())
        .filter_map(|at| unit::exported(&worker.scopes, worker.w.exports[at]))
        .map(|binder| {
            let scheme = worker.scopes.binders.payload[binder.0 as usize];
            (binder, worker.w.schemes[scheme as usize].ty)
        })
        .collect()
}

/// The exported values as today's printer writes their converted types, a line
/// each and sorted.
fn converted(side: &mut NewSide) -> String {
    let values = exported(side);
    let ctx = context();
    let next = next_stamp(&side.worker);
    let mut types = Types::new(&mut side.worker, &ctx);
    let mut last = 0;
    let signature: Vec<_> = values
        .into_iter()
        .map(|(binder, ty)| {
            let ident = types.ident(binder);
            assert!(ident.stamp() > last && ident.stamp() < next);
            last = ident.stamp();
            let value = ValueDescription {
                val_type: types.convert(ty),
                val_kind: ValueKind::ValReg,
                val_loc: DeclLoc::none(),
                val_attributes: Default::default(),
                val_path: None,
            };
            SignatureItem::SigValue(ident, value)
        })
        .collect();
    values_of(&crate::types::canonical_sig::canonical_signature(
        &ctx, "Case", &signature, None, None,
    ))
}

/// What [`same_nodes`] met.
#[derive(Default)]
struct Met {
    /// Pairs of two nodes that are constructors of one type without parameters:
    /// equal text, and not one node.
    twins: usize,
    /// Edges back to a node on the way from the root.
    cycles: usize,
}

/// The nodes reached from `roots` in the worker and in `ctx`, walked side by side:
/// each node of one graph is met with one node of the other and with no second.
fn same_nodes(side: &mut NewSide, ctx: &TypeContext, roots: &[(Ty, TypeExprRef)]) -> Met {
    let g = &mut side.worker.c.g;
    let mut made: BTreeMap<u32, TypeExprRef> = BTreeMap::new();
    let mut from: BTreeMap<u32, u32> = BTreeMap::new();
    let mut constant: BTreeMap<u32, usize> = BTreeMap::new();
    let mut met = Met::default();
    // A node to enter, or one whose children are done.
    let mut way: Vec<u32> = Vec::new();
    let mut work: Vec<Option<(Ty, TypeExprRef)>> = roots.iter().copied().map(Some).collect();
    while let Some(next) = work.pop() {
        let Some((ty, new)) = next else {
            way.pop();
            continue;
        };
        let ty = g.repr(ty);
        met.cycles += usize::from(way.contains(&ty.0));
        let known = made.insert(ty.0, new);
        assert!(
            known.is_none_or(|known| known == new),
            "one node became two"
        );
        let source = from.insert(new.0, ty.0);
        assert!(
            source.is_none_or(|source| source == ty.0),
            "two nodes became one"
        );
        if known.is_some() {
            continue;
        }
        let node = g.nodes[ty.0 as usize];
        let (first, len) = (node.b as usize, node.arity() as usize);
        let old: Vec<Ty> = match node.tag() {
            VAR => Vec::new(),
            ARROW => {
                let params = g.params[first..first + len].iter().map(|param| param.ty);
                params.chain([Ty(node.a)]).collect()
            }
            CONSTR => g.lists[first + 1..first + 1 + len].to_vec(),
            _ => g.lists[first..first + len].to_vec(),
        };
        if node.tag() == CONSTR && len == 0 {
            let seen = constant.entry(node.a).or_default();
            met.twins += *seen;
            *seen += 1;
        }
        let children: Vec<TypeExprRef> = match ctx.get_desc(new).into_desc() {
            TypeDesc::Tvar(_) | TypeDesc::Tunivar(_) => Vec::new(),
            TypeDesc::Tarrow { args, ret } => {
                let args = ctx.type_args(args);
                args.iter().map(|arg| arg.typ).chain([ret]).collect()
            }
            TypeDesc::Tconstr { args, .. } => ctx.type_list(args).iter().collect(),
            TypeDesc::Ttuple(parts) => ctx.type_list(parts).iter().collect(),
            TypeDesc::Tpoly { body, vars } => [body]
                .into_iter()
                .chain(ctx.type_list(vars).iter())
                .collect(),
            other => panic!("{other:?}"),
        };
        assert_eq!(old.len(), children.len());
        way.push(ty.0);
        work.push(None);
        work.extend(old.into_iter().zip(children).map(Some));
    }
    met
}

/// Convert every exported value of the unit held, and compare the nodes.
fn compared_nodes(side: &mut NewSide) -> Met {
    let values = exported(side);
    let ctx = context();
    let mut types = Types::new(&mut side.worker, &ctx);
    let roots: Vec<_> = values
        .into_iter()
        .map(|(_, ty)| (ty, types.convert(ty)))
        .collect();
    same_nodes(side, &ctx, &roots)
}

/// Of `texts`, how many units the new checker accepts: the converted types of
/// their values print as today's checker prints its own.
fn agreed(library: &Library, opens: &[String], texts: impl Iterator<Item = String>) -> u32 {
    let mut side = library.worker();
    let mut agreed = 0;
    for text in texts {
        let Ok(new) = walked(&mut side, opens, &text, converted) else {
            continue;
        };
        let old = todays_answer_opened(&library.registry, opens, &text)
            .unwrap_or_else(|error| panic!("{text}\n{error}"));
        let old = values_of(&without_positions(&old));
        // Externals are printed with their primitive, which this does not give.
        if !old.contains(" = ") {
            assert_eq!(old, without_positions(&new), "{text}");
            agreed += 1;
        }
    }
    agreed
}

#[test]
fn converted_types_print_as_todays() {
    let library = Library::new(&walk_oracle::LIBRARY);
    for around in [Around::Nothing, Around::Library, Around::Opened] {
        let opens = around.opens();
        let texts = (0..3_000).map(|seed| {
            let items = walk_oracle::generate(seed, around);
            walk_oracle::source(&walk_oracle::accepted(&library.registry, &opens, &items))
        });
        let agreed = agreed(&library, &opens, texts);
        println!("{around:?}: {agreed} of 3000 compared");
        assert_eq!(agreed, 3_000, "{around:?}");
    }
}

/// Labels, polymorphic fields, a type that names itself, types of other units:
/// by their path, through an alias, and through two.
#[test]
fn written_types_print_as_todays() {
    let library = Library::new(&[
        (
            "Low",
            "type t = A\nmodule M = {\n  type u = B\n  module N = {\n    type v<'a> = C('a)\n  }\n}",
        ),
        (
            "Mid",
            "module L = Low\nmodule K = Low.M\nlet low = Low.A\nlet deep = Low.M.N.C(1)",
        ),
    ]);
    let texts = [
        "let f = (g: (~x: int, ~y: string=?, int) => int) => [g]",
        "type p = {id: 'a. 'a => 'a}\nlet p = {id: x => x}\nlet g = (p: p) => (p.id(1), p.id)",
        "type t = X\nlet a = X\nlet b = [a]\ntype u = Y(t)\nlet c = Y(a)\nlet a = c",
        "let a = Low.A\nlet b = Low.M.B\nlet c = Low.M.N.C(a)",
        "let a = Mid.low\nlet b = Mid.deep\nlet f = (x: Mid.L.t, y: Mid.K.N.v<Mid.L.M.u>) => (x, y)",
        "let f = (x: Mid.L.M.N.v<int>): Low.M.N.v<int> => x",
    ];
    for text in texts {
        let new = walked(&mut library.worker(), &[], text, |_| ());
        assert_eq!(new, Ok(()), "{text}");
        assert_eq!(
            agreed(&library, &[], [text.to_string()].into_iter()),
            1,
            "{text}"
        );
    }
}

/// The values of other units a unit uses: the path each is found by, a component with its
/// place among the items of its module that exist at run time, -1 for an external and for
/// a module found behind an alias, whose path is another's once the alias is followed.
#[test]
fn a_value_of_another_unit_has_the_path_it_is_found_by() {
    let library = Library::new(&[
        (
            "Low",
            "external e: int => int = \"e\"\nlet a = 1\nexception F\ntype t\nmodule type S = {let v: int}\nmodule N = {\n  external g: int => int = \"g\"\n  let x = 1\n  let y = 2\n}\nlet b = 2",
        ),
        ("Mid", "let z = 1\nmodule K = Low.N\nmodule L = Low"),
    ]);
    let paths = |side: &mut NewSide| {
        let ctx = context();
        let (mut types, held) = Types::split(&mut side.worker, &ctx);
        let mut paths = Vec::new();
        for &row in held.values {
            paths.push(components(types.value_path(row)));
        }
        paths
    };
    let mut side = library.worker();
    let text = "let u = (Low.a, Low.b, Low.N.x, Low.N.y, Low.e, Low.N.g)\nlet v = (Mid.K.y, Mid.L.b, Mid.L.N.x, Low.N.y, Mid.K.y, Mid.z)";
    let expected = [
        "Low, a 0",
        "Low, b 3",
        "Low, N 2, x 0",
        "Low, N 2, y 1",
        "Low, e -1",
        "Low, N 2, g -1",
        "Mid, K 1, y 1",
        "Mid, L 2, b 3",
        "Mid, L 2, N -1, x 0",
        "Mid, z 0",
    ];
    assert_eq!(walked(&mut side, &[], text, paths).unwrap(), expected);
    let opens = ["Mid.K".to_string()];
    let opened = walked(&mut side, &opens, "let u = (x, Low.N.x)", paths);
    assert_eq!(opened.unwrap(), ["Mid, K 1, x 0", "Low, N 2, x 0"]);
}

/// The same of the exceptions of other units, which have a place at run time.
#[test]
fn an_exception_of_another_unit_has_the_path_it_is_found_by() {
    let library = Library::new(&[
        (
            "Low",
            "external e: int => int = \"e\"\nlet a = 1\nexception F\ntype t\nmodule N = {\n  external g: int => int = \"g\"\n  let x = 1\n  exception G(int)\n}\nexception H",
        ),
        ("Mid", "let z = 1\nmodule K = Low.N\nmodule L = Low"),
    ]);
    let paths = |side: &mut NewSide| {
        let worker = &side.worker;
        let members = 0..worker.decls.members.len() as u32;
        let foreign = |&member: &u32| {
            worker.decls.is_extension(member) && worker.st.foreign.exception_of(member).is_some()
        };
        let members: Vec<u32> = members.filter(foreign).collect();
        let ctx = context();
        let (mut types, held) = Types::split(&mut side.worker, &ctx);
        let mut paths = Vec::new();
        for member in members {
            let name = held.decls.members[member as usize].name;
            paths.push(components(types.exception_path(None, member, name)));
        }
        paths
    };
    let mut side = library.worker();
    let text =
        "let u = (Low.F, Low.N.G(1), Low.H)\nlet v = (Mid.K.G(1), Mid.L.F, Mid.L.N.G(2), Low.F)";
    let expected = [
        "Low, F 1",
        "Low, N 2, G 1",
        "Low, H 3",
        "Mid, K 1, G 1",
        "Mid, L 2, F 1",
        "Mid, L 2, N -1, G 1",
    ];
    assert_eq!(walked(&mut side, &[], text, paths).unwrap(), expected);
}

/// The components of a path from the unit on, each with its place.
fn components(mut path: Path) -> String {
    let mut names = Vec::new();
    while let PathView::Pdot(parent, name, position) = path.view() {
        names.push(format!("{name} {position}"));
        path = *parent;
    }
    names.push(path.name().to_string());
    names.reverse();
    names.join(", ")
}

/// Two uses of one node stay one node, two nodes of one type stay two, and a cycle
/// stays a cycle, in every generated unit.
#[test]
fn a_conversion_keeps_the_nodes() {
    let library = Library::new(&walk_oracle::LIBRARY);
    let mut side = library.worker();
    let (mut units, mut twins) = (0, 0);
    for around in [Around::Nothing, Around::Library, Around::Opened] {
        for seed in 0..3_000 {
            let (items, opens) = (walk_oracle::generate(seed, around), around.opens());
            let items = walk_oracle::accepted(&library.registry, &opens, &items);
            let text = walk_oracle::source(&items);
            let met = walked(&mut side, &opens, &text, compared_nodes);
            if let Ok(met) = met {
                units += 1;
                twins += usize::from(met.twins > 0);
            }
        }
    }
    println!("{units} units, {twins} with two nodes of one type");
    // Every unit is accepted, as its items are; 1,820 of them had two such nodes.
    assert!(units == 9_000 && twins >= 1_500, "{units} {twins}");

    let cyclic = "type p<'a> = int\nlet f = (x: (p<('b, 'c)> as 'b), y: 'c) => (x, y)";
    let met = walked(&mut side, &[], cyclic, compared_nodes).expect("accepted");
    assert!(met.cycles > 0);
}

/// A type nobody asks for costs nothing: of a unit with `n` values only the one
/// asked for is converted, and nothing is done before but to fill two tables.
#[test]
fn a_type_that_is_not_asked_for_costs_nothing() {
    let mut side = Library::new(&[]).worker();
    for n in [10, 1_000, 10_000] {
        let others: String = (0..n)
            .map(|at| format!("let x{at} = (a, b) => (b, [a])\n"))
            .collect();
        let text = format!("{others}let last = x => (x, 1)");
        let steps = walked(&mut side, &[], &text, |side| {
            let (_, last) = *exported(side).last().expect("a value");
            let ctx = context();
            let mut types = None;
            let before = steps::scope(|| types = Some(Types::new(&mut side.worker, &ctx)));
            assert_eq!(before, 0);
            steps::scope(|| {
                types.expect("made").convert(last);
            })
        });
        // An arrow, its parameter, a pair and `int`: 4 nodes and 3 children, the
        // result of an arrow being no step.
        assert_eq!(steps, Ok(7), "{n}");
    }
}

/// A node met twice, below one type or in two, is one node; a second conversion
/// makes nothing.
#[test]
fn a_node_is_converted_once() {
    let text = "let f = x => (x, x)";
    let mut side = Library::new(&[]).worker();
    let checked = walked(&mut side, &[], text, |side| {
        let (_, ty) = exported(side)[0];
        let ctx = context();
        let mut types = Types::new(&mut side.worker, &ctx);
        let f = types.convert(ty);
        let TypeDesc::Tarrow { args, ret } = ctx.get_desc(f).into_desc() else {
            panic!("a function")
        };
        let x = ctx.type_args(args).iter().next().expect("a parameter").typ;
        let TypeDesc::Ttuple(parts) = ctx.get_desc(ret).into_desc() else {
            panic!("a pair")
        };
        let parts: Vec<TypeExprRef> = ctx.type_list(parts).iter().collect();
        assert_eq!(parts, [x, x]);
        let mut again = f;
        assert_eq!(steps::scope(|| again = types.convert(ty)), 0);
        assert_eq!(again, f);
    });
    assert_eq!(checked, Ok(()));
}

/// Steps of [`Types::new`] and of the conversion of every value.
/// `depth`: also of that many arrays in each other, whose nodes are made here, since the
/// parser would recurse on a text for them.
fn convert_steps(text: &str, depth: usize) -> u64 {
    let library = Library::new(&[("Dep", "module M = {\n  type t<'a> = A('a)\n}")]);
    let mut side = library.worker();
    let steps = walked(&mut side, &[], text, |side| {
        let mut roots: Vec<Ty> = exported(side).iter().map(|value| value.1).collect();
        if depth > 0 {
            let g = &mut side.worker.c.g;
            let variable = decl::variable(g);
            roots.push((0..depth).fold(variable, |ty, _| {
                pattern::constructor(g, decl::predefined_index("array"), &[ty])
            }));
        }
        let ctx = context();
        steps::scope(|| {
            let mut types = Types::new(&mut side.worker, &ctx);
            for &ty in &roots {
                types.convert(ty);
            }
        })
    });
    steps.expect("accepted")
}

#[test]
fn a_conversion_is_linear() {
    let lines = |n: usize, line: fn(usize) -> String| (0..n).map(line).collect::<String>();
    let wide = |n| format!("let f = ({}) => 1", lines(n, |at| format!("x{at}, ")));
    let foreign = |n| lines(n, |at| format!("let x{at} = Dep.M.A({at})\n"));
    let deep = |_| "let x = 1".to_string();
    type Make<'a> = &'a dyn Fn(usize) -> String;
    let shapes: [(&str, u64, Make<'_>); 3] = [
        ("parameters", 6, &wide),
        ("depth", 6, &deep),
        ("types of another unit", 8, &foreign),
    ];
    for (shape, each, text) in shapes {
        let [small, large] = [1_000, 10_000].map(|n| {
            let depth = if shape == "depth" { n } else { 0 };
            convert_steps(&text(n), depth)
        });
        println!("{shape}: {small} steps at 1,000, {large} at 10,000");
        assert!(
            small >= 1_000 && large <= 11 * small,
            "{shape}: {small}, {large}"
        );
        assert!(large <= each * 10_000 + 400, "{shape}: {large}");
    }
}

/// Units with records, constructors, patterns and `switch`, over a library.
#[test]
fn converted_types_of_members_print_as_todays() {
    let library = member_oracle::whole_library();
    let mut compared = 0;
    for opens in [&[][..], &["Shapes"], &["Shapes", "Over"]] {
        let opens: Vec<_> = opens.iter().map(|name| name.to_string()).collect();
        let cases = (0..1_500).map(member_oracle::generate);
        let texts = cases.filter(|case| case.opens() == opens);
        compared += agreed(&library, &opens, texts.map(|case| case.items.text()));
    }
    println!("{compared} of 1500 compared");
    assert!(compared >= 150, "{compared}");
}

/// Give `read` the environment of decision 164 for the unit held: the units of
/// `registry`, and the types of the unit as it publishes them.
fn with_environment<T>(
    side: &mut NewSide,
    unit: &Unit<'_>,
    registry: &ModuleRegistry,
    read: impl FnOnce(&mut NewSide, &TypeContext, &Env, &Signature) -> T,
) -> T {
    let segment = publish_unit(&mut side.worker, unit, None);
    let ctx = context();
    let mut check = TypeCheckContext::new(&ctx, unit.arena);
    check.set_persistent_env(PersistentEnv::from_registry(registry));
    let signature = own_signature(&segment, side.worker.publisher.row_types(), &ctx);
    let mut env = initial_env(&ctx);
    for item in signature.iter() {
        if let SignatureItem::SigType(ident, declaration, _) = item {
            env.add_type(*ident, declaration.clone());
        }
    }
    read(side, &ctx, &env, &signature)
}

/// A type whose members the unit held can use.
struct Owner {
    type_index: u32,
    kind: u8,
    /// Of another unit.
    foreign: bool,
    /// By position: the name and the flags, `None` for one no use has filled.
    members: Vec<Option<(String, u32)>>,
}

fn owners(side: &NewSide) -> Vec<Owner> {
    let worker = &side.worker;
    let types = worker.c.types.rows.len() as u32;
    let mut owners = Vec::new();
    for type_index in 0..types {
        let row = worker.decls.row_of(type_index);
        if worker.decls.is_inline(type_index) {
            // Described with its constructor.
            continue;
        }
        let foreign = row.kind == NOT_LOCAL;
        let (kind, first, len) = match foreign {
            false => (row.kind, row.members, row.member_len),
            true => match worker.decls.uses.runs.get(type_index as usize) {
                Some(run) if run.first != NONE => (run.kind, run.first, run.len),
                _ => continue,
            },
        };
        let members = worker.decls.members[first as usize..][..len as usize].iter();
        let members = members.map(|member| {
            let filled = member.name.0 != NONE;
            filled.then(|| {
                let name = worker.scopes.names.text(member.name);
                (name.to_string(), member.flags)
            })
        });
        owners.push(Owner {
            type_index,
            kind,
            foreign,
            members: members.collect(),
        });
    }
    owners
}

/// The description of each member of the unit held says what its row says. How
/// many members of the unit and of others there were.
fn compared_members(side: &mut NewSide, unit: &Unit<'_>, registry: &ModuleRegistry) -> [u32; 2] {
    let owners = owners(side);
    let count = side.worker.c.types.rows.len();
    with_environment(side, unit, registry, |side, ctx, env, _| {
        let mut types = Types::new(&mut side.worker, ctx);
        let mut descriptions = Descriptions::new(ctx, env, count);
        let mut compared = [0; 2];
        for owner in owners {
            let path = types.path(owner.type_index);
            for (at, member) in owner.members.iter().enumerate() {
                let position = at as u32;
                let Some((name, flags)) = member else {
                    continue;
                };
                compared[usize::from(owner.foreign)] += 1;
                if owner.kind == RECORD {
                    let label = descriptions.label(owner.type_index, path, position, None);
                    assert_eq!(label.lbl_name.as_str(), name);
                    assert_eq!(label.lbl_pos, at as i32);
                    assert_eq!(label.lbl_optional, flags & MEMBER_OPTIONAL != 0);
                    let mutable = label.lbl_mut == MutableFlag::Mutable;
                    assert_eq!(mutable, flags & MEMBER_MUTABLE != 0);
                    let all = ctx.label_family(label.lbl_all).expect("the labels");
                    assert_eq!(all.len(), owner.members.len());
                } else {
                    let constructor = descriptions.constructor(owner.type_index, path, position);
                    assert_eq!(&constructor.cstr_name, name);
                    assert_eq!(constructor.cstr_arity as u32, flags >> MEMBER_ARGS_SHIFT);
                    let ConstructorKind::Ordinary(reference) = constructor.cstr_kind else {
                        panic!("an extension")
                    };
                    assert_eq!(reference.position, at);
                }
            }
        }
        compared
    })
}

/// Of generated units with records, constructors, patterns and `switch`: the
/// description of each member of a type of the unit, a predefined one and one of
/// another unit.
#[test]
fn a_member_has_the_description_of_its_row() {
    let library = member_oracle::whole_library();
    let mut side = library.worker();
    let mut compared = [0; 2];
    for seed in 0..2_000 {
        let case = member_oracle::generate(seed);
        let unit = held(
            &mut side,
            &case.opens(),
            &case.items.text(),
            |side, unit| compared_members(side, unit, &library.registry),
        );
        if let Ok([own, foreign]) = unit {
            compared[0] += own;
            compared[1] += foreign;
        }
    }
    println!("{compared:?} members of the unit and of others");
    assert!(compared[0] >= 1_000 && compared[1] >= 1_000, "{compared:?}");
}

/// The members of a type are described once, whoever asks; of a record, only the labels
/// asked for are copied.
#[test]
fn descriptions_are_linear() {
    for (n, record) in [
        (1_000, true),
        (10_000, true),
        (1_000, false),
        (10_000, false),
    ] {
        let members: String = (0..n)
            .map(|at| match record {
                true => format!("f{at}: int, "),
                false => format!("| C{at}(int) "),
            })
            .collect();
        let text = match record {
            true => format!("type t = {{{members}}}"),
            false => format!("type t = {members}"),
        };
        let mut side = Library::new(&[]).worker();
        let steps = held(&mut side, &[], &text, |side, unit| {
            let count = side.worker.c.types.rows.len();
            let owner = count as u32 - 1;
            let registry = ModuleRegistry::new();
            with_environment(side, unit, &registry, |side, ctx, env, _| {
                let path = Types::new(&mut side.worker, ctx).path(owner);
                let mut descriptions = Descriptions::new(ctx, env, count);
                let one = steps::scope(|| match record {
                    true => drop(descriptions.label(owner, path, n / 2, None).clone()),
                    false => drop(descriptions.constructor(owner, path, n / 2).clone()),
                });
                assert_eq!(one, u64::from(n) + u64::from(record));
                one + steps::scope(|| {
                    for position in (0..n).chain(0..n) {
                        match record {
                            true => drop(descriptions.label(owner, path, position, None).clone()),
                            false => drop(descriptions.constructor(owner, path, position).clone()),
                        }
                    }
                })
            })
        });
        assert_eq!(steps, Ok(u64::from(n) * (1 + u64::from(record))));
    }
}

/// An external is the primitive the unit publishes for it, also when a later value
/// of its name is published in its place.
#[test]
fn an_external_is_the_primitive_it_publishes() {
    let text = "type fn = (int, int) => int\nexternal f: (int, int) => int = \"%addint\"\n\
                external g: fn = \"%subint\"\nexternal n: int = \"%n\"\n\
                external h: int => int = \"%first\"\nexternal h: (int, int) => int = \"%second\"";
    let mut side = Library::new(&[]).worker();
    let registry = ModuleRegistry::new();
    let made = held(&mut side, &[], text, |side, unit| {
        let worker = &side.worker;
        let rows: Vec<_> = (worker.w.exports.iter().zip(&worker.w.arities))
            .map(|(&binder, &arity)| {
                let scheme = worker.scopes.binders.payload[binder.0 as usize];
                (binder, arity, worker.w.schemes[scheme as usize].ty)
            })
            .collect();
        let trees: Vec<_> = (0..unit.items.len())
            .filter_map(|at| match unit.items.item(unit.arena, at) {
                Item::Declared(tree, _) => Some(tree),
                _ => None,
            })
            .collect();
        assert_eq!(rows.len(), trees.len());
        with_environment(side, unit, &registry, |side, ctx, _, signature| {
            let mut types = Types::new(&mut side.worker, ctx);
            let mut made = Vec::new();
            let mut published = 0;
            for ((binder, arity, ty), tree) in rows.into_iter().zip(trees) {
                let loc = ctx.intern_ast_loc(unit.arena, tree.pval_loc);
                let value = external(&mut types, unit.arena, tree, ty, arity, loc);
                let ident = types.ident(binder);
                for item in signature.iter() {
                    if let SignatureItem::SigValue(id, known) = item
                        && id.same(&ident)
                    {
                        assert_eq!(known.val_kind, value.val_kind);
                        published += 1;
                    }
                }
                let ValueKind::ValPrim(primitive) = value.val_kind else {
                    panic!("an external")
                };
                made.push(format!("{} {}", primitive.prim_name, primitive.prim_arity));
            }
            assert_eq!(published, 4);
            made
        })
    });
    let expected = ["%addint 2", "%subint 2", "%n 0", "%first 1", "%second 2"];
    assert_eq!(made, Ok(expected.map(str::to_string).to_vec()));
}

/// Identifiers rise in the order of binding, exported or not: of two values of one
/// name the first has the lower stamp, and the publication has the second's.
#[test]
fn a_published_identifier_has_the_number_of_its_binding() {
    let mut side = Library::new(&[]).worker();
    let registry = ModuleRegistry::new();
    let text = "type t = A | B\nlet x = 1\nlet y = A\nlet x = B\ntype u = {f: t}";
    let checked = held(&mut side, &[], text, |side, unit| {
        let bound = side.worker.w.exports.clone();
        with_environment(side, unit, &registry, |side, ctx, _, signature| {
            let types = Types::new(&mut side.worker, ctx);
            let values: Vec<_> = bound.iter().map(|&at| types.ident(at)).collect();
            assert!(values.is_sorted_by_key(|ident| ident.stamp()));
            let published = signature.iter().filter_map(|item| match item {
                SignatureItem::SigValue(id, _) => Some(*id),
                _ => None,
            });
            let published: Vec<Ident> = published.collect();
            assert!(published.len() == 2);
            assert!(published[0].same(&values[1]) && published[1].same(&values[2]));
        });
    });
    assert_eq!(checked, Ok(()));
}
