//! Tests of the bridge from a checked unit to today's lowering (R5c,
//! CHECKER_REWRITE.md 10.24).

use super::bridge::types::Types;
use super::decl_oracle::{
    Library, NewSide, parsed, todays_answer_opened, unit_of, without_positions,
};
use super::graph::{ARROW, CONSTR, Ty, VAR};
use super::scope::Binder;
use super::unit::{Opens, Unit};
use super::walk_oracle::{self, Around, values_of};
use super::{Stop, member_oracle, steps};
use crate::context::IdGenerator;
use crate::types::context::TypeContext;
use crate::types::decl::{SignatureItem, ValueDescription, ValueKind};
use crate::types::decl_loc::DeclLoc;
use crate::types::type_expr::{TypeDesc, TypeExprRef};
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
    let (arena, structure) = parsed(text);
    let unit = Unit {
        opens: Opens {
            nopervasives: true,
            modules: opens,
        },
        ..unit_of(&arena, &structure)
    };
    let result = side.worker.walk(&unit, &mut side.units);
    let result = result.map(|()| read(side));
    side.worker.reset();
    result
}

/// The exported values of the unit held, in order: binder and type.
fn exported(side: &NewSide) -> Vec<(Binder, Ty)> {
    let worker = &side.worker;
    (0..worker.w.exports.len())
        .filter_map(|at| worker.exported(at))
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
    let mut types = Types::new(&mut side.worker, &ctx);
    let mut last = 0;
    let signature: Vec<_> = values
        .into_iter()
        .map(|(binder, ty)| {
            let ident = types.ident(binder);
            assert!(ident.stamp() > last && ident.stamp() < types.next_stamp());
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
        let texts =
            (0..3_000).map(|seed| walk_oracle::source(&walk_oracle::generate(seed, around)));
        let agreed = agreed(&library, &around.opens(), texts);
        println!("{around:?}: {agreed} of 3000 compared");
        assert!(agreed >= 300, "{around:?}: {agreed}");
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

/// Two uses of one node stay one node, two nodes of one type stay two, and a cycle
/// stays a cycle, in every generated unit.
#[test]
fn a_conversion_keeps_the_nodes() {
    let library = Library::new(&walk_oracle::LIBRARY);
    let mut side = library.worker();
    let (mut units, mut twins) = (0, 0);
    for around in [Around::Nothing, Around::Library, Around::Opened] {
        for seed in 0..3_000 {
            let text = walk_oracle::source(&walk_oracle::generate(seed, around));
            let met = walked(&mut side, &around.opens(), &text, compared_nodes);
            if let Ok(met) = met {
                units += 1;
                twins += usize::from(met.twins > 0);
            }
        }
    }
    println!("{units} units, {twins} with two nodes of one type");
    assert!(units >= 1_000 && twins >= 100, "{units} {twins}");

    let cyclic = "type p<'a> = int\nlet f = (x: (p<('b, 'c)> as 'b), y: 'c) => (x, y)";
    let met = walked(&mut side, &[], cyclic, compared_nodes).expect("accepted");
    assert!(met.cycles > 0);
}

/// A type nobody asks for costs nothing: of a unit with `n` values only the one
/// asked for is converted, and what is done before is one step a binder.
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
            let scopes = &side.worker.scopes;
            let binders = scopes.binders.kind.len() - scopes.frozen.binders as usize;
            let ctx = context();
            let mut types = None;
            let before = steps::scope(|| types = Some(Types::new(&mut side.worker, &ctx)));
            assert_eq!(before, binders as u64);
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
fn convert_steps(text: &str) -> u64 {
    let library = Library::new(&[("Dep", "module M = {\n  type t<'a> = A('a)\n}")]);
    let mut side = library.worker();
    let steps = walked(&mut side, &[], text, |side| {
        let values = exported(side);
        let ctx = context();
        steps::scope(|| {
            let mut types = Types::new(&mut side.worker, &ctx);
            for &(_, ty) in &values {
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
    // The variable keeps every type below it from being generic, so they are shared.
    let deep = |n| {
        let lets = lines(n, |at| format!("let x{} = [x{at}]\n", at + 1));
        format!("let f = x0 => {{\n{lets}x{n}\n}}")
    };
    let foreign = |n| lines(n, |at| format!("let x{at} = Dep.M.A({at})\n"));
    type Make<'a> = &'a dyn Fn(usize) -> String;
    let shapes: [(&str, u64, Make<'_>); 3] = [
        ("parameters", 6, &wide),
        ("depth", 6, &deep),
        ("types of another unit", 8, &foreign),
    ];
    for (shape, each, text) in shapes {
        let [small, large] = [1_000, 10_000].map(|n| {
            let text = text(n);
            // The parser recurses on a sequence of `let`s.
            let thread = std::thread::Builder::new().stack_size(1 << 30);
            let steps = thread.spawn(move || convert_steps(&text));
            steps.unwrap().join().unwrap()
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
    let library = Library::new(&[
        ("Shapes", &member_oracle::library()),
        ("Again", member_oracle::AGAIN),
    ]);
    let mut compared = 0;
    for opened in [false, true] {
        let cases = (0..1_500).map(member_oracle::generate);
        let texts = cases.filter(|case| case.opened == opened);
        let opens = vec!["Shapes".to_string(); usize::from(opened)];
        compared += agreed(&library, &opens, texts.map(|case| case.items.text()));
    }
    println!("{compared} of 1500 compared");
    assert!(compared >= 150, "{compared}");
}
