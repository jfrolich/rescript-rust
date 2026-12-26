//! R5a-2b: types of other units in the declarations of a unit
//! (CHECKER_REWRITE.md 10.18). Generated units over a small library, both
//! checkers compared; the paths that name nothing; what is entered, and what
//! it costs.

use super::decl_oracle::*;
use super::expand::{ALIAS, DATATYPE, IMMEDIATE_TYPE, INHERITS, TypeTable};
use super::graph::{CONSTR, GENERIC, NONE, Node, TUPLE, Ty, VAR};
use super::names::{PathErrorKind, RECURSIVE_MODULE};
use super::scope::{BinderKind, Key, Namespace, Resolved, ResolvedKind, Scopes, WarningKind};
use super::segment::{
    ChildTable, DeclarationKind, ExportItem, ExportKind, IdentRow, ItemStatus, ModuleTypeRow,
    PathRow, Range, RecStatus, SchemeRoot, Segment, SignatureItemRow, SignatureKind, TypeDecl,
    TypeDetailsRow, UNIT_SCOPE,
};
use super::template::{Template, TemplatePools};
use super::{Declined, Stop, steps};
use crate::parse_arena::{LocIdx, ParseArena};
use crate::parser::longident::Longident;
use std::sync::Arc;

/// The library: every shape a named type can have in another unit.
/// `Reex` declares the types of `Base` again through `include`, and has its
/// module `Sub` as an alias ([`an_include_aliases_the_modules`]); the chain
/// `Top.chain` to `Mid.chain` to `Base.pair` goes over three units.
pub(super) const LIBRARY: [(&str, &str); 7] = [
    (
        "Base",
        "type t\ntype box<'a>\ntype num = int\ntype pair<'a, 'b> = ('a, 'b)\n\
         type swap<'a, 'b> = ('b, 'a)\ntype drop<'a, 'b> = array<'a>\ntype dup<'a> = ('a, 'a)\n\
         type hidden = private int\ntype sealed<'a> = private array<'a>\n\
         type point = {x: int, y: string}\ntype cell<'a> = {mutable it: 'a}\n\
         type rec tree<'a> = Leaf | Node(tree<'a>, 'a, tree<'a>)\n\
         type fn<'a, 'b> = (~l: 'a, ~o: 'b=?, int) => option<'a>\n\
         type rec loop<'a> = Loop(knot<'a>) and knot<'a> = array<loop<'a>>\n\
         type closed = point = private {x: int, y: string}\n\
         type flag = On | Off\ntype shut = flag = private On | Off\n\
         module Sub = {\n  type t = string\n  type s<'a> = list<'a>\n  type near<'a> = (t, s<'a>, box<'a>)\n  \
         module Deep = {\n    type d<'a>\n    type e<'a, 'b> = s<d<'b>>\n    \
         type up<'a> = (t, d<'a>, num)\n  }\n}\n",
    ),
    (
        "Mid",
        "module B = Base\nmodule D = Base.Sub.Deep\ntype t = Base.t\n\
         type chain<'a, 'b> = Base.swap<'b, 'a>\ntype both<'a> = B.pair<'a, B.Sub.t>\n\
         type far<'a> = D.e<int, 'a>\ntype wrap<'a> = Base.sealed<Base.num>\n\
         module Inner = {\n  module K = Base\n  type u<'a> = (K.t, K.box<'a>, t)\n}\n",
    ),
    ("Reex", "include Base\n"),
    (
        "Top",
        "module M = Mid\nmodule R = Reex\ntype t = Mid.t\n\
         type chain<'a> = M.chain<'a, array<'a>>\ntype turn<'a, 'b> = M.B.fn<'b, M.both<'a>>\n",
    ),
    (
        "Far",
        "module T = Top\nmodule N = Top.M\nmodule I = Mid.Inner\nmodule S = Mid.B.Sub\n\
         type last<'a> = N.both<I.u<'a>>\n",
    ),
    (
        "Fun",
        "module type S = {\n  type t\n}\nmodule F = (X: S) => {\n  type t = X.t\n}\n\
         module Of = F({\n  type t = int\n})\nmodule A: S = {\n  type t = int\n}\n",
    ),
    (
        "Row",
        "type o = {\"a\": int}\ntype v = [#a | #b]\ntype k<'a> = int constraint 'a = array<'b>\ntype uo = array<o>\n\
         type same<'a, 'b> = ('a as 'b)\n",
    ),
];

/// A type of the library: its paths, the declaration's own first; its
/// arity; and the body over `T::Var(i)` that an expansion shows, which a
/// private abbreviation has not.
struct Named {
    paths: &'static [&'static str],
    arity: u8,
    body: Option<fn() -> T>,
}

fn var(index: u8) -> T {
    T::Var(index)
}

fn boxed(ty: T) -> Box<T> {
    Box::new(ty)
}

const fn named(paths: &'static [&'static str], arity: u8, body: Option<fn() -> T>) -> Named {
    Named { paths, arity, body }
}

const NAMED: [Named; 40] = [
    named(&["Base.flag", "Mid.B.flag"], 0, None),
    // Private with a manifest, and no abbreviation: `find_type_expansion`
    // (compiler/ml/env.ml:1032-1048) hides the body of an abstract type only.
    named(
        &["Base.closed", "Mid.B.closed"],
        0,
        Some(|| T::Named("Base.point", vec![])),
    ),
    named(
        &["Base.shut", "Top.M.B.shut"],
        0,
        Some(|| T::Named("Base.flag", vec![])),
    ),
    named(&["Base.t", "Mid.B.t", "Top.M.B.t"], 0, None),
    named(&["Base.box", "Mid.B.box"], 1, None),
    named(&["Base.num", "Top.M.B.num"], 0, Some(|| T::Int)),
    named(
        &["Base.pair", "Mid.B.pair"],
        2,
        Some(|| T::Tuple(vec![var(0), var(1)])),
    ),
    named(
        &["Base.swap", "Mid.B.swap"],
        2,
        Some(|| T::Tuple(vec![var(1), var(0)])),
    ),
    named(
        &["Base.drop", "Top.M.B.drop"],
        2,
        Some(|| T::Array(boxed(var(0)))),
    ),
    named(
        &["Base.dup", "Mid.B.dup"],
        1,
        Some(|| T::Tuple(vec![var(0), var(0)])),
    ),
    named(&["Base.hidden", "Mid.B.hidden"], 0, None),
    named(&["Base.sealed", "Mid.B.sealed"], 1, None),
    named(&["Base.point", "Mid.B.point"], 0, None),
    named(&["Base.cell", "Top.M.B.cell"], 1, None),
    named(&["Base.tree", "Mid.B.tree"], 1, None),
    named(
        &["Base.fn", "Mid.B.fn"],
        2,
        Some(|| {
            let params = vec![
                (Label::Mandatory, var(0)),
                (Label::Optional, var(1)),
                (Label::None, T::Int),
            ];
            T::Labelled(params, boxed(T::Option(boxed(var(0)))))
        }),
    ),
    named(&["Base.loop", "Mid.B.loop"], 1, None),
    named(
        &["Base.knot", "Mid.B.knot"],
        1,
        Some(|| T::Array(boxed(T::Named("Base.loop", vec![var(0)])))),
    ),
    named(
        &["Base.Sub.t", "Mid.B.Sub.t", "Reex.Sub.t"],
        0,
        Some(|| T::Str),
    ),
    named(
        &["Base.Sub.s", "Top.M.B.Sub.s", "Top.R.Sub.s"],
        1,
        Some(|| T::List(boxed(var(0)))),
    ),
    named(
        &[
            "Base.Sub.Deep.d",
            "Mid.D.d",
            "Mid.B.Sub.Deep.d",
            "Top.M.D.d",
            "Reex.Sub.Deep.d",
        ],
        1,
        None,
    ),
    named(
        &["Base.Sub.Deep.e", "Mid.D.e"],
        2,
        Some(|| {
            T::Named(
                "Base.Sub.s",
                vec![T::Named("Base.Sub.Deep.d", vec![var(1)])],
            )
        }),
    ),
    named(
        &["Mid.t", "Top.M.t"],
        0,
        Some(|| T::Named("Base.t", vec![])),
    ),
    named(
        &["Mid.chain", "Top.M.chain", "Far.N.chain"],
        2,
        Some(|| T::Named("Base.swap", vec![var(1), var(0)])),
    ),
    named(
        &["Mid.both", "Top.M.both", "Far.N.both", "Far.T.M.both"],
        1,
        Some(|| T::Named("Base.pair", vec![var(0), T::Named("Base.Sub.t", vec![])])),
    ),
    named(
        &["Mid.far", "Top.M.far"],
        1,
        Some(|| T::Named("Base.Sub.Deep.e", vec![T::Int, var(0)])),
    ),
    named(
        &["Mid.wrap", "Top.M.wrap"],
        1,
        Some(|| T::Named("Base.sealed", vec![T::Named("Base.num", vec![])])),
    ),
    named(
        &["Reex.t", "Top.R.t"],
        0,
        Some(|| T::Named("Base.t", vec![])),
    ),
    named(
        &["Reex.box", "Top.R.box"],
        1,
        Some(|| T::Named("Base.box", vec![var(0)])),
    ),
    named(
        &["Reex.swap", "Top.R.swap"],
        2,
        Some(|| T::Named("Base.swap", vec![var(0), var(1)])),
    ),
    named(&["Reex.hidden", "Top.R.hidden"], 0, None),
    named(
        &["Reex.point", "Top.R.point"],
        0,
        Some(|| T::Named("Base.point", vec![])),
    ),
    named(
        &["Reex.tree", "Top.R.tree"],
        1,
        Some(|| T::Named("Base.tree", vec![var(0)])),
    ),
    named(
        &[
            "Base.Sub.near",
            "Mid.B.Sub.near",
            "Far.S.near",
            "Far.T.M.B.Sub.near",
            "Reex.Sub.near",
        ],
        1,
        Some(|| {
            T::Tuple(vec![
                T::Named("Base.Sub.t", vec![]),
                T::Named("Base.Sub.s", vec![var(0)]),
                T::Named("Base.box", vec![var(0)]),
            ])
        }),
    ),
    named(
        &[
            "Base.Sub.Deep.up",
            "Mid.D.up",
            "Far.S.Deep.up",
            "Far.N.D.up",
        ],
        1,
        Some(|| {
            T::Tuple(vec![
                T::Named("Base.Sub.t", vec![]),
                T::Named("Base.Sub.Deep.d", vec![var(0)]),
                T::Named("Base.num", vec![]),
            ])
        }),
    ),
    named(
        &["Mid.Inner.u", "Far.I.u", "Top.M.Inner.u", "Far.N.Inner.u"],
        1,
        Some(|| {
            T::Tuple(vec![
                T::Named("Base.t", vec![]),
                T::Named("Base.box", vec![var(0)]),
                T::Named("Mid.t", vec![]),
            ])
        }),
    ),
    named(
        &["Far.last"],
        1,
        Some(|| T::Named("Mid.both", vec![T::Named("Mid.Inner.u", vec![var(0)])])),
    ),
    named(&["Top.t"], 0, Some(|| T::Named("Mid.t", vec![]))),
    named(
        &["Top.chain"],
        1,
        Some(|| T::Named("Mid.chain", vec![var(0), T::Array(boxed(var(0)))])),
    ),
    named(
        &["Top.turn"],
        2,
        Some(|| T::Named("Base.fn", vec![var(1), T::Named("Mid.both", vec![var(0)])])),
    ),
];

fn old_side(library: &Library, text: &str) -> Verdict {
    match old_judge_in(&library.registry, text) {
        Verdict::Accepted(signature) => Verdict::Accepted(without_positions(&signature)),
        other => other,
    }
}

/// The declarations before the group a type stands in, by arity, and the
/// number of the declaration's own parameters.
struct Place<'a> {
    before: &'a [u8],
    own: u8,
}

fn draw(rng: &mut Rng, place: &Place<'_>, depth: u32) -> T {
    let choice = if depth >= 3 {
        rng.below(3)
    } else {
        rng.below(12)
    };
    match choice {
        0 => T::Int,
        1 => T::Str,
        2 if place.own != 0 => T::Var(rng.below(u64::from(place.own)) as u8),
        2 => T::Bool,
        3 if !place.before.is_empty() => {
            let target = rng.below(place.before.len() as u64) as usize;
            let args = (0..place.before[target]).map(|_| draw(rng, place, depth + 1));
            T::Ref(target, args.collect())
        }
        3 | 4 => T::Array(boxed(draw(rng, place, depth + 1))),
        5 => T::Tuple(vec![
            draw(rng, place, depth + 1),
            draw(rng, place, depth + 1),
        ]),
        6 => T::Arrow(
            boxed(draw(rng, place, depth + 1)),
            boxed(draw(rng, place, depth + 1)),
        ),
        _ => draw_named(rng, place, depth),
    }
}

fn draw_named(rng: &mut Rng, place: &Place<'_>, depth: u32) -> T {
    let named = &NAMED[rng.below(NAMED.len() as u64) as usize];
    let path = named.paths[rng.below(named.paths.len() as u64) as usize];
    let args = (0..named.arity).map(|_| draw(rng, place, depth + 1));
    T::Named(path, args.collect())
}

/// The same type written otherwise: each path by any path of its
/// declaration, and one abbreviation in two by its body.
fn rewrite(rng: &mut Rng, ty: &mut T) {
    if let T::Named(path, args) = ty {
        let named = NAMED.iter().find(|named| named.paths.contains(path));
        let named = named.expect("a path of the table");
        *path = named.paths[rng.below(named.paths.len() as u64) as usize];
        if let Some(body) = named.body
            && rng.below(2) == 0
        {
            let mut body = body();
            substitute(&mut body, args);
            *ty = body;
            return rewrite(rng, ty);
        }
    }
    parts(ty).into_iter().for_each(|part| rewrite(rng, part));
}

/// The unit of a seed: 1 to 4 groups of one or two declarations, whose types
/// name the library and the groups before, so none is cyclic. One type in two
/// is a pair of two types tied by an alias, which are one type written twice
/// in three of four, and else two drawn apart.
pub(super) fn generate_named(seed: u64) -> Group {
    let mut rng = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) ^ 0x2B5A_2B5A_0101_F00D);
    let mut decls: Vec<Decl> = Vec::new();
    let mut arities: Vec<u8> = Vec::new();
    for _ in 0..1 + rng.below(4) {
        let before = arities.clone();
        let size = 1 + rng.below(2);
        let first = [Starts::Type, Starts::Rec][rng.below(2) as usize];
        for at in 0..size {
            let own = rng.below(3) as u8;
            let place = Place {
                before: &before,
                own,
            };
            let mut aliases = 0;
            let mut member = |rng: &mut Rng| {
                if rng.below(2) == 0 {
                    return draw(rng, &place, 0);
                }
                let left = draw_named(rng, &place, 0);
                let mut right = left.clone();
                match rng.below(4) {
                    0 => right = draw_named(rng, &place, 0),
                    _ => rewrite(rng, &mut right),
                }
                aliases += 1;
                let tied = |ty| T::As(boxed(ty), aliases);
                T::Tuple(vec![tied(left), tied(right)])
            };
            let body = match rng.below(6) {
                0 => Body::Abstract,
                1 => Body::Record(
                    (0..1 + rng.below(2))
                        .map(|_| Field::plain(member(&mut rng)))
                        .collect(),
                ),
                2 => Body::Variant(
                    (0..1 + rng.below(2))
                        .map(|_| Constructor {
                            name: None,
                            args: vec![member(&mut rng)],
                        })
                        .collect(),
                ),
                _ => Body::Abbreviation(member(&mut rng)),
            };
            decls.push(Decl {
                arity: own,
                body,
                starts: if at == 0 { first } else { Starts::And },
                signs: PLAIN,
            });
            arities.push(own);
        }
    }
    Group(decls)
}

/// [`generate_named`] with a fault in its last declaration: a path that names
/// nothing, or an arity that is not the type's.
fn generate_named_fault(seed: u64) -> Group {
    const FAULTS: [&str; 9] = [
        "Base.nope",
        "Nowhere.t",
        "Base.Nope.t",
        "Mid.B.Sub.nope",
        "Fun.F.t",
        "Top.M.B.Deep.d<int>",
        "Base.box",
        "Base.t<int>",
        "Mid.B.pair<int>",
    ];
    let mut rng = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) ^ 0x77);
    let mut group = generate_named(seed);
    let fault = T::Raw(FAULTS[seed as usize % FAULTS.len()]);
    group.0.push(Decl {
        arity: 0,
        body: Body::Abbreviation(match rng.below(3) {
            0 => fault,
            1 => T::Array(boxed(fault)),
            _ => T::Tuple(vec![T::Named("Base.t", vec![]), fault]),
        }),
        starts: Starts::Type,
        signs: PLAIN,
    });
    group
}

fn judge_seeds(seeds: std::ops::Range<u64>, make: &dyn Fn(u64) -> Group) -> Tally {
    let library = Library::new(&LIBRARY);
    let worker = std::cell::RefCell::new(library.worker());
    first_difference_from(
        seeds,
        make,
        Refusals::OfTheSlice,
        Stage::Properties,
        &|text| old_side(&library, text),
        &|text| worker.borrow_mut().judge(text),
    )
    .unwrap_or_else(|found| {
        panic!(
            "seed {}:\n{}\ntoday {:?}\nnew {:?}",
            found.seed,
            source(&found.group),
            found.old,
            found.new
        )
    })
}

/// Abbreviations of another unit by what their expansion does with its
/// arguments: drops one, is one, turns them around, does it through another
/// that comes later in the closure, hides it, and names itself.
const EXPANSIONS: [(&str, &str); 2] = [
    (
        "Abb",
        "type drop<'a, 'b> = array<'a>\ntype first<'a, 'b> = 'a\ntype swap<'a, 'b> = ('b, 'a)\n\
         type second<'a, 'b> = first<'b, 'a>\ntype third<'a, 'b> = (second<drop<'b, 'a>, 'a>, int)\n\
         type none<'a, 'b> = private int\ntype rec own<'a, 'b> = drop<'b, own<'a, 'b>>\n\
         type box<'a, 'b>\n",
    ),
    ("Way", "module A = Abb\n"),
];

/// The groups of [`a_group_uses_expansions_of_other_units`]: `F` is one of
/// [`EXPANSIONS`], `G` another.
const RECURSIVE: [&str; 16] = [
    "type rec t = F<t, int>",
    "type rec t = F<int, t>",
    "type rec t = array<F<t, F<int, t>>>",
    "type rec t = G<F<int, t>, F<t, int>>",
    "type rec t<'p> = F<u<'p>, int> and u<'p> = F<int, t<'p>>",
    "type rec t<'p> = F<int, u<'p>> and u<'p> = F<t<'p>, int>",
    "type rec t<'p> = G<int, u<'p>> and u<'p> = F<t<'p>, int>",
    "type rec t<'p> = F<int, t<int>>",
    "type rec t<'p> = F<t<int>, int>",
    "type rec t<'p, 'q> = F<int, t<'q, 'p>>",
    "type rec t<'p, 'q> = G<F<t<'q, 'p>, int>, int>",
    "type rec u<'p> = array<'p> and t<'p> = F<u<t<'p>>, int>",
    "type rec u<'p> = F<int, 'p> and t<'p> = u<t<'p>>",
    "type rec t<'p> = u<t<'p>> and u<'p> = F<'p, int>",
    "type rec r<'p> = {f: F<t<'p>, 'p>} and t<'p> = F<r<'p>, int>",
    "type rec t = (u, F<int, int>) and u = G<t, F<int, u>>",
];

/// The checks of a recursive group (R5a-6) read which arguments an
/// abbreviation of another unit keeps and whether it is one of them. The
/// types are named in the middle of the group first, or by a group before
/// it, by their own path or through an alias.
#[test]
fn a_group_uses_expansions_of_other_units() {
    let library = Library::new(&EXPANSIONS);
    let mut worker = library.worker();
    let names = [
        "drop", "first", "swap", "second", "third", "none", "own", "box",
    ];
    let (mut accepted, mut refused) = (0, 0);
    for program in RECURSIVE {
        for f in names {
            for g in names {
                if !program.contains('G') && g != "drop" {
                    continue;
                }
                for way in ["Abb", "Way.A"] {
                    let group = program
                        .replace('F', &format!("{way}.{f}"))
                        .replace('G', &format!("Abb.{g}"));
                    let before = format!("type b = ({way}.{f}<int, int>, Abb.{g}<int, int>)\n");
                    for before in ["", before.as_str()] {
                        let text = format!("{before}{group}");
                        let old = match old_side(&library, &text) {
                            Verdict::Accepted(old) => Verdict::Accepted(without_positions(
                                &stage_text(&old, Stage::Properties),
                            )),
                            other => other,
                        };
                        let new = worker.judge(&text);
                        assert_eq!(old, new, "{text}");
                        match new {
                            Verdict::Accepted(_) => accepted += 1,
                            _ => refused += 1,
                        }
                    }
                }
            }
        }
    }
    // OCaml, asked once, gives each of them the same verdict.
    assert_eq!((accepted, refused), (476, 932));
}

/// The argument of a recursive use is compared expanded, through the
/// abbreviations of other units too. The verdicts are OCaml's: today's
/// checker does not expand it and refuses all of them (10.16).
#[test]
fn an_argument_is_compared_expanded() {
    let library = Library::new(&EXPANSIONS);
    let mut worker = library.worker();
    for (accepted, program) in [
        (
            true,
            "type rec t<'p> = Abb.drop<int, t<Abb.first<'p, int>>>",
        ),
        (
            false,
            "type rec t<'p> = Abb.drop<int, t<Abb.first<int, 'p>>>",
        ),
        (
            true,
            "type rec t<'p> = Abb.drop<int, t<Abb.second<int, 'p>>>",
        ),
        (
            false,
            "type rec t<'p> = Abb.drop<int, t<Abb.second<'p, int>>>",
        ),
        (
            true,
            "type rec t<'p> = Abb.drop<int, t<Way.A.second<int, Way.A.first<'p, int>>>>",
        ),
        (
            true,
            "type rec t<'p, 'q> = Abb.drop<int, t<Abb.first<'p, 'q>, Abb.second<'p, 'q>>>",
        ),
        (
            false,
            "type rec t<'p, 'q> = Abb.drop<int, t<Abb.second<'p, 'q>, Abb.first<'p, 'q>>>",
        ),
        (
            true,
            "type rec t<'p> = Abb.drop<int, u<Way.A.first<'p, int>>> and u<'q> = Abb.drop<int, t<'q>>",
        ),
        (false, "type rec t<'p> = Abb.drop<int, t<Abb.box<'p, int>>>"),
    ] {
        match (accepted, worker.judge(program)) {
            (true, Verdict::Accepted(_)) | (false, Verdict::Rejected) => {}
            (_, verdict) => panic!("{program}: {verdict:?}"),
        }
    }
}

/// `include Base` publishes the types with a manifest and the module `Sub` as
/// an alias of `Base.Sub` (`strengthen_decl`, compiler/ml/mtype.ml:93-97), so
/// `Reex.Sub.t` is a path of `Base.Sub.t` in [`NAMED`] and `Reex.t` is a type
/// of its own.
#[test]
fn an_include_aliases_the_modules() {
    let library = Library::new(&LIBRARY);
    let (_, reex) = library
        .segments
        .iter()
        .find(|(name, _)| name == "Reex")
        .unwrap();
    let modules = reex
        .items
        .iter()
        .filter(|item| item.kind == ExportKind::Module);
    let modules: Vec<_> = modules
        .map(|item| {
            let row = reex.signature.modules[item.payload as usize];
            let alias = matches!(
                reex.signature.module_types[row.module_type as usize],
                ModuleTypeRow::Alias { .. }
            );
            (reex.text(item.name), alias)
        })
        .collect();
    assert_eq!(modules, [("Sub", true)]);
    assert!(
        reex.type_declarations
            .iter()
            .all(|decl| decl.manifest != NONE)
    );
}

/// Every path of the library as its declaration's own.
fn without_alias_paths(mut group: Group) -> Group {
    fn own(ty: &mut T) {
        if let T::Named(path, _) = ty {
            let named = NAMED.iter().find(|named| named.paths.contains(path));
            *path = named.expect("a path of the table").paths[0];
        }
        parts(ty).into_iter().for_each(own);
    }
    for decl in &mut group.0 {
        types_of(&mut decl.body).into_iter().for_each(own);
    }
    group
}

/// [`generate_named`] with no path through a module alias.
#[test]
fn units_without_alias_paths_agree() {
    let tally = judge_seeds(0..2_600, &|seed| without_alias_paths(generate_named(seed)));
    println!("{tally:?}");
    assert_eq!(tally.judged(), 2_600);
}

/// One worker judges every seed, so the reset between units is judged too.
#[test]
fn units_over_the_library_agree() {
    let tally = judge_seeds(0..2_600, &generate_named);
    println!("{tally:?}");
    assert_eq!(tally.judged(), 2_600);
}

#[test]
fn faulty_units_over_the_library_are_refused() {
    let tally = judge_seeds(0..450, &generate_named_fault);
    assert_eq!((tally.refused, tally.judged()), (450, 450));
}

// ---------------------------------------------------------------------------
// Paths that name nothing, and what declines.
// ---------------------------------------------------------------------------

/// [`LIBRARY`], and units whose dependency is gone: `Dep` was compiled
/// against `Gone` and `Less`, which today have no interface and no `Sub`.
fn broken_library() -> Library {
    let mut units = LIBRARY.to_vec();
    units.push((
        "Gone",
        "type t = int\nmodule Sub = {\n  type s = string\n}\n",
    ));
    units.push((
        "Less",
        "type t = int\nmodule Sub = {\n  type s = string\n}\ntype u = int\n",
    ));
    units.push((
        "Dep",
        "module N = Gone\nmodule D = Gone.Sub\nmodule L = Less.Sub\n\
         module Inner = {\n  module K = Gone\n}\n\
         type viaGone = Gone.t\ntype viaLess = Less.u\ntype pack = module(Fun.S)\n",
    ));
    let mut library = Library::new(&units);
    library.segments.retain(|(name, _)| name != "Gone");
    let less = Library::new(&[("Less", "type t = int\n")])
        .segments
        .remove(0);
    let at = library.segments.iter().position(|(name, _)| name == "Less");
    library.segments[at.unwrap()] = less;
    library
}

/// The text of the source at a location of an arena.
pub(super) fn text_at<'a>(arena: &ParseArena, text: &'a str, loc: u32) -> &'a str {
    let (start, end) = (arena.loc_start(LocIdx(loc)), arena.loc_end(LocIdx(loc)));
    &text[start.cnum as usize..end.cnum as usize]
}

/// `narrow_unbound_lid_error` (compiler/ml/typetexp.ml:65-85): the kind, the
/// component it is about, and the location, which is the whole path's. The
/// OCaml compiler reports, in this order: "The module or file .. can't be
/// found" with the path up to the component; "This type constructor .. can't
/// be found"; "The module F is a functor, not a structure"; "The module Dep.N
/// is an alias for module Gone, which is missing" (the prefix named is the
/// component's: `Dep.N` of `Dep.N.M.t`).
#[test]
fn a_path_that_names_nothing_says_which_component() {
    use PathErrorKind::{Functor, MissingAlias, RecursiveModule, Unbound, UnboundModule};
    let library = broken_library();
    let mut worker = library.worker();
    for (path, kind, component) in [
        ("Nowhere.t", UnboundModule, 0),
        ("Nowhere.M.t", UnboundModule, 0),
        ("Base.Nope.t", UnboundModule, 1),
        ("Base.Nope.M.t", UnboundModule, 1),
        ("Mid.B.Sub.Nope.t", UnboundModule, 3),
        ("nope", Unbound, 0),
        ("Base.nope", Unbound, 1),
        ("Mid.B.Sub.nope", Unbound, 3),
        // A constructor is no type.
        ("Base.Sub.point", Unbound, 2),
        ("Fun.F.t", Functor, 1),
        ("Fun.F.M.t", Functor, 1),
        ("Dep.N.t", MissingAlias, 1),
        ("Dep.N.M.t", MissingAlias, 1),
        ("Dep.D.s", MissingAlias, 1),
        ("Dep.L.s", MissingAlias, 1),
        ("Dep.Inner.K.t", MissingAlias, 2),
        ("R.t", RecursiveModule, 0),
        ("R.C.D.t", RecursiveModule, 0),
    ] {
        let text = format!("type before = Base.t\ntype a = array<{path}>\n");
        worker.scopes.enter();
        // A module of a recursive group whose module types are being
        // approximated (`module rec A: module type of {type t = R.t} ..`).
        let r = Key::new(worker.scopes.names.intern("R"), Namespace::Module);
        let binder = worker
            .scopes
            .binders
            .push(r, RECURSIVE_MODULE, NONE, BinderKind::Module);
        worker.scopes.bind(binder);
        let (result, arena) = worker.check_with_arena(&text);
        assert_eq!(result, Err(Stop::Error), "{path}");
        let unbound = worker.st.unbound.expect(path);
        assert_eq!(
            (unbound.error.kind, unbound.error.component),
            (kind, component),
            "{path}"
        );
        assert_eq!(text_at(&arena, &text, unbound.loc), path);
        worker.reset();
        assert_eq!(worker.st.unbound, None);
    }
}

/// Units `U0`, `U1`, ... of which each names the module `N` of the next as its
/// own `N`, and the last that of `U{back}`: an interface that was replaced
/// after the units above it were compiled. `back` is `None` for a last unit
/// with a structure.
fn chain_of_units(count: usize, back: Option<usize>) -> Vec<(String, Arc<Segment>)> {
    let alias = |next: usize| format!("module N = U{next}.N\n");
    let mut texts = vec![(
        format!("U{}", count - 1),
        "module N = {\n  type t = int\n}\n".to_string(),
    )];
    texts.extend(
        (0..count - 1)
            .rev()
            .map(|at| (format!("U{at}"), alias(at + 1))),
    );
    // Compiled when `U{back}` was still a structure of its own.
    let texts: Vec<_> = texts
        .iter()
        .map(|(name, text)| (&**name, &**text))
        .collect();
    let mut segments = Library::new(&texts).segments;
    if let Some(back) = back {
        let target = format!("U{back}");
        let last = Library::new(&[
            (&target, "module N = {\n  type t = int\n}\n"),
            ("Last", &alias(back)),
        ]);
        segments[0].1 = last.segments[1].1.clone();
    }
    segments
}

/// An alias that comes back to itself names no module: of itself, of a ring,
/// and entered from outside the ring. A chain as long is followed to its end.
/// OCaml's `normalize_path` (compiler/ml/env.ml:854-880) does not end on one.
#[test]
fn an_alias_that_comes_back_to_itself_is_missing() {
    let steps_of = |count: usize, back: Option<usize>| {
        let mut worker = NewSide::new();
        worker.units.list = chain_of_units(count, back);
        let text = "type a = U0.N.t\n";
        let steps = steps::scope(|| match back {
            None => worker.check_only(text),
            Some(_) => assert_eq!(worker.check(text), Err(Stop::Error), "{count}, {back:?}"),
        });
        if back.is_some() {
            let error = worker.st.unbound.expect("the path's error").error;
            assert_eq!(
                (error.kind, error.component),
                (PathErrorKind::MissingAlias, 1),
                "{count}, {back:?}"
            );
        }
        steps
    };
    for (count, back) in [
        (1, 0),
        (2, 0),
        (3, 0),
        (7, 0),
        (2, 1),
        (9, 5),
        (9, 8),
        (20, 3),
    ] {
        steps_of(count, Some(back));
    }
    // Eleven steps a unit: loading its interface, two of its names, and the alias. A
    // ring is found within three rounds.
    let (small, large) = (steps_of(20, None), steps_of(200, None));
    assert!(large - small <= 11 * 180, "{small}, {large}");
    let ring = steps_of(200, Some(0));
    assert!(ring <= 4 * large, "{ring}, {large}");
}

/// An error that is no path's has no row, also after one that was.
#[test]
fn another_error_has_no_path() {
    let library = Library::new(&LIBRARY);
    let mut worker = library.worker();
    assert_eq!(worker.judge("type a = Base.nope"), Verdict::Rejected);
    assert_eq!(worker.check("type a = Base.box"), Err(Stop::Error));
    assert_eq!(worker.st.unbound, None);
}

#[test]
fn what_declines_has_its_name() {
    let library = broken_library();
    let mut worker = library.worker();
    for (path, reason) in [
        // `module A: S`: the members are the module type's.
        ("Fun.A.t", Declined::AbstractModule),
        ("Dep.pack", Declined::PackageType),
        ("Dep.viaGone", Declined::MissingType),
        ("Dep.viaLess", Declined::MissingType),
    ] {
        let text = format!("type a = {path}\n");
        assert_eq!(worker.judge(&text), Verdict::Declined(reason), "{path}");
    }
    assert!(matches!(
        worker.judge("type a = Base.t"),
        Verdict::Accepted(_)
    ));
}

/// A module of this unit with the type `t`, and an alias of it.
#[test]
fn a_type_of_the_unit_through_an_alias_declines() {
    let mut worker = NewSide::new();
    let judge = |worker: &mut NewSide, path: &str| {
        worker.scopes.enter();
        let scopes = &mut worker.scopes;
        let int = Key::new(scopes.names.intern("int"), Namespace::Type);
        let int = scopes.find(int);
        let ResolvedKind::Binder(int) = int.unwrap().item.kind() else {
            panic!("a predefined type")
        };
        let t = Key::new(scopes.names.intern("t"), Namespace::Type);
        let own = scopes.binders.push(
            t,
            scopes.binders.payload[int.0 as usize],
            NONE,
            BinderKind::Type,
        );
        let table = scopes.table_from(&[(t, own)]);
        let m = Key::new(scopes.names.intern("M"), Namespace::Module);
        let module = scopes.binders.push(m, table.0, NONE, BinderKind::Module);
        scopes.bind(module);
        let n = Key::new(scopes.names.intern("N"), Namespace::Module);
        let alias = Resolved::binder(module).0;
        let alias = scopes.binders.push(n, alias, NONE, BinderKind::ModuleAlias);
        scopes.bind(alias);
        worker.judge(&format!("type a = {path}\n"))
    };
    assert!(matches!(judge(&mut worker, "M.t"), Verdict::Accepted(_)));
    assert_eq!(
        judge(&mut worker, "N.t"),
        Verdict::Declined(Declined::AliasedLocalType)
    );
}

/// `check_deprecated` at `lid.loc` (compiler/ml/typetexp.ml:98-107): of each
/// module on the way and of the type, where the type is USED; the types its
/// manifest names are nobody's use here.
#[test]
fn a_deprecated_type_warns_where_it_is_used() {
    let library = Library::new(&[(
        "Old",
        "@deprecated(\"d\") type d = int\ntype viaD = d\n@deprecated(\"m\")\nmodule Dm = {\n  type t = int\n}\n",
    )]);
    let mut worker = library.worker();
    let text = "type a = (Old.Dm.t, array<Old.d>)\ntype b = Old.viaD\ntype c = Old.d\n";
    let (result, arena) = worker.check_with_arena(text);
    assert!(result.is_ok());
    let warnings = &worker.scopes.warnings;
    let warnings: Vec<_> = warnings
        .iter()
        .map(|warning| (warning.kind, text_at(&arena, text, warning.loc)))
        .collect();
    let deprecated = WarningKind::Deprecated;
    assert_eq!(
        warnings,
        [
            (deprecated, "Old.Dm.t"),
            (deprecated, "Old.d"),
            (deprecated, "Old.d")
        ]
    );
    assert!(worker.scopes.warnings[2].loc > worker.scopes.warnings[1].loc);
    // A path that fails reports the modules before the failing component, once
    // (`lookup_module_descr`, compiler/ml/env.ml:1106-1109, reports as it
    // goes; `narrow_unbound_lid_error` looks up without a location).
    for path in ["Old.Dm.nope", "Old.Dm.X.t"] {
        worker.reset();
        worker.scopes.enter();
        let text = format!("type a = {path}\n");
        let (result, arena) = worker.check_with_arena(&text);
        assert_eq!(result, Err(Stop::Error), "{path}");
        let warnings = &worker.scopes.warnings;
        assert_eq!(warnings.len(), 1, "{path}");
        assert_eq!(warnings[0].kind, WarningKind::Deprecated);
        assert_eq!(text_at(&arena, &text, warnings[0].loc), path);
    }
}

// ---------------------------------------------------------------------------
// The rows.
// ---------------------------------------------------------------------------

/// The rows a unit entered, in order: the path, `=` for a declaration row,
/// `>` for an alias of one, `:` for a spelling with a manifest of its own.
fn rows_of(worker: &mut NewSide, text: &str) -> Vec<String> {
    worker.scopes.enter();
    worker
        .check(text)
        .unwrap_or_else(|stop| panic!("{stop:?} {text}"));
    let rows = worker.st.foreign.rows.clone();
    let rows = rows.iter().map(|row| {
        let flags = worker.c.types.info(row.type_index).flags;
        let mark = match (row.instance, flags & ALIAS) {
            (NONE, 0) => '=',
            (NONE, _) => panic!("a declaration row is no alias"),
            (_, 0) => ':',
            _ => '>',
        };
        format!("{mark}{}", worker.foreign_path(row.type_index))
    });
    let rows = rows.collect();
    worker.reset();
    rows
}

/// One row a declaration however it is reached, one a spelling however it is
/// reached: written, or in a manifest.
#[test]
fn a_declaration_and_a_spelling_have_one_row() {
    let library = Library::new(&LIBRARY);
    let mut worker = library.worker();
    for (text, rows) in [
        (
            "type a = (Base.t, Base.t)\ntype b = Base.t",
            &["=Base.t"][..],
        ),
        // The declaration first, whatever comes first in the text.
        (
            "type a = (Mid.B.t, Base.t, Mid.B.t)",
            &["=Base.t", ">Mid.B.t"],
        ),
        (
            "type a = (Base.t, Mid.B.t, Top.M.B.t, Mid.B.t)",
            &["=Base.t", ">Mid.B.t", ">Top.M.B.t"],
        ),
        // A re-export is a declaration of its own, whose manifest names the other.
        ("type a = Reex.t", &["=Reex.t", "=Base.t"]),
        ("type a = (Base.t, Reex.t, Base.t)", &["=Base.t", "=Reex.t"]),
        // A manifest names `Mid.B.Sub.t`, and then the text.
        (
            "type a = Mid.both<int>\ntype b = Mid.B.Sub.t",
            &["=Mid.both", ":Mid.B.pair", ":Mid.B.Sub.t"],
        ),
        (
            "type b = Mid.B.Sub.t\ntype a = Mid.both<int>",
            &[":Mid.B.Sub.t", "=Mid.both", ":Mid.B.pair"],
        ),
        // Two aliases of one module are two spellings of one declaration.
        (
            "type a = (Mid.D.d<int>, Far.N.D.d<int>, Base.Sub.Deep.d<int>)",
            &["=Base.Sub.Deep.d", ">Mid.D.d", ">Far.N.D.d"],
        ),
        // `prefix_idents`: what the signature declares has the route before
        // it, what an outer one declares its own path.
        (
            "type a = Far.S.near<int>",
            &[":Far.S.near", ":Far.S.t", ":Far.S.s", "=Base.box"],
        ),
        // A chain of three units.
        ("type a = Top.t", &["=Top.t", "=Mid.t", "=Base.t"]),
        // A private abbreviation is an alias of the declaration, which is
        // public; the declaration's manifest stays private.
        ("type a = Mid.B.hidden", &["=Base.hidden", ">Mid.B.hidden"]),
    ] {
        assert_eq!(rows_of(&mut worker, text), rows, "{text}");
    }
}

/// `open Top.M`: a name found through the open has the opened path before it.
#[test]
fn a_name_from_an_open_has_the_opened_path() {
    let library = Library::new(&LIBRARY);
    let mut worker = library.worker();
    for (opened, text, rows) in [
        (
            "Top.M",
            "type a = both<int>",
            &[":Top.M.both", ":Top.M.B.pair", ":Top.M.B.Sub.t"][..],
        ),
        ("Top.M", "type a = B.t", &["=Base.t", ">Top.M.B.t"]),
        ("Top.M", "type a = (t, Top.M.t)", &[":Top.M.t", "=Base.t"]),
        // The path opened has no alias.
        (
            "Mid",
            "type a = (t, Mid.t, B.t)",
            &["=Mid.t", "=Base.t", ">Mid.B.t"],
        ),
    ] {
        worker.scopes.enter();
        worker.open(opened);
        assert_eq!(rows_of(&mut worker, text), rows, "{opened}: {text}");
    }
}

/// What reads a row without expanding the type sees the declaration through
/// the alias, as `Env.find_type` does: one line each for `is_contractive`
/// (compiler/ml/ctype.ml:1371-1375), the variance of `occur_univar`,
/// `univars_escape` and `subtype`, `Variance.Inj` of `mcomp` and `unify3`,
/// the parameters that are no variable, the arity and `type_immediate`.
#[test]
fn the_readers_of_an_alias_see_its_declaration() {
    let library = Library::new(&LIBRARY);
    let mut worker = library.worker();
    worker.scopes.enter();
    let text = "type a = (Mid.B.point, Mid.B.t, Mid.B.hidden, Mid.B.tree<int>, Mid.B.cell<int>, \
                Mid.B.box<int>, Mid.B.sealed<int>, Base.drop<int, int>)";
    worker.check(text).unwrap();
    let types = &worker.c.types;
    let mut aliases = 0;
    for row in &worker.st.foreign.rows {
        let alias = types.info(row.type_index);
        if row.instance == NONE {
            continue;
        }
        aliases += 1;
        let name = worker.foreign_path(row.type_index);
        assert_eq!(alias.flags & !(ALIAS | DATATYPE), 0, "{name}");
        let of = types.info(alias.manifest);
        let datatype = matches!(name.as_str(), "Mid.B.point" | "Mid.B.tree" | "Mid.B.cell");
        assert_eq!(TypeTable::contractive(alias), datatype, "{name}");
        assert_eq!(
            (alias.arity, alias.reserved),
            (of.arity, of.reserved),
            "{name}"
        );
        for at in 0..u32::from(of.arity) {
            let (a, b) = (row.type_index, alias.manifest);
            assert_eq!(types.may_occur(a, at), types.may_occur(b, at), "{name}");
            assert!(types.upper(a, at).is_some(), "{name}");
            assert_eq!(types.upper(a, at), types.upper(b, at), "{name}");
            assert_eq!(types.injective(a, at), types.injective(b, at), "{name}");
            assert_eq!(types.constrained(a, at), types.constrained(b, at), "{name}");
        }
    }
    assert_eq!(aliases, 7);
    // `tree` is covariant and `cell` is not: the reads above tell them apart.
    let find = |path: &str| {
        let rows = &worker.st.foreign.rows;
        let mut rows = rows.iter().map(|row| row.type_index);
        rows.find(|&index| worker.foreign_path(index) == path)
            .unwrap()
    };
    // What the declarations themselves say, not only that both rows agree.
    for (path, immediate) in [
        ("Mid.B.hidden", true),
        ("Mid.B.t", false),
        ("Mid.B.point", false),
        ("Mid.B.sealed", false),
    ] {
        let info = types.info(find(path));
        assert_eq!(info.reserved & IMMEDIATE_TYPE != 0, immediate, "{path}");
        let declaration = types.info(info.manifest);
        assert_eq!(
            declaration.reserved & IMMEDIATE_TYPE != 0,
            immediate,
            "{path}"
        );
    }
    for (path, at, injective) in [
        ("Mid.B.tree", 0, true),
        ("Mid.B.cell", 0, true),
        ("Mid.B.box", 0, false),
        ("Base.drop", 0, true),
        ("Base.drop", 1, false),
    ] {
        assert_eq!(types.injective(find(path), at), injective, "{path} {at}");
    }
    assert_eq!(types.upper(find("Mid.B.tree"), 0), Some((true, false)));
    assert_eq!(types.upper(find("Mid.B.cell"), 0), Some((true, true)));
}

/// `expand::INHERITS` of an abbreviation whose body has a constructor with
/// arguments that is a spelling; not of one whose constructors do not expand.
#[test]
fn a_spelling_in_a_body_inherits() {
    let library = Library::new(&LIBRARY);
    let mut worker = library.worker();
    worker.scopes.enter();
    worker
        .check("type a = (Mid.Inner.u<int>, Base.Sub.s<int>)")
        .unwrap();
    let inherits = |path: &str| {
        let row = worker.st.foreign.rows.iter();
        let mut row = row.filter(|row| worker.foreign_path(row.type_index) == path);
        worker.c.types.info(row.next().unwrap().type_index).flags & INHERITS != 0
    };
    assert!(inherits("Mid.Inner.u"));
    assert!(!inherits("Base.Sub.s"));
}

/// The segments of a library whose modules nest deeper than today's checker,
/// which recurses, compiles on the 2 MB of a test. What is judged with them
/// runs on those.
fn segments_on_a_large_stack(units: &[(&str, &str)]) -> Vec<(String, Arc<Segment>)> {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(256 * 1024 * 1024)
            .spawn_scoped(scope, || Library::new(units).segments)
            .unwrap()
            .join()
            .unwrap()
    })
}

/// A published functor application, and an alias with more components waiting
/// than `Scopes::module_shape` keeps.
#[test]
fn applications_and_long_aliases_decline() {
    let deep = |n: usize| {
        let open: String = (0..n).map(|at| format!("module M{at} = {{\n")).collect();
        format!("{open}type t = int\n{}", "}\n".repeat(n))
    };
    let path = |n: usize| (0..n).map(|at| format!(".M{at}")).collect::<String>();
    let aliases = format!(
        "module Short = Deep{}\nmodule Long = Deep{}\n",
        path(12),
        path(20)
    );
    let segments = segments_on_a_large_stack(&[
        ("Deep", &deep(20)),
        ("Alias", &aliases),
        (
            "Apply",
            "module type S = {\n  type t\n}\nmodule F = (X: S): S => {\n  type t = X.t\n}\n\
             module I = {\n  type t = int\n}\nmodule Of = F(I)\n",
        ),
    ]);
    let mut worker = NewSide::new();
    worker.units.list = segments;
    assert_eq!(
        worker.judge("type a = Alias.Long.t"),
        Verdict::Declined(Declined::ModulePath)
    );
    let short = format!(
        "type a = Alias.Short{}.t",
        (12..20).map(|at| format!(".M{at}")).collect::<String>()
    );
    assert!(matches!(worker.judge(&short), Verdict::Accepted(_)));
    assert_eq!(
        worker.judge("type a = Apply.Of.t"),
        Verdict::Declined(Declined::FunctorApplication)
    );
}

// ---------------------------------------------------------------------------
// Cost.
// ---------------------------------------------------------------------------

/// The steps of a unit on a worker that has named a type of each unit of the
/// library before: a member table is imported once a worker, n steps for n
/// members (`Scopes::import_table`), and that is not the unit's cost.
fn steps_after(library: &[(String, Arc<Segment>)], before: &str, text: &str) -> u64 {
    let mut worker = NewSide::new();
    worker.units.list = library.to_vec();
    worker.scopes.enter();
    worker.check_only(before);
    worker.w.groups.clear();
    worker.reset();
    worker.scopes.enter();
    steps::scope(|| worker.check_only(text))
}

fn assert_linear(shape: &str, per_element: u64, steps_at: impl Fn(usize) -> u64) {
    let (small, large) = (steps_at(1_000), steps_at(10_000));
    println!("{shape}: {small} steps at 1,000, {large} at 10,000");
    assert!(small >= 1_000, "{shape}: {small} steps at 1,000");
    // Linear, but for one search an element: in a table ten times as long it
    // is at most 4 comparisons more.
    assert!(
        large <= 10 * small + 4 * 10_000,
        "{shape}: {small}, then {large}"
    );
    assert!(
        large <= per_element * 10_000 + 200,
        "{shape}: {large} steps at 10,000"
    );
}

fn tuple_of(n: usize, element: impl Fn(usize) -> String) -> String {
    let elements: Vec<String> = (0..n).map(element).collect();
    format!("type a = ({})\n", elements.join(", "))
}

#[test]
fn uses_of_one_type_are_linear() {
    let library = Library::new(&LIBRARY);
    for path in ["Base.t", "Mid.B.t", "Top.M.B.Sub.Deep.d<int>"] {
        assert_linear(path, 80, |n| {
            steps_after(
                &library.segments,
                "type a = Top.M.B.Sub.Deep.d<int>",
                &tuple_of(n, |_| path.into()),
            )
        });
    }
}

/// The body of a type of [`segment_of_types`].
enum Of {
    Int,
    /// The type before it.
    Previous,
    /// A type of another unit.
    Other(&'static str, String),
}

/// What today's checker publishes for `type c0 = ..`, `type c1 = ..`, one of
/// each body; with `arity` 1 for `type c0<'a> = ..`, where a body that is a type
/// before it has `'a` as its argument. It takes minutes to compile a chain of 2,000;
/// [`a_built_segment_is_a_compiled_one`] compares short ones.
fn segment_of_types(unit: &str, arity: u16, bodies: &[Of]) -> Arc<Segment> {
    assert!(arity < 2);
    let mut texts = vec!["int".to_string(), unit.to_string()];
    let ident = |name: u32, stamp: i32, scope: u32| IdentRow {
        name,
        stamp,
        flags: 0,
        scope,
    };
    let mut identifiers = vec![ident(0, 1, NONE), ident(1, 0, UNIT_SCOPE)];
    let mut paths = vec![PathRow::Ident(0), PathRow::Ident(1)];
    let mut push_path = |row: PathRow| {
        paths.push(row);
        paths.len() as u32 - 1
    };
    let dot = |parent: u32, name: u32| PathRow::Dot {
        parent,
        name,
        position: -1,
    };
    let empty = Range { start: 0, len: 0 };
    let mut last_name = NONE;
    let mut segment = Segment::default();
    let (mut nodes, mut decls, mut items, mut ordered) = (vec![], vec![], vec![], vec![]);
    let (mut lists, mut roots, mut templates, mut pools) = (vec![], vec![], vec![], vec![]);
    let relative = |node: u32| Ty(1 << 30 | node);
    let node = |head: u32, a: u32, b: u32| Node {
        head,
        level: GENERIC,
        a,
        b,
    };
    for (at, body) in bodies.iter().enumerate() {
        let index = at as u32;
        let name = texts.len() as u32;
        texts.push(format!("c{at}"));
        let previous = std::mem::replace(&mut last_name, name);
        let path = match body {
            Of::Int => 0,
            Of::Previous => push_path(dot(1, previous)),
            Of::Other(unit, member) => {
                let string = texts.len() as u32;
                texts.extend([unit.to_string(), member.clone()]);
                identifiers.push(ident(string, 0, NONE));
                let unit = push_path(PathRow::Ident(identifiers.len() as u32 - 1));
                push_path(dot(unit, string + 1))
            }
        };
        let (first_node, first_list) = (nodes.len() as u32, lists.len() as u32);
        let first_root = roots.len() as u32;
        if arity == 0 {
            nodes.push(node(CONSTR, path, 0));
            lists.push(Ty(NONE));
            roots.push(relative(0));
        } else {
            // Two roots are a tuple, node 0 (bridge/from_old.rs, "Schemes"). A
            // variable has its name, here none, in the level field.
            let argument = matches!(body, Of::Previous);
            nodes.push(node(TUPLE | 2 << 8, 0, 0));
            nodes.push(Node {
                level: NONE,
                ..node(VAR, NONE, 0)
            });
            nodes.push(node(CONSTR | u32::from(argument) << 8, path, 2));
            lists.extend([relative(1), relative(2), Ty(NONE)]);
            lists.extend(argument.then_some(relative(1)));
            roots.extend([relative(1), relative(2)]);
        }
        templates.push(Template {
            nodes: first_node,
            node_len: nodes.len() as u32 - first_node,
            pools: index,
            list_len: lists.len() as u32 - first_list,
        });
        pools.push(TemplatePools {
            lists: first_list,
            params: 0,
            param_len: 0,
            externals: 0,
            external_len: 0,
        });
        identifiers.push(ident(name, 1001 + at as i32, index));
        ordered.push(SignatureItemRow {
            ident: identifiers.len() as u32 - 1,
            declaration: index,
            kind: SignatureKind::Type,
            status: ItemStatus::Recursive(RecStatus::Not),
        });
        decls.push(TypeDecl {
            kind: DeclarationKind::Abstract,
            flags: 18,
            arity,
            params: first_root,
            manifest: first_root + u32::from(arity),
            members: 0,
            member_len: 0,
            path: push_path(PathRow::Ident(identifiers.len() as u32 - 1)),
            loc: 0,
            variance: index * u32::from(arity),
        });
        items.push(ExportItem {
            name,
            payload: index,
            kind: ExportKind::Type,
        });
    }
    let count = bodies.len() as u32;
    segment.templates = templates.into();
    segment.template_pools = pools.into();
    segment.template_nodes = nodes.into();
    segment.template_lists = lists.into();
    segment.type_declarations = decls.into();
    segment.items = items.into();
    let all = Range {
        start: 0,
        len: count,
    };
    segment.children = Box::new([ChildTable {
        start: 0,
        len: count,
    }]);
    let mut bytes = Vec::new();
    let pools = &mut segment.signature;
    pools.strings = texts
        .iter()
        .map(|text| {
            let start = bytes.len() as u32;
            bytes.extend_from_slice(text.as_bytes());
            Range {
                start,
                len: text.len() as u32,
            }
        })
        .collect();
    pools.bytes = bytes.into();
    pools.identifiers = identifiers.into();
    pools.paths = paths.into();
    pools.ordered_items = ordered.into();
    pools.signatures = Box::new([all]);
    pools.roots = roots
        .iter()
        .enumerate()
        .map(|(at, &ty)| SchemeRoot {
            template: at as u32 / (u32::from(arity) + 1),
            ty,
        })
        .collect();
    // No body uses its parameter: every chain ends in a type without one.
    pools.variance = vec![0; bodies.len() * usize::from(arity)].into();
    let details = TypeDetailsRow {
        parameter_roots: empty,
        variance: empty,
        attributes: empty,
        inlined_records: empty,
        representation: NONE,
        shape: 0,
        newtype_level: NONE,
        scope_level: NONE,
    };
    pools.type_details = vec![details; bodies.len()].into();
    Arc::new(segment)
}

/// `Wide` with n types that are `int`, a chain of n through `ChainA` and
/// `ChainB`, and an alias of each unit in `Routes`.
fn wide_library(n: usize, aliases: &[(String, Arc<Segment>)]) -> Vec<(String, Arc<Segment>)> {
    let chain = |first: Of| {
        let rest = (1..n / 2).map(|_| Of::Previous);
        std::iter::once(first).chain(rest).collect::<Vec<_>>()
    };
    let wide: Vec<Of> = (0..n).map(|_| Of::Int).collect();
    let last = format!("c{}", n / 2 - 1);
    let mut library = vec![
        ("Wide".to_string(), segment_of_types("Wide", 0, &wide)),
        (
            "ChainA".to_string(),
            segment_of_types("ChainA", 0, &chain(Of::Int)),
        ),
        (
            "ChainB".to_string(),
            segment_of_types("ChainB", 0, &chain(Of::Other("ChainA", last))),
        ),
    ];
    library.extend_from_slice(aliases);
    library
}

/// `Args.c0<'a> = int` and n - 1 types after it, each the one before it at
/// `'a`; and `Way.A`, an alias of `Args`.
fn argument_chain(n: usize) -> Vec<(String, Arc<Segment>)> {
    let bodies: Vec<Of> = std::iter::once(Of::Int)
        .chain((1..n).map(|_| Of::Previous))
        .collect();
    let mut library = Library::new(&[
        ("Args", "type c0<'a> = int\n"),
        ("Way", "module A = Args\n"),
    ])
    .segments;
    library[0].1 = segment_of_types("Args", 1, &bodies);
    library
}

/// The segment `Routes` of [`wide_library`].
fn routes() -> Vec<(String, Arc<Segment>)> {
    let library = Library::new(&[
        ("Wide", "type c0 = int\n"),
        ("ChainA", "type c0 = int\n"),
        ("ChainB", "type c0 = int\n"),
        (
            "Routes",
            "module W = Wide\nmodule A = ChainA\nmodule B = ChainB\n",
        ),
    ]);
    library.segments[3..].to_vec()
}

const BEFORE: &str = "type a = (Wide.c0, ChainA.c0, ChainB.c0, Routes.W.c0, Routes.B.c0)";

/// [`segment_of_types`] is what today's checker publishes, as far as a type is
/// entered: the same rows and the same steps.
#[test]
fn a_built_segment_is_a_compiled_one() {
    let types = |first: &str, n: usize| {
        let rest = (1..n).map(|at| format!("type c{at} = c{}\n", at - 1));
        format!("type c0 = {first}\n{}", rest.collect::<String>())
    };
    let wide: String = (0..12).map(|at| format!("type c{at} = int\n")).collect();
    let compiled = Library::new(&[
        ("Wide", &wide),
        ("ChainA", &types("int", 6)),
        ("ChainB", &types("ChainA.c5", 6)),
    ]);
    let mut compiled = compiled.segments;
    compiled.extend(routes());
    let built = wide_library(12, &routes());
    for text in [
        "type a = (Wide.c3, Routes.W.c3, Wide.c11)",
        "type a = (ChainB.c5 as 'x, int as 'x)",
        "type a = (Routes.B.c5 as 'x, ChainA.c2 as 'x)",
    ] {
        let [first, second] = [&compiled, &built].map(|library| {
            let mut worker = NewSide::new();
            worker.units.list = library.clone();
            (
                rows_of(&mut worker, text),
                steps_after(library, BEFORE, text),
            )
        });
        assert_eq!(first, second, "{text}");
    }
    let rest = (1..6).map(|at| format!("type c{at}<'a> = c{}<'a>\n", at - 1));
    let args = format!("type c0<'a> = int\n{}", rest.collect::<String>());
    let compiled = Library::new(&[("Args", &args), ("Way", "module A = Args\n")]).segments;
    let built = argument_chain(6);
    for text in [
        "type a = (Args.c5<string>, Way.A.c3<int>)",
        "type a = (Way.A.c5<string> as 'x, int as 'x)",
    ] {
        let [first, second] = [&compiled, &built].map(|library| {
            let mut worker = NewSide::new();
            worker.units.list = library.clone();
            let rows = rows_of(&mut worker, text);
            (rows, steps_after(library, "type a = Way.A.c0<int>", text))
        });
        assert_eq!(first, second, "{text}");
    }
    let [first, second] =
        [&compiled, &built].map(|library| library[0].1.signature.variance.clone());
    assert_eq!(first, second);
}

/// A chain whose every step passes its argument on. To name its last type
/// translates all of it, a step a type (`ForeignTypes::translate`), and the
/// checks of the next recursive group walk what it added
/// (`Decls::check_recursion`), which expands nothing.
///
/// PINS A QUADRATIC, in the expansion: each of n different abbreviations walks
/// the memo list of those above it, twice (`Checker::inherit`,
/// `Checker::inherited_expansion`; CHECKER_REWRITE 8.6), as OCaml's `find_repr`
/// and `find_expans` do (compiler/ml/ctype.ml:720, btype.ml:612).
#[test]
fn a_chain_that_passes_an_argument() {
    let libraries = [1_000, 10_000].map(|n| (n, argument_chain(n)));
    let steps = |n: usize, text: &str| {
        let library = &libraries.iter().find(|(size, _)| *size == n).unwrap().1;
        steps_after(library, "type a = Way.A.c0<int>", text)
    };
    for module in ["Args", "Way.A"] {
        let named = |n: usize| format!("type a = {module}.c{}<string>\n", n - 1);
        assert_linear(&format!("the name of a chain to {module}"), 200, |n| {
            steps(n, &named(n))
        });
        assert_linear(&format!("the facts of a chain to {module}"), 300, |n| {
            let next = "type rec b<'a> = array<c<'a>> and c<'a> = array<'a>\n";
            steps(n, &format!("{}{next}", named(n)))
        });
        let expanded = steps(
            1_000,
            &format!("type a = ({module}.c999<string> as 'x, int as 'x)\n"),
        );
        println!("a chain of 1,000 to {module} expanded: {expanded}");
        assert!((1_000_000..1_100_000).contains(&expanded), "{expanded}");
    }
}

#[test]
fn many_types_and_chains_are_linear() {
    let routes = routes();
    let libraries = [1_000, 10_000].map(|n| (n, wide_library(n, &routes)));
    let library = |n: usize| &libraries.iter().find(|(size, _)| *size == n).unwrap().1;
    for module in ["Wide", "Routes.W"] {
        assert_linear(&format!("types of {module} used once"), 100, |n| {
            let text = tuple_of(n, |at| format!("{module}.c{at}"));
            steps_after(library(n), BEFORE, &text)
        });
    }
    for module in ["ChainB", "Routes.B"] {
        for other in ["int", "ChainA.c3"] {
            assert_linear(&format!("a chain to {module} against {other}"), 100, |n| {
                let last = n / 2 - 1;
                let text = format!("type a = ({module}.c{last} as 'x, {other} as 'x)\n");
                steps_after(library(n), BEFORE, &text)
            });
        }
    }
    // One of n types: what it costs says nothing of n but the search in the
    // member table, one step a comparison.
    for path in ["Wide.c7", "Routes.W.c7"] {
        let steps =
            [1_000, 10_000].map(|n| steps_after(library(n), BEFORE, &format!("type a = {path}\n")));
        println!("one type of n, {path}: {steps:?}");
        assert!(
            steps[0] < 80 && steps[1] <= steps[0] + 4,
            "{path}: {steps:?}"
        );
    }
}

/// A type reached through n aliases of its unit, each used once and each used ten times: its
/// parameters are translated once a spelling, and only when a constraint makes one no
/// variable. A plain one costs the same whatever its constrained neighbour.
#[test]
fn parameters_are_translated_once_a_spelling() {
    let steps = |n: usize, uses: usize, path: &str, argument: &str| {
        let aliases: String = (0..n).map(|at| format!("module L{at} = Low\n")).collect();
        let library = Library::new(&[
            (
                "Low",
                "type base = A\ntype s<'a> constraint 'a = (base, base, base)\ntype p<'a> = P('a)",
            ),
            ("Mid", &aliases),
        ]);
        let text = tuple_of(n * uses, |at| format!("Mid.L{}.{path}<{argument}>", at % n));
        steps_after(&library.segments, "type a = (Low.base, Mid.L0.base)", &text)
    };
    let whole = "(Low.base, Low.base, Low.base)";
    for (path, argument) in [("s", whole), ("p", whole)] {
        let [small, large] = [100, 1_000].map(|n| steps(n, 1, path, argument));
        let ten = steps(100, 10, path, argument);
        println!("{path}: {small} at 100 spellings, {large} at 1,000; {ten} for ten uses of 100");
        // One search a component in a table ten times as long.
        assert!(
            large <= 10 * small + 8 * 1_000,
            "{path}: {small}, then {large}"
        );
        // Ten uses of a spelling cost less than ten spellings used once.
        assert!(
            ten < large,
            "{path}: {ten} for ten uses, {large} for ten spellings"
        );
    }
}

/// A path of n modules of this unit, plain and below an alias: the walk, the
/// uses and the spelling are each a step a component.
#[test]
fn a_path_of_n_components_is_linear() {
    let steps_at = |n: usize, root: &str| {
        let mut worker = NewSide::new();
        worker.scopes.enter();
        let scopes = &mut worker.scopes;
        let key = |scopes: &mut Scopes, name: &str, ns| Key::new(scopes.names.intern(name), ns);
        let t = key(scopes, "t", Namespace::Type);
        let type_ = scopes.binders.push(t, 0, NONE, BinderKind::Type);
        let mut table = scopes.table_from(&[(t, type_)]);
        for _ in 0..n {
            let m = key(scopes, "M", Namespace::Module);
            let module = scopes.binders.push(m, table.0, NONE, BinderKind::Module);
            table = scopes.table_from(&[(m, module)]);
        }
        let top = key(scopes, "Top", Namespace::Module);
        let module = scopes.binders.push(top, table.0, NONE, BinderKind::Module);
        scopes.bind(module);
        let alias = key(scopes, "Alias", Namespace::Module);
        let target = Resolved::binder(module).0;
        let alias = scopes
            .binders
            .push(alias, target, NONE, BinderKind::ModuleAlias);
        scopes.bind(alias);
        let mut arena = ParseArena::new();
        let mut path = Longident::Lident(arena.intern_string(root));
        for name in std::iter::repeat_n("M", n).chain(["t"]) {
            path = Longident::Ldot(Box::new(path), arena.intern_string(name));
        }
        let mut annot = worker.parts(&arena).1;
        let mut found = Ok((0, 0));
        let steps = steps::scope(|| found = annot.find_type(&path, 0));
        let expected = match root {
            "Top" => Ok((type_.0, 0)),
            _ => Err(Stop::Declined(Declined::AliasedLocalType)),
        };
        assert_eq!(found, expected);
        // Dropping a boxed path recurses.
        std::mem::forget(path);
        steps
    };
    assert_linear("a path", 8, |n| steps_at(n, "Top"));
    assert_linear("a path below an alias", 9, |n| steps_at(n, "Alias"));
}

// ---------------------------------------------------------------------------
// The reset.
// ---------------------------------------------------------------------------

/// A unit after any other finds nothing of it: the same rows, spellings and
/// nodes at the same places as in a new worker, whether the unit before was
/// accepted, refused, or declined in the middle of a closure.
#[test]
fn a_unit_that_names_types_leaves_nothing() {
    let library = broken_library();
    let state = |worker: &NewSide| {
        let foreign = &worker.st.foreign;
        let rows: Vec<String> = foreign
            .rows
            .iter()
            .map(|row| format!("{} {}", worker.foreign_path(row.type_index), row.type_index))
            .collect();
        (
            rows,
            foreign.live(),
            foreign.instances.instances.len(),
            super::r5a3_tests::state(worker),
        )
    };
    let second = "type a = (Top.M.both<int> as 'x, Base.pair<int, string> as 'x)\n\
                  type rec b<'p> = {x: Far.last<'p>, y: array<b<int>>} and c = Reex.tree<Mid.D.up<int>>\n";
    let mut new = library.worker();
    let start = state(&new);
    assert_eq!((start.1, start.2), (0, 0));
    new.check(second).unwrap();
    let expected = state(&new);
    assert!(expected.1 > 10 && expected.2 > 3);
    let mut worker = library.worker();
    for first in [
        second,
        "type z = (Base.t, Far.N.Inner.u<int>, Top.R.point)",
        "type z = (Mid.B.t as 'x, int as 'x)",
        "type z = (Far.last<int>, Base.nope)",
        "type z = (Far.last<int>, Dep.viaLess, Base.t)",
        "type rec z = (Top.turn<int, z>, Row.uo) and w = Base.t",
    ] {
        let _ = worker.check(first);
        assert!(worker.st.foreign.live() > 0, "{first}");
        worker.reset();
        assert_eq!(state(&worker), start, "{first}");
        worker.check(second).unwrap();
        assert_eq!(state(&worker), expected, "{first}");
        worker.reset();
    }
}

/// Types of another unit whose parameters are no distinct variables: an
/// abbreviation, a record, an abstract type, two parameters that are one, and
/// each through a module alias. OCaml gives the same verdicts to the units
/// over modules of the same names. (R5a-8)
#[test]
fn constrained_types_of_another_unit() {
    let library = Library::new(&[
        (
            "Con",
            "type k<'a> = int constraint 'a = array<'b>\n\
             type elem<'a> = 'b constraint 'a = array<'b>\n\
             type same<'a, 'b> = ('a as 'b)\n\
             type box<'a> = {v: 'a} constraint 'a = array<'b>\n\
             type abs<'a> constraint 'a = (int, 'b)\n\
             type far<'a> = array<elem<'a>> constraint 'a = array<array<'b>>\n",
        ),
        ("Use", "module M = Con\ntype two<'a> = M.elem<array<'a>>\n"),
    ]);
    let mut worker = library.worker();
    for (text, accepted) in [
        ("type a = Con.k<array<int>>", true),
        ("type a = Con.k<int>", false),
        ("type rec a = {x: Con.elem<array<int>>, y: a}", true),
        ("type a<'p> = (Con.elem<array<'p>> as 'x, 'p as 'x)", true),
        ("type a = (Con.elem<array<int>> as 'x, int as 'x)", true),
        ("type a = (Con.elem<array<int>> as 'x, string as 'x)", false),
        ("type a = (Con.far<array<array<int>>> as 'x, array<array<int>> as 'x)", true),
        ("type a = Con.far<array<int>>", false),
        ("type a = Con.same<int, int>", true),
        ("type a = Con.same<int, string>", false),
        ("type a<'p> = Con.box<array<'p>>", true),
        ("type a = Con.box<int>", false),
        ("type a = Con.abs<(int, string)>", true),
        ("type a = Con.abs<string>", false),
        ("type a = Use.M.box<array<int>>", true),
        ("type a = Use.M.box<int>", false),
        ("type a = Use.M.abs<(int, string)>", true),
        ("type a = Use.M.abs<string>", false),
        (
            "type a = (Use.M.box<array<int>> as 'x, Con.box<array<int>> as 'x)",
            true,
        ),
        ("type a = (Use.two<int> as 'x, int as 'x)", true),
        ("type a = (Use.two<int> as 'x, string as 'x)", false),
        ("type rec a = Con.box<array<b>> and b = {x: a}", true),
        ("type rec a = Con.elem<array<a>>", false),
        ("type rec a = Con.k<array<a>>", true),
        ("type rec a = Con.box<b> and b = int", false),
        // An instance once the group is closed (step 18).
        ("type rec a = Con.box<b> and b = array<int>", true),
    ] {
        let new = worker.judge(text);
        assert_eq!(matches!(new, Verdict::Accepted(_)), accepted, "{text}: {new:?}");
        let old = old_side(&library, text);
        let agrees = agree(Stage::Properties, Refusals::OfAnySlice, &old, &new) == Agreement::Same;
        assert!(agrees || shares(Stage::Properties, &old, &new), "{text}: {old:?} {new:?}");
    }
}

#[test]
fn the_rows_of_a_path_have_their_sizes() {
    assert_eq!(size_of::<super::names::ModuleStep>(), 12);
    assert_eq!(size_of::<super::names::PublishedType>(), 20);
}

/// Every parameter of a type of another unit is read once: its translation,
/// its facts and its arguments. Past the 32 with a bit of their own too.
#[test]
fn a_type_of_n_parameters_is_linear() {
    let libraries = [1_000, 10_000].map(|n| {
        let params: Vec<String> = (0..n).map(|at| format!("'p{at}")).collect();
        let params = params.join(", ");
        let library = Library::new(&[
            (
                "Params",
                &format!("type c<{params}> = ({params})\ntype b<{params}>\n"),
            ),
            ("Way", "module P = Params\n"),
        ]);
        (n, library.segments)
    });
    for path in ["Params.c", "Way.P.c", "Params.b", "Way.P.b"] {
        assert_linear(&format!("n parameters of {path}"), 100, |n| {
            let library = &libraries.iter().find(|(size, _)| *size == n).unwrap().1;
            let ints = vec!["int"; n].join(", ");
            steps_after(
                library,
                "type a = int",
                &format!("type a = {path}<{ints}>\n"),
            )
        });
    }
}
