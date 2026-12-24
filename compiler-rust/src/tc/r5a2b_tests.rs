//! R5a-2b: types of other units in the declarations of a unit
//! (CHECKER_REWRITE.md 10.18). Generated units over a small library, both
//! checkers compared; the paths that name nothing; what is entered, and what
//! it costs.

use super::decl_oracle::*;
use super::graph::NONE;
use super::segment::{ExportKind, ModuleTypeRow};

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
        "type o = {\"a\": int}\ntype v = [#a | #b]\ntype k<'a> = int constraint 'a = array<'b>\ntype uo = array<o>\n",
    ),
];

/// A type of the library: its paths, the declaration's own first; its
/// arity; and for an abbreviation that is not private its body over
/// `T::Var(i)`.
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

const NAMED: [Named; 37] = [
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

/// The canonical text of today's checker without the positions `@n` it
/// writes after the components of a path. The paths are compared as they are.
fn without_positions(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars().peekable();
    while let Some(next) = chars.next() {
        let in_a_path = out.ends_with(|last: char| last.is_ascii_alphanumeric() || last == '_');
        if next != '@' || !in_a_path {
            out.push(next);
            continue;
        }
        while chars.peek().is_some_and(char::is_ascii_digit) {
            chars.next();
        }
    }
    out
}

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
fn generate_named(seed: u64) -> Group {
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
            });
            arities.push(own);
        }
    }
    Group(decls)
}

/// [`generate_named`] with a fault in its last declaration: a path that names
/// nothing, or an arity that is not the type's.
fn generate_named_fault(seed: u64) -> Group {
    const FAULTS: [&str; 10] = [
        "Base.nope",
        "Nowhere.t",
        "Base.Nope.t",
        "Mid.B.Sub.nope",
        "Fun.F.t",
        "Top.M.B.Deep.d<int>",
        "Base.box",
        "Base.t<int>",
        "Mid.B.pair<int>",
        "Base.Leaf",
    ];
    let mut rng = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) ^ 0x77);
    let mut group = generate_named(seed);
    let fault = T::Raw(FAULTS[(seed % 9) as usize]);
    group.0.push(Decl {
        arity: 0,
        body: Body::Abbreviation(match rng.below(3) {
            0 => fault,
            1 => T::Array(boxed(fault)),
            _ => T::Tuple(vec![T::Named("Base.t", vec![]), fault]),
        }),
        starts: Starts::Type,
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
        Stage::Shapes,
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
