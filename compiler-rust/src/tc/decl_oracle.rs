//! The R5a oracle of generated declaration groups (CHECKER_REWRITE.md
//! 10.6): a seed gives the source text of one recursive group, both
//! checkers get it, and a case agrees when both reject it or both accept
//! it with the same canonical signature. Here are the generators, today's
//! checker as one judge ([`old_judge`]), the new checker as the other
//! ([`NewSide::judge`]: a parse of the same text and `Worker::check_unit`), the
//! shrinker and the self-test of the frame. What the two answers of a seed
//! say is counted, never dropped ([`Tally`]): a seed the new side declines
//! is no agreement.
//!
//! Today's checker is driven as a build drives it for `rescript build
//! --check-only`: `driver::compile_source_in_process` on the text.

use super::decl::{
    ABSTRACT, DeclRow, Decls, IMMEDIATE, MARKED_IMMEDIATE, MEMBER_INLINE, MEMBER_MUTABLE,
    MEMBER_OPTIONAL, MEMBER_RENAMED,
    MemberRow, PREDEFINED, PRIVATE, RECORD, RECORD_ARRAY, ROW_OF, VARIANT,
};
use super::expand::IMMEDIATE_TYPE;
use super::graph::{ARROW, CONSTR, GENERIC, NONE, Node, TUPLE, Ty, VAR};
use super::name_table::Name;
use super::r4_tests::segment_of;
use super::scope::{Key, UnitSource};
use super::rows::{cell_mutable, cell_repr, field_repr, field_types};
use super::segment::{EXTENDED, ExportKind, ExtraDescriptor, ModuleTypeRow, RowFieldKind, Segment};
use super::unit::{Checked, Items, Opens, Unit, Worker};
use super::walk::typetexp::Annot;
use super::{Declined, Stop};
use crate::cmi::persistent_env::{
    CmjPackageInfo, CmjPackageModuleSystem, InMemoryModuleInfo, ModuleRegistry,
};
use crate::cmi::portable_types::{PortablePersStruct, internalize_pers_struct};
use crate::context::IdGenerator;
use crate::driver::{CompilerOptions, compile_source_in_process};
use crate::parse_arena::ParseArena;
use crate::parser::ast::StructureItem;
use crate::parser::{Parser, module};
use crate::types::variant_runtime::ValueShape;
use crate::types::context::TypeContext;
use std::fmt::Write;
use std::sync::Arc;

/// A type of a generated declaration.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum T {
    Int,
    Str,
    Bool,
    Unit,
    Option(Box<T>),
    List(Box<T>),
    Result(Box<T>, Box<T>),
    /// `ty as 'x<i>`.
    As(Box<T>, u8),
    /// `ty as 'p<i>`: parameter `i` of the declaration becomes the type.
    AsParam(Box<T>, u8),
    /// The variable `'x<i>`, which some alias of the declaration binds.
    X(u8),
    /// A name written as it stands: the faults of [`generate_fault`].
    Raw(&'static str),
    /// A type of another unit by the path written, with its arguments.
    Named(&'static str, Vec<T>),
    /// Parameter `i` of the declaration it stands in.
    Var(u8),
    /// Declaration `i` of the unit, with its arguments.
    Ref(usize, Vec<T>),
    Array(Box<T>),
    Tuple(Vec<T>),
    Arrow(Box<T>, Box<T>),
    /// An arrow whose parameter `i` has the label `l<i>`: none, `~l<i>: ty`
    /// or `~l<i>: ty=?`.
    Labelled(Vec<(Label, T)>, Box<T>),
    /// Variable `'u<i>` of the binder of the field it stands in.
    Univ(u8),
}

/// How a parameter of a [`T::Labelled`] is written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Label {
    None,
    Mandatory,
    Optional,
}

/// A field of a generated record.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Field {
    /// `Some(i)`: the name `m<i>`, which other fields may have; `None`: a
    /// name of its own.
    pub name: Option<u8>,
    pub mutable: bool,
    /// Written with `?`.
    pub optional: bool,
    /// The binder `'u0 .. 'u<n-1>.` before its type, when not 0.
    pub binders: u8,
    pub ty: T,
}

impl Field {
    /// A field with a name of its own, and nothing else.
    pub fn plain(ty: T) -> Field {
        Field {
            name: None,
            mutable: false,
            optional: false,
            binders: 0,
            ty,
        }
    }
}

/// The body of a generated declaration.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Body {
    Abstract,
    Abbreviation(T),
    Record(Vec<Field>),
    Variant(Vec<Constructor>),
    /// A body with `constraint 'p<i> = ty` after it, in order.
    Constrained(Box<Body>, Vec<(u8, T)>),
}

/// A constructor of a generated variant.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Constructor {
    /// `Some(i)`: the name `K<i>`, which other constructors may have;
    /// `None`: a name of its own.
    pub name: Option<u8>,
    pub args: Vec<T>,
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Decl {
    pub arity: u8,
    pub body: Body,
    /// How it is introduced.
    pub starts: Starts,
    /// The variances written on its parameters.
    pub signs: [Sign; 2],
}

/// `+`, `-` or nothing before a parameter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Sign {
    None,
    Plus,
    Minus,
}

pub(crate) const PLAIN: [Sign; 2] = [Sign::None; 2];

/// The word before a declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Starts {
    /// `and`: it belongs to the group of the declaration before it.
    And,
    /// `type`: the first of a group that is not recursive.
    Type,
    /// `type rec`.
    Rec,
}

/// One unit of one or more groups: declaration `i` is named `t<i>`.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Group(pub Vec<Decl>);

/// A linear congruential generator: the cases of a seed never change.
pub(crate) struct Rng(pub u64);

impl Rng {
    pub fn below(&mut self, n: u64) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) % n
    }
}

fn gen_type(rng: &mut Rng, arities: &[u8], own: u8, depth: u32) -> T {
    let choice = if depth >= 3 { rng.below(3) } else { rng.below(8) };
    match choice {
        0 => T::Int,
        1 => T::Str,
        2 if own != 0 => T::Var(rng.below(u64::from(own)) as u8),
        2 => T::Int,
        3 | 4 => {
            let target = rng.below(arities.len() as u64) as usize;
            let args = (0..arities[target])
                .map(|_| gen_type(rng, arities, own, depth + 1))
                .collect();
            T::Ref(target, args)
        }
        5 => T::Array(Box::new(gen_type(rng, arities, own, depth + 1))),
        6 => T::Tuple(vec![
            gen_type(rng, arities, own, depth + 1),
            gen_type(rng, arities, own, depth + 1),
        ]),
        _ => T::Arrow(
            Box::new(gen_type(rng, arities, own, depth + 1)),
            Box::new(gen_type(rng, arities, own, depth + 1)),
        ),
    }
}

/// The group of a seed: 1 to 6 declarations of 0 to 2 parameters, each
/// abstract, an abbreviation, a record of 1 to 3 fields or a variant of 1
/// to 3 constructors of 0 to 2 arguments; a type refers to any
/// declaration of the group, itself included, so cycles of every length
/// occur.
pub(crate) fn generate(seed: u64) -> Group {
    let mut rng = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) ^ 0xD1B54A32D192ED03);
    let count = 1 + rng.below(6) as usize;
    let arities: Vec<u8> = (0..count).map(|_| rng.below(3) as u8).collect();
    let decls = arities
        .iter()
        .map(|&arity| {
            let body = match rng.below(6) {
                0 => Body::Abstract,
                1 | 2 => Body::Abbreviation(gen_type(&mut rng, &arities, arity, 0)),
                3 => Body::Record(
                    (0..1 + rng.below(3))
                        .map(|_| Field::plain(gen_type(&mut rng, &arities, arity, 0)))
                        .collect(),
                ),
                _ => Body::Variant(
                    (0..1 + rng.below(3))
                        .map(|_| Constructor {
                            name: None,
                            args: (0..rng.below(3))
                                .map(|_| gen_type(&mut rng, &arities, arity, 0))
                                .collect(),
                        })
                        .collect(),
                ),
            };
            Decl {
                arity,
                body,
                starts: Starts::And,
                signs: PLAIN,
            }
        })
        .collect();
    recursive(decls)
}

/// The declarations as one recursive group.
fn recursive(mut decls: Vec<Decl>) -> Group {
    decls[0].starts = Starts::Rec;
    Group(decls)
}

/// The types of [`generate_abbreviations`]: those of [`gen_type`] over the
/// declarations `targets`, more predefined types, and aliases of two
/// variables of the declaration's own and of its parameters, which is how a
/// group is refused or has a parameter bound without a `constraint`, in the
/// declaration or while the stubs are closed (compiler/ml/typedecl.ml:
/// 1588-1593). A variable no alias binds is refused by the fixed policy
/// (compiler/ml/typetexp.ml:721-722).
fn gen_abbreviation(
    rng: &mut Rng,
    arities: &[u8],
    targets: &std::ops::Range<usize>,
    own: u8,
    depth: u32,
) -> T {
    let choice = if depth >= 3 {
        rng.below(7)
    } else {
        rng.below(20)
    };
    let inner = |rng: &mut Rng| Box::new(gen_abbreviation(rng, arities, targets, own, depth + 1));
    match choice {
        0 => T::Int,
        1 => T::Str,
        2 => T::Bool,
        3 => T::Unit,
        4 | 5 if own != 0 => T::Var(rng.below(u64::from(own)) as u8),
        4 | 5 => T::Int,
        6 => T::X(rng.below(2) as u8),
        7..=11 if !targets.is_empty() => {
            let target = targets.start + rng.below(targets.len() as u64) as usize;
            T::Ref(target, (0..arities[target]).map(|_| *inner(rng)).collect())
        }
        7..=11 => T::Str,
        12 => T::Array(inner(rng)),
        13 => T::Option(inner(rng)),
        14 => T::List(inner(rng)),
        15 => T::Result(inner(rng), inner(rng)),
        16 => T::Tuple(vec![*inner(rng), *inner(rng)]),
        17 => T::Arrow(inner(rng), inner(rng)),
        18 if own != 0 => {
            let param = rng.below(u64::from(own)) as u8;
            T::AsParam(inner(rng), param)
        }
        _ => T::As(inner(rng), rng.below(2) as u8),
    }
}

/// The unit of a seed for the slice of abstract types and abbreviations: 1
/// to 6 declarations of 0 to 2 parameters in 1 to 3 groups, recursive or
/// not, one in five abstract. A declaration names those of the groups
/// before its own and, in a recursive group, every one of its own.
///
/// A unit with a cycle has no alias: OCaml and today's checker overflow
/// their stack on some that have both (`r5a3_tests::
/// expansions_that_come_back_end`), so they judge none of them;
/// [`generate_wild`] gives those.
pub(crate) fn generate_abbreviations(seed: u64) -> Group {
    let mut group = generate_wild(seed);
    if cyclic(&group) {
        without_aliases(&mut group);
    }
    group
}

/// [`generate_abbreviations`] with the aliases of a unit that has a cycle.
pub(crate) fn generate_wild(seed: u64) -> Group {
    let rng = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) ^ 0x5851F42D4C957F2D);
    generate_unit(rng, &|rng, arities, targets, own| match rng.below(5) {
        0 => Body::Abstract,
        _ => Body::Abbreviation(gen_abbreviation(rng, arities, targets, own, 0)),
    })
}

/// Gives a declaration, from the arities of the unit, the declarations it
/// can name and its own arity.
type DrawBody<'a> = dyn Fn(&mut Rng, &[u8], &std::ops::Range<usize>, u8) -> Body + 'a;

/// 1 to 6 declarations of 0 to 2 parameters in groups, recursive or not,
/// each drawn by `body`.
fn generate_unit(mut rng: Rng, body: &DrawBody<'_>) -> Group {
    let count = 1 + rng.below(6) as usize;
    let arities: Vec<u8> = (0..count).map(|_| rng.below(3) as u8).collect();
    let starts: Vec<Starts> = (0..count)
        .map(|index| match rng.below(6) {
            0 => Starts::Type,
            1 => Starts::Rec,
            _ if index == 0 => {
                if rng.below(3) == 0 {
                    Starts::Type
                } else {
                    Starts::Rec
                }
            }
            _ => Starts::And,
        })
        .collect();
    let mut decls = Vec::new();
    for index in 0..count {
        let first = (0..=index)
            .rev()
            .find(|&at| starts[at] != Starts::And)
            .unwrap_or(0);
        let end = (index + 1..count)
            .find(|&at| starts[at] != Starts::And)
            .unwrap_or(count);
        let targets = 0..if starts[first] == Starts::Rec {
            end
        } else {
            first
        };
        decls.push(Decl {
            arity: arities[index],
            body: body(&mut rng, &arities, &targets, arities[index]),
            starts: starts[index],
            signs: PLAIN,
        });
    }
    Group(decls)
}

/// The type of a member: one of [`gen_abbreviation`], one in five below an
/// arrow with labels.
fn gen_member(rng: &mut Rng, arities: &[u8], targets: &std::ops::Range<usize>, own: u8) -> T {
    let ty = |rng: &mut Rng| gen_abbreviation(rng, arities, targets, own, 1);
    if rng.below(5) != 0 {
        return ty(rng);
    }
    let params = (0..1 + rng.below(3))
        .map(|_| {
            let label = [Label::None, Label::Mandatory, Label::Optional][rng.below(3) as usize];
            (label, ty(rng))
        })
        .collect();
    T::Labelled(params, Box::new(ty(rng)))
}

/// 1 to 4 fields: one in three mutable, one in four with a binder of one or
/// two variables, none, one or some of which occur, one in five with one
/// of seven names that every record of the unit draws from, so that a
/// record has a label twice (refused) or two records of a group have it
/// (warning 30).
fn gen_record(rng: &mut Rng, arities: &[u8], targets: &std::ops::Range<usize>, own: u8) -> Body {
    let fields = (0..1 + rng.below(4)).map(|_| {
        let mut ty = gen_member(rng, arities, targets, own);
        let binders = match rng.below(4) {
            0 => 1 + rng.below(2) as u8,
            _ => 0,
        };
        if binders != 0 {
            quantify(rng, &mut ty, binders);
        }
        Field {
            name: (rng.below(5) == 0).then(|| rng.below(7) as u8),
            mutable: rng.below(3) == 0,
            optional: false,
            binders,
            ty,
        }
    });
    Body::Record(fields.collect())
}

/// 1 to 4 constructors of 0 to 2 arguments, one in three with one of nine
/// names that every variant of the unit draws from, so that a variant has a
/// constructor twice (refused) or two variants of a group have it (warning
/// 30).
fn gen_variant(rng: &mut Rng, arities: &[u8], targets: &std::ops::Range<usize>, own: u8) -> Body {
    let constructors = (0..1 + rng.below(4)).map(|_| Constructor {
        name: (rng.below(3) == 0).then(|| rng.below(9) as u8),
        args: (0..rng.below(3))
            .map(|_| gen_member(rng, arities, targets, own))
            .collect(),
    });
    Body::Variant(constructors.collect())
}

/// Put a variable of the binder in place of half the leaves of a type.
fn quantify(rng: &mut Rng, ty: &mut T, binders: u8) {
    if parts(ty).is_empty() && rng.below(2) == 0 {
        *ty = T::Univ(rng.below(u64::from(binders)) as u8);
    }
    for part in parts(ty) {
        quantify(rng, part, binders);
    }
}

/// The unit of a seed for the slice of records (R5a-4): one declaration in
/// six abstract, two abbreviations, three records of [`gen_record`]. No
/// alias in a unit that has a cycle ([`generate_abbreviations`]).
pub(crate) fn generate_records(seed: u64) -> Group {
    let rng = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) ^ 0x2B992DDFA23249D6);
    let mut group = generate_unit(rng, &|rng, arities, targets, own| match rng.below(6) {
        0 => Body::Abstract,
        1 | 2 => Body::Abbreviation(gen_abbreviation(rng, arities, targets, own, 0)),
        _ => gen_record(rng, arities, targets, own),
    });
    bind_variables(&mut Rng(seed), &mut group);
    if cyclic(&group) {
        without_aliases(&mut group);
    }
    group
}

/// [`generate_records`] with one field in two optional. (R5b-2)
pub(crate) fn generate_optional(seed: u64) -> Group {
    let mut rng = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) ^ 0x510E527FADE682D1);
    let mut group = generate_records(seed);
    for decl in &mut group.0 {
        if let Body::Record(fields) = &mut decl.body {
            for field in fields {
                field.optional = rng.below(2) == 0;
            }
        }
    }
    group
}

/// The unit of a seed for the slice of variants (R5a-5): one declaration in
/// seven abstract, two abbreviations, one record, three variants of
/// [`gen_variant`]. No alias in a unit that has a cycle
/// ([`generate_abbreviations`]).
pub(crate) fn generate_variants(seed: u64) -> Group {
    let rng = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) ^ 0x3C6EF372FE94F82B);
    let mut group = generate_unit(rng, &|rng, arities, targets, own| match rng.below(7) {
        0 => Body::Abstract,
        1 | 2 => Body::Abbreviation(gen_abbreviation(rng, arities, targets, own, 0)),
        3 => gen_record(rng, arities, targets, own),
        _ => gen_variant(rng, arities, targets, own),
    });
    bind_variables(&mut Rng(seed), &mut group);
    if cyclic(&group) {
        without_aliases(&mut group);
    }
    group
}

/// A unit of [`generate_records`] and an abbreviation and a record that name
/// each other ([`mutual`]).
pub(crate) fn generate_mutual(seed: u64) -> Group {
    mutual(
        seed,
        generate_records(seed),
        &|rng, arities, targets, own, named| {
            let mut body = gen_record(rng, arities, targets, own);
            if let Body::Record(fields) = &mut body {
                let at = rng.below(fields.len() as u64) as usize;
                fields[at].binders = 0;
                fields[at].ty = named;
            }
            body
        },
    )
}

/// A unit of [`generate_variants`] and an abbreviation and a variant that
/// name each other ([`mutual`]), in one argument of the variant.
pub(crate) fn generate_mutual_variants(seed: u64) -> Group {
    mutual(
        seed,
        generate_variants(seed),
        &|rng, arities, targets, own, named| {
            let mut body = gen_variant(rng, arities, targets, own);
            if let Body::Variant(constructors) = &mut body {
                let at = rng.below(constructors.len() as u64) as usize;
                let args = &mut constructors[at].args;
                let at = rng.below(args.len() as u64 + 1) as usize;
                args.insert(at, named);
            }
            body
        },
    )
}

/// [`DrawBody`] of a declaration with members, one of which is, or has, the
/// type given last.
type DrawMembers<'a> = dyn Fn(&mut Rng, &[u8], &std::ops::Range<usize>, u8, T) -> Body + 'a;

/// `group` and a group more, of an abbreviation and a declaration with
/// members that name each other ([`names_each_other`]): the abbreviation in
/// a member, the declaration in the abbreviation, each at the head or below
/// a type, with arguments drawn like any other. `members` draws the
/// declaration, from the type that names the abbreviation. The uniform seeds
/// almost never draw one.
fn mutual(
    seed: u64,
    mut group: Group,
    members: &DrawMembers<'_>,
) -> Group {
    let mut rng = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) ^ 0x6A09E667F3BCC909);
    let first = group.0.len();
    let mut arities: Vec<u8> = group.0.iter().map(|decl| decl.arity).collect();
    let own = [rng.below(3) as u8, rng.below(3) as u8];
    arities.extend(own);
    let earlier = 0..first;
    let name = |rng: &mut Rng, target: usize, own: u8| {
        let args = (0..arities[target])
            .map(|_| gen_abbreviation(rng, &arities, &earlier, own, 2))
            .collect();
        let named = T::Ref(target, args);
        match rng.below(4) {
            0 => named,
            1 => T::Array(Box::new(named)),
            2 => T::Arrow(Box::new(named), Box::new(T::Unit)),
            _ => T::Tuple(vec![
                named,
                gen_abbreviation(rng, &arities, &earlier, own, 1),
            ]),
        }
    };
    let abbreviation = Body::Abbreviation(name(&mut rng, first + 1, own[0]));
    let named = name(&mut rng, first, own[1]);
    let body = members(&mut rng, &arities, &(0..first + 2), own[1], named);
    for (arity, body, starts) in [
        (own[0], abbreviation, Starts::Rec),
        (own[1], body, Starts::And),
    ] {
        group.0.push(Decl {
            arity,
            body,
            starts,
            signs: PLAIN,
        });
    }
    bind_variables(&mut Rng(seed), &mut group);
    if cyclic(&group) {
        without_aliases(&mut group);
    }
    group
}

/// Whether an abbreviation of the unit names a record or a variant that
/// names the abbreviation, each itself or through other declarations.
pub(crate) fn names_each_other(group: &Group) -> bool {
    fn names(ty: &mut T, out: &mut Vec<usize>) {
        if let T::Ref(index, _) = ty {
            out.push(*index);
        }
        parts(ty).into_iter().for_each(|part| names(part, out));
    }
    let mut group = group.clone();
    let mut named = Vec::new();
    for decl in &mut group.0 {
        let mut direct = Vec::new();
        for ty in types_of(&mut decl.body) {
            names(ty, &mut direct);
        }
        named.push(direct);
    }
    let reaches = |from: usize, to: usize| {
        let (mut seen, mut work) = (vec![false; named.len()], named[from].clone());
        while let Some(next) = work.pop() {
            if !std::mem::replace(&mut seen[next], true) {
                work.extend(&named[next]);
            }
        }
        seen[to]
    };
    (0..named.len()).any(|from| {
        matches!(group.0[from].body, Body::Abbreviation(_))
            && (0..named.len()).any(|to| {
                matches!(group.0[to].body, Body::Record(_) | Body::Variant(_))
                    && reaches(from, to)
                    && reaches(to, from)
            })
    })
}

/// In seven of eight declarations, `int` for a variable no alias of the
/// declaration binds: the fixed policy refuses it.
fn bind_variables(rng: &mut Rng, group: &mut Group) {
    fn bound(ty: &mut T, variables: &mut [bool; 2]) {
        if let T::As(_, index) = ty {
            variables[usize::from(*index)] = true;
        }
        parts(ty)
            .into_iter()
            .for_each(|part| bound(part, variables));
    }
    fn replace(ty: &mut T, variables: [bool; 2]) {
        if matches!(ty, T::X(index) if !variables[usize::from(*index)]) {
            *ty = T::Int;
        }
        parts(ty)
            .into_iter()
            .for_each(|part| replace(part, variables));
    }
    for decl in &mut group.0 {
        if rng.below(8) == 0 {
            continue;
        }
        let mut variables = [false; 2];
        for ty in types_of(&mut decl.body) {
            bound(ty, &mut variables);
        }
        for ty in types_of(&mut decl.body) {
            replace(ty, variables);
        }
    }
}

/// A unit of [`generate_abbreviations`] that both checkers must refuse in
/// the steps R5a-3 builds: a declaration more, with one fault. A name no
/// declaration has, a wrong number of arguments, `_` in a manifest, a
/// variable whose name starts with `_`, or a parameter written twice
/// (its body is in [`source`]: the parameters of a declaration of arity
/// [`REPEATED`]). The unit it is added to has no cycle and no alias, so the
/// fault is all there is to refuse.
pub(crate) fn generate_fault(seed: u64) -> Group {
    let mut at = seed;
    let mut group = loop {
        let mut group = generate_wild(at);
        without_aliases(&mut group);
        if !cyclic(&group) {
            break group;
        }
        at += 1 << 32;
    };
    let (arity, fault) = match seed % 5 {
        0 => (0, T::Raw("missing")),
        1 => (0, T::Array(Box::new(T::Raw("int<int>")))),
        2 => (0, T::Array(Box::new(T::Raw("_")))),
        3 => (1, T::Tuple(vec![T::Var(0), T::Raw("'_a")])),
        _ => (REPEATED, T::Var(0)),
    };
    let starts = if seed % 2 == 0 {
        Starts::Rec
    } else {
        Starts::Type
    };
    group.0.push(Decl {
        arity,
        body: Body::Abbreviation(fault),
        starts,
        signs: PLAIN,
    });
    group
}

/// The arity [`source`] writes as two parameters of one name.
const REPEATED: u8 = 255;

fn without_aliases(group: &mut Group) {
    for decl in &mut group.0 {
        for ty in types_of(&mut decl.body) {
            drop_aliases(ty);
        }
    }
}

/// Replace every alias by what it names, and the uses of its variable by
/// `int`.
fn drop_aliases(ty: &mut T) {
    while let T::As(inner, _) | T::AsParam(inner, _) = ty {
        *ty = std::mem::replace(inner, T::Int);
    }
    if let T::X(_) = ty {
        *ty = T::Int;
    }
    parts(ty).into_iter().for_each(drop_aliases);
}

/// The types directly below a type.
pub(crate) fn parts(ty: &mut T) -> Vec<&mut T> {
    match ty {
        T::Int | T::Str | T::Bool | T::Unit | T::Var(_) | T::X(_) | T::Raw(_) | T::Univ(_) => {
            Vec::new()
        }
        T::Labelled(params, result) => params
            .iter_mut()
            .map(|(_, ty)| ty)
            .chain(std::iter::once(&mut **result))
            .collect(),
        T::Array(inner) | T::Option(inner) | T::List(inner) => vec![inner],
        T::As(inner, _) | T::AsParam(inner, _) => vec![inner],
        T::Result(left, right) | T::Arrow(left, right) => vec![left, right],
        T::Tuple(types) | T::Ref(_, types) | T::Named(_, types) => types.iter_mut().collect(),
    }
}

fn print_type(out: &mut String, ty: &T, parenthesize: bool) {
    match ty {
        T::Int => out.push_str("int"),
        T::Str => out.push_str("string"),
        T::Bool => out.push_str("bool"),
        T::Unit => out.push_str("unit"),
        T::Raw(text) => out.push_str(text),
        T::X(index) => {
            let _ = write!(out, "'x{index}");
        }
        T::As(inner, index) => {
            out.push('(');
            print_type(out, inner, false);
            let _ = write!(out, " as 'x{index})");
        }
        T::AsParam(inner, index) => {
            out.push('(');
            print_type(out, inner, false);
            let _ = write!(out, " as 'p{index})");
        }
        T::Option(element) => {
            out.push_str("option<");
            print_type(out, element, false);
            out.push('>');
        }
        T::List(element) => {
            out.push_str("list<");
            print_type(out, element, false);
            out.push('>');
        }
        T::Result(ok, error) => {
            out.push_str("result<");
            print_type(out, ok, false);
            out.push_str(", ");
            print_type(out, error, false);
            out.push('>');
        }
        T::Var(index) => {
            let _ = write!(out, "'p{index}");
        }
        T::Ref(..) | T::Named(..) => {
            let args = match ty {
                T::Ref(target, args) => {
                    let _ = write!(out, "t{target}");
                    args
                }
                T::Named(path, args) => {
                    out.push_str(path);
                    args
                }
                _ => unreachable!("one of the two"),
            };
            if !args.is_empty() {
                out.push('<');
                for (at, arg) in args.iter().enumerate() {
                    if at != 0 {
                        out.push_str(", ");
                    }
                    print_type(out, arg, false);
                }
                out.push('>');
            }
        }
        T::Array(element) => {
            out.push_str("array<");
            print_type(out, element, false);
            out.push('>');
        }
        T::Tuple(elements) => {
            out.push('(');
            for (at, element) in elements.iter().enumerate() {
                if at != 0 {
                    out.push_str(", ");
                }
                print_type(out, element, false);
            }
            out.push(')');
        }
        T::Univ(index) => {
            let _ = write!(out, "'u{index}");
        }
        T::Labelled(params, result) => {
            out.push_str(if parenthesize { "((" } else { "(" });
            for (at, (label, ty)) in params.iter().enumerate() {
                out.push_str(if at == 0 { "" } else { ", " });
                if *label != Label::None {
                    let _ = write!(out, "~l{at}: ");
                }
                print_type(out, ty, true);
                if *label == Label::Optional {
                    out.push_str("=?");
                }
            }
            out.push_str(") => ");
            print_type(out, result, false);
            if parenthesize {
                out.push(')');
            }
        }
        T::Arrow(param, result) => {
            if parenthesize {
                out.push('(');
            }
            print_type(out, param, true);
            out.push_str(" => ");
            print_type(out, result, false);
            if parenthesize {
                out.push(')');
            }
        }
    }
}

/// The source text of a group: what a failing case prints. Constructor
/// `j` of declaration `i` is `C<i>_<j>`, field `j` is `f<i>_<j>` unless it
/// has a shared name ([`Field::name`], [`Constructor::name`]).
pub(crate) fn source(group: &Group) -> String {
    let mut out = String::new();
    for (index, decl) in group.0.iter().enumerate() {
        out.push_str(match decl.starts {
            Starts::And => "and ",
            Starts::Type => "type ",
            Starts::Rec => "type rec ",
        });
        let _ = write!(out, "t{index}");
        if decl.arity == REPEATED {
            out.push_str("<'p0, 'p0>");
        } else if decl.arity != 0 {
            out.push('<');
            for param in 0..decl.arity {
                if param != 0 {
                    out.push_str(", ");
                }
                out.push_str(match decl.signs[usize::from(param)] {
                    Sign::None => "",
                    Sign::Plus => "+",
                    Sign::Minus => "-",
                });
                let _ = write!(out, "'p{param}");
            }
            out.push('>');
        }
        let (body, constraints) = match &decl.body {
            Body::Constrained(body, constraints) => (&**body, constraints.as_slice()),
            body => (body, &[][..]),
        };
        match body {
            Body::Constrained(..) => unreachable!("one list of constraints"),
            Body::Abstract => {}
            Body::Abbreviation(ty) => {
                out.push_str(" = ");
                print_type(&mut out, ty, false);
            }
            Body::Record(fields) => {
                out.push_str(" = {");
                for (at, field) in fields.iter().enumerate() {
                    if at != 0 {
                        out.push_str(", ");
                    }
                    if field.mutable {
                        out.push_str("mutable ");
                    }
                    let _ = match field.name {
                        Some(name) => write!(out, "m{name}"),
                        None => write!(out, "f{index}_{at}"),
                    };
                    out.push_str(if field.optional { "?: " } else { ": " });
                    for binder in 0..field.binders {
                        let _ = write!(out, "'u{binder}");
                        out.push_str(if binder + 1 == field.binders {
                            ". "
                        } else {
                            " "
                        });
                    }
                    print_type(&mut out, &field.ty, false);
                }
                out.push('}');
            }
            Body::Variant(constructors) => {
                out.push_str(" =");
                for (at, Constructor { name, args }) in constructors.iter().enumerate() {
                    let _ = match name {
                        Some(name) => write!(out, " | K{name}"),
                        None => write!(out, " | C{index}_{at}"),
                    };
                    if !args.is_empty() {
                        out.push('(');
                        for (arg_at, arg) in args.iter().enumerate() {
                            if arg_at != 0 {
                                out.push_str(", ");
                            }
                            print_type(&mut out, arg, false);
                        }
                        out.push(')');
                    }
                }
            }
        }
        for (param, ty) in constraints {
            let _ = write!(out, " constraint 'p{param} = ");
            print_type(&mut out, ty, false);
        }
        out.push('\n');
    }
    out
}

/// What a checker answers for a group.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Verdict {
    /// The canonical signature of the unit.
    Accepted(String),
    Rejected,
    /// The new side only: the group has something no slice builds yet.
    Declined(Declined),
}

/// Today's checker on a source text that names no other unit.
pub(crate) fn old_judge(text: &str) -> Verdict {
    old_judge_in(&ModuleRegistry::new(), text)
}

/// Today's checker on a source text that can name the units of `registry`.
pub(crate) fn old_judge_in(registry: &ModuleRegistry, text: &str) -> Verdict {
    match todays_answer(registry, text) {
        Ok(signature) => Verdict::Accepted(signature),
        Err(_) => Verdict::Rejected,
    }
}

pub(crate) fn old_options() -> CompilerOptions {
    CompilerOptions {
        check_only: true,
        nopervasives: true,
        // An expression that is an item is unified with `unit` when 109 is on.
        warning_specs: vec!["-a+109".to_string()],
        warning_error_specs: vec!["-a".to_string()],
        ..Default::default()
    }
}

/// The canonical signature today's checker gives a text, or its error.
pub(crate) fn todays_answer(registry: &ModuleRegistry, text: &str) -> Result<String, String> {
    todays_answer_opened(registry, &[], text)
}

/// The unit today's checker publishes for `text`. It is not shareable: read into a context, a shareable unit takes a
/// page of the pool every test of the process shares, for good, and the pool has
/// 65,536.
fn todays_unit(
    registry: &ModuleRegistry,
    options: &CompilerOptions,
    text: &str,
) -> Result<Arc<PortablePersStruct>, String> {
    match compile_source_in_process(text, "Case.res", "Case", options, registry, false, None) {
        Err(error) => Err(error.to_string()),
        Ok(compiled) => {
            let mut unit = compiled.pers_struct.expect("published signature");
            Arc::get_mut(&mut unit)
                .expect("nothing else holds the unit")
                .shareable = false;
            Ok(unit)
        }
    }
}

/// [`old_options`] with an `-open` for each of `opens`.
pub(crate) fn opening(opens: &[String]) -> CompilerOptions {
    CompilerOptions {
        open_modules: opens.to_vec(),
        ..old_options()
    }
}

/// `tc::canonical::exact_signature` of what today's checker publishes for `text`.
pub(crate) fn todays_exact(
    registry: &ModuleRegistry,
    options: &CompilerOptions,
    text: &str,
) -> Result<String, String> {
    let unit = todays_unit(registry, options, text)?;
    let segment = segment_of("Case", &unit);
    Ok(super::canonical::exact_signature(&segment))
}

/// The same with an `-open` for each of `opens`.
pub(crate) fn todays_answer_opened(
    registry: &ModuleRegistry,
    opens: &[String],
    text: &str,
) -> Result<String, String> {
    todays_answer_with(registry, &opening(opens), text)
}

/// [`todays_answer`] with the options given.
pub(crate) fn todays_answer_with(
    registry: &ModuleRegistry,
    options: &CompilerOptions,
    text: &str,
) -> Result<String, String> {
    let unit = todays_unit(registry, options, text)?;
    let ctx = TypeContext::new(Arc::new(IdGenerator::new()));
    let old = internalize_pers_struct(unit, &ctx);
    Ok(crate::types::canonical_sig::canonical_signature(
        &ctx,
        "Case",
        &old.ps_sig,
        None,
        None,
    ))
}

fn replace_refs(ty: &mut T, removed: usize) {
    match ty {
        T::Ref(target, _) if *target == removed => *ty = T::Int,
        T::Ref(target, _) if *target > removed => *target -= 1,
        _ => {}
    }
    parts(ty)
        .into_iter()
        .for_each(|part| replace_refs(part, removed));
}

pub(crate) fn types_of(body: &mut Body) -> Vec<&mut T> {
    match body {
        Body::Abstract => Vec::new(),
        Body::Abbreviation(ty) => vec![ty],
        Body::Record(fields) => fields.iter_mut().map(|field| &mut field.ty).collect(),
        Body::Variant(constructors) => constructors
            .iter_mut()
            .flat_map(|constructor| &mut constructor.args)
            .collect(),
        Body::Constrained(body, constraints) => {
            let mut types = types_of(body);
            types.extend(constraints.iter_mut().map(|(_, ty)| ty));
            types
        }
    }
}

/// The type of an argument that fits `pattern`, what a constraint says of its
/// parameter: `variables` stand for its variables.
fn fit(pattern: &T, variables: &[T]) -> T {
    match pattern {
        T::X(at) => variables[usize::from(*at) % variables.len()].clone(),
        T::Var(at) => variables[usize::from(*at) % variables.len()].clone(),
        _ => {
            let mut ty = pattern.clone();
            for part in parts(&mut ty) {
                *part = fit(part, variables);
            }
            ty
        }
    }
}

/// What the types of [`generate_constrained`] are drawn from.
struct Drawn<'a> {
    arities: &'a [u8],
    /// By declaration, the constraints written on it.
    constraints: &'a [Vec<(u8, T)>],
    /// The declarations that can be named.
    targets: std::ops::Range<usize>,
    own: u8,
    /// How many of `'x0`, `'x1` the declaration's constraints bind.
    extra: u8,
}

/// A type; the arguments of a constrained declaration fit its constraints
/// three times in four, all of them or all but a part.
fn gen_constrained(rng: &mut Rng, drawn: &Drawn<'_>, depth: u32) -> T {
    let choice = rng.below(if depth >= 3 { 6 } else { 18 });
    let inner = |rng: &mut Rng| gen_constrained(rng, drawn, depth + 1);
    match choice {
        0 => T::Int,
        1 => T::Str,
        2 | 3 if drawn.own != 0 => T::Var(rng.below(u64::from(drawn.own)) as u8),
        4 | 5 if drawn.extra != 0 => T::X(rng.below(u64::from(drawn.extra)) as u8),
        6 | 7 => T::Array(Box::new(inner(rng))),
        8 | 9 => T::Tuple(vec![inner(rng), inner(rng)]),
        10.. if !drawn.targets.is_empty() => {
            let count = drawn.targets.len() as u64;
            let target = drawn.targets.start + rng.below(count) as usize;
            let mut variables = vec![inner(rng), inner(rng), inner(rng)];
            if drawn.own != 0 && rng.below(2) == 0 {
                variables[0] = T::Var(rng.below(u64::from(drawn.own)) as u8);
            }
            let args = (0..drawn.arities[target])
                .map(|param| {
                    let constraint = drawn.constraints[target].iter().find(|row| row.0 == param);
                    match constraint {
                        _ if rng.below(8) == 0 => inner(rng),
                        Some((_, pattern)) => fit(pattern, &variables),
                        // A constraint of another parameter can name it.
                        None => variables[usize::from(param)].clone(),
                    }
                })
                .collect();
            T::Ref(target, args)
        }
        _ => T::Int,
    }
}

/// What a constraint makes of a parameter: another one, a variable of its
/// own, a structure over those, or a type of the unit.
fn gen_pattern(rng: &mut Rng, drawn: &Drawn<'_>) -> T {
    let leaf = |rng: &mut Rng| match rng.below(5) {
        0 => T::Int,
        1 if drawn.own > 1 => T::Var(1),
        2 => T::X(1),
        _ => T::X(0),
    };
    match rng.below(8) {
        0 | 1 if drawn.own > 1 => T::Var(1),
        0 | 1 => T::Int,
        2 | 3 => T::Array(Box::new(leaf(rng))),
        4 | 5 => T::Tuple(vec![leaf(rng), leaf(rng)]),
        6 => T::Tuple(vec![T::Array(Box::new(leaf(rng))), leaf(rng)]),
        _ if drawn.targets.is_empty() => leaf(rng),
        _ => {
            let count = drawn.targets.len() as u64;
            let target = drawn.targets.start + rng.below(count) as usize;
            let args = (0..drawn.arities[target]).map(|_| leaf(rng)).collect();
            T::Ref(target, args)
        }
    }
}

/// The unit of a seed for constraints (R5a-8): 2 to 6 declarations of 0 to 2
/// parameters in groups, recursive or not; two in three of those with a
/// parameter have constraints, on one parameter, on both, or twice on one;
/// abbreviations, records and variants name each other, with arguments that
/// fit, fit in part, or are any.
pub(crate) fn generate_constrained(seed: u64) -> Group {
    let mut rng = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) ^ 0x2545F4914F6CDD1D);
    let count = 2 + rng.below(5) as usize;
    let arities: Vec<u8> = (0..count).map(|_| [0, 1, 1, 2][rng.below(4) as usize]).collect();
    let mut starts: Vec<Starts> = (0..count)
        .map(|_| match rng.below(6) {
            0 | 1 => Starts::Type,
            2 => Starts::Rec,
            _ => Starts::And,
        })
        .collect();
    if starts[0] == Starts::And {
        starts[0] = Starts::Rec;
    }
    let targets = |index: usize| {
        let first = (0..=index).rev().find(|&at| starts[at] != Starts::And).unwrap();
        let end = (index + 1..count).find(|&at| starts[at] != Starts::And);
        match starts[first] {
            Starts::Rec => 0..end.unwrap_or(count),
            _ => 0..first,
        }
    };
    let constraints: Vec<Vec<(u8, T)>> = (0..count)
        .map(|index| {
            let own = arities[index];
            if own == 0 || rng.below(3) == 0 {
                return Vec::new();
            }
            let drawn = Drawn {
                arities: &arities,
                constraints: &[],
                targets: targets(index),
                own,
                extra: 0,
            };
            let mut rows = vec![(0, gen_pattern(&mut rng, &drawn))];
            if rng.below(4) == 0 {
                let param = rng.below(u64::from(own)) as u8;
                let only = Drawn { own: 0, ..drawn };
                rows.push((param, gen_pattern(&mut rng, &only)));
            }
            rows
        })
        .collect();
    let decls = (0..count)
        .map(|index| {
            let extra = |at: u8| {
                fn has(ty: &mut T, at: u8) -> bool {
                    *ty == T::X(at) || parts(ty).into_iter().any(|part| has(part, at))
                }
                let mut rows = constraints[index].clone();
                rows.iter_mut().any(|(_, ty)| has(ty, at))
            };
            let drawn = Drawn {
                arities: &arities,
                constraints: &constraints,
                targets: targets(index),
                own: arities[index],
                extra: match (extra(0), extra(1)) {
                    (true, true) => 2,
                    (true, false) => 1,
                    _ => 0,
                },
            };
            let ty = |rng: &mut Rng| gen_constrained(rng, &drawn, 0);
            let body = match rng.below(6) {
                0 => Body::Record((0..1 + rng.below(2)).map(|_| Field::plain(ty(&mut rng))).collect()),
                1 => Body::Variant(vec![Constructor {
                    name: None,
                    args: (0..1 + rng.below(2)).map(|_| ty(&mut rng)).collect(),
                }]),
                _ => Body::Abbreviation(ty(&mut rng)),
            };
            let body = match constraints[index].clone() {
                rows if rows.is_empty() => body,
                rows => Body::Constrained(Box::new(body), rows),
            };
            Decl {
                arity: arities[index],
                body,
                starts: starts[index],
                signs: [Sign::None; 2],
            }
        })
        .collect();
    Group(decls)
}

/// The smaller groups one step away: a declaration dropped (its uses
/// become `int`), a member dropped, a field made plain, an argument or the
/// shared name of a constructor dropped, a member's or a manifest's type
/// replaced by `int` or by a type directly below it.
fn smaller(group: &Group) -> Vec<Group> {
    let mut out = Vec::new();
    for removed in 0..group.0.len() {
        if group.0.len() > 1 {
            let mut next = group.clone();
            let starts = next.0.remove(removed).starts;
            // The declaration after the first of a group becomes the first.
            if let Some(after) = next.0.get_mut(removed)
                && after.starts == Starts::And
            {
                after.starts = starts;
            }
            for decl in &mut next.0 {
                for ty in types_of(&mut decl.body) {
                    replace_refs(ty, removed);
                }
            }
            out.push(next);
        }
        if let Body::Constrained(body, constraints) = &group.0[removed].body {
            for at in 0..constraints.len() {
                let mut left = constraints.clone();
                left.remove(at);
                let mut next = group.clone();
                next.0[removed].body = match left.is_empty() {
                    true => (**body).clone(),
                    false => Body::Constrained(body.clone(), left),
                };
                out.push(next);
            }
        }
        let members = match &group.0[removed].body {
            Body::Record(fields) => fields.len(),
            Body::Variant(constructors) => constructors.len(),
            Body::Abstract | Body::Abbreviation(_) | Body::Constrained(..) => 0,
        };
        for member in 0..members {
            if members > 1 {
                let mut next = group.clone();
                match &mut next.0[removed].body {
                    Body::Record(fields) => drop(fields.remove(member)),
                    Body::Variant(constructors) => drop(constructors.remove(member)),
                    Body::Abstract | Body::Abbreviation(_) | Body::Constrained(..) => {}
                }
                out.push(next);
            }
            if let Body::Record(fields) = &group.0[removed].body
                && fields[member] != Field::plain(fields[member].ty.clone())
            {
                let mut next = group.clone();
                if let Body::Record(fields) = &mut next.0[removed].body {
                    fields[member] = Field::plain(fields[member].ty.clone());
                }
                out.push(next);
            }
            if let Body::Variant(constructors) = &group.0[removed].body {
                for part in 0..constructors[member].args.len() + 1 {
                    let mut next = group.clone();
                    if let Body::Variant(constructors) = &mut next.0[removed].body {
                        if part < constructors[member].args.len() {
                            constructors[member].args.remove(part);
                        } else if constructors[member].name.take().is_none() {
                            continue;
                        }
                    }
                    out.push(next);
                }
            }
        }
        let mut probe = group.clone();
        let count = types_of(&mut probe.0[removed].body).len();
        for at in 0..count {
            let mut next = group.clone();
            let ty = types_of(&mut next.0[removed].body).swap_remove(at);
            if *ty != T::Int {
                *ty = T::Int;
                out.push(next);
            }
            // Or by one of the types directly below it.
            let below = parts(types_of(&mut probe.0[removed].body).swap_remove(at)).len();
            for part in 0..below {
                let mut next = group.clone();
                let ty = types_of(&mut next.0[removed].body).swap_remove(at);
                *ty = parts(ty).swap_remove(part).clone();
                out.push(next);
            }
        }
    }
    out
}

/// The smallest group reached from `group` by steps of [`smaller`] on
/// which `differs` still holds. Ends: every step removes a declaration or
/// a member, turns a type that is not `int` into `int`, or replaces a type
/// by a part of it.
pub(crate) fn shrink(group: &Group, differs: &dyn Fn(&Group) -> bool) -> Group {
    let mut current = group.clone();
    'outer: loop {
        for candidate in smaller(&current) {
            if differs(&candidate) {
                current = candidate;
                continue 'outer;
            }
        }
        return current;
    }
}

/// The arguments put for the parameters of an abbreviation's body.
pub(crate) fn substitute(ty: &mut T, args: &[T]) {
    if let T::Var(index) = ty {
        *ty = args[*index as usize].clone();
        return;
    }
    parts(ty)
        .into_iter()
        .for_each(|part| substitute(part, args));
}

/// A recursive group without a cycle whose last declaration ties a type of
/// the group to its own expansion of 1 to 3 steps through one alias
/// variable: `(t1<int> as 'x0, <the body of t1 at int> as 'x0)`, in either
/// order, the arguments the declaration's parameters or types. While the
/// group is translated the variable of `t1`'s stub becomes the expansion;
/// `update_type` then unifies it with the type itself (compiler/ml/
/// typedecl.ml:105-119, 1588-1593), and a type is always an instance of
/// its own expansion: OCaml accepts every one.
pub(crate) fn generate_expansion(seed: u64) -> Group {
    let mut at = seed;
    loop {
        let mut group = generate_abbreviations(at);
        at += 1 << 32;
        without_aliases(&mut group);
        // One group, so that every declaration is a stub.
        for decl in &mut group.0 {
            decl.starts = Starts::And;
        }
        group.0[0].starts = Starts::Rec;
        let mut rng = Rng(at ^ 0x2545F4914F6CDD1D);
        let named: Vec<usize> = (0..group.0.len())
            .filter(|&index| matches!(group.0[index].body, Body::Abbreviation(_)))
            .collect();
        if cyclic(&group) || named.is_empty() {
            continue;
        }
        let target = named[rng.below(named.len() as u64) as usize];
        let args = (0..group.0[target].arity)
            .map(|_| match rng.below(4) {
                0 => T::Int,
                1 => T::Array(Box::new(T::Var(0))),
                other => T::Var(other as u8 - 2),
            })
            .collect();
        let reference = T::Ref(target, args);
        let mut expansion = reference.clone();
        for _ in 0..1 + rng.below(3) {
            let T::Ref(index, args) = &expansion else {
                break;
            };
            let Body::Abbreviation(body) = &group.0[*index].body else {
                break;
            };
            let mut body = body.clone();
            substitute(&mut body, args);
            expansion = body;
        }
        let mut pair = [reference, expansion].map(|ty| T::As(Box::new(ty), 0));
        if rng.below(2) == 0 {
            pair.reverse();
        }
        group.0.push(Decl {
            arity: 2,
            body: Body::Abbreviation(T::Tuple(pair.to_vec())),
            starts: Starts::And,
            signs: PLAIN,
        });
        return group;
    }
}

/// Whether some abbreviation of the group reaches itself through the
/// types of abbreviations (any position): the groups today's checker
/// refuses among the generated ones.
pub(crate) fn cyclic(group: &Group) -> bool {
    fn reaches(group: &Group, ty: &T, target: usize, seen: &mut Vec<usize>) -> bool {
        match ty {
            T::Int | T::Str | T::Bool | T::Unit | T::Var(_) | T::X(_) | T::Raw(_) | T::Univ(_) => {
                false
            }
            T::Labelled(params, result) => {
                params
                    .iter()
                    .any(|(_, param)| reaches(group, param, target, seen))
                    || reaches(group, result, target, seen)
            }
            T::Option(inner) | T::List(inner) | T::As(inner, _) | T::AsParam(inner, _) => {
                reaches(group, inner, target, seen)
            }
            T::Result(left, right) => {
                reaches(group, left, target, seen) || reaches(group, right, target, seen)
            }
            T::Ref(index, args) => {
                if *index == target {
                    return true;
                }
                if args.iter().any(|arg| reaches(group, arg, target, seen)) {
                    return true;
                }
                if seen.contains(index) {
                    return false;
                }
                seen.push(*index);
                match &group.0[*index].body {
                    Body::Abbreviation(body) => reaches(group, body, target, seen),
                    _ => false,
                }
            }
            T::Array(element) => reaches(group, element, target, seen),
            T::Tuple(elements) | T::Named(_, elements) => {
                elements.iter().any(|e| reaches(group, e, target, seen))
            }
            T::Arrow(param, result) => {
                reaches(group, param, target, seen) || reaches(group, result, target, seen)
            }
        }
    }
    group.0.iter().enumerate().any(|(index, decl)| match &decl.body {
        Body::Abbreviation(body) => reaches(group, body, index, &mut Vec::new()),
        _ => false,
    })
}

/// A group whose abbreviations name each other by their HEAD: `t0 = t1`,
/// .., `t<n-1> = t0`, of 1 to 40 declarations, with one parameter passed
/// along when the seed is odd. `Ctype.cyclic_abbrev` refuses the one of ONE
/// member inside `transl_declaration` (compiler/ml/typedecl.ml:773-778);
/// the others are `check_well_founded`'s (933-946, R5a-6): while the group
/// is translated the expansion of another member is its stub's variable.
/// The uniform seeds almost never draw either.
pub(crate) fn generate_head_cycle(seed: u64) -> Group {
    let count = 1 + (seed / 2 % 40) as usize;
    let arity = (seed % 2) as u8;
    recursive(
        (0..count)
            .map(|index| {
                let args = (0..arity).map(T::Var).collect();
                Decl {
                    arity,
                    body: Body::Abbreviation(T::Ref((index + 1) % count, args)),
                    starts: Starts::And,
                    signs: PLAIN,
                }
            })
            .collect(),
    )
}

/// A cycle of one member, which R5a-3 refuses: the last declaration of the
/// unit is a recursive group of its own whose manifest's head is itself, at
/// once, below an alias, or behind the abbreviation `t0<'p0> = 'p0` or a
/// chain of up to 8 of them. The declaration has 0 to 2 parameters.
pub(crate) fn generate_one_member_cycle(seed: u64) -> Group {
    let arity = (seed % 3) as u8;
    let links = (seed / 3 % 9) as usize;
    let mut decls: Vec<Decl> = (0..links)
        .map(|index| Decl {
            arity: 1,
            body: Body::Abbreviation(match index {
                0 => T::Var(0),
                _ => T::Ref(index - 1, vec![T::Var(0)]),
            }),
            starts: Starts::Type,
            signs: PLAIN,
        })
        .collect();
    let own = T::Ref(links, (0..arity).map(T::Var).collect());
    let own = if seed % 2 == 0 {
        own
    } else {
        T::As(Box::new(own), 0)
    };
    let body = match links {
        0 => own,
        _ => T::Ref(links - 1, vec![own]),
    };
    decls.push(Decl {
        arity,
        body: Body::Abbreviation(body),
        starts: Starts::Rec,
        signs: PLAIN,
    });
    Group(decls)
}

/// The abbreviations and the record that every unit of [`ring`] starts with,
/// each a group of its own: `t0` drops its argument, `t1` is its second, `t2`
/// swaps, `t3` repeats, `t4` drops through two others, `t5` is a record that
/// does not use its parameter, `t6` is its argument, and `t7` drops both by
/// giving one to `t1` and one to `t0`. `t8` drops both and has one variable
/// for its two parameters.
fn finished() -> Vec<Decl> {
    let var = T::Var;
    let bodies = [
        (1, Body::Abbreviation(T::Int)),
        (2, Body::Abbreviation(var(1))),
        (2, Body::Abbreviation(T::Tuple(vec![var(1), var(0)]))),
        (1, Body::Abbreviation(T::Tuple(vec![var(0), var(0)]))),
        (
            1,
            Body::Abbreviation(T::Ref(0, vec![T::Ref(3, vec![var(0)])])),
        ),
        (1, Body::Record(vec![Field::plain(T::Int)])),
        (1, Body::Abbreviation(var(0))),
        (
            2,
            Body::Abbreviation(T::Ref(1, vec![var(1), T::Ref(0, vec![var(0)])])),
        ),
        (
            2,
            Body::Abbreviation(T::Ref(0, vec![T::AsParam(Box::new(var(0)), 1)])),
        ),
    ];
    let decls = bodies.into_iter().map(|(arity, body)| Decl {
        arity,
        body,
        starts: Starts::Type,
        signs: PLAIN,
    });
    decls.collect()
}

/// A recursive group of 1 to 40 declarations (one in eight units more than
/// 4), each naming the next and the last the first, after the types of
/// [`finished`]. A link stands below up to 3 types: a tuple, an arrow, an
/// array or a use of a finished type in any of its arguments; with `hidden`,
/// one of them is an argument that the abbreviation drops, so that the ring
/// is no cycle and only the arguments are judged. One declaration in seven
/// is a record or a variant, through which a ring is no cycle. A link passes
/// the parameters on, turned round where the two declarations have them the
/// other way round; one in 30 (12 with `hidden`) passes something else,
/// and one unit in six has declarations of any arity. One in four has a
/// second use of any declaration of the group beside its link, one in
/// a unit of more than 4: OCaml and today's checker visit every way through the group, and
/// with 10 of them OCaml can need more than 10 seconds. One unit in ten has
/// uses of `t8`: with a link in it, which declines, or with nothing of the
/// group, which changes nothing.
///
/// With `wrapped`, one parameter in five is passed on through `t6`: the same
/// unit otherwise, and the same answer. Today's checker is not asked about
/// those: it compares the arguments of a recursive use without expanding
/// them, where OCaml does (`Ctype.equal`, compiler/ml/typedecl.ml:1020), and
/// refuses `type rec t<'p> = t0<t<t6<'p>>>`.
fn ring(seed: u64, hidden: bool, wrapped: bool) -> Group {
    let salt = if hidden {
        0x510E527FADE682D1
    } else {
        0x9B05688C2B3E6C1F
    };
    let mut rng = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) ^ salt);
    let mut decls = finished();
    let first = decls.len();
    let count = match rng.below(8) {
        0 => 5 + rng.below(36),
        _ => 1 + rng.below(4),
    } as usize;
    let arity = rng.below(3) as u8;
    let mixed = rng.below(6) == 0;
    // Its arity, and whether it has its parameters the other way round.
    let shapes: Vec<(u8, bool)> = (0..count)
        .map(|_| {
            let arity = if mixed { rng.below(3) as u8 } else { arity };
            (arity, rng.below(2) == 0)
        })
        .collect();
    let link = |rng: &mut Rng, from: usize, to: usize| {
        let ((own, turned), (arity, other)) = (shapes[from], shapes[to]);
        let args = (0..arity).map(|at| {
            if own == 0 || rng.below(if hidden { 12 } else { 30 }) == 0 {
                return if rng.below(2) == 0 || own == 0 {
                    T::Int
                } else {
                    T::Var(0)
                };
            }
            let var = if turned == other { at } else { arity - 1 - at };
            let var = T::Var(var.min(own - 1));
            match rng.below(5) {
                0 if wrapped => T::Ref(6, vec![var]),
                _ => var,
            }
        });
        T::Ref(first + to, args.collect())
    };
    // A stream of its own: the other units are what they were without it.
    let mut ties = Rng(seed ^ 0x1F83D9ABFB41BD6B);
    let tied = ties.below(10) == 0;
    let mut second = 0;
    for (index, &(arity, _)) in shapes.iter().enumerate() {
        let mut ty = link(&mut rng, index, (index + 1) % count);
        if rng.below(4) == 0 && (second == 0 || count <= 4) {
            second += 1;
            let to = rng.below(count as u64) as usize;
            let other = link(&mut rng, index, to);
            let other = if hidden || rng.below(2) == 0 {
                T::Ref(0, vec![other])
            } else {
                other
            };
            ty = T::Tuple(vec![ty, other]);
        }
        let layers = rng.below(3);
        let drops = if hidden {
            rng.below(layers + 1)
        } else {
            layers + 1
        };
        if tied {
            ty = match ties.below(4) {
                0 => T::Ref(8, vec![ty, T::Int]),
                _ => T::Tuple(vec![ty, T::Ref(8, vec![T::Str, T::Str])]),
            };
        }
        for layer in 0..=layers {
            if layer == drops {
                ty = match rng.below(4) {
                    0 => T::Ref(1, vec![ty, T::Str]),
                    1 => T::Ref(4, vec![ty]),
                    2 => T::Ref(7, vec![T::Int, ty]),
                    _ => T::Ref(0, vec![ty]),
                };
            } else if layer != layers {
                ty = match rng.below(12) {
                    0 => T::Tuple(vec![T::Int, ty]),
                    1 => T::Arrow(Box::new(ty), Box::new(T::Int)),
                    2 => T::Arrow(Box::new(T::Int), Box::new(ty)),
                    3 => T::Array(Box::new(ty)),
                    4 => T::Ref(1, vec![T::Int, ty]),
                    5 => T::Ref(2, vec![T::Int, ty]),
                    6 => T::Ref(3, vec![ty]),
                    7 => T::Ref(5, vec![ty]),
                    8 => T::Ref(6, vec![ty]),
                    9 => T::Ref(1, vec![ty, T::Int]),
                    10 => T::Ref(0, vec![ty]),
                    _ => T::Tuple(vec![ty, T::Str]),
                };
            }
        }
        let body = match rng.below(14) {
            0 => Body::Record(vec![Field::plain(ty)]),
            1 => Body::Variant(vec![Constructor {
                name: None,
                args: vec![ty],
            }]),
            _ => Body::Abbreviation(ty),
        };
        decls.push(Decl {
            arity,
            body,
            starts: if index == 0 { Starts::Rec } else { Starts::And },
            signs: PLAIN,
        });
    }
    Group(decls)
}

/// [`ring`]: cycles of 1 to 40 members, and rings that are none.
pub(crate) fn generate_ring(seed: u64) -> Group {
    ring(seed, false, false)
}

/// [`ring`] with `hidden`: recursion that no expansion follows, with its own
/// arguments and with others.
pub(crate) fn generate_hidden_ring(seed: u64) -> Group {
    ring(seed, true, false)
}

/// A unit of either class with wrapped parameters, and the same without.
pub(crate) fn generate_wrapped_ring(seed: u64, hidden: bool) -> [Group; 2] {
    [ring(seed, hidden, true), ring(seed, hidden, false)]
}

/// A sign on one parameter in three.
fn sign(rng: &mut Rng, group: &mut Group) {
    for decl in &mut group.0 {
        for sign in decl.signs.iter_mut().take(usize::from(decl.arity)) {
            *sign = match rng.below(6) {
                0 => Sign::Plus,
                1 => Sign::Minus,
                _ => Sign::None,
            };
        }
    }
}

/// The unit of a seed for variances and immediacy (R5a-7): one of
/// [`generate_variants`], which has mutable fields, arrows with labels,
/// parameters that are not used and constant constructors, without a cycle
/// of abbreviations as far as the seed allows, and signs ([`sign`]).
pub(crate) fn generate_signs(seed: u64) -> Group {
    let mut at = seed;
    let mut group = loop {
        let group = generate_variants(at);
        if !cyclic(&group) {
            break group;
        }
        at += 1 << 32;
    };
    sign(&mut Rng(seed ^ 0x1F83D9ABFB41BD6B), &mut group);
    group
}

/// A recursive group of 2 to 12 declarations, most of them records and
/// variants, each naming the next one or two with its parameters: as they
/// are, changed, one twice, below an arrow, an array or a type of its own
/// group. What a parameter is depends on the end of the way, so OCaml needs
/// a round for each step. The last has something of its own: a mutable
/// field, an arrow, a phantom parameter. One unit in four has signs.
pub(crate) fn generate_rounds(seed: u64) -> Group {
    let mut rng = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) ^ 0x5BE0CD19137E2179);
    let count = 2 + rng.below(11) as usize;
    let mut decls = Vec::new();
    for index in 0..count {
        let mut fields = Vec::new();
        for _ in 0..1 + rng.below(2) {
            let to = match rng.below(4) {
                0 => rng.below(count as u64) as usize,
                _ => (index + 1) % count,
            };
            let (left, right) = match rng.below(6) {
                0 | 1 => (T::Var(0), T::Var(1)),
                2 | 3 => (T::Var(1), T::Var(0)),
                4 => (T::Var(0), T::Var(0)),
                _ => (T::Arrow(Box::new(T::Var(1)), Box::new(T::Int)), T::Var(0)),
            };
            let next = T::Ref(to, vec![left, right]);
            fields.push(match rng.below(6) {
                0 => T::Arrow(Box::new(next), Box::new(T::Int)),
                1 => T::Option(Box::new(next)),
                2 => T::Tuple(vec![T::Int, next]),
                _ => next,
            });
        }
        if index + 1 == count || rng.below(6) == 0 {
            fields.push(match rng.below(4) {
                0 => T::Array(Box::new(T::Var(0))),
                1 => T::Arrow(Box::new(T::Var(1)), Box::new(T::Var(0))),
                2 => T::Var(rng.below(2) as u8),
                _ => T::Int,
            });
        }
        let body = match rng.below(5) {
            // A cycle of abbreviations only is refused; a tuple is not one.
            0 if index % 3 == 1 => Body::Abbreviation(T::Tuple(fields)),
            0 | 1 => Body::Variant(vec![
                Constructor {
                    name: None,
                    args: fields,
                },
                Constructor {
                    name: None,
                    args: Vec::new(),
                },
            ]),
            _ => Body::Record(
                fields
                    .into_iter()
                    .map(|ty| Field {
                        mutable: rng.below(8) == 0,
                        optional: false,
                        ..Field::plain(ty)
                    })
                    .collect(),
            ),
        };
        decls.push(Decl {
            arity: 2,
            body,
            starts: if index == 0 { Starts::Rec } else { Starts::And },
            signs: PLAIN,
        });
    }
    let mut group = Group(decls);
    if rng.below(4) == 0 {
        sign(&mut rng, &mut group);
    }
    group
}

/// The slice whose bodies are being judged: what of a verdict is
/// compared (CHECKER_REWRITE 10.6).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Stage {
    /// R5a-3, R5a-4, R5a-5: kind, arity, parameters, manifest and
    /// members of an accepted group; a rejection is compared only for a
    /// class of seeds whose fault these slices find
    /// ([`Refusals::OfTheSlice`]).
    Shapes,
    /// R5a-6 and R5a-8: the same text, and every rejection.
    WellFounded,
    /// R5a-7 on: the whole canonical text (variance, immediacy and the
    /// representation word included), and every rejection.
    Properties,
}

/// The text of the oracle's own that both sides print: the item lines
/// of a canonical signature (the part after `== items`; the `== printed`
/// block repeats them in source syntax), and before
/// [`Stage::Properties`] without what R5a-7 computes: the `variance`
/// line of a declaration is dropped and its `params` line ends after
/// the privacy word (`immediate=..` and the representation word are
/// cut). The new checker keeps no attribute but that a declaration has an
/// `@immediate`, so of the attributes one line says that and no more.
pub(crate) fn stage_text(canonical: &str, stage: Stage) -> String {
    let items = match canonical.find("== items\n") {
        Some(at) => &canonical[at + "== items\n".len()..],
        None => canonical,
    };
    let mut out = String::with_capacity(items.len());
    for line in items.lines() {
        let trimmed = line.trim_start();
        if trimmed.starts_with('@') {
            // Of a declaration, whose lines before its attributes are these;
            // not of a member.
            let last = out.lines().next_back().unwrap_or("").trim_start();
            let declaration = ["params [", "variance [", "shape ", "manifest "]
                .iter()
                .any(|word| last.starts_with(word));
            if declaration && trimmed.split(' ').next() == Some("@immediate") {
                let indent = &line[..line.len() - trimmed.len()];
                let _ = writeln!(out, "{indent}@immediate");
            }
            continue;
        }
        if stage >= Stage::Properties {
            out.push_str(line);
            out.push('\n');
            continue;
        }
        if trimmed.starts_with("variance [") {
            continue;
        }
        match (trimmed.starts_with("params ["), line.find(" immediate=")) {
            (true, Some(at)) => out.push_str(&line[..at]),
            _ => out.push_str(line),
        }
        out.push('\n');
    }
    out
}

/// The canonical text of today's checker without the positions `@n` it
/// writes after the components of a path. The paths are compared as they are.
pub(crate) fn without_positions(text: &str) -> String {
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

/// What a comparison of two verdicts says at a stage.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Agreement {
    Same,
    Differ,
    /// Before [`Stage::WellFounded`], today's checker refuses the group,
    /// maybe for a check that is not built. Nothing is compared.
    RefusedLater,
    /// The new side declined: nothing is compared, and nothing agrees.
    Declined(Declined),
}

/// Whose fault a refusal of a class of seeds is, before
/// [`Stage::WellFounded`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Refusals {
    /// Not known: a group today's checker refuses and the new one accepts
    /// is a later slice's ([`Agreement::RefusedLater`]).
    OfAnySlice,
    /// The class is built to be refused by the slices up to R5a-3: both
    /// must refuse.
    OfTheSlice,
}

/// Compare today's verdict with the new checker's for a group at a
/// stage. A refusal of the new side is always compared.
pub(crate) fn agree(stage: Stage, refusals: Refusals, old: &Verdict, new: &Verdict) -> Agreement {
    match (old, new) {
        (_, Verdict::Declined(reason)) => Agreement::Declined(*reason),
        (Verdict::Rejected, Verdict::Rejected) => Agreement::Same,
        (Verdict::Rejected, _) if stage == Stage::Shapes && refusals == Refusals::OfAnySlice => {
            Agreement::RefusedLater
        }
        (Verdict::Accepted(old), Verdict::Accepted(new))
            if stage_text(old, stage) == stage_text(new, stage) =>
        {
            Agreement::Same
        }
        _ => Agreement::Differ,
    }
}

/// The text of a declaration's types with every type written where it is
/// used again: `&n(..)` names one and `@n` stands for the last of that number.
/// Inside itself it stays a name, counted from the inside. `None` above
/// 1 << 20 bytes.
fn unshared(text: &str) -> Option<String> {
    let mut out = String::with_capacity(text.len());
    // By number: where the type starts and ends in `out`.
    let mut types: Vec<std::ops::Range<usize>> = Vec::new();
    // The parentheses under way, those of a type with its number.
    let mut open: Vec<Option<usize>> = Vec::new();
    let mut chars = text.chars().peekable();
    while let Some(next) = chars.next() {
        let mut number = None;
        while let Some(digit) = chars.peek().and_then(|digit| digit.to_digit(10)) {
            if !matches!(next, '&' | '@') {
                break;
            }
            number = Some(number.unwrap_or(0) * 10 + digit as usize);
            chars.next();
        }
        match (next, number) {
            ('&', Some(number)) => {
                assert_eq!(chars.next(), Some('('), "{text}");
                types.resize(types.len().max(number + 1), 0..0);
                types[number] = out.len()..usize::MAX;
                open.push(Some(number));
            }
            ('@', Some(number)) if types[number].end == usize::MAX => {
                let inside = open.iter().rev().flatten().position(|&at| at == number);
                out.push_str(&format!("@{}", inside.expect("under way")));
            }
            ('@', Some(number)) => {
                let shared = out[types[number].clone()].to_string();
                out.push_str(&shared);
            }
            ('(', _) => {
                open.push(None);
                out.push('(');
            }
            (')', _) => match open.pop().expect("an open parenthesis") {
                Some(number) => types[number].end = out.len(),
                None => out.push(')'),
            },
            _ => out.push(next),
        }
        if out.len() > 1 << 20 {
            return None;
        }
    }
    Some(out)
}

/// `text` without the arguments of the uses of the types in `names`.
fn without_arguments(text: &str, names: &[String]) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(next) = rest.chars().next() {
        let word = rest.len() - rest.trim_start_matches(|at: char| at.is_ascii_alphanumeric() || at == '_').len();
        let (word, after) = rest.split_at(word.max(next.len_utf8()));
        out.push_str(word);
        rest = after;
        if !names.iter().any(|name| name == word) || !rest.starts_with('<') {
            continue;
        }
        let (mut depth, mut before) = (0, ' ');
        let end = rest.find(|at: char| {
            depth += i32::from(at == '<') - i32::from(at == '>' && before != '=');
            before = at;
            depth == 0
        });
        rest = &rest[end.expect("a closing bracket") + 1..];
    }
    out
}

/// Both accept, with one text but for the arguments of uses of constrained
/// abbreviations: an argument equal to a part of a parameter is written there
/// as either.
fn spells(stage: Stage, group: &Group, old: &Verdict, new: &Verdict) -> bool {
    let constrained = |decl: &Decl| match &decl.body {
        Body::Constrained(body, _) => matches!(**body, Body::Abbreviation(_)),
        _ => false,
    };
    let names: Vec<String> = (0..group.0.len())
        .filter(|&at| constrained(&group.0[at]))
        .map(|at| format!("t{at}"))
        .collect();
    let text = |text: &str| {
        let text = without_arguments(&unshared(&stage_text(text, stage))?, &names);
        // The number of a variable counts those before it, of the arguments
        // too.
        let mut seen: Vec<&str> = Vec::new();
        let mut out = String::new();
        for (at, piece) in text.split('\'').enumerate() {
            let digits = piece.len() - piece.trim_start_matches(|at: char| at.is_ascii_digit()).len();
            let (number, rest) = piece.split_at(digits);
            if at != 0 && digits != 0 {
                let number = seen.iter().position(|&other| other == number).unwrap_or_else(|| {
                    seen.push(number);
                    seen.len() - 1
                });
                let _ = write!(out, "'{number}");
            }
            out.push_str(rest);
        }
        Some(out)
    };
    match (old, new) {
        (Verdict::Accepted(old), Verdict::Accepted(new)) => {
            let old = text(old);
            old.is_some() && old == text(new)
        }
        _ => false,
    }
}

/// Both accept, with texts that differ only in what is one node and what is
/// two of one content.
pub(crate) fn shares(stage: Stage, old: &Verdict, new: &Verdict) -> bool {
    match (old, new) {
        (Verdict::Accepted(old), Verdict::Accepted(new)) => {
            let old = unshared(&stage_text(old, stage));
            old.is_some() && old == unshared(&stage_text(new, stage))
        }
        _ => false,
    }
}

/// A reported difference: the seed, the shrunk group and the two
/// verdicts on its text.
pub(crate) struct Difference {
    pub seed: u64,
    pub group: Group,
    pub old: Verdict,
    pub new: Verdict,
}

/// What the seeds of a run without a difference said; the first seven
/// numbers add up to the seeds.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Tally {
    /// Both accept with one text.
    pub accepted: u32,
    /// Both refuse.
    pub refused: u32,
    /// [`Agreement::RefusedLater`].
    pub refused_later: u32,
    /// Both accept, with one text but for the nodes that are shared: today's
    /// checker unifies the arguments of a constrained type with each other,
    /// which makes equal ones one node.
    pub shared: u32,
    /// Both accept, with one text but for the arguments of uses of
    /// constrained abbreviations (`type rec t0<'p> = int constraint 'p =
    /// t0<'x>` is printed with `t0<t0<'b>>` by today's checker).
    pub spelled: u32,
    /// Declined for any other reason.
    pub declined: u32,
    /// Of the seeds not declined, those with an abbreviation and a record or
    /// variant that name each other, and those of them both accept.
    pub mutual: u32,
    pub mutual_accepted: u32,
}

impl Tally {
    /// The seeds the new side did not decline.
    pub fn judged(&self) -> u32 {
        self.accepted + self.refused + self.refused_later
    }
}

/// Run `judge` beside today's checker on the groups `make` gives for
/// `seeds`, at `stage`: what they said, or the first difference, shrunk.
pub(crate) fn first_difference(
    seeds: std::ops::Range<u64>,
    make: &dyn Fn(u64) -> Group,
    refusals: Refusals,
    stage: Stage,
    judge: &dyn Fn(&str) -> Verdict,
) -> Result<Tally, Box<Difference>> {
    first_difference_from(seeds, make, refusals, stage, &old_judge, judge)
}

/// [`first_difference`] with today's checker as `old_judge` drives it.
pub(crate) fn first_difference_from(
    seeds: std::ops::Range<u64>,
    make: &dyn Fn(u64) -> Group,
    refusals: Refusals,
    stage: Stage,
    old_judge: &dyn Fn(&str) -> Verdict,
    judge: &dyn Fn(&str) -> Verdict,
) -> Result<Tally, Box<Difference>> {
    let judged = |group: &Group| {
        let text = source(group);
        let new = judge(&text);
        // What the new side declines is compared with nothing: today's
        // checker is not asked.
        if let Verdict::Declined(reason) = new {
            return (Agreement::Declined(reason), false);
        }
        let old = old_judge(&text);
        (agree(stage, refusals, &old, &new), new == Verdict::Rejected)
    };
    let shares = |group: &Group| {
        let text = source(group);
        shares(stage, &old_judge(&text), &judge(&text))
    };
    let spells = |group: &Group| {
        let text = source(group);
        spells(stage, group, &old_judge(&text), &judge(&text))
    };
    let mut tally = Tally::default();
    for seed in seeds {
        let group = make(seed);
        let verdict = judged(&group);
        if !matches!(verdict.0, Agreement::Declined(_)) && names_each_other(&group) {
            tally.mutual += 1;
            tally.mutual_accepted += u32::from(verdict == (Agreement::Same, false));
        }
        match verdict {
            (Agreement::Same, false) => tally.accepted += 1,
            (Agreement::Same, true) => tally.refused += 1,
            (Agreement::RefusedLater, _) => tally.refused_later += 1,
            (Agreement::Declined(_), _) => tally.declined += 1,
            (Agreement::Differ, _) if shares(&group) => tally.shared += 1,
            (Agreement::Differ, _) if spells(&group) => tally.spelled += 1,
            (Agreement::Differ, _) => {
                let group = shrink(&group, &|group| {
                    judged(group).0 == Agreement::Differ
                        && !shares(group)
                        && !spells(group)
                });
                let text = source(&group);
                let (old, new) = (old_judge(&text), judge(&text));
                return Err(Box::new(Difference {
                    seed,
                    group,
                    old,
                    new,
                }));
            }
        }
    }
    Ok(tally)
}

/// The new checker as a judge: one worker checks unit after unit through
/// `Worker::check_unit`, as a build has it.
pub(crate) struct NewSide {
    pub worker: Worker,
    /// The units its units can name.
    pub units: Published,
    /// By type index, of a declaration in a module of the unit: its path. A
    /// type without one is printed by its name.
    pub own_paths: Vec<String>,
}

impl std::ops::Deref for NewSide {
    type Target = Worker;
    fn deref(&self) -> &Worker {
        &self.worker
    }
}

impl std::ops::DerefMut for NewSide {
    fn deref_mut(&mut self) -> &mut Worker {
        &mut self.worker
    }
}

/// Whose nodes [`NewSide::print`] prints.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Nodes {
    /// A declaration's own: every one is generic, and a variable's name is
    /// printed.
    Declaration,
    /// A value's own: a part that a later item gave its type is not generic.
    Value,
    /// An instance: no name is printed.
    Instance,
}

/// Units today's checker compiled, for both sides: its registry of them, and
/// their segments.
pub(crate) struct Library {
    pub registry: ModuleRegistry,
    pub segments: Vec<(String, Arc<Segment>)>,
}

/// A unit of a package with JavaScript, which a unit of another package can import: one of
/// no package has to be a file, and the compile of a unit that uses it ends without
/// JavaScript.
pub fn in_package(info: InMemoryModuleInfo) -> InMemoryModuleInfo {
    let output = |module_system| CmjPackageInfo {
        module_system,
        path: ".".into(),
        suffix: ".js".into(),
    };
    info.with_package("library".into(), "library".into(), Some(".js".into()))
        .with_package_outputs(vec![
            output(CmjPackageModuleSystem::EsModule),
            output(CmjPackageModuleSystem::CommonJs),
        ])
}

impl Library {
    /// Compile `units`, name and source, in order: each can name those
    /// before it.
    pub fn new(units: &[(&str, &str)]) -> Library {
        let mut library = Library {
            registry: ModuleRegistry::new(),
            segments: Vec::new(),
        };
        for &(name, text) in units {
            let added = library.add(name, text, &old_options());
            added.unwrap_or_else(|error| panic!("{name}: {error}"));
        }
        library
    }

    /// One unit more, or another of its name.
    pub fn add(
        &mut self,
        name: &str,
        text: &str,
        options: &CompilerOptions,
    ) -> Result<(), String> {
        let file = format!("{name}.res");
        let registry = &self.registry;
        let compiled =
            compile_source_in_process(text, &file, name, options, registry, false, None)
                .map_err(|error| error.to_string())?;
        let unit = compiled.pers_struct.expect("a published unit");
        self.segments.retain(|(other, _)| other != name);
        self.segments.push((name.to_string(), segment_of(name, &unit)));
        self.registry.register_module_arc(
            name,
            unit,
            in_package(InMemoryModuleInfo::new(file.into(), true, Default::default(), false)),
        );
        Ok(())
    }

    /// A worker of the new checker whose units can name these.
    pub fn worker(&self) -> NewSide {
        let mut side = NewSide::new();
        side.units.list = self.segments.clone();
        side
    }
}

/// A [`UnitSource`] over a list of published units.
#[derive(Default)]
pub(crate) struct Published {
    pub list: Vec<(String, Arc<Segment>)>,
    /// How often a unit was asked for.
    pub asked: u32,
}

impl UnitSource for Published {
    fn segment(&mut self, name: &str) -> Option<Arc<Segment>> {
        self.asked += 1;
        let found = self.list.iter().find(|(unit, _)| unit == name);
        found.map(|(_, segment)| segment.clone())
    }
}

/// A unit of a test, parsed.
pub(crate) fn parsed(text: &str) -> (ParseArena, Vec<StructureItem>) {
    let mut parser = Parser::new("Case.res", text);
    let structure = module::parse_structure(&mut parser);
    assert!(!parser.has_errors(), "a program of a test parses: {text}");
    let mut arena = parser.into_arena();
    // The frontend makes a module and an `open!` of it.
    if text.contains("%%private") {
        let mapped = crate::binary_ast::ppx::rewrite_structure(&structure, &mut arena, false);
        let structure = mapped.unwrap_or_else(|_| panic!("the frontend refuses {text}"));
        return (arena, structure);
    }
    (arena, structure)
}

/// An implementation without an interface that opens nothing.
pub(crate) fn unit_of<'a>(arena: &'a ParseArena, structure: &'a [StructureItem]) -> Unit<'a> {
    Unit {
        name: "Case",
        arena,
        items: Items::Implementation(structure),
        has_interface: false,
        keep_locations: true,
        warnings: &crate::tc::warnings::UNSET,
        opens: Opens {
            nopervasives: true,
            modules: &[],
        },
    }
}

impl NewSide {
    pub fn new() -> NewSide {
        NewSide {
            worker: Worker::new(),
            units: Published::default(),
            own_paths: Vec::new(),
        }
    }

    /// What the unit `text` stopped for, or every declaration's lines of the
    /// canonical signature. The worker is left as the unit left it.
    pub fn check(&mut self, text: &str) -> Result<String, Stop> {
        self.check_with_arena(text).0
    }

    /// [`NewSide::check`], and the arena the unit was parsed into, which
    /// has the locations of its warnings.
    pub fn check_with_arena(&mut self, text: &str) -> (Result<String, Stop>, ParseArena) {
        let (arena, structure) = parsed(text);
        let unit = unit_of(&arena, &structure);
        let result = self.worker.walk(&unit, &mut self.units);
        let result = result.map(|()| self.signature(unit.items));
        (result, arena)
    }

    /// Check a unit that is accepted and print nothing: the step tests' way
    /// to an installed declaration.
    pub fn check_only(&mut self, text: &str) {
        let (arena, structure) = parsed(text);
        let unit = unit_of(&arena, &structure);
        let result = self.worker.walk(&unit, &mut self.units);
        result.expect("accepted");
    }

    /// The declarations of the unit just checked, in order.
    fn signature(&mut self, items: Items<'_>) -> String {
        let mut out = String::new();
        for at in 0..self.worker.w.groups.len() {
            let group = self.worker.w.groups[at];
            let (recursive, declarations) = items.group(group.item).unwrap();
            for at in 0..declarations.len() as u32 {
                let word = match (at, recursive) {
                    (0, true) => "TrecFirst",
                    (0, false) => "TrecNot",
                    _ => "TrecNext",
                };
                self.declaration(&mut out, group.first + at, word);
            }
        }
        out
    }

    /// The verdict of `Worker::check_unit`, which leaves the worker reset.
    pub fn judge(&mut self, text: &str) -> Verdict {
        let (arena, structure) = parsed(text);
        let unit = unit_of(&arena, &structure);
        let result = self.worker.check_unit(&unit, &mut self.units);
        let verdict = match result.map(Checked::keep) {
            Ok(()) => Verdict::Accepted(self.signature(unit.items)),
            Err(Stop::Error) => Verdict::Rejected,
            Err(Stop::Declined(reason)) => Verdict::Declined(reason),
            Err(Stop::General) => unreachable!("no derived item"),
        };
        self.reset();
        verdict
    }

    /// The lines of one installed declaration in the syntax of today's
    /// canonical signature (`types/canonical_sig.rs`), for what the slices
    /// up to R5a-5 fill: its nodes are printed, and what an expansion
    /// ([`super::expand::Manifest`]) or a member's use
    /// ([`NewSide::used_member`]) instantiates is instantiated and must be
    /// the same types. That two members, or a member and a parameter, share a
    /// node is read off the declaration's own nodes, which are printed with
    /// one numbering.
    pub fn declaration(&mut self, out: &mut String, type_index: u32, word: &str) {
        let row = self.decls.row_of(type_index);
        let info = self.c.types.info(type_index);
        assert_eq!(info.arity, row.arity);
        let (first, arity) = (row.params as usize, usize::from(row.arity));
        let mut roots = self.decls.params[first..first + arity].to_vec();
        let members = row.members as usize..(row.members + row.member_len) as usize;
        let members = self.decls.members[members].to_vec();
        if row.manifest.0 != NONE {
            roots.push(row.manifest);
        }
        for (at, member) in members.iter().enumerate() {
            roots.extend(member.stated().map(|at| self.decls.types[at]));
            roots.extend_from_slice(&self.decls.types[self.declared_types(row, at)]);
        }
        let mut printed = self.print(&roots, Nodes::Declaration).into_iter();
        if row.manifest.0 != NONE {
            let manifest = self.c.types.manifests[info.manifest as usize];
            let base = self.c.g.nodes.len() as u32;
            self.c.g.instance(manifest.template);
            let node = |reference: Ty| {
                assert_ne!(
                    reference.0 & (1 << 30),
                    0,
                    "a template of a generalized type is closed"
                );
                Ty(base + (reference.0 & !(1 << 30)))
            };
            let params = manifest.params as usize;
            let mut instance: Vec<Ty> = self.c.types.roots[params..params + arity]
                .iter()
                .map(|&root| node(root))
                .collect();
            instance.push(node(manifest.body));
            assert_eq!(
                self.print(&instance, Nodes::Instance),
                // Without the members of a type that repeats another.
                self.print(&roots[..=arity], Nodes::Instance)
            );
        }
        for member in &members {
            self.used_member(type_index, row.kind, &roots[..arity], member);
        }
        let name = self.scopes.names.text(row.name);
        let params: Vec<String> = printed.by_ref().take(arity).collect();
        let _ = writeln!(out, "type {name} {word}");
        let private = if row.flags & PRIVATE != 0 {
            "Private"
        } else {
            "Public"
        };
        let immediate = row.flags & IMMEDIATE != 0;
        assert_eq!(info.reserved & IMMEDIATE_TYPE != 0, immediate);
        let _ = writeln!(
            out,
            "  params [{}] arity={arity} {private} immediate={immediate} {}",
            params.join(", "),
            match self.decls.representation(type_index) {
                Some(row) if row.unboxed => "Unboxed",
                _ => "Boxed",
            }
        );
        let variances = self.c.types.variances[type_index as usize] as usize;
        let variances = &self.c.types.occurs[variances..variances + arity];
        let _ = writeln!(
            out,
            "  variance {:?}",
            variances
                .iter()
                .map(|&bits| crate::types::Variance::from_bits(bits))
                .collect::<Vec<_>>()
        );
        match self.decls.shape(type_index) {
            ValueShape::Unstated => {}
            ValueShape::NeverUndefined => out.push_str("  shape never-undefined\n"),
            ValueShape::RecognizedAs(shape) => {
                let text = crate::types::canonical_sig::block_type_text(&shape.block_type);
                let _ = writeln!(out, "  shape {text}");
            }
        }
        if row.manifest.0 != NONE {
            let _ = writeln!(out, "  manifest {}", printed.next().unwrap());
        }
        if row.flags & MARKED_IMMEDIATE != 0 {
            out.push_str("  @immediate\n");
        }
        match row.kind {
            ABSTRACT => out.push_str("  abstract\n"),
            RECORD => {
                out.push_str(if self.decls.representation(type_index).is_some() {
                    "  record RecordUnboxed(false)\n"
                } else if row.flags & RECORD_ARRAY != 0 {
                    "  record RecordArray\n"
                } else {
                    "  record RecordRegular\n"
                });
                let types: Vec<String> = printed.by_ref().take(members.len()).collect();
                self.labels(out, type_index, "    ", &types);
            }
            VARIANT => {
                let named: Vec<(&str, bool)> = members
                    .iter()
                    .map(|member| {
                        (
                            self.scopes.names.text(member.name),
                            member.types().is_empty(),
                        )
                    })
                    .collect();
                let represented = self.decls.representation(type_index);
                let layout = match represented.and_then(|row| row.layout.as_ref()) {
                    Some(layout) => crate::types::canonical_sig::layout_text(layout),
                    None => plain_layout(&named),
                };
                let _ = writeln!(out, "  variant {layout}");
                for (at, (member, (name, _))) in members.iter().zip(named).enumerate() {
                    let tag = represented.and_then(|row| row.tags[at].as_ref());
                    let result = match member.stated() {
                        Some(_) => format!(": {}", printed.next().unwrap()),
                        None => String::new(),
                    };
                    let _ = writeln!(out, "    constructor {name} tag={tag:?}{result}");
                    let types = self.declared_types(row, at).len();
                    let args: Vec<String> = printed.by_ref().take(types).collect();
                    if member.flags & MEMBER_INLINE != 0 {
                        out.push_str("      args record\n");
                        let record = self.decls.inline_type(&self.c.g, row.members + at as u32);
                        self.labels(out, record, "        ", &args);
                        continue;
                    }
                    if !args.is_empty() {
                        let _ = writeln!(out, "      args ({})", args.join(", "));
                    }
                }
            }
            kind => panic!("no slice of R5a makes the kind {kind}"),
        }
    }

    /// The types member `at` of the declaration `row` is declared with: those of the
    /// fields of an inline record.
    fn declared_types(&self, row: DeclRow, at: usize) -> std::ops::Range<usize> {
        let member = row.members + at as u32;
        self.decls.declared_types(&self.c.g, member).0
    }

    /// The lines of the labels of a record, whose types are `types`.
    fn labels(&self, out: &mut String, record: u32, indent: &str, types: &[String]) {
        let row = self.decls.row_of(record);
        for (at, ty) in types.iter().enumerate() {
            let at = row.members + at as u32;
            let member = self.decls.members[at as usize];
            let runtime = (member.flags & MEMBER_RENAMED != 0)
                .then(|| self.scopes.names.text(self.decls.runtime_name(at)));
            let mutability = match member.flags & MEMBER_MUTABLE {
                0 => "Immutable",
                _ => "Mutable",
            };
            let _ = writeln!(
                out,
                "{indent}label {} runtime={runtime:?} {mutability} optional={}: {ty}",
                self.scopes.names.text(member.name),
                member.flags & MEMBER_OPTIONAL != 0,
            );
        }
    }

    /// One use of a member of declaration `type_index`, of kind `kind`, as
    /// `Checker::instance_label` or `Checker::instance_constructor` gives
    /// it: a type of the declaration over parameters of its own, which the
    /// arguments share with it, and with each other, as the member's nodes
    /// share `params`; and for a polymorphic field, its body with a new
    /// variable for each bound one.
    fn used_member(&mut self, type_index: u32, kind: u8, params: &[Ty], member: &MemberRow) {
        let result = self.c.g.nodes[member.result.0 as usize];
        assert_eq!(
            (result.head, result.a),
            (CONSTR | (params.len() as u32) << 8, type_index)
        );
        let base = self.c.g.nodes.len() as u32;
        let types = self.decls.types[member.types()].to_vec();
        let types = &types[..];
        // The result it states has arguments of its own.
        let params = match member.stated() {
            Some(_) => self.c.g.lists[result.b as usize + 1..][..params.len()].to_vec(),
            None => params.to_vec(),
        };
        let params = &params[..];
        let mut own = params.to_vec();
        let mut bound = 0;
        let mut copies = Vec::new();
        let result = if kind == VARIANT {
            own.extend_from_slice(types);
            self.c
                .instance_constructor(types, member.result, &mut copies)
        } else {
            let ty = self.c.g.repr(types[0]);
            let node = self.c.g.nodes[ty.0 as usize];
            let poly = node.head & EXTENDED != 0
                && self.c.extras.descriptors[node.a as usize] == ExtraDescriptor::Poly;
            if poly {
                // The body, then the bound variables.
                bound = node.arity() as usize - 1;
                own.extend_from_slice(&self.c.g.lists[node.b as usize..][..node.arity() as usize]);
            } else {
                own.push(ty);
            }
            let (argument, result) = self.c.instance_label(false, ty, member.result, &mut copies);
            copies.insert(0, argument);
            result
        };
        let node = self.c.g.nodes[result.0 as usize];
        assert_eq!((node.tag(), node.a), (CONSTR, type_index));
        let args = &self.c.g.lists[node.b as usize + 1..][..node.arity() as usize];
        let mut instance = args.to_vec();
        instance.extend(copies);
        assert!(
            instance.iter().all(|&ty| self.c.g.repr(ty).0 >= base),
            "every node is the instance's own"
        );
        // A universal variable the field does not bind stays one: it left
        // its binder through an argument an abbreviation drops.
        let types = own;
        let mut own = self.print(&types, Nodes::Instance);
        let bound = own.split_off(own.len() - bound);
        let left = |text: &String| bound.iter().any(|variable| with_variable(text, variable) != *text);
        if own[..params.len()].iter().any(left) {
            // So can one the field binds: it stays one in the parameter and
            // is new in the body, so the two share nothing it is below.
            for at in 0..params.len() {
                let [copy, param] = [instance[at], types[at]].map(|ty| self.print(&[ty], Nodes::Instance));
                assert_eq!(copy, param);
            }
            let mut body = self.print(&types[params.len()..], Nodes::Instance);
            let bound = body.split_off(1);
            for variable in &bound {
                body[0] = with_variable(&body[0], variable);
            }
            body.extend(bound.iter().map(|variable| variable.replace('!', "'")));
            let copy = self.print(&instance[params.len()..], Nodes::Instance);
            assert_eq!(trees(&copy), trees(&body));
            return;
        }
        for text in &mut own {
            for variable in &bound {
                *text = with_variable(text, variable);
            }
        }
        let polymorphic = !bound.is_empty();
        own.extend(bound.iter().map(|variable| variable.replace('!', "'")));
        let copy = self.print(&instance, Nodes::Instance);
        if polymorphic {
            // A node that holds a bound variable is copied once for each place it
            // stands in (`copy_sep`, compiler/ml/ctype.ml:1033).
            assert_eq!(trees(&copy), trees(&own));
        } else {
            assert_eq!(copy, own);
        }
    }

    /// The path of a type of another unit, as its row spells it.
    pub fn foreign_path(&self, type_index: u32) -> String {
        let mut rows = self.st.foreign.rows.iter();
        let row = rows.find(|row| row.type_index == type_index);
        let row = row.expect("a type of another unit");
        let unit = &self.scopes.units[row.unit as usize];
        let mut out = String::new();
        if row.instance == NONE {
            out.push_str(self.scopes.names.text(unit.name));
            write_declared(&mut out, &unit.segment, ExportKind::Type, row.declaration);
        } else {
            let instance = self.st.foreign.instances.instances[row.instance as usize];
            self.write_module(&mut out, instance.module);
            write_item(&mut out, &unit.segment, ExportKind::Type, row.declaration);
        }
        out
    }

    /// The declarations and the translation of the annotations of `arena`.
    pub fn parts<'a>(&'a mut self, arena: &'a ParseArena) -> (&'a mut Decls, Annot<'a>) {
        let Worker {
            c,
            scopes,
            decls,
            st,
            ..
        } = &mut self.worker;
        let annot = Annot {
            c,
            scopes,
            arena,
            st,
            units: &mut self.units,
        };
        (decls, annot)
    }

    /// Open the module a path names in the current scope, as an `open` item
    /// will (R5b).
    pub fn open(&mut self, path: &str) {
        self.worker
            .open_path(path, &mut self.units)
            .expect("a module");
    }

    /// The path of a row of `Instances::modules`, from the unit it starts at.
    fn write_module(&self, out: &mut String, module: u32) {
        let row = self.st.foreign.instances.modules[module as usize];
        if row.unit == NONE {
            let key = Key(self.scopes.binders.key[row.item as usize]);
            out.push_str(self.scopes.names.text(key.name()));
            return;
        }
        let unit = &self.scopes.units[row.unit as usize];
        if row.parent == NONE {
            out.push_str(self.scopes.names.text(unit.name));
            write_declared(out, &unit.segment, ExportKind::Module, row.item);
        } else {
            self.write_module(out, row.parent);
            write_item(out, &unit.segment, ExportKind::Module, row.item);
        }
    }

    /// The types of a declaration as text, nodes and variables numbered in
    /// the order first met.
    pub fn print(&mut self, types: &[Ty], nodes: Nodes) -> Vec<String> {
        let mut seen = (Vec::new(), Vec::new());
        types
            .iter()
            .map(|&ty| {
                let mut out = String::new();
                self.write_type(&mut out, ty, nodes, &mut seen);
                out
            })
            .collect()
    }

    /// `Canonical::write_type` for the nodes an annotation of R5a makes.
    fn write_type(
        &mut self,
        out: &mut String,
        ty: Ty,
        nodes: Nodes,
        seen: &mut (Vec<Ty>, Vec<Ty>),
    ) {
        let ty = self.c.g.repr(ty);
        let node = self.c.g.nodes[ty.0 as usize];
        if nodes == Nodes::Declaration {
            assert_eq!(node.level, GENERIC, "a declaration is generalized");
        }
        let extra = (node.head & EXTENDED != 0).then(|| self.c.extras.descriptors[node.a as usize]);
        let univar = match extra {
            Some(ExtraDescriptor::Univar(name)) => Some(name),
            _ => None,
        };
        let numbers = if node.tag() == VAR || univar.is_some() {
            &mut seen.0
        } else {
            &mut seen.1
        };
        let known = numbers.iter().position(|&other| other == ty);
        let number = known.unwrap_or(numbers.len());
        if known.is_none() {
            numbers.push(ty);
        }
        if node.tag() == VAR {
            let _ = write!(out, "'{number}");
            if nodes != Nodes::Instance && node.a != NONE {
                let _ = write!(out, ":{}", self.scopes.names.text(Name(node.a)));
            }
            return;
        }
        if let Some(name) = univar {
            let _ = write!(out, "!{number}");
            if nodes != Nodes::Instance && name != NONE {
                let _ = write!(out, ":{}", self.scopes.names.text(Name(name)));
            }
            return;
        }
        if known.is_some() {
            let _ = write!(out, "@{number}");
            return;
        }
        let _ = write!(out, "&{number}(");
        // A row that ends in `t#row` is `t` to a reader of the unit
        // (compiler/ml/ctype.ml:4323-4329).
        if extra.is_some()
            && let Some(end) = self.c.row_rest(ty)
            && let end = self.c.g.nodes[end.0 as usize]
            && end.tag() == CONSTR
        {
            let own = self.decls.row_of(end.a);
            let owner = match own.flags & ROW_OF {
                0 => self.c.types.row_owner(end.a),
                _ => own.members,
            };
            self.write_name(out, owner);
            for at in 0..end.arity() {
                out.push_str(if at == 0 { "<" } else { ", " });
                let argument = self.c.g.lists[(end.b + 1 + at) as usize];
                self.write_type(out, argument, nodes, seen);
            }
            out.push_str(if end.arity() == 0 { ")" } else { ">)" });
            return;
        }
        let (open, close, first) = match node.tag() {
            CONSTR => {
                self.write_name(out, node.a);
                if node.arity() == 0 {
                    ("", "", node.b + 1)
                } else {
                    ("<", ">", node.b + 1)
                }
            }
            TUPLE if extra.is_some_and(|extra| extra != ExtraDescriptor::Poly) => {
                self.write_extra(out, node, extra.unwrap(), nodes, seen);
                out.push(')');
                return;
            }
            TUPLE if extra.is_some() => {
                out.push_str("poly[");
                for at in 1..node.arity() {
                    out.push_str(if at == 1 { "" } else { ", " });
                    let bound = self.c.g.lists[(node.b + at) as usize];
                    self.write_type(out, bound, nodes, seen);
                }
                out.push_str("] ");
                self.write_type(out, self.c.g.lists[node.b as usize], nodes, seen);
                out.push(')');
                return;
            }
            TUPLE => ("tuple(", ")", node.b),
            ARROW => {
                out.push('(');
                for at in 0..node.arity() {
                    out.push_str(if at == 0 { "" } else { ", " });
                    let param = self.c.g.params[(node.b + at) as usize];
                    if param.label != NONE {
                        out.push(if param.label & 1 != 0 { '?' } else { '~' });
                        out.push_str(self.scopes.names.text(Name(param.label >> 1)));
                        out.push(':');
                    }
                    self.write_type(out, param.ty, nodes, seen);
                }
                out.push_str(") => ");
                self.write_type(out, Ty(node.a), nodes, seen);
                out.push(')');
                return;
            }
            other => panic!("a node R5a does not make: tag {other}"),
        };
        out.push_str(open);
        for at in 0..node.arity() {
            out.push_str(if at == 0 { "" } else { ", " });
            let child = self.c.g.lists[(first + at) as usize];
            self.write_type(out, child, nodes, seen);
        }
        out.push_str(close);
        out.push(')');
    }
}

impl NewSide {
    /// The path of a type.
    fn write_name(&self, out: &mut String, type_index: u32) {
        match PREDEFINED.get(type_index as usize) {
            Some(declared) => out.push_str(declared.name),
            None if self.st.foreign.rows.iter().any(|row| row.type_index == type_index) => {
                out.push_str(&self.foreign_path(type_index));
            }
            None => match self.own_paths.get(type_index as usize) {
                Some(path) if !path.is_empty() => out.push_str(path),
                _ => out.push_str(self.scopes.names.text(self.decls.row_of(type_index).name)),
            },
        }
    }

    /// The fields of an object by name, in new nodes behind the first one, as in a
    /// published type (`normalize_type`, compiler/ml/ctype.ml:4366-4373).
    fn sort_fields(&mut self, fields: Ty) {
        let first = self.c.g.repr(fields);
        let (mut rest, mut nodes) = (first, Vec::new());
        loop {
            let node = self.c.g.nodes[rest.0 as usize];
            let extra = (node.head & EXTENDED != 0).then(|| self.c.extras.descriptors[node.a as usize]);
            let Some(ExtraDescriptor::Field { name, .. }) = extra else {
                break;
            };
            nodes.push((self.scopes.names.text(Name(name)).to_string(), node));
            rest = self.c.g.lists[node.b as usize + 1];
            rest = self.c.g.repr(rest);
        }
        nodes.sort_by(|left, right| left.0.cmp(&right.0));
        for (at, (_, node)) in nodes.into_iter().enumerate().rev() {
            let b = self.c.g.lists.len() as u32;
            let ty = self.c.g.lists[node.b as usize];
            self.c.g.lists.extend_from_slice(&[ty, rest]);
            let node = Node { b, ..node };
            match at {
                0 => self.c.g.nodes[first.0 as usize] = node,
                _ => rest = self.c.g.push(node),
            }
        }
    }

    /// `Canonical::write_type` for an object, its fields and a variant.
    fn write_extra(
        &mut self,
        out: &mut String,
        node: Node,
        extra: ExtraDescriptor,
        nodes: Nodes,
        seen: &mut (Vec<Ty>, Vec<Ty>),
    ) {
        let slot = |side: &NewSide, at: u32| side.c.g.lists[(node.b + at) as usize];
        match extra {
            ExtraDescriptor::Nil => out.push_str("nil"),
            ExtraDescriptor::Object => {
                out.push_str("object{");
                let fields = slot(self, 0);
                self.sort_fields(fields);
                self.write_type(out, fields, nodes, seen);
                out.push('}');
            }
            ExtraDescriptor::Field { name, mutability } => {
                let cell = cell_repr(&self.c.g, Ty(mutability));
                let mutable = if cell_mutable(&self.c.g, cell) { "Mutable" } else { "Immutable" };
                let _ = write!(out, "{}[{mutable}]: ", self.scopes.names.text(Name(name)));
                self.write_type(out, slot(self, 0), nodes, seen);
                out.push_str("; ");
                self.write_type(out, slot(self, 1), nodes, seen);
            }
            ExtraDescriptor::Variant(row) => {
                // `row_repr`: the tags of every variant `more` leads to, and what
                // the last of them says. By name and without the absent ones, as
                // a published type has them (`normalize_type`,
                // compiler/ml/ctype.ml:4333-4365).
                let (mut node, mut row) = (node, self.c.extras.variants[row as usize]);
                let slot = |side: &NewSide, node: Node, at: u32| side.c.g.lists[(node.b + at) as usize];
                let mut tags = Vec::new();
                loop {
                    for at in 0..row.fields.len {
                        let field = self.c.extras.row_fields[(row.fields.start + at) as usize];
                        let now = field_repr(&self.c.g, node.b, node.arity(), field);
                        if now.kind != RowFieldKind::Absent {
                            let name = self.scopes.names.text(Name(field.name)).to_string();
                            tags.push((name, node, field, now));
                        }
                    }
                    let more = slot(self, node, row.more);
                    let more = self.c.g.repr(more);
                    let next = self.c.g.nodes[more.0 as usize];
                    if next.head & EXTENDED == 0 {
                        break;
                    }
                    let ExtraDescriptor::Variant(at) = self.c.extras.descriptors[next.a as usize] else {
                        break;
                    };
                    (node, row) = (next, self.c.extras.variants[at as usize]);
                }
                tags.sort_by(|left, right| left.0.cmp(&right.0));
                out.push_str("variant[");
                for (at, (name, node, field, now)) in tags.into_iter().enumerate() {
                    out.push_str(if at == 0 { "" } else { " | " });
                    let _ = write!(out, "#{name}");
                    let RowFieldKind::Either { constant, matched } = now.kind else {
                        if now.first.0 != NONE {
                            out.push('(');
                            self.write_type(out, now.first, nodes, seen);
                            out.push(')');
                        }
                        continue;
                    };
                    let _ = write!(out, " either constant={constant} matched={matched} (");
                    let mut types = Vec::new();
                    field_types(&self.c.g, node.b, node.arity(), field, &mut types);
                    let mut kept: Vec<Ty> = Vec::new();
                    for ty in types {
                        if !kept.iter().any(|&before| self.c.equal(false, &[ty], &[before])) {
                            kept.push(ty);
                        }
                    }
                    let types = kept;
                    for (at, ty) in types.into_iter().enumerate() {
                        out.push_str(if at == 0 { "" } else { ", " });
                        self.write_type(out, ty, nodes, seen);
                    }
                    out.push(')');
                }
                out.push_str("] more=");
                self.write_type(out, slot(self, node, row.more), nodes, seen);
                let _ = write!(out, " closed={} fixed={}", row.closed, row.fixed);
                if row.name != NONE {
                    out.push_str(" name=");
                    self.write_name(out, row.name);
                    out.push('<');
                    for at in 0..row.name_arguments.len {
                        out.push_str(if at == 0 { "" } else { ", " });
                        self.write_type(out, slot(self, node, row.name_arguments.start + at), nodes, seen);
                    }
                    out.push('>');
                }
            }
            other => panic!("no annotation makes {other:?}"),
        }
    }
}

/// `.` and the path of an item in its published unit, found through the
/// export tables: the modules that declare it.
fn write_declared(out: &mut String, segment: &Segment, kind: ExportKind, payload: u32) {
    fn find(segment: &Segment, table: u32, wanted: (ExportKind, u32), path: &mut Vec<u32>) -> bool {
        let range = segment.children[table as usize];
        let items = &segment.items[range.start as usize..(range.start + range.len) as usize];
        items.iter().any(|item| {
            path.push(item.name);
            let found = (item.kind, item.payload) == wanted
                || item.kind == ExportKind::Module && {
                    let pools = &segment.signature;
                    let module_type = pools.modules[item.payload as usize].module_type;
                    match pools.module_types[module_type as usize] {
                        ModuleTypeRow::Signature(child) => find(segment, child, wanted, path),
                        _ => false,
                    }
                };
            if !found {
                path.pop();
            }
            found
        })
    }
    let mut path = Vec::new();
    assert!(find(segment, 0, (kind, payload), &mut path), "an exported item");
    for name in path {
        out.push('.');
        out.push_str(segment.text(name));
    }
}

/// `.` and the name of an item of a published unit.
fn write_item(out: &mut String, segment: &Segment, kind: ExportKind, payload: u32) {
    let mut items = segment.items.iter();
    let item = items.find(|item| (item.kind, item.payload) == (kind, payload));
    out.push('.');
    out.push_str(segment.text(item.expect("an exported item").name));
}

/// `Variant_runtime.plain_layout` (compiler/ml/variant_runtime.ml) as
/// `canonical_sig::layout_text` prints it, from the names of the
/// constructors and whether each is a constant.
pub(crate) fn plain_layout(constructors: &[(&str, bool)]) -> String {
    let cases: Vec<String> = constructors
        .iter()
        .map(|(name, constant)| match constant {
            true => format!("{name}=Constant(String({name:?}))"),
            false => format!("{name}=Tagged(String({name:?}), tag_name=None)"),
        })
        .collect();
    format!("unboxed=false tag_name=None [{}]", cases.join(", "))
}

/// `text` with the universal variable `variable` (`!3`) as a variable (`'3`).
fn with_variable(text: &str, variable: &str) -> String {
    let mut parts = text.split(variable);
    let mut out = parts.next().unwrap_or_default().to_string();
    for part in parts {
        let longer = part.starts_with(|next: char| next.is_ascii_digit());
        out.push(if longer { '!' } else { '\'' });
        out.push_str(&variable[1..]);
        out.push_str(part);
    }
    out
}

/// The types of [`NewSide::print`] without what they share: `@3` is written
/// as the text of `&3(..)`, but for a type inside itself.
fn trees(texts: &[String]) -> Vec<String> {
    /// The text from `from` on to the parenthesis that closes the first one.
    fn below(text: &str, from: usize) -> &str {
        let mut depth = 0;
        let end = text[from..].bytes().position(|byte| {
            match byte {
                b'(' => depth += 1,
                b')' => depth -= 1,
                _ => {}
            }
            depth == 0 && byte == b')'
        });
        &text[from..from + end.expect("closed") + 1]
    }
    fn number(text: &str) -> usize {
        text.bytes().take_while(u8::is_ascii_digit).count()
    }
    fn write<'a>(out: &mut String, text: &'a str, known: &mut Vec<(&'a str, &'a str)>, open: &mut Vec<&'a str>) {
        let mut at = 0;
        while let Some(next) = text[at..].find(['&', '@']) {
            out.push_str(&text[at..at + next]);
            let sign = at + next;
            let name = &text[sign + 1..][..number(&text[sign + 1..])];
            at = sign + 1 + name.len();
            let body = if text.as_bytes()[sign] == b'&' {
                let body = below(text, at);
                at += body.len();
                known.push((name, body));
                body
            } else {
                known.iter().find(|row| row.0 == name).expect("met before").1
            };
            if open.contains(&name) {
                out.push('@');
                continue;
            }
            open.push(name);
            write(out, body, known, open);
            open.pop();
        }
        out.push_str(&text[at..]);
    }
    let mut known = Vec::new();
    let mut open = Vec::new();
    let mut out = Vec::new();
    for text in texts {
        let mut tree = String::new();
        write(&mut tree, text, &mut known, &mut open);
        out.push(tree);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_tree_has_no_shared_node() {
        let trees = |texts: [&str; 2]| super::trees(&texts.map(String::from));
        let shared = trees(["&0(un<&1(t<'0>), @1>)", "@1"]);
        assert_eq!(shared, trees(["&0(un<&1(t<'0>), &2(t<'0>)>)", "&3(t<'0>)"]));
        assert_ne!(shared, trees(["&0(un<&1(t<'0>), &2(t<'1>)>)", "&3(t<'0>)"]));
        assert_eq!(trees(["&0(t<@0>)", "'1"]), ["(t<@>)", "'1"]);
    }

    /// A seed gives one group, always the same text.
    #[test]
    fn a_seed_is_one_group() {
        assert_eq!(source(&generate(7)), source(&generate(7)));
        assert!(source(&generate(7)).starts_with("type rec t0"));
    }

    /// The seeds reach both verdicts of today's checker, every group it
    /// refuses is cyclic, and every head cycle is refused: a harness
    /// whose groups are all accepted, or all rejected, judges nothing.
    #[test]
    fn the_seeds_reach_both_verdicts() {
        let mut accepted = 0;
        let mut rejected = 0;
        for seed in 0..60 {
            let group = generate(seed);
            match old_judge(&source(&group)) {
                Verdict::Rejected => {
                    rejected += 1;
                    assert!(cyclic(&group), "{}", source(&group));
                }
                Verdict::Accepted(_) => accepted += 1,
                Verdict::Declined(_) => unreachable!("today's checker declines nothing"),
            }
        }
        assert!(accepted > 0 && rejected > 0);
        for seed in 0..80 {
            let group = generate_head_cycle(seed);
            assert_eq!(old_judge(&source(&group)), Verdict::Rejected, "{}", source(&group));
        }
    }

    /// The self-test, a wrong ACCEPT: a judge that accepts every group
    /// (with today's own text for an accepted one) is reported at
    /// [`Stage::WellFounded`]; the reported group is a cyclic
    /// abbreviation today's checker refuses; and the shrinker shrank
    /// it: its text is strictly shorter than the seed's (the seed's
    /// group has declarations the cycle does not need).
    #[test]
    fn a_wrong_accept_is_reported() {
        let wrong = |text: &str| match old_judge(text) {
            Verdict::Rejected => Verdict::Accepted(String::new()),
            accepted => accepted,
        };
        let found = first_difference(
            0..60,
            &generate,
            Refusals::OfAnySlice,
            Stage::WellFounded,
            &wrong,
        )
        .expect_err("a judge that accepts every group is reported");
        let text = source(&found.group);
        assert_eq!(found.old, Verdict::Rejected, "{text}");
        assert_eq!(found.new, Verdict::Accepted(String::new()));
        assert!(cyclic(&found.group), "{text}");
        assert!(text.len() < source(&generate(found.seed)).len(), "{text}");
        // At the stage of R5a-3 the same judge is NOT reported on the
        // uniform seeds (their rejections are not R5a-3's), and IS on a
        // head cycle. The shrinker cannot shorten a head cycle (every
        // step of `smaller` puts `int` where a link of the cycle was, and
        // the group is then accepted), so the report is the seed's group.
        assert!(
            first_difference(
                0..60,
                &generate,
                Refusals::OfAnySlice,
                Stage::Shapes,
                &wrong
            )
            .is_ok()
        );
        let found = first_difference(
            9..10,
            &generate_head_cycle,
            Refusals::OfTheSlice,
            Stage::Shapes,
            &wrong,
        )
        .expect_err("a head cycle that is accepted is reported");
        assert_eq!(found.old, Verdict::Rejected);
        assert_eq!(found.group, generate_head_cycle(9));
        assert_eq!(found.group.0.len(), 5);
        // A right judge is not reported.
        assert!(
            first_difference(
                0..20,
                &generate,
                Refusals::OfAnySlice,
                Stage::Properties,
                &old_judge
            )
            .is_ok()
        );
    }

    /// The self-test, a wrong REJECT: a judge that refuses every group is
    /// reported at every stage, on a group today's checker accepts,
    /// shrunk to strictly less than the seed's text.
    #[test]
    fn a_wrong_reject_is_reported() {
        let wrong = |_: &str| Verdict::Rejected;
        for stage in [Stage::Shapes, Stage::WellFounded, Stage::Properties] {
            let found = first_difference(0..60, &generate, Refusals::OfAnySlice, stage, &wrong)
                .expect_err("a judge that refuses every group is reported");
            let text = source(&found.group);
            assert!(matches!(found.old, Verdict::Accepted(_)), "{text}");
            assert_eq!(found.new, Verdict::Rejected);
            assert!(text.len() < source(&generate(found.seed)).len(), "{text}");
        }
    }

    /// The self-test, a wrong TEXT: a judge that accepts what today's
    /// checker accepts with one fact changed is reported or not by the
    /// stage that compares the fact. A wrong arity is reported at every
    /// stage; a wrong variance and a wrong immediacy only at
    /// [`Stage::Properties`].
    #[test]
    fn a_wrong_text_is_reported() {
        let changed = |from: &'static str, to: &'static str| {
            move |text: &str| match old_judge(text) {
                Verdict::Accepted(signature) => {
                    assert!(signature.contains(from), "{signature}");
                    Verdict::Accepted(signature.replace(from, to))
                }
                other => other,
            }
        };
        let reported = |stage, judge: &dyn Fn(&str) -> Verdict| {
            first_difference(0..10, &generate, Refusals::OfAnySlice, stage, judge).is_err()
        };
        let arity = changed(" arity=", " arity=9");
        let variance = changed("variance [", "variance [Variance(0), ");
        let immediate = changed(" immediate=", " immediate=not-");
        for stage in [Stage::Shapes, Stage::WellFounded, Stage::Properties] {
            assert!(reported(stage, &arity), "{stage:?}");
            assert_eq!(reported(stage, &variance), stage == Stage::Properties, "{stage:?}");
            assert_eq!(reported(stage, &immediate), stage == Stage::Properties, "{stage:?}");
        }
    }

    /// What [`stage_text`] keeps of a declaration before
    /// [`Stage::Properties`], on a text of today's checker.
    #[test]
    fn the_text_of_a_stage() {
        let Verdict::Accepted(signature) = old_judge("type rec t0<'p0> = {f0_0: 'p0}\nand t1 = t0<int>\n")
        else {
            panic!("accepted")
        };
        assert_eq!(
            stage_text(&signature, Stage::Shapes),
            "type t0 TrecFirst\n  params ['0:p0] arity=1 Public\n  record RecordRegular\n    label f0_0 runtime=None Immutable optional=false: '0:p0\ntype t1 TrecNext\n  params [] arity=0 Public\n  manifest &0(t0<&1(int)>)\n  abstract\n"
        );
        assert!(stage_text(&signature, Stage::Properties).contains("  variance ["));
    }
}
