//! The R5a oracle of generated declaration groups (CHECKER_REWRITE.md
//! 10.6): a seed gives the source text of one recursive group, both
//! checkers get it, and a case agrees when both reject it or both accept
//! it with the same canonical signature. The frame is here: the
//! generator, today's checker as one judge, the shrinker and the
//! self-test. R5a-3 adds the new checker as the other judge
//! (`decl::Decls` through a parse of the same text); until then the only
//! second judge is the deliberately wrong one of the self-test.
//!
//! Today's checker is driven as a build drives it for `rescript build
//! --check-only`: `driver::compile_source_in_process` on the text.

use crate::cmi::persistent_env::ModuleRegistry;
use crate::cmi::portable_types::internalize_pers_struct;
use crate::context::IdGenerator;
use crate::driver::{CompilerOptions, compile_source_in_process};
use crate::types::context::TypeContext;
use std::fmt::Write;
use std::sync::Arc;

/// A type of a generated declaration.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum T {
    Int,
    Str,
    /// Parameter `i` of the declaration it stands in.
    Var(u8),
    /// Declaration `i` of the group, with its arguments.
    Ref(usize, Vec<T>),
    Array(Box<T>),
    Tuple(Vec<T>),
    Arrow(Box<T>, Box<T>),
}

/// The body of a generated declaration.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Body {
    Abstract,
    Abbreviation(T),
    /// The types of the fields `f0`, `f1`, ...
    Record(Vec<T>),
    /// The arguments of the constructors.
    Variant(Vec<Vec<T>>),
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Decl {
    pub arity: u8,
    pub body: Body,
}

/// One recursive group: declaration `i` is named `t<i>`.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Group(pub Vec<Decl>);

/// A linear congruential generator: the cases of a seed never change.
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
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
                        .map(|_| gen_type(&mut rng, &arities, arity, 0))
                        .collect(),
                ),
                _ => Body::Variant(
                    (0..1 + rng.below(3))
                        .map(|_| {
                            (0..rng.below(3))
                                .map(|_| gen_type(&mut rng, &arities, arity, 0))
                                .collect()
                        })
                        .collect(),
                ),
            };
            Decl { arity, body }
        })
        .collect();
    Group(decls)
}

fn print_type(out: &mut String, ty: &T, parenthesize: bool) {
    match ty {
        T::Int => out.push_str("int"),
        T::Str => out.push_str("string"),
        T::Var(index) => {
            let _ = write!(out, "'p{index}");
        }
        T::Ref(target, args) => {
            let _ = write!(out, "t{target}");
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
/// `j` of declaration `i` is `C<i>_<j>`, field `j` is `f<i>_<j>`, so no
/// two members of a group share a name.
pub(crate) fn source(group: &Group) -> String {
    let mut out = String::new();
    for (index, decl) in group.0.iter().enumerate() {
        out.push_str(if index == 0 { "type rec " } else { "and " });
        let _ = write!(out, "t{index}");
        if decl.arity != 0 {
            out.push('<');
            for param in 0..decl.arity {
                if param != 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "'p{param}");
            }
            out.push('>');
        }
        match &decl.body {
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
                    let _ = write!(out, "f{index}_{at}: ");
                    print_type(&mut out, field, false);
                }
                out.push('}');
            }
            Body::Variant(constructors) => {
                out.push_str(" =");
                for (at, args) in constructors.iter().enumerate() {
                    let _ = write!(out, " | C{index}_{at}");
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
}

/// Today's checker on a source text.
pub(crate) fn old_judge(text: &str) -> Verdict {
    let options = CompilerOptions {
        check_only: true,
        nopervasives: true,
        warning_specs: vec!["-a".to_string()],
        ..Default::default()
    };
    let registry = ModuleRegistry::new();
    match compile_source_in_process(text, "Case.res", "Case", &options, &registry, false, None) {
        Err(_) => Verdict::Rejected,
        Ok(compiled) => {
            let unit = compiled.pers_struct.expect("published signature");
            let ctx = TypeContext::new(Arc::new(IdGenerator::new()));
            let old = internalize_pers_struct(unit, &ctx);
            Verdict::Accepted(crate::types::canonical_sig::canonical_signature(
                &ctx, "Case", &old.ps_sig, None, None,
            ))
        }
    }
}

fn replace_refs(ty: &mut T, removed: usize) {
    match ty {
        T::Ref(target, _) if *target == removed => *ty = T::Int,
        T::Ref(target, args) => {
            if *target > removed {
                *target -= 1;
            }
            args.iter_mut().for_each(|arg| replace_refs(arg, removed));
        }
        T::Array(element) => replace_refs(element, removed),
        T::Tuple(elements) => elements.iter_mut().for_each(|e| replace_refs(e, removed)),
        T::Arrow(param, result) => {
            replace_refs(param, removed);
            replace_refs(result, removed);
        }
        T::Int | T::Str | T::Var(_) => {}
    }
}

fn types_of(body: &mut Body) -> Vec<&mut T> {
    match body {
        Body::Abstract => Vec::new(),
        Body::Abbreviation(ty) => vec![ty],
        Body::Record(fields) => fields.iter_mut().collect(),
        Body::Variant(constructors) => constructors.iter_mut().flatten().collect(),
    }
}

/// The smaller groups one step away: a declaration dropped (its uses
/// become `int`), a member dropped, a member's or a manifest's type
/// replaced by `int`.
fn smaller(group: &Group) -> Vec<Group> {
    let mut out = Vec::new();
    for removed in 0..group.0.len() {
        if group.0.len() > 1 {
            let mut next = group.clone();
            next.0.remove(removed);
            for decl in &mut next.0 {
                for ty in types_of(&mut decl.body) {
                    replace_refs(ty, removed);
                }
            }
            out.push(next);
        }
        let members = match &group.0[removed].body {
            Body::Record(fields) => fields.len(),
            Body::Variant(constructors) => constructors.len(),
            Body::Abstract | Body::Abbreviation(_) => 0,
        };
        for member in 0..members {
            if members > 1 {
                let mut next = group.clone();
                match &mut next.0[removed].body {
                    Body::Record(fields) => drop(fields.remove(member)),
                    Body::Variant(constructors) => drop(constructors.remove(member)),
                    Body::Abstract | Body::Abbreviation(_) => {}
                }
                out.push(next);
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
        }
    }
    out
}

/// The smallest group reached from `group` by steps of [`smaller`] on
/// which `differs` still holds. Ends: every step removes a declaration or
/// a member or turns a type that is not `int` into `int`.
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

/// Whether some abbreviation of the group reaches itself through the
/// types of abbreviations (any position): the groups today's checker
/// refuses among the generated ones.
pub(crate) fn cyclic(group: &Group) -> bool {
    fn reaches(group: &Group, ty: &T, target: usize, seen: &mut Vec<usize>) -> bool {
        match ty {
            T::Int | T::Str | T::Var(_) => false,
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
            T::Tuple(elements) => elements.iter().any(|e| reaches(group, e, target, seen)),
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

/// A group whose abbreviations name each other by their HEAD, the
/// cycle `Ctype.cyclic_abbrev` refuses inside `transl_declaration`
/// (compiler/ml/typedecl.ml:773-778): `t0 = t1`, .., `t<n-1> = t0`, of
/// 1 to 40 declarations, with one parameter passed along when the seed
/// is odd. The uniform seeds almost never draw it (their two rejected
/// groups among the first 60 are cycles through an arrow, which
/// `check_well_founded` refuses, R5a-6).
pub(crate) fn generate_head_cycle(seed: u64) -> Group {
    let count = 1 + (seed / 2 % 40) as usize;
    let arity = (seed % 2) as u8;
    Group(
        (0..count)
            .map(|index| {
                let args = (0..arity).map(T::Var).collect();
                Decl {
                    arity,
                    body: Body::Abbreviation(T::Ref((index + 1) % count, args)),
                }
            })
            .collect(),
    )
}

/// The slice whose bodies are being judged: what of a verdict is
/// compared (CHECKER_REWRITE 10.6).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Stage {
    /// R5a-3, R5a-4, R5a-5: kind, arity, parameters, manifest and
    /// members of an accepted group; a rejection is compared only for a
    /// group of [`generate_head_cycle`].
    Shapes,
    /// R5a-6: the same text, and every rejection.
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
/// cut).
pub(crate) fn stage_text(canonical: &str, stage: Stage) -> String {
    let items = match canonical.find("== items\n") {
        Some(at) => &canonical[at + "== items\n".len()..],
        None => canonical,
    };
    if stage >= Stage::Properties {
        return items.to_string();
    }
    let mut out = String::with_capacity(items.len());
    for line in items.lines() {
        let trimmed = line.trim_start();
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

/// What a comparison of two verdicts says at a stage.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Agreement {
    Same,
    Differ,
    /// Today's checker refuses the group for a check the slice under
    /// test does not build: nothing is compared.
    NotJudged,
}

/// Compare today's verdict with the new checker's for a group at a
/// stage. `head_cycle` says the group came from [`generate_head_cycle`].
pub(crate) fn agree(stage: Stage, head_cycle: bool, old: &Verdict, new: &Verdict) -> Agreement {
    match (old, new) {
        (Verdict::Rejected, _) if stage == Stage::Shapes && !head_cycle => Agreement::NotJudged,
        (Verdict::Rejected, Verdict::Rejected) => Agreement::Same,
        (Verdict::Accepted(old), Verdict::Accepted(new))
            if stage_text(old, stage) == stage_text(new, stage) =>
        {
            Agreement::Same
        }
        _ => Agreement::Differ,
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

/// Run `judge` beside today's checker on the groups `make` gives for
/// `seeds`, at `stage`; the first difference is shrunk and returned.
pub(crate) fn first_difference(
    seeds: std::ops::Range<u64>,
    make: &dyn Fn(u64) -> Group,
    head_cycle: bool,
    stage: Stage,
    judge: &dyn Fn(&str) -> Verdict,
) -> Option<Difference> {
    let differs = |group: &Group| {
        let text = source(group);
        agree(stage, head_cycle, &old_judge(&text), &judge(&text)) == Agreement::Differ
    };
    for seed in seeds {
        let group = make(seed);
        if differs(&group) {
            let group = shrink(&group, &differs);
            let text = source(&group);
            let (old, new) = (old_judge(&text), judge(&text));
            return Some(Difference { seed, group, old, new });
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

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
        let found = first_difference(0..60, &generate, false, Stage::WellFounded, &wrong)
            .expect("a judge that accepts every group is reported");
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
        assert!(first_difference(0..60, &generate, false, Stage::Shapes, &wrong).is_none());
        let found = first_difference(9..10, &generate_head_cycle, true, Stage::Shapes, &wrong)
            .expect("a head cycle that is accepted is reported");
        assert_eq!(found.old, Verdict::Rejected);
        assert_eq!(found.group, generate_head_cycle(9));
        assert_eq!(found.group.0.len(), 5);
        // A right judge is not reported.
        assert!(first_difference(0..20, &generate, false, Stage::Properties, &old_judge).is_none());
    }

    /// The self-test, a wrong REJECT: a judge that refuses every group is
    /// reported at every stage, on a group today's checker accepts,
    /// shrunk to strictly less than the seed's text.
    #[test]
    fn a_wrong_reject_is_reported() {
        let wrong = |_: &str| Verdict::Rejected;
        for stage in [Stage::Shapes, Stage::WellFounded, Stage::Properties] {
            let found = first_difference(0..60, &generate, false, stage, &wrong)
                .expect("a judge that refuses every group is reported");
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
                Verdict::Rejected => Verdict::Rejected,
            }
        };
        let reported = |stage, judge: &dyn Fn(&str) -> Verdict| {
            first_difference(0..10, &generate, false, stage, judge).is_some()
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
