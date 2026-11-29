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

/// Run `judge` beside today's checker on the groups of `seeds`; the first
/// difference is shrunk and returned as its source text with the two
/// verdicts.
pub(crate) fn first_difference(
    seeds: std::ops::Range<u64>,
    judge: &dyn Fn(&str) -> Verdict,
) -> Option<(u64, String, Verdict, Verdict)> {
    let differs = |group: &Group| {
        let text = source(group);
        old_judge(&text) != judge(&text)
    };
    for seed in seeds {
        let group = generate(seed);
        if differs(&group) {
            let small = shrink(&group, &differs);
            let text = source(&small);
            let (old, new) = (old_judge(&text), judge(&text));
            return Some((seed, text, old, new));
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

    /// The seeds reach both verdicts of today's checker: a harness whose
    /// groups are all accepted, or all rejected, judges nothing.
    #[test]
    fn the_seeds_reach_both_verdicts() {
        let verdicts: Vec<Verdict> = (0..60).map(|seed| old_judge(&source(&generate(seed)))).collect();
        assert!(verdicts.iter().any(|verdict| *verdict == Verdict::Rejected));
        assert!(verdicts.iter().any(|verdict| matches!(verdict, Verdict::Accepted(_))));
    }

    /// The self-test: a judge that is deliberately wrong (it accepts every
    /// group with today's own text for an accepted one, and accepts the
    /// rejected ones too) is reported, and the report is shrunk to a
    /// group today's checker still rejects, no larger than the seed's.
    #[test]
    fn a_wrong_judge_is_reported() {
        let wrong = |text: &str| match old_judge(text) {
            Verdict::Rejected => Verdict::Accepted(String::new()),
            accepted => accepted,
        };
        let (seed, text, old, new) =
            first_difference(0..60, &wrong).expect("a judge that accepts every group is reported");
        assert_eq!(old, Verdict::Rejected, "{text}");
        assert_eq!(new, Verdict::Accepted(String::new()));
        assert!(text.len() <= source(&generate(seed)).len(), "{text}");
        // A right judge is not reported.
        assert_eq!(first_difference(0..20, &old_judge), None);
    }
}
