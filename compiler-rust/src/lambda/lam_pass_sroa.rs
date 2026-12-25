//! `Lam_pass_sroa`: scalar replacement of local mutable blocks, over the
//! Lambda arena.
//!
//! A block can be replaced by mutable scalar bindings when every occurrence
//! of it is a direct, statically indexed field read or write. JavaScript
//! closures capture bindings, so accesses from nested functions remain
//! eligible. Analysis is separate from rewriting so a failed eligibility
//! check cannot partially transform the term.
//!
//! `TagInfo::field_at` says which element an access means, for a read and a
//! write alike. A mutable record always holds all its fields (`SparseFields`).

use crate::context::IdGenerator;
use crate::ident::Ident;
use crate::lambda::TagInfo;
use crate::lambda::arena::{Lam, LamArena, Node};
use crate::lambda::lam_analysis::no_side_effects;
use crate::lambda::lam_compat::LetKind;
use crate::lambda::lam_primitive::Primitive;
use crate::lambda::lam_tag_info::FieldAt;
use crate::lambda::lam_util::refine_let;
use crate::parser::ast::MutableFlag;

#[derive(Clone, Copy, Default)]
struct FieldUse {
    read: bool,
    written: bool,
}

/// The variable of the block to replace, its tag and the number of elements.
type Target<'a> = (&'a Ident, &'a TagInfo, usize);

/// A direct field access of the block.
enum Access {
    Read(FieldAt),
    Write(FieldAt, Lam),
}

/// The access `lam` makes of the block `block` with the tag `info` and `len`
/// elements. Cost: that of `TagInfo::field_at`.
fn access_of(a: &LamArena, (block, info, len): Target<'_>, lam: Lam) -> Option<Access> {
    let (primitive, args, _) = a.as_prim(lam)?;
    match (primitive, args) {
        (Primitive::Pfield(index, field), [v]) if a.as_var(*v).is_some_and(|v| v == *block) => {
            Some(Access::Read(info.field_at(*index, field.name(), len)))
        }
        (Primitive::Psetfield(index, field), [v, value])
            if a.as_var(*v).is_some_and(|v| v == *block) =>
        {
            Some(Access::Write(info.field_at(*index, Some(field.name()), len), *value))
        }
        _ => None,
    }
}

/// Is `block` used only as direct, in-range field reads and writes? Records
/// how each field is used.
fn analyze(a: &LamArena, target: Target<'_>, uses: &mut [FieldUse], lam: Lam) -> bool {
    match a.node(lam) {
        Node::Var(id) => a.ident(id) != *target.0,
        Node::Assign { id, value } => a.ident(id) != *target.0 && analyze(a, target, uses, value),
        _ => match access_of(a, target, lam) {
            Some(Access::Read(FieldAt::Written(index))) => {
                uses[index].read = true;
                true
            }
            Some(Access::Write(FieldAt::Written(index), value)) => {
                uses[index].written = true;
                analyze(a, target, uses, value)
            }
            Some(_) => false,
            None => !shallow_exists(a, lam, &mut |a, x| !analyze(a, target, uses, x)),
        },
    }
}

/// `Lambda_traverse.shallow_exists`, in its child order (the body of a
/// `let rec` before its bindings).
fn shallow_exists(a: &LamArena, lam: Lam, f: &mut impl FnMut(&LamArena, Lam) -> bool) -> bool {
    if let Node::LetRec { values, body, .. } = a.node(lam) {
        return f(a, body) || a.list(values).iter().any(|x| f(a, *x));
    }
    let mut found = false;
    a.iter_children(lam, |x| {
        if !found && f(a, x) {
            found = true;
        }
    });
    found
}

fn discard_value(a: &mut LamArena, value: Lam, body: Lam) -> Lam {
    if no_side_effects(a, value) {
        body
    } else {
        a.seq(value, body)
    }
}

fn rewrite(a: &mut LamArena, target: Target<'_>, fields: &[Ident], uses: &[FieldUse], lam: Lam) -> Lam {
    match access_of(a, target, lam) {
        Some(Access::Read(FieldAt::Written(index))) => a.var(fields[index]),
        Some(Access::Write(FieldAt::Written(index), value)) => {
            let value = rewrite(a, target, fields, uses, value);
            if !uses[index].read {
                let unit = a.unit();
                discard_value(a, value, unit)
            } else {
                a.assign(fields[index], value)
            }
        }
        Some(_) => unreachable!("`analyze` declined the block"),
        None => a.shallow_map(lam, &mut |a, x| rewrite(a, target, fields, uses, x)),
    }
}

fn fields_for_block(
    id_gen: &IdGenerator,
    block: &Ident,
    info: &TagInfo,
    field_count: usize,
) -> Vec<Ident> {
    if field_count == 1 {
        return vec![*block];
    }
    let named = |name: &str| id_gen.create(format!("{}_{}", block.name(), name));
    match info {
        TagInfo::Record(_) | TagInfo::RecordInlined(_)
            if info.record_fields().map(<[_]>::len) == Some(field_count) =>
        {
            let fields = info.record_fields().expect("record block");
            return fields.iter().map(|(name, _)| named(name)).collect();
        }
        TagInfo::RecordExt { fields, .. } if fields.len() == field_count => {
            return fields.iter().map(|name| named(name)).collect();
        }
        _ => {}
    }
    (0..field_count)
        .map(|index| {
            if index == 0 {
                *block
            } else {
                block.rename(id_gen)
            }
        })
        .collect()
}

/// `Lam_pass_sroa.replace`: `None` when the block is used other than by
/// direct field access.
fn replace(
    a: &mut LamArena,
    id_gen: &IdGenerator,
    block: &Ident,
    info: &TagInfo,
    initializers: &[Lam],
    body: Lam,
) -> Option<Lam> {
    if initializers.is_empty() {
        return None;
    }
    debug_assert!(info.sparse().is_none(), "a mutable record holds all its fields");
    let mut uses = vec![FieldUse::default(); initializers.len()];
    let target = (block, info, initializers.len());
    if !analyze(a, target, &mut uses, body) {
        return None;
    }
    let fields = fields_for_block(id_gen, block, info, initializers.len());
    let mut body = rewrite(a, target, &fields, &uses, body);
    // `bind_fields` recurses before binding: the last field is innermost.
    for (index, &init) in initializers.iter().enumerate().rev() {
        let use_ = uses[index];
        body = if !use_.read {
            discard_value(a, init, body)
        } else if !use_.written {
            refine_let(a, LetKind::Strict, fields[index], init, body)
        } else {
            a.let_(LetKind::Variable, fields[index], init, body)
        };
    }
    Some(body)
}

fn simplify_inner(a: &mut LamArena, id_gen: &IdGenerator, lam: Lam) -> Lam {
    match a.node(lam) {
        Node::Let {
            kind,
            id,
            value,
            body,
        } => {
            let init = simplify_inner(a, id_gen, value);
            let nbody = simplify_inner(a, id_gen, body);
            let block = a.ident(id);
            if matches!(kind, LetKind::Strict | LetKind::StrictOpt)
                && let Node::Prim { args, info } = a.node(init)
                && let Primitive::Pmakeblock(tag, _) = &a.prim_payload(info).primitive
                && tag.mutable_flag() != MutableFlag::Immutable
            {
                let tag = tag.clone();
                let args = a.list_vec(args);
                if let Some(replacement) = replace(a, id_gen, &block, &tag, &args, nbody) {
                    return replacement;
                }
            }
            if init == value && nbody == body {
                lam
            } else {
                a.let_with(kind, id, init, nbody)
            }
        }
        _ => a.shallow_map(lam, &mut |a, x| simplify_inner(a, id_gen, x)),
    }
}

/// `Lam_pass_sroa.simplify`.
pub fn simplify(a: &mut LamArena, lam: Lam, id_gen: &IdGenerator) -> Lam {
    simplify_inner(a, id_gen, lam)
}
