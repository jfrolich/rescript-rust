//! A counterexample as text: `Pattern_printer.print_pattern`
//! (compiler/common/pattern_printer.ml:141), by way of a parse tree, whose
//! printer decides on the lines.

use super::check::Host;
use crate::parse_arena::{LocIdx, Located, ParseArena, PatIdx, PatList};
use crate::parser::ast::{
    Attributes, ClosedFlag, DictPatternEntry, Pattern, PatternDesc, PatternRecordField,
    RecordPatRest,
};
use crate::tc::pattern::*;
#[cfg(test)]
use crate::tc::steps;
use crate::types::typecore::untype_constant;
use crate::types::typedtree::Constant;

/// `optional_field_state` (28).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Field {
    Normal,
    /// `None` of an optional field: it is not there.
    Missing,
    /// `Some(None)`: it is `None`.
    PresentNone,
}

/// What is left to do.
#[derive(Clone, Copy)]
enum Print {
    Visit(u32),
    Leave(u32),
}

/// Whether `pat` is constructor `name`, with its one argument or `None`.
fn is_named(host: &impl Host, pat: u32, name: &str) -> Option<Option<u32>> {
    let row = host.pats().rows[pat as usize];
    let named = row.kind == PatKind::Construct && host.constructor_name(row.a) == name;
    named.then(|| (row.len == 1).then(|| host.pats().lists[row.first as usize]))
}

/// `classify_optional_field_state` (39). Every constructor of a
/// counterexample is one it calls generated, but the `Some` that typing it
/// again put around a field's pattern (`wrap_some`,
/// compiler/ml/typecore.ml:1339). One step a `Some`.
fn state_of(host: &impl Host, mut pat: u32) -> Field {
    let mut inside = false;
    loop {
        #[cfg(test)]
        steps::tick();
        if host.pats().rows[pat as usize].flags & IMPLICIT_OPTION != 0 {
            return Field::Normal;
        }
        if is_named(host, pat, "None") == Some(None) {
            return if inside {
                Field::PresentNone
            } else {
                Field::Missing
            };
        }
        match is_named(host, pat, "Some") {
            Some(Some(argument)) => pat = argument,
            _ => return Field::Normal,
        }
        inside = true;
    }
}

/// The parts of `pat` that are printed, in order, on `out`. One step a part.
fn parts_of(host: &impl Host, pat: u32, out: &mut Vec<u32>) {
    let pats = host.pats();
    let row = pats.rows[pat as usize];
    out.clear();
    match row.kind {
        // `A | (B | C)` is printed as `(A | B) | C` (69): all sides in order.
        PatKind::Or => {
            let mut left = vec![pat];
            while let Some(pat) = left.pop() {
                #[cfg(test)]
                steps::tick();
                let row = pats.rows[pat as usize];
                if row.kind == PatKind::Or {
                    let sides = row.first as usize;
                    left.extend([pats.lists[sides + 1], pats.lists[sides]]);
                } else {
                    out.push(pat);
                }
            }
        }
        PatKind::Alias => out.push(row.first),
        PatKind::Record | PatKind::Dict => {
            let words = if row.kind == PatKind::Record { 2 } else { 3 };
            for field in 0..pats.count(row) {
                #[cfg(test)]
                steps::tick();
                let at = (row.first + words * field) as usize;
                if row.kind == PatKind::Dict {
                    out.extend(entry(host, pats.lists[at + 2]).map(|entry| entry.0));
                    continue;
                }
                let part = pats.lists[at + 1];
                match field_state(host, pats.lists[at], part) {
                    Field::Missing => {}
                    Field::Normal => out.push(part),
                    Field::PresentNone => {
                        out.push(is_named(host, part, "Some").flatten().expect("an argument"))
                    }
                }
            }
        }
        _ => {
            let (from, to, _) = pats.parts(row);
            out.extend_from_slice(&pats.lists[from as usize..to as usize]);
        }
    }
}

fn field_state(host: &impl Host, member: u32, part: u32) -> Field {
    if host.is_optional(member & !FIELD_OPTIONAL) {
        state_of(host, part)
    } else {
        Field::Normal
    }
}

/// The value of a dict entry and whether it is written with `?` (119); `None`
/// for `_`, which is not printed.
fn entry(host: &impl Host, part: u32) -> Option<(u32, bool)> {
    if host.pats().rows[part as usize].kind == PatKind::Any {
        return None;
    }
    match is_named(host, part, "Some") {
        Some(Some(value)) => Some((value, false)),
        _ => Some((part, true)),
    }
}

/// `print_pattern` of the row `pat`. One step a pattern and one a part, and the
/// printer.
pub fn print(host: &impl Host, arena: &ParseArena, pat: u32) -> String {
    let mut work = vec![Print::Visit(pat)];
    let mut done: Vec<PatIdx> = Vec::new();
    let mut parts = Vec::new();
    while let Some(next) = work.pop() {
        #[cfg(test)]
        steps::tick();
        match next {
            Print::Visit(pat) => {
                parts_of(host, pat, &mut parts);
                work.push(Print::Leave(pat));
                work.extend(parts.iter().rev().map(|&part| Print::Visit(part)));
            }
            Print::Leave(pat) => {
                parts_of(host, pat, &mut parts);
                let from = done.len() - parts.len();
                if host.pats().rows[pat as usize].kind == PatKind::Alias {
                    continue;
                }
                let node = untype(host, arena, pat, &done[from..]);
                done.truncate(from);
                done.push(node);
            }
        }
    }
    let state = crate::parser::printer::PrinterState::init();
    let mut comments = crate::parser::comment_table::CommentTable::new();
    crate::parser::printer::print_pattern(&state, arena.get_pat(done[0]), &mut comments, arena)
        .to_string(80)
}

fn push(arena: &ParseArena, desc: PatternDesc) -> PatIdx {
    arena.push_typecheck_pattern(Pattern {
        ppat_desc: desc,
        ppat_loc: LocIdx::none(),
        ppat_attributes: Attributes::new(),
    })
}

fn constant(host: &impl Host, arena: &ParseArena, at: u32) -> crate::parser::ast::Constant {
    let constant = match host.pats().constants[at as usize] {
        PatConstant::Int(value) => Constant::Int(i64::from(value)),
        PatConstant::Char(value) => Constant::Char(value),
        PatConstant::String(text) => Constant::String(host.text(text).to_owned()),
        PatConstant::Float(text) => Constant::Float(host.text(text).to_owned()),
        PatConstant::Bigint(text) => {
            let text = host.text(text);
            let digits = text.strip_prefix('-');
            Constant::BigInt(digits.is_none(), digits.unwrap_or(text).to_owned())
        }
    };
    untype_constant(&constant, arena)
}

/// `untype` (66) of a row whose printed parts are `parts`.
fn untype(host: &impl Host, arena: &ParseArena, pat: u32, parts: &[PatIdx]) -> PatIdx {
    let none = LocIdx::none();
    let pats = host.pats();
    let row = pats.rows[pat as usize];
    let desc = match row.kind {
        PatKind::Any | PatKind::Var => PatternDesc::Ppat_any,
        PatKind::Alias => unreachable!("its pattern is printed"),
        PatKind::Constant => PatternDesc::Ppat_constant(constant(host, arena, row.a)),
        PatKind::Interval => PatternDesc::Ppat_interval(Box::new((
            constant(host, arena, row.a),
            constant(host, arena, row.first),
        ))),
        PatKind::Tuple => PatternDesc::Ppat_tuple(arena.push_shared_pat_list(parts)),
        PatKind::Array => PatternDesc::Ppat_array(arena.push_shared_pat_list(parts)),
        PatKind::Construct => {
            let name = Located::new(
                arena.push_typecheck_lident(host.constructor_name(row.a)),
                none,
            );
            PatternDesc::Ppat_construct(name, arena.shared_pat_ctor_args(parts, none))
        }
        PatKind::Variant => {
            let name = host.tag_name(row.a).to_owned();
            PatternDesc::Ppat_variant(Box::new((
                name.into(),
                arena.shared_pat_ctor_args(parts, none),
            )))
        }
        PatKind::Or => {
            let (&first, others) = parts.split_first().expect("two sides");
            return others.iter().fold(first, |left, &right| {
                push(arena, PatternDesc::Ppat_or(left, right))
            });
        }
        PatKind::Record => {
            let mut parts = parts.iter().copied();
            let mut closed = ClosedFlag::Open;
            let count = pats.count(row);
            let mut fields = Vec::with_capacity(count as usize);
            for field in 0..count {
                #[cfg(test)]
                steps::tick();
                let at = (row.first + 2 * field) as usize;
                let member = pats.lists[at];
                let state = field_state(host, member, pats.lists[at + 1]);
                if state != Field::Normal {
                    closed = ClosedFlag::Closed;
                }
                let pat = if state == Field::Missing {
                    let name = Located::new(arena.push_typecheck_lident("None"), none);
                    push(
                        arena,
                        PatternDesc::Ppat_construct(name, Located::new(PatList::EMPTY, none)),
                    )
                } else {
                    parts.next().expect("a part")
                };
                fields.push(PatternRecordField {
                    lid: Located::new(
                        arena.push_typecheck_lident(host.label_name(member & !FIELD_OPTIONAL)),
                        none,
                    ),
                    pat,
                    opt: state == Field::Missing || member & FIELD_OPTIONAL != 0,
                });
            }
            let rest = (row.flags & REST != 0).then(|| {
                let binder = pats.lists[(row.first + 2 * count) as usize];
                RecordPatRest {
                    rest_loc: none,
                    rest_name: Located::new(
                        arena.push_typecheck_string(host.binder_name(binder).to_owned()),
                        none,
                    ),
                    rest_type: None,
                }
            });
            PatternDesc::Ppat_record(Box::new((
                arena.push_shared_pat_field_list(&fields),
                closed,
                rest,
            )))
        }
        PatKind::Dict => {
            let mut parts = parts.iter().copied();
            let mut entries = Vec::new();
            for at in (row.first..row.first + 3 * pats.count(row)).step_by(3) {
                #[cfg(test)]
                steps::tick();
                let Some((_, optional)) = entry(host, pats.lists[at as usize + 2]) else {
                    continue;
                };
                let key = host.text(pats.lists[at as usize]).to_owned();
                entries.push(DictPatternEntry {
                    pdp_key: Located::new(arena.push_typecheck_string(key), none),
                    pdp_pattern: parts.next().expect("a part"),
                    pdp_optional: optional,
                });
            }
            PatternDesc::Ppat_dict(Box::new(entries))
        }
    };
    push(arena, desc)
}
