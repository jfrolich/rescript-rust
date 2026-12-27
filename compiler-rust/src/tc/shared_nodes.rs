//! What a unit publishes without the sharing of its closed nodes, for the tests of the
//! fork (CHECKER_DEPARTURES.md, Y-1). A node is closed here when it is a function, a
//! tuple or a constructor and every node below it is one: no variable of any kind, no
//! object, no polymorphic variant, no quantifier, no package and no cycle. Whether two
//! places have one closed node or two equal ones changes no type.

use crate::cmi::portable_types::{
    HashGraph, PortableSignature, PortableTypeDesc, SignatureRefMap, remap_signature_refs,
    signature_fingerprint,
};
use crate::types::VariantLayoutRef;
use crate::types::type_expr::TypeExprRef;
use std::collections::HashMap;

/// A node by the node that stands for it.
struct Merged(Vec<usize>);

impl SignatureRefMap for Merged {
    fn ty(&self, r: TypeExprRef) -> TypeExprRef {
        TypeExprRef::from_usize(self.0[r.index()])
    }
    fn layout(&self, r: VariantLayoutRef) -> VariantLayoutRef {
        r
    }
}

/// The references of a node that can be closed, `None` of any other.
fn below(desc: &mut PortableTypeDesc) -> Option<Vec<&mut usize>> {
    match desc {
        PortableTypeDesc::Tarrow { args, ret } => {
            Some(args.iter_mut().map(|arg| &mut arg.1).chain([ret]).collect())
        }
        PortableTypeDesc::Ttuple(args) | PortableTypeDesc::Tconstr { args, .. } => {
            Some(args.iter_mut().collect())
        }
        _ => None,
    }
}

/// The fingerprint `published` has when equal closed nodes are one node.
pub(super) fn merged_fingerprint(mut published: PortableSignature) -> u64 {
    let entries = &mut published.type_graph.entries;
    // A link is what it leads to, as in `followed_fingerprint`.
    let mut merged: Vec<usize> = (0..entries.len())
        .map(|mut at| {
            while let PortableTypeDesc::Tlink(to) = entries[at].desc {
                at = to;
            }
            at
        })
        .collect();
    let ends = merged.clone();
    let mut closed = vec![false; entries.len()];
    let mut first = HashMap::new();
    // One height of closed nodes a round; what is on a cycle never becomes closed.
    loop {
        let mut more = false;
        for at in 0..entries.len() {
            let level = entries[at].level;
            let mut desc = entries[at].desc.clone();
            let Some(children) = below(&mut desc) else {
                continue;
            };
            if closed[at] || !children.iter().all(|child| closed[ends[**child]]) {
                continue;
            }
            for child in children {
                *child = merged[ends[*child]];
            }
            merged[at] = *first.entry(format!("{level} {desc:?}")).or_insert(at);
            (closed[at], more) = (true, true);
        }
        if !more {
            break;
        }
    }
    let merged = Merged(ends.iter().map(|end| merged[*end]).collect());
    for entry in entries {
        // The nodes below an object or a polymorphic variant stay as they are.
        for child in below(&mut entry.desc).into_iter().flatten() {
            *child = merged.0[*child];
        }
    }
    remap_signature_refs(&mut published.ps_sig, &merged);
    signature_fingerprint(&HashGraph::of(&published.type_graph), &published.ps_sig)
}

/// `exact_signature`'s text with each closed node written out where it stands, and the
/// other nodes numbered without them. A text that cannot be read as one of types is
/// given back as it is, so it stays exact.
pub(super) fn without_closed_nodes(signature: &str) -> String {
    let Some((printed, items)) = signature.split_once("== items\n") else {
        return signature.to_string();
    };
    match written(items, &mut HashMap::new()).and_then(|items| renumbered(&items)) {
        Some(items) => format!("{printed}== items\n{items}"),
        None => signature.to_string(),
    }
}

/// The parts of a text around its next mark of a node, `&3` or `@3`: what is before it,
/// whether the node is written there, its number, and what is after it. An `@` before a
/// name is an attribute's.
fn next_mark(text: &str) -> Option<(&str, bool, u32, &str)> {
    let mut from = 0;
    loop {
        let at = from + text[from..].find(['&', '@'])?;
        let digits = text[at + 1..].bytes().take_while(u8::is_ascii_digit);
        let end = at + 1 + digits.count();
        if let Ok(number) = text[at + 1..end].parse() {
            return Some((
                &text[..at],
                text[at..].starts_with('&'),
                number,
                &text[end..],
            ));
        }
        from = at + 1;
    }
}

/// `text` with its closed nodes written out. `met` has the text of each closed node that
/// was written, and `None` for another and for one that is not finished: a reference to
/// that is a cycle. `None` when a parenthesis does not close or a node was not met.
fn written(text: &str, met: &mut HashMap<u32, Option<String>>) -> Option<String> {
    let (mut out, mut rest) = (String::new(), text);
    while let Some((before, here, number, after)) = next_mark(rest) {
        out.push_str(before);
        rest = after;
        if !here {
            match met.get(&number)? {
                Some(closed) => out.push_str(closed),
                None => out.push_str(&format!("@{number}")),
            }
            continue;
        }
        let mut depth = 0;
        let end = after.find(|c| {
            depth += i32::from(c == '(') - i32::from(c == ')');
            depth == 0
        })?;
        let body = after[..end].strip_prefix('(')?;
        rest = &after[end + 1..];
        met.insert(number, None);
        let body = written(body, met)?;
        if is_closed(&body) {
            out.push_str(&body);
            met.insert(number, Some(body));
        } else {
            out.push_str(&format!("&{number}({body})"));
        }
    }
    out.push_str(rest);
    Some(out)
}

/// Whether the node with this text is closed, of which the closed nodes below are written
/// out already: a mark that is left is one that is not. A name that has one of these words
/// in it makes its node an open one, which is only compared more strictly.
fn is_closed(body: &str) -> bool {
    const OPEN: [&str; 11] = [
        "'",
        "!",
        "&",
        "@",
        "<link>",
        "object{",
        "utable]: ",
        "nil",
        "variant[",
        "poly[",
        "package(",
    ];
    !OPEN.iter().any(|part| body.contains(part))
}

/// `text` with the nodes numbered in the order they are written.
fn renumbered(text: &str) -> Option<String> {
    let (mut out, mut rest) = (String::new(), text);
    let (mut numbers, mut next) = (HashMap::new(), 0);
    while let Some((before, here, number, after)) = next_mark(rest) {
        if here {
            numbers.insert(number, next);
            next += 1;
        }
        let mark = if here { '&' } else { '@' };
        out.push_str(&format!("{before}{mark}{}", numbers.get(&number)?));
        rest = after;
    }
    out.push_str(rest);
    Some(out)
}

mod tests {
    use super::super::canonical::exact_signature;
    use super::{PortableSignature, PortableTypeDesc, merged_fingerprint, without_closed_nodes};
    use crate::cmi::persistent_env::ModuleRegistry;
    use crate::cmi::portable_types::{
        PortableRowDesc, PortableRowField, PortableTypeEntry, PortableTypeGraph,
    };
    use crate::context::IdGenerator;
    use crate::driver::{CompilerOptions, compile_source_in_process};
    use crate::ident::Ident;
    use crate::types::asttypes::MutableFlag;
    use crate::types::context::TypeContext;
    use crate::types::decl::{SignatureItem, ValueDescription, ValueKind};
    use crate::types::decl_loc::DeclLoc;
    use crate::types::path::Path;
    use crate::types::type_expr::{GENERIC_LEVEL, TypeExprRef};
    use std::sync::Arc;

    fn named(name: &str, args: Vec<usize>) -> PortableTypeDesc {
        let path = Path::pident(Ident::create_persistent(name));
        PortableTypeDesc::Tconstr { path, args }
    }

    /// The fingerprint of `let v: (n<l>, n<l>)`, where `l` is node 0 of `leaf`: one node
    /// `n<l>` in both places, or two of one leaf.
    fn pair(leaf: &[PortableTypeDesc], shared: bool) -> u64 {
        let mut nodes = leaf.to_vec();
        let first = nodes.len();
        nodes.extend([named("n", vec![0]), named("n", vec![0])]);
        nodes.push(PortableTypeDesc::Ttuple(vec![
            first,
            first + usize::from(!shared),
        ]));
        let root = TypeExprRef::from_usize(nodes.len() - 1);
        let entry = |desc| PortableTypeEntry {
            desc,
            level: GENERIC_LEVEL,
        };
        let value = ValueDescription {
            val_type: root,
            val_kind: ValueKind::ValReg,
            val_loc: DeclLoc::none(),
            val_attributes: Default::default(),
            val_path: None,
        };
        merged_fingerprint(PortableSignature {
            ps_sig: vec![SignatureItem::SigValue(
                Ident::create_persistent("v"),
                value,
            )],
            cmi_longident_names: Vec::new(),
            type_graph: PortableTypeGraph {
                entries: nodes.into_iter().map(entry).collect(),
                variant_layouts: Vec::new(),
                mutabilities: vec![MutableFlag::Immutable],
            },
            locations: Default::default(),
        })
    }

    /// One row a kind of node: only below functions, tuples and constructors is it the same
    /// whether two places have one node.
    #[test]
    fn only_closed_nodes_are_merged() {
        use PortableTypeDesc as D;
        let row = |fields, more| {
            D::Tvariant(PortableRowDesc {
                row_fields: fields,
                row_more: more,
                row_closed: true,
                row_fixed: false,
                row_name: None,
            })
        };
        let either = PortableRowField::Reither {
            constant: true,
            types: Vec::new(),
            matched: false,
        };
        let field = |rest| D::Tfield {
            name: crate::name::Name::new("x"),
            mutability: 0,
            typ: 2,
            rest,
        };
        let int = || named("int", vec![]);
        let kinds: [(&str, Vec<D>, bool); 13] = [
            ("a name", vec![int()], true),
            ("a tuple", vec![D::Ttuple(vec![1, 1]), int()], true),
            (
                "a function",
                vec![
                    D::Tarrow {
                        args: vec![],
                        ret: 1,
                    },
                    int(),
                ],
                true,
            ),
            ("a variable", vec![D::Tvar(None)], false),
            (
                "one two below",
                vec![named("o", vec![1]), D::Tvar(None)],
                false,
            ),
            ("a universal variable", vec![D::Tunivar(None)], false),
            ("a row variable", vec![row(vec![], 1), D::Tvar(None)], false),
            (
                "an open tag",
                vec![row(vec![("a".into(), either)], 1), D::Tnil],
                false,
            ),
            (
                "an open object",
                vec![D::Tobject { fields: 1 }, field(3), int(), D::Tvar(None)],
                false,
            ),
            (
                "a closed object",
                vec![D::Tobject { fields: 1 }, field(3), int(), D::Tnil],
                false,
            ),
            ("the end of an object", vec![D::Tnil], false),
            (
                "a quantifier",
                vec![
                    D::Tpoly {
                        body: 1,
                        vars: vec![],
                    },
                    int(),
                ],
                false,
            ),
            ("a cycle", vec![named("o", vec![0])], false),
        ];
        for (kind, leaf, merged) in kinds {
            assert_eq!(pair(&leaf, true) == pair(&leaf, false), merged, "{kind}");
        }
    }

    /// The same of the text, for the kinds that can be written with `as`: `(k, k)` with one
    /// node and with two.
    #[test]
    fn only_closed_nodes_are_written_out() {
        let text_of = |ty: String| {
            let text = format!("external f: {ty} => int = \"f\"");
            let options = CompilerOptions {
                nopervasives: true,
                warning_specs: vec!["-a".to_string()],
                ..Default::default()
            };
            let registry = ModuleRegistry::new();
            let done = compile_source_in_process(
                &text, "Case.res", "Case", &options, &registry, false, None,
            );
            let unit = done.unwrap_or_else(|error| panic!("{text}: {error}"));
            let ctx = TypeContext::new(Arc::new(IdGenerator::new()));
            let unit = unit.pers_struct.expect("published");
            let segment = super::super::bridge::from_old::published_segment(&unit, &ctx);
            exact_signature(&segment.expect("a segment"))
        };
        for (ty, closed) in [
            ("array<int>", true),
            ("(int, array<string>)", true),
            ("(int => array<int>)", true),
            ("array<'b>", false),
            ("array<(int, 'b)>", false),
            ("array<[> #a]>", false),
            ("array<[< #a | #b > #b]>", false),
            ("array<[#a]>", false),
            ("array<{..\"x\": int}>", false),
            ("array<{\"x\": int}>", false),
        ] {
            let one = text_of(format!("(({ty} as 'k), 'k)"));
            let two = text_of(format!("({ty}, {ty})"));
            assert_ne!(one, two, "{ty}");
            let [one_out, two_out] = [&one, &two].map(|text| without_closed_nodes(text));
            // Without the places, as the two texts are not of one length.
            let items = |text: &str| {
                let items = text.split_once("== items\n").unwrap().1;
                items.split_once("== exports\n").unwrap().0.to_string()
            };
            assert_eq!(
                items(&one_out) == items(&two_out),
                closed,
                "{ty}\n{one_out}\n{two_out}"
            );
            // The node that is shared is still named by its number.
            assert_eq!(items(&one_out).contains('@'), !closed, "{ty}\n{one_out}");
        }
        // A cycle, and a text that is none of types.
        for text in [
            "== items\nvalue v: &0(o<@0>)\n",
            "== items\nvalue v: &0(o\n",
        ] {
            assert_eq!(without_closed_nodes(text), text);
        }
        assert_eq!(
            without_closed_nodes("== items\nvalue v: &0((&1(t), &2(o<'0>)) => @1) @2\n"),
            "== items\nvalue v: &0((t, &1(o<'0>)) => t) @1\n"
        );
    }
}
