//! What a unit publishes without the sharing of some names, for the tests of the fork
//! (CHECKER_DEPARTURES.md, Z-1 and Z-2). The names are abbreviations without arguments that
//! the caller lists, as a node says no more of itself than its path. A dependent that links
//! such a node keeps its name. Every other node stays exact: whether two places have one
//! `int` or two is what a dependent publishes (docs/CHECKER_REDESIGN.md, I.2.1).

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

/// The references of a function, a tuple or a constructor. Those of another node stay as
/// they are, which only compares it more strictly.
fn below(desc: &mut PortableTypeDesc) -> Vec<&mut usize> {
    match desc {
        PortableTypeDesc::Tarrow { args, ret } => {
            args.iter_mut().map(|arg| &mut arg.1).chain([ret]).collect()
        }
        PortableTypeDesc::Ttuple(args) | PortableTypeDesc::Tconstr { args, .. } => {
            args.iter_mut().collect()
        }
        _ => Vec::new(),
    }
}

/// The fingerprint `published` has when the nodes of each of `names` are one node.
pub(super) fn merged_fingerprint(mut published: PortableSignature, names: &[&str]) -> u64 {
    let entries = &mut published.type_graph.entries;
    let mut first = HashMap::new();
    let merged = (0..entries.len()).map(|mut at| {
        // A link is what it leads to, as in `followed_fingerprint`.
        while let PortableTypeDesc::Tlink(to) = entries[at].desc {
            at = to;
        }
        match &entries[at].desc {
            PortableTypeDesc::Tconstr { path, args }
                if args.is_empty() && names.iter().any(|name| path.name_eq(name)) =>
            {
                *first.entry((entries[at].level, path.name())).or_insert(at)
            }
            _ => at,
        }
    });
    let merged = Merged(merged.collect());
    for entry in entries {
        for child in below(&mut entry.desc) {
            *child = merged.0[*child];
        }
    }
    remap_signature_refs(&mut published.ps_sig, &merged);
    signature_fingerprint(&HashGraph::of(&published.type_graph), &published.ps_sig)
}

/// `exact_signature`'s text with each node of `names` written out where it stands, and the
/// other nodes numbered without them. A text with a reference to a node that was not met is
/// given back as it is, so it stays exact.
pub(super) fn without_shared_names(signature: &str, names: &[&str]) -> String {
    let written = signature
        .split_once("== items\n")
        .and_then(|(printed, items)| {
            Some(format!("{printed}== items\n{}", written_out(items, names)?))
        });
    written.unwrap_or_else(|| signature.to_string())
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

/// `text` with the nodes of `names` written out, and the others numbered in the order they
/// are written.
fn written_out(text: &str, names: &[&str]) -> Option<String> {
    let (mut out, mut rest) = (String::new(), text);
    let (mut met, mut next) = (HashMap::new(), 0);
    while let Some((before, here, number, after)) = next_mark(rest) {
        out.push_str(before);
        rest = after;
        if !here {
            out.push_str(&match met.get(&number)? {
                Ok(name) => String::from(*name),
                Err(number) => format!("@{number}"),
            });
            continue;
        }
        let body = after
            .strip_prefix('(')
            .and_then(|body| body.split_once(')'));
        if let Some((name, after)) = body
            && names.contains(&name)
        {
            met.insert(number, Ok(name));
            out.push_str(name);
            rest = after;
        } else {
            met.insert(number, Err(next));
            out.push_str(&format!("&{next}"));
            next += 1;
        }
    }
    out.push_str(rest);
    Some(out)
}

mod tests {
    use super::super::canonical::exact_signature;
    use super::super::decl_oracle::Library;
    use super::{merged_fingerprint, without_shared_names};
    use crate::context::IdGenerator;
    use crate::driver::{CompilerOptions, compile_source_in_process};
    use crate::types::context::TypeContext;
    use std::sync::Arc;

    /// The items of the unit that has `ty` in an external's type, and its fingerprint, with
    /// the names that `names` lists as one node.
    fn published(ty: String, names: &[&str]) -> (String, u64) {
        let text = format!("external f: {ty} => int = \"f\"");
        let options = CompilerOptions {
            nopervasives: true,
            warning_specs: vec!["-a".to_string()],
            ..Default::default()
        };
        let lib = "type num = int\ntype own = {n: int}\ntype box<'a> = array<'a>";
        let registry = Library::new(&[("Lib", lib)]).registry;
        let done =
            compile_source_in_process(&text, "Case.res", "Case", &options, &registry, false, None);
        let unit = done.unwrap_or_else(|error| panic!("{text}: {error}"));
        let ctx = TypeContext::new(Arc::new(IdGenerator::new()));
        let unit = unit.pers_struct.expect("published");
        let graph = unit.with_published_graph(&ctx, |published| published.portable());
        let segment = super::super::bridge::from_old::published_segment(&unit, &ctx);
        let text = without_shared_names(&exact_signature(&segment.expect("a segment")), names);
        // Without the places, as two texts are not of one length.
        let items = text.split_once("== items\n").unwrap().1;
        (
            items.split_once("== exports\n").unwrap().0.to_string(),
            merged_fingerprint(graph.expect("a graph"), names),
        )
    }

    /// `(k, k)` with one node and with two is the same for a listed name only: in the text
    /// and in the fingerprint.
    #[test]
    fn only_listed_names_are_merged() {
        for (ty, merged) in [
            ("Lib.num", true),
            ("Lib.own", false),
            ("int", false),
            ("array<int>", false),
            ("array<Lib.num>", false),
            ("Lib.box<int>", false),
            ("(Lib.num, Lib.num)", false),
            ("(Lib.num => Lib.num)", false),
            ("array<'b>", false),
            ("array<{\"x\": Lib.num}>", false),
            ("array<[#a]>", false),
        ] {
            let pairs = [format!("(({ty} as 'k), 'k)"), format!("({ty}, {ty})")];
            let [one, two] = pairs.clone().map(|ty| published(ty, &[]));
            assert!(
                one.0 != two.0 && one.1 != two.1,
                "{ty}\n{}\n{}",
                one.0,
                two.0
            );
            let [one, two] = pairs.map(|ty| published(ty, &["Lib.num"]));
            assert_eq!(one.0 == two.0, merged, "{ty}\n{}\n{}", one.0, two.0);
            assert_eq!(one.1 == two.1, merged, "{ty}");
        }
        // A cycle, and a reference to no node.
        for text in [
            "== items\nvalue v: &0(o<@0>)\n",
            "== items\nvalue v: &0(o<@1>)\n",
        ] {
            assert_eq!(without_shared_names(text, &["o"]), text);
        }
        assert_eq!(
            without_shared_names(
                "== items\nvalue v: &0((&1(t), &2(o<'0>), &3(u)) => @1) @2 @3\n",
                &["t"]
            ),
            "== items\nvalue v: &0((t, &1(o<'0>), &2(u)) => t) @1 @2\n"
        );
    }
}
