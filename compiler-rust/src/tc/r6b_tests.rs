//! Tests of slice R6b (CHECKER_REWRITE.md, "R6b as designed"): annotations of
//! polymorphic variants and objects as the types of declarations, and tags and
//! objects as expressions. The verdicts
//! are those of an OCaml built from `compiler/`; the types are today's
//! checker's, whose text has the order of the tags and fields, what is settable
//! and closed, the row's name and which nodes are shared.

use super::Declined;
use super::decl_oracle::*;
use super::member_tests::place;
use super::r5a3_tests::linear;
use super::steps;
use super::walk::ErrorKind;
use super::walk_oracle::{WAYS, Ways, new_values, old_values};
use super::walk_tests::linear as walk_linear;

/// Whether OCaml accepts each.
const PROGRAMS: &[(&str, bool)] = &[
    // Rec object.
    ("type rec t = {\"x\": t}", true),
    // Rec variant.
    ("type rec t = [#leaf | #node(t, t)]", true),
    // Rec under array.
    ("type rec u = array<u>", false),
    // Rec through row and abbreviation.
    ("type rec a = {\"x\": b} and b = a", true),
    // Rec through abbreviation only.
    ("type rec a = b and b = a", false),
    // Earlier abbreviation with a row.
    ("type h<'a> = {\"x\": 'a}\ntype rec u = h<u>", true),
    // Earlier abbreviation row and beside.
    ("type h<'a> = ({\"x\": 'a}, 'a)\ntype rec u = h<u>", false),
    // Group abbreviation with row.
    ("type rec u = h<u> and h<'a> = {\"x\": 'a}", false),
    // Group abbreviation with row and beside.
    ("type rec u = h<u> and h<'a> = ({\"x\": 'a}, 'a)", false),
    // Cycle inside a row.
    ("type rec t = {\"x\": array<u>} and u = array<u>", false),
    // Irregular through a row.
    ("type rec t<'a> = {\"x\": t<array<'a>>}", false),
    // Regular through a row.
    ("type rec t<'a> = {\"x\": t<'a>, \"y\": 'a}", true),
    // Irregular through a variant.
    ("type rec t<'a> = [#a(t<option<'a>>) | #b('a)]", false),
    // Record through object.
    ("type rec t = {x: u} and u = {\"y\": t}", true),
    // Open object.
    ("type t = {..\"x\": int}", false),
    // Open variant.
    ("type t = [> #a]", false),
    // Bounded variant all.
    ("type t = [< #a | #b > #a #b]", true),
    // Contravariant object.
    ("type t<-'a> = {\"x\": 'a}", false),
    // Covariant settable.
    ("type t<+'a> = {@set \"x\": 'a}", false),
    // Covariant object.
    ("type t<+'a> = {\"x\": 'a}", true),
    // Covariant variant.
    ("type t<+'a> = [#a('a)]", true),
    // Contravariant variant.
    ("type t<-'a> = [#a('a)]", false),
    // Contravariant in an argument.
    ("type t<-'a> = [#a('a => int)]", true),
    // Unbound in a field.
    ("type t = {\"x\": 'a}", false),
    // Unbound in a tag.
    ("type t = [#a('a)]", false),
    // Inherit.
    ("type s = [#a | #b(int)]\ntype t = [s | #c]\ntype u = [t | s]", true),
    // Inherit clash.
    ("type s = [#a(int)]\ntype t = [s | #a(string)]", false),
    // Inherit record.
    ("type s = {x: int}\ntype t = [s | #a]", false),
    // Inherit object.
    ("type s = {\"a\": int, \"b\": string}\ntype t = {...s, \"c\": int}", true),
    // Inherit object clash.
    ("type s = {\"a\": int}\ntype t = {...s, \"a\": string}", false),
    // Inherit not object.
    ("type s = array<int>\ntype t = {...s, \"a\": string}", false),
    // Tag twice.
    ("type t = [#a(int) | #a(int)]", true),
    // Tag twice clash.
    ("type t = [#a(int) | #a]", false),
    // Bound not written.
    ("type t = [< #a > #b]", false),
    // Settable twice.
    ("type s = {\"a\": int}\ntype t = {...s, @set \"a\": int}", true),
    // Polymorphic field.
    ("type t = {\"f\": 'a. 'a => 'a}", true),
    // Polymorphic field row.
    ("type t = {\"f\": 'a. ([> #a] as 'a) => int}", true),
    // Polymorphic field row twice.
    ("type t = {\"f\": 'a. ([> #a] as 'a, 'a) => int}", true),
    // Binder closed row.
    ("type t = {\"f\": 'a. ([#a] as 'a) => int}", false),
];

/// An object or a variant below a parameter: OCaml accepts most of these, and a
/// use of such a type is not matched with its declaration yet.
const BELOW_A_PARAMETER: &[&str] = &[
    // Open object as parameter.
    "type t<'a> = {..\"x\": int} as 'a",
    // Open variant as parameter.
    "type t<'a> = [> #a] as 'a",
    // Bounded variant as parameter.
    "type t<'a> = [< #a | #b(int) > #a] as 'a",
    // Covariant either.
    "type t<+'a, 'b> = ([< #a('a) | #b > #b] as 'b)",
    // Inherit open.
    "type s<'a> = [> #a] as 'a\ntype t<'a> = [s<'a> | #b]",
    // Constraint object.
    "type t<'a> = array<'b> constraint 'a = {\"x\": 'b}\ntype u = t<{\"x\": int}>",
    // Constraint object other order.
    "type t<'a> = ('b, 'c) constraint 'a = {\"x\": 'b, \"a\": 'c}\ntype u = t<{\"a\": int, \"x\": string}>",
    // Constraint clash.
    "type t<'a> = array<'b> constraint 'a = {\"x\": 'b}\ntype u = t<{\"y\": int}>",
];

#[test]
fn declarations_have_ocamls_verdict_and_todays_types() {
    let mut worker = NewSide::new();
    for &(text, accepted) in PROGRAMS {
        let new = worker.judge(text);
        assert_eq!(new, NewSide::new().judge(text), "{text}");
        assert_eq!(matches!(new, Verdict::Accepted(_)), accepted, "{text}: {new:?}");
        assert!(!matches!(new, Verdict::Declined(_)), "{text}: {new:?}");
        assert_eq!(old_judge(text), new, "{text}");
    }
}

#[test]
fn a_row_below_a_parameter_declines() {
    let mut worker = NewSide::new();
    for text in BELOW_A_PARAMETER {
        let new = worker.judge(text);
        assert!(matches!(new, Verdict::Declined(_)), "{text}: {new:?}");
    }
}

/// The order of OCaml's hash table, which changes with its size: 32 buckets up
/// to 64 tags, twice as many after each doubling.
#[test]
fn many_tags_and_fields_have_todays_order() {
    for count in [2, 31, 64, 65, 128, 129, 300] {
        let tags: Vec<String> = (0..count).map(|at| format!("#t{at}")).collect();
        let fields: Vec<String> = (0..count).map(|at| format!("\"f{at}\": int")).collect();
        let text = format!("type t = [{}]\ntype o = {{{}}}", tags.join(" | "), fields.join(", "));
        assert_eq!(NewSide::new().judge(&text), old_judge(&text), "{count}");
    }
}

/// Types of another unit, inherited and expanded.
#[test]
fn rows_of_another_unit() {
    let library = Library::new(&[(
        "Row",
        "type o = {\"a\": int, @set \"b\": string}\ntype v = [#a | #b(o)]\ntype w = [v | #c]\n\
         type p<'a> = [#p('a)]\ntype uo = array<o>\n",
    )]);
    let mut worker = library.worker();
    for text in [
        "type t = (Row.o, Row.v, Row.uo)",
        "type t = [Row.v | #d]",
        "type t = [Row.w]",
        "type t = [Row.p<int> | #a(string)]",
        "type t = {...Row.o, \"c\": int}",
        "type t = [Row.v | #b(int)]",
        "type t = [Row.o | #b]",
        "type t = {...Row.v, \"c\": int}",
    ] {
        assert_eq!(worker.judge(text), old_judge_in(&library.registry, text), "{text}");
    }
}

/// Each tag and field is one of a node's parts; what is under an inner node
/// takes nothing of the outer's.
#[test]
fn a_name_is_found_in_its_own_node_only() {
    for text in [
        "type t = [#a([#a | #b]) | #b(int)]",
        "type t = [#a([#a | #b]) | #b(int) | #a([#b | #a])]",
        "type t = {\"a\": {\"a\": int, \"b\": int}, \"b\": string}",
        "type t = [#a({\"a\": int}) | #b([#a(int)])]",
    ] {
        let new = NewSide::new().judge(text);
        assert!(matches!(new, Verdict::Accepted(_)), "{text}: {new:?}");
        assert_eq!(new, old_judge(text), "{text}");
    }
}

/// The cost of every loop over tags, fields and nesting, as a relation of two
/// sizes.
#[test]
fn annotations_are_linear() {
    let list = |n: usize, item: &dyn Fn(usize) -> String, by: &str| {
        (0..n).map(item).collect::<Vec<_>>().join(by)
    };
    let tag = |at: usize| format!("#t{at}(int)");
    let field = |at: usize| format!("\"f{at}\": int");
    linear("tags", |n| format!("type t = [{}]", list(n, &tag, " | ")), true, 60);
    linear("fields", |n| format!("type t = {{{}}}", list(n, &field, ", ")), true, 60);
    linear("one tag again", |n| format!("type t = [{}]", list(n, &|_| "#a(int)".into(), " | ")), true, 100);
    linear(
        "an inherited variant",
        |n| format!("type s = [{}]\ntype t = [s | #z]", list(n, &tag, " | ")),
        true,
        120,
    );
    linear(
        "an inherited object",
        |n| format!("type s = {{{}}}\ntype t = {{...s, \"z\": int}}", list(n, &field, ", ")),
        true,
        120,
    );
    linear(
        "a lower bound",
        |n| {
            let names = list(n, &|at| format!("#t{at}"), " ");
            format!("type t = [< {} > {names}]", list(n, &|at| format!("#t{at}"), " | "))
        },
        true,
        60,
    );
    linear("variants inside", |n| format!("type t = {}int{}", "[#a(".repeat(n), ")]".repeat(n)), true, 60);
    linear("objects inside", |n| format!("type t = {}int{}", "{\"a\": ".repeat(n), "}".repeat(n)), true, 60);
}

/// Tags, literals, reads and writes as expressions: `None` when OCaml accepts
/// the unit, else its error and the place.
const EXPRESSIONS: &[(&str, Option<(ErrorKind, &str)>)] = &[
    // Constant tag.
    ("let a = #a", None),
    // Tag argument.
    ("let a = #a(1)", None),
    // Tag arguments.
    ("let a = #a(1, \"\")", None),
    // Tag tuple.
    ("let a = #a((1, \"\"))", None),
    // Number.
    ("let a = #12", None),
    // Number too large.
    ("let a = #2147483648", Some((ErrorKind::PolyvarLiteralOverflow, "1:9-19"))),
    // Tag at static.
    ("type s = [#a | #b(int) | #c(int, string)]\ntype t = {s: s}\nlet a = {s: #a}\nlet b = {s: #b(1)}\nlet c = {s: #c(1, \"\")}", None),
    // Tag clash.
    ("type s = [#a | #b(int)]\ntype t = {s: s}\nlet b = {s: #b(\"\")}", Some((ErrorKind::ExprTypeClash, "3:16-17"))),
    // Tag missing.
    ("type s = [#a | #b(int)]\ntype t = {s: s}\nlet b = {s: #c}", Some((ErrorKind::ExprTypeClash, "3:13-14"))),
    // Tag no argument.
    ("type s = [#a | #b(int)]\ntype t = {s: s}\nlet b = {s: #b}", Some((ErrorKind::ExprTypeClash, "3:13-14"))),
    // Tag an argument.
    ("type s = [#a | #b(int)]\ntype t = {s: s}\nlet b = {s: #a(1)}", Some((ErrorKind::ExprTypeClash, "3:13-17"))),
    // Tag count.
    ("type s = [#a | #b(int)]\ntype t = {s: s}\nlet b = {s: #b(1, 2)}", Some((ErrorKind::ExprTypeClash, "3:15-20"))),
    // Expected record goes to payload.
    ("type a = {y: int}\ntype t = {k: [#k(a)]}\ntype b = {y: string}\nlet f = {k: #k({y: 1})}", None),
    // Two tags of if.
    ("let f = c => if c { #a } else { #b(1) }", None),
    // Clash of if.
    ("let f = c => if c { #a(1) } else { #a(\"\") }", Some((ErrorKind::ExprTypeClash, "1:39-40"))),
    // Nested.
    ("let f = x => #a(#b(x), #a)", None),
    // Parameterized variant.
    ("type v<'a> = [#some('a) | #none]\ntype t<'a> = {v: v<'a>}\nlet f = x => {v: #some(x)}\nlet g = {v: #none}", None),
    // Function generalizes.
    ("let f = _ => #a\nlet g = (f(1), f(\"\"))", None),
    // Bare tag.
    ("let f = {let r = #a(x => x); r}", None),
    // Literal.
    ("let a = {\"a\": 1, \"b\": \"\"}", None),
    // Literal same name.
    ("let a = {\"a\": 1, \"b\": 2, \"a\": 3}", None),
    // Literal same name three.
    ("let a = {\"a\": 1, \"a\": 2, \"b\": 2, \"a\": 3}", None),
    // Literal same name clash.
    ("let a = {\"a\": 1, \"a\": \"\"}", Some((ErrorKind::ExprTypeClash, "1:23-24"))),
    // Literal inside.
    ("let a = {\"a\": {\"b\": 1, \"a\": 2}, \"b\": {\"a\": \"\"}, \"a\": {\"b\": 3, \"a\": 4}}", None),
    // Literal below later.
    ("let f = x => {\"a\": x, \"b\": {\"a\": 1}, \"a\": 2}", None),
    // Literal in object type.
    ("type t = {o: {\"x\": int, \"y\": string}}\nlet a = {o: {\"y\": \"\", \"x\": 1}}", None),
    // Literal missing.
    ("type t = {o: {\"x\": int, \"y\": string}}\nlet a = {o: {\"x\": 1}}", Some((ErrorKind::ExprTypeClash, "2:13-20"))),
    // Literal more.
    ("type t = {o: {\"x\": int}}\nlet a = {o: {\"x\": 1, \"y\": 1}}", Some((ErrorKind::ExprTypeClash, "2:13-28"))),
    // Literal settable.
    ("type s = {@set \"x\": int}\ntype t = {o: s}\nlet a = {o: {\"x\": 1}}", Some((ErrorKind::ExprTypeClash, "3:13-20"))),
    // Literal tells nothing.
    ("type a = {y: int}\ntype t = {o: {\"p\": a}}\ntype b = {y: string}\nlet f = {o: {\"p\": {y: 1}}}", Some((ErrorKind::ExprTypeClash, "4:23"))),
    // Literal weak.
    ("let a = {\"f\": x => x}", Some((ErrorKind::NonGeneralizable, "1:5"))),
    // Literal function used.
    ("let g = () => {let o = {\"f\": x => x}; (o[\"f\"](1), o[\"f\"](\"\"))}", Some((ErrorKind::ExprTypeClash, "1:58-59"))),
    // Read.
    ("type t = {o: {\"x\": int}}\nlet f = r => r.o[\"x\"]", None),
    // Read missing.
    ("type t = {o: {\"x\": int}}\nlet f = r => r.o[\"y\"]", Some((ErrorKind::UndefinedMethod, "2:14-16"))),
    // Read opens.
    ("let f = o => o[\"x\"]", None),
    // Read twice.
    ("let f = o => (o[\"x\"], o[\"y\"], o[\"x\"])", None),
    // Read of no object.
    ("let f = 1[\"x\"]", Some((ErrorKind::UndefinedMethod, "1:9"))),
    // Read polymorphic.
    ("type t = {o: {\"f\": 'a. 'a => 'a}}\nlet f = r => (r.o[\"f\"](1), r.o[\"f\"](\"\"))", None),
    // Read inside.
    ("let f = o => o[\"a\"][\"b\"][\"c\"]", None),
    // Read through abbreviation.
    ("type o = {\"x\": int}\ntype p = o\ntype t = {o: p}\nlet f = r => r.o[\"x\"]", None),
    // Read outer variable.
    ("let f = o => {let g = () => o[\"x\"]; (g(), g(), o[\"y\"])}", None),
    // Recursive read.
    ("let f = o => o[\"f\"](o)", None),
    // Write.
    ("type s = {@set \"x\": int}\ntype t = {o: s}\nlet f = r => r.o[\"x\"] = 1", None),
    // Write not settable.
    ("type t = {o: {\"x\": int}}\nlet f = r => r.o[\"x\"] = 1", Some((ErrorKind::ObjectFieldNotMutable, "2:14-25"))),
    // Write missing.
    ("type s = {@set \"x\": int}\ntype t = {o: s}\nlet f = r => r.o[\"y\"] = 1", Some((ErrorKind::UndefinedMethod, "3:14-16"))),
    // Write opens.
    ("let f = o => o[\"x\"] = 1", None),
    // Write after read.
    ("let f = o => (o[\"x\"], o[\"x\"] = 1)", None),
    // Write clash.
    ("type s = {@set \"x\": int}\ntype t = {o: s}\nlet f = r => r.o[\"x\"] = \"\"", Some((ErrorKind::ExprTypeClash, "3:25-26"))),
    // Write polymorphic.
    ("type s = {@set \"f\": 'a. 'a => 'a}\ntype t = {o: s}\nlet f = r => r.o[\"f\"] = x => x", None),
    // Write less general.
    ("type s = {@set \"f\": 'a. 'a => 'a}\ntype t = {o: s}\nlet f = (r, y) => r.o[\"f\"] = x => {let z = [x, y]; x}", Some((ErrorKind::LessGeneral, "3:30-53"))),
    // Write of polymorphic clash.
    ("type s = {@set \"f\": 'a. 'a => 'a}\ntype t = {o: s}\nlet f = r => r.o[\"f\"] = x => \"\"", Some((ErrorKind::LessGeneral, "3:25-31"))),
    // Write polymorphic expansive.
    ("type s = {@set \"f\": 'a. array<'a>}\ntype t = {o: s}\nlet f = r => r.o[\"f\"] = []", Some((ErrorKind::LessGeneral, "3:25-26"))),
    // Write of no object.
    ("let f = 1[\"x\"] = 2", Some((ErrorKind::UndefinedMethod, "1:9"))),
    // Write unit.
    ("let f = o => [o[\"x\"] = 1, ()]", None),
    // Write to a literal.
    ("let f = {\"x\": 1}[\"x\"] = 2", Some((ErrorKind::ObjectFieldNotMutable, "1:9-25"))),
    // Literal weak in tag.
    ("let f = #a({\"f\": x => x})", Some((ErrorKind::NonGeneralizable, "1:5"))),
    // Coercions.
    // Widen.
    ("type s = [#a]\ntype w = [#a | #b]\ntype t = {s: s}\nlet f = r => (r.s :> w)", None),
    // Widen used value.
    ("type w = [#a | #b]\nlet f = (c, x) => {let y = (if c { x } else { #a } :> w); (x, y)}", None),
    // Literal.
    ("type w = [#a | #b]\nlet f = (#a :> w)", None),
    // Literal of a tag that is not there.
    ("type w = [#a | #b]\nlet f = (#c :> w)", Some((ErrorKind::NotSubtype, "2:10-16"))),
    // Not a subtype.
    ("type s = [#a | #c]\ntype w = [#a | #b]\ntype t = {s: s}\nlet f = r => (r.s :> w)", Some((ErrorKind::NotSubtype, "4:15-22"))),
    // Object drops a field.
    ("type o = {\"x\": int}\nlet f = ({\"x\": 1, \"y\": 2} :> o)", None),
    // Object lacks a field.
    ("type o = {\"x\": int, \"z\": int}\nlet f = ({\"x\": 1, \"y\": 2} :> o)", Some((ErrorKind::NotSubtype, "2:10-30"))),
    // Invariant argument.
    ("type s = {contents: [#a]}\ntype w<'a> = {mutable c: 'a}\ntype t = {s: w<[#a]>}\nlet f = r => (r.s :> w<[#a | #b]>)", Some((ErrorKind::NotSubtype, "4:15-33"))),
    // Array.
    ("type t = {s: array<[#a]>}\nlet f = r => (r.s :> array<[#a | #b]>)", Some((ErrorKind::NotSubtype, "2:15-37"))),
    // Covariant.
    ("type t = {s: option<[#a]>}\nlet f = r => (r.s :> option<[#a | #b]>)", None),
    // Function.
    ("type a = [#a]\ntype w = [#a | #b]\ntype t = {s: w => a}\nlet f = r => (r.s :> a => w)", None),
    // Function wrong way.
    ("type a = [#a]\ntype w = [#a | #b]\ntype t = {s: a => w}\nlet f = r => (r.s :> w => a)", Some((ErrorKind::NotSubtype, "4:15-27"))),
    // Parameter.
    ("let f = x => (x :> int)", None),
    // Same.
    ("let f = (1 :> int)", None),
    // Clash of bases.
    ("let f = (1 :> string)", Some((ErrorKind::NotSubtype, "1:10-20"))),
    // Result unified.
    ("type w = [#a | #b]\ntype t = {s: w}\nlet f = {s: (#a :> w)}", None),
    // Result clash.
    ("type w = [#a | #b]\ntype t = {s: int}\nlet f = {s: (#a :> w)}", Some((ErrorKind::ExprTypeClash, "3:14-20"))),
    // Tuple lengths.
    ("let f = ((1, 2) :> (int, int, int))", Some((ErrorKind::NotSubtype, "1:10-34"))),
    // Tuple.
    ("type w = [#a | #b]\nlet f = ((#a, #b) :> (w, w))", None),
    // Tuple outer variable.
    ("type w = [#a | #b]\nlet f = x => (((x, #b) :> (w, w)), x)", None),
    // Private.
    ("type p = private int\ntype t = {p: p}\nlet f = r => (r.p :> int)", None),
    // Into private.
    ("type p = private int\nlet f = (1 :> p)", Some((ErrorKind::NotSubtype, "2:10-15"))),
    // Nonexpansive polymorphic.
    ("let f = (_ => None :> int => option<int>)", None),
    // Polymorphic target abbreviation.
    ("type w = [#a | #b]\nlet f = _ => (#a :> w)\nlet g = (f(1), f(\"\"))", None),
    // Recursive objects.
    ("type rec a = {\"x\": int, \"next\": option<a>}\ntype rec b = {\"next\": option<b>}\ntype t = {a: a}\nlet f = r => (r.a :> b)", None),
    // Recursive objects back.
    ("type rec a = {\"x\": int, \"next\": option<a>}\ntype rec b = {\"next\": option<b>}\ntype t = {b: b}\nlet f = r => (r.b :> a)", Some((ErrorKind::NotSubtype, "4:15-22"))),
    // Settable to read.
    ("type a = {@set \"k\": [#a]}\ntype t = {a: a}\nlet f = r => (r.a :> {\"k\": [#a | #b]})", None),
    // Read to settable.
    ("type a = {\"k\": [#a]}\ntype t = {a: a}\ntype b = {@set \"k\": [#a]}\nlet f = r => (r.a :> b)", Some((ErrorKind::NotSubtype, "4:15-22"))),
];

/// OCaml's verdict, error and place, and today's types, with and without a
/// variable for each type nothing is known of.
#[test]
fn expressions_have_ocamls_verdict_and_todays_types() {
    let mut worker = NewSide::new();
    for &(text, error) in EXPRESSIONS {
        let today = old_values(text);
        for ways in WAYS {
            worker.worker.w.error = None;
            let new = new_values(&mut worker, text, ways);
            assert_eq!(new, today, "{text}");
            let (arena, _) = parsed(text);
            let found = worker.worker.w.error.take();
            let found = found.map(|error| (error.kind, place(&arena, error.loc)));
            let expected = error.map(|(kind, place)| (kind, place.to_string()));
            assert_eq!(found, expected, "{text}");
            assert_eq!(matches!(new, Verdict::Accepted(_)), error.is_none(), "{text}");
        }
    }
}

/// Uses of the last tag and field of a type of n, n times, cost n * n: the
/// search of a row, as OCaml's list (CHECKER_REWRITE.md, "Finding a tag"). The
/// constant is what this holds.
#[test]
fn a_search_is_one_step_a_part() {
    let steps_at = |n: usize, make: &dyn Fn(usize) -> String| {
        let text = make(n);
        let mut worker = NewSide::new();
        steps::scope(|| {
            let verdict = new_values(&mut worker, &text, Ways::default());
            assert!(matches!(verdict, Verdict::Accepted(_)), "{verdict:?}");
        })
    };
    let list = |n: usize, item: &dyn Fn(usize) -> String, by: &str| {
        (0..n).map(item).collect::<Vec<_>>().join(by)
    };
    let tags = |n: usize| {
        let tags = list(n, &|at| format!("#t{at}"), " | ");
        let uses = list(n, &|at| format!("let v{at} = {{s: #t{}}}", n - 1), "\n");
        format!("type s = [{tags}]\ntype t = {{s: s}}\n{uses}")
    };
    let fields = |n: usize| {
        let fields = list(n, &|at| format!("\"f{at}\": int"), ", ");
        let uses = list(n, &|_| format!("r.o[\"f{}\"]", n - 1), ", ");
        format!("type o = {{{fields}}}\ntype t = {{o: o}}\nlet f = r => [{uses}]")
    };
    for (shape, make) in [("tags", &tags as &dyn Fn(usize) -> String), ("fields", &fields)] {
        let (small, large) = (steps_at(100, make), steps_at(1_000, make));
        println!("{shape}: {small} steps at 100, {large} at 1,000");
        assert!(large <= 2 * 1_000 * 1_000 + 300 * 1_000, "{shape}: {large}");
    }
}

/// The loops of the walk over literals and nesting.
#[test]
fn expressions_are_linear() {
    let list = |n: usize, item: &dyn Fn(usize) -> String, by: &str| {
        (0..n).map(item).collect::<Vec<_>>().join(by)
    };
    let one = |_: usize| "\"a\": 1".to_string();
    walk_linear("a literal", |n| format!("let a = {{{}}}", list(n, &|at| format!("\"f{at}\": 1"), ", ")), 60);
    walk_linear("one name again", |n| format!("let a = {{{}}}", list(n, &one, ", ")), 60);
    walk_linear("literals inside", |n| format!("let a = {}1{}", "{\"a\": ".repeat(n), "}".repeat(n)), 60);
    walk_linear("tags inside", |n| format!("let a = {}1{}", "#a(".repeat(n), ")".repeat(n)), 60);
    walk_linear("arguments", |n| format!("let a = #a({})", list(n, &|_| "1".into(), ", ")), 60);
    walk_linear("reads inside", |n| format!("let f = o => o{}", "[\"a\"]".repeat(n)), 60);
    walk_linear(
        "one read again",
        |n| format!("let f = o => [{}]", list(n, &|_| "o[\"a\"]".into(), ", ")),
        60,
    );
}

/// Pairs OCaml answers from the declarations of the types, and a target with
/// a type variable: no answer yet, and never a clash.
#[test]
fn a_coercion_that_is_not_built_declines() {
    let mut worker = NewSide::new();
    for text in [
        // Int to float.
        "let f = (1 :> float)",
        // Records.
        "type a = {x: int, y: int}\ntype b = {x: int}\ntype t = {a: a}\nlet f = r => (r.a :> b)",
        // Variants.
        "type a = A\ntype b = A | B\nlet f = (A :> b)",
        // A tag and a string.
        "let f = (#a :> string)",
        // Below an invariant argument.
        "type a = A\ntype b = A | B\ntype t = {s: array<a>}\nlet f = r => (r.s :> array<b>)",
        // A type variable in the target.
        "let f = x => (x :> array<'a>)",
    ] {
        let new = new_values(&mut worker, text, Ways::default());
        assert_eq!(new, Verdict::Declined(Declined::Coercion), "{text}");
    }
    // The target is found before the source.
    let text = "let f = (nowhere :> nothing)";
    assert_eq!(new_values(&mut worker, text, Ways::default()), Verdict::Rejected);
    assert!(worker.worker.w.error.is_none());
}

/// The walks of a coercion over its two types.
#[test]
fn coercions_are_linear() {
    let list = |n: usize, item: &dyn Fn(usize) -> String| (0..n).map(item).collect::<Vec<_>>().join(", ");
    walk_linear(
        "a coercion of n fields",
        |n| {
            let fields = list(n, &|at| format!("\"f{at}\": int"));
            let values = list(n + 1, &|at| format!("\"f{at}\": 1"));
            format!("type o = {{{fields}}}\nlet a = ({{{values}}} :> o)")
        },
        200,
    );
    walk_linear(
        "a coercion n deep",
        |n| {
            let (target, value) = ("{\"a\": ".repeat(n), "{\"b\": 1, \"a\": ".repeat(n));
            let ends = "}".repeat(n);
            format!("type o = {target}int{ends}\nlet a = ({value}1{ends} :> o)")
        },
        200,
    );
}
