//! Tests of slice R6b (CHECKER_REWRITE.md, "R6b as designed"): annotations of
//! polymorphic variants and objects as the types of declarations. The verdicts
//! are those of an OCaml built from `compiler/`; the types are today's
//! checker's, whose text has the order of the tags and fields, what is settable
//! and closed, the row's name and which nodes are shared.

use super::decl_oracle::*;
use super::r5a3_tests::linear;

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
