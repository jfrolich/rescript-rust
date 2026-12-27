//! Tests of slice R6b (CHECKER_REWRITE.md, "R6b as designed"): annotations of
//! polymorphic variants and objects as the types of declarations, and tags and
//! objects as expressions. The verdicts
//! are those of an OCaml built from `compiler/`; the types are today's
//! checker's, whose text has the order of the tags and fields, what is settable
//! and closed, the row's name and which nodes are shared.

use super::Declined;
use super::decl_oracle::*;
use super::member_oracle::shrink;
use super::member_tests::{Answer, Both, place};
use super::r5a3_tests::linear;
use super::r6b_oracle::generate;
use super::scope::WarningKind;
use super::steps;
use super::walk::ErrorKind;
use super::walk_oracle::{WAYS, Ways, new_values, old_values, old_values_in};
use super::walk_tests::linear as walk_linear;

/// Whether OCaml accepts each.
const PROGRAMS: &[(&str, bool)] = &[
    // Bounded static.
    ("type t = private [< #a > #a]", false),
    // Parameter variance none.
    ("type t<'a> = private [> #a('a)]\ntype u<+'a> = array<t<'a>>", false),
    // Covariant use of unannotated.
    ("type t<'a> = private [> #a('a)]\ntype u<+'a> = {x: t<'a>}", false),
    // Plus but contra.
    ("type t<+'a> = private [> #a('a => int)]", false),
    // Free variable.
    ("type t = private [> #a('b)]", false),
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

/// An object or a variant below a parameter, with OCaml's answers (decisions
/// 152 and 272).
#[rustfmt::skip]
const BELOW_A_PARAMETER: &[(&str, bool)] = &[
    ("type t<'a> = [> #a] as 'a", true),
    ("type t<'a> = 'a constraint 'a = [#b]", true),
    ("type xx<'a, 'b> = {..\"case\": int => 'a} as 'b", true),
    ("type u<'a> = D('a) constraint 'a = [> #a]\ntype v = C(u<[#a | #b]>)", true),
    ("type u<'a> = D('a) constraint 'a = [> #a]\ntype v = C(u<[#b]>)", false),
    ("type u<'a> = D('a) constraint 'a = [> #a]\ntype v = C(u<int>)", false),
    ("type u<'a> = D('a) constraint 'a = [< #a | #b]\ntype v = C(u<[#a]>)", true),
    ("type u<'a> = D('a) constraint 'a = [< #a | #b]\ntype v = C(u<[#a | #c]>)", false),
    ("type u<'a> = D('a) constraint 'a = {\"x\": int}\ntype v = C(u<{\"x\": int}>)", true),
    ("type u<'a> = D('a) constraint 'a = {\"x\": int}\ntype v = C(u<{\"x\": string}>)", false),
    ("type u<'a> = D('a) constraint 'a = {\"x\": int}\ntype v = C(u<{\"x\": int, \"y\": int}>)", false),
    ("type u<'a> = D('a) constraint 'a = {..\"x\": int}\ntype v = C(u<{\"x\": int, \"y\": int}>)", true),
    ("type u<'a> = D('a) constraint 'a = {..\"x\": int}\ntype v = C(u<{\"y\": int}>)", false),
    ("type rec t<'a> = C('a, t<'a>) constraint 'a = {\"x\": int}", true),
    ("type rec t<'a> = C('a, t<{\"x\": int}>) constraint 'a = {\"x\": int}", true),
    ("type rec t<'a> = C('a, t<{\"x\": string}>) constraint 'a = {\"x\": int}", false),
    ("type rec t<'a> = C('a, t<'a>) constraint 'a = [> #a]", true),
    ("type rec t<'a> = C('a, t<[#a]>) constraint 'a = [> #a]", true),
    ("type rec t<'a, 'b> = C('a, t<{\"x\": 'b}, 'b>) constraint 'a = {\"x\": 'b}", true),
    ("type rec t<'a, 'b> = C('a, t<{\"x\": int}, 'b>) constraint 'a = {\"x\": 'b}", false),
    ("type rec t<'a, 'b> = C('a, t<{\"x\": int}, int>) constraint 'a = {\"x\": 'b}", true),
    ("type rec t<'a> = {\"x\": t<'a>} constraint 'a = {\"y\": int}", true),
    ("type rec t<'a> = {\"x\": t<'a>, \"z\": 'a}", true),
    ("type rec t<'a> = {\"x\": t<array<'a>>}", false),
    ("type rec t<'a> = [#A(t<'a>) | #B('a)]", true),
    ("type rec t<'a> = [#A(t<array<'a>>)]", false),
    ("type rec t<'a> = {\"x\": t<{\"y\": 'b}>} constraint 'a = {\"y\": 'b}", true),
    ("type rec t<'a> = {\"x\": t<{\"y\": int}>} constraint 'a = {\"y\": 'b}", false),
    ("type rec t<'a> = [#A(t<[#B('b)]>)] constraint 'a = [#B('b)]", true),
    ("type rec t<'a> = [#A(t<[#B(int)]>)] constraint 'a = [#B('b)]", false),
    ("type t<'a> = C('b) constraint 'a = {\"x\": 'b}", true),
    ("type t<'a> = C('b => int) constraint 'a = {\"x\": 'b}", true),
    ("type t<+'a> = C('b) constraint 'a = {\"x\": 'b}", true),
    ("type t<-'a> = C('b => int) constraint 'a = {\"x\": 'b}", true),
    ("type t<+'a> = C('b => int) constraint 'a = {\"x\": 'b}", false),
    ("type t<-'a> = C('b) constraint 'a = {\"x\": 'b}", false),
    ("type t<+'a> = C('b) constraint 'a = {@set \"x\": 'b}", true),
    ("type t<'a> = C('b) constraint 'a = {@set \"x\": 'b}", true),
    ("type t<+'a> = C('b) constraint 'a = [#A('b)]", true),
    ("type t<+'a> = C('b) constraint 'a = [> #A('b)]", true),
    ("type t<'a> = C('b) constraint 'a = [< #A('b)]", false),
    ("type t<+'a> = C('b) constraint 'a = [< #A('b)]", false),
    ("type t<'a> = C('b) constraint 'a = [< #A('b) | #B]", false),
    ("type t<+'a> = C('b => int) constraint 'a = [#A('b)]", false),
    ("type t<-'a> = C('b => int) constraint 'a = [< #A('b)]", false),
    ("type t<'a> = C('a, 'b) constraint 'a = {\"x\": 'b => int}", true),
    ("type t<'a> = C('b, 'c) constraint 'a = {\"x\": 'b, \"y\": 'c}", true),
    ("type t<'a> = C('b, 'c) constraint 'a = {\"x\": 'b}", false),
    ("type t<'a> = C('b, 'c) constraint 'a = [#A('b) | #B('c)]", true),
    ("type t<'a> = C('b) constraint 'a = {..\"x\": 'b}", true),
    ("type p<'a> = int\ntype t<'a> = C('b) constraint 'a = p<{\"x\": 'b}>", false),
    ("type t<'a> = C({\"x\": 'b}) constraint 'a = {\"x\": 'b}", true),
    ("type t<'a> = C({\"x\": 'b, \"y\": int}) constraint 'a = {\"x\": 'b}", true),
    ("type t<'a> = C([#A('b)]) constraint 'a = [#A('b)]", true),
    ("type t<'a> = C([#A('b) | #B]) constraint 'a = [#A('b)]", true),
    ("type t<'a> = C(array<'b>) constraint 'a = {\"x\": array<'b>}", true),
    ("type t<'a> = {\"f\": 'a, \"g\": 'b} constraint 'a = (int, 'b)", true),
    ("type t<'a, 'b> = C('b) constraint 'a = {\"x\": 'b}", true),
    ("type o<'a> = {\"x\": 'a}\ntype u<'a> = D('a) constraint 'a = o<int>\ntype v = C(u<{\"x\": int}>)", true),
    ("type o<'a> = {\"x\": 'a}\ntype rec t<'a> = C(t<{\"x\": 'b}>) constraint 'a = o<'b>", true),
    ("type rec t<'a> = C(t<{\"y\": int, \"x\": 'b}>) constraint 'a = {\"x\": 'b, \"y\": int}", true),
    ("type rec t<'a> = C(t<[#B | #A('b)]>) constraint 'a = [#A('b) | #B]", true),
    ("type rec t<'a> = C(t<{\"x\": {\"z\": 'b}}>) constraint 'a = {\"x\": {\"z\": 'b}}", true),
    ("type rec t<'a> = C(t<{\"x\": {\"z\": int}}>) constraint 'a = {\"x\": {\"z\": 'b}}", true),
    ("type rec t<'a> = C(s<{\"x\": 'b}>) constraint 'a = {\"x\": 'b} and s<'c> = D(t<{\"x\": 'd}>) constraint 'c = {\"x\": 'd}", true),
    ("type rec t<'a> = C(s<{\"x\": 'b}>) constraint 'a = {\"x\": 'b} and s<'c> = D(t<{\"x\": int}>) constraint 'c = {\"x\": 'd}", true),
    ("type rec t<'a> = s<'a> constraint 'a = {\"x\": int} and s<'b> = D('b)", true),
    ("type rec t<'a> = C(s<'a>) and s<'b> = D('b) constraint 'b = {\"x\": int}", false),
    ("type rec t<'a> = C(s<'a>) and s<'b> = D('b) constraint 'b = [> #a]", false),
    ("type rec t<'a> = C(s<'a>) constraint 'a = [> #a | #b] and s<'b> = D('b) constraint 'b = [> #a]", true),
    ("type rec t<'a> = C(s<'a>) constraint 'a = [> #a] and s<'b> = D('b) constraint 'b = [> #a | #b]", false),
    ("type t<'a> = {x: 'b} constraint 'a = {\"x\": 'b, \"y\": 'b}", true),
    ("type rec o<'a> = {\"next\": o<'a>, \"v\": 'b} constraint 'a = [#K('b)]", true),
    ("type t<'a> = C('b) constraint 'a = [< #A('b, int)]", false),
    ("type t<'a> = C('b) constraint 'a = [< #A('b)&(int)]", false),
    ("type t<'a> = C('b) constraint 'a = [< #A('b) > #A]", true),
    ("type t<'a> = {..\"x\": int} as 'a", true),
    ("type t<'a> = [< #a | #b(int) > #a] as 'a", true),
    ("type t<+'a, 'b> = ([< #a('a) | #b > #b] as 'b)", true),
    ("type s<'a> = [> #a] as 'a\ntype t<'a> = [s<'a> | #b]", false),
    ("type t<'a> = array<'b> constraint 'a = {\"x\": 'b}\ntype u = t<{\"x\": int}>", true),
    ("type t<'a> = ('b, 'c) constraint 'a = {\"x\": 'b, \"a\": 'c}\ntype u = t<{\"a\": int, \"x\": string}>", true),
    ("type t<'a> = array<'b> constraint 'a = {\"x\": 'b}\ntype u = t<{\"y\": int}>", false),
    ("type t<'a> = array<'b> constraint 'a = {..\"x\": 'b}\ntype u = t<{\"a\": string, \"x\": int, \"z\": int}>\ntype w<'c> = D('c) constraint 'c = u", true),
    ("type t<'a> = {\"r\": 'a, \"x\": 'b} constraint 'a = {..\"x\": 'b}\ntype rec u = U(t<{\"x\": u, \"y\": u}>)", true),
    ("type p<'a>\ntype t<'a> = C(p<{\"y\": 'b, \"x\": 'b}>) constraint 'a = p<{\"x\": 'b, \"y\": 'b}>", true),
    ("type p<'a>\ntype t<'a> = C(p<{\"y\": 'b, \"z\": 'b}>) constraint 'a = p<{\"x\": 'b, \"y\": 'b}>", false),
    ("type p<'a>\ntype t<'a> = C(p<{@set \"x\": 'b}>) constraint 'a = p<{\"x\": 'b}>", false),
    ("type p<'a>\ntype t<'a> = C(p<[#B | #A('b)]>) constraint 'a = p<[#A('b) | #B]>", true),
    ("type p<'a>\ntype t<'a> = C(p<[#A('b)]>) constraint 'a = p<[#A('b) | #B]>", false),
    ("type rec t<'a> = {\"x\": t<{@set \"y\": int}>} constraint 'a = {\"y\": int}", false),
    ("type rec t<'a> = {\"x\": t<{\"y\": int, \"z\": int}>} constraint 'a = {..\"y\": int}", false),
    ("type rec t<'a> = {\"x\": t<'a>} constraint 'a = {..\"y\": int}", true),
    ("type rec t<'a> = {\"x\": t<'a>} constraint 'a = [> #A]", true),
    ("type rec t<'a> = {\"x\": t<[#A | #B]>} constraint 'a = [> #A]", false),
    ("type rec t<'a> = {\"x\": t<[#A]>} constraint 'a = [< #A | #B]", false),
    ("type rec t<'a> = 'b constraint 'a = {\"x\": 'b} and u = t<{\"x\": u}>", false),
    ("type rec t<'a> = 'b constraint 'a = {\"x\": 'b} and u = t<{\"x\": array<u>}>", false),
    ("type rec t<'a> = {\"k\": 'b} constraint 'a = {\"x\": 'b} and u = t<{\"x\": u}>", true),
    ("type rec t<'a> = 'b constraint 'a = [#A('b)] and u = t<[#A(u)]>", false),
    ("type rec t<'a> = 'b constraint 'a = [#A('b)] and u = t<[#B(u)]>", false),
    ("type rec t<'a> = 'b constraint 'a = {..\"x\": 'b} and u = t<{\"x\": int, \"y\": u}>", true),
    ("type rec t<'a> = 'a constraint 'a = {..\"x\": int} and u = t<{\"x\": int, \"y\": u}>", true),
    ("type t<'a> = 'b constraint 'a = {\"x\": {..\"z\": 'b}}\ntype u = t<{\"x\": {\"y\": int, \"z\": string}}>\ntype v<'c> = E('c) constraint 'c = array<u>", true),
];

/// The item lines of what today's checker says.
fn items_of(verdict: Verdict) -> Verdict {
    match verdict {
        Verdict::Accepted(text) => Verdict::Accepted(stage_text(&text, Stage::Properties)),
        verdict => verdict,
    }
}

#[test]
fn declarations_have_ocamls_verdict_and_todays_types() {
    let mut worker = NewSide::new();
    for &(text, accepted) in PROGRAMS {
        let new = worker.judge(text);
        assert_eq!(new, NewSide::new().judge(text), "{text}");
        assert_eq!(matches!(new, Verdict::Accepted(_)), accepted, "{text}: {new:?}");
        assert!(!matches!(new, Verdict::Declined(_)), "{text}: {new:?}");
        assert_eq!(items_of(old_judge(text)), new, "{text}");
    }
}

#[test]
fn a_row_below_a_parameter_has_ocamls_verdict_and_todays_types() {
    let mut worker = NewSide::new();
    let mut wrong = Vec::new();
    for &(text, accepted) in BELOW_A_PARAMETER {
        let (new, old) = (worker.judge(text), items_of(old_judge(text)));
        let verdict = matches!(new, Verdict::Accepted(_)) == accepted && new == old;
        if !verdict || matches!(new, Verdict::Declined(_)) {
            wrong.push(format!("{text}\nOCaml accepts: {accepted}\nnew: {new:?}\nold: {old:?}\n"));
        }
    }
    assert!(wrong.is_empty(), "{}\n{} wrong", wrong.join("\n"), wrong.len());
}

/// A group of up to three types whose parameters have rows below them, each
/// used in the others.
fn constrained_rows(seed: u64) -> String {
    struct Source(u64);
    impl Source {
        fn below(&mut self, n: u64) -> u64 {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (self.0 >> 33) % n
        }
        fn row(&mut self, own: &str, depth: u32, open: bool) -> String {
            let count = 1 + self.below(3);
            let first = self.below(4);
            let object = self.below(2) == 0;
            let parts: Vec<String> = (0..count)
                .map(|at| {
                    let name = (first + at * 3) % 4;
                    let ty = self.ty(own, depth, open);
                    match object {
                        true if self.below(6) == 0 => format!("@set \"f{name}\": {ty}"),
                        true => format!("\"f{name}\": {ty}"),
                        false if self.below(4) == 0 => format!("#T{name}"),
                        false => format!("#T{name}({ty})"),
                    }
                })
                .collect();
            let open = open && self.below(2) == 0;
            match (object, open) {
                (true, true) => format!("{{..{}}}", parts.join(", ")),
                (true, false) => format!("{{{}}}", parts.join(", ")),
                (false, true) if self.below(2) == 0 => format!("[< {}]", parts.join(" | ")),
                (false, true) => format!("[> {}]", parts.join(" | ")),
                (false, false) => format!("[{}]", parts.join(" | ")),
            }
        }
        fn ty(&mut self, own: &str, depth: u32, open: bool) -> String {
            match self.below(if depth == 0 { 3 } else { 5 }) {
                0 => "int".into(),
                1 | 2 => format!("'{}{own}", ["x", "y"][self.below(2) as usize]),
                3 => format!("array<{}>", self.ty(own, depth - 1, open)),
                _ => self.row(own, depth - 1, open),
            }
        }
    }
    let mut source = Source(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let count = 1 + source.below(3);
    let types: Vec<String> = (0..count)
        .map(|at| {
            let own = at.to_string();
            let shape = source.row(&own, 1, true);
            let used = source.below(count);
            let argument = match source.below(3) {
                0 => format!("'p{own}"),
                1 => shape.clone(),
                _ => source.row(&own, 1, false),
            };
            let body = match source.below(4) {
                0 => format!("K{at}(t{used}<{argument}>)"),
                1 => format!("{{\"n\": t{used}<{argument}>, \"v\": 'x{own}}}"),
                2 => format!("K{at}('x{own}, 'p{own})"),
                _ => source.ty(&own, 1, false),
            };
            format!("t{at}<'p{own}> = {body} constraint 'p{own} = {shape}")
        })
        .collect();
    format!("type rec {}", types.join(" and "))
}

/// Today's checker gives each generated group the same types, or refuses it
/// too.
#[test]
fn generated_rows_below_parameters_agree() {
    let (mut accepted, mut refused, mut declined) = (0, 0, 0);
    let mut wrong = Vec::new();
    let mut worker = NewSide::new();
    let from: u64 = std::env::var("TC_FROM").map_or(0, |seed| seed.parse().unwrap());
    for seed in from..from + 5000 {
        let text = constrained_rows(seed);
        let (new, old) = (worker.judge(&text), items_of(old_judge(&text)));
        match &new {
            Verdict::Declined(_) => declined += 1,
            _ if new != old => wrong.push(format!("{seed}: {text}\nnew: {new:?}\nold: {old:?}\n")),
            Verdict::Accepted(_) => accepted += 1,
            _ => refused += 1,
        }
    }
    println!("rows: {accepted} accepted, {refused} refused, {declined} declined, {} wrong", wrong.len());
    assert!(wrong.is_empty(), "{}\n{} wrong", wrong[..wrong.len().min(12)].join("\n"), wrong.len());
    assert!(accepted > 500 && refused > 500);
}

/// Around the sizes at which OCaml's hash table grows. Both sides are printed by
/// name; `walk::rowtype` tests the order.
#[test]
fn many_tags_and_fields_are_all_there() {
    for count in [2, 31, 64, 65, 128, 129, 300] {
        let tags: Vec<String> = (0..count).map(|at| format!("#t{at}")).collect();
        let fields: Vec<String> = (0..count).map(|at| format!("\"f{at}\": int")).collect();
        let text = format!("type t = [{}]\ntype o = {{{}}}", tags.join(" | "), fields.join(", "));
        assert_eq!(NewSide::new().judge(&text), items_of(old_judge(&text)), "{count}");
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
        assert_eq!(worker.judge(text), items_of(old_judge_in(&library.registry, text)), "{text}");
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
        assert_eq!(new, items_of(old_judge(text)), "{text}");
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
    // Coercion of an outer variable.
    ("let f = (y: 'a, x: [#a(int)]) => (x :> [#a('a) | #b])", None),
    // Coercion of an outer variable, old source.
    ("let f = (y: 'a, x: [#a(int)]) => {let g = z => {let _ = y; (x :> [#a('a) | #b])}; g(1)}", None),
    // Coercion of an outer variable, clash.
    ("let f = (y: 'a, x: [#a(int)]) => {let z = (x :> [#a('a) | #b]); let _: string = y; z}", Some((ErrorKind::ExprTypeClash, "1:81"))),
    // Coercion, new source.
    ("let f = (y: 'a) => (#a(1) :> [#a('a) | #b])", None),
    // Coercion, new source, clash.
    ("let f = (y: 'a) => {let z = (#a(1) :> [#a('a) | #b]); let _: string = y; z}", Some((ErrorKind::ExprTypeClash, "1:71"))),
    // Coercion object.
    ("let f = (y: 'a, x: {\"p\": int, \"q\": int}) => (x :> {\"p\": 'a})", None),
];

/// Tags in patterns and the end of a match (decisions 145 to 148), as
/// [`EXPRESSIONS`].
const PATTERNS: &[(&str, Option<(ErrorKind, &str)>)] = &[
    // Closed by its patterns.
    ("let f = x => switch x { | #a => 1 | #b => 2 }", None),
    // A wildcard keeps it open.
    ("let f = x => switch x { | #a => 1 | _ => 2 }", None),
    // Arguments.
    ("let f = x => switch x { | #a(y) => y | #b(1, t) => t | #c((t, 2)) => t }", None),
    // Tag not in closed.
    ("type t = {s: [#a | #b]}\nlet f = r => switch r.s { | #a => 1 | #c => 2 | _ => 3 }", Some((ErrorKind::PatternTypeClash, "2:39-40"))),
    // Argument clash.
    ("type t = {s: [#a(int)]}\nlet f = r => switch r.s { | #a(\"\") => 1 | _ => 2 }", Some((ErrorKind::PatternTypeClash, "2:32-33"))),
    // Arguments clash.
    ("type t = {s: [#a(int)]}\nlet f = r => switch r.s { | #a(1, 2) => 1 | _ => 2 }", Some((ErrorKind::PatternTypeClash, "2:31-36"))),
    // Argument where none.
    ("type t = {s: [#a]}\nlet f = r => switch r.s { | #a(_) => 1 }", Some((ErrorKind::PatternTypeClash, "2:29-33"))),
    // None where an argument.
    ("type t = {s: [#a(int)]}\nlet f = r => switch r.s { | #a => 1 }", Some((ErrorKind::PatternTypeClash, "2:29-30"))),
    // Clash across cases.
    ("let f = x => switch x { | #a(1) => 1 | #a(\"\") => 2 | _ => 3 }", Some((ErrorKind::PatternTypeClash, "1:43-44"))),
    // Constant and not.
    ("let f = x => switch x { | #a => 1 | #a(_) => 2 | _ => 3 }", Some((ErrorKind::PatternTypeClash, "1:37-41"))),
    // As widens.
    ("let f = x => switch x { | #a as y => y | _ => #b }", None),
    // As with argument.
    ("let f = x => switch x { | #a(1 as z) as y => (y, #a(z)) | _ => (#b, #c) }", None),
    // As of or.
    ("let f = x => switch x { | (#a | #b(_)) as y => y | #c => #d }", None),
    // As of the rest.
    ("let f = x => switch x { | #a => #c | y => y }", None),
    // A type.
    ("type t = [#a | #b(int)]\nlet f = x => switch x { | #...t => 1 | #c => 2 }", None),
    // A type under as.
    ("type t = [#a | #b(int)]\nlet f = x => switch x { | #...t as y => y | #c => #d }", None),
    // A type under two as.
    ("type t = [#a | #b(int)]\nlet f = x => switch x { | (#...t as z, 1) as y => (y, z) | _ => ((#a, 1), #a) }", None),
    // Not a variant.
    ("type t = int\nlet f = x => switch x { | #...t => 1 | _ => 2 }", Some((ErrorKind::NotAVariantType, "2:31"))),
    // Below a constructor.
    ("type t = array<[#a]>\nlet f = x => switch x { | #...t => 1 | _ => 2 }", Some((ErrorKind::NotAVariantType, "2:31"))),
    // A type with a parameter.
    ("type t<'a> = [#a('a) | #b]\nlet f = x => switch x { | #...t => 1 | #a(3) => 2 | #c => 3 }", None),
    // A type of one tag.
    ("type t = [#a]\nlet f = x => switch x { | #...t as y => y | #b => #a }", None),
    // A type clash.
    ("type t = [#a(int)]\ntype r = {s: [#a(string) | #b]}\nlet f = r => switch r.s { | #...t => 1 | _ => 2 }", Some((ErrorKind::PatternTypeClash, "3:29-33"))),
    // Spread.
    ("type t = A | B(int) | D(int, int)\ntype u = t\ntype r = {u: u}\nlet f = r => switch r.u { | ...t => 1 }", None),
    // Spread, as.
    ("type t = A | B(int)\ntype u = t\ntype r = {u: u, t: t}\nlet f = r => switch r.u { | ...t as y => y | A => r.t }", None),
    // Spread of no variant.
    ("type t = int\nlet f = x => switch x { | ...t => 1 | _ => 2 }", Some((ErrorKind::NotAVariantType, "2:30"))),
    // Spread with a parameter.
    ("type t<'a> = A | B('a)\nlet f = x => switch x { | ...t => 1 | _ => 2 }", Some((ErrorKind::TypeParamsNotSupported, "2:30"))),
    // Spread of one.
    ("type t = A\nlet f = x => switch x { | ...t as y => y }", None),
    // Parameter.
    ("let f = (#a(x)) => x", None),
    // Parameters.
    ("type c<'a> = {mutable contents: 'a}\nlet f = (#a(x), {contents: #b(y)}) => (x, y)", None),
    // Parameter wildcard.
    ("let f = (#a(x) | #b(x)) => x", None),
    // Let.
    ("let #a(x) = #a(1)", None),
    // Let clash.
    ("type r = {s: [#a(int) | #b]}\nlet f = r => { let #a(x) = r.s; x }", Some((ErrorKind::ExprTypeClash, "2:28-30"))),
    // Let of an inner.
    ("let f = (x, y) => { let (#a(z), #b) = (x, y); z }", None),
    // Tuple of tags.
    ("let f = (x, y) => switch (x, y) { | (#a, #b) => 1 | (#c, _) => 2 | (_, #d) => 3 }", None),
    // Tuple closes both.
    ("let f = p => switch p { | (#a, #b) => 1 | (#a, #c) => 2 | (#d, _) => 3 }", None),
    // Nested.
    ("let f = x => switch x { | #a(#b) => 1 | #a(#c) => 2 | #d => 3 }", None),
    // Nested wildcard.
    ("let f = x => switch x { | #a(#b) => 1 | #a(_) => 2 | #d => 3 }", None),
    // Under a constructor.
    ("let f = x => switch x { | Some(#a) => 1 | Some(#b) => 2 | None => 3 }", None),
    // Under an array.
    ("let f = x => switch x { | [#a] => 1 | [#b, #c] => 2 | _ => 3 }", None),
    // Under a record.
    ("type r<'a> = {t: 'a}\nlet f = x => switch x { | {t: #a} => 1 | {t: #b(_)} => 2 }", None),
    // Matched twice.
    ("let f = (x, g) => { let a = switch x { | #a => 1 | _ => 2 }; let b = switch x { | #b => 1 | _ => 2 }; g(x, a, b) }", None),
    // Upper bound.
    ("let f = x => switch (x :> [< #a | #b | #c]) { | #a => 1 | #b => 2 }", None),
    // Upper bound, rest.
    ("let f = x => switch (x :> [< #a | #b | #c]) { | #a => #b | y => y }", None),
    // Upper bound, all named.
    ("let f = x => switch (x :> [< #a | #b]) { | #a => x | #b => x }", None),
    // Absent later.
    ("type r = {s: [#a]}\nlet f = x => { let a = switch x { | #a => 1 | #b => 2 }; ({s: x}, a) }", Some((ErrorKind::PatternTypeClash, "2:47-48"))),
    // Absent later, open.
    ("type r = {s: [#a]}\nlet f = x => { let a = switch x { | #a => 1 | #b => 2 | _ => 3 }; ({s: x}, a) }", Some((ErrorKind::ExprTypeClash, "2:72"))),
    // Absent later, argument.
    ("type r = {s: [#a]}\nlet f = x => { let a = switch x { | #a => 1 | #c | #b(_) => 2 }; ({s: x}, a) }", Some((ErrorKind::PatternTypeClash, "2:47-48"))),
    // Absent later, a type.
    ("type r = {s: [#a]}\ntype t = [#b | #c]\nlet f = x => { let a = switch x { | #a => 1 | #...t => 2 }; ({s: x}, a) }", Some((ErrorKind::PatternTypeClash, "3:47-51"))),
    // Absent later, two matches.
    ("type r = {s: [#a]}\nlet f = x => { let a = switch x { | #a => 1 | #b => 2 }; let b = switch x { | #a => 1 | #c => 2 | #b => 3 }; ({s: x}, a, b) }", Some((ErrorKind::PatternTypeClash, "2:47-48"))),
    // Absent later, a parameter.
    ("type r = {s: [#a] => int}\nlet f = {s: (#a | #b) => 1}", Some((ErrorKind::PatternTypeClash, "2:19-20"))),
    // Absent later, inner match first.
    ("type r = {s: [#a]}\nlet f = (x, y) => { let a = switch x { | #a => switch y { | #a => 1 | #c => 2 } | #b => 2 }; ({s: x}, {s: y}, a) }", Some((ErrorKind::PatternTypeClash, "2:71-72"))),
    // Absent bounded.
    ("type r = {s: [#a]}\nlet f = x => { let a = switch (x :> [< #a | #b]) { | #a => 1 | #b => 2 }; ({s: x}, a) }", Some((ErrorKind::PatternTypeClash, "2:64-65"))),
    // Two types.
    ("let f = x => switch (x :> [< #a(int) & (int)]) { | #a(y) => y }", None),
    // Two types clash.
    ("let f = x => switch (x :> [< #a(int) & (string)]) { | #a(y) => y }", None),
    // Two types, wildcard.
    ("let f = x => switch (x :> [< #a(int) & (string) | #b]) { | #a(_) => 1 | #b => 2 }", None),
    // Open two types.
    ("let f = x => switch (x :> [> #a] ) { | #a => 1 | #b => 2 | _ => 3 }", None),
    // No value named.
    ("let f = _ => switch [] { | [#a] => 1 | [#b] => 2 | _ => 3 }", None),
    // A tag matched.
    ("let f = _ => switch #a { | #a => 1 | #b => 2 }", None),
    // A value matched.
    ("let x = #a\nlet f = _ => switch x { | #a => 1 | #b => 2 }", None),
    // Numbers.
    ("let f = x => switch x { | #1 => 1 | #2 => 2 }", None),
    // A number too large.
    ("let f = x => switch x { | #99999999999 => 1 | _ => 2 }", Some((ErrorKind::PolyvarLiteralOverflow, "1:27-38"))),
    // Guard.
    ("let f = (x, b) => switch x { | #a if b => 1 | #b => 2 | #a => 3 }", None),
    // Variable of or.
    ("let f = x => switch x { | #a(y) | #b(y) => y | #c => 0 }", None),
    // Tags as results.
    ("let f = x => switch x { | #a => #b | #b => #a }", None),
    // A use too many.
    ("let f = x => switch x { | #a => 1 | #b => 2 }\nlet g = f(#a)\nlet h = f(#c)", Some((ErrorKind::ExprTypeClash, "3:11-12"))),
    // A use of an open one.
    ("let f = x => switch x { | #a => 1 | _ => 2 }\nlet g = f(#z(1))", None),
    // An abbreviation.
    ("type t = [#a | #b]\ntype u = t\ntype r = {u: u}\nlet f = r => switch r.u { | #a => 1 | #b => 2 }", None),
    // A function in a tag.
    ("let f = x => switch x { | #a(g) => g(1) | #b => 2 }", None),
    // Objects in tags.
    ("let f = x => switch x { | #a(o) => o[\"x\"] | #b => 2 }", None),
    // A tag of a record.
    ("type p = {x: int}\nlet f = x => switch x { | #a({x: 1}) => 1 | #a({x: _}) => 2 | #b => 3 }", None),
    // A match closes a weak row, which is then static.
    ("type c<'a> = {mutable contents: 'a}\nlet q = {contents: #b}\nlet v = switch q.contents { | #b => 1 }", None),
    // Its tag written again ends the row, as any use of it would.
    ("type c<'a> = {mutable contents: 'a}\nlet q = {contents: #b}\nlet v = switch q.contents { | #b => 1 }\nlet s = () => q.contents = #b", None),
    ("type c<'a> = {mutable contents: 'a}\nlet q = {contents: #b}\nlet v = switch q.contents { | #b => 1 }\nlet w = [q.contents, #b]", None),
    // With an argument.
    ("type c<'a> = {mutable contents: 'a}\nlet q = {contents: #b(1)}\nlet v = switch q.contents { | #b(x) => x }", None),
    // An array.
    ("let q = [#b]\nlet v = switch q { | [#b] => 1 | [] => 2 }", None),
    // Beside a weak variable that an abbreviation drops, which is asked again.
    ("type c<'a> = {mutable contents: 'a}\ntype e<'a> = int\nexternal e: c<'a> => e<'a> = \"%identity\"\nlet p = (e({contents: None}), {contents: #a})\nlet v = switch p { | (_, x) => switch x.contents { | #a => 1 } }", None),
    // The same, left open.
    ("type c<'a> = {mutable contents: 'a}\ntype e<'a> = int\nexternal e: c<'a> => e<'a> = \"%identity\"\nlet p = (e({contents: None}), {contents: #a})\nlet v = switch p { | (_, x) => switch x.contents { | #a => 1 | _ => 2 } }", Some((ErrorKind::NonGeneralizable, "4:5"))),
    // A tag that may be absent leaves it weak.
    ("type c<'a> = {mutable contents: 'a}\nlet q = {contents: #b}\nlet v = switch q.contents { | #b => 1 | #c => 2 }", Some((ErrorKind::NonGeneralizable, "2:5"))),
    // So does a match that is left open.
    ("type c<'a> = {mutable contents: 'a}\nlet q = {contents: #b}\nlet v = switch q.contents { | #b => 1 | _ => 2 }", Some((ErrorKind::NonGeneralizable, "2:5"))),
];

/// A program for each place where OCaml asks `static_row` that one reaches (the table in
/// CHECKER_REWRITE.md), as [`EXPRESSIONS`]: a row that a match closed has a variable at
/// its end, which counts for nothing.
const STATIC_ROWS: &[(&str, Option<(ErrorKind, &str)>)] = &[
    // The end of a unification, ctype.ml:2629.
    ("type c<'a> = {mutable contents: 'a}\nlet q = {contents: #a}\nlet v = switch q.contents { | #a => 1 }\nlet r = {contents: #a}\nlet w = [q, r]", None),
    // A tag written where the row has it.
    ("type c<'a> = {mutable contents: 'a}\nlet q = {contents: #a}\nlet v = switch q.contents { | #a => 1 }\nlet w = [q.contents, #a]", None),
    // A coercion, ctype.ml:3503.
    ("type c<'a> = {mutable contents: 'a}\nlet q = {contents: #a}\nlet v = switch q.contents { | #a => 1 }\nlet w = (q.contents :> [#a | #b])", None),
    // A copy of the type matched, subst.ml:192.
    ("type c<'a> = {mutable contents: 'a}\nlet q = {contents: #a}\nlet v = switch q.contents { | #a => 1 }\nlet f = x => switch (q.contents, x) { | (#a, #b) => 1 | (#a, #c) => 2 }\nlet g = (x: [< #b | #c]) => switch (q, x) { | (y, #b) => y.contents | (y, #c) => y.contents }", None),
    // A tag that is absent later, typecore.ml:2398.
    ("type c<'a> = {mutable contents: 'a}\nlet q = {contents: #a}\nlet v = switch q.contents { | #a => 1 | #b => 2 }\nlet w = (q.contents: [#a])", Some((ErrorKind::PatternTypeClash, "3:41-42"))),
    // The parameters of an abbreviation, ctype.ml:2433.
    ("type c<'a> = {mutable contents: 'a}\nlet q = {contents: #a}\nlet v = switch q.contents { | #a => 1 }\ntype t<'a> = [#x('a)]\nlet f = (x: t<'z>, y: 'z) => y\nlet w = f(#x(q.contents), q.contents)", None),
    // The name of a declared row, datarepr.ml:305.
    ("type c<'a> = {mutable contents: 'a}\nlet q = {contents: #a}\nlet v = switch q.contents { | #a => 1 }\ntype t = [#a]\nlet f = (x: t) => switch x { | #...t as y => (x, y) }\nlet w = f(q.contents)", None),
    // In a field that is polymorphic.
    ("type c<'a> = {mutable contents: 'a}\nlet q = {contents: #a}\nlet v = switch q.contents { | #a => 1 }\ntype p<'r> = {f: 'a. 'a => 'r}\nlet w = {f: _ => q.contents}", None),
    // Inside a row.
    ("type c<'a> = {mutable contents: 'a}\nlet q = {contents: #a({contents: #b})}\nlet v = switch q.contents { | #a(x) => switch x.contents { | #b => 1 } }", None),
    // Inside a row, still open.
    ("type c<'a> = {mutable contents: 'a}\nlet q = {contents: #a({contents: #b})}\nlet v = switch q.contents { | #a(_) => 1 }", Some((ErrorKind::NonGeneralizable, "2:5"))),
];

/// Three and more uses of one value (decision 151), and the names of row
/// variables, which a copy keeps, as [`EXPRESSIONS`].
const USES: &[(&str, Option<(ErrorKind, &str)>)] = &[
    // Uses, settled in a later use.
    ("let get = o => o[\"x\"]\nlet a = o => { let _ = {o[\"x\"] = 1}; get(o) }\nlet b = (o: {\"x\": int}) => get(o)\nlet c = (o: {\"x\": int}) => get(o)", None),
    // Uses, a write after three uses.
    ("let get = (o: {..\"x\": int}) => o[\"x\"]\nlet b = (o: {\"x\": int}) => get(o)\nlet c = (o: {@set \"x\": int}) => get(o)\nlet d = (o: {@set \"x\": int}) => { let _ = {o[\"x\"] = 1}; get(o) }", None),
    // Uses, one use closes the tag, the next does not.
    ("let f = x => switch x { | #a(y) => y | #b => 1 }\nlet a = f(#a(1))\nlet b = f(#b)\nlet c = (x: [#b]) => f(x)\nlet d = (x: [#a(int)]) => f(x)\nlet e = (x: [#a(int) | #b]) => f(x)", None),
    // Uses, a payload settled by a use.
    ("let f = x => switch x { | #a(y) => Some(y) | _ => None }\nlet a = f(#a(1))\nlet b = f(#a(\"s\"))\nlet c = f(#a('c'))\nlet d = f(#b)", None),
    // Uses, a tag dropped by a use.
    ("let f = x => switch x { | #a => 1 | #b => 2 }\nlet a = (x: [#a]) => f(x)\nlet b = (x: [#b]) => f(x)\nlet c = (x: [#a]) => f(x)\nlet d = (x: [#a | #b]) => f(x)", None),
    // Uses, still a tag it does not have.
    ("let f = x => switch x { | #a => 1 | #b => 2 }\nlet a = (x: [#a]) => f(x)\nlet b = (x: [#b]) => f(x)\nlet c = f(#c)", Some((ErrorKind::ExprTypeClash, "4:11-12"))),
    // Names: named row.
    ("let g = (x: [< #A | #B] as 'r, y: 'r) => (x, y)\nlet h = g", None),
    // Names: the name first.
    ("let g = (y: 'r, x: [< #A | #B] as 'r) => (x, y)\nlet h = g", None),
    // Names: open row.
    ("let g = (x: [> #A] as 'r) => x\nlet h = g\nlet i = g\nlet j = g", None),
    // Names: a name used in two values.
    ("let g = (x: [> #A] as 'r) => x\nlet h = (x: [> #B] as 'r) => x\nlet k = (g, h)", None),
    // Names: instantiated beside a variable.
    ("let g = (x: [> #A] as 'r, y: 'a) => (x, y)\nlet h = (z: 'r) => g(#A, z)", None),
    // Names: through a record.
    ("type t<'a> = {s: 'a}\nlet g = (x: t<[> #A] as 'r>) => x.s\nlet h = x => g(x)", None),
    // Written twice.
    ("let f = (x: [< #a(int) | #a(string) | #b]) => x", None),
    // Written twice, used.
    ("let f = (x: [< #a(int) | #a(string) | #b]) => switch x { | #b => 1 | #a(_) => 2 }", None),
    // Written twice, used int.
    ("let f = (x: [< #a(int) | #a(string) | #b]) => switch x { | #b => 1 | #a(1) => 2 | #a(_) => 3 }", None),
    // Written twice, only b.
    ("let f = (x: [< #a(int) | #a(string) | #b]) => switch x { | #b => 1 }", None),
    // Written twice, applied.
    ("let f = (x: [< #a(int) | #a(string) | #b]) => 1\nlet g = f(#a(1))", Some((ErrorKind::ExprTypeClash, "2:11-15"))),
    // Written twice, applied string.
    ("let f = (x: [< #a(int) | #a(string) | #b]) => 1\nlet g = f(#a(\"s\"))", Some((ErrorKind::ExprTypeClash, "2:11-17"))),
    // Applied once more.
    ("let f = (x: [< #a(int) | #a(string) | #b], g: [< #a(int) | #b] => int) => g(x)", None),
    // Conj equal.
    ("let f = (x: [< #a('a) & ('b) | #b], y: 'a, z: 'b) => {let _: int = y; let _: int = z; x}", None),
    // Conj two vars.
    ("let f = (x: [< #a('a) | #a('b) | #b], y: 'a, z: 'b) => {let _: int = y; let _: int = z; x}", None),
    // Conj differ.
    ("let f = (x: [< #a('a) | #a('b) | #b], y: 'a, z: 'b) => {let _: int = y; let _: string = z; x}", None),
];

/// Fixed types (decision 143) and the values made of them, as [`EXPRESSIONS`].
const FIXED: &[(&str, Option<(ErrorKind, &str)>)] = &[
    // Name used.
    ("type t = private [> #a | #b(int)]\ntype r = {s: t}\nlet f = r => switch r.s { | #a => 1 | _ => 2 }\nlet g = r => r.s", None),
    // Match two.
    ("type t = private [> #a | #b(int)]\ntype r = {s: t}\nlet f = r => switch r.s { | #a => 1 | #z => 3 | _ => 2 }", Some((ErrorKind::PatternTypeClash, "3:39-40"))),
    // Make one.
    ("type t = private [> #a]\ntype r = {s: t}\nlet f = {s: #a}", None),
    // Object.
    ("type t = private {..\"x\": int}\ntype r = {s: t}\nlet f = r => r.s[\"x\"]", None),
    // Object missing.
    ("type t = private {..\"x\": int}\ntype r = {s: t}\nlet f = r => r.s[\"y\"]", Some((ErrorKind::UndefinedMethod, "3:14-16"))),
    // Bounded.
    ("type t = private [< #a | #b > #a]\ntype r = {s: t}\nlet f = r => switch r.s { | #a => 1 | #b => 2 }", None),
    // Upper only.
    ("type t = private [< #a | #b]\ntype r = {s: t}\nlet f = r => switch r.s { | #a => 1 }", None),
    // Parameter.
    ("type t<'a> = private [> #a('a)]\ntype r = {s: t<int>}\nlet f = r => switch r.s { | #a(x) => x | _ => 2 }", None),
    // Parameter variance plus.
    ("type t<+'a> = private [> #a('a)]", None),
    // Covariant use of annotated.
    ("type t<+'a> = private [> #a('a)]\ntype u<+'a> = {x: t<'a>}", None),
    // Recursive.
    ("type rec t = private [> #a(t)]\ntype r = {s: t}\nlet f = r => r.s", None),
    // Recursive group.
    ("type rec t = private [> #a(u)] and u = {\"k\": t}\ntype r = {s: t}\nlet f = r => switch r.s { | #a(u) => u[\"k\"] | _ => r.s }", None),
    // Inherited.
    ("type s = [#a | #b]\ntype t = private [> s | #c]\ntype r = {s: t}\nlet f = r => switch r.s { | #a => 1 | _ => 2 }", None),
    // Two private.
    ("type t = private [> #a]\ntype u = private [> #a]\ntype r = {t: t, u: u}\nlet f = r => {t: r.u, u: r.u}", Some((ErrorKind::ExprTypeClash, "4:18-20"))),
    // Same private.
    ("type t = private [> #a]\ntype r = {t: t, u: t}\nlet f = r => {t: r.u, u: r.t}", None),
    // A coercion from.
    ("type t = private [> #a]\ntype r = {t: t}\nlet f = r => switch (r.t :> [> #a | #b]) { | #a => 1 | _ => 2 }", Some((ErrorKind::NotSubtype, "3:22-39"))),
    // Name of a row type.
    ("type t = private [> #a]\ntype u = t\ntype r = {u: u}\nlet f = r => switch r.u { | #a => 1 | _ => 2 }", None),
    // Object write.
    ("type t = private {..@set \"x\": int}\ntype r = {s: t}\nlet f = r => r.s[\"x\"] = 1", None),
    // Object write read only.
    ("type t = private {..\"x\": int}\ntype r = {s: t}\nlet f = r => r.s[\"x\"] = 1", Some((ErrorKind::ObjectFieldNotMutable, "3:14-25"))),
    // Unused.
    ("type t0 = private [> #a]\nlet x = 1", None),
    // A row type, coerced out.
    ("type t = private [> #a]\ntype r = {s: t}\nlet f = r => (r.s :> [> #a])", Some((ErrorKind::RowTypeInSignature, "3:5"))),
    // A row type, coerced inside.
    ("type t = private [> #a]\ntype r = {s: t}\nlet f = r => { let y = (r.s :> [> #a]); 1 }", None),
    // A row type, as.
    ("type t = private [> #a]\ntype r = {s: t}\nlet f = r => switch r.s { | #a as y => y | _ => #a }", None),
    // A row type, object.
    ("type t = private {..\"x\": int}\ntype r = {s: t}\nlet f = r => (r.s :> {..\"x\": int})", Some((ErrorKind::RowTypeInSignature, "3:5"))),
    // A row type, two values.
    ("type t = private [> #a]\ntype r = {s: t}\nlet g = r => (r.s :> [> #a])\nlet f = r => (r.s :> [> #a])", Some((ErrorKind::RowTypeInSignature, "3:5"))),
    // A row type, shadowed value.
    ("type t = private [> #a]\ntype r = {s: t}\nlet f = r => (r.s :> [> #a])\nlet f = 1", None),
    // A row type, with a weak one.
    ("type t = private [> #a]\ntype r = {s: t}\ntype c<'a> = {mutable contents: 'a}\nlet f = r => (r.s :> [> #a])\nlet g = {contents: []}", Some((ErrorKind::RowTypeInSignature, "4:5"))),
    // A row type, weak first.
    ("type t = private [> #a]\ntype r = {s: t}\ntype c<'a> = {mutable contents: 'a}\nlet g = {contents: []}\nlet f = r => (r.s :> [> #a])", Some((ErrorKind::RowTypeInSignature, "5:5"))),
];

/// Rows, objects and coercions in `let rec`: what a body is taken for before it is
/// typed, the tags of the patterns, and which uses of a name are refused
/// (compiler/ml/rec_check.ml:292, 313-317).
const RECURSIVE: &[(&str, Option<(ErrorKind, &str)>)] = &[
    // Size.
    ("type rec t = [#leaf | #node(t, t)]\nlet rec size = (t: t) => switch t { | #leaf => 1 | #node(a, b) => two(size(a), size(b)) } and two = (a: int, _: int) => a", None),
    // Open.
    ("let rec f = x => switch x { | #a(y) => f(y) | #b => 1 | _ => 2 }", None),
    // Closed.
    ("let rec f = x => switch x { | #a(y) => f(y) | #b => 1 }", None),
    // Tag of itself in tag.
    ("let h = () => { let rec x = #c(#d(x)); x }", None),
    // Object literal.
    ("let h = () => { let rec x = {\"a\": 1, \"f\": x}; x }", Some((ErrorKind::RecursiveValue, "1:29-44"))),
    // Object literal delayed.
    ("let h = () => { let rec x = {\"a\": 1, \"f\": () => x}; x }", Some((ErrorKind::RecursiveValue, "1:29-50"))),
    // Object same name dropped.
    ("let h = () => { let rec x = {\"a\": () => x, \"a\": 1}; x }", Some((ErrorKind::ExprTypeClash, "1:49"))),
    // Object get delayed.
    ("let rec f = o => o[\"next\"](f)", None),
    // Coerce fun.
    ("let rec f = (x => switch x { | #a => 1 | #b => f(#a) } :> [#a | #b] => int)", None),
    // Coerce approx.
    ("let rec f = x => (g(x) :> [#a | #b]) and g = x => switch x { | 1 => #a | _ => g(1) }", None),
    // Coerce tag.
    ("let h = () => { let rec x = (#c(x) :> [> #c('a)] as 'a); x }", None),
    // Two groups.
    ("let rec f = (#a(x)) => g(#b(x)) and g = (#b(x)) => f(#a(x))", None),
    // Narrowed.
    ("let rec f = x => switch x { | #a => 1 | #b => 2 } and g = () => f(#c)", Some((ErrorKind::ExprTypeClash, "1:67-68"))),
    // Constraint row.
    ("let rec f: [> #a] => int = x => switch x { | #a => 1 | _ => f(#b) }", None),
    // Nonrec tuple tags.
    ("let h = p => { let (#a(x), #b) = p; x }", None),
    // Set in rec.
    ("type s = {@set \"x\": int}\nlet rec f = (o: s) => {let _ = o[\"x\"] = 1; f(o)}", None),
];

/// Matches on a type with parameters. A case has an instance of its own, so that
/// what one says of a parameter does not say which `A` another means. Wrong
/// bodies: `Walker::take_once` always one; `Checker::tag_of_use` without the
/// parameters; `Checker::unify_uses` that unifies all or no arguments.
const INSTANCES: &[(&str, Option<(ErrorKind, &str)>)] = &[
    // Constructor by type.
    ("type u = A | B\ntype w = A | C\ntype t<'a> = [#p('a) | #q('a)]\ntype r<'a> = {s: t<'a>}\nlet f = r => switch r.s { | #p(B) => 1 | #q(A) => 2 | _ => 3 }", None),
    // Constructor by type, generic.
    ("type u = A | B\ntype w = A | C\ntype t<'a> = [#p('a) | #q('a) | #z]\nlet v: t<'a> = #z\nlet f = switch v { | #p(B) => 1 | #q(A) => 2 | _ => 3 }", Some((ErrorKind::PatternTypeClash, "5:35-39"))),
    // Record by type, generic.
    ("type u = {a: int, b: int}\ntype w = {a: int}\ntype t<'a> = [#p('a) | #q('a) | #z]\nlet v: t<'a> = #z\nlet f = switch v { | #p({b: _}) => 1 | #q({a: _}) => 2 | _ => 3 }", Some((ErrorKind::PatternTypeClash, "5:40-49"))),
    // Different types, generic.
    ("type t<'a> = [#p('a) | #q('a) | #z]\nlet v: t<'a> = #z\nlet f = switch v { | #p(1) => 1 | #q(\"s\") => 2 | _ => 3 }", Some((ErrorKind::PatternTypeClash, "3:35-41"))),
    // Different types, field.
    ("type t<'a> = [#p('a) | #q('a)]\ntype r<'a> = {s: t<'a>}\nlet f = r => switch r.s { | #p(1) => 1 | #q(\"s\") => 2 | _ => 3 }", Some((ErrorKind::PatternTypeClash, "3:45-47"))),
    // Same type.
    ("type t<'a> = [#p('a) | #q('a) | #z]\nlet v: t<'a> = #z\nlet f = switch v { | #p(1) => 1 | #q(x) => x | _ => 3 }", None),
    // Two parameters.
    ("type t<'a, 'b> = [#p('a) | #q('b, 'a) | #r | #z]\nlet v: t<'a, 'b> = #z\nlet f = switch v { | #p(1) => 1 | #q(\"s\", x) => x | _ => 3 }", None),
    // Open row.
    ("type u = A | B\ntype w = A | C\nlet v: [> #p('a) | #q('a) | #z] = #z\nlet f = switch v { | #p(B) => 1 | #q(A) => 2 | _ => 3 }", Some((ErrorKind::PatternTypeClash, "4:35-39"))),
    // Phantom.
    ("type t<'a> = [#p(int) | #q(int) | #z]\nlet v: t<'a> = #z\nlet f = switch v { | (#p(1): t<int>) => 1 | (#q(2): t<string>) => 2 | _ => 3 }", None),
    // Constructors.
    ("type u = A | B\ntype w = A | C\ntype t<'a> = P('a) | Q('a) | Z\nlet v: t<'a> = Z\nlet f = switch v { | P(B) => 1 | Q(A) => 2 | _ => 3 }", Some((ErrorKind::PatternTypeClash, "5:34-37"))),
    // Twice in one tag.
    ("type t<'a> = [#p('a, 'a) | #q('a) | #z]\nlet v: t<'a> = #z\nlet f = switch v { | #p(1, \"s\") => 1 | _ => 3 }", Some((ErrorKind::PatternTypeClash, "3:28-30"))),
    // Twice, one type.
    ("type t<'a> = [#p('a, 'a) | #q('a) | #z]\nlet v: t<'a> = #z\nlet f = switch v { | #p(1, x) => x | #q(y) => y | _ => 3 }", None),
    // Twice, type directed.
    ("type u = A | B\ntype w = A | C\ntype t<'a> = [#p('a, 'a) | #q('a) | #z]\nlet v: t<'a> = #z\nlet f = switch v { | #p(B, A) => 1 | #q(_) => 2 | _ => 3 }", None),
    // Constrained.
    ("type t<'a> = [#p('a) | #q('b) | #z] constraint 'a = array<'b>\nlet v: t<'a> = #z\nlet f = switch v { | #p([x]) => x | #q(y) => y | _ => 3 }", None),
    // Constrained, clash.
    ("type t<'a> = [#p('a) | #q('b) | #z] constraint 'a = array<'b>\nlet v: t<'a> = #z\nlet f = switch v { | #p([\"s\"]) => 1 | #q(1) => 2 | _ => 3 }", Some((ErrorKind::PatternTypeClash, "3:39-43"))),
    // Constrained: the parameter in both tags, in none, and what a case binds.
    ("type t<'a> = [#p('a) | #q('a) | #z] constraint 'a = array<'b>\nlet v: t<'a> = #z\nlet f = switch v { | #p([\"s\"]) => 1 | #q([1]) => 2 | _ => 3 }", Some((ErrorKind::PatternTypeClash, "3:39-45"))),
    ("type t<'a> = [#p('b) | #q('b) | #z] constraint 'a = array<'b>\nlet v: t<'a> = #z\nlet f = switch v { | #p(\"s\") => 1 | #q(1) => 2 | _ => 3 }", Some((ErrorKind::PatternTypeClash, "3:37-41"))),
    ("type t<'a> = [#p('a) | #q('b) | #z] constraint 'a = array<'b>\nlet v: t<'a> = #z\nlet f = switch v { | #q(\"s\") as x => x | y => y }", None),
    // Constrained, own clash.
    ("type t<'a> = [#p('a) | #q('b) | #z] constraint 'a = array<'b>\nlet v: t<'a> = #z\nlet f = switch v { | #p(1) => 1 | _ => 3 }", Some((ErrorKind::PatternTypeClash, "3:25"))),
    // Abbreviation between.
    ("type s<'x, 'y> = [#p('y) | #q('x) | #z]\ntype t<'a> = s<int, 'a>\nlet v: t<'a> = #z\nlet f = switch v { | #p(\"s\") => 1 | #q(n) => n | _ => 3 }", None),
    // Abbreviation between, swapped clash.
    ("type s<'x, 'y> = [#p('y) | #q('x) | #z]\ntype t<'a, 'b> = s<'b, 'a>\nlet v: t<'a, 'b> = #z\nlet f = switch v { | #p(\"s\") => 1 | #q(1) => 2 | #p(2) => 4 | _ => 3 }", Some((ErrorKind::PatternTypeClash, "4:50-54"))),
    // Phantom abbreviation in the argument.
    ("type ph<'x> = int\ntype t<'a> = [#p(ph<'a>) | #q(ph<'a>) | #z]\nlet v: t<'a> = #z\nlet f = switch v { | (#p(1): t<int>) => 1 | (#q(2): t<string>) => 2 | _ => 3 }", None),
    // Phantom variable stays.
    ("type t<'a> = [#p(int) | #q(int) | #z]\nlet v: t<'a> = #z\nlet f = switch v { | (#p(1): t<int>) as x => Some(x) | (#q(2) as x) => Some(x) | _ => None }", None),
    // Alias binds.
    ("type t<'a> = [#p('a) | #q('a) | #z]\nlet v: t<'a> = #z\nlet f = switch v { | #p(1) as x => x | #q(_) as y => y | z => z }", None),
    // Missing tag.
    ("type t<'a> = [#p('a) | #q('a) | #z]\nlet v: t<'a> = #z\nlet f = switch v { | #p(1) => 1 | #y(1) => 2 | _ => 3 }", Some((ErrorKind::PatternTypeClash, "3:35-39"))),
    // Missing argument.
    ("type t<'a> = [#p('a) | #q('a) | #z]\nlet v: t<'a> = #z\nlet f = switch v { | #p(1) => 1 | #q => 2 | _ => 3 }", Some((ErrorKind::PatternTypeClash, "3:35-36"))),
    // Argument of a constant.
    ("type t<'a> = [#p('a) | #q | #z]\nlet v: t<'a> = #z\nlet f = switch v { | #p(1) => 1 | #q(1) => 2 | _ => 3 }", Some((ErrorKind::PatternTypeClash, "3:35-39"))),
    // Recursive.
    ("type rec t<'a> = [#nil | #cons('a, t<'a>)]\nlet v: t<'a> = #nil\nlet f = switch v { | #nil => 0 | #cons(x, #nil) => x | #cons(x, #cons(y, _)) => x }", None),
    // Recursive clash below.
    ("type rec t<'a> = [#nil | #cons('a, t<'a>)]\nlet v: t<'a> = #nil\nlet f = switch v { | #nil => 0 | #cons(1, #cons(\"s\", _)) => 1 | _ => 2 }", Some((ErrorKind::PatternTypeClash, "3:49-51"))),
    // Warnings.
    ("type t<'a> = [#p('a) | #q('a) | #r | #z]\nlet v: t<'a> = #z\nlet f = switch v { | #p(1) => 1 | #q(_) => 2 | #q(1) => 3 }", None),
    // Nested in tuple.
    ("type t<'a> = [#p('a) | #q('a) | #z]\nlet v: (t<'a>, t<'a>) = (#z, #z)\nlet f = switch v { | (#p(1), #q(\"s\")) => 1 | _ => 3 }", Some((ErrorKind::PatternTypeClash, "3:33-35"))),
    // Or pattern.
    ("type t<'a> = [#p('a) | #q('a) | #z]\nlet v: t<'a> = #z\nlet f = switch v { | #p(x) | #q(x) => x }", None),
    // Spread.
    ("type s<'a> = [#p('a) | #q('a)]\ntype t<'a> = [s<'a> | #r('a) | #z]\nlet v: t<'a> = #z\nlet f = switch v { | #p(1) => 1 | #r(\"s\") => 2 | _ => 3 }", Some((ErrorKind::PatternTypeClash, "4:35-41"))),
    // Object argument.
    ("type t<'a> = [#p({\"x\": 'a}) | #q('a) | #z]\nlet v: t<'a> = #z\nlet f = switch v { | #p(o) => o[\"x\"] | #q(1) => 1 | #q(_) => 2 }", None),
    // Phantom, variable.
    ("type t<'a> = [#p(int) | #q(int) | #z]\nlet v: t<'a> = #z\nlet f = switch v { | (#p(1): t<int>) => None | x => Some(x) }", None),
    // Phantom, variable first.
    ("type t<'a> = [#p(int) | #q(int) | #z]\nlet v: t<'a> = #z\nlet f = switch v { | x if false => Some(x) | (#p(1): t<int>) => None | _ => None }", None),
    // Constraint, variable.
    ("type t<'a> = [#p('b) | #q('b) | #z] constraint 'a = ('b, 'c)\nlet v: t<'a> = #z\nlet f = switch v { | (#p(1): t<(int, string)>) => None | x => Some(x) }", None),
    // Constraint, variable, first.
    ("type t<'a> = [#p('b) | #q('b) | #z] constraint 'a = ('b, 'c)\nlet v: t<'a> = #z\nlet f = switch v { | x if false => Some(x) | (#p(1): t<(int, string)>) => None | _ => None }", None),
];

/// Two variants over one row variable: an instance makes one of them
/// (compiler/ml/ctype.ml:806-812), so a use keeps the parameter and the result of
/// `same` one type.
const JOINED: &[(&str, Option<(ErrorKind, &str)>)] = &[
    ("let same = (x: [< #b(string) | #k]) => x\nlet f = x => (x, same(x))", None),
    ("let same = (x: [> #b(string) | #k]) => x\nlet f = x => (x, same(x), same(#z))", None),
    ("let same = (x: [< #b(string) | #k]) => x\nlet more = (x: [< #b(int) | #k]) => 1\nlet f = x => {let y = same(x); (more(y), x)}", None),
    ("let same = (x: [< #b(string) | #k]) => x\nlet more = (x: [< #b(int) | #k]) => 1\nlet f = x => {let y = same(x); let a = more(y); (x: [#b(int) | #k])}", Some((ErrorKind::ExprTypeClash, "3:50"))),
    ("let same = (x: [< #b(string) | #k]) => x\nlet f = (x, z: string) => {let y = same(x); let a = switch y { | #b(n) => n | #k => z }; (x: [#b(string)])}", Some((ErrorKind::PatternTypeClash, "2:79-80"))),
    ("let pair = (x: [< #a | #b]) => (x, x)\nlet f = pair(#a)", None),
    ("let same = (x: [< #b(string) | #k]) => x\nlet only = (x: [< #k]) => 1\nlet f = x => {let y = same(x); let a = only(x); y}", None),
    // Below, a polymorphic field or method accepts what a function refuses, as in
    // OCaml: `copy_sep` copies what holds a universal variable once a path
    // (compiler/ml/ctype.ml:1030).
    // Lower bound.
    ("let same = (x: [> #b(string)]) => x\nlet f = (x, z: string) => {let y = same(x); let a = switch y { | #b(n) => n | #k => z }; (x: [#b(string)])}", Some((ErrorKind::PatternTypeClash, "2:79-80"))),
    // Open and closed.
    ("let same = (x: [< #b(string) | #k > #k]) => x\nlet f = (x, z: string) => {let y = same(x); let a = switch y { | #b(n) => n | #k => z }; (x: [#b(string)])}", Some((ErrorKind::ExprTypeClash, "2:91"))),
    // Exact.
    ("let same = (x: [#b(string) | #k]) => x\nlet f = (x, z: string) => {let y = same(x); let a = switch y { | #b(n) => n | #k => z }; (x: [#b(string)])}", Some((ErrorKind::ExprTypeClash, "2:91"))),
    // Given to a poly field.
    ("let same = (x: [< #b(string) | #k]) => x\ntype r = {m: 'a. ([< #b(string) | #k] as 'a) => 'a}\nlet r = {m: same}", None),
    // Given to a poly field,t tied.
    ("type r = {m: 'a. ([< #b(string) | #k] as 'a) => 'a}\nlet same = (x: [< #b(string) | #k]) => {let y = switch x { | #b(_) => #k | #k => #k }; (y: [< #b(string) | #k])}\nlet r = {m: same}", Some((ErrorKind::ExprTypeClash, "3:13-16"))),
    // Present in one.
    ("let pair = (x: [< #b(string) | #k]) => (x, x)\nlet (l, r) = pair(#k)\nlet f = pair(#b(\"\"))", None),
    // Coerced.
    ("let same = (x: [< #b(string) | #k]) => x\nlet f = (same :> ([#k] => [< #b(string) | #k]))", None),
    // Coerced, tied.
    ("let same = (x: [< #b(string) | #k]) => x\nlet f = (same :> ([#k] => [#b(string)]))", Some((ErrorKind::NotSubtype, "2:10-39"))),
    // Poly field.
    ("type r = {m: 'a. ([< #b(string) | #k] as 'a) => 'a}\nlet f = (r: r, x, z: string) => {let y = r.m(x); let a = switch y { | #b(n) => n | #k => z }; x}", None),
    // Poly field.
    ("type r = {m: 'a. ([< #b(string) | #k] as 'a) => 'a}\nlet f = (r: r, x, z: string) => {let y = r.m(x); let a = switch y { | #b(n) => n | #k => z }; (x: [#b(string)])}", None),
    // Poly method.
    ("let f = (r: {\"m\": 'a. ([< #b(string) | #k] as 'a) => 'a}, x, z: string) => {let y = r[\"m\"](x); let a = switch y { | #b(n) => n | #k => z }; (x: [#b(string)])}", None),
    // Poly field pair.
    ("type r = {m: 'a. ([< #b(string) | #k] as 'a) => ('a, 'a)}\nlet f = (r: r, x, z: string) => {let y = {let (_, r) = r.m(x); r}; let a = switch y { | #b(n) => n | #k => z }; (x: [#b(string)])}", None),
    // Tag scrutinee.
    ("let f = switch ((x: [< #b(string) | #k]) => x, #c) { | (g, #c) => (x, z: string) => {let y = g(x); let a = switch y { | #b(n) => n | #k => z }; x} }", None),
    // Tag scrutinee.
    ("let f = switch ((x: [< #b(string) | #k]) => x, #c) { | (g, #c) => (x, z: string) => {let y = g(x); let a = switch y { | #b(n) => n | #k => z }; (x: [#b(string)])} }", Some((ErrorKind::PatternTypeClash, "1:134-135"))),
    // Tag scrutinee two.
    ("let f = switch ((x: [< #b(string) | #k]) => (x, x), #c) { | (g, #c) => (x, z: string) => {let y = {let (_, r) = g(x); r}; let a = switch y { | #b(n) => n | #k => z }; x} }", None),
    // Tag scrutinee two.
    ("let f = switch ((x: [< #b(string) | #k]) => (x, x), #c) { | (g, #c) => (x, z: string) => {let y = {let (_, r) = g(x); r}; let a = switch y { | #b(n) => n | #k => z }; (x: [#b(string)])} }", Some((ErrorKind::PatternTypeClash, "1:157-158"))),
    // Conditional.
    ("let same = (x: [< #b(string) | #k]) => x\nlet f = (c, z: string) => {let g = c ? same : same; let h = x => {let y = g(x); let a = switch y { | #b(n) => n | #k => z }; (x: [#b(string)])}; h}", Some((ErrorKind::PatternTypeClash, "2:115-116"))),
];

/// A declaration before, and a call that gives `x` back, for the two
/// programs of [`given_back`]: `x` is free after it, or it is given to a type
/// without the tag `#k` that a match of the result allowed, refused at that case.
const GIVEN_BACK: &[(&str, &str)] = &[
    ("let same = (x: [< #b(string) | #k]) => x\n", "same(x)"),
    ("let same = (x: [< #b(string) | #k]) => x\nlet f1 = (x, z: string) => {let y = same(x); let a = switch y { | #b(n) => n | #k => z }; x}\n", "same(x)"),
    ("let same = (x: [< #b(string) | #k]) => x\nlet f1 = (x, z: string) => {let y = same(x); let a = switch y { | #b(n) => n | #k => z }; x}\nlet f2 = (x, z: string) => {let y = same(x); let a = switch y { | #b(n) => n | #k => z }; x}\n", "same(x)"),
    ("let same = (x: [< #b(string) | #k]) => (x, x)\n", "{let (l, _) = same(x); l}"),
    ("let same = (x: [< #b(string) | #k]) => (x, x)\n", "{let (_, r) = same(x); r}"),
    ("type s<'a> = S('a, 'a)\nlet same = (x: [< #b(string) | #k]) => S(x, x)\n", "switch same(x) { | S(_, r) => r }"),
    ("type s<'a> = S('a, 'a)\nlet same = (s: s<[< #b(string) | #k]>) => switch s { | S(x, _) => x }\n", "same(S(x, x))"),
    ("let same = (x: [< #b(string) | #k]) => {\"l\": x, \"r\": x}\n", "same(x)[\"r\"]"),
    ("type s<'a> = {l: 'a, r: 'a}\nlet same = (x: [< #b(string) | #k]) => {l: x, r: x}\n", "same(x).r"),
    ("let same = (x: [< #b(string) | #k], k) => {let w = k(x); x}\n", "same(x, _ => 1)"),
    ("let same = (k, x: [< #b(string) | #k]) => k(x)\n", "same(v => v, x)"),
    ("let same = x => {let w = switch x { | #b(\"\") => 1 | #b(_) => 2 | #k => 3 }; x}\n", "same(x)"),
    // The scheme is in the scope of a function, or a speculation asks for it.
    ("", "{let same = (x: [< #b(string) | #k]) => x; same(x)}"),
    ("let same = (x: [< #b(string) | #k]) => x\ntype r = {m: 'a. 'a => int}\nlet g = (x, z: string) => {m: _ => {let y = same(x); let a = switch y { | #b(n) => n | #k => z }; 1}}\n", "same(x)"),
];

/// The two programs of a row of [`GIVEN_BACK`], and the place of the refusal.
fn given_back((before, call): (&str, &str)) -> [(String, Option<String>); 2] {
    let open = format!("{before}let f = (x, z: string) => {{let y = {call}; let a = switch y {{ | #b(n) => n | #k => z }}; ");
    let column = open.rsplit('\n').next().unwrap().rfind("#k =>").unwrap() + 1;
    let place = format!("{}:{column}-{}", open.matches('\n').count() + 1, column + 1);
    [(format!("{open}x}}"), None), (format!("{open}(x: [#b(string)])}}"), Some(place))]
}


/// OCaml's verdict, error and place, and today's types, with and without a
/// variable for each type nothing is known of.
fn as_ocaml(programs: &[(&str, Option<(ErrorKind, &str)>)]) {
    let mut worker = NewSide::new();
    for &(text, error) in programs {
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

const PATTERN_CLASH: ErrorKind = ErrorKind::PatternTypeClash;

/// A `let` whose pattern has a polymorphic type: only a variable or `_` has one, also
/// when the type does not contain its variable (`Tpoly (t, [])`,
/// compiler/ml/typetexp.ml:569, which `unify3` takes with another alone,
/// compiler/ml/ctype.ml:2413).
const POLYMORPHIC_LETS: &[(&str, Option<(ErrorKind, &str)>)] = &[
    ("let x: 'a. int = 1\nlet y: int = x", None),
    (
        "let x: 'a. 'a => 'a = y => y\nlet z = (x(1), x(\"\"))",
        None,
    ),
    ("let _: 'a. int = 1", None),
    (
        "let (x, _): 'a. (int, int) = (1, 2)",
        Some((PATTERN_CLASH, "1:5-10")),
    ),
    (
        "let (f, _): 'a. ('a => 'a, int) = (x => x, 1)",
        Some((PATTERN_CLASH, "1:5-10")),
    ),
    ("let 1: 'a. int = 1", Some((PATTERN_CLASH, "1:5"))),
    ("let (1 | _): 'a. int = 1", Some((PATTERN_CLASH, "1:6"))),
    ("let #a: 'a. [#a] = #a", Some((PATTERN_CLASH, "1:5-6"))),
    (
        "type r = {x: int}\nlet f = (r: r) => {let {x}: 'a. r = r\nx}",
        Some((PATTERN_CLASH, "2:24-26")),
    ),
    (
        "type r = {x: int}\nlet r = {x: 1}\nlet {x}: 'a. r = r",
        Some((PATTERN_CLASH, "3:5-7")),
    ),
    // The name has the polymorphic type itself: it is on the other side.
    (
        "let x as y: 'a. int = 1\nlet z: int = x",
        Some((ErrorKind::ExprTypeClash, "2:14")),
    ),
];

#[test]
fn a_polymorphic_let_has_ocamls_verdict_and_todays_types() {
    as_ocaml(POLYMORPHIC_LETS);
}

#[test]
fn expressions_have_ocamls_verdict_and_todays_types() {
    as_ocaml(EXPRESSIONS);
}

#[test]
fn static_rows_have_ocamls_verdict_and_todays_types() {
    as_ocaml(STATIC_ROWS);
}

#[test]
fn an_instance_joins_the_variants_of_one_row() {
    as_ocaml(JOINED);
    for &row in GIVEN_BACK {
        for (text, place) in given_back(row) {
            as_ocaml(&[(&text, place.as_deref().map(|place| (ErrorKind::PatternTypeClash, place)))]);
        }
    }
}

/// The programs of `Checker::instance_partial` (CHECKER_REWRITE 8.14), whose types
/// `partial_tests` compares with OCaml's text for today's checker.
#[test]
fn programs_of_the_partial_instance_have_todays_types() {
    let mut worker = NewSide::new();
    for (text, _) in super::partial_tests::PROGRAMS {
        // A statement is an expression item of its own.
        let text = text.replace("  k(x)\n", "  let _ = k(x)\n");
        let today = old_values(&text);
        for ways in WAYS {
            assert_eq!(new_values(&mut worker, &text, ways), today, "{text}");
        }
    }
}

/// [`GIVEN_BACK`] for a scheme read from another unit, and of one that a second unit took
/// from the first and published again.
#[test]
fn an_instance_joins_the_variants_of_a_published_row() {
    let library = Library::new(&[
        ("Far", "let same = (x: [< #b(string) | #k]) => x\nlet pair = (x: [< #b(string) | #k]) => (x, x)\nlet open_ = (x: [> #b(string)]) => x"),
        ("Mid", "type b<'a> = {l: 'a}\nlet again = Far.same\nlet both = {l: Far.pair}\nlet made = x => Far.same(x)\nlet twice = x => Far.pair(Far.same(x))"),
    ]);
    let mut side = library.worker();
    let calls = [
        "Far.same(x)",
        "{let (_, r) = Far.pair(x); r}",
        "Mid.again(x)",
        "{let (_, r) = Mid.both.l(x); r}",
        "Mid.made(x)",
        "{let (_, r) = Mid.twice(x); r}",
        "Mid.again(Far.same(x))",
    ];
    for call in calls {
        // The first use of a scheme, the second and the third.
        let [(free, _), _] = given_back(("", call));
        let again = free.replace("let f = ", "let g = ") + "\n";
        for uses in 0..3 {
            for (text, place) in given_back((&again.repeat(uses), call)) {
                let today = old_values_in(&library.registry, &[], &text);
                for ways in WAYS {
                    assert_eq!(new_values(&mut side, &text, ways), today, "{text}");
                }
                assert_eq!(matches!(today, Verdict::Accepted(_)), place.is_none(), "{text}");
            }
        }
    }
    for text in [
        "let f = x => (Far.open_(x), Far.open_(#z), x)",
        "let f = x => (Mid.twice(x), Mid.twice(#k), x)",
        "let f = Mid.again\nlet g = f\nlet h = (x, k) => k(g(x))",
    ] {
        let today = old_values_in(&library.registry, &[], text);
        assert_eq!(new_values(&mut side, text, Ways::default()), today, "{text}");
        assert!(matches!(today, Verdict::Accepted(_)), "{text}");
    }
}

#[test]
fn recursive_bindings_have_ocamls_verdict_and_todays_types() {
    as_ocaml(RECURSIVE);
}

#[test]
fn each_case_has_an_instance_of_its_own() {
    as_ocaml(INSTANCES);
}

/// The text of values without the names of their rows (` name=Far.c<..>`).
fn unnamed(text: &str) -> String {
    let mut parts = text.split(" name=");
    let mut out = parts.next().unwrap_or_default().to_string();
    for part in parts {
        let mut depth = 0;
        let end = part.find(|c| {
            depth += i32::from(c == '<') - i32::from(c == '>');
            c == '>' && depth == 0
        });
        out.push_str(&part[end.expect("a name ends in its arguments") + 1..]);
    }
    out
}

/// Rows of another unit whose tags may be absent: a published row says nothing of
/// the slot of a tag's reference, which `ForeignTypes::variant` gives when the row
/// enters. Matched, coerced, spread, opened, closed and copied, each pair of uses in
/// both orders: today's verdict, and today's types but for the names of the rows. OCaml
/// names the variant of every type of another unit (compiler/ml/datarepr.ml:299-309),
/// keeps the name in a coercion that changes no argument (compiler/ml/ctype.ml:3534) and
/// passes it on (2570-2582); today's checker leaves some out. The names of the first five
/// programs are OCaml's.
#[test]
fn rows_of_other_units_have_todays_types() {
    let library = Library::new(&[(
        "Far",
        "type c = [#a(int) | #b(string) | #k]\ntype p<'a> = [#a('a) | #b('a, int) | #k]\ntype r<'a> = {s: 'a}\n\
         let closed = x => switch x { | #a(1) => 1 | #a(_) => 2 | #b(_) => 3 | #k => 4 }\n\
         let opened = x => switch x { | #a(_) => 1 | #b(1) => 2 | _ => 3 }\n\
         let same = (x: [< #a(int) | #b(string) | #k]) => x\n\
         let bound = (x: [< #a(int) | #b(string) | #k > #a]) => x\n\
         let two = (x: [< #a(int) | #a(string) | #k]) => x\n\
         let more = (x: [> #a(int) | #b(string)]) => x\n\
         let kept = (x: [< #a('a) | #b('b) | #k]) => (x, x)\n\
         let held = {s: closed}\nlet v = #a(1)\nlet w: c = #b(\"\")\nlet pair = (closed, opened)",
    )]);
    let mut side = library.worker();
    // Each is an expression of `x`, or without.
    let uses = [
        "Far.closed(x)",
        "Far.opened(x)",
        "Far.closed(Far.same(x))",
        "Far.opened(Far.more(x))",
        "Far.closed(Far.bound(x))",
        "Far.held.s(x)",
        "switch Far.same(x) { | #a(n) => n | #b(_) => 2 | #k => 3 }",
        "switch Far.same(x) { | #a(n) => n | _ => 2 }",
        "switch Far.bound(x) { | #a(n) => n | #b(_) => 2 }",
        "switch Far.more(x) { | #a(n) => n | #b(_) => 2 | #z => 3 | _ => 4 }",
        "switch Far.two(x) { | #a(_) => 1 | #k => 3 }",
        "switch Far.two(x) { | #k => 3 }",
        "switch Far.kept(x) { | (#a(1), #b(_)) => 1 | (#b(\"\"), _) => 2 | _ => 3 }",
        "switch x { | #...Far.c => 1 }",
        "switch x { | #...Far.c as y => Far.closed(y) | _ => 2 }",
        "switch x { | #...Far.p => 1 | #z(_) => 2 }",
        "Far.closed((x :> Far.c))",
        "Far.opened((x :> [Far.c | #q]))",
        "Far.closed((Far.w :> [#a(int) | #b(string) | #k]))",
        "Far.opened((Far.w :> [> Far.c]))",
        "{let y = Far.same(#a(1)); Far.closed(y)}",
        "{let y = Far.same(x); let z = [y, #k]; Far.closed(z[0])}",
        "{let g = Far.closed; (g(#a(1)), g(x))}",
        "{let (g, h) = Far.pair; (g(x), h(x))}",
        "Far.two(#a(1))",
        "Far.closed(#b(1, 2))",
        "Far.closed(#z)",
        "Far.opened(#b(\"\"))",
        "{let g = b => b ? Far.same : Far.bound; g(true)(x)}",
        "{let g = b => b ? Far.two : (y => y); g(true)(x)}",
        "(Far.same :> [#a(int)] => [#a(int) | #b(string) | #k])",
    ];
    let declarations = [
        "type t = [Far.c | #q]\nlet f = (x: t) => switch x { | #...Far.c as y => (y: Far.c) | #q => #k }",
        "type t<'a> = [Far.p<'a> | #q('a)]\nlet f = (x: t<int>) => switch x { | #a(n) => n | #b(n, _) => n | #q(n) => n | #k => 1 }",
        "let f = (x: Far.p<'a>, y: Far.p<int>) => ([x], [y], switch x { | #a(n) => n | _ => 1 })",
        "let f = (x: Far.r<[< #a(int) | #k]>) => Far.closed(x.s)",
        "let rec f = x => switch Far.same(x) { | #a(_) => f(#k) | #b(_) => f(x) | #k => 1 }",
    ];
    for (body, named) in [
        ("Far.closed((x :> Far.c))", true),
        ("{let a = switch x { | #...Far.c => 1 }; (a, Far.closed((x :> Far.c)))}", true),
        ("switch x { | #...Far.c => 1 }", true),
        ("Far.closed(x)", false),
        ("Far.closed(Far.same(x))", false),
    ] {
        let new = new_values(&mut side, &format!("let f = x => {body}"), WAYS[0]);
        assert_eq!(format!("{new:?}").contains("name=Far.c<"), named, "{body}: {new:?}");
    }
    let mut agree = |text: String| {
        let today = old_values_in(&library.registry, &[], &text);
        for ways in WAYS {
            let new = new_values(&mut side, &text, ways);
            assert!(!matches!(new, Verdict::Declined(_)), "{text}: {new:?}");
            let [new, today] = [&new, &today].map(|values| format!("{values:?}"));
            assert_eq!(unnamed(&new), unnamed(&today), "{text}");
            if new != today {
                println!("named otherwise: {text:?} {new}");
            }
        }
        matches!(today, Verdict::Accepted(_))
    };
    let mut accepted = 0;
    for first in uses {
        accepted += u32::from(agree(format!("let f = x => {first}")));
        for second in uses {
            accepted += u32::from(agree(format!("let f = x => {{let a = {first}; let b = {second}; (a, b)}}")));
        }
    }
    println!("{accepted} accepted of {}", uses.len() * (uses.len() + 1));
    // Two uses are often a clash; every use has a partner it goes with.
    assert!(accepted as usize > 4 * uses.len(), "{accepted}");
    for text in declarations {
        assert!(agree(text.to_string()), "{text}");
    }
}

#[test]
fn patterns_have_ocamls_verdict_and_todays_types() {
    as_ocaml(PATTERNS);
}

#[test]
fn uses_have_ocamls_verdict_and_todays_types() {
    as_ocaml(USES);
}

#[test]
fn fixed_types_have_ocamls_verdict_and_todays_types() {
    as_ocaml(FIXED);
}

/// Every seed alike by today's checker and by the new one, as
/// `member_tests::generated_units_agree`; a third of the units has a fault.
#[test]
fn generated_matches_agree() {
    let mut both = Both::new();
    let read = |name: &str, default: u64| {
        std::env::var(name).map_or(default, |value| value.parse().unwrap())
    };
    let (from, count) = (read("TC_FROM", 0), read("TC_COUNT", 3_000));
    let (mut accepted, mut differ) = (0, 0);
    let mut refused = std::collections::BTreeMap::new();
    for seed in from..from + count {
        let case = generate(seed);
        let text = case.items.text();
        match both.today(&text, &[]) {
            Answer::Refused(report) => *refused.entry(report.kind).or_insert(0) += 1,
            Answer::Values(_) => accepted += 1,
            other => panic!("seed {seed}: {other:?}\n{text}"),
        }
        let Some(ways) = WAYS.into_iter().find(|&ways| both.differ(&text, &[], ways).is_some())
        else {
            continue;
        };
        differ += 1;
        if differ == 1 {
            let cell = std::cell::RefCell::new(&mut both);
            let small = shrink(&case, &|case| {
                cell.borrow_mut()
                    .differ(&case.items.text(), &[], ways)
                    .is_some_and(|(old, _)| old != Answer::Unparsed)
            });
            let text = small.items.text();
            println!("---- seed {seed} {ways:?}\n{text}\n{:?}", both.differ(&text, &[], ways));
        }
    }
    println!("{accepted} accepted, refused {refused:?}, {differ} differ");
    assert_eq!(differ, 0);
    // Most faults find a place, and nothing else is refused.
    assert!(accepted * 5 > count * 2 && accepted * 5 < count * 4, "{accepted} accepted");
}

/// Leave the generated units in the directory `TC_UNITS`, with today's answer to
/// each, the new checker's and its warnings, for a run of OCaml over them. The
/// units that are there already are answered instead.
#[test]
#[ignore = "writes files for a run of OCaml"]
fn write_matches_for_ocaml() {
    let directory = std::env::var("TC_UNITS").expect("TC_UNITS names a directory");
    let count: u64 = std::env::var("TC_COUNT").map_or(3_000, |count| count.parse().unwrap());
    let mut both = Both::new();
    let mut files: Vec<_> = std::fs::read_dir(&directory)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|extension| extension == "res"))
        .collect();
    if files.is_empty() {
        let from = std::env::var("TC_FROM").map_or(0, |from| from.parse().unwrap());
        for seed in from..from + count {
            let file = std::path::Path::new(&directory).join(format!("M{seed}.res"));
            std::fs::write(&file, generate(seed).items.text()).unwrap();
            files.push(file);
        }
    }
    for file in files {
        let text = std::fs::read_to_string(&file).unwrap();
        let today = format!("{:?}\n", both.today(&text, &[]));
        std::fs::write(file.with_extension("today"), today).unwrap();
        let answer = both.new_answer(&text, &[], Ways::default());
        let (arena, structure) = parsed(&text);
        let walked = both.side.worker.walk(&unit_of(&arena, &structure), &mut both.side.units);
        let mut said = format!("{walked:?} {answer:?}\n");
        let warnings = both.side.worker.scopes.warnings.iter();
        for warning in warnings.filter(|warning| warning.kind == WarningKind::Match) {
            let found = &both.side.worker.w.found[warning.a as usize];
            said += &format!("{} {found:?}\n", place(&arena, warning.loc));
        }
        both.side.worker.reset();
        std::fs::write(file.with_extension("new"), said).unwrap();
    }
}

/// The loops of the end of a match over what is written: patterns inside others,
/// `as` around them, a tuple of tags, and the tags of `#...t`.
#[test]
fn patterns_are_linear() {
    let list = |n: usize, item: &dyn Fn(usize) -> String, by: &str| {
        (0..n).map(item).collect::<Vec<_>>().join(by)
    };
    walk_linear(
        "tags in tags",
        |n| format!("let f = x => switch x {{ | {}_{} => 1 }}", "#a(".repeat(n), ")".repeat(n)),
        120,
    );
    walk_linear(
        "a tuple of tags",
        |n| format!("let f = x => switch x {{ | ({}) => 1 }}", list(n, &|_| "#a".into(), ", ")),
        120,
    );
    walk_linear(
        "a type of n tags",
        |n| {
            let tags = list(n, &|at| format!("#t{at}"), " | ");
            format!("type t = [{tags}]\nlet f = x => switch x {{ | #...t => 1 }}")
        },
        200,
    );
}

/// A match of n tags without arguments is linear, whatever says its type: as one of
/// n constructors is. Only patterns with arguments whose type is copied for each
/// case read the row again (`Walker::take_once`). Wrong body: `Checker::unify_tag`
/// that always answers `None`.
#[test]
fn a_match_reads_the_row_once() {
    /// A name, the steps allowed for a tag, and the program of the tags and cases.
    type Shape<'a> = (&'a str, u64, &'a dyn Fn(&str, &str) -> String);

    let steps_at = |n: usize, make: &dyn Fn(&str, &str) -> String| {
        let tags: Vec<String> = (0..n).map(|at| format!("#t{at}")).collect();
        let cases: Vec<String> = tags.iter().map(|tag| format!("| {tag} => 1")).collect();
        let text = make(&tags.join(" | "), &cases.join(" "));
        let (arena, structure) = parsed(&text);
        let mut worker = NewSide::new();
        steps::scope(|| {
            let result = worker.worker.walk(&unit_of(&arena, &structure), &mut worker.units);
            assert_eq!(result, Ok(()));
        })
    };
    let shapes: [Shape<'_>; 9] = [
        ("cases", 400, &|_, cases| format!("let f = x => switch x {{ {cases} }}")),
        ("cases and _", 400, &|_, cases| format!("let f = x => switch x {{ {cases} | _ => 2 }}")),
        ("one case", 400, &|tags, _| format!("let f = x => switch x {{ | {tags} => 1 }}")),
        ("a known type", 400, &|tags, cases| {
            format!("type t = [{tags}]\nlet f = (x: t) => switch x {{ {cases} }}")
        }),
        ("a known type and _", 400, &|tags, _| {
            format!("type t = [{tags}]\nlet f = (x: t) => switch x {{ | #t0 => 1 | _ => 2 }}")
        }),
        ("the type of a field", 400, &|tags, cases| {
            format!("type t = [{tags}]\ntype r = {{s: t}}\nlet f = r => switch r.s {{ {cases} }}")
        }),
        ("a bounded type", 400, &|tags, cases| {
            format!("let f = (x: [< {tags}]) => switch x {{ {cases} }}")
        }),
        ("two matches", 800, &|_, cases| {
            format!("let f = x => (switch x {{ {cases} }}, switch x {{ {cases} }})")
        }),
        ("constructors", 400, &|tags, cases| {
            let (tags, cases) = (tags.replace("#t", "T"), cases.replace("#t", "T"));
            format!("type t = {tags}\nlet f = (x: t) => switch x {{ {cases} }}")
        }),
    ];
    let mut over = Vec::new();
    for (shape, each, make) in shapes {
        let steps = [100, 1_000].map(|n| steps_at(n, make));
        println!("{shape}: {steps:?} steps at 100 and 1,000 tags");
        if steps[1] > 11 * steps[0] || steps[1] > each * 1_000 {
            over.push(shape);
            continue;
        }
        let last = steps_at(10_000, make);
        println!("{shape}: {last} steps at 10,000");
        if last > 11 * steps[1] {
            over.push(shape);
        }
    }
    assert!(over.is_empty(), "{over:?}");
}

/// The same match written so that the index finds the tag, and so that each
/// pattern takes the general way: one answer. `(#a, #b)` in turn, tags again, and
/// arguments that clash.
#[test]
fn tags_found_by_index_agree() {
    let mut both = Both::new();
    for text in [
        "let f = x => switch x { | #a(1) => 1 | #b => 2 | #a(_) => 3 | #b => 4 }",
        "let f = x => switch x { | #a(1) => 1 | #a(\"s\") => 2 }",
        "let f = x => switch x { | #a(1) => 1 | #a => 2 }",
        "let f = x => switch x { | #a => 1 | #a(1) => 2 | _ => 3 }",
        "let f = x => switch x { | (#a, #b) => 1 | (#b, #a) => 2 | (#a, #a) | (#b, #b) => 3 }",
        "let f = x => switch x { | #a(#a(#b)) => 1 | #a(#b) => 2 | #b => 3 | #a(#a(#a(_))) => 4 }",
        "type t = [#a(int) | #b]\ntype r = {s: t}\nlet f = r => switch r.s { | #a(1) => 1 | #a(\"s\") => 2 | #b => 3 }",
        "type t = [#a(int) | #b]\ntype r = {s: t}\nlet f = r => switch r.s { | #a(n) => n | #c => 2 | #b => 3 }",
        "type t<'a> = [#a('a) | #b]\ntype r<'a> = {s: t<'a>}\nlet f = r => switch r.s { | #a(1) => 1 | #a(\"s\") => 2 | #b => 3 }",
        "type t<'a> = [#a('a) | #b]\ntype r<'a> = {s: t<'a>}\nlet f = r => switch r.s { | #a(1) => 1 | #a(_) => 2 | #b => 3 }",
        "let f = x => { let y = switch x { | #a => 1 | #b => 2 }; switch x { | #a => y | #b => 2 } }",
        "let f = x => { let y = switch x { | #a => 1 | #b => 2 | _ => 3 }; switch x { | #c => y | #a => 2 | _ => 3 } }",
        "let f = x => { let y = switch x { | #a => 1 | _ => 3 }; switch x { | #a(1) => y | _ => 3 } }",
        "let f = x => { let y = switch x { | (#a, 1) => 1 | _ => 3 }; switch x { | (#a, 2) => y | (#b, \"s\") => 2 | _ => 3 } }",
        "let f = (x: [< #a | #b(int) > #a]) => switch x { | #a => 1 | #b(n) => n }",
        "let f = (x: [> #a | #b(int)]) => switch x { | #a => 1 | #b(\"s\") => 2 | _ => 3 }",
        "let f = (x: [> #a] as 'r, y: 'r) => switch (x, y) { | (#b, #c) => 1 | (#c, #b) => 2 | _ => 3 }",
    ] {
        for ways in WAYS {
            assert_eq!(both.differ(text, &[], ways), None, "{text}");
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
        "type a = A\ntype b = A | B\ntype r = {s: a}\nlet f = r => (r.s :> b)",
        // A tag and a string.
        "let f = (#a :> string)",
        // A pattern that is every constructor of another variant.
        "type t = A | B(int) | D(int, int)\ntype u = A | B(int) | D(int, int) | C\ntype r = {u: u}\nlet f = r => switch r.u { | ...t => 1 | C => 2 }",
        "type t = A | B(int)\ntype u = A | B(int) | C\ntype r = {u: u, t: t}\nlet f = r => switch r.u { | ...t as y => y | C => r.t }",
        "type t = A | B(int)\ntype u = A | C\ntype r = {u: u}\nlet f = r => switch r.u { | ...t => 1 | C => 2 }",
        // Below an invariant argument.
        "type a = A\ntype b = A | B\ntype t = {s: array<a>}\nlet f = r => (r.s :> array<b>)",
    ] {
        let new = new_values(&mut worker, text, Ways::default());
        assert_eq!(new, Verdict::Declined(Declined::Coercion), "{text}");
    }
    // The target is found before the source.
    let text = "let f = (nowhere :> nothing)";
    assert_eq!(new_values(&mut worker, text, Ways::default()), Verdict::Rejected);
    let error = worker.worker.w.error.take().expect("the type is not there");
    assert_eq!(error.kind, ErrorKind::UnboundType);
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

/// Matches of a case a tag with an argument, on a type with a parameter and without:
/// linear in the tags, as those on constructors (`Checker::tag_of_use`). A row
/// that is generic and has no name is copied a case, and a type with a constraint
/// expanded to unify two cases, so those are quadratic. Wrong
/// body: `tag_of_use` always `None`.
#[test]
fn matches_on_tags_with_arguments_are_linear() {
    /// What the match is on: a name, the types and values before it with `TAGS`,
    /// the match with `CASES`, the argument of a tag and its pattern.
    const SHAPES: [[&str; 5]; 11] = [
        ["inferred", "", "let f = x => switch x { CASES }", "", "_"],
        ["no parameter", "type t = [TAGS]", "let f = (x: t) => switch x { CASES }", "int", "_"],
        ["a parameter", "type t<'a> = [TAGS]", "let f = (x: t<'b>) => switch x { CASES }", "'a", "_"],
        ["expanded before", "type t<'a> = [TAGS]", "let f = (c, x: t<'b>, y: t<'b>) => switch c ? x : y { CASES }", "'a", "_"],
        ["a field", "type t<'a> = [TAGS]\ntype r<'a> = {s: t<'a>}", "let f = r => switch r.s { CASES }", "'a", "_"],
        ["a field, 1", "type t<'a> = [TAGS]\ntype r<'a> = {s: t<'a>}", "let f = r => switch r.s { CASES }", "'a", "1"],
        ["generic", "type t<'a> = [TAGS]\nlet v: t<'a> = #z", "let f = switch v { CASES }", "'a", "_"],
        ["generic, 1", "type t<'a> = [TAGS]\nlet v: t<'a> = #z", "let f = switch v { CASES }", "'a", "1"],
        ["constrained", "type t<'a> = [TAGS] constraint 'a = array<'b>\nlet v: t<'a> = #z", "let f = switch v { CASES }", "'a", "_"],
        ["generic, no name", "let v: [TAGS] = #z", "let f = switch v { CASES }", "'a", "_"],
        ["generic, open", "let v: [> TAGS] = #z", "let f = switch v { CASES | _ => 2 }", "int", "_"],
    ];
    let steps_at = |n: usize, [shape, types, body, argument, pattern]: [&str; 5], constructors: bool| {
        let of = |what: &str| (0..n).map(|at| format!("#t{at}({what})")).collect::<Vec<_>>();
        let mut tags = of(argument).join(" | ");
        if body.contains("switch v") {
            tags.push_str(" | #z");
        }
        let cases = of(pattern).iter().map(|case| format!("| {case} => 1 ")).collect::<String>();
        let rest = if pattern == "1" { "| _ => 2" } else { "" };
        let mut text = format!("{types}\n{}{rest} }}", body.trim_end_matches('}'));
        if constructors {
            text = text.replace("[TAGS]", "TAGS");
        }
        text = text.replace("TAGS", &tags).replace("CASES", &cases);
        if constructors {
            text = text.replace('#', "T");
        }
        let (arena, structure) = parsed(&text);
        let mut side = NewSide::new();
        steps::scope(|| {
            let result = side.worker.walk(&unit_of(&arena, &structure), &mut side.units);
            assert_eq!(result, Ok(()), "{shape}");
        })
    };
    let mut over = Vec::new();
    for shape in SHAPES {
        for constructors in [false, true] {
            if constructors && !shape[1].starts_with("type") {
                continue;
            }
            let steps = [100, 1_000].map(|n| steps_at(n, shape, constructors));
            println!("{}, constructors {constructors}: {steps:?} steps at 100 and 1,000", shape[0]);
            if steps[1] > 11 * steps[0] {
                over.push(shape[0]);
                continue;
            }
            let last = steps_at(10_000, shape, constructors);
            println!("{}, constructors {constructors}: {last} steps at 10,000", shape[0]);
            assert!(last <= 11 * steps[1], "{}", shape[0]);
        }
    }
    assert_eq!(over, ["constrained", "generic, no name", "generic, open"]);
}
