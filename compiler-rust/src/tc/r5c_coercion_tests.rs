//! Units with `(e :> t)` (R5c, CHECKER_REWRITE.md 10.24). In the tree a coercion is its
//! source with the type of the target, and the lowering reads the type of a node: so the
//! programs ask for whatever is made of a node by its type.

use super::decl_oracle::Library;
use super::r5c_fork_tests::{Road, compile_as_todays, none_differs, runtime};
use super::r5c_fork_tests::{both, options};
use super::r5c_gentype_tests::{alone, annotated, gentyped};
use crate::driver::CheckerChoice;

const TYPES: &str = "type i = int
type s = A | B | @as(\"c\") C
type more = A | B | @as(\"c\") C | D
type n = @as(1) First | @as(2) Second
@unboxed type text = Text(string) | @as(\"known\") Known
@unboxed type any = Int(int) | String(string) | Bool(bool) | @as(null) Null
type p = One({a: int, b: string}) | Two(int)
type q = One({b: string, a: int}) | Two(int) | Three
type r = {a: int, b: string, c?: int}
type back = {b: string, a: int}
type part = {a: int}
type tags = [#a | #b]
type o = {\"a\": int, \"b\": string}
external throw: exn => 'a = \"%raise\"
external \\\"==\": ('a, 'a) => bool = \"%equal\"
external \\\"===\": ('a, 'a) => bool = \"%eq\"
let r: r = {a: 1, b: \"x\"}
let s: s = A
";

fn library() -> Library {
    let far = format!(
        "{TYPES}module Priv: {{\n  type t = private int\n  let v: t\n}} = {{\n  type t = int\n  let v = 1\n}}\n"
    );
    let mut units: Vec<(&str, String)> = runtime().into_iter().collect();
    units.push(("Far", far));
    let units: Vec<(&str, &str)> = units.iter().map(|(name, text)| (*name, &**text)).collect();
    Library::new(&units)
}

/// Below `open Far`.
const PLACES: &[&str] = &[
    // Numbers, written and read.
    "let x = (1 :> float)\nlet y = ((1 :> float), [(2 :> float)], (-3 :> float))\nlet f = (x: int) => (x :> float)",
    "external add: (float, float) => float = \"%addfloat\"\nlet f = (x: int) => add((x :> float), 1.5)\nlet g = add((1 :> float), (2 :> float))",
    "let f = (x: int) => switch (x :> float) { | 1. => 1 | 2.5 => 2 | _ => 3 }",
    "let f = (x: i) => ((x :> int), (x :> float))",
    // Variants and what they are at run time.
    "let f = (x: s) => (x :> string)\nlet y = (B :> string)\nlet z = (C :> string)",
    "let f = (x: n) => (x :> int)\nlet y = (First :> int)",
    "let f = (x: s) => switch (x :> string) { | \"A\" => 1 | \"c\" => 2 | _ => 3 }",
    "let f = (x: s) => switch (x :> more) { | A => 1 | B => 2 | C => 3 | D => 4 }",
    "let f = (x: string) => switch (x :> text) { | Known => 1 | Text(t) => { ignore(t); 2 } }\nlet g = (x: text) => (x :> string)\nlet y = (\"known\" :> text)",
    "let f = (x: int) => (x :> any)\nlet g = x => switch (x :> any) { | Int(n) => n | String(_) => 1 | Bool(true) => 2 | Bool(false) => 3 | Null => 4 }\nlet h = g((\"x\" :> any))",
    "let f = (x: p) => switch (x :> q) { | One({a, b}) => (a, b) | Two(n) => (n, \"\") | Three => (0, \"\") }\nlet g = switch (One({a: 1, b: \"x\"}) :> q) { | One({b}) => b | _ => \"\" }",
    // Records: written, read, set apart, and spread.
    "let f = (x: r) => (x :> part).a\nlet g = ({a: 1, b: \"x\"}: r)\nlet h = (g :> part)",
    "let f = (x: r) => { let {a}: part = (x :> part); a }\nlet g = (x: r) => {...(x :> part), a: 2}",
    "let f = (x: back) => (x :> part)\nlet y = ({b: \"x\", a: 1} :> part)\nlet z = ({b: \"x\", a: 1} :> part).a",
    "let f = (x: list<r>) => (x :> list<part>)\nlet g = (x: option<r>) => switch (x :> option<part>) { | Some({a}) => a | None => 0 }",
    "type opt = {a?: int, b?: string}\ntype more_ = {a?: int, b?: string, c: int}\nlet f = (x: more_) => { let y = (x :> opt); (y.a, y.b) }\nlet g = switch ({a: 1, b: \"x\", c: 2} :> opt) { | {a: 1, b} => b | {?b} => switch b { | Some(b) => b | None => \"\" } }",
    // Rows and objects.
    "let f = (x: [#a]) => (x :> tags)\nlet g = (x: tags) => switch (x :> [#a | #b | #c]) { | #a => 1 | #b => 2 | #c => 3 }",
    "let f = (x: tags) => (x :> string)\nlet g = (#a :> [#a | #b])\nlet h = (x: [#1 | #2]) => (x :> int)",
    "let f = x => (x :> [> #a | #b])\nlet g = (x: [< #a | #b]) => (x :> [#a | #b | #c])",
    "let f = (x: o) => (x :> {\"a\": int})[\"a\"]\nlet g = ({\"a\": 1, \"b\": \"x\"} :> {\"a\": int})",
    "let f = (x: Priv.t) => (x :> int)\nlet y = (Priv.v :> int)",
    // Whatever the lowering asks a type for: an operator, `Some`, a body, a callee.
    "external plus: ('a, 'a) => 'a = \"%add\"\nlet f = (x: int) => plus((x :> float), 1.5)\nlet g = (x: s) => plus((x :> string), \"a\")",
    "@unboxed type wide = N(int) | @as(undefined) U\nlet f = (x: int) => Some((x :> wide))\nlet g = (x: int) => (Some(x) :> option<wide>)",
    "type pun = private unit\nlet f = (x: pun) => (x :> unit)\nlet g = (h: unit => int, x: pun) => (h :> pun => int)(x)",
    "external id: int => int = \"%identity\"\nlet f = x => (id :> int => float)(x)\nlet g = (id :> int => float)",
    // Around and below every other form.
    "let f = (x: s) => ((x :> more) :> string)\nlet g = x => (x: s :> more)\nlet h = (x: s): more => (x :> more)",
    "let f = (c, x: s) => ((c ? x : A) :> string)\nlet g = (x: s) => (switch x { | A => B | _ => A } :> string)\nlet h = (x: s) => ({ let y = x; y } :> string)\nlet i = (x: s) => ({ ignore(x); x } :> string)",
    "let f = async (p: promise<s>) => (await p :> string)\nlet g = async (p: promise<s>) => await (p :> promise<string>)",
    "let f = (%raw(\"1\") :> int)\nlet g = (%raw(\"(x) => x\"): int => int)\nlet h = (g :> int => float)(1)",
    "let f = (g: s => int) => (x: s) => (g :> s => float)(x)\nlet h = (g: (~a: string, ~b: int=?) => s) => (g :> (~a: string, ~b: int=?) => string)(~a=\"x\")",
    "let id = x => x\nlet f = (x: s) => id((x :> string))\nlet g = (~a: string, ~b: option<string>=?) => (a, b)\nlet h = (x: s) => g(~a=(x :> string), ~b=(x :> string))\nlet i = (x: option<s>) => g(~a=\"\", ~b=?(x :> option<string>))",
    "let f = (x: s, g) => (x :> string)->g\nlet h = (x: s, g) => (x->g :> string)",
    "let f = ((() => A) :> unit => string)\nlet g = f()\nlet h = ((x: more) => { ignore(x); A } :> s => string)",
    "let f = (x: s) => `a${(x :> string)}b`\nlet g = (x: s) => [\"\", ...([(x :> string)] :> array<string>)]\nlet h = (x: bool) => assert((x :> bool))",
    "let f = (x: s) => { let y = (x :> string); y }\nlet g = (x: s) => { let rec h = n => n > 0 ? h(n + -1) : (x :> string); h(3) }",
    "let f = (x: s, y: string) => (x :> string) == y\nlet g = (x: s) => (x :> string) === \"A\"\nlet h = (x: i, y: i) => (x :> int) < (y :> int)",
    "exception E(string)\nlet f = (x: s) => try { throw(E((x :> string))) } catch { | E(y) => (y :> string) }",
    "@a let f = (x: s) => @b (@c x :> string)\n@inline let c = (1 :> float)\nlet d = c",
    "module M = { type t = Far.s\nlet v = ((A: t) :> t) }\nlet f = (M.v :> string)\nmodule N = { let g = (x: M.t) => (x :> more) }",
    "let f: s => string = x => (x :> string)\nlet x: ref<float> = {contents: (1 :> float)}\nlet g = () => x.contents = (2 :> float)",
];

#[test]
fn a_coercion_compiles_as_todays() {
    compile_as_todays(&library(), &[&["Pervasives", "Far"]], PLACES);
}

/// Types the unit declares itself, and those it names of another.
#[test]
fn a_coercion_of_the_units_own_types_compiles_as_todays() {
    let mut texts = Vec::new();
    for text in PLACES {
        if !text.contains("Priv") && !text.contains("Far.") {
            texts.push(format!("{TYPES}{text}"));
        }
    }
    texts.push("let f = (x: Far.s) => (x :> Far.more)\nlet g = (x: Far.r) => (x :> Far.part)\nlet h = (x: Far.p) => (x :> Far.q)".into());
    let texts: Vec<&str> = texts.iter().map(|text| &**text).collect();
    compile_as_todays(&library(), &[&["Pervasives"]], &texts);
}

/// What an interface shows of a coerced value, and what GenType writes of one: the tags and
/// fields as in the target when it is written, by name when a value is published without an
/// interface.
#[test]
fn a_coerced_value_is_generated_as_todays() {
    let _alone = alone();
    let far = "@genType type s = A | B\n@genType type r = {z: int, b: string}\n@genType type part = {z: int}\n";
    let library = Library::new(&[("Far", far)]);
    let texts = [
        "@genType let f = (x: [#z]) => (x :> [#z | #b | #a])\n@genType let v = (#z :> [#z | #b | #a])",
        "@genType let v: [#z | #b | #a | #d] = ((#z: [#z | #b]) :> [#z | #b | #a | #d])",
        "@genType let v = ({\"z\": 1, \"b\": 2, \"a\": 3} :> {\"z\": int, \"b\": int})\n@genType let f = (x: {\"z\": int, \"b\": int, \"a\": int}) => (x :> {\"z\": int, \"b\": int})",
        "@genType let f = (x: Far.s) => (x :> string)\n@genType let g = (x: Far.r) => (x :> Far.part)\n@genType let x = (1 :> float)",
        "@genType type t = [#z | #b]\n@genType type u = [t | #a]\n@genType let f = (x: t) => (x :> u)\n@genType let g = (x: option<t>) => (x :> option<u>)",
        "let hidden = (x: [#z]) => (x :> [#z | #b])\n@genType let f = x => hidden(x)",
    ];
    annotated(&library, &gentyped(&[]), &texts, Road::New);
}

/// Reads, warnings and types of a unit with every warning on.
#[test]
fn a_coercion_warns_as_todays() {
    let library = library();
    let mut wrong = Vec::new();
    for text in [
        // The one use of an open, of a type, of a constructor and of a value.
        "open Far\nlet f = (x: [#a]) => (x :> tags)",
        "let f = () => {open Far\n(#a :> tags)}",
        "module M: {let v: string} = {\ntype t = A | B\nlet v = ((A: t) :> string)\n}",
        "module M: {let f: [#a] => int} = {\ntype t = [#a | #b]\nlet f = (x: [#a]) => {let _ = (x :> t); 1}\n}",
        "module M: {let v: float} = {\nlet unused = 1\nlet one = 1\nlet v = (one :> float)\n}",
        "module M: {let v: int} = {\ntype t = {a: int}\ntype u = {a: int, b: int}\nlet v = {let _ = ({a: 1, b: 2} :> t); 1}\n}",
        "let f = (x: int) => {ignore((x :> float)); 1}",
        "let f = (x: int) => {let y = (x :> float); 1}",
        "type t = {@deprecated(\"no\") a: int}\n@deprecated(\"no\") type u = {a: int}\nlet f = (x: t) => (x :> u)",
    ] {
        let options = options(
            CheckerChoice::Old,
            &["Pervasives"],
            "+a-40-41-42-44-45-48-70",
        );
        match both(&library.registry, options, false, text) {
            Ok(same) => println!("{:?} {:?}: {text}", same.road, same.answer),
            Err(difference) => wrong.push(difference),
        }
    }
    none_differs(&wrong);
}
