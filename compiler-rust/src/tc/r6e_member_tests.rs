//! Tests of R6e's step 5 (CHECKER_REWRITE 10.25, decisions 192 to 196): spreads in
//! records and variants, and inline records. Under `both` the driver compares the verdicts of the two checkers and
//! what they publish, whole; the answers written here are OCaml's.

use super::decl::PRIVATE;
use super::decl_oracle::{Library, NewSide, parsed, unit_of};
use super::r6e_tests::{Says, compiled};
use super::report_tests::new_reports;
use super::{Declined, Stop, steps};
use crate::cmi::persistent_env::ModuleRegistry;
use crate::driver::{CompilerOptions, compile_source_in_process};

/// What OCaml says of a program.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ocaml {
    Accepts,
    Refuses,
}
use Ocaml::{Accepts, Refuses};

const RECORD_SPREADS: &[(&str, Ocaml)] = &[
    // The field is an object too, and still no part of one.
    (
        "type o = {\"q\": int}\ntype b = {...o, x: {\"r\": int}}",
        Refuses,
    ),
    (
        "type o = {\"q\": int}\ntype b = A({...o, x: {\"r\": int}})",
        Refuses,
    ),
    (
        "type a = {x: int, y?: string}\ntype b = {...a, z: float}\nlet v = {x: 1, z: 1.}",
        Accepts,
    ),
    (
        "type a = {x: int}\ntype c = {y: int}\ntype b = {...a, ...c}\nlet v = {x: 1, y: 2}",
        Accepts,
    ),
    ("type a = {x: int}\ntype b = {...a}", Accepts),
    (
        "type a = {x: int}\ntype b = {z: int, ...a}\nlet f = v => (v.x, v.z)",
        Accepts,
    ),
    (
        "type a<'t> = {x: 't}\ntype b = {...a<int>, y: int}\nlet v = {x: 1, y: 1}",
        Accepts,
    ),
    (
        "type a<'t> = {x: 't}\ntype b<'u> = {...a<'u>, y: 'u}\nlet v = {x: 1, y: 1}",
        Accepts,
    ),
    (
        "type a<'t> = {x: 't}\ntype k = a<int>\ntype b = {...k}",
        Refuses,
    ),
    (
        "type a<'t> = {x: 't}\ntype k<'t> = a<'t>\ntype b = {...k<int>}\nlet v: b = {x: 1}",
        Accepts,
    ),
    (
        "type a<'t, 'u> = {x: 't, y: 'u}\ntype b<'u, 't> = {...a<'u, 't>}\nlet v: b<int, string> = {x: 1, y: \"\"}",
        Accepts,
    ),
    ("type a = {x: int}\ntype b = {...a, x: string}", Refuses),
    ("type a = {x: int}\ntype b = {...a, ...a}", Refuses),
    (
        "type a = {@as(\"y\") x: int, mutable m: int}\ntype b = {...a, z: int}\nlet f = v => { v.m = 1\nv.x }",
        Accepts,
    ),
    (
        "type a = {@as(\"y\") x: int}\ntype b = {...a, y: int}",
        Accepts,
    ),
    (
        "type a = {@deprecated(\"no\") x: int}\ntype b = {...a}\nlet f = (v: b) => v.x",
        Accepts,
    ),
    ("type o = {\"q\": int}\ntype b = {...o, x: int}", Refuses),
    ("type b = {...int, x: int}", Refuses),
    ("type b = {...nope, x: int}", Refuses),
    ("type rec a = {x: int} and b = {...a, y: int}", Refuses),
    (
        "type a = {x: int}\n@unboxed type b = {...a}\nlet v: b = {x: 1}",
        Accepts,
    ),
    (
        "type a = private {x: int}\ntype b = {...a}\nlet v: b = {x: 1}",
        Accepts,
    ),
    (
        "type a = {x: 't. 't => 't}\ntype b = {...a, y: int}\nlet v = {x: z => z, y: 1}",
        Accepts,
    ),
    (
        "type a<'t> = {f: 't, @as(\"0\") z: int}\ntype b = {...a<int>}",
        Accepts,
    ),
    (
        "type a = {@as(\"0\") x: int}\ntype b = {...a, @as(\"1\") y: int}\nlet v: b = {x: 1, y: 2}",
        Accepts,
    ),
    (
        "type a<'t> = {x: 't}\ntype b<'x> = {...a<int> as 'x}",
        Accepts,
    ),
    (
        "type a<'t, 'u> = {x: 't, y: 'u}\ntype k<'p, 'q> = a<'q, 'p>\ntype b = {...k<int, string>}\nlet v: b = {x: 1, y: \"\"}",
        Accepts,
    ),
    (
        "type a<'t, 'u> = {x: 't, y: 'u}\ntype k<'p, 'q> = a<'q, 'p>\ntype b = {...k<int, string>}\nlet v: b = {x: \"\", y: 1}",
        Refuses,
    ),
    (
        "type a<'t> = {x: 't} constraint 't = int\ntype b = {...a<int>}",
        Accepts,
    ),
    (
        "type a<'t, 'u> = {x: 't, y: 'u} constraint 't = 'u\ntype b = {...a<int, int>, z: int}\nlet v: b = {x: 1, y: 2, z: 3}",
        Accepts,
    ),
    (
        "type a<'t> = {x: 't} constraint 't = array<'p>\ntype b = {...a<array<int>>}",
        Refuses,
    ),
    (
        "type a<'t> = {x: [> #A] as 't}\ntype b<'u> = {...a<[#A]>}",
        Refuses,
    ),
    (
        "type o = {\"q\": int}\ntype b = {...o}\nlet f = (v: b) => v[\"q\"]",
        Accepts,
    ),
    (
        "type o = {\"q\": int}\ntype p = {\"r\": string}\ntype b = {...o, ...p}\nlet f = (v: b) => v[\"r\"]",
        Accepts,
    ),
    (
        "type o = {\"q\": int}\ntype a = {x: int}\ntype b = {...a, ...o}",
        Refuses,
    ),
    (
        "type o = {\"q\": int}\n@unboxed type b = {...o}\nlet f = (v: b) => v[\"q\"]",
        Accepts,
    ),
    ("type b = {...int}", Refuses),
    ("type b = {...array<int>}", Refuses),
    ("type b<'a> = {...'a}", Refuses),
    ("type rec a = {x: int} and b = {...a}", Refuses),
    ("type rec a = {\"q\": int} and b = {...a}", Refuses),
    (
        "type a = {x: int}\ntype rec b = {...a, n: c} and c = {...a, m: option<b>}\nlet rec v = {x: 1, n: {x: 2, m: None}}",
        Accepts,
    ),
    (
        "type a = {x: int}\ntype rec b = {...a, x2: c} and c = {x: int}",
        Accepts,
    ),
    (
        "type o = {\"q\": int}\ntype c<'t> = array<'t> constraint 't = int\ntype rec b = {...o} and d<'z> = c<'z>",
        Accepts,
    ),
    (
        "type c<'t> = array<'t> constraint 't = int\ntype rec b = {q: int} and d<'z> = c<'z>",
        Accepts,
    ),
    (
        "type a = {@as(\"0\") x: int}\ntype b = {...a}\ntype c = {...b, @as(\"1\") y: int}\nlet v: c = {x: 1, y: 2}",
        Accepts,
    ),
    (
        "type a = {@as(\"y\") x: int}\ntype b = {...a, @as(\"x\") y: int}\nlet v = {x: 1, y: 2}",
        Accepts,
    ),
    (
        "type a = {x: int}\ntype b = {@as(\"q\") y: int, @as(\"q\") z: int, ...a}",
        Refuses,
    ),
    (
        "type a = {x: int}\ntype b = {y: int, y: int, ...a}",
        Refuses,
    ),
    (
        "type a = {x: int}\ntype b = {...a, y?: 'a. 'a => 'a}\nlet v = {x: 1, y: z => z}",
        Refuses,
    ),
    (
        "type a<'t> = {x: 't, f: 'b. ('b, 't) => 't}\ntype b = {...a<int>, y: int}\nlet v = {x: 1, y: 1, f: (_, z) => z}",
        Accepts,
    ),
    (
        "type a<'t> = {x: 't, f: 'b. ('b, 't) => 't}\ntype b = {...a<int>, y: int}\nlet v = {x: 1, y: 1, f: (_, z) => z ++ \"\"}",
        Refuses,
    ),
    (
        "module M = {type t<'a> = {x: 'a, @as(\"k\") y: int}}\ntype b = {...M.t<int>, z: int}\nlet v = {x: 1, y: 2, z: 3}",
        Accepts,
    ),
    (
        "type a<'a> = {x: 'a}\ntype b<+'a> = {...a<'a>}\ntype c<-'a> = {...a<'a => int>}",
        Accepts,
    ),
    (
        "type a<'a> = {mutable x: 'a}\ntype b<+'a> = {...a<'a>}",
        Refuses,
    ),
    (
        "@deprecated(\"old\") type a = {x: int}\ntype b = {...a}\nlet v: b = {x: 1}",
        Accepts,
    ),
    (
        "@deprecated(\"old\") type o = {\"q\": int}\ntype b = {...o}",
        Accepts,
    ),
    (
        "type a = {x: int, y?: int}\ntype b = {...a}\nlet f = (v: b) => switch v { | {x, ?y} => (x, y) }\nlet g = (v: b) => {...v, x: 2}",
        Accepts,
    ),
    ("type a = {x: int}\ntype b = {...a} and c = {...a}", Accepts),
    ("type a = {x: int}\n@notUndefined type b = {...a}", Refuses),
    (
        "type a = {x: int}\ntype rec b = {...a} and c = {x: int}",
        Accepts,
    ),
    ("type rec b = {x: int, y: int} and c = {y: int}", Accepts),
    (
        "type rec c<'t> = array<'t> constraint 't = int\nand d = c<string>",
        Refuses,
    ),
    (
        "type o = {\"q\": int}\ntype rec c<'t> = array<'t> constraint 't = int\nand d = c<string>\nand b = {...o}",
        Accepts,
    ),
    (
        "type o = {\"q\": int}\ntype rec c<'t> = array<'t> constraint 't = int\nand d = {x: c<string>}\nand b = {...o}",
        Refuses,
    ),
    (
        "type a<'t> = {p?: 't, mutable q: [#A('t) | #B]}\ntype b = {...a<int>}\nlet g = (v: b) => v.q = #A(1)",
        Accepts,
    ),
    (
        "type a = {o: {\"m\": int}}\ntype b = {...a}\nlet f = (v: b): {\"m\": int} => v.o",
        Accepts,
    ),
];

const VARIANT_SPREADS: &[(&str, Ocaml)] = &[
    // The names clash, their values at run time do not.
    (
        "type a = | @as(\"p\") A\ntype b = | @as(\"q\") A\ntype c = | ...a | ...b",
        Refuses,
    ),
    ("type a = | @as(\"p\") A\ntype c = | ...a | A", Refuses),
    ("type a = | @as(\"p\") A\ntype c = | A | ...a", Refuses),
    (
        "type a = A | B(int)\ntype b = | ...a | C\nlet v: b = A\nlet w: b = B(1)\nlet f = (v: b) => switch v { | A => 0 | B(x) => x | C => 1 }",
        Accepts,
    ),
    (
        "type a = A\ntype c = C\ntype b = | ...a | ...c | D",
        Accepts,
    ),
    ("type a = A\ntype b = | ...a | A", Refuses),
    ("type a = A\ntype c = A\ntype b = | ...a | ...c", Refuses),
    ("type a = A\ntype b = | ...a | ...a", Refuses),
    ("type a<'t> = A('t)\ntype b = | ...a<int> | C", Refuses),
    ("type b = | ...int | C", Refuses),
    ("type b = | ...bool | C", Refuses),
    ("type b = | ...unit | C", Refuses),
    ("type b = | ...nope | C", Refuses),
    ("type b = | ...option<int> | C", Refuses),
    ("type a = {x: int}\ntype b = | ...a | C", Refuses),
    ("type rec a = A and b = | ...a | C", Refuses),
    ("type a = A\ntype k = a\ntype b = | ...k | C", Refuses),
    ("@unboxed type a = A(int)\ntype b = | ...a | C", Refuses),
    (
        "@unboxed type a = A(int)\n@unboxed type b = | ...a | C(string)\nlet v: b = A(1)",
        Accepts,
    ),
    ("@tag(\"k\") type a = A(int)\ntype b = | ...a | C", Refuses),
    (
        "@tag(\"k\") type a = A(int)\n@tag(\"k\") type b = | ...a | C(string)\nlet v: b = A(1)",
        Accepts,
    ),
    (
        "@tag(\"k\") type a = A(int)\n@tag(\"j\") type b = | ...a | C",
        Refuses,
    ),
    (
        "type a = | @as(1) A | @as(\"z\") B({x: int})\ntype b = | ...a | C\nlet v: b = A\nlet w: b = B({x: 1})",
        Accepts,
    ),
    (
        "type a = A({x: int})\ntype b = | ...a | C\nlet f = (v: b) => switch v { | A({x}) => x | C => 0 }",
        Accepts,
    ),
    (
        "type a = A({x: int})\ntype b = | ...a | C\nlet f = (v: a) => switch v { | A(r) => (A(r): b) }",
        Refuses,
    ),
    (
        "type rec a<_> = A: a<int>\ntype b = | ...a<int> | C",
        Refuses,
    ),
    (
        "type rec a = A: a\ntype b = | ...a | C\nlet v: b = A",
        Refuses,
    ),
    (
        "@deprecated(\"old\") type a = A\ntype b = | ...a | B",
        Accepts,
    ),
    (
        "type a = A | Z\ntype rec b = | ...a | B and c = | ...a | C",
        Accepts,
    ),
    ("type a = A\ntype rec b = | ...a | B and c = A", Accepts),
    ("type a = A\ntype rec c = A and b = | ...a | B", Accepts),
    (
        "module M = {type t = A(int) | B({x: string})}\ntype b = | ...M.t | C\nlet v: b = B({x: \"\"})\nlet f = (v: b) => switch v { | A(x) => x | B({x: _}) => 1 | C => 0 }",
        Accepts,
    ),
    (
        "type a = A\ntype b = | ...a\ntype c = | ...b | D\nlet v: c = A\nlet f = (v: c) => switch v { | A => 1 | D => 2 }",
        Accepts,
    ),
    (
        "type a = A({x: int, @as(\"q\") y: string})\ntype b = | ...a | B\ntype c = | ...b | C\nlet v: c = A({x: 1, y: \"\"})",
        Accepts,
    ),
    (
        "type r = {q: int}\ntype a = A({...r, x: int})\ntype b = | ...a | B\nlet v: b = A({x: 1, q: 1})",
        Accepts,
    ),
    ("type rec a = A('x): a\ntype b = | ...a | B", Accepts),
    (
        "type a = | @deprecated(\"no\") A | Z\ntype b = | ...a | B\nlet v: b = A",
        Accepts,
    ),
    (
        "type a = | @as(1) A | Z\ntype b = | ...a | @as(1) B",
        Refuses,
    ),
    (
        "type a = | @as(1) A | Z\n@unboxed type b = | ...a | B(int)",
        Refuses,
    ),
    (
        "@unboxed type a = A(int) | S(string)\n@unboxed type b = | ...a | F(float)",
        Refuses,
    ),
    (
        "@unboxed type a = A(int) | S(string)\n@unboxed type b = | ...a | F(bool)\nlet f = (v: b) => switch v { | A(_) => 1 | S(_) => 2 | F(_) => 3 }",
        Accepts,
    ),
    (
        "type a = A\ntype b<'x> = | ...a | B('x)\nlet v: b<int> = A",
        Accepts,
    ),
    (
        "type a = A\ntype rec b = | ...a | B(b)\nlet rec f = (v: b) => switch v { | A => 1 | B(x) => f(x) }",
        Accepts,
    ),
    (
        "type a = A\ntype b = | ...a | B\ntype a = Q\nlet v: b = A",
        Refuses,
    ),
    (
        "type a = A | B\ntype b = | ...a\n@immediate type c = | ...a",
        Accepts,
    ),
    ("type a = A\ntype b = | @foo ...a | B", Accepts),
    ("type a = A\n@notUndefined type b = | ...a | B", Refuses),
    (
        "type a<'t> = A constraint 't = int\ntype b = | ...a<string>",
        Refuses,
    ),
    ("type a = A\ntype a = | ...a | B\nlet v: a = A", Refuses),
    ("type a = A\ntype rec a = | ...a | B", Refuses),
    (
        "type a = | @as(1) A | @as(null) N\ntype b = | ...a | B\nlet v = [(A: b), N, B]\nlet f = (v: b) => switch v { | A => 1 | N => 2 | B => 3 }",
        Accepts,
    ),
    (
        "type rec a = A(b) and b = B(a) | N\ntype c = | ...a | ...b\nlet v: c = A(B(A(N)))",
        Accepts,
    ),
    ("type b = | ...unknown | C", Accepts),
    (
        "type rec b = | ...unknown | B and c = | ...unknown | C",
        Accepts,
    ),
    ("type b = | ...exn | C", Refuses),
    (
        "type a = | @tag(\"k\") A({x: int}) | B\ntype b = | ...a | C\nlet v: b = A({x: 1})",
        Accepts,
    ),
    (
        "type a = | @as(1) A\ntype c = | @as(1) D\ntype b = | ...a | ...c",
        Refuses,
    ),
    (
        "type a = A({x: int, y?: string})\ntype b = | ...a | C\nlet v: b = A({x: 1})\nlet f = (v: b) => switch v { | A(r) => A({...r, x: 2}) | C => C }\nlet g = (v: b) => switch v { | A(r) => r.x | C => 0 }",
        Accepts,
    ),
    (
        "type a = | @as(\"x\") A | B(int)\ntype b = | ...a | C\ntype c = | ...b | @as(\"x\") D",
        Refuses,
    ),
    (
        "type a = A | B\ntype b = | Z(int) | ...a | C\nlet v = [Z(1), A, B, C]\nlet f = (v: b) => switch v { | Z(x) => x | A => 1 | B => 2 | C => 3 }",
        Accepts,
    ),
    (
        "type a = A(int, string)\ntype b = | ...a | C\nlet v: b = A(1)",
        Refuses,
    ),
    (
        "type a = A(int)\ntype b = | ...a | C\nlet v: b = A(\"\")",
        Refuses,
    ),
    (
        "type a = A({mutable x: int})\ntype b = | ...a | C\nlet f = (v: b) => switch v { | A(r) => r.x = 1 | C => () }",
        Accepts,
    ),
    (
        "type a = A({x: int})\ntype b = | ...a | C\nlet f = (v: b) => switch v { | A(r) => r | C => assert(false) }",
        Refuses,
    ),
    (
        "type a = | @tag(\"k\") A({k: int})\ntype b = | ...a | C",
        Refuses,
    ),
    (
        "@tag(\"k\") type a = A({x: int})\n@tag(\"k\") type b = | ...a | C({k: int})",
        Refuses,
    ),
];

const INLINE_RECORDS: &[(&str, Ocaml)] = &[
    // An unboxed one is its field, and no block around it.
    (
        "@unboxed type rec t = A({x: t})\nlet rec v = A({x: v})",
        Refuses,
    ),
    ("type rec t = A({x: t})\nlet rec v = A({x: v})", Accepts),
    (
        "type r = {x: int}\n@unboxed type t = A({x: int})\nlet f = v => switch v { | A({...r as rest}) => rest }",
        Refuses,
    ),
    // A field of a private type can be written.
    (
        "type t = private A({mutable x: int})\nlet f = (v: t) => switch v { | A(r) => r.x = 2 }",
        Accepts,
    ),
    // A type written below an alternative.
    (
        "type t = A({x: int}) | B({x: int})\nlet f = v => switch v { | A((_: _) | _) => 1 | B(_) => 2 }",
        Refuses,
    ),
    (
        "type t = A({x: int})\nlet f = v => switch v { | A(_ | (_: _)) => 1 }",
        Refuses,
    ),
    // An argument of any type is no record.
    (
        "type t = A({x: int})\nexternal z: unit => 'a = \"z\"\nlet v = A(z())",
        Refuses,
    ),
    (
        "type t = A({x: int})\nexternal z: 'a = \"z\"\nlet v = A(z)",
        Refuses,
    ),
    // The constraints of a type that a field names.
    (
        "type c<'t> = array<'t> constraint 't = int\ntype t = A({x: c<string>})",
        Refuses,
    ),
    (
        "type c<'t> = array<'t> constraint 't = int\ntype rec t = A({x: c<string>}) and u = B",
        Refuses,
    ),
    (
        "type rec c<'t> = array<'t> constraint 't = int\nand t = A({x: c<string>})",
        Refuses,
    ),
    (
        "type rec c<'t> = array<'t> constraint 't = int\nand t = A({y: int, x: c<int>})",
        Accepts,
    ),
    (
        "type o = {\"q\": int}\n@immediate @unboxed type t = {...o}",
        Refuses,
    ),
    (
        "type t<'a> = A({x: 'a}) constraint 'a = int\nlet f = v => switch v { | A({x}) => x }\nlet g = (v: t<int>) => switch v { | A(r) => r.x }",
        Accepts,
    ),
    (
        "type t<'a, 'b> = A({x: 'a, y: 'b}) constraint 'a = array<'b>\nlet v = A({x: [1], y: 1})\nlet f = v => switch v { | A(r) => (r.x, r.y) }",
        Accepts,
    ),
    (
        "type t<'a, 'b> = A({x: 'b}) | C({y: 'a}) constraint 'a = array<'b>\nlet v = A({x: 1})\nlet w = C({y: [1]})\nlet z = [v, w]",
        Accepts,
    ),
    (
        "type t<'a> = A({x: 'a}) constraint 'a = int\nlet v = A({x: \"\"})",
        Refuses,
    ),
    (
        "type t = A({mutable a: int, b?: string}) | B\nlet x = A({a: 1})\nlet y = A({a: 1, b: \"s\"})",
        Accepts,
    ),
    (
        "type t = A({mutable a: int, b?: string}) | B\nlet f = x => switch x { | A({a}) => a | B => 0 }",
        Accepts,
    ),
    (
        "type t = A({mutable a: int, b?: string}) | B\nlet f = x => switch x { | A(r) => r.a | B => 0 }",
        Accepts,
    ),
    (
        "type t = A({mutable a: int, b?: string}) | B\nlet f = x => switch x { | A(r) => r.a = 2 | B => () }",
        Accepts,
    ),
    (
        "type t = A({mutable a: int, b?: string}) | B\nlet f = x => switch x { | A(r) => A(r) | B => B }",
        Accepts,
    ),
    (
        "type t = A({mutable a: int, b?: string}) | B\nlet f = x => switch x { | A(r) => A({...r, a: 1}) | B => B }",
        Accepts,
    ),
    (
        "type t = A({mutable a: int, b?: string}) | B\nlet f = x => switch x { | A(r) => [r] | B => [] }",
        Refuses,
    ),
    (
        "type t = A({mutable a: int, b?: string}) | B\nlet f = x => switch x { | A(r) => r | B => assert(false) }",
        Refuses,
    ),
    (
        "type t = A({mutable a: int, b?: string}) | B\nlet f = x => switch x { | A(r) => { let s = r\ns.a } | B => 0 }",
        Refuses,
    ),
    // An annotation below an alias or in one side of an or-pattern counts too.
    (
        "type t = A({x: int})\nlet f = v => switch v {| A(({x: _}: _) as r) => r.x}",
        Refuses,
    ),
    (
        "type t = A({x: int})\nlet f = v => switch v {| A(({x}: _)) => x}",
        Refuses,
    ),
    (
        "type t = A({x: int})\nlet f = v => switch v {| A((_: _) as r) => r.x}",
        Refuses,
    ),
    (
        "type t = A({x: int}) | B\nlet f = v => switch v {| A((({x: 1}: _) | {x: _}) as r) => r.x | B => 0}",
        Refuses,
    ),
    (
        "type t = A({x: int})\nlet f = v => switch v {| A({x: _} as r) => r.x}",
        Accepts,
    ),
    (
        "type t = A({mutable a: int, b?: string}) | B\nlet f = x => switch x { | A((r: _)) => 1 | B => 0 }",
        Refuses,
    ),
    (
        "type t = A({mutable a: int, b?: string}) | B\nlet f = x => switch x { | A(r) => (r :> {\"a\": int}) | B => assert(false) }",
        Refuses,
    ),
    (
        "type t = A({mutable a: int, b?: string}) | B\nlet f = x => switch x { | A({a} as r) => (a, r.a) | B => (0, 0) }",
        Accepts,
    ),
    (
        "type t = A({mutable a: int, b?: string}) | B\nlet f = x => A(x)",
        Refuses,
    ),
    (
        "type t = A({mutable a: int, b?: string}) | B\nlet x = A(1)",
        Refuses,
    ),
    (
        "type t = A({mutable a: int, b?: string}) | B\nlet x = A",
        Refuses,
    ),
    (
        "type t = A({mutable a: int, b?: string}) | B\nlet x = A({a: \"s\"})",
        Refuses,
    ),
    (
        "type t = A({mutable a: int, b?: string}) | B\nlet x = A({b: \"s\"})",
        Refuses,
    ),
    (
        "type t = A({mutable a: int, b?: string}) | B\nlet x = A({a: 1, c: 1})",
        Refuses,
    ),
    (
        "type t = A({mutable a: int, b?: string}) | B\nlet x = {a: 1}",
        Refuses,
    ),
    (
        "type t = A({mutable a: int, b?: string}) | B\nlet f = r => r.a",
        Refuses,
    ),
    (
        "type t<'a> = A({x: 'a, y: array<'a>})\nlet v = A({x: 1, y: [2]})\nlet w: t<string> = A({x: \"\", y: []})",
        Accepts,
    ),
    (
        "type t<'a, 'b> = A({x: 'b}) | B('a)\nlet f = v => switch v { | A({x}) => x | B(_) => 1 }",
        Accepts,
    ),
    (
        "type rec t = A({next: t, v: int}) | E\nlet rec len = x => switch x { | A({next}) => len(next) | E => 0 }",
        Accepts,
    ),
    ("type t = A({x: int, x: int})", Refuses),
    (
        "type t = A({@as(\"y\") x: int})\nlet v = A({x: 1})",
        Accepts,
    ),
    (
        "type t = private A({x: int})\nlet f = v => switch v { | A({x}) => x }",
        Accepts,
    ),
    ("type t = private A({x: int})\nlet v = A({x: 1})", Refuses),
    (
        "@unboxed type t = A({x: int})\nlet v = A({x: 1})\nlet f = v => switch v { | A({x}) => x }",
        Accepts,
    ),
    (
        "@unboxed type t = A({x: int}) | B(string)\nlet v = A({x: 1})",
        Accepts,
    ),
    (
        "@tag(\"k\") type t = A({x: int}) | C({x: string})\nlet f = v => switch v { | A({x}) => x | C(_) => 0 }",
        Accepts,
    ),
    ("@tag(\"x\") type t = A({x: int}) | B(int)", Refuses),
    ("@immediate type t = A | B({})", Refuses),
    ("type t = A | B({})\n@immediate type u = t", Refuses),
    ("type t = B | A({\"A\": int})", Accepts),
    ("type t = A({@as(\"A\") x: int})", Refuses),
    ("type t = A({@as(\"TAG\") x: int})", Accepts),
    ("@tag(\"k\") type t = A({k: int})", Refuses),
    ("@tag(\"k\") type t = A({@as(\"z\") k: int})", Accepts),
    ("type t = | @tag(\"k\") A({k: int}) | B", Refuses),
    (
        "@tag(\"k\") type a = A({x: int})\n@tag(\"k\") type b = | ...a | B({@as(\"k\") y: int})",
        Refuses,
    ),
    (
        "type t = A({x: int}) and u = B({@as(\"B\") x: int}) and v = {y: int}",
        Refuses,
    ),
    (
        "@tag(\"k\") type t = A({x: int}) and u = B({@as(\"B\") x: int})",
        Refuses,
    ),
    ("@unboxed type t = A({@as(\"A\") x: int})", Refuses),
    ("type t = A(int) | @as(\"x\") B({x: int})", Accepts),
    ("type t = A({@as(\"B\") x: int}) | B", Accepts),
    ("type a = {@as(\"A\") x: int}\ntype t = A({...a})", Refuses),
    (
        "type t = {a: int} and u = A({a: int}) | C({@as(\"C\") c: int, @as(\"C\") d: int})",
        Refuses,
    ),
    (
        "type rec t<_> = A({x: int}): t<int> | C({f: 'a, g: 'a => int}): t<string>\nlet v = A({x: 1})\nlet w = C({f: 1, g: x => x})",
        Accepts,
    ),
    (
        "type t<'a> = A({x: 'a}) constraint 'a = int\nlet v = A({x: 1})",
        Accepts,
    ),
    (
        "type t = {x: {y: int}}\nlet v = {x: {y: 1}}\nlet f = v => v.x.y",
        Accepts,
    ),
    (
        "type t = {x: {y: int, z: {w: string}}}\nlet v = {x: {y: 1, z: {w: \"\"}}}",
        Accepts,
    ),
    (
        "exception E({x: int})\nlet v = E({x: 1})\nlet f = v => switch v { | E({x}) => x | _ => 0 }",
        Accepts,
    ),
    (
        "module M = {type t = A({x: int}) | B}\nmodule N = M\nlet f = (v: M.t) => switch v { | A(r) => N.A(r) | B => N.B }",
        Accepts,
    ),
    (
        "type r = {a: int, b: string}\ntype t = A({...r, c: int}) | B\nlet v = A({a: 1, b: \"\", c: 2})\nlet f = v => switch v { | A({b}) => b | B => \"\" }",
        Accepts,
    ),
    (
        "type o = {\"a\": int}\ntype t = A({...o})\nlet f = v => switch v { | A(o) => o[\"a\"] }",
        Accepts,
    ),
    ("type o = {\"a\": int}\ntype t = A({...o, c: int})", Refuses),
    (
        "type t<'a> = A({x: 'a}) constraint 'a = [> #X]\nlet v = A({x: #X})\nlet f = v => switch v { | A({x}) => x }",
        Accepts,
    ),
    (
        "type t = A({x: 'a. 'a => 'a})\nlet v = A({x: y => y})\nlet f = v => switch v { | A({x}) => (x(1), x(\"\")) }",
        Accepts,
    ),
    (
        "type t<'a> = A({mutable x: 'a}) | B\nlet f = (v, y) => switch v { | A(r) => r.x = y | B => () }",
        Accepts,
    ),
    (
        "type t = A({x: int}) | B({x: string})\nlet f = v => switch v { | A(r) => r.x | B(r) => switch r.x { | \"a\" => 1 | _ => 0 } }",
        Accepts,
    ),
    (
        "type t = A({x: int})\ntype u = t = A({x: int})\nlet f = (v: t) => switch v { | A(r) => (A(r): u) }",
        Accepts,
    ),
    (
        "type t = A({x: int})\nlet f = v => switch v { | A(r) => { let g = () => r.x\ng() } }",
        Accepts,
    ),
    (
        "type t = A({x: int, y: int}) | B({x: int, y: int})\nlet f = v => switch v { | A(r) => B({...r, x: 1}) | B(_) => v }",
        Refuses,
    ),
    (
        "type t = A({x: int, y: int})\nlet f = v => switch v { | A(r) => { let {x} = r\nx } }",
        Refuses,
    ),
    (
        "type t = A({x: int})\nlet f = v => switch v { | A(r) => switch r { | {x} => x } }",
        Refuses,
    ),
    (
        "exception E({x: int})\nlet f = v => try v() catch { | E(r) => r.x }\nlet g = v => switch v { | E(r) => E(r) | e => e }",
        Accepts,
    ),
    (
        "type t = A({x: int}) | B\nlet f = v => switch v { | A(_ as r) => r.x | B => 0 }",
        Accepts,
    ),
    (
        "type t = A({x: int}) | B\nlet f = v => switch v { | A({x: 1}) => 1 | B => 0 }",
        Accepts,
    ),
    (
        "type rec t = A({x: u}) and u = {v: t}\nlet rec z = A({x: {v: z}})",
        Accepts,
    ),
    (
        "type t = A({x?: int})\nlet v = A({})\nlet f = v => switch v { | A({?x}) => x }",
        Accepts,
    ),
    ("type t<'a> = A({x: 'a, y: 'b. 'b => 'a})", Accepts),
    ("type r = {a: int}\ntype t = A({...r, a: int})", Accepts),
    (
        "type r = {a: int}\ntype t = A({...r, a: string})\nlet v = A({a: 1})",
        Refuses,
    ),
    (
        "type r = {a: int}\ntype t = A({...r, a: string})\nlet v = A({a: \"s\"})",
        Refuses,
    ),
    (
        "type r<'a> = {a: 'a}\ntype t<'b> = A({...r<'b>, b: 'b}) | C(r<'b>)\nlet v = A({a: 1, b: 2})",
        Accepts,
    ),
    (
        "type r<'a> = {a: 'a, mutable m: int}\ntype rec t<_> = A({...r<'x>, f: 'x => int}): t<int> | B\nlet v = A({a: \"\", m: 2, f: _ => 1})",
        Accepts,
    ),
    (
        "type t<'a> = A({mutable x: 'a}) | B\nlet v = B\nlet w = (v: t<int>)\nlet z = (v: t<string>)",
        Accepts,
    ),
    ("type t<+'a> = A({mutable x: 'a}) | B", Refuses),
    ("type t<+'a> = A({x: 'a}) | B", Accepts),
    ("type rec t<+'a> = A({mutable x: 'a}): t<'a>", Refuses),
    ("type rec t<+'a> = A({x: 'a}): t<'a>", Accepts),
    (
        "type u<'a> constraint 'a = int\ntype t = A({x: u<string>})",
        Refuses,
    ),
    (
        "@unboxed type t = A({x: option<int>})\nlet v = Some(A({x: None}))",
        Accepts,
    ),
    (
        "@unboxed type t = A({x: int, y: int}) | B(string)\nlet v = Some(A({x: 1, y: 2}))",
        Accepts,
    ),
    (
        "@unboxed type t = A({mutable x: int})\nlet v = A({x: 1})",
        Accepts,
    ),
    (
        "type t = A({x: int, y: int})\nlet f = (A({x})) => x\nlet A({y}) = A({x: 1, y: 2})",
        Accepts,
    ),
    (
        "type t = A({x: int}) | B\nlet f = v => switch v { | A(_) => 1 | B => 0 }\nlet g = v => switch v { | A({x: 1}) => 1 }",
        Accepts,
    ),
    ("type t = A({\"x\": int})", Accepts),
    (
        "type t = A({@as(\"0\") x: int, @as(\"1\") y: int})\nlet v = A({x: 1, y: 2})\nlet f = v => switch v { | A({y}) => y }",
        Accepts,
    ),
    (
        "type option<'a> = Mine('a)\ntype t = A({x?: int})\nlet v = A({x: Mine(3)})\nlet u = A({x: 3})",
        Refuses,
    ),
    (
        "exception E({x: int})\nexception F = E\nlet g = v => switch v { | E(r) => F(r) | e => e }",
        Refuses,
    ),
    (
        "exception E({x: int})\nexception F = E\nlet g = F({x: 1})\nlet f = v => switch v { | F({x}) => x | _ => 0 }",
        Accepts,
    ),
    (
        "module M = {exception E({x: int})}\nmodule N = M\nlet g = v => switch v { | M.E(r) => N.E(r) | e => e }",
        Accepts,
    ),
    ("exception E({mutable x: int, x: int})", Refuses),
    ("exception E({x: 'a})", Refuses),
    (
        "type t = A({x: int, y: int})\nlet f = (A(r)) => {...r, x: 1}",
        Refuses,
    ),
    (
        "type t = A({x: int, y: int})\nlet f = v => switch v { | A(r) => { let A(s) = A({...r, x: 1})\ns.y } }",
        Accepts,
    ),
    (
        "type t = A({x: int}) | B\nlet f = v => switch v { | A({x}) | A({x: _} as _r) => 1 | B => 0 }",
        Refuses,
    ),
    (
        "external f: {x: int, y: string} => int = \"f\"\nlet v = f({x: 1, y: \"\"})",
        Accepts,
    ),
    (
        "type t = {a: array<{b: int}>, c: {d: string}}\nlet v = {a: [{b: 1}], c: {d: \"\"}}",
        Accepts,
    ),
];

fn answers(registry: &ModuleRegistry, programs: &[(&str, Ocaml)]) {
    for (text, ocaml) in programs {
        let text = &format!("{text}\n");
        let says = match compiled(registry, text) {
            // A build leaves these to today's checker: the new one is asked alone.
            Says::Declined(Declined::ConstrainedRecursion) => {
                let mut side = NewSide::new();
                let (arena, structure) = parsed(text);
                let unit = unit_of(&arena, &structure);
                let walked = side.worker.walk(&unit, &mut side.units);
                let expected = match ocaml {
                    Accepts => Ok(()),
                    Refuses => Err(Stop::Error),
                };
                assert_eq!(walked, expected, "{text}");
                continue;
            }
            says => says,
        };
        let same = match ocaml {
            Accepts => matches!(says, Says::Accepted(_)),
            Refuses => matches!(says, Says::Refused(_)),
        };
        assert!(same, "expected {ocaml:?}: {text}\n{says:?}");
    }
}

#[test]
fn record_spreads_have_ocamls_answers() {
    answers(&ModuleRegistry::new(), RECORD_SPREADS);
}

#[test]
fn inline_records_have_ocamls_answers() {
    answers(&ModuleRegistry::new(), INLINE_RECORDS);
}

#[test]
fn variant_spreads_have_ocamls_answers() {
    answers(&ModuleRegistry::new(), VARIANT_SPREADS);
}

const DEP_VARIANTS: &str = r#"
@tag("k") type t = | @as("a") A({x: int, @as("q") y?: string}) | @as(2) B | @deprecated("no") C(int, array<string>)
module M = {
  type u = P | Q({mutable z: int})
}
type w = | ...M.u | W
@unboxed type n = N(int) | O({m: int})
type rec g = G(int): g | H
type p<'a> = PA('a)
"#;

/// A variant of another unit is spread, one with a spread of its own too.
#[test]
fn a_variant_of_another_unit_is_spread() {
    let registry = registry_of(DEP_VARIANTS);
    answers(
        &registry,
        &[
            (
                "@tag(\"k\") type b = | ...Dep.t | D\nlet v: b = A({x: 1})\nlet w: b = C(1, [\"\"])\nlet u = [B, D]",
                Accepts,
            ),
            ("type b = | ...Dep.t | D", Refuses),
            (
                "type b = | ...Dep.w | D\nlet f = (v: b) => switch v { | P => 0 | Q(r) => { r.z = 1\nr.z } | W | D => 1 }",
                Accepts,
            ),
            ("type b = | ...Dep.w | ...Dep.M.u", Refuses),
            (
                "@unboxed type b = | ...Dep.n | T(string)\nlet v: b = O({m: 1})",
                Accepts,
            ),
            ("@unboxed type b = | ...Dep.n | T(float)", Refuses),
            ("type b = | ...Dep.g | D\nlet v: b = H", Accepts),
            ("type b = | ...Dep.g | D\nlet v: b = G(1)", Refuses),
            ("type b = | ...Dep.g | D\nlet v: Dep.g = G(1)", Accepts),
            ("type b = | ...Dep.p<int> | D", Refuses),
            (
                "type b = | ...Dep.w | D\nlet f = (v: Dep.w) => switch v { | Q(r) => (Q(r): b) | _ => D }",
                Refuses,
            ),
            (
                "type b = | ...Dep.w | D\ntype c = | ...b | E\nlet v: c = Q({z: 1})",
                Accepts,
            ),
            ("type b = | ...Nope.w | D", Refuses),
            ("type rec b = | ...Dep.w | D and c = P", Accepts),
            ("type rec b = P and c = | ...Dep.w | D", Accepts),
        ],
    );
}

/// Warning 30 names the spread itself too, before the constructors it gives, and those
/// where they are written.
#[test]
fn a_constructor_of_a_spread_is_met_twice() {
    for (text, places) in [
        (
            "type rec b = | ...unknown | B and c = | ...unknown | C\n",
            &[
                "1:39-50 the constructor ...unknown is defined in both types b and c.",
                " the constructor Unknown is defined in both types b and c.",
            ][..],
        ),
        (
            "type a = A\ntype d = D\ntype rec b = | A | B\nand c = | ...a | C\nand e = | ...d | D2\nand f = | ...d | D3\n",
            &[
                "1:10 the constructor A is defined in both types b and c.",
                "6:9-14 the constructor ...d is defined in both types e and f.",
                "2:10 the constructor D is defined in both types e and f.",
            ][..],
        ),
        (
            "type a = A\ntype rec b = | ...a | B and c = A\n",
            &["2:33 the constructor A is defined in both types b and c."],
        ),
        (
            "type a = {x: int}\ntype rec b = {...a, y: int} and c = {x: int, y: int}\n",
            &["2:46-51 the label y is defined in both types b and c."],
        ),
    ] {
        assert_eq!(
            new_reports(&mut NewSide::new(), &[], text),
            places,
            "{text}"
        );
    }
}

/// The same with a variant of another unit: the place is there.
#[test]
fn a_constructor_of_a_spread_of_another_unit_is_met_twice() {
    let library = Library::new(&[("Dep", DEP_VARIANTS)]);
    let mut side = library.worker();
    let text = "type rec b = P and c = | ...Dep.w | D\n";
    let (arena, structure) = parsed(text);
    let unit = unit_of(&arena, &structure);
    let checked = side.worker.check_unit(&unit, &mut side.units);
    let checked = checked.expect("accepted");
    let reports = checked.report(&unit).expect("texts");
    let [report] = &reports[..] else {
        panic!("one warning: {reports:?}");
    };
    let message = report.warning.message();
    assert!(
        message.contains("constructor P is defined in both types b and c"),
        "{message}"
    );
    let place = report.elsewhere.expect("a place in another unit");
    let pools = &checked.scopes.units[place.unit as usize].segment.signature;
    let start = pools.locations[place.row as usize].start;
    assert_eq!(place.offsets.map(|[start, _]| start), Some(start.offset));
    let column = start.offset - start.beginning_of_line + 1;
    // The text of the unit starts with an empty line.
    assert_eq!((start.line, column), (4, 12));
}

/// `n` constructors spread, that spread again, `n` spreads of one constructor, and `n`
/// variants that each spread the one before; each constructor built and matched.
#[test]
fn variant_spreads_are_linear() {
    let wide = |n: usize| {
        let written: String = (0..n)
            .map(|at| format!("| C{at}(int, {{\"m\": int}})"))
            .collect();
        let cases: String = (0..n).map(|at| format!("| C{at}(x, _) => x")).collect();
        format!(
            "type a = {written}\ntype b = | ...a | X\ntype c = | ...b | Y\nlet f = (v: c) => switch v {{ {cases} | X | Y => 1 }}\n"
        )
    };
    let braces = |n: usize| {
        let written: String = (0..n).map(|at| format!("| C{at}({{x: int}})")).collect();
        format!("type a = {written}\ntype b = | ...a | X\ntype c = | ...b | Y\n")
    };
    let many = |n: usize| {
        let types: String = (0..n).map(|at| format!("type t{at} = C{at}\n")).collect();
        let spreads: String = (0..n).map(|at| format!("| ...t{at} ")).collect();
        format!("{types}type b = {spreads}\n")
    };
    let chain = |n: usize| {
        let types: String = (1..n)
            .map(|at| format!("type t{at} = | ...t{}\n", at - 1))
            .collect();
        format!("type t0 = A(int)\n{types}")
    };
    linear(
        &[
            ("spread constructors", &wide),
            ("spread inline records", &braces),
            ("many spread variants", &many),
            ("a chain of spread variants", &chain),
        ],
        400,
    );
}

/// OCaml takes the empty binder off the field of an object that is put through
/// arguments (compiler/ml/record_type_spread.ml:37), so it refuses the first two of
/// these, `{"m": int}` against itself, and stops with an assertion at the third
/// (compiler/ml/typecore.ml:2559). Today's checker takes it off too, but refuses
/// neither; the third is not asked of it.
#[test]
fn an_object_in_a_spread_record_stays_one() {
    const SPREAD: &str = "type a<'t> = {o: {\"m\": 't}}\ntype b = {...a<int>}\n";
    for text in [
        "let v: b = {o: {\"m\": 1}}",
        "let f = (v: b): {\"m\": int} => v.o",
        "let f = (v: b): int => v.o[\"m\"]",
    ] {
        let text = format!("{SPREAD}{text}\n");
        let (arena, structure) = parsed(&text);
        let mut side = NewSide::new();
        let checked = side
            .worker
            .check_unit(&unit_of(&arena, &structure), &mut side.units);
        assert!(checked.is_ok(), "{text}");
    }
}

/// Every kind of label, attribute and payload.
const DEP: &str = r#"
type r<'a> = {
  @as("k") x: 'a,
  @deprecated("no") y?: int,
  @deprecated({reason: "old", migrate: Dep.make()}) old: int,
  mutable z: array<'a>,
  /** what it is */
  w: string,
  @foo(1) @bar(true) @baz(("a", "b")) @qux(x) @quux({a: "b"}) v: 'b. 'b => 'a,
}
type again = {...r<int>, more: string}
type o = {"q": int}
type alias = r<int>
type p = private {x: int}
let make = () => 1
"#;

pub(super) fn registry_of(dep: &str) -> ModuleRegistry {
    let mut registry = ModuleRegistry::new();
    let options = CompilerOptions {
        nopervasives: true,
        ..Default::default()
    };
    let dep = compile_source_in_process(dep, "Dep.res", "Dep", &options, &registry, false, None);
    let unit = dep.expect("compiles").pers_struct.expect("published");
    let info = crate::cmi::persistent_env::InMemoryModuleInfo::new(
        "Dep.res".into(),
        true,
        Default::default(),
        false,
    );
    registry.register_module_arc("Dep", unit, info);
    registry
}

/// The labels of a record of another unit, and those it has by a spread itself.
#[test]
fn a_record_of_another_unit_is_spread() {
    let registry = registry_of(DEP);
    answers(
        &registry,
        &[
            ("type b = {...Dep.r<int>}", Accepts),
            (
                "type b<'x> = {a: 'x, ...Dep.r<'x>, c: int}\nlet f = (v: b<int>) => (v.x, v.a)",
                Accepts,
            ),
            ("type b = {...Dep.again}\nlet f = (v: b) => v.more", Accepts),
            (
                "type b = {...Dep.again}\ntype c = {...b, last: b}\nlet f = (v: c) => (v.last.x, v.x)",
                Accepts,
            ),
            ("type b = {...Dep.alias}", Refuses),
            ("type b = {...Dep.o}\nlet f = (v: b) => v[\"q\"]", Accepts),
            ("type b = {...Dep.o, x: int}", Refuses),
            ("type b = {...Dep.p}\nlet v: b = {x: 1}", Accepts),
            ("type b = {...Dep.r<int>, w: string}", Refuses),
            ("type b = {...Dep.r<int>, k: string}", Accepts),
        ],
    );
}

const DEP_INLINE: &str = r#"
type r<'a> = {inherited: 'a}
type t<'a, 'b> = A({x: 'b, mutable y: array<'a>, @as("k") @foo(1) z?: int}) | B | C('a) | D({...r<'b>, x: int})
@unboxed type u = U({n: int})
@unboxed type w = W({n: int, m: int}) | S(string)
exception E({x: int, @as("q") y: string})
exception F = E
type outer = {in_: {deep: int}}
module M = {type t = A({x: int})
  exception G({x: int})}
module N = M
let v = A({x: 1, y: [""]})
"#;

/// Constructors and exceptions of another unit with an inline record, also met through
/// two spellings of their module.
#[test]
fn inline_records_of_another_unit() {
    let registry = registry_of(DEP_INLINE);
    answers(
        &registry,
        &[
            (
                "let v = Dep.A({x: 1, y: [\"\"]})\nlet f = v => switch v { | Dep.A({x, ?z}) => (x, z) | _ => (1, None) }",
                Accepts,
            ),
            (
                "let v: Dep.t<string, int> = Dep.A({x: \"\", y: []})",
                Refuses,
            ),
            (
                "let f = v => switch v { | Dep.A(r) => r.y = [1] | Dep.D(r) => ignore((r.inherited, r.x)) | _ => () }\nand ignore = _ => ()",
                Refuses,
            ),
            (
                "let f = v => switch v { | Dep.A(r) => Dep.A({...r, x: 1}) | v => v }",
                Accepts,
            ),
            (
                "let f = v => switch v { | Dep.A(r) => [r] | _ => [] }",
                Refuses,
            ),
            (
                "let f = v => switch v { | Dep.D(r) => (r.inherited, r.x) | _ => (0, 0) }",
                Accepts,
            ),
            (
                "let f = v => switch v { | Dep.U({n}) => n }\nlet g = Dep.U({n: 1})\nlet h = v => switch v { | Dep.W(r) => r.m | Dep.S(_) => 0 }",
                Accepts,
            ),
            (
                "let f = v => switch v { | Dep.E(r) => r.x | Dep.F({y: \"\"}) => 1 | _ => 0 }\nlet v = Dep.F({x: 1, y: \"\"})",
                Accepts,
            ),
            (
                "let f = v => switch v { | Dep.E(r) => Dep.F(r) | v => v }",
                Refuses,
            ),
            (
                "exception H = Dep.E\nlet v = H({x: 1, y: \"\"})\nexception I = H",
                Accepts,
            ),
            ("let v: Dep.outer = {in_: {deep: 1}}", Accepts),
            (
                "let f = (v: Dep.M.t) => switch v { | Dep.M.A(r) => Dep.N.A(r) }",
                Accepts,
            ),
            (
                "let f = (v: Dep.N.t) => switch v { | A(r) => Dep.M.A(r) }",
                Accepts,
            ),
            (
                "let f = v => switch v { | Dep.M.G(r) => Dep.N.G(r) | v => v }\nlet g = v => switch v { | Dep.N.G(r) => Dep.M.G(r) | v => v }",
                Accepts,
            ),
        ],
    );
}

/// `n` constructors with an inline record, one of `n` fields, one of as many variables, and
/// `n` exceptions each rebound; each built and matched.
/// An untagged variant has one case for objects, whoever declares the type of it.
#[test]
fn an_object_type_of_another_unit_is_an_object() {
    let registry = registry_of("type o = {\"q\": int}\ntype k = o");
    answers(
        &registry,
        &[
            ("@unboxed type t = O(Dep.o) | S(string)", Accepts),
            ("@unboxed type t = O(Dep.o) | U(array<int>)", Accepts),
            ("@unboxed type t = O(Dep.o) | R({x: int})", Refuses),
            ("@unboxed type t = O(Dep.k) | P(Dep.o)", Refuses),
            // What the compiler does not see of an object, the type may say.
            ("@notUndefined type t = Dep.o", Accepts),
        ],
    );
}

/// The labels of another unit's record are filled between the constructors that are
/// being declared, when one of them spreads it.
#[test]
fn a_constructor_spreads_a_record_of_another_unit() {
    const DEP: &str = "type r<'a> = {a: 'a, f: 'a => int, @as(\"q\") g?: array<'a>}";
    for program in [
        "type t<'x> = B('x) | A({...Dep.r<int>, y: 'x}) | C(int)\nlet f = (v: t<string>) => switch v { | A({a, y}) => (a, y) | B(y) => (1, y) | C(a) => (a, \"\") }",
        "type t<+'x> = B('x) | A({...Dep.r<int>, y: 'x}) | C(int)",
        "type t<-'x> = B('x => int) | A({...Dep.r<int>, y: 'x => int}) | C(int)",
        "type rec t<'x> = B('x) | A({...Dep.r<t<int>>, y: 'x}) | C(int)",
        "type rec t<+'x> = B('x) | A({...Dep.r<int>, y: 'x}) | C(int) and u<+'x> = {t: t<'x>}",
        "type rec t = B(int): t | A({...Dep.r<int>, y: int}): t | C(int): t",
    ] {
        // Each fills them for itself.
        answers(&registry_of(DEP), &[(program, Accepts)]);
    }
}

/// A `let` of a constructor binds a value whose type is an inline record, which the unit
/// publishes as `t.A`. One of an exception is refused later, when it is lowered.
#[test]
fn a_value_of_an_inline_record_is_published() {
    answers(
        &ModuleRegistry::new(),
        &[
            ("type t = A({x: int})\nlet A(r) = A({x: 1})", Accepts),
            (
                "type t = A({x: int})\nlet A(r) = A({x: 1})\nlet y = r.x",
                Accepts,
            ),
            (
                "type t = A({x: int})\nlet f = () => {let A(r) = A({x: 1}); r.x}",
                Accepts,
            ),
            (
                "type t = A({x: int}) | B({x: int})\nlet A(r) | B(r) = A({x: 1})",
                Refuses,
            ),
            (
                "type t = A({x: int})\nmodule M = {let A(r) = A({x: 1})}",
                Accepts,
            ),
            (
                "type t = A({x: int})\nlet (A(r), z) = (A({x: 1}), 2)",
                Accepts,
            ),
            (
                "type t = A({x: int})\nlet A(_ as r) = A({x: 1})\nlet g = () => r.x",
                Accepts,
            ),
            (
                "type t = A({x: int})\nlet v = A({x: 1})\nlet A(r) = v\nlet w = A(r)",
                Accepts,
            ),
            (
                "type t<'a> = A({x: 'a, y: array<'a>})\nlet A(r) = A({x: 1, y: []})\nlet p: int = r.x",
                Accepts,
            ),
            (
                "@unboxed type t = A({x: int})\nlet A(r) = A({x: 1})",
                Accepts,
            ),
            ("type t<'a> = A({x: 'a})\nlet A(r) = A({x: None})", Accepts),
            // An exception at the top, or one constructor of two, can fail to match. OCaml
            // refuses such a pattern when it lowers it (compiler/ml/translmod.ml:534) and
            // accepts it here.
            (
                "exception E({c: int})\nlet f = v => switch v { | E(r) => r.c | _ => 0 }\nlet E(r) = E({c: 1})\nexception F = E\nlet F(s) = F({c: 2})",
                Accepts,
            ),
            (
                "module M = {exception E({c: int})\nlet E(r) = E({c: 1})}\nlet M.E(s) = M.E({c: 2})",
                Accepts,
            ),
            (
                "module M = {exception E({c: int})}\nmodule N = M\nlet N.E(s) = N.E({c: 2})",
                Accepts,
            ),
            (
                "module M = {exception E({c: int})}\nmodule N = M\nlet f = e => switch e { | N.E({c}) => c | _ => 0 }",
                Accepts,
            ),
            (
                "module M = {exception E({c: int})}\nmodule N = M\nlet f = e => switch e { | N.E({c}) => c }",
                Accepts,
            ),
            (
                "module M = {exception E({c: int})}\nmodule N = M\nlet f = e => switch e { | N.E(r) => r.c | M.E(_) => 1 | _ => 0 }",
                Accepts,
            ),
            (
                "type t = A({x: int}) | B({x: int})\nlet A(r) = A({x: 1})\nlet B(s) = B({x: 1})",
                Accepts,
            ),
        ],
    );
    let registry = registry_of(
        "type t<'a, 'b> = A({x: 'b, y: array<'a>, z: int})\nexception E({c: int})\nmodule M = {type t = A({m: int})\n exception G({g: string})}\nmodule N = M\n",
    );
    answers(
        &registry,
        &[
            ("let Dep.A(p) = Dep.A({x: \"\", y: [1], z: 1})", Accepts),
            (
                "let Dep.M.A(m) = Dep.M.A({m: 1})\nlet Dep.N.A(n) = Dep.N.A({m: 1})\nlet a = (Dep.N.A(m), Dep.M.A(n))",
                Accepts,
            ),
            (
                "let Dep.E(d) = Dep.E({c: 3})\nlet Dep.M.G(e) = Dep.M.G({g: \"\"})\nlet Dep.N.G(h) = Dep.N.G({g: \"\"})",
                Accepts,
            ),
            ("exception F = Dep.E\nlet F(d) = F({c: 3})", Accepts),
            (
                "type u = Dep.M.t = A({m: int})\nlet A(m) = A({m: 1})",
                Accepts,
            ),
        ],
    );
}

/// An object in a record that is spread with an argument is the object written out. OCaml
/// crashes or refuses at its first use (CHECKER_DEPARTURES, AC-1).
#[test]
fn an_object_of_a_spread_with_an_argument_is_used() {
    answers(
        &ModuleRegistry::new(),
        &[
            (
                "type r<'a> = {o: {\"m\": 'a}}\ntype t = {...r<int>}\nlet f = (v: t) => (v.o[\"m\"]: int)\nlet v: t = {o: {\"m\": 1}}",
                Accepts,
            ),
            (
                "type r<'a> = {o: {\"m\": 'a}}\ntype t<'b> = {...r<'b>, k: int}\nlet f = (v: t<int>) => (v.o[\"m\"]: int)",
                Accepts,
            ),
            (
                "type r<'a> = {o: {\"m\": int}, p: 'a}\ntype t = {...r<int>}\nlet f = (v: t) => (v.o[\"m\"]: int)",
                Accepts,
            ),
            (
                "type r<'a> = {o: {\"m\": {\"n\": array<'a>}, @set \"s\": 'a}}\ntype t = {...r<int>}\nlet f = (v: t) => { v.o[\"s\"] = 1\nv.o[\"m\"][\"n\"] }",
                Accepts,
            ),
            (
                "type r<'a> = {o: {\"m\": 'a}}\ntype t = A({...r<int>})\nlet f = v => switch v { | A({o}) => (o[\"m\"]: int) }",
                Accepts,
            ),
            (
                "type r<'a> = {o: {\"m\": 'a}}\ntype t = {...r<int>}\ntype u = t = {o: {\"m\": int}}\nlet f = (v: t): r<int> => {o: v.o}",
                Accepts,
            ),
            (
                "type r<'a> = {o: {\"m\": 'a}}\ntype t = {...r<int>}\nlet f = (v: t) => (v.o[\"m\"]: string)",
                Refuses,
            ),
        ],
    );
    let registry = registry_of("type r<'a> = {o: {\"m\": 'a}}\ntype t = {...r<int>}");
    answers(
        &registry,
        &[
            ("let f = (v: Dep.t) => (v.o[\"m\"]: int)", Accepts),
            (
                "type t = Dep.t = {o: {\"m\": int}}\nlet f = (v: t) => (v.o[\"m\"]: int)",
                Accepts,
            ),
            ("type t = Dep.t = {...Dep.r<int>}", Accepts),
            ("type t = Dep.t = {o: {\"m\": string}}", Refuses),
        ],
    );
}

/// A spread whose argument has a parameter in it is the record written out: its parameter
/// is another type in each use, and one type in one use. OCaml confuses both
/// (CHECKER_DEPARTURES, AC-3 and AC-4).
#[test]
fn a_parameter_inside_the_argument_of_a_spread_is_a_parameter() {
    answers(
        &ModuleRegistry::new(),
        &[
            (
                "type s<'a> = {b: array<'a>}\ntype t<'a> = {...s<('a, int)>}\nlet f = (v: t<string>) => v.b\nlet bad: array<(float, int)> = f({b: [(\"\", 1)]})",
                Refuses,
            ),
            (
                "type s<'a> = {b: array<'a>}\ntype t<'a> = {...s<('a, int)>}\nlet f = v => v.b\nlet v: t<string> = {b: [(\"\", 1)]}\nlet bad: array<(float, int)> = f(v)",
                Refuses,
            ),
            (
                "type s<'a> = {b: array<'a>}\ntype t<'a> = {...s<('a, int)>}\nlet g = (v: t<float>): array<(float, int)> => v.b\nlet r = g({b: [(\"\", 1)]})",
                Refuses,
            ),
            (
                "type s<'a> = {b: array<'a>}\ntype t<'a> = {...s<('a, int)>}\nlet x: t<string> = {b: [(\"\", 1)]}\nlet y: t<float> = {b: [(1.5, 1)]}",
                Accepts,
            ),
            (
                "type s<'a> = {b: array<'a>}\ntype t<'a> = {...s<('a, int)>}\nlet id = (v: t<'a>) => v\nlet p = id({b: [(\"\", 1)]})\nlet q = id({b: [(1.5, 1)]})",
                Accepts,
            ),
            (
                "type s<'a> = {b: array<'a>}\ntype t<'a> = {...s<('a, int)>}\nlet mk = x => {b: [(x, 1)]}\nlet p: t<string> = mk(\"\")\nlet q: t<float> = mk(1.5)",
                Accepts,
            ),
            (
                "type s<'a> = {b: array<'a>}\ntype t<'a> = {...s<('a, int)>}\nlet f = (v: t<string>) => v.b\nlet g = (v: t<float>): array<(float, int)> => v.b",
                Accepts,
            ),
            (
                "type s<'a> = {b: array<'a>}\ntype t<'a> = One({...s<('a, int)>}) | Two\nlet f = (v: t<string>) => switch v { | One({b}) => b | Two => [] }\nlet g = (v: t<float>) => switch v { | One({b}) => b | Two => [] }\nlet x: t<string> = One({b: [(\"\", 1)]})",
                Accepts,
            ),
            (
                "type s<'a> = {b: array<'a>}\ntype t<'a> = One({...s<('a, int)>}) | Two\nlet x: t<string> = One({b: [(1.5, 1)]})",
                Refuses,
            ),
            (
                "type s<'a> = {b: array<'a>}\ntype al<'a> = s<('a, int)>\ntype u<'a> = {...s<al<'a>>}\nlet f = (v: u<string>): array<al<string>> => v.b\nlet g = (v: u<float>) => v.b",
                Accepts,
            ),
            // An equation has the parameters of its type, as in OCaml.
            (
                "type s<'a> = {b: array<'a>}\ntype t<'a> = s<('a, int)> = {...s<('a, int)>}\nlet f = (v: t<string>): s<(string, int)> => v\nlet g = (v: t<float>) => v.b",
                Refuses,
            ),
        ],
    );
    let registry = registry_of("type s<'a> = {b: array<'a>}\ntype t<'a> = {...s<('a, int)>}");
    answers(
        &registry,
        &[
            (
                "let f = (v: Dep.t<string>) => v.b\nlet g = (v: Dep.t<float>): array<(float, int)> => v.b",
                Accepts,
            ),
            (
                "let g = (v: Dep.t<float>): array<(string, int)> => v.b",
                Refuses,
            ),
        ],
    );
}

/// A parameter below the binder of a polymorphic field keeps its variance in a spread.
/// OCaml accepts every one of these programs, and those refused here are unsound there
/// (CHECKER_DEPARTURES, AC-2).
#[test]
fn a_spread_keeps_the_variance_below_a_binder() {
    answers(
        &ModuleRegistry::new(),
        &[
            (
                "type r<'a> = {u: 'z. 'z => 'a}\ntype t<'b> = {...r<'b>}\nlet v: t<int> = {u: _ => 1}\nlet w = (v :> t<string>)",
                Refuses,
            ),
            (
                "type r<'a> = {u: 'z. 'z => 'a}\ntype t<'b> = A({...r<'b>})\nlet w = (v: t<int>) => (v :> t<string>)",
                Refuses,
            ),
            (
                "type r<'a> = {set: 'z. ('z, 'a) => unit, get: 'z. 'z => option<'a>}\ntype t<'b> = {...r<'b>}\nlet mk = () => {let c = ref(None)\n {set: (_, x) => c := Some(x), get: _ => c.contents}}\nlet b = mk()",
                Refuses,
            ),
            (
                "type r<'a> = {u: 'z. ('z, 'a) => 'a}\ntype k<'m> = r<int>\ntype t<'b> = A({...k<'b>})\nlet mk = () => A({u: (_, y) => y})\nlet b = mk()",
                Refuses,
            ),
            (
                "type r<'a> = {u: 'z. ('z, 'a) => 'a}\ntype t<'b> = A({...r<'b>})\nlet mk = () => A({u: (_, y) => y})\nlet b = mk()",
                Refuses,
            ),
            (
                "type r<'a> = {u: 'z. ('z, 'a) => 'a}\ntype t<+'b> = {...r<'b>}",
                Refuses,
            ),
            (
                "type r<'a> = {u: 'z. ('z, 'a) => 'a}\ntype t<-'b> = {...r<'b>}",
                Refuses,
            ),
            (
                "type r<'a> = {u: 'z. ('z, 'a) => 'a}\ntype t<'b> = {...r<'b>}\nlet mk = () => {u: (_, y) => y}\nlet b: t<int> = mk()",
                Accepts,
            ),
            (
                "type r<'a, 'p> = {u: 'z. ('z, 'a) => 'a}\ntype t<'b> = {...r<int, 'b>}\nlet mk = (): t<_> => {u: (_, y) => y}\nlet b = mk()",
                Accepts,
            ),
            (
                "type r<'a> = {u: 'z. 'z => 'a}\ntype t<+'b> = {...r<'b>}\nlet f = (v: t<[#A]>) => (v :> t<[#A | #B]>)",
                Accepts,
            ),
            (
                "type r<'a> = {u: 'z. ('z, 'a) => 'z}\ntype t<-'b> = {...r<'b>}",
                Accepts,
            ),
            (
                "type r<'a> = {u: 'z. 'z => 'z, w: 'a}\ntype t<'b> = {...r<'b>}\nlet mk = (): t<_> => {u: x => x, w: None}\nlet b = mk()",
                Accepts,
            ),
            (
                "type r<'a> = {u: 'z. 'z => 'a}\ntype t<'b> = {...r<option<'b>>}\nlet mk = (): t<_> => {u: _ => None}\nlet b = mk()",
                Accepts,
            ),
        ],
    );
}

/// A record whose parameter gets no argument, since the abbreviation that is spread has
/// others, leaves a variable in the exception (compiler/ml/typedecl.ml:1909-1911).
#[test]
fn a_spread_leaves_no_variable_in_an_exception() {
    answers(
        &ModuleRegistry::new(),
        &[
            (
                "type r<'a> = {p: 'a}\ntype k = r<int>\nexception E({...k})",
                Refuses,
            ),
            (
                "type r<'a> = {p: 'a}\ntype k<'m, 'n> = r<int>\nexception E({...k<int, string>})",
                Refuses,
            ),
            (
                "type r<'a> = {p: 'a}\ntype k<'m> = r<int>\nexception E({...k<string>})\nlet f = v => switch v { | E({p}) => (p: string) | _ => \"\" }",
                Accepts,
            ),
            (
                "type r<'a> = {p: 'a}\nexception E({...r<int>, q: string})",
                Accepts,
            ),
            (
                "type r<'a> = {p: 'a}\ntype k = r<int>\nlet f = () => {exception E({...k})\n 1}",
                Refuses,
            ),
            (
                "type r<'a> = {p: int}\ntype k = r<int>\nexception E({...k})",
                Accepts,
            ),
            (
                "type o<'a> = {\"p\": 'a}\ntype k = o<int>\nexception E({...k})",
                Accepts,
            ),
            (
                "type r = {p: 'a. 'a => 'a}\nexception E({...r})\nexception F = E",
                Accepts,
            ),
        ],
    );
}

/// Inline records read through an alias of a module of the unit: each has a record of its
/// own there, over the types the alias names. OCaml was asked for each.
#[test]
fn inline_records_are_read_through_an_alias_of_a_module() {
    let module = "module M = {type u = U\ntype t = A({x: u}) | B\nexception E({x: u})\ntype r = {@as(\"k\") x: u}\n@tag(\"kind\") type g = | @as(\"a\") G({x: int}) | H\n@unboxed type o = O({x: int})}\nmodule N = M\n";
    let programs = [
        ("let a: M.t = N.A({x: N.U})", Accepts),
        ("let f = (v: N.t) => switch v { | A({x: U}) => 1 | B => 2 }", Accepts),
        ("let f = v => switch v { | N.E({x: M.U}) => 1 | _ => 2 }", Accepts),
        ("let e: exn = N.E({x: N.U})", Accepts),
        ("type s = | ...N.t | C\nlet v: s = A({x: M.U})\nlet f = (v: s) => switch v { | A({x}) => x | B | C => N.U }", Accepts),
        ("type q = {...N.r, y: int}\nlet v: q = {x: N.U, y: 1}", Accepts),
        ("type w = {@as(\"k\") x: M.u}\nlet f = (v: N.r) => (v :> w)", Accepts),
        ("type w = {x: M.u}\nlet f = (v: N.r) => (v :> w)", Refuses),
        ("@tag(\"kind\") type w = | @as(\"a\") G({x: int}) | H\nlet f = (v: N.g) => (v :> w)", Accepts),
        ("@tag(\"kind\") type w = | G({x: int}) | H\nlet f = (v: N.g) => (v :> w)", Refuses),
        ("type w = | @as(\"a\") G({x: int}) | H\nlet f = (v: N.g) => (v :> w)", Refuses),
        ("@tag(\"kind\") type w = | ...N.g | I\nlet v: w = G({x: 1})", Accepts),
        ("type w = | ...N.g | I", Refuses),
        ("exception F = N.E\nlet e = F({x: M.U})\nlet f = v => switch v { | F(r) => r.x | _ => M.U }", Accepts),
        ("let f = (v: N.t) => switch v { | A(r) => r.x | B => N.U }", Accepts),
        ("let f = (v: N.t) => switch v { | A(r) => M.A(r) | B => N.B }", Accepts),
        ("let v = N.A({x: 1})", Refuses),
        ("let v = N.A({x: N.U, y: 1})", Refuses),
        ("let f = (v: N.t) => switch v { | A(r) => r | B => assert(false) }", Refuses),
        ("let f = (v: N.o) => switch v { | O({x}) => x }\nlet v = N.O({x: 1})", Accepts),
        ("module K = {module N2 = N}\nlet v: M.t = K.N2.A({x: K.N2.U})\nlet w = {...v, y: 1}", Refuses),
        ("module K = {module N2 = N}\nlet v: M.t = K.N2.A({x: K.N2.U})\nlet e = K.N2.E({x: N.U})", Accepts),
    ];
    let programs = programs.map(|(text, says)| (format!("{module}{text}"), says));
    let programs: Vec<_> = programs.iter().map(|(text, says)| (&text[..], *says)).collect();
    answers(&ModuleRegistry::new(), &programs);
}

#[test]
fn an_inline_record_has_the_parameters_and_the_privacy_of_its_type() {
    for private in [false, true] {
        let word = if private { "private " } else { "" };
        // The parameters in the order they were made, and not that of the fields
        // (`free_vars`, compiler/ml/datarepr.ml:21-41).
        let text = format!("type t<'a, 'b> = {word}A({{y: 'b, x: 'a}})");
        let mut side = NewSide::new();
        let (arena, structure) = parsed(&text);
        let unit = unit_of(&arena, &structure);
        let walked = side.worker.walk(&unit, &mut side.units);
        assert_eq!(walked, Ok(()), "{text}");
        let (c, decls) = (&mut side.worker.c, &side.worker.decls);
        let [(inline, member)] = decls.inlined[..]
            .iter()
            .map(|row| (row[0], row[1]))
            .collect::<Vec<_>>()[..]
        else {
            panic!("one inline record: {text}");
        };
        let (owner, _) = decls.place_of(&c.g, member);
        let mut parameters = |type_index: u32| {
            let row = decls.rows[type_index as usize];
            let first = row.params as usize;
            let params = &decls.params[first..first + usize::from(row.arity)];
            params.iter().map(|&ty| c.g.repr(ty)).collect::<Vec<_>>()
        };
        assert_eq!(parameters(inline), parameters(owner), "{text}");
        assert_eq!(
            decls.rows[inline as usize].flags & PRIVATE != 0,
            private,
            "{text}"
        );
    }
}

/// A tag that is only possible keeps its row open, so the type of an exception has a
/// variable; and a spread through an abbreviation with another number of parameters gives
/// none of its arguments.
#[test]
fn an_inline_record_and_a_spread_leave_a_variable_unbound() {
    answers(
        &ModuleRegistry::new(),
        &[
            ("exception E({a: [< #X]})", Refuses),
            ("exception E({a: [#X]})", Accepts),
            ("let f = () => {exception E({a: [< #X]}); 1}", Refuses),
            (
                "type p<'a, 'b> = {x: 'a, y: int}\ntype q<'a> = p<int, 'a>\ntype t = {...q<string>}",
                Refuses,
            ),
            (
                "type p<'a, 'b> = {x: 'a, y: int}\ntype q<'a> = p<int, 'a>\ntype t = A({...q<string>})",
                Refuses,
            ),
        ],
    );
}

/// Object types alone between the braces of a constructor are one object. OCaml stops with
/// an assertion here (compiler/ml/typedecl.ml:872); of an exception it says the same.
#[test]
fn object_spreads_in_a_constructor_are_one_object() {
    const TYPES: &str = "type o = {\"a\": int}\ntype p = {\"b\": int}\n";
    let one = format!(
        "{TYPES}type t = A | B({{...o, ...p}})\nlet f = v => switch v {{ | A => 0 | B(o) => o[\"b\"] }}\nlet v = B({{\"a\": 1, \"b\": 2}})"
    );
    let exception = one
        .replace("type t = A | B", "exception B")
        .replace("| A => 0", "| Not_found => 0");
    let less = format!("{TYPES}type t = A | B({{...o, ...p}})\nlet v = B({{\"a\": 1}})");
    answers(
        &ModuleRegistry::new(),
        &[(&one, Accepts), (&exception, Accepts), (&less, Refuses)],
    );
}

/// The inline record read through an alias of a module is private as the declared one is.
#[test]
fn a_private_inline_record_is_private_through_an_alias() {
    const TYPES: &str = "module M = {type t = private A({mutable x: int})}\nmodule N = M\n";
    let mutates = format!("{TYPES}let f = (v: N.t) => switch v {{ | N.A(r) => r.x = 2 }}");
    let found = new_reports(&mut NewSide::new(), &[], &mutates);
    assert!(
        matches!(&found[..], [only] if only.contains("Mutation of private record field")),
        "{found:?}"
    );
    let makes =
        format!("{TYPES}let f = (v: N.t) => switch v {{ | N.A(r) => N.A({{...r, x: 2}}) }}");
    answers(&ModuleRegistry::new(), &[(&makes, Refuses)]);
}

/// Of two labels of one name the first is meant, also among more than are looked at one by
/// one: each of twelve is an `int` in the first record and a `string` in the second.
#[test]
fn the_first_of_two_labels_of_one_name_is_meant() {
    let all = |each: &dyn Fn(usize) -> String| (0..12).map(each).collect::<Vec<_>>().join(", ");
    let types = format!(
        "type r = {{{}}}\ntype s = {{{}}}\ntype v = X({{...r, ...s}})\n",
        all(&|at| format!("f{at}: int")),
        all(&|at| format!("f{at}: string")),
    );
    let names = all(&|at| format!("f{at}"));
    let pattern = format!(
        "{types}let f = (v: v): (int, array<int>) => switch v {{ | X({{{names}}}) => (f0, [{names}]) }}"
    );
    let fields = all(&|at| format!("r.f{at}"));
    let read = format!("{types}let f = (v: v): array<int> => switch v {{ | X(r) => [{fields}] }}");
    answers(
        &ModuleRegistry::new(),
        &[(&pattern, Accepts), (&read, Accepts)],
    );
}

#[test]
fn inline_records_are_linear() {
    let lines = |n: usize, line: &dyn Fn(usize) -> String, by: &str| -> String {
        (0..n).map(line).collect::<Vec<_>>().join(by)
    };
    let constructors = |n: usize| {
        format!(
            "type t<'a> = {}\nlet f = v => switch v {{ {} }}\nlet g = [{}]\n",
            lines(n, &|at| format!("| C{at}({{x: 'a, y: int}})"), " "),
            lines(n, &|at| format!("| C{at}(r) => r.y"), " "),
            lines(n, &|at| format!("C{at}({{x: 1, y: 2}})"), ", "),
        )
    };
    let fields = |n: usize| {
        format!(
            "type t<'a> = A({{{}}})\nlet v = A({{{}}})\nlet f = v => switch v {{ | A({{{}}}) => 1 }}\n",
            lines(n, &|at| format!("mutable x{at}: 'a"), ", "),
            lines(n, &|at| format!("x{at}: {at}"), ", "),
            lines(n, &|at| format!("x{at}: _"), ", "),
        )
    };
    // Used, each field would have an instance of all the variables.
    let variables = |n: usize| {
        format!(
            "type t<{}> = A({{{}}})\n",
            lines(n, &|at| format!("'a{at}"), ", "),
            lines(n, &|at| format!("mutable x{at}: 'a{at}"), ", "),
        )
    };
    let exceptions = |n: usize| {
        lines(
            n,
            &|at| {
                format!(
                    "exception E{at}({{x: int}})\nexception F{at} = E{at}\nlet v{at} = F{at}({{x: 1}})\n"
                )
            },
            "",
        )
    };
    let inside = |n: usize| {
        lines(n, &|at| format!("type t{at} = {{x: {{y: int}}}}\n"), "")
            + "type u = {"
            + &lines(n, &|at| format!("x{at}: {{y: int}}"), ", ")
            + "}\n"
    };
    linear(
        &[
            ("constructors", &constructors),
            ("fields", &fields),
            ("variables", &variables),
            ("exceptions", &exceptions),
            ("records inside", &inside),
        ],
        300,
    );
}

/// A record of `n` labels spread, a spread of it spread again, `n` spreads of one
/// label, and `n` records that each spread the one before.
#[test]
fn spreads_are_linear() {
    let wide = |n: usize| -> String {
        let labels: Vec<String> = (0..n).map(|at| format!("f{at}: 'a")).collect();
        let labels = labels.join(", ");
        format!("type a<'a> = {{{labels}}}\ntype b = {{...a<int>}}\ntype c = {{...b, x: int}}\n")
    };
    let many = |n: usize| -> String {
        let types: String = (0..n)
            .map(|at| format!("type t{at} = {{f{at}: int}}\n"))
            .collect();
        let spreads: Vec<String> = (0..n).map(|at| format!("...t{at}")).collect();
        format!("{types}type b = {{{}}}\n", spreads.join(", "))
    };
    let chain = |n: usize| -> String {
        let types: String = (1..n)
            .map(|at| format!("type t{at} = {{...t{}}}\n", at - 1))
            .collect();
        format!("type t0 = {{x: int}}\n{types}")
    };
    linear(
        &[
            ("one record", &wide),
            ("many spreads", &many),
            ("a chain of spreads", &chain),
        ],
        150,
    );
}

/// Each program checked and published at 1,000 and at 10,000: at most `most` steps for
/// one, and ten times as many for ten times the size.
fn linear(programs: &[(&str, &dyn Fn(usize) -> String)], most: u64) {
    let mut side = NewSide::new();
    let mut count = |text: &str| {
        let (arena, structure) = parsed(text);
        let unit = unit_of(&arena, &structure);
        steps::scope(|| {
            let checked = side.worker.check_unit(&unit, &mut side.units);
            let published = checked.expect("accepted").publish(&unit, None);
            drop(published.expect("published"));
        })
    };
    for (what, make) in programs {
        let (small, large) = (count(&make(1_000)), count(&make(10_000)));
        println!("{what}: {small} {large}");
        assert!(large <= 11 * small, "{what}: {small} {large}");
        assert!(small <= most * 1_000, "{what}: {small}");
    }
}

/// Types with inline records or spreads that repeat another, or are private (R6f).
const REPEATED_OR_PRIVATE: &[(&str, Ocaml)] = &[
    (
        "type a = A({x: int}) | B\ntype b = a = A({x: int}) | B\nlet v: a = (A({x: 1}): b)\nlet f = (v: b) => switch v { | A({x}) => x | B => 0 }",
        Accepts,
    ),
    (
        "type a = A({x: int}) | B\ntype b = a = A({x: string}) | B",
        Refuses,
    ),
    (
        "type a = A({x: int, y: int})\ntype b = a = A({y: int, x: int})",
        Refuses,
    ),
    (
        "type a = A({x: int})\ntype b = a = A({mutable x: int})",
        Refuses,
    ),
    (
        "type a = A({@as(\"k\") x: int})\ntype b = a = A({x: int})",
        Refuses,
    ),
    (
        "type a = A({x?: int})\ntype b = a = A({x: option<int>})",
        Refuses,
    ),
    (
        "type a<'t> = A({x: 't, y: array<'t>})\ntype b<'t> = a<'t> = A({x: 't, y: array<'t>})\nlet f = (v: b<int>) => switch v { | A(r) => r.x }\nlet g = (v: a<int>) => switch v { | A(r) => r.x }",
        Accepts,
    ),
    (
        "type a<'t, 'u> = A({x: 't, y: 'u})\ntype b<'t, 'u> = a<'t, 'u> = A({x: 'u, y: 't})",
        Refuses,
    ),
    ("type a = A(int)\ntype b = a = A({x: int})", Refuses),
    ("type a = A({x: int})\ntype b = a = A({z: int})", Refuses),
    (
        "type a = A({x: int})\ntype b = a = | ...a\nlet v: a = (A({x: 1}): b)",
        Accepts,
    ),
    (
        "type a = {x: int, y: string}\ntype b = a = {...a}\nlet v: a = ({x: 1, y: \"\"}: b)",
        Accepts,
    ),
    (
        "type c = {x: int}\ntype a = {x: int, y: string}\ntype b = a = {...c, y: string}",
        Accepts,
    ),
    (
        "module M = {type t = A({x: int})}\ntype t = M.t = A({x: int})\nlet f = v => switch v { | M.A(r) => A(r) }",
        Refuses,
    ),
    (
        "module M = {type t = A({x: int})}\ntype t = M.t = A({x: int})\nlet f = (v: M.t) => switch v { | A(r) => r.x }",
        Accepts,
    ),
    (
        "type a = private A({x: int})\nlet f = (v: a) => switch v { | A(r) => r.x }",
        Accepts,
    ),
    (
        "type a = private A({mutable x: int})\nlet f = (v: a) => switch v { | A(r) => r.x = 1 }",
        Accepts,
    ),
    (
        "type a = private {x: int}\ntype b = {...a, y: int}\nlet v: b = {x: 1, y: 2}",
        Accepts,
    ),
    (
        "type a = private A({x: int}) | B\ntype b = | ...a | C\nlet v: b = A({x: 1})",
        Accepts,
    ),
    (
        "type a = private A({x: int})\nlet v: a = A({x: 1})",
        Refuses,
    ),
    (
        "type rec a<_> = A({x: int}): a<int> | B: a<string>\ntype rec b<'t> = a<'t> = A({x: int}): b<int> | B: b<string>",
        Accepts,
    ),
    (
        "type a = {x: {y: int}}\ntype b = a = {x: {y: int}}",
        Refuses,
    ),
    (
        "@unboxed type a = private A({x: int})\nlet f = (v: a) => switch v { | A({x}) => x }",
        Accepts,
    ),
    (
        "type a = private A({x: int})\nlet f = (v: a) => switch v { | A(r) => A({...r, x: 2}) }",
        Refuses,
    ),
];

#[test]
fn repeated_and_private_inline_records_have_ocamls_answers() {
    answers(&ModuleRegistry::new(), REPEATED_OR_PRIVATE);
}
