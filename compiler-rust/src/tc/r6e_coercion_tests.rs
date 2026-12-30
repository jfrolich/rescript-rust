//! Tests of R6e's step 6 (CHECKER_REWRITE 10.25, decisions 197 to 200): coercions between
//! declared types. The answers written here are OCaml's; under `both` the driver compares
//! today's checker with the new one too.

use super::decl_oracle::{NewSide, parsed, unit_of};
use super::declared::Why::{self, *};
use super::r6e_member_tests::registry_of;
use super::r6e_tests::{Says, compiled};
use super::{Declined, Stop, steps};
use crate::cmi::persistent_env::ModuleRegistry;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ocaml {
    Coerces,
    /// With what the message says of the declarations, when it does.
    Refuses(Option<Why>),
}
use Ocaml::{Coerces, Refuses};

const COERCIONS: &[(&str, Ocaml)] = &[
    ("let f = (x: int) => (x :> float)", Coerces),
    (
        "type i = int\ntype g = float\nlet f = (x: i) => (x :> g)",
        Coerces,
    ),
    (
        "let f = (x: array<int>) => (x :> array<float>)",
        Refuses(None),
    ),
    ("let f = (x: float) => (x :> int)", Refuses(None)),
    (
        "@unboxed type t = S(string) | N(float)\nlet f = (x: string) => (x :> t)",
        Coerces,
    ),
    (
        "@unboxed type t = S(string) | N(float)\nlet f = (x: int) => (x :> t)",
        Refuses(Some(NotCovered)),
    ),
    (
        "type t = S(string) | N(float)\nlet f = (x: string) => (x :> t)",
        Refuses(Some(NotUnboxed)),
    ),
    (
        "@unboxed type t = S(string) | N(float)\ntype s = string\nlet f = (x: s) => (x :> t)",
        Coerces,
    ),
    ("type t = A | B\nlet f = (x: t) => (x :> string)", Coerces),
    (
        "type t = A | B\nlet f = (x: t) => (x :> int)",
        Refuses(Some(Representation)),
    ),
    (
        "type t = | @as(1) A | @as(2) B\nlet f = (x: t) => (x :> int)",
        Coerces,
    ),
    (
        "type t = | @as(1) A | @as(2) B\nlet f = (x: t) => (x :> float)",
        Refuses(Some(Representation)),
    ),
    (
        "type t = | @as(1.5) A | @as(2.5) B\nlet f = (x: t) => (x :> float)",
        Coerces,
    ),
    (
        "type t = | @as(null) A | B\nlet f = (x: t) => (x :> string)",
        Refuses(Some(Representation)),
    ),
    (
        "type t = A(string) | B\nlet f = (x: t) => (x :> string)",
        Refuses(Some(Representation)),
    ),
    (
        "@unboxed type t = A(string) | B\nlet f = (x: t) => (x :> string)",
        Coerces,
    ),
    (
        "@unboxed type t = A(int) | @as(1) B\nlet f = (x: t) => (x :> int)",
        Refuses(Some(Representation)),
    ),
    (
        "type t = A({x: int})\nlet f = (x: t) => (x :> string)",
        Refuses(Some(Representation)),
    ),
    (
        "type a = A | B(int)\ntype b = A | B(int) | C\nlet f = (x: a) => (x :> b)",
        Coerces,
    ),
    (
        "type a = A | B(int) | C\ntype b = A | B(int)\nlet f = (x: a) => (x :> b)",
        Refuses(Some(ConstructorCount)),
    ),
    (
        "type a = A | B(int)\ntype b = A | B(float)\nlet f = (x: a) => (x :> b)",
        Coerces,
    ),
    (
        "type a = A | B(string)\ntype b = A | B(float)\nlet f = (x: a) => (x :> b)",
        Refuses(None),
    ),
    (
        "type a = A({x: int, y: string})\ntype b = A({x: float})\nlet f = (x: a) => (x :> b)",
        Coerces,
    ),
    (
        "type a = A({x: int})\ntype b = A({x: float, y: int})\nlet f = (x: a) => (x :> b)",
        Refuses(Some(Fields)),
    ),
    (
        "type a = | @as(1) A | B\ntype b = A | B\nlet f = (x: a) => (x :> b)",
        Refuses(None),
    ),
    (
        "@unboxed type a = A(int)\ntype b = A(int)\nlet f = (x: a) => (x :> b)",
        Refuses(Some(Configuration)),
    ),
    (
        "@tag(\"k\") type a = A(int)\ntype b = A(int)\nlet f = (x: a) => (x :> b)",
        Refuses(Some(Configuration)),
    ),
    (
        "type a = {x: int, y: string}\ntype b = {x: float}\nlet f = (x: a) => (x :> b)",
        Coerces,
    ),
    (
        "type a = {x: int}\ntype b = {x: int, y: int}\nlet f = (x: a) => (x :> b)",
        Refuses(Some(Fields)),
    ),
    (
        "type a = {x: int, y?: int}\ntype b = {x: int, y: int}\nlet f = (x: a) => (x :> b)",
        Refuses(Some(Fields)),
    ),
    (
        "type a = {x: int}\ntype b = {mutable x: int}\nlet f = (x: a) => (x :> b)",
        Refuses(Some(Fields)),
    ),
    (
        "type a = {mutable x: int}\ntype b = {mutable x: float}\nlet f = (x: a) => (x :> b)",
        Refuses(None),
    ),
    (
        "type a = {mutable x: int}\ntype b = {x: float}\nlet f = (x: a) => (x :> b)",
        Coerces,
    ),
    (
        "type a = {@as(\"k\") x: int}\ntype b = {x: int}\nlet f = (x: a) => (x :> b)",
        Refuses(Some(Fields)),
    ),
    (
        "type rec a = {x: int, n: option<a>}\ntype rec b = {x: float, n: option<b>}\nlet f = (x: a) => (x :> b)",
        Coerces,
    ),
    (
        "type rec a = N | C(int, a)\ntype rec b = N | C(float, b)\nlet f = (x: a) => (x :> b)",
        Coerces,
    ),
    (
        "type rec a = N | C(string, a)\ntype rec b = N | C(float, b)\nlet f = (x: a) => (x :> b)",
        Refuses(None),
    ),
    (
        "type a = {x: int}\ntype b = A\nlet f = (x: a) => (x :> b)",
        Refuses(Some(Kinds)),
    ),
    (
        "type a = {x: int}\ntype b\nlet f = (x: a) => (x :> b)",
        Refuses(None),
    ),
    ("type a = A\nlet f = (x: a) => (x :> bool)", Refuses(None)),
    ("let f = (x: bool) => (x :> string)", Refuses(None)),
    ("type a = A\nlet f = (x: unit) => (x :> a)", Refuses(None)),
    (
        "type a = {x: int}\ntype b = private {x: int}\nlet f = (x: a) => (x :> b)",
        Refuses(Some(IntoPrivate)),
    ),
    (
        "type b = private {x: int}\ntype a = {x: int}\nlet f = (x: b) => (x :> a)",
        Coerces,
    ),
    (
        "type a = A\ntype b = private A\nlet f = (x: a) => (x :> b)",
        Refuses(Some(IntoPrivate)),
    ),
    (
        "type a = A | B\nlet f = (x: [#A | #B]) => (x :> a)",
        Coerces,
    ),
    (
        "type a = A | B\nlet f = (x: [#A | #C]) => (x :> a)",
        Refuses(None),
    ),
    (
        "type a = A | B\nlet f = (x: [#A(int)]) => (x :> a)",
        Refuses(None),
    ),
    (
        "@unboxed type a = A | S(string)\nlet f = (x: [#C | #D]) => (x :> a)",
        Coerces,
    ),
    (
        "type a = | @as(\"z\") A | B\nlet f = (x: [#z | #B]) => (x :> a)",
        Coerces,
    ),
    (
        "type a = A | B\nlet f = (x: [> #A]) => (x :> a)",
        Refuses(None),
    ),
    (
        "type a = A | B\nlet f = (x: a) => (x :> [#A | #B])",
        Refuses(None),
    ),
    (
        "type a<'t> = {x: 't}\ntype b = {x: int}\nlet f = (x: a<int>) => (x :> b)",
        Refuses(None),
    ),
    (
        "type a<'t> = A('t)\ntype b = A(int)\nlet f = (x: a<int>) => (x :> b)",
        Refuses(None),
    ),
    (
        "type a = {x: {\"m\": int, \"n\": int}}\ntype b = {x: {\"m\": int}}\nlet f = (x: a) => (x :> b)",
        Coerces,
    ),
    (
        "type a = {f: 'a. 'a => 'a}\ntype b = {f: int => int}\nlet f = (x: a) => (x :> b)",
        Refuses(None),
    ),
    (
        "type a = {x: int}\ntype k = a\ntype b = {x: int}\nlet f = (x: k) => (x :> b)",
        Coerces,
    ),
    (
        "type a = A\ntype b = B\nlet f = (x: a) => (x :> b)",
        Refuses(None),
    ),
    (
        "type a = [#A | #B]\ntype t = A | B\nlet f = (x: a) => (x :> t)",
        Coerces,
    ),
    (
        "type rec a = {x: a, y: int}\ntype rec b = {x: b, y: string}\nlet f = (x: a) => (x :> b)",
        Refuses(None),
    ),
    (
        "type a = A(int, int)\ntype b = A(int)\nlet f = (x: a) => (x :> b)",
        Refuses(None),
    ),
    (
        "@unboxed type a = {x: int}\n@unboxed type b = {x: int}\nlet f = (x: a) => (x :> b)",
        Coerces,
    ),
    (
        "@unboxed type a = {x: int}\ntype b = {x: int}\nlet f = (x: a) => (x :> b)",
        Refuses(None),
    ),
    (
        "type a = {x: int, y: string}\ntype b = {x: string, y: int}\nlet f = (x: a) => (x :> b)",
        Refuses(None),
    ),
    (
        "type rec a = A(b) | B and b = {x: a}\ntype rec c = A(d) | B | C and d = {x: c}\nlet f = (x: a) => (x :> c)",
        Coerces,
    ),
    (
        "type a = {x: array<int>}\ntype b = {x: array<float>}\nlet f = (x: a) => (x :> b)",
        Refuses(None),
    ),
    (
        "type i = {m: int}\ntype j = {m: float}\ntype a = {x: array<i>}\ntype b = {x: array<j>}\nlet f = (x: a) => (x :> b)",
        Refuses(None),
    ),
    (
        "type a = A((int, int)) | B\ntype b = A((int, int, int)) | B\nlet f = (x: a) => (x :> b)",
        Refuses(None),
    ),
    (
        "type a = {x: (int, int)}\ntype b = {x: (int, int, int)}\nlet f = (x: a) => (x :> b)",
        Refuses(None),
    ),
    (
        "type a = {f: 'a. 'a => 'a}\ntype b = {f: 'a. 'a => 'a}\nlet f = (x: a) => (x :> b)",
        Coerces,
    ),
    (
        "type a = A({f: 'a. 'a => 'a})\ntype b = A({f: 'a. 'a => 'a})\nlet f = (x: a) => (x :> b)",
        Refuses(None),
    ),
    (
        "type a = A({f: 'a. ('a, 'a) => 'a, g: (int, int)})\ntype b = A({f: 'a. ('a, 'a) => 'a, g: (int, int, int)})\nlet f = (x: a) => (x :> b)",
        Refuses(None),
    ),
    ("let f = (x: [#A | #B]) => (x :> string)", Coerces),
    ("let f = (x: [#1 | #2]) => (x :> int)", Coerces),
    ("let f = (x: [#1 | #2]) => (x :> float)", Refuses(None)),
    ("let f = (x: [#1 | #A]) => (x :> string)", Refuses(None)),
    ("type s = string\nlet f = (x: [#A]) => (x :> s)", Coerces),
    (
        "type a = A | B\ntype b = A | B\nlet f = (x: a, y: a) => ((x :> b), (y :> string))",
        Coerces,
    ),
    (
        "type a = A | B\ntype b = A | B\nlet f = (x: array<a>) => (x :> array<b>)",
        Coerces,
    ),
    (
        "type a = A | B\ntype b = A | B\nlet f = (g: b => int) => (g :> a => int)",
        Coerces,
    ),
    (
        "type a = A | B\ntype b = A | B\nlet f = (g: a => int) => (g :> b => int)",
        Coerces,
    ),
    (
        "type a = A | B\ntype b = A | B\nlet f = (x: [#K(a)]) => (x :> [#K(b) | #L])",
        Coerces,
    ),
    (
        "type a = A | B\ntype b = A | C\nlet f = (x: [#K(a)]) => (x :> [#K(b) | #L])",
        Refuses(None),
    ),
    (
        "type a = A | B\ntype b = A | B\nlet f = (x: {\"m\": a, \"n\": int}) => (x :> {\"m\": b})",
        Coerces,
    ),
    (
        "exception E\ntype a = A\nlet f = (x: exn) => (x :> a)",
        Refuses(Some(Kinds)),
    ),
    (
        "type a = A\nlet f = (x: a) => (x :> unknown)",
        Refuses(Some(Configuration)),
    ),
    (
        "@unboxed type a = S(string)\nlet f = (x: unknown) => (x :> a)",
        Refuses(None),
    ),
    (
        "type a = A\ntype b = private a\nlet f = (x: b) => (x :> a)",
        Coerces,
    ),
    (
        "type a = A\ntype b = private a\nlet f = (x: a) => (x :> b)",
        Refuses(None),
    ),
    (
        "type t\ntype b = A\nlet f = (x: t) => (x :> b)",
        Refuses(None),
    ),
    (
        "type a = array<int>\ntype b = {x: int}\nlet f = (x: b) => (x :> a)",
        Refuses(None),
    ),
    (
        "type a = | @as(\"B\") A | @as(\"A\") B\ntype b = A | B\nlet f = (x: a) => (x :> b)",
        Refuses(None),
    ),
    (
        "type a = | @as(\"A\") A | B\ntype b = A | B\nlet f = (x: a) => (x :> b)",
        Coerces,
    ),
    (
        "type a = A({x: int, y: int}) | B({z: int})\ntype b = A({x: int}) | B({w: int})\nlet f = (x: a) => (x :> b)",
        Refuses(Some(Fields)),
    ),
    (
        "type a = C | A({x: int}) | B({z: int})\ntype b = D | A({x: int, y: int}) | B({w: int})\nlet f = (x: a) => (x :> b)",
        Refuses(Some(Fields)),
    ),
    (
        "type r<'t> = {x: 't}\ntype s<'t> = {x: 't}\nlet f = (x: r<int>) => (x :> s<int>)",
        Refuses(None),
    ),
    (
        "type a = A | B\ntype b = A | B | C\nlet f = (x: a) => switch x { | ...b as y => y }",
        Refuses(Some(ConstructorCount)),
    ),
    (
        "@tag(\"k\") type a = A(int)\n@tag(\"k\") type b = A(float)\nlet f = (x: a) => (x :> b)",
        Coerces,
    ),
    (
        "@unboxed type a = I(int) | T\n@unboxed type b = I(int) | T | O({x: int})\nlet f = (x: a) => (x :> b)",
        Coerces,
    ),
    (
        "type r = {x: int}\ntype a = A(r)\ntype b = A({x: int})\nlet f = (x: a) => (x :> b)",
        Refuses(None),
    ),
    (
        "type a = A(int)\ntype b = A\nlet f = (x: a) => (x :> b)",
        Refuses(None),
    ),
    (
        "type a = {x?: int}\ntype b = {x?: float}\nlet f = (x: a) => (x :> b)",
        Coerces,
    ),
    (
        "type a = {x: int}\ntype b = {x?: int}\nlet f = (x: a) => (x :> b)",
        Refuses(Some(Fields)),
    ),
    (
        "type t = | @as(true) A\nlet f = (x: t) => (x :> bool)",
        Refuses(None),
    ),
    (
        "@unboxed type t = I(int)\ntype u = float\nlet f = (x: t) => (x :> u)",
        Refuses(Some(Representation)),
    ),
    (
        "type a = | @as(1.0) A\ntype b = | @as(1) A\nlet f = (x: a) => (x :> b)",
        Coerces,
    ),
    (
        "type t<'a> = A | B\nlet f = (x: t<int>) => (x :> string)",
        Refuses(None),
    ),
    (
        "type t = | @as(\"a\") A | @as(1) B\nlet f = (x: [#a]) => (x :> t)",
        Coerces,
    ),
    (
        "@unboxed type t = S(string)\nlet f = (x: [#1]) => (x :> t)",
        Refuses(None),
    ),
    (
        "type t = A(int)\nlet f = (x: [#A]) => (x :> t)",
        Refuses(None),
    ),
    (
        "type rec a = {x: int, n: a => int}\ntype rec b = {x: float, n: b => int}\nlet f = (x: a) => (x :> b)",
        Refuses(None),
    ),
    (
        "type rec a = {x: int, n: a => int}\ntype rec b = {x: int, n: b => int}\nlet f = (x: a) => (x :> b)",
        Coerces,
    ),
    (
        "type a = {@as(0) x: int, @as(1) y: int}\ntype b = {@as(0) x: int}\nlet f = (x: a) => (x :> b)",
        Coerces,
    ),
    (
        "type a = {@as(\"0\") x: int, @as(\"1\") y: int}\ntype b = {@as(\"0\") x: int}\nlet f = (x: a) => (x :> b)",
        Coerces,
    ),
    (
        "type a = {@as(0) x: int, @as(1) y: int}\ntype b = {@as(\"0\") x: int}\nlet f = (x: a) => (x :> b)",
        Refuses(Some(RecordArray)),
    ),
    (
        "type a = {@as(0) x: int, @as(1) y: int}\ntype b = {x: int}\nlet f = (x: a) => (x :> b)",
        Coerces,
    ),
    (
        "type a = {@as(\"0\") x: int}\ntype b = {@as(0) x: int}\nlet f = (x: a) => (x :> b)",
        Refuses(Some(RecordArray)),
    ),
    (
        "type a = {x: int, r: {y: int}}\ntype b = {x: float, r: {y: float}}\nlet f = (x: a) => (x :> b)",
        Coerces,
    ),
    (
        "type c = {x: int}\ntype a = A({...c}) | B\ntype b = A({...c}) | B | C\nlet f = (x: a) => (x :> b)",
        Coerces,
    ),
    (
        "type c = {x: int, y: int}\ntype a = {...c, z: string}\nlet f = (x: a) => (x :> c)",
        Coerces,
    ),
    (
        "type c = A | B(int)\ntype a = | ...c | D\nlet f = (x: c) => (x :> a)",
        Coerces,
    ),
    (
        "type c = A | B(int)\ntype a = | ...c | D\nlet f = (x: a) => (x :> c)",
        Refuses(Some(ConstructorCount)),
    ),
    (
        "type a = {p: string}\ntype b = {p: string, x: int}\ntype c = A(a) | B\ntype d = A(b) | B\nlet f = (x: d) => (x :> c)\nlet g = (x: c) => (x :> d)",
        Refuses(None),
    ),
    (
        "type rec a = A(a, a, a) | B\ntype rec b = A(b, b, b) | B | C\nlet f = (x: a) => (x :> b)",
        Coerces,
    ),
    (
        "type a = {x: int, y: int}\ntype b = {x: string, y: string}\nlet f = (x: a) => (x :> b)",
        Refuses(None),
    ),
    (
        "type i = {m: int}\ntype j = {n: int}\ntype a = {x: i, y: i}\ntype b = {x: j, y: j}\nlet f = (x: a) => (x :> b)",
        Refuses(Some(Fields)),
    ),
    (
        "type i = {m: int}\ntype j = {n: int}\ntype a = A(i)\ntype b = A(j)\nlet f = (x: a) => (x :> b)",
        Refuses(None),
    ),
    ("let f = (1 :> float)", Coerces),
    (
        "type a = {x: int, y: int}\ntype b = {x: int}\ntype t = {a: a}\nlet f = r => (r.a :> b)",
        Coerces,
    ),
    (
        "type a = A\ntype b = A | B\ntype r = {s: a}\nlet f = r => (r.s :> b)",
        Coerces,
    ),
    ("let f = (#a :> string)", Refuses(None)),
    (
        "type t = A | B(int) | D(int, int)\ntype u = A | B(int) | D(int, int) | C\ntype r = {u: u}\nlet f = r => switch r.u { | ...t => 1 | C => 2 }",
        Coerces,
    ),
    (
        "type t = A | B(int)\ntype u = A | B(int) | C\ntype r = {u: u, t: t}\nlet f = r => switch r.u { | ...t as y => y | C => r.t }",
        Coerces,
    ),
    (
        "type t = A | B(int)\ntype u = A | C\ntype r = {u: u}\nlet f = r => switch r.u { | ...t => 1 | C => 2 }",
        Refuses(None),
    ),
    (
        "type a = A\ntype b = A | B\ntype t = {s: array<a>}\nlet f = r => (r.s :> array<b>)",
        Refuses(None),
    ),
    ("type a = A\nlet f = (x: bool) => (x :> a)", Refuses(None)),
    (
        "type t = A({})\nlet f = (x: t) => (x :> string)",
        Refuses(Some(Representation)),
    ),
    (
        "type r = {x: int}\ntype a = A({x: string, ...r})\ntype b = A({x: string})\nlet f = (x: a) => (x :> b)",
        Coerces,
    ),
    (
        "type r = {x: int}\ntype a = A({x: string, ...r})\ntype b = A({x: int})\nlet f = (x: a) => (x :> b)",
        Refuses(None),
    ),
    ("let f = (x: [#A(int)]) => (x :> string)", Refuses(None)),
    ("let f = (x: [#1 | #A]) => (x :> int)", Refuses(None)),
    (
        "@unboxed type t = S(float)\nlet f = (x: [#S]) => (x :> t)",
        Refuses(None),
    ),
    (
        "type a = A | B\nlet f = (c, x: [#A | #B]) => {let y = #A; let _ = if c { x } else { y }; (y :> a)}",
        Refuses(None),
    ),
    (
        "type a = A | B\nlet f = (c, x: [#A | #B]) => {let y = #A; let _ = if c { y } else { x }; (y :> a)}",
        Refuses(None),
    ),
    (
        "type a = A | B\nlet f = (y, x: [#A | #B]) => {let _ = [y, #A]; let _ = [y, x]; (y :> a)}",
        Refuses(None),
    ),
    (
        "type a = A | B\nlet f = (y, x: [#A | #B]) => {let _ = [y, #A]; let _ = [x, y]; (y :> a)}",
        Coerces,
    ),
    (
        "type a = A\nlet h = (x: [< #A | #B], y: [#A]) => {let _ = [x, y]; x}\nlet g = (y, z) => (h(y, z) :> a)",
        Refuses(None),
    ),
    (
        "type a = A\nlet h = (x: [< #A | #B], y: [#A]) => {let _ = [y, x]; x}\nlet g = (y, z) => (h(y, z) :> a)",
        Refuses(None),
    ),
    (
        "let h = (x: [< #A | #B], y: [#A]) => {let _ = [x, y]; x}\nlet g = (y, z) => (h(y, z) :> string)",
        Refuses(None),
    ),
    // A private target refuses a source of any shape.
    (
        "type b = private | A | B\nlet f = (v: [#A | #B]) => (v :> b)",
        Refuses(Some(IntoPrivate)),
    ),
    (
        "type b = private {x: int}\nlet f = (v: {\"x\": int}) => (v :> b)",
        Refuses(Some(IntoPrivate)),
    ),
    // Arguments that differ refuse the variants around them, and a field asked both ways.
    (
        "type a = A(int)\ntype b = A(string)\ntype c = C(a)\ntype d = C(b)\nlet f = (x: c) => (x :> d)",
        Refuses(None),
    ),
    (
        "type a = A(int)\ntype b = A(int)\ntype c = C(a)\ntype d = C(b)\nlet f = (x: c) => (x :> d)",
        Coerces,
    ),
    (
        "type r<'a> = {mutable v: 'a}\ntype a = A(int)\ntype b = A(string)\nlet f = (x: r<a>) => (x :> r<b>)",
        Refuses(None),
    ),
    (
        "type r<'a> = {mutable v: 'a}\ntype a = A([#X])\ntype b = A([#X | #Y])\nlet f = (x: r<a>) => (x :> r<b>)",
        Refuses(None),
    ),
    (
        "type r<'a> = {mutable v: 'a}\ntype a = A(int)\ntype b = A(int)\nlet f = (x: r<a>) => (x :> r<b>)",
        Coerces,
    ),
];

fn answers(registry: &ModuleRegistry, programs: &[(&str, Ocaml)]) {
    for (text, ocaml) in programs {
        let says = compiled(registry, &format!("{text}\n"));
        let same = match ocaml {
            Coerces => matches!(says, Says::Accepted(_)),
            Refuses(_) => matches!(&says, Says::Refused(error) if error.contains("subtype")),
        };
        assert!(same, "OCaml {ocaml:?}: {text}\n{says:?}");
    }
}

/// A type `t`, tags, and whether `[tags] :> t`. OCaml takes a tag whose text is that of a
/// constructor; here the tag has to be a case of `t` at run time too (CHECKER_DEPARTURES.md,
/// Y-1).
const TAGS: &[(&str, &str, bool)] = &[
    (
        "type t = | @as(\"01\") A | @as(\"02\") B",
        "#\"01\" | #\"02\"",
        true,
    ),
    ("@unboxed type t = S(string) | N(int)", "#1 | #a", true),
    ("@unboxed type t = S(string) | N(float)", "#1 | #a", true),
    (
        "@unboxed type t = | @as(1) A | S(string)",
        "#1 | #\"1.5\"",
        true,
    ),
    ("@unboxed type t = | @as(1.0) A | S(string)", "#1", true),
    (
        "@unboxed type t = S(string) | @as(\"1\") A | N(int)",
        "#1 | #2",
        true,
    ),
    ("@unboxed type t = O({y: int}) | S(string)", "#O", true),
    ("@unboxed type t = | @as(\"1\") A | N(unknown)", "#1", true),
    (
        "type s = string\n@unboxed type t = | @as(\"A\") S(s)",
        "#A",
        true,
    ),
    (
        "type a = unknown\n@unboxed type t = | @as(\"1\") A | @as(\"A\") N(a)",
        "#1 | #A",
        true,
    ),
    ("type t = A | B(int)", "#A", true),
    ("type t = | @as(\"1\") A | @as(\"2\") B", "#1 | #2", false),
    ("@unboxed type t = S(string)", "#a | #1", false),
    ("@unboxed type t = | @as(1) A | S(string)", "#1 | #2", false),
    ("@unboxed type t = | @as(1.5) A | S(string)", "#1", false),
    ("@unboxed type t = | @as(-1) A | S(string)", "#1", false),
    ("type t = | @as(\"1\") A | N(int)", "#1", false),
    ("type t = P(int) | Q(string)", "#P", false),
    ("type t = | A | @as(\"P\") O({\"y\": int})", "#P", false),
    ("@unboxed type t = O({y: int})", "#O", false),
    ("@unboxed type t = | @as(\"F\") F(int => int)", "#F", false),
    ("type t = A | B(int)", "#A | #B", false),
    (
        "type s = private string\n@unboxed type t = | @as(\"A\") S(s)",
        "#A",
        false,
    ),
    (
        "type s\n@unboxed type t = | @as(\"1\") A | S(s)",
        "#1",
        false,
    ),
    ("@unboxed type t = N(int) | B(bool)", "#1 | #2", false),
    ("type t = | @as(1) A | @as(2) B", "#1 | #2", false),
    ("@unboxed type t = N(int)", "#1", false),
    ("type t = A(int)", "#A(int)", false),
];

#[test]
fn a_tag_coerces_to_a_case_only() {
    let answer = |coerces| if coerces { Coerces } else { Refuses(None) };
    for &(ty, tags, coerces) in TAGS {
        let text = format!("{ty}\nlet f = (x: [{tags}]) => (x :> t)");
        answers(&ModuleRegistry::new(), &[(&text, answer(coerces))]);
        // The variant of another unit.
        let text = format!("let f = (x: [{tags}]) => (x :> Dep.t)");
        answers(&registry_of(ty), &[(&text, answer(coerces))]);
    }
}

/// A tag that a constraint makes required coerces from another file
/// (CHECKER_DEPARTURES.md, Y-2).
#[test]
fn a_required_tag_coerces_from_another_unit() {
    let held = "type both<'x> constraint 'x = [> #A | #B]
type one<'x> constraint 'x = [> #A]
type held<'b> = {of_: option<both<'b>>, value: 'b} constraint 'b = [< #A | #B]
type wrapped<'b> = W(option<both<'b>>, 'b) constraint 'b = [< #A | #B]
type maybe<'b> = {of_: option<one<'b>>, value: 'b} constraint 'b = [< #A | #B]";
    answers(
        &registry_of(held),
        &[
            ("let f = (x: Dep.held<_>) => (x.value :> string)", Coerces),
            (
                "let f = x => switch x { | Dep.W(_, value) => (value :> string) }",
                Coerces,
            ),
            (
                "type t = | @as(\"B\") Second | @as(\"A\") First\nlet f = (x: Dep.held<[#A | #B]>) => (x.value :> t)",
                Coerces,
            ),
            (
                "type t = A(int) | B(string)\nlet f = (x: Dep.held<_>) => (x.value :> t)",
                Refuses(None),
            ),
            (
                "let f = (x: Dep.maybe<_>) => (x.value :> string)",
                Refuses(None),
            ),
        ],
    );
    let here = format!("{held}\nlet f = (x: held<_>) => (x.value :> string)");
    // OCaml refuses it. A variant below a constraint of the unit itself declines. (R6b)
    let says = compiled(&ModuleRegistry::new(), &here);
    assert!(
        matches!(says, Says::Declined(Declined::PolyVariantType)),
        "{says:?}"
    );
}

#[test]
fn coercions_have_ocamls_answers() {
    answers(&ModuleRegistry::new(), COERCIONS);
}

/// What the reporter reads of a refusal is there, and nothing of a constructor that was
/// only tried.
#[test]
fn a_refusal_says_why() {
    for &(text, ocaml) in COERCIONS {
        let mut side = NewSide::new();
        let (arena, structure) = parsed(text);
        let unit = unit_of(&arena, &structure);
        let walked = side.worker.walk(&unit, &mut side.units);
        let whys = side.worker.w.coercion.contexts.iter().map(|row| row.1.why);
        let whys: Vec<Why> = whys.collect();
        match ocaml {
            Coerces => assert_eq!((walked, whys), (Ok(()), vec![]), "{text}"),
            Refuses(why) => {
                assert_eq!(walked, Err(Stop::Error), "{text}");
                assert_eq!(whys, Vec::from_iter(why), "{text}");
            }
        }
    }
}

const DEP: &str = r#"
type a = {x: int, @as("k") y: string, z?: int}
type b = {x: float, @as("k") y: string}
type p = private {x: int}
@tag("k") type v = A | @as("b") B(int) | C({m: int, @as("q") n: int})
@unboxed type u = S(string) | @as(1) One | @as(null) Null
type n = | @as(1) P | @as(2) Q
type t = {@as("0") l: int, @as("1") r: string}
module M = {
  type rec c = N | L(int, c)
}
"#;

/// Types of another unit, against one another and against those of this one.
#[test]
fn coercions_of_types_of_another_unit() {
    let registry = registry_of(DEP);
    answers(
        &registry,
        &[
            ("let f = (x: Dep.a) => (x :> Dep.b)", Coerces),
            ("let f = (x: Dep.b) => (x :> Dep.a)", Refuses(None)),
            (
                "type t = {@as(\"k\") y: string}\nlet f = (x: Dep.a) => (x :> t)",
                Coerces,
            ),
            (
                "type t = {y: string}\nlet f = (x: Dep.a) => (x :> t)",
                Refuses(None),
            ),
            ("type t = {x: int}\nlet f = (x: Dep.p) => (x :> t)", Coerces),
            (
                "type t = {x: int}\nlet f = (x: t) => (x :> Dep.p)",
                Refuses(None),
            ),
            (
                "@tag(\"k\") type v = A | @as(\"b\") B(float) | C({@as(\"q\") n: float}) | D\nlet f = (x: Dep.v) => (x :> v)",
                Coerces,
            ),
            (
                "@tag(\"k\") type v = A | @as(\"b\") B(float) | C({n: float}) | D\nlet f = (x: Dep.v) => (x :> v)",
                Refuses(None),
            ),
            (
                "@tag(\"k\") type v = A | B(int) | C({@as(\"q\") n: int})\nlet f = (x: Dep.v) => (x :> v)",
                Refuses(None),
            ),
            (
                "type v = A | @as(\"b\") B(int) | C({@as(\"q\") n: int})\nlet f = (x: Dep.v) => (x :> v)",
                Refuses(None),
            ),
            (
                "@tag(\"k\") type v = A | @as(\"b\") B(int)\nlet f = (x: v) => (x :> Dep.v)",
                Coerces,
            ),
            ("let f = (x: string) => (x :> Dep.u)", Coerces),
            ("let f = (x: int) => (x :> Dep.u)", Refuses(None)),
            ("let f = (x: Dep.u) => (x :> string)", Refuses(None)),
            ("let f = (x: Dep.n) => (x :> int)", Coerces),
            ("let f = (x: Dep.n) => (x :> string)", Refuses(None)),
            ("let f = (x: [#A]) => (x :> Dep.v)", Coerces),
            ("let f = (x: [#A | #b]) => (x :> Dep.v)", Refuses(None)),
            ("let f = (x: [#B]) => (x :> Dep.v)", Refuses(None)),
            ("let f = (x: [#Z]) => (x :> Dep.u)", Coerces),
            (
                "type t = {@as(\"0\") l: int}\nlet f = (x: Dep.t) => (x :> t)",
                Coerces,
            ),
            (
                "type rec c = L(float, c) | N\nlet f = (x: Dep.M.c) => (x :> c)",
                Coerces,
            ),
            (
                "type rec c = Dep.M.c = N | L(int, c)\nlet f = (x: Dep.M.c) => (x :> c)",
                Coerces,
            ),
        ],
    );
}

/// Two tuples of different lengths in a constructor's arguments are no error of their own
/// (`with _ ->`, compiler/ml/ctype.ml:3903, 3937): the two variants are the constraint, and
/// what was entered below them is left.
#[test]
fn a_mismatch_in_a_constructor_is_of_the_variants() {
    for text in [
        "type a = A((int, int)) | B\ntype b = A((int, int, int)) | B\nlet f = (x: a) => (x :> b)",
        "type a = A({f: 'a. ('a, (int, int)) => 'a})\ntype b = A({f: 'a. ('a, (int, int, int)) => 'a})\nlet f = (x: a) => (x :> b)",
    ] {
        let mut side = NewSide::new();
        let (arena, structure) = parsed(text);
        let unit = unit_of(&arena, &structure);
        let walked = side.worker.walk(&unit, &mut side.units);
        assert_eq!(walked, Err(Stop::Error), "{text}");
        assert_eq!(side.worker.w.coercion.constraints.len(), 1, "{text}");
        assert!(side.worker.c.scopes.is_empty(), "{text}");
    }
}

/// A member that cannot be read stops the unit with its reason, and is no refusal.
#[test]
fn a_declaration_that_is_not_read_has_no_answer() {
    let registry = registry_of(
        "module type S = {let x: int}\ntype a = {m: module(S), n: int}\ntype v = A(module(S)) | B",
    );
    for text in [
        "type t = {n: int}\nlet f = (x: Dep.a) => (x :> t)\n",
        "type t = A(int) | B\nlet f = (x: Dep.v) => (x :> t)\n",
    ] {
        let says = compiled(&registry, text);
        assert!(
            matches!(says, Says::Declined(Declined::PackageType)),
            "{text}\n{says:?}"
        );
    }
}

/// Two types are asked once a coercion, and a constructor of one is found by its name:
/// the steps grow as the program does.
#[test]
fn coercions_are_linear() {
    fn both(make: impl Fn(&str, &str) -> String) -> String {
        format!(
            "{}\n{}\nlet f = (x: a) => (x :> b)",
            make("a", "int"),
            make("b", "float")
        )
    }
    fn each(n: usize, make: impl Fn(usize) -> String, between: &str) -> String {
        (0..n).map(make).collect::<Vec<_>>().join(between)
    }
    let recursive = |n| {
        both(|name, _| {
            format!(
                "type rec {name} = | {}",
                each(n, |i| format!("C{i}({name})"), " | ")
            )
        })
    };
    let arrays = |n| {
        both(|name, _| {
            format!(
                "type rec {name} = | {}",
                each(n, |i| format!("C{i}(array<{name}>)"), " | ")
            )
        })
    };
    let records = |n| {
        both(|name, ty| {
            format!(
                "type {name} = {{{}}}",
                each(n, |i| format!("f{i}: {ty}"), ", ")
            )
        })
    };
    let backwards = |n: usize| {
        let of =
            |at: &dyn Fn(usize) -> usize| each(n, |i| format!("C{}({{x: int}})", at(i)), " | ");
        format!(
            "type a = | {}\ntype b = | {}\nlet f = (x: a) => (x :> b)",
            of(&|i| i),
            of(&|i| n - 1 - i)
        )
    };
    let nested = |n| {
        both(|name, ty| {
            let first = format!("type {name}0 = {{x: {ty}}}\n");
            let rest = each(
                n,
                |i| format!("type {name}{} = {{l: {name}{i}, r: {name}{i}}}", i + 1),
                "\n",
            );
            format!("{first}{rest}\ntype {name} = {name}{n}")
        })
    };
    let refused = |n| {
        let types = "type i = A(int)\ntype j = A(string)\n";
        let of = |ty: &str| each(n, |i| format!("f{i}: {ty}"), ", ");
        format!(
            "{types}type a = {{{}}}\ntype b = {{{}}}\nlet f = (x: a) => (x :> b)",
            of("i"),
            of("j")
        )
    };
    let tags = |n| {
        let rows = each(n, |i| format!("#C{i}"), " | ");
        let cases = each(n, |i| format!("C{i}"), " | ");
        format!("type b = | {cases}\nlet f = (x: [{rows}]) => (x :> b)")
    };
    /// The program of a size.
    type Make<'a> = &'a dyn Fn(usize) -> String;
    let programs: [(&str, Make<'_>, bool); 7] = [
        ("recursive variants", &recursive, true),
        ("through arrays", &arrays, true),
        ("records", &records, true),
        ("inline records backwards", &backwards, true),
        ("nested records", &nested, true),
        ("a refused pair", &refused, false),
        ("tags", &tags, true),
    ];
    for (what, make, coerces) in programs {
        let count = |n| {
            let text = make(n);
            let mut side = NewSide::new();
            let (arena, structure) = parsed(&text);
            let unit = unit_of(&arena, &structure);
            steps::scope(|| {
                let walked = side.worker.walk(&unit, &mut side.units);
                assert_eq!(walked.is_ok(), coerces, "{what}: {walked:?}");
            })
        };
        let (small, large) = (count(1_000), count(10_000));
        println!("{what}: {small} {large}");
        assert!(large <= 11 * small, "{what}: {small} {large}");
        assert!(small <= 200_000, "{what}: {small}");
    }
}
