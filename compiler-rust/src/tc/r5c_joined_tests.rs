//! Units in which two forms of the bridge meet: polymorphic variants in the modules of a
//! unit, below hidden values, and read by GenType (R5c, CHECKER_REWRITE.md 10.24).

use super::r5c_fork_tests::{Road, both, none_differs};
use super::r5c_gentype_tests::{alone, annotated, gentyped, library};
use crate::driver::checker_probe::compiled;
use crate::driver::{CheckerChoice, CompilerOptions};

/// Each is compiled with its annotations and without them.
const ROWS: &[&str] = &[
    // A type of the module in a tag: `t` in `M`, `M.t` outside; written and inferred.
    "module M = {\n  type t = A | B(int)\n  @genType type r = [#a(t) | #b]\n  @genType let x: r = #a(A)\n  @genType let y = #a((B(1): t))\n  @genType let f = (z: [#a(t) | #c(t, int)]) => z\n}\n@genType type r = [#a(M.t) | #b]\n@genType let x = M.x\n@genType let y = M.y\n@genType let f = (z: [#a(M.t) | #c(M.t, int)]) => M.f(z)\n@genType let g = (z: M.r): r => z",
    // An inferred row, open and closed, in a module and through it.
    "module M = {\n  type t = {a: int}\n  @genType let f = x => switch x {\n    | #a({a}) => a\n    | #b(n) => n\n  }\n  @genType let g = x => switch x {\n    | #a => 1\n    | _ => 2\n  }\n  module N = {\n    @genType let h = f\n    @genType let k = (#b(1), #a({a: 2}))\n  }\n}\n@genType let f = M.f\n@genType let g = (M.g, M.N.h, M.N.k)",
    // One type of the unit read from three places in one item each.
    "type t = int\nmodule M = {\n  type t = string\n  module N = {\n    type t = array<int>\n    @genType let x = (a: [#a(t)]) => a\n  }\n  @genType let x = (a: [#a(t) | #b(N.t)]) => (a, N.x)\n}\n@genType let x = (a: [#a(t) | #b(M.t) | #c(M.N.t)]) => (a, M.x)",
    // A named row with arguments, an inherited one, through an alias and an open.
    "module M = {\n  @genType type r<'a> = [#a('a) | #b]\n  @genType type s = [r<int> | #c]\n  @genType let x: r<string> = #b\n}\nmodule A = M\n@genType let y = (z: A.r<int>, w: A.s) => (z, w)\n@genType type u = [A.r<Far.t> | #d]\nopen A\n@genType let z = (z: r<int>): s => (z :> s)",
];

/// The last of [`ROWS`] without its coercion, and rows that are private.
const PRIVATE: &[&str] = &[
    "module M = {\n  @genType type r<'a> = [#a('a) | #b]\n  @genType type s = [r<int> | #c]\n  @genType let x: r<string> = #b\n}\nmodule A = M\n@genType let y = (z: A.r<int>, w: A.s) => (z, w)\n@genType type u = [A.r<Far.t> | #d]\nopen A\n@genType let z = (z: r<int>, x) => (z, x)",
    "module M = {\n  @genType type t = private [> #a]\n  @genType let f = (x: t) => x\n  @genType let g = (x: t) => switch x {\n    | #a => 1\n    | _ => 2\n  }\n}\n@genType let f = M.f\n@genType let g = (x: M.t) => M.g(x)",
    "module M = {\n  type u = A\n  type t<'a> = private [> #a('a) | #b(u)]\n  module N = {\n    type t = private [< #a | #c(u)]\n    @genType let f = (x: t, y) => (x, y)\n  }\n  @genType let f = (x: t<u>, y: N.t) => (x, y)\n}\n@genType let f = (x: M.t<int>, y: M.N.t) => (x, y, M.f)\n@genType type v = M.t<M.u>",
    "type t = private [> #a]\nmodule M = {\n  type u = t\n  type t = private [> #b]\n  @genType let f = (x: u, y: t) => (x, y)\n}\nmodule A = M\n@genType let f = (x: t, y: A.t, z: A.u) => (x, y, z, A.f)",
];

/// A hidden value whose type is a row.
const HIDDEN: &[&str] = &[
    "module M = {\n  type t = private [> #a]\n  let x = (y: t) => y\n  let x = [x]\n  @genType let z = 1\n}\n@genType let z = (M.x, M.z)",
    "module M = {\n  type u = A\n  @genType let x = #a((A: u))\n  @genType let x = switch x {\n    | #a(y) => #b(y)\n  }\n  @genType let y = x\n  let f = x => switch x {\n    | #a => 1\n    | #b => 2\n  }\n  @genType let f = (g, x) => (f(x), g)\n}\n@genType let x = (M.x, M.y)\n@genType let f = M.f",
    "%%private(\n  let x: [#a(int)] = #a(1)\n  let x: ([#a(int)], [#b]) = (x, #b)\n)\nmodule M = {\n  %%private(let x = [x])\n  @genType let y = x\n}\n@genType let y = (x, M.y)",
];

const COMPONENTS: &[&str] = &[
    "module Button = {\n  type size = Small | Big\n  @genType @react.component\n  let make = (~kind: [#primary | #other(size)], ~at=#left, ~label: option<[#a | #b]>=?) => {\n    let _ = (kind, at, label)\n    React.string(\"a\")\n  }\n}\n@genType let make = Button.make\nmodule Other = {\n  @genType @react.component\n  let make = (~kind) => Button.make({kind: kind})\n}",
    "module M = {\n  type t = private [> #a]\n  let make = 1\n  @genType @react.component\n  let make = (~kind: t, ~on) => {\n    let _ = (kind, on(#b), make)\n    React.string(\"a\")\n  }\n  let after = #c\n}\n@genType let y = (M.make, M.after)",
];

fn bare(texts: &[&str]) -> Vec<String> {
    texts
        .iter()
        .map(|text| text.replace("@genType ", ""))
        .collect()
}

#[test]
fn a_row_in_a_module_compiles_as_todays() {
    let _alone = alone();
    let library = library();
    let components = CompilerOptions {
        jsx_version: Some(4),
        ..gentyped(&[])
    };
    for (texts, options) in [
        (&ROWS[..3], gentyped(&[])),
        (PRIVATE, gentyped(&[])),
        (HIDDEN, gentyped(&[])),
        (COMPONENTS, components),
    ] {
        annotated(&library, &options, texts, Road::New);
        let bare = bare(texts);
        let bare: Vec<&str> = bare.iter().map(String::as_str).collect();
        annotated(&library, &options, &bare, Road::New);
    }
    // A coercion has no tree yet.
    annotated(&library, &gentyped(&[]), &ROWS[3..], Road::Old);
}

/// A second unit reads each of them, whichever road it went.
#[test]
fn a_row_of_a_module_is_read_from_another_unit_as_todays() {
    let _alone = alone();
    let readers = [
        (
            ROWS[0],
            "@genType let x = Shown.M.x\n@genType let f = (a: Shown.M.r, b: [#a(Shown.M.t)]) => (a, b, Shown.y)\nmodule K = {\n  module M = Shown.M\n  @genType let g = (a: M.r) => switch a {\n    | #a(A) => 1\n    | #a(B(n)) => n\n    | #b => 2\n  }\n}",
        ),
        (
            PRIVATE[1],
            "@genType let f = (a: Shown.M.t) => switch a {\n  | #a => 1\n  | _ => Shown.M.g(a)\n}\nmodule K = {\n  open Shown.M\n  @genType let g = (a: t) => (a, f)\n}",
        ),
        (
            PRIVATE[2],
            "module A = Shown.M\n@genType let f = (a: A.t<int>, b: A.N.t) => (a, b, A.f)",
        ),
        (
            HIDDEN[1],
            "@genType let y = (Shown.M.x, Shown.M.y, Shown.M.f(1, #b))",
        ),
        (
            COMPONENTS[0],
            "@genType let make = Shown.Button.make\nlet y = Shown.Other.make",
        ),
    ];
    let mut wrong = Vec::new();
    for (shown, reader) in readers {
        for checker in [CheckerChoice::Old, CheckerChoice::New] {
            let on = CompilerOptions {
                checker,
                jsx_version: Some(4),
                ..gentyped(&[])
            };
            let mut library = library();
            library.add("Shown", shown, &on).expect(shown);
            assert_eq!(compiled(), checker == CheckerChoice::New, "{shown}");
            match both(&library.registry, on, false, reader) {
                Ok(same) if same.road == Road::New => {}
                Ok(_) => wrong.push(format!("{reader}\n--- by the old road")),
                Err(difference) => wrong.push(difference),
            }
        }
    }
    none_differs(&wrong);
}
