//! Tests of R6e's step 5 (CHECKER_REWRITE 10.25, decisions 192 to 196): spreads in
//! records. Under `both` the driver compares the verdicts of the two checkers and
//! what they publish, whole; the answers written here are OCaml's.

use super::decl_oracle::{NewSide, parsed, unit_of};
use super::r6e_tests::{Says, compiled};
use super::steps;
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
        "type a = {x: int}\ntype b = {z: int, ...a}\nlet f = v => v.x + v.z",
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
        "@@warning(\"+30\")\ntype a = {x: int}\ntype rec b = {...a} and c = {x: int}",
        Accepts,
    ),
    (
        "@@warning(\"+30\")\ntype rec b = {x: int, y: int} and c = {y: int}",
        Accepts,
    ),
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
        "type a<'t> = {o: {\"m\": 't}, p?: 't, mutable q: [#A('t) | #B]}\ntype b = {...a<int>}\nlet g = (v: b) => v.q = #A(1)",
        Accepts,
    ),
    (
        "type a = {o: {\"m\": int}}\ntype b = {...a}\nlet f = (v: b): {\"m\": int} => v.o",
        Accepts,
    ),
];

fn answers(registry: &ModuleRegistry, programs: &[(&str, Ocaml)]) {
    for (text, ocaml) in programs {
        let says = compiled(registry, &format!("{text}\n"));
        let same = match ocaml {
            Accepts => matches!(says, Says::Accepted(_)),
            Refuses => matches!(says, Says::Refused(_)),
        };
        assert!(same, "OCaml {ocaml:?}: {text}\n{says:?}");
    }
}

#[test]
fn record_spreads_have_ocamls_answers() {
    answers(&ModuleRegistry::new(), RECORD_SPREADS);
}

/// OCaml takes the empty binder off the field of an object that is put through
/// arguments (compiler/ml/record_type_spread.ml:43), so it refuses the first two of
/// these, `{"m": int}` against itself, and stops with an assertion at the third
/// (compiler/ml/typecore.ml:2559). Today's checker takes it off too, but refuses
/// neither; the third is not asked of it.
#[test]
fn an_object_in_a_spread_record_stays_one() {
    let registry = ModuleRegistry::new();
    const SPREAD: &str = "type a<'t> = {o: {\"m\": 't}}\ntype b = {...a<int>}\n";
    for text in [
        "let v: b = {o: {\"m\": 1}}",
        "let f = (v: b): {\"m\": int} => v.o",
    ] {
        let says = compiled(&registry, &format!("{SPREAD}{text}\n"));
        assert!(matches!(says, Says::Accepted(_)), "{text}\n{says:?}");
    }
    let text = format!("{SPREAD}let f = (v: b) => v.o[\"m\"] + 1\n");
    let (arena, structure) = parsed(&text);
    let mut side = NewSide::new();
    let checked = side
        .worker
        .check_unit(&unit_of(&arena, &structure), &mut side.units);
    assert!(checked.is_ok());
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

/// The labels of a record of another unit, and those it has by a spread itself.
#[test]
fn a_record_of_another_unit_is_spread() {
    let mut registry = ModuleRegistry::new();
    let options = CompilerOptions {
        nopervasives: true,
        ..Default::default()
    };
    let dep = compile_source_in_process(DEP, "Dep.res", "Dep", &options, &registry, false, None);
    let unit = dep.expect("compiles").pers_struct.expect("published");
    let info = crate::cmi::persistent_env::InMemoryModuleInfo::new(
        "Dep.res".into(),
        true,
        Default::default(),
        false,
    );
    registry.register_module_arc("Dep", unit, info);
    answers(
        &registry,
        &[
            ("type b = {...Dep.r<int>}", Accepts),
            (
                "type b<'x> = {a: 'x, ...Dep.r<'x>, c: int}\nlet f = (v: b<int>) => v.x + v.a",
                Accepts,
            ),
            ("type b = {...Dep.again}\nlet f = (v: b) => v.more", Accepts),
            (
                "type b = {...Dep.again}\ntype c = {...b, last: b}\nlet f = (v: c) => v.last.x + v.x",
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

/// A record of `n` labels spread, a spread of it spread again, `n` spreads of one
/// label, and `n` records that each spread the one before.
#[test]
fn spreads_are_linear() {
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
    for (what, make) in [
        ("one record", &wide as &dyn Fn(usize) -> String),
        ("many spreads", &many),
        ("a chain of spreads", &chain),
    ] {
        let (small, large) = (count(&make(1_000)), count(&make(10_000)));
        println!("{what}: {small} {large}");
        assert!(large <= 11 * small, "{what}: {small} {large}");
        assert!(small <= 150 * 1_000, "{what}: {small}");
    }
}
