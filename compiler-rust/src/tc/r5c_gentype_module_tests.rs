//! Units with a GenType annotation and a module, by the new road (R5c, CHECKER_REWRITE.md
//! 10.24): a type is written with the name it has where it is read (`M_t`, `t` in `M`).

use super::decl_oracle::{Library, Rng};
use super::r5c_fork_tests::{
    Ended, Road, both, both_but_for_sharing, both_or_refused, none_differs, outcome,
};
use super::r5c_gentype_tests::{alone, annotated, gentyped, library};
use super::steps;
use crate::driver::checker_probe::compiled;
use crate::driver::{CheckerChoice, CompilerOptions, compile_source_in_process};
use crate::js_ir::source_map::SourceMapMode;
use std::rc::Rc;

/// The units of `tests/gentype_tests/module-types`, whose files are compared with OCaml's
/// (`scripts/test_gentype_output_parity.sh`), have these forms.
const MODULES: &[&str] = &[
    "module M = {\n  @genType type t = int\n  @genType let x: t = 1\n}",
    "module M = {\n  type t = {a: int}\n  @genType let f = (x: t) => x.a\n}\n@genType let g = M.f\n@genType type u = M.t",
    "module M = {\n  module N = {\n    @genType type t<'a> = array<'a>\n    @genType let f = (x: t<'k>, ~n=1) => (x, n)\n  }\n  @genType type u = N.t<int>\n}\n@genType let h = (x: M.u) => M.N.f(x)",
    "@genType module M = {\n  let x = 1\n  type t = string\n}\nlet y = 2",
    "@genType.as(\"Named\") module M = {\n  @genType type t = A | B(Far.t)\n}\n@genType let b = M.A",
    "@@genType\nmodule M = {\n  type t = int\n  let x = 1\n  module N = {\n    let y = x\n  }\n}",
    "module M = {\n  @@genType\n  type t = int\n  let x = 1\n}\ntype u = M.t",
    "module M = {\n  @genType.import(\"./m\") external f: Far.u<_, int> => int = \"f\"\n  @genType.import(\"./m\") @module(\"./m\") external g: int => int = \"g\"\n}\n@genType let h = M.f",
    "type t = int\nmodule M = {\n  type t = string\n  @genType let f = (x: t) => x\n}\n@genType let g = (x: t, y: M.t) => (x, y)",
    "module M = {\n  type t = string\n}\nopen M\n@genType let g = (x: t) => x\n@genType type u = t",
    "module M = {\n  @genType let x = 1\n}\n@genType let y = M.x",
    // An alias of another unit, of a module in one, and of a module of this unit.
    "@genType module M = Far\n@genType let y = M.one",
    "module M = Far\n@genType let g = (x: M.t) => x",
    "module M = Far\nlet x = 1",
    "@genType module M = Far\n@genType let g = (x: M.u<int, M.mine>) => x",
    "module M = Far.N\n@genType let g = (x: M.d<int>) => x\n@genType type u = M.d<string>",
    "module M = Far\nmodule K = M.N\n@genType let g = (x: K.d<int>) => x",
    "module A = {\n  @genType type t = int\n  @genType let x = 1\n}\nmodule B = A\n@genType let g = (x: B.t) => x\n@genType let y = B.x",
    "module A = {\n  module I = {\n    type t = int\n    let x: t = 1\n  }\n}\n@genType module B = A.I\nmodule C = {\n  module D = B\n  @genType let z = (x: D.t) => x\n}",
    "module Far = Far\n@genType let g = (x: Far.t) => x",
    "module M = {\n  exception E(int)\n  @genType let f = x => throw(E(x))\n}\n@genType let e = M.E(1)",
    // An alias of an alias of a module and of a unit, and one that is bound again in a module.
    "module A = Far\nmodule B = A\n@genType module C = B\n@genType let g = (x: C.t, y: B.N.d<A.t>) => (x, y)\n@genType type u = B.u<C.t, A.t>",
    "module A = {\n  type t = int\n}\nmodule B = A\nmodule C = {\n  module B = {\n    type t = string\n  }\n  module D = B\n  @genType let y = (x: D.t, z: B.t) => (x, z)\n}\n@genType let y = (x: B.t, z: C.B.t, w: C.D.t) => (x, z, w)",
    // Two modules that have a type of one name, and a module that has the name of a type.
    "module M = {\n  type t = {a: int}\n}\nmodule T = {\n  type t = {b: string}\n}\ntype t = M.t\n@genType let g = (x: M.t, y: T.t, z: t) => (x.a, y.b, z.a, x, y, z)",
    // One node of a type that two structures name differently: a type that is not
    // generalized has no instances (the `visit` of `bridge::types::Placed`).
    "@val external make: unit => array<'a> = \"make\"\n@val external put: (array<'a>, 'a) => unit = \"put\"\nmodule M = {\n  type t = A | B(int)\n  @genType let r = make()\n  put(r, A)\n  module K = {\n    type t = int\n    @genType let p = r\n    @genType let q = (r, (1: t))\n  }\n}\n@genType let u = M.r",
    // A name that is bound again between two values.
    "module M = {\n  type t = int\n}\n@genType let x = (y: M.t) => y\nmodule N = {\n  type t = string\n  @genType let x = (y: M.t, z: t) => (y, z)\n}\n@genType let x = x(1)\n@genType let x = (N.x, x)",
    // A type of the structure around, inferred and written, and what is hidden by one.
    "type t = {a: int}\ntype u = B(t)\nmodule M = {\n  @genType let f = x => x.a\n  @genType let g = (x: u) => {\n    let B(y) = x\n    y\n  }\n  type t = string\n  @genType let h = (x: t, y: u) => (x, y, f)\n  @genType type v = (t, u)\n}",
    // Values whose type is that of a constructor or a record of the module, not a written one.
    "module M = {\n  type t = A | B(int)\n  type r = {a: t}\n  @genType let x = A\n  @genType let y = {a: x}\n  @genType let z = [y.a, B(1)]\n}\n@genType let x = M.x\n@genType let y = (M.A, M.y.a, M.z)\nmodule N = {\n  @genType let x = M.x\n  @genType let y = {M.a: x}\n}\nopen M\n@genType let z = (A, x, y)",
    "type t = A\n@genType let f = x => switch x { | A => 1 }\nmodule M = {\n  type t = B\n  @genType let f = x => switch x { | B => 1 }\n  @genType let g = (A, B)\n  module N = {\n    @genType let g = (B, A, f)\n  }\n  @genType let h = (B, N.g)\n}\n@genType let g = (A, M.B, M.f, M.h)",
    // Variables that are written.
    "module M = {\n  @genType type t<'a> = {x: 'a, y?: int}\n  @genType let f = (x: t<'k>, y: 'l, z: 'k) => (x, y, z)\n  @genType let g = x => {x: x}\n}\n@genType let h = (x: M.t<'z>, y: 'z) => M.f(x, 1, y)",
    // The tags of an inferred type are in order beside an alias too.
    "module T = {\n  @genType let f = (x: [#z | #b | #a]) => x\n  module K = Far.N\n}",
];

/// Used where a value is thrown.
const THROW: &str = "@val external throw: exn => 'a = \"t\"\n";

/// Annotations in the modules of a unit and types behind them.
#[test]
fn a_module_with_annotations_compiles_as_todays() {
    let _alone = alone();
    let library = library();
    let texts: Vec<String> = MODULES
        .iter()
        .map(|text| format!("{THROW}{text}"))
        .collect();
    let texts: Vec<&str> = texts.iter().map(String::as_str).collect();
    for opens in [&[][..], &["Far"][..]] {
        annotated(&library, &gentyped(opens), &texts, Road::New);
    }
    // The new checker has no inline record yet.
    let inline = "module M0 = {\n  type t = int\n}\nmodule M = {\n  \
        type t<'a> = A({x: 'a, y?: int}) | B(array<'a>)\n  \
        @genType type u<'b> = {c: t<'b>, d: array<M0.t>}\n  \
        @genType type v = E({f: t<int>, g: M0.t})\n  @genType let g = x => A({x: x})\n}";
    annotated(&library, &gentyped(&[]), &[inline], Road::Old);
}

/// The file the new road writes for `text`.
fn written(library: &Library, text: &str) -> String {
    let on = CompilerOptions {
        checker: CheckerChoice::New,
        ..gentyped(&[])
    };
    let done = compile_source_in_process(
        text,
        "Case.res",
        "Case",
        &on,
        &library.registry,
        false,
        None,
    );
    let gentype = format!("{:#?}", done.expect(text).gentype);
    let _ = compiled();
    gentype
}

/// Types of another unit behind its aliases, as a value has them and as they are written.
/// Each comes with what OCaml's GenType writes.
#[test]
fn a_type_behind_the_aliases_of_a_unit_has_ocamls_name() {
    let _alone = alone();
    let lib = "module M = {\n  type o = O\n  module I = {\n    type t = T(o)\n    \
        let v = T(O)\n    let w = (T(O), O)\n  }\n  module K = I\n}\n\
        module Top = M\nmodule W = {\n  module T = Top\n}";
    let mut wrong = Vec::new();
    for (mid, before, path, value, files) in [
        (
            "module Q = Lib.Top",
            "module Q = Lib.Top\n",
            "Q.K",
            "e: [Lib_Top_K_t, Lib_M_o]",
            ["Top_K_t as Lib_Top_K_t", "M_o as Lib_M_o"],
        ),
        (
            "open Lib.W\nmodule Q = T.K",
            "module A1 = Mid.Q\nmodule A2 = A1\n",
            "A2",
            "e: [Mid_Q_t, Lib_M_o]",
            ["Q_t as Mid_Q_t", "M_o as Lib_M_o"],
        ),
    ] {
        let mut library = Library::new(&[]);
        library.add("Lib", lib, &gentyped(&[])).expect("a library");
        library.add("Mid", mid, &gentyped(&[])).expect("a library");
        let text = format!(
            "{before}@genType let e = {path}.w\n\
             @genType let f = (x: {path}.t) => (x, e)\n@genType type u = array<{path}.t>"
        );
        match both(&library.registry, gentyped(&[]), false, &text) {
            Ok(same) if same.road == Road::New => {}
            Ok(same) => wrong.push(format!("{text}\n--- {:?}", same.answer)),
            Err(difference) => wrong.push(difference),
        }
        let file = written(&library, &text);
        for part in [value].iter().chain(&files) {
            if !file.contains(part) {
                wrong.push(format!("{text}\n--- without {part}\n{file}"));
            }
        }
    }
    none_differs(&wrong);
}

/// `module type of` copies a signature with its stamps, so `M` has a binder in `W` and one in
/// the copy, and `A.M.o` is not `W.M.o`. Each comes with what OCaml's GenType writes. Of a
/// module typed by name the new checker cannot tell the types of the module type yet (R6d):
/// it leaves the unit to today's, also behind an alias.
#[test]
fn a_type_of_a_copied_signature_is_that_of_its_module() {
    let _alone = alone();
    let mut wrong = Vec::new();
    for (copy, road) in [
        ("module A: module type of W = W", Road::New),
        (
            "module type T = module type of W\nmodule A: T = W",
            Road::Old,
        ),
    ] {
        let mid = format!(
            "module W = {{\n  module M = {{\n    type o = O\n    module I = {{\n      type t = T(o)\n      \
             let v = T(O)\n      let w = (T(O), O)\n    }}\n  }}\n  module N = M\n  module N2 = N\n}}\n\
             {copy}\nmodule B = {{\n  module type T = module type of W\n  module A: T = W\n}}\nmodule Q = A.N2.I"
        );
        let mut library = Library::new(&[]);
        library.add("Mid", &mid, &gentyped(&[])).expect("a library");
        let text = "@genType let e = Mid.Q.w";
        match both(&library.registry, gentyped(&[]), false, text) {
            Ok(same) if same.road == road => {}
            Ok(same) => wrong.push(format!("{copy}\n--- {:?}", same.answer)),
            Err(difference) => wrong.push(difference),
        }
        let file = written(&library, text);
        if !file.contains("e: [Mid_Q_t, Mid_A_M_o]") {
            wrong.push(format!("{copy}\n{file}"));
        }
        // OCaml refuses each: `Mid.A.M.o` is neither `Mid.W.M.o` nor `Mid.B.A.M.o`.
        for text in [
            "let (_, o) = Mid.Q.w\nlet p: Mid.W.M.o = o",
            "let (_, o) = Mid.Q.w\nlet p: Mid.B.A.M.o = o",
            "let p: Mid.Q.t = T(Mid.W.M.O)",
            "let (a, _) = Mid.Q.w\nlet p: Mid.W.M.I.t = a",
        ] {
            match both_or_refused(&library.registry, gentyped(&[]), false, text) {
                Ok(same) if same.error.is_some() => {}
                Ok(_) => wrong.push(format!("{copy}\n{text}\n--- accepted")),
                Err(difference) => wrong.push(difference),
            }
        }
    }
    none_differs(&wrong);
}

/// The types of a copy are not those of the module, for a second unit and for a third that
/// reads them through it. One of each four has to compile, so types that are no one's show
/// too. OCaml has the same answers.
#[test]
fn a_copied_signature_has_types_of_its_own() {
    let _alone = alone();
    let mut wrong = Vec::new();
    // Abstract types, and constructors behind an alias of an alias.
    let hidden = (
        "module W: {\n  module M: {\n    type o\n    let v: o\n  }\n  module N: {\n    let w: M.o\n    \
         let f: M.o => int\n  }\n} = {\n  module M = {\n    type o = int\n    let v = 1\n  }\n  \
         module N = {\n    let w = 1\n    let f = x => x\n  }\n}",
        [
            ("U.A.N.f(U.A.M.v)", true),
            ("U.W.N.f(U.A.N.w)", false),
            ("U.A.N.f(U.W.N.w)", false),
            ("[U.A.N.w, U.W.M.v]", false),
        ],
    );
    let shown = (
        "module W = {\n  module M = {\n    type o = O\n    module I = {\n      type t = T(o)\n      \
         let v = T(O)\n    }\n  }\n  module N = M\n  module N2 = N\n}",
        [
            ("[U.A.N2.I.T(U.A.M.O), U.A.N2.I.v]", true),
            ("U.W.N2.I.T(U.A.M.O)", false),
            ("U.A.N2.I.T(U.W.M.O)", false),
            ("[U.A.N2.I.v, U.W.N2.I.v]", false),
        ],
    );
    for ((module, texts), copy) in [hidden, shown].into_iter().flat_map(|program| {
        [
            "module A: module type of W = W",
            "module type T = module type of W\nmodule A: T = W",
            "module A = {\n  include (W: module type of W)\n}",
            "module F = (X: {}): (module type of W) => W\nmodule A = F({})",
        ]
        .map(|copy| (program, copy))
    }) {
        let mut library = Library::new(&[]);
        for (name, text) in [
            ("Mid", format!("{module}\n{copy}").as_str()),
            ("Alias", "module W = Mid.W\nmodule A = Mid.A"),
            (
                "Inside",
                "module W = {\n  include Mid.W\n}\nmodule A = {\n  include Mid.A\n}",
            ),
            (
                "Opened",
                "open Mid\nmodule W = {\n  include W\n}\nmodule A = A",
            ),
        ] {
            library.add(name, text, &gentyped(&[])).expect(name);
        }
        for unit in ["Mid", "Alias", "Inside", "Opened"] {
            for (text, accepted) in texts {
                let text = format!("let r = {}", text.replace("U.", &format!("{unit}.")));
                match both_or_refused(&library.registry, gentyped(&[]), false, &text) {
                    Ok(same) if same.error.is_none() == accepted => {}
                    Ok(same) => wrong.push(format!("{copy}\n{text}\n--- {:?}", same.error)),
                    Err(difference) => wrong.push(format!("{copy}\n{difference}")),
                }
            }
        }
    }
    none_differs(&wrong);
}

/// Finding 76: a module of this unit whose alias goes through one of another unit. OCaml's
/// GenType writes the annotated types behind it, ours on both roads none, so this is no
/// matter of the new checker. When that is repaired this test fails: then `through` too must
/// have the line of `direct`.
#[test]
fn the_types_behind_an_alias_through_one_of_a_unit_are_not_generated() {
    let _alone = alone();
    let mut library = Library::new(&[]);
    let shown = "module A = {\n  @genType type t<'a> = {f: 'a}\n  let v = {f: 2}\n}\nmodule B = A";
    let added = library.add("Shown", shown, &gentyped(&[]));
    added.expect("a library");
    let [through, direct] =
        ["B", "A"].map(|name| format!("module M = Shown.{name}\n@genType let b = 4"));
    annotated(&library, &gentyped(&[]), &[&through, &direct], Road::New);
    // OCaml has it in the file of both.
    let line = "export type M_t<a> = { readonly f: a };";
    assert!(written(&library, &direct).contains(line));
    let file = written(&library, &through);
    assert!(file.contains("export const b: number"), "{file}");
    assert!(!file.contains("M_t"), "{file}");
}

/// What a name stands for.
#[derive(Clone)]
enum Entry {
    /// How many parameters it has.
    Type(String, usize),
    /// What is in it, and for an alias the names of the modules it goes through.
    Module(String, Rc<Vec<Entry>>, Rc<Vec<String>>),
    Value(String),
}

impl Entry {
    fn is(&self, other: &Entry) -> bool {
        match (self, other) {
            (Entry::Type(name, _), Entry::Type(other, _))
            | (Entry::Module(name, ..), Entry::Module(other, ..))
            | (Entry::Value(name), Entry::Value(other)) => name == other,
            _ => false,
        }
    }
}

/// What can be named, with the path to it: of one name the last.
fn paths(scope: &[Entry], before: &str, out: &mut Vec<(String, Entry)>) {
    for (at, entry) in scope.iter().enumerate() {
        if scope[at + 1..].iter().any(|later| entry.is(later)) {
            continue;
        }
        let (Entry::Type(name, _) | Entry::Module(name, ..) | Entry::Value(name)) = entry;
        out.push((format!("{before}{name}"), entry.clone()));
        if let Entry::Module(name, inside, _) = entry {
            paths(inside, &format!("{before}{name}."), out);
        }
    }
}

/// The names a lookup of the module at `path` goes through, those of the aliases on it too.
fn passes(scope: &[Entry], path: &str) -> Vec<String> {
    let (mut scope, mut through) = (scope, Vec::new());
    for part in path.split('.') {
        let named = scope.iter().rev().find_map(|entry| match entry {
            Entry::Module(name, inside, by) if name == part => Some((inside, by)),
            _ => None,
        });
        let (inside, by) = named.expect("a path of `paths`");
        through.push(part.to_string());
        through.extend(by.iter().cloned());
        scope = inside;
    }
    through
}

/// An alias in `inside`, at any depth, goes through a module `name`.
fn leads_to(inside: &[Entry], name: &str) -> bool {
    inside.iter().any(|entry| match entry {
        Entry::Module(_, inside, by) => {
            by.iter().any(|part| part == name) || leads_to(inside, name)
        }
        _ => false,
    })
}

/// A program of modules in modules, aliases, opens and annotations, whose types have few
/// names. Neither it nor its library has a `module type of`
/// ([`a_type_of_a_copied_signature_waits_for_its_binder`]).
struct Program {
    rng: Rng,
    text: String,
    scope: Vec<Entry>,
    next: u32,
    /// Aliases left out, on which GenType never ends, OCaml's neither (finding 63): it looks
    /// up what an alias stands for by its name, and finds a module around the alias, or that
    /// alias again. So one that goes, itself or by an alias in its target, through a name of a
    /// module around it, and one with the name that an alias in its target goes through.
    left_out: u32,
    /// The tags are written by name: see [`Program::new`].
    by_name: bool,
    /// A module has an alias in it.
    copied: bool,
}

impl Program {
    /// Today's checker has the tags of a module's value out of order when an alias in the
    /// module goes into another module, also by an `open`
    /// ([`the_tags_of_a_module_with_an_alias_are_not_in_ocamls_order_today`]), so the tags of
    /// such a program are written in that order. When it is repaired this is `written(.., false)`.
    fn new(seed: u64) -> Program {
        match Program::written(seed, false) {
            program if program.copied => Program::written(seed, true),
            program => program,
        }
    }

    fn written(seed: u64, by_name: bool) -> Program {
        let named = |name: &str, arity| Entry::Type(name.into(), arity);
        let far = vec![
            named("t", 0),
            named("u", 2),
            named("mine", 0),
            named("again", 1),
            named("phantom", 3),
            Entry::Module("N".into(), Rc::new(vec![named("d", 1)]), Rc::default()),
            Entry::Value("one".into()),
            Entry::Value("same".into()),
        ];
        let mut program = Program {
            rng: Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) ^ 0x6E7470),
            text: String::new(),
            scope: vec![Entry::Module("Far".into(), Rc::new(far), Rc::default())],
            next: 0,
            left_out: 0,
            by_name,
            copied: false,
        };
        let count = 4 + program.rng.below(6);
        program.items(count, &mut Vec::new());
        program
    }

    fn one_of(&mut self, wanted: impl Fn(&Entry) -> bool) -> Option<(String, Entry)> {
        let mut all = Vec::new();
        paths(&self.scope, "", &mut all);
        all.retain(|(_, entry)| wanted(entry));
        match all.len() as u64 {
            0 => None,
            count => Some(all.swap_remove(self.rng.below(count) as usize)),
        }
    }

    fn fresh(&mut self) -> u32 {
        self.next += 1;
        self.next
    }

    /// A type whose variables are of `variables`.
    fn ty(&mut self, variables: &[&str], depth: u32) -> String {
        match self.rng.below(if depth > 2 { 2 } else { 12 }) {
            0 => "int".into(),
            1 => "string".into(),
            2 if !variables.is_empty() => {
                variables[self.rng.below(variables.len() as u64) as usize].into()
            }
            3 => format!("array<{}>", self.ty(variables, depth + 1)),
            4 => {
                let parts = [0; 2].map(|_| self.ty(variables, depth + 1));
                format!("({})", parts.join(", "))
            }
            5 => {
                let parts = [0; 2].map(|_| self.ty(variables, depth + 1));
                // Not in the order of the names, and the last two not in that of OCaml's
                // table either.
                let tags = match self.rng.below(4) {
                    _ if self.by_name => "#a({}) | #b | #c({'}, int)",
                    0 => "#a({}) | #b | #c({'}, int)",
                    1 => "#c({'}, int) | #a({}) | #b",
                    2 => "#z | #a({}) | #w({'}) | #y",
                    _ => "#Linear({}) | #Exponential | #z({'})",
                };
                let tags = tags.replace("{}", &parts[0]).replace("{'}", &parts[1]);
                format!("[{tags}]")
            }
            _ => match self.one_of(|entry| matches!(entry, Entry::Type(..))) {
                Some((path, Entry::Type(_, arity))) if arity > 0 => {
                    let args: Vec<_> = (0..arity).map(|_| self.ty(variables, depth + 1)).collect();
                    format!("{path}<{}>", args.join(", "))
                }
                Some((path, _)) => path,
                None => "int".into(),
            },
        }
    }

    fn annotation(&mut self) -> &'static str {
        match self.rng.below(8) {
            0..5 => "@genType ",
            5 => "@genType.as(\"Said\") ",
            _ => "",
        }
    }

    /// `count` items in the modules `around`; what they declare is added to the scope.
    fn items(&mut self, count: u64, around: &mut Vec<String>) {
        let first = self.scope.len();
        // What this structure declares: a type or a module once, and a value too in a module.
        let mut own: Vec<Entry> = Vec::new();
        if self.rng.below(12) == 0 {
            self.text.push_str("@@genType\n");
        }
        for _ in 0..count {
            let said = self.annotation();
            let entry = match self.rng.below(12) {
                0..3 => {
                    let name = ["t", "u", "v", "t2"][self.rng.below(4) as usize];
                    let arity = self.rng.below(2) as usize;
                    let entry = Entry::Type(name.into(), arity);
                    if own.iter().any(|other| other.is(&entry)) {
                        continue;
                    }
                    let variables = &["'a"][..arity];
                    let [a, b] = [0; 2].map(|_| self.ty(variables, 0));
                    let at = self.fresh();
                    let body = match self.rng.below(32) {
                        0..14 => a,
                        14..22 => format!("{{a{at}: {a}, b{at}?: {b}}}"),
                        22..29 => format!("A{at} | B{at}({a}, {b}) | C{at}({b})"),
                        29 => format!("private [> #a({a}) | #d({b})]"),
                        30 => format!("private [< #a({a}) | #d]"),
                        // No form of the new checker yet.
                        _ => format!("A{at} | C{at}({{c{at}: {a}, d{at}: {b}}})"),
                    };
                    let head = ["", "<'a>"][arity];
                    self.text
                        .push_str(&format!("{said}type {name}{head} = {body}\n"));
                    entry
                }
                module @ 3..6 => {
                    let name = ["M", "N", "T", "Far"][self.rng.below(4) as usize];
                    let entry = Entry::Module(name.into(), Rc::default(), Rc::default());
                    if own.iter().any(|other| other.is(&entry)) {
                        continue;
                    }
                    if module == 3 || around.len() > 2 {
                        let target = self.one_of(|entry| matches!(entry, Entry::Module(..)));
                        let (path, target) = target.expect("the scope has a unit");
                        let Entry::Module(_, inside, _) = target else {
                            unreachable!("it was asked for")
                        };
                        let through = passes(&self.scope, &path);
                        self.copied |= !around.is_empty();
                        let ends_in = |name: &str| {
                            through.iter().any(|part| part == name) || leads_to(&inside, name)
                        };
                        if around.iter().any(|name| ends_in(name)) || leads_to(&inside, name) {
                            self.left_out += 1;
                            continue;
                        }
                        self.text
                            .push_str(&format!("{said}module {name} = {path}\n"));
                        Entry::Module(name.into(), inside, Rc::new(through))
                    } else {
                        self.text.push_str(&format!("{said}module {name} = {{\n"));
                        let before = self.scope.len();
                        around.push(name.into());
                        let count = self.rng.below(6);
                        self.items(count, around);
                        around.pop();
                        self.text.push_str("}\n");
                        // Also what an `open` in it brought: not its own.
                        let inside = self.scope.split_off(before);
                        Entry::Module(name.into(), Rc::new(inside), Rc::default())
                    }
                }
                6 => {
                    let opened = self.one_of(|entry| matches!(entry, Entry::Module(..)));
                    let (path, Entry::Module(_, inside, _)) = opened.expect("the scope has a unit")
                    else {
                        unreachable!("it was asked for")
                    };
                    self.text.push_str(&format!("open {path}\n"));
                    self.scope.extend(inside.iter().cloned());
                    continue;
                }
                7 => {
                    let (at, ty) = (self.fresh(), self.ty(&["'k"], 0));
                    self.text.push_str(&format!(
                        "@genType.import(\"./m\") external e{at}: {ty} => int = \"e\"\n"
                    ));
                    Entry::Value(format!("e{at}"))
                }
                _ => {
                    let again = around.is_empty() && self.next > 0 && self.rng.below(5) == 0;
                    let at = match again {
                        true => 1 + self.rng.below(u64::from(self.next)) as u32,
                        false => self.fresh(),
                    };
                    let [a, b] = [0; 2].map(|_| self.ty(&["'k", "'l"], 0));
                    let value = self.one_of(|entry| matches!(entry, Entry::Value(_)));
                    let value = value.map_or("1".to_string(), |(path, _)| path);
                    let body = match self.rng.below(8) {
                        0 => value,
                        1 => format!("(x: {a}, y) => (y, x, {value})"),
                        2 => format!("(x: {a}) => {{\n  let z: array<{a}> = [x]\n  z\n}}"),
                        3 => format!("(x: {a}, y: {b}, ~z: option<{b}>=?) => (x, y, z)"),
                        4 => "x => x".into(),
                        // With a type of its own (`Ppat_constraint`).
                        5 => format!(": ({a}, {b}) => ({b}, {a}) = (x, y) => (y, x)"),
                        6 => format!(": ({a}, _) => array<{a}> = (x, _: {b}) => [x]"),
                        _ => {
                            let rows = match self.by_name {
                                false => [
                                    "[#z | #c({}) | #a]",
                                    "[> #z | #y({})]",
                                    "[< #y | #x({}) | #w]",
                                ],
                                true => [
                                    "[#a | #b({}) | #c]",
                                    "[> #a | #b({})]",
                                    "[< #a | #b({}) | #c]",
                                ],
                            };
                            let row = rows[self.rng.below(3) as usize].replace("{}", &a);
                            format!(": ({row}, {b}) => {b} = (_, y) => y")
                        }
                    };
                    let sign = if body.starts_with(':') { "" } else { " = " };
                    self.text
                        .push_str(&format!("{said}let x{at}{sign}{body}\n"));
                    Entry::Value(format!("x{at}"))
                }
            };
            own.push(entry.clone());
            self.scope.push(entry);
        }
        self.scope.truncate(first);
        self.scope.extend(own);
    }
}

#[test]
fn generated_modules_compile_as_todays() {
    let _alone = alone();
    let library = library();
    let (mut taken, mut wrong) = (Vec::new(), Vec::new());
    let (mut ended, mut left_out, mut by_name) = (Ended::default(), 0, 0);
    for seed in 0..3_000 {
        let program = Program::new(seed);
        left_out += program.left_out;
        by_name += u32::from(program.by_name);
        let options = gentyped(&[]);
        let text = &program.text;
        match both_but_for_sharing(&library.registry, options, false, text, &["Far.mine"]) {
            Ok(same) => {
                ended.count(&same);
                match &same.error {
                    None if same.road == Road::New => taken.push(program.text),
                    None => println!("{}\n--- old road: {:?}", program.text, same.answer),
                    Some(error) => println!("{}\n--- refused: {error}", program.text),
                }
            }
            Err(difference) => wrong.push(difference),
        }
    }
    println!("{ended:?}, {left_out} aliases left out, {by_name} with tags by name");
    none_differs(&wrong);
    assert!(taken.len() >= 2_700, "{ended:?}");
    // An external of a relative path (CHECKER_DEPARTURES.md, Z-2).
    assert!(ended.sharing <= 1, "{ended:?}");
    for form in [
        "module Far = {",
        "= Far.N\n",
        "open M",
        "= M.",
        "external",
        "@@genType",
        "[#a(",
        "[#z | #",
        "[#Linear(",
        ") => array<",
        "([> #z | #",
        "([< #y | #",
        "private [> #a(",
        "private [< #a(",
    ] {
        let with = taken.iter().filter(|text| text.contains(form)).count();
        println!("{form:?}: {with}");
        assert!(with >= 30, "{form:?}: {with}");
    }
}

/// `text` without the annotations that say nothing but that GenType reads the item, each
/// place kept; `None` when it has another.
fn unannotated(text: &str) -> Option<String> {
    let text = text.replace("@genType.as(\"Said\")", &" ".repeat(19));
    let text = text.replace("@genType ", &" ".repeat(9));
    (!text.contains("genType")).then_some(text)
}

/// GenType reads the tree and nothing else does: the JavaScript with its map, the warnings,
/// the reads and what is published are those of the unit compiled without GenType, by both
/// roads, and but for the attributes themselves those of the unit without annotations.
#[test]
fn an_annotation_changes_the_generated_file_alone() {
    let _alone = alone();
    let library = library();
    let written = MODULES.iter().map(|text| format!("{THROW}{text}"));
    let generated = (0..600).map(|seed| Program::new(seed).text);
    let (mut wrong, mut compared, mut without) = (Vec::new(), 0, 0);
    for text in written.chain(generated) {
        for checker in [CheckerChoice::Old, CheckerChoice::New] {
            let on = CompilerOptions {
                checker,
                source_map: SourceMapMode::Inline,
                ..gentyped(&[])
            };
            let off = CompilerOptions {
                gentype_config: None,
                ..on.clone()
            };
            let of = |options: &CompilerOptions, text: &str| {
                let (outcome, _) = outcome(&library.registry, options, false, text).expect(text);
                (outcome.but_for_gentype(), compiled())
            };
            let (read, by) = of(&on, &text);
            let (plain, plain_by) = of(&off, &text);
            compared += 1;
            if read != plain || by != plain_by {
                wrong.push(format!(
                    "{checker:?} {by} {plain_by}\n{text}\n{read:#?}\n{plain:#?}"
                ));
            }
            let Some(bare) = unannotated(&text) else {
                continue;
            };
            let (bare, bare_by) = of(&on, &bare);
            without += 1;
            if read.but_for_attributes() != bare.but_for_attributes() || by != bare_by {
                wrong.push(format!(
                    "{checker:?} {by} {bare_by}\n{text}\n{read:#?}\n{bare:#?}"
                ));
            }
        }
    }
    println!("{compared} without GenType, {without} without an annotation");
    none_differs(&wrong);
    assert!(compared >= 1_200 && without >= 200, "{compared} {without}");
}

/// What it costs to name the types of a unit from their places: modules one after another,
/// values that name a type of a module, a large type named between modules, and modules in
/// one another.
#[test]
fn the_types_of_modules_are_linear() {
    let _alone = alone();
    // The parser and today's reader of a signature recurse in the depth of modules.
    let thread = std::thread::Builder::new().stack_size(1 << 30);
    let run = || {
        let mut library = library();
        let on = CompilerOptions {
            checker: CheckerChoice::New,
            ..gentyped(&[])
        };
        let wide = vec!["Far.u<int, Far.t>"; 20].join(", ");
        let large = format!("external w: ({wide}) = \"w\"\nlet f = (x: ({wide})) => x");
        library
            .add("Large", &large, &gentyped(&[]))
            .expect("a library");
        // The last one is a hundredth as deep: GenType writes each name in full, so what it
        // takes on either road grows with the cube of the depth.
        let cost = |count: usize| {
            let each = |line: &dyn Fn(usize) -> String| (0..count).map(line).collect::<String>();
            let deep = count / 100;
            [
                each(&|at| {
                    format!("module M{at} = {{\n  type t = int\n  @genType let x: t = 1\n}}\n")
                }),
                format!(
                    "module M = {{\n  module N = {{\n    type t = {{a: int}}\n  }}\n}}\n{}",
                    each(&|at| format!("@genType let x{at} = (x: M.N.t) => x\n"))
                ),
                each(&|at| {
                    format!("module M{at} = {{\n  @genType let x = 1\n}}\nlet y{at} = Large.w\n")
                }),
                format!(
                    "{}{}",
                    "module M = {\ntype t = int\n@genType let x: t = 1\n".repeat(deep),
                    "}\n".repeat(deep)
                ),
            ]
            .map(|text: String| {
                steps::scope(|| {
                    compile_source_in_process(
                        &text,
                        "Case.res",
                        "Case",
                        &on,
                        &library.registry,
                        false,
                        None,
                    )
                    .unwrap();
                    assert!(compiled());
                })
            })
        };
        let (small, large) = (cost(1_000), cost(10_000));
        println!("types from their places: {small:?} {large:?}");
        for (small, large) in small.into_iter().zip(large) {
            assert!(large <= 10 * small + 1_000, "{small} {large}");
        }
    };
    thread.spawn(run).expect("a thread").join().expect("linear");
}
