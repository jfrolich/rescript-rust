//! Units with a value of a module that a later one of its name hides, and with
//! `%%private(..)`, by the new road (R5c, CHECKER_REWRITE.md 10.24).

use super::decl_oracle::{Library, Rng};
use super::r5c_fork_tests::{Ended, Road, both, both_or_refused, none_differs, outcome};
use super::r5c_gentype_tests::{alone, annotated, gentyped, library};
use super::steps;
use crate::driver::checker_probe::compiled;
use crate::driver::{CheckerChoice, CompilerOptions, compile_source_in_process};

/// Each with an annotation, so that GenType reads the tree too. The JavaScript compared has
/// its source map in it.
const HIDDEN: &[&str] = &[
    "module M = {\n  let x = 1\n  @genType let x = \"a\"\n}\n@genType let y = M.x",
    // Used between the two, in a closure too, and by the one that hides it.
    "module M = {\n  let x = 1\n  @genType let y = x\n  let f = () => x\n  let x = (x, \"a\")\n  @genType let z = x\n}\n@genType let u = (M.y, M.f(), M.x, M.z)",
    "module M = {\n  let rec f = n => f(n)\n  let g = f\n  @genType let rec f = (n, m) => f(n, m)\n}\nlet h = (M.f, M.g)",
    "module M = {\n  let rec f = n => g(n) and g = n => f(n)\n  let rec g = (n, m) => g(m, n)\n  @genType let h = f\n}\nlet h = (M.f, M.g, M.h)",
    // An external hidden by a value, the reverse, and two externals.
    "module M = {\n  @val external x: int = \"X\"\n  let y = x\n  let x = \"a\"\n  @genType let z = x\n}\n@genType let y = (M.x, M.y, M.z)",
    "module M = {\n  let x = \"a\"\n  @genType let y = x\n  @val external x: int = \"X\"\n  let z = x\n}\n@genType let y = (M.x, M.y, M.z)",
    "module M = {\n  @val external x: int = \"X\"\n  let y = x\n  @val external x: string = \"Y\"\n  @genType let z = x\n}\nlet y = (M.x, M.y, M.z)",
    "module M = {\n  @module(\"./m\") external x: int = \"x\"\n  let y = x\n  let x = \"a\"\n  @genType let z = x\n}\nlet y = (M.x, M.y, M.z)",
    "module M = {\n  let x = \"a\"\n  @genType let y = x\n  @module(\"./m\") external x: int = \"x\"\n  let z = x\n}\nlet y = (M.x, M.y, M.z)",
    "module M = {\n  @genType.import(\"./m\") external x: int = \"x\"\n  let x = \"a\"\n  @genType let z = x\n}\nlet y = (M.x, M.z)",
    "module M = {\n  @genType let x = \"a\"\n  @genType.import(\"./m\") external x: int = \"x\"\n}\nlet y = M.x",
    // Three of one name, each with an annotation, only the first with one, only the last.
    "module M = {\n  @genType let x = 1\n  @genType let x = \"a\"\n  @genType let x = [x]\n  let y = x\n}\n@genType let y = (M.x, M.y)",
    "module M = {\n  @genType let x = 1\n  let x = \"a\"\n  let x = [x]\n}\n@genType let y = M.x",
    // One of several names.
    "module M = {\n  @genType let (a, b) = (1, 2)\n  @genType let a = \"s\"\n  @genType let c = b\n}\nlet y = (M.a, M.b, M.c)",
    "module M = {\n  let a = \"s\"\n  @genType let (a, b) = (a, 2)\n  let c = b\n}\nlet y = (M.a, M.b, M.c)",
    // What stands after it keeps its own place, from outside too: values, a module, an
    // exception, by its name and in a pattern.
    "module M = {\n  let x = 1\n  let x = 2\n  exception E(int)\n  module N = {\n    let z = 3\n  }\n  @genType let w = 4\n}\nlet f = e => switch e {\n  | M.E(n) => n\n  | _ => M.w\n}\nlet y = (M.N.z, M.E(M.x), M.w)",
    // On two levels at once.
    "module M = {\n  let x = 1\n  module N = {\n    let x = x\n    let x = (x, \"b\")\n    let y = x\n    @genType let y = [y]\n  }\n  let x = N.x\n  @genType let y = N.y\n}\n@genType let y = (M.x, M.y, M.N.x, M.N.y)",
    // The type of a hidden one is of the module, of one in it, or of another unit.
    "module M = {\n  type t = A | B(int)\n  type r = {a: t}\n  let x = A\n  let x = {a: x}\n  let f = (x: t) => x\n  @genType let f = (x: r) => (x.a, f)\n  @genType let x = x.a\n}\n@genType let y = (M.x, M.f)",
    "module M = {\n  module N = {\n    type t = A\n    let x = A\n    @genType let x = (x, A)\n  }\n  let x = N.x\n  let x = (x, N.A)\n  type t = N.t\n  @genType let y: t = N.A\n}\nlet y = (M.x, M.y)",
    "module M = {\n  let x = Far.one\n  let x = (x, Far.same)\n  let x = 1\n  @genType let y = (z: Far.u<int, Far.t>) => z\n}\nlet y = (M.x, M.y)",
    // By an alias, and by two.
    "module M = {\n  let x = 1\n  let x = \"a\"\n  @genType let y = 2\n  exception E(string)\n  let z = 3\n}\nmodule N = M\nmodule O = N\n@genType let y = (N.x, N.y, O.x, O.y, O.z, O.E(N.x))\nlet f = e => switch e {\n  | O.E(x) => x\n  | _ => N.x\n}\nopen O\nlet w = (x, y, z)",
    // A value of the module with a variable that only the hidden one leaves open.
    "module M = {\n  let r = {contents: []}\n  let r = 1\n  @genType let y = r\n}\nlet y = M.r",
    // `%%private(..)`: a member of nothing, and what follows it is not moved.
    "%%private(let q = 2)\n@genType let r = q",
    "module M = {\n  %%private(let x = 1)\n  @genType let y = x\n  let z = [y]\n}\n@genType let y = (M.y, M.z)",
    "module M = {\n  %%private(let x = 1)\n  %%private(let x = (x, \"a\"))\n  @genType let y = x\n  let x = y\n  let z = x\n}\nlet y = (M.x, M.y, M.z)",
    "%%private(\n  let x = 1\n  let x = (x, \"a\")\n  let (a, b) = (x, 3)\n  let a = [a]\n)\n@genType let y = (x, a, b)",
    "%%private(\n  @val external x: int = \"X\"\n  @module(\"./m\") external y: int = \"y\"\n  let z = 1\n)\n@genType let w = (x, y, z)",
    "%%private(\n  let a = 0\n  exception E(int)\n  exception F\n  let z = E(1)\n)\nlet f = e => switch e {\n  | E(n) => n\n  | F => a\n  | _ => 3\n}\n@genType let y = (z, F)",
    "type t = A\nmodule M = {\n  type t = B(t)\n  type u = C\n  %%private(let x = (B(A), C))\n  @genType let y = x\n}\n%%private(let x = (M.y, A))\n@genType let y = x",
];

/// `@react.component let make` is two values `make`: nearly every hidden value of real code.
const COMPONENTS: &[&str] = &[
    "module M = {\n  @genType @react.component let make = (~x, ~y=1) => {\n    let _ = y\n    React.string(x)\n  }\n}\n@genType let make = M.make",
    "module M = {\n  @react.component let make = (~x) => React.string(x)\n  module Other = {\n    @genType @react.component let make = (~x, ~y: option<string>=?) => {\n      let _ = y\n      React.string(x)\n    }\n  }\n  module N = {\n    @genType @react.component let make = (~children) => children\n  }\n  let after = 1\n}\nlet y = (M.make, M.Other.make, M.N.make, M.after)",
    "module M = {\n  let make = 1\n  @genType @react.component let make = (~x) => {\n    let _ = (x, make)\n    React.string(\"a\")\n  }\n  let last = make\n}\n@react.component let make = (~y) => M.make({x: y})",
    "module M = {\n  let make = (~x, ()) => React.string(x)\n  @react.component let make = (~x, ~y) => {\n    let _ = y\n    make(~x, ())\n  }\n}\nlet y = M.make",
];

fn components(options: CompilerOptions) -> CompilerOptions {
    CompilerOptions {
        jsx_version: Some(4),
        ..options
    }
}

#[test]
fn a_value_that_a_later_one_hides_compiles_as_todays() {
    let _alone = alone();
    let mut library = library();
    let cell = "type cell<'a> = {mutable contents: 'a}";
    library
        .add("Cell", cell, &gentyped(&[]))
        .expect("a library");
    for opens in [&["Cell"][..], &["Cell", "Far"][..]] {
        annotated(&library, &gentyped(opens), HIDDEN, Road::New);
    }
    let on = components(gentyped(&[]));
    annotated(&library, &on, COMPONENTS, Road::New);
}

/// What of a module with a hidden value has no tree yet: a written signature around it, so
/// that an explicit constraint is around the implicit one, and a private row in its type.
#[test]
fn a_hidden_value_beside_a_missing_form_takes_the_old_road() {
    let _alone = alone();
    let texts = [
        "module M: {\n  @genType let y: int\n  let x: string\n} = {\n  let x = 1\n  let y = x\n  let x = \"a\"\n}\n@genType let z = (M.x, M.y)",
        "module type S = {\n  let x: string\n}\nmodule M: S = {\n  let x = 1\n  let y = x\n  let x = \"a\"\n}\nlet z = M.x",
        "module M = {\n  type t = private [> #a]\n  let x = (y: t) => y\n  let x = [x]\n  let z = 1\n}\nlet z = (M.x, M.z)",
    ];
    annotated(&library(), &gentyped(&[]), &texts, Road::Old);
}

/// The file the new road writes for `text`.
fn written(library: &Library, text: &str) -> String {
    let on = CompilerOptions {
        checker: CheckerChoice::New,
        ..gentyped(&[])
    };
    let registry = &library.registry;
    let done = compile_source_in_process(text, "Case.res", "Case", &on, registry, false, None);
    let gentype = format!("{:#?}", done.expect(text).gentype);
    assert!(compiled(), "{text}");
    gentype
}

/// A known oddity of OCaml's GenType, which both roads have, so neither may be repaired
/// alone: when the hidden values of a module are all externals no field moves, the implicit
/// constraint around the module has no coercion, and GenType has no case for that
/// (`translate_module`, compiler/gentype/translate_structure.ml:220-262). It writes nothing of the
/// module, also not of a value that is annotated.
#[test]
fn a_module_that_hides_only_externals_has_no_generated_types() {
    let _alone = alone();
    let library = library();
    let of = |name: &str| {
        format!(
            "module M = {{\n  @val external {name}: int = \"X\"\n  let x = \"a\"\n  \
             @genType let y = 1\n}}"
        )
    };
    let (hiding, control) = (of("x"), of("z"));
    annotated(&library, &gentyped(&[]), &[&hiding, &control], Road::New);
    assert!(!written(&library, &hiding).contains("M_y"));
    assert!(written(&library, &control).contains("M_y"));
}

/// Two exceptions of one name in one structure are refused (`check_name`,
/// compiler/ml/typemod.ml), so of the members of a module only values hide each other. A
/// value hidden with a variable that is weak is no reason to refuse, and the names in
/// JavaScript are compared without the hidden ones.
#[test]
fn what_is_refused_beside_a_hidden_value_is_refused_as_todays() {
    let library = library();
    for (text, expected) in [
        (
            "module M = {\n  let x = 1\n  exception E\n  exception E(int)\n  let x = 2\n}",
            "Multiple definition of the extension constructor name E",
        ),
        (
            "module M = {\n  let \\\"a-b\" = 1\n  let a$b = 2\n  let \\\"a-b\" = 3\n}",
            "This value has the same JavaScript name",
        ),
    ] {
        let same = both_or_refused(&library.registry, gentyped(&[]), false, text);
        let same = same.unwrap_or_else(|difference| panic!("{difference}"));
        let error = same.error.expect(text);
        assert!(error.contains(expected), "{error}");
    }
}

/// Units read one another, each compiled by either road: the members after a hidden value
/// have the places its reader looks at, also by aliases in the unit between.
#[test]
fn another_unit_reads_the_members_that_are_shown() {
    let _alone = alone();
    let shown = "module M = {\n  let x = 1\n  let x = \"a\"\n  exception E(string)\n  let y = 2\n  \
        module N = {\n    let z = 1\n    let w = z\n    let z = (w, \"b\")\n  }\n  \
        %%private(let p = 3)\n  let last = p\n  @react.component let make = (~x) => React.string(x)\n  \
        let end = 4\n  module Other = {\n    @react.component let make = (~x) => make({x: x})\n  }\n}\nmodule A = M\nmodule B = A";
    let between = "module C = Shown.B\nmodule D = C.N\nopen Shown.A\nlet x = 1\nlet x = (x, y, N.z)\n\
        module K = {\n  let x = 1\n  let x = Shown.M.last\n  let y = x\n}";
    let readers = [
        "let y = (Shown.M.x, Shown.M.y, Shown.M.N.z, Shown.M.N.w, Shown.M.last, Shown.M.end)",
        "@genType let y = (Shown.B.x, Shown.B.E(Shown.A.x), Shown.A.N.z, Shown.B.end)\nlet f = e => switch e {\n  | Shown.B.E(x) => x\n  | Shown.M.E(_) => \"\"\n  | _ => Shown.M.x\n}",
        "open Shown.A\nlet x = (x, y, N.w, last, end)\n@genType let make = make",
        "@genType let y = (Shown.M.make, Shown.A.Other.make, Between.C.make, Between.K.y)",
        "let y = (Between.C.x, Between.D.z, Between.x, Between.C.N.w, Between.K.x)",
        "module M = {\n  let make = Shown.M.make\n  @genType @react.component let make = (~x) => make({x: x})\n}",
    ];
    let mut wrong = Vec::new();
    let mut first: Vec<Option<_>> = readers.iter().map(|_| None).collect();
    for roads in [[0, 0], [0, 1], [1, 0], [1, 1]] {
        let [of_shown, of_between] = roads.map(|new| CompilerOptions {
            checker: [CheckerChoice::Old, CheckerChoice::New][new],
            ..components(gentyped(&[]))
        });
        let mut library = library();
        for (name, text, on) in [("Shown", shown, of_shown), ("Between", between, of_between)] {
            let _ = compiled();
            library.add(name, text, &on).expect(name);
            assert_eq!(compiled(), on.checker == CheckerChoice::New, "{name}");
        }
        for (reader, first) in readers.iter().zip(&mut first) {
            let on = components(gentyped(&[]));
            match both(&library.registry, on.clone(), false, reader) {
                Ok(same) => assert_eq!(same.road, Road::New, "{reader}"),
                Err(difference) => wrong.push(difference),
            }
            let of = outcome(&library.registry, &on, false, reader)
                .expect(reader)
                .0;
            if *first.get_or_insert_with(|| of.clone()) != of {
                wrong.push(format!("{roads:?}\n{reader}\n{first:#?}\n{of:#?}"));
            }
        }
    }
    none_differs(&wrong);
}

/// 1 step or a binary search a value, however many have its name, and nothing more
/// by the members of a module of another unit that is only read.
#[test]
fn hidden_values_are_linear() {
    let _alone = alone();
    // The parser and the lowering recurse in the items.
    let thread = std::thread::Builder::new().stack_size(1 << 30);
    thread
        .spawn(linear)
        .expect("a thread")
        .join()
        .expect("linear");
}

fn linear() {
    let mut library = library();
    for count in [1_000, 10_000] {
        let one: String = (0..count).map(|at| format!("let v{at} = {at}\n")).collect();
        let text = format!("module M = {{\n{one}let v0 = 1\n}}");
        library
            .add(&format!("Wide{count}"), &text, &gentyped(&[]))
            .expect("a library");
    }
    let on = CompilerOptions {
        checker: CheckerChoice::New,
        ..gentyped(&[])
    };
    let cost = |text: String| {
        steps::scope(|| {
            let registry = &library.registry;
            compile_source_in_process(&text, "Case.res", "Case", &on, registry, false, None)
                .expect("it compiles");
            assert!(compiled());
        })
    };
    let costs = |count: usize| {
        let each = |line: &dyn Fn(usize) -> String| (0..count).map(line).collect::<String>();
        [
            format!(
                "module M = {{\n{}}}\nlet y = M.x",
                each(&|at| format!("let x = {at}\n"))
            ),
            format!(
                "module M = {{\n{}}}\nlet y = M.x1",
                each(&|at| format!("let x{} = {at}\n", at % 7 + at / 2))
            ),
            each(&|at| format!("module M{at} = {{\nlet x = 1\nlet x = [x]\n}}\n")),
            each(&|at| format!("%%private(let x{at} = {at})\nlet y{at} = x{at}\n")),
            format!(
                "%%private(\n{})\nlet y = x",
                each(&|at| format!("let x = {at}\n"))
            ),
        ]
        .map(cost)
    };
    let (small, large) = (costs(1_000), costs(10_000));
    println!("hidden values: {small:?} {large:?}");
    for (small, large) in small.into_iter().zip(large) {
        // Two binary searches in ten times as many have 4 steps more each.
        assert!(large <= 10 * small + 80_000, "{small} {large}");
    }
    // The first use of a unit costs a step a member of it. What a hidden value adds to
    // that is the same for a module of any size.
    let read = |count: usize| {
        let with = |name: &str| {
            cost(format!(
                "module M = {{\nlet {name} = 1\nlet x = Wide{count}.M.v0\n}}\nlet y = M.x"
            ))
        };
        with("x").abs_diff(with("z"))
    };
    let (small, large) = (read(1_000), read(10_000));
    println!("a hidden value beside a module that is read: {small} {large}");
    assert_eq!(small, large);
}

/// A value, or a module with what a path through it finds.
#[derive(Clone)]
struct Entry(String, Option<Vec<Entry>>);

/// Structures whose values have one of three names.
struct Program {
    rng: Rng,
    text: String,
    scope: Vec<Entry>,
    next: u32,
}

impl Program {
    fn new(seed: u64) -> Program {
        let mut program = Program {
            rng: Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) ^ 0x68696464),
            text: String::new(),
            scope: Vec::new(),
            next: 0,
        };
        let count = 4 + program.rng.below(6);
        program.items(count, 0);
        program
    }

    fn fresh(&mut self) -> u32 {
        self.next += 1;
        self.next
    }

    /// A path to a value or, when `module`, to a module; it may have been declared twice.
    fn path(&mut self, module: bool) -> Option<(String, Entry)> {
        let mut found = Vec::new();
        let mut open: Vec<_> = self.scope.iter().map(|it| (String::new(), it)).collect();
        while let Some((before, entry)) = open.pop() {
            let path = format!("{before}{}", entry.0);
            if let Some(inside) = &entry.1 {
                open.extend(inside.iter().map(|it| (format!("{path}."), it)));
            }
            if entry.1.is_some() == module {
                found.push((path, entry));
            }
        }
        let count = found.len() as u64;
        (count > 0).then(|| {
            let (path, entry) = &found[self.rng.below(count) as usize];
            (path.clone(), (*entry).clone())
        })
    }

    fn value(&mut self) -> String {
        match self.path(false) {
            Some((path, _)) if self.rng.below(5) > 0 => path,
            _ => self.fresh().to_string(),
        }
    }

    /// A `let` or an external, with the names it binds.
    fn binding(&mut self) -> Vec<Entry> {
        let name = ["a", "b", "c"][self.rng.below(3) as usize];
        let said = ["@genType ", "", ""][self.rng.below(3) as usize];
        let (one, two) = (self.value(), self.value());
        let (at, form) = (self.fresh(), self.rng.below(12));
        let mut names = vec![name.to_string()];
        self.text.push_str(&match form {
            0 => format!("{said}let rec {name} = n => {name}(n)\n"),
            1 => {
                let other = ["b", "c", "a"][(name.as_bytes()[0] - b'a') as usize];
                names.push(other.into());
                format!("{said}let ({name}, {other}) = ({one}, {two})\n")
            }
            2 | 3 => format!("@val external {name}: int = \"X{at}\"\n"),
            4 => format!("@module(\"./m\") external {name}: int = \"x{at}\"\n"),
            5 => format!("@genType.import(\"./m\") external {name}: int => int = \"x{at}\"\n"),
            6 => {
                names[0] = format!("E{at}");
                format!("exception E{at}\n")
            }
            7 => format!("{said}let {name} = () => {one}\n"),
            8 => format!("{said}let {name} = ({one}, {at})\n"),
            9 => format!("{said}let {name} = [{one}]\n"),
            _ => format!("{said}let {name} = {one}\n"),
        });
        names.into_iter().map(|name| Entry(name, None)).collect()
    }

    fn items(&mut self, count: u64, depth: u32) {
        let first = self.scope.len();
        let mut own: Vec<Entry> = Vec::new();
        for _ in 0..count {
            let entries = match self.rng.below(12) {
                0 => {
                    self.text.push_str("%%private(\n");
                    for _ in 0..1 + self.rng.below(4) {
                        let bound = self.binding();
                        self.scope.extend(bound);
                    }
                    self.text.push_str(")\n");
                    continue;
                }
                1 | 2 if depth < 3 => {
                    let name = format!("M{}", self.fresh());
                    self.text.push_str(&format!("module {name} = {{\n"));
                    let before = self.scope.len();
                    let count = self.rng.below(8);
                    self.items(count, depth + 1);
                    self.text.push_str("}\n");
                    let inside = self.scope.split_off(before);
                    vec![Entry(name, Some(inside))]
                }
                3 => {
                    let Some((path, Entry(_, inside))) = self.path(true) else {
                        continue;
                    };
                    let name = format!("M{}", self.fresh());
                    self.text.push_str(&format!("module {name} = {path}\n"));
                    vec![Entry(name, inside)]
                }
                _ => self.binding(),
            };
            self.scope.extend(entries.iter().cloned());
            own.extend(entries);
        }
        self.scope.truncate(first);
        self.scope.extend(own);
    }
}

#[test]
fn generated_hidden_values_compile_as_todays() {
    let _alone = alone();
    let library = library();
    let (mut taken, mut wrong, mut ended) = (Vec::new(), Vec::new(), Ended::default());
    for seed in 0..3_000 {
        let text = Program::new(seed).text;
        match both_or_refused(&library.registry, gentyped(&[]), false, &text) {
            Ok(same) => {
                ended.count(&same);
                match &same.error {
                    None if same.road == Road::New => taken.push(text),
                    None => println!("{text}\n--- old road: {:?}", same.answer),
                    Some(error) => println!("{text}\n--- refused: {error}"),
                }
            }
            Err(difference) => wrong.push(difference),
        }
    }
    println!("{ended:?}");
    none_differs(&wrong);
    assert!(taken.len() >= 2_700, "{ended:?}");
}
