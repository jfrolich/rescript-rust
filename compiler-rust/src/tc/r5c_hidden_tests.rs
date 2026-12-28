//! Units with a value of a module that a later one of its name hides, and with
//! `%%private(..)`, by the new road (R5c, CHECKER_REWRITE.md 10.24).

use super::decl_oracle::{Library, Rng};
use super::r5c_fork_tests::{Ended, Road, both, both_or_refused, none_differs, outcome};
use super::r5c_gentype_tests::{alone, annotated, gentyped, library};
use super::steps;
use crate::driver::checker_probe::compiled;
use crate::driver::{CheckerChoice, CompilerOptions, compile_source_in_process};
use std::rc::Rc;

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

/// Finding 75: `open` of an alias of an alias of another unit. OCaml and the new road name a
/// type found through it by the module opened, today's checker by the one that the last
/// alias stands for. When that is repaired this test fails: then `Shown.B` goes to the
/// readers of [`another_unit_reads_the_members_that_are_shown`].
#[test]
fn an_open_of_an_alias_of_an_alias_names_a_type_as_ocaml_on_the_new_road_alone() {
    let _alone = alone();
    let mut library = library();
    let shown = "module M = {\n  let v = 1\n  type t<'x> = {x: 'x}\n  let v = {x: 1}\n}\n\
        module A = M\nmodule B = A";
    library
        .add("Shown", shown, &gentyped(&[]))
        .expect("a library");
    let reader = "open Shown.B\nlet w = v";
    let answers = [
        (CheckerChoice::New, "let w: Shown.B.t<int>"),
        (CheckerChoice::Old, "let w: Shown.M.t<int>"),
    ];
    for (checker, expected) in answers {
        let on = CompilerOptions {
            checker,
            ..gentyped(&[])
        };
        let (read, _) = outcome(&library.registry, &on, false, reader).expect(reader);
        assert_eq!(compiled(), checker == CheckerChoice::New);
        assert!(read.signature.contains(expected), "{}", read.signature);
    }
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
        // Each value is looked for among the members twice, by the publication and by the
        // tree: a binary search takes log2(10) steps more in ten times as many.
        let searches = (2.0 * 10_000.0 * 10f64.log2()).ceil() as u64;
        assert!(large <= 10 * small + searches, "{small} {large}");
    }
    // What a hidden value adds to
    // that is the same for a module of any size.
    let read = |count: usize| {
        let with = |name: &str| {
            cost(format!(
                "module M = {{\nlet {name} = 1\nlet x = Wide{count}.M.v0\n}}\nlet y = M.x"
            ))
        };
        // The first unit of a thread to name it pays that step.
        with("z");
        with("x").abs_diff(with("z"))
    };
    let (small, large) = (read(1_000), read(10_000));
    println!("a hidden value beside a module that is read: {small} {large}");
    assert_eq!(small, large);
}

/// A value, or a module with what a path through it finds.
#[derive(Clone)]
struct Entry {
    name: String,
    inside: Option<Rc<Vec<Entry>>>,
    /// Another value of its module has its name.
    twice: bool,
    /// Of the other unit.
    far: bool,
    /// How many aliases one after another it is.
    aliases: u32,
}

impl Entry {
    fn value(name: String) -> Entry {
        Entry {
            name,
            inside: None,
            twice: false,
            far: false,
            aliases: 0,
        }
    }

    fn made_far(&mut self) {
        self.far = true;
        if let Some(inside) = &mut self.inside {
            Rc::make_mut(inside).iter_mut().for_each(Entry::made_far);
        }
    }
}

/// Structures whose values have one of three names.
struct Program {
    rng: Rng,
    text: String,
    scope: Vec<Entry>,
    next: u32,
    /// Values of a module, those of `%%private(..)` too, that a later one of it hides.
    hidden: u32,
    /// Uses of a value of the other unit that hides one there.
    far_reads: u32,
    /// Opens left out: of an alias of an alias of the other unit (finding 75).
    left_out: u32,
}

/// Mark those of `names`, of one module, whose name another has; how many are hidden.
fn hides(names: &mut [Entry]) -> u32 {
    let mut hidden = 0;
    for at in 0..names.len() {
        for later in at + 1..names.len() {
            if names[at].name == names[later].name {
                hidden += u32::from(!names[at].twice);
                (names[at].twice, names[later].twice) = (true, true);
            }
        }
    }
    hidden
}

impl Program {
    /// A unit that can read what `scope` has.
    fn new(seed: u64, scope: Vec<Entry>) -> Program {
        let mut program = Program {
            rng: Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) ^ 0x68696464),
            text: String::new(),
            scope,
            next: 0,
            hidden: 0,
            far_reads: 0,
            left_out: 0,
        };
        let count = 4 + program.rng.below(6);
        program.items(count, 0);
        program
    }

    /// A unit, and one that reads it as `Shown`.
    fn pair(seed: u64) -> [Program; 2] {
        let shown = Program::new(seed, Vec::new());
        let unit = Entry {
            inside: Some(Rc::new(shown.scope.clone())),
            ..Entry::value("Shown".into())
        };
        let mut scope = vec![unit];
        scope[0].made_far();
        [shown, Program::new(seed + 1_000_000, scope)]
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
            let path = format!("{before}{}", entry.name);
            if let Some(inside) = &entry.inside {
                open.extend(inside.iter().map(|it| (format!("{path}."), it)));
            }
            if entry.inside.is_some() == module {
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
            Some((path, entry)) if self.rng.below(5) > 0 => {
                self.far_reads += u32::from(entry.far && entry.twice);
                path
            }
            _ => self.fresh().to_string(),
        }
    }

    /// A `let`, an external or an exception, with the names it binds. A type is in it when
    /// `types`: `%%private(..)` has none.
    fn binding(&mut self, types: bool) -> Vec<Entry> {
        let name = ["a", "b", "c"][self.rng.below(3) as usize];
        let said = ["@genType ", "", ""][self.rng.below(3) as usize];
        let (one, two) = (self.value(), self.value());
        let (at, form) = (self.fresh(), self.rng.below(14));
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
            10 | 11 if types => format!(
                "{said}type t{at}<'a> = {{f{at}: 'a}}\n{said}let {name} = {{f{at}: {one}}}\n"
            ),
            _ => format!("{said}let {name} = {one}\n"),
        });
        names.into_iter().map(Entry::value).collect()
    }

    fn items(&mut self, count: u64, depth: u32) {
        let first = self.scope.len();
        let mut own: Vec<Entry> = Vec::new();
        for _ in 0..count {
            let entries = match self.rng.below(14) {
                0 => {
                    self.text.push_str("%%private(\n");
                    let before = self.scope.len();
                    for _ in 0..1 + self.rng.below(4) {
                        let bound = self.binding(false);
                        self.scope.extend(bound);
                    }
                    self.hidden += hides(&mut self.scope[before..]);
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
                    let mut inside = self.scope.split_off(before);
                    self.hidden += hides(&mut inside);
                    vec![Entry {
                        inside: Some(Rc::new(inside)),
                        ..Entry::value(name)
                    }]
                }
                form @ (3 | 4) => {
                    let Some((path, target)) = self.path(true) else {
                        continue;
                    };
                    if form == 4 {
                        if target.far && target.aliases > 1 {
                            self.left_out += 1;
                            continue;
                        }
                        self.text.push_str(&format!("open {path}\n"));
                        let inside = target.inside.expect("a module");
                        self.scope.extend(inside.iter().cloned());
                        continue;
                    }
                    let name = format!("M{}", self.fresh());
                    self.text.push_str(&format!("module {name} = {path}\n"));
                    let aliases = target.aliases + 1;
                    vec![Entry {
                        name,
                        aliases,
                        ..target
                    }]
                }
                _ => self.binding(true),
            };
            self.scope.extend(entries.iter().cloned());
            own.extend(entries);
        }
        self.scope.truncate(first);
        self.scope.extend(own);
    }
}

/// Units that are read by a second one, each by both roads; the reader of one that is
/// refused is left out.
#[test]
fn generated_hidden_values_compile_as_todays() {
    let _alone = alone();
    let mut library = library();
    let (mut wrong, mut ended) = (Vec::new(), [Ended::default(), Ended::default()]);
    let (mut hiding, mut reading, mut left_out) = (0, 0, 0);
    for seed in 0..3_000 {
        for (at, program) in Program::pair(seed).into_iter().enumerate() {
            let text = &program.text;
            match both_or_refused(&library.registry, gentyped(&[]), false, text) {
                Ok(same) => {
                    ended[at].count(&same);
                    if let Some(error) = &same.error {
                        println!("{text}\n--- refused: {error}");
                        break;
                    }
                    if same.road == Road::Old {
                        println!("{text}\n--- old road: {:?}", same.answer);
                    }
                }
                Err(difference) => {
                    wrong.push(difference);
                    break;
                }
            }
            left_out += program.left_out;
            hiding += u32::from(at == 0 && program.hidden > 0);
            reading += u32::from(at == 1 && program.far_reads > 0);
            if at == 0 {
                let on = CompilerOptions {
                    checker: [CheckerChoice::Old, CheckerChoice::New][seed as usize % 2],
                    ..gentyped(&[])
                };
                library.add("Shown", text, &on).expect("it compiled");
                let _ = compiled();
            }
        }
    }
    println!(
        "{ended:?}\n{hiding} hide a value of a module, {reading} readers use one that hides \
         another, {left_out} opens left out"
    );
    none_differs(&wrong);
    assert!(ended[0].new >= 2_700 && ended[1].new >= 2_400, "{ended:?}");
    assert!(ended[0].old + ended[1].old == 0, "{ended:?}");
    assert!(hiding >= 1_000 && reading >= 500, "{hiding} {reading}");
}
