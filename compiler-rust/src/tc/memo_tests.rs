//! Generated programs for the expansion memo (R5b): which equal names are one node after
//! scopes, callbacks and the forms that expand nothing (`Checker::check_env`).

use super::decl_oracle::{Library, Rng};
use super::r5c_fork_tests::{Ended, Road, both_or_refused, none_differs, options};
use crate::driver::CheckerChoice;

/// `Aa.num` and `Bb.num` are one name for two types, and so is `box`.
const UNITS: [(&str, &str); 6] = [
    ("Real", "type t = Null | Text(string)"),
    ("Json", "type t = Real.t"),
    (
        "Aa",
        "type num = int
external mk: string => num = \"%identity\"
external id: num => num = \"%identity\"
type box<'a> = array<'a>
external bx: string => box<int> = \"bx\"",
    ),
    (
        "Bb",
        "type num = string
external mk: string => num = \"%identity\"
external id: num => num = \"%identity\"
type box<'a> = option<'a>
external bx: string => box<int> = \"bx\"",
    ),
    ("Cc", "include Aa"),
    (
        "Primitive_exceptions",
        "let internalToException = (e: exn) => e\nlet create = (name: string) => name",
    ),
];

const ENC: &str = "external string: string => Json.t = \"%identity\"
external run: (string => unit) => unit = \"r\"
external same: ('a, 'a) => unit = \"s\"
external then: (string => unit, 'a) => 'a = \"a\"
external with: (string => unit, 'b, 'a) => 'a = \"b\"
external after: ('b, 'a) => 'a = \"c\"
type opt = {x?: int}
external option: (string => unit, option<int>, 'a) => 'a = \"d\"
external list: (string => unit, list<int>, 'a) => 'a = \"f\"
external record: (string => unit, opt, 'a) => 'a = \"e\"
type v = A | B(int)
external o: option<int> = \"o\"
external v: v = \"v\"
external b: bool = \"bb\"
external ign: 'a => unit = \"i\"
external unit: unit = \"u\"";

/// Values of each kind: `Aa.num`, `Bb.num`, `Json.t`, `Aa.box`, `Bb.box`.
const VALUES: [&[&str]; 5] = [
    &[
        "Aa.mk(\"\")",
        "Aa.id(1)",
        "(1: Aa.num)",
        "Cc.mk(\"\")",
        "Cc.id(2)",
    ],
    &["Bb.mk(\"\")", "Bb.id(\"s\")", "(\"s\": Bb.num)"],
    &["Enc.string(\"\")", "(Enc.string(\"\"): Json.t)"],
    &["Aa.bx(\"\")", "([1]: Aa.box<int>)", "Cc.bx(\"\")"],
    &[
        "Bb.bx(\"\")",
        "(Some(1): Bb.box<int>)",
        "(None: Bb.box<int>)",
    ],
];

/// The units that can be opened, and the kind of `num` in each. Its `box` is 3 after it.
const OPENED: [(&str, usize); 3] = [("Aa", 0), ("Bb", 1), ("Cc", 0)];

/// What stands between two uses of a name.
const BETWEEN: &[&str] = &[
    "1",
    "()",
    "[]",
    "list{1}",
    "list{}",
    "(1, 2)",
    "None",
    "None",
    "Some(1)",
    "Enc.A",
    "Enc.B(1)",
    "({}: Enc.opt)",
    "({x: 1}: Enc.opt)",
    "%raw(\"1\")",
    "(%raw(\"1\"): int)",
    "Enc.o",
    "Enc.unit",
    "Enc.ign(1)",
    "x => x",
    "if Enc.b { () }",
    "{ Enc.unit\n1 }",
    "{ open Aa\nid }",
    "while false { () }",
    "dict{\"a\": 1}",
];

struct Memo {
    rng: Rng,
    made: u32,
    /// The names in scope, and the kind of each that has one by now.
    names: Vec<(String, Option<usize>)>,
}

impl Memo {
    fn pick<T: Copy>(&mut self, of: &[T]) -> T {
        of[self.rng.below(of.len() as u64) as usize]
    }

    fn chance(&mut self, percent: u64) -> bool {
        self.rng.below(100) < percent
    }

    /// A value of `kind`, or of any, with `open` opened.
    fn value(&mut self, open: Option<usize>, kind: Option<usize>) -> (String, usize) {
        let kind = kind.unwrap_or_else(|| self.pick(&[0, 0, 1, 1, 2, 2, 2, 3, 4]));
        let known = self.names.iter().filter(|name| name.1 == Some(kind));
        let known: Vec<String> = known.map(|name| name.0.clone()).collect();
        if !known.is_empty() && self.chance(35) {
            return (
                known[self.rng.below(known.len() as u64) as usize].clone(),
                kind,
            );
        }
        let own = open.map(|open| OPENED[open].1);
        let short: &[&str] = match own {
            Some(0) if kind == 0 => &["mk(\"\")", "id(1)", "(1: num)"],
            Some(1) if kind == 1 => &["mk(\"\")", "id(\"s\")", "(\"s\": num)"],
            Some(own) if kind == own + 3 => &["bx(\"\")"],
            _ => &[],
        };
        let of = match !short.is_empty() && self.chance(70) {
            true => short,
            false => VALUES[kind],
        };
        (self.pick(of).to_string(), kind)
    }

    /// Two uses of one type, or in 3 of 100 perhaps of two.
    fn same(&mut self, open: Option<usize>) -> String {
        let at = self.rng.below(self.names.len() as u64) as usize;
        let kind = match self.chance(3) {
            true => None,
            false => self.names[at].1,
        };
        let (value, kind) = self.value(open, kind);
        self.names[at].1.get_or_insert(kind);
        let name = &self.names[at].0;
        match self.rng.below(5) {
            0 => format!("Enc.same({value}, {name})"),
            _ => format!("Enc.same({name}, {value})"),
        }
    }

    /// `make` with one name more in scope.
    fn named(&mut self, kind: Option<usize>, make: impl FnOnce(&mut Self) -> String) -> String {
        self.made += 1;
        self.names.push((format!("w{}", self.made), kind));
        let made = make(self);
        self.names.pop();
        made
    }

    fn callback(&mut self, open: Option<usize>, depth: u32) -> String {
        let first = self.statement(open, depth - 1);
        match self.chance(70) {
            true => format!("_ => {first}"),
            false => format!("_ => {{ {first}\n{} }}", self.statement(open, depth - 1)),
        }
    }

    /// An expression of type `unit`. The two forms after which OCaml's own steps forget a
    /// name are left out (CHECKER_DEPARTURES.md, Z-2): no column of a match has two
    /// constructors, and no function an optional parameter.
    fn statement(&mut self, open: Option<usize>, depth: u32) -> String {
        let form = if depth == 0 { 0 } else { self.rng.below(24) };
        match form {
            0..=4 => self.same(open),
            5..=7 => format!("Enc.run({})", self.callback(open, depth)),
            8 | 9 => {
                let unit = self.rng.below(3) as usize;
                let below = self.statement(Some(unit), depth - 1);
                format!("{{ open! {}\n{below} }}", OPENED[unit].0)
            }
            10 => format!("Enc.ign({})", self.pick(BETWEEN)),
            11 => {
                let first = self.pick(BETWEEN);
                format!("{{ let _ = {first}\n{} }}", self.statement(open, depth - 1))
            }
            12..=14 => {
                let (of, pat) = self.pick(&[
                    ("o", "Some(_)"),
                    ("o", "Some(z)"),
                    ("v", "A"),
                    ("v", "B(z)"),
                ]);
                let [first, other] = [(); 2].map(|()| self.statement(open, depth - 1));
                format!("switch Enc.{of} {{ | {pat} => {first} | _ => {other} }}")
            }
            15 => format!("if Enc.b {{ {} }}", self.statement(open, depth - 1)),
            16 => {
                let [first, other] = [(); 2].map(|()| self.statement(open, depth - 1));
                format!("if Enc.b {{ {first} }} else {{ {other} }}")
            }
            17 => format!("while Enc.b {{ {} }}", self.statement(open, depth - 1)),
            18 => format!("for _ in 0 to 1 {{ {} }}", self.statement(open, depth - 1)),
            19 => {
                let parameter = self.pick(&["~k", "(k, l)", "{Enc.x: ?k}"]);
                format!(
                    "Enc.ign(({parameter}) => {})",
                    self.statement(open, depth - 1)
                )
            }
            20 => self.named(None, |of| {
                let name = format!("w{}", of.made);
                format!("Enc.ign(({name}) => {})", of.statement(open, depth - 1))
            }),
            21 => {
                let [first, other] = [(); 2].map(|()| self.statement(open, depth - 1));
                format!("try {{ {first} }} catch {{ | _ => {other} }}")
            }
            22 => {
                let [first, other] = [(); 2].map(|()| self.statement(open, depth - 1));
                format!("{{ {first}\n{other} }}")
            }
            _ => {
                let (value, kind) = self.value(open, None);
                self.named(Some(kind), |of| {
                    let name = format!("w{}", of.made);
                    format!(
                        "{{ let {name} = {value}\n{} }}",
                        of.statement(open, depth - 1)
                    )
                })
            }
        }
    }

    /// The result of a function: a name after a callback, most often.
    fn end(&mut self, depth: u32) -> String {
        let form = if depth == 0 {
            9 + self.rng.below(6)
        } else {
            self.rng.below(15)
        };
        match form {
            0..=8 => {
                let callback = self.callback(None, 2);
                let between = self.pick(BETWEEN);
                let end = self.end(depth - 1);
                match form {
                    0 => format!("Enc.then({callback}, {end})"),
                    1 | 2 => format!("Enc.with({callback}, {between}, {end})"),
                    3 => format!("Enc.record({callback}, {{}}, {end})"),
                    4 => format!("Enc.after({}, {end})", self.statement(None, 2)),
                    5 | 6 => format!("Enc.option({callback}, None, {end})"),
                    7 => format!("Enc.list({callback}, list{{}}, {end})"),
                    _ => format!("{{ Enc.run({callback})\n{end} }}"),
                }
            }
            9 => {
                let unit = self.rng.below(3) as usize;
                let value = self.value(Some(unit), None).0;
                format!("{{ open! {}\n{value} }}", OPENED[unit].0)
            }
            10 | 11 => {
                let [first, second] = [(); 2].map(|()| self.value(None, None).0);
                format!("({first}, {second})")
            }
            _ => self.value(None, None).0,
        }
    }

    fn program(seed: u64) -> String {
        let mut of = Memo {
            rng: Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1),
            made: 0,
            names: Vec::new(),
        };
        let mut out = String::new();
        for at in 0..1 + of.rng.below(3) {
            of.names = (0..1 + of.rng.below(3))
                .map(|at| (format!("p{at}"), None))
                .collect();
            let names: Vec<String> = of.names.iter().map(|name| name.0.clone()).collect();
            let mut body = String::new();
            for _ in 0..of.rng.below(4) {
                body.push_str(&of.statement(None, 3));
                body.push('\n');
            }
            body.push_str(&of.end(2));
            out.push_str(&format!(
                "let f{at} = ({}) => {{ {body} }}\n",
                names.join(", ")
            ));
        }
        out
    }
}

/// Exact, with the sharing of names: the memo may hold nothing that OCaml's does not.
///
/// Wrong bodies: each of `Walker::leave_statement`, `Walker::construct_types` and, for `{}`,
/// `Walker::no_record_on_dict` without `Checker::check_env`, and `Walker::raw` without
/// `Checker::forget_simple_memo`.
#[test]
fn names_in_and_after_scopes_compile_as_todays() {
    let options = options(CheckerChoice::Old, &[], "-a");
    let mut library = Library::new(&UNITS);
    library.add("Enc", ENC, &options).expect("a library");
    let (mut ended, mut wrong) = (Ended::default(), Vec::new());
    for seed in 0..3_000 {
        let text = Memo::program(seed);
        match both_or_refused(&library.registry, options.clone(), false, &text) {
            Ok(same) => {
                if same.error.is_none() && same.road != Road::New {
                    wrong.push(format!("{text}\n--- old road: {:?}", same.answer));
                }
                ended.count(&same);
            }
            Err(difference) => wrong.push(format!("seed {seed}: {difference}")),
        }
    }
    println!("{ended:?}, {} differ", wrong.len());
    none_differs(&wrong);
    assert_eq!((ended.old, ended.unasked), (0, 0), "{ended:?}");
}
