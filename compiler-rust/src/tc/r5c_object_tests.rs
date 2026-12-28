//! Units with objects (R5c, CHECKER_REWRITE.md 10.24): the literal, a field read and set, the
//! type inferred and written, and the order of its fields wherever OCaml has another.

use super::decl_oracle::Rng;
use super::r5c_fork_tests::{Road, both, none_differs};
use super::r5c_gentype_tests::{alone, annotated, gentyped, library};
use super::steps;
use crate::driver::checker_probe::compiled;
use crate::driver::{CheckerChoice, CompilerOptions, compile_source_in_process};
use std::rc::Rc;

/// Fields are typed in the order written and one of a name is in the type
/// (compiler/ml/typecore.ml:3634-3673); a value is lowered before the object it is set in
/// (compiler/ml/translcore.ml:1542).
const EXPRESSIONS: &[&str] = &[
    "let o = {\"z\": 1, \"b\": \"x\", \"a\": [2.]}\nlet x = o[\"z\"]\nlet y = (o[\"b\"], o[\"a\"], o)",
    "@val external g: int => 'a = \"g\"\nlet o = {\"z\": g(1), \"b\": g(2), \"z\": g(3), \"\": 1, \"a-b\": 2, \"b\": 1}\nlet f = () => {\"x\": {\"y\": g(1), \"y\": 2}}[\"x\"][\"y\"]",
    "@val external g: int => 'a = \"g\"\nlet f = (o: {@set \"x\": int}) => o[\"x\"] = 1\nlet h = () => (g(1): {@set \"x\": int})[\"x\"] = g(2)\nlet k = o => {\n  o[\"x\"] = o[\"y\"]\n  o[\"y\"] = 1\n  o\n}",
    "let f = o => o[\"a\"][\"b\"](1)\nlet g = o => switch o[\"a\"] { | Some(x) => x | None => o[\"b\"] }\nlet h = (o, ~k={\"a\": 1}) => (o, k[\"a\"])",
    "@a let o = @b {\"x\": @c 1}\nlet y = (@d o)[\"x\"]\nlet z = @e (o[\"x\"])\nlet f = (o: {@set \"x\": int}) => @f (o[\"x\"] = 1)",
    "type rec t = {\"next\": option<t>, \"at\": int}\nlet rec f = (o: t) => switch o[\"next\"] { | Some(o) => f(o) | None => o[\"at\"] }\nlet o: t = {\"next\": Some({\"next\": None, \"at\": 1}), \"at\": 2}",
    "type r = {o: {\"z\": int, \"a\": string}, mutable p?: {\"q\": int}}\ntype v = A({\"z\": int}) | B(array<{\"z\": int}>)\nexception E({\"z\": int, \"b\": int})\nlet r = {o: {\"z\": 1, \"a\": \"\"}}\nlet x = (r.o[\"z\"], A({\"z\": 1}), B([{\"z\": 1}, {\"z\": 2}]), E({\"z\": 1, \"b\": 2}), #tag({\"z\": 1}))",
    "module M = {\n  type t = {\"z\": int, \"b\": array<int>}\n  let o: t = {\"z\": 1, \"b\": []}\n  module N = {\n    let f = (x: t) => x[\"b\"]\n  }\n}\nlet x = (M.o, M.N.f(M.o))\nopen M\nlet y = (o: t)",
    "let f = (x: {\"z\": 'a, \"b\": 'a}) => x[\"z\"]\nlet x = (f({\"z\": 1, \"b\": 2}), f({\"z\": \"\", \"b\": \"\"}))\nlet g = x => (x[\"a\"], x[\"a\"])\nlet e = %raw(\"{}\")\nlet h = () => (e: {..})",
    "let g = o => `a${o[\"b\"]}`\nlet h = o => { for i in o[\"from\"] to o[\"to\"] { o[\"at\"] = i } }\nlet k = o => { let (x, _) = o[\"r\"]; x }\ntype r<'a> = {contents: 'a}\nlet l = (o, (x: r<int>)) => { let {contents: x} = x; (x, o[\"r\"]) }",
];

/// In a unit without annotations and in one GenType reads. Its files are
/// OCaml's too.
const ANNOTATED: &[&str] = &[
    // A field that is set after its type was read: every reader has what it is in the end.
    "@genType let f = x => { let y = x[\"b\"]; x[\"b\"] = 1; y }",
    "@genType let f = x => { let y = x[\"b\"]; let g = () => { x[\"b\"] = 1 }; (y, g, x) }",
    "@genType let f = (x: {..\"z\": int, \"b\": int}) => { x[\"z\"] = 1; x }",
    "let f = x => { let y = x[\"b\"]; let _ = (y: int); x }\n@genType let g = (x: {..\"z\": int, \"b\": int}) => { let r = f(x); x[\"b\"] = 2; (r, x) }",
    // An open one that grew is one list of fields.
    "@genType let f: ({..\"z\": int, \"b\": int} as 'a) => ('a, int) = x => (x, x[\"a\"])",
    "@genType let f = x => { let p = x[\"z\"]; let q = x[\"b\"]; let r: int = x[\"a\"]; (p, q, r) }",
    "@genType let f = (x: {..\"z\": int, \"b\": int}) => (x, (x[\"a\"]: int))",
    "@genType let f = (x: {..\"z\": int, \"b\": int}) => { x[\"a\"] = 1; x }",
    // As typed below an annotation, by name in the type of a value, as written in a type and
    // an external; by name where `as` gives it a name.
    "@genType let o: {\"z\": int, \"b\": int, \"a\": int} = {\"z\": 1, \"b\": 2, \"a\": 3}\n@genType let p = {\"z\": 1, \"b\": 2, \"a\": 3}\n@genType let q: array<{\"z\": int, \"b\": int, \"a\": int}> = [o]\n@genType let r = (o, q)",
    "@genType let f = (x: {\"z\": int, \"b\": int, \"a\": int}) => x\n@genType let g: {\"z\": int, \"b\": int, \"a\": int} => int = _ => 1\n@genType let h: {..\"z\": int, \"b\": int} => int = _ => 1",
    "@genType let f: ({\"z\": int, \"b\": int} as 'a) => 'a = x => x\n@genType let g: ({..\"z\": int, \"b\": int} as 'a) => int = _ => 1\n@genType let h: ({\"z\": int, \"b\": int}, 'a) => 'a = (_, x) => x\n@genType let k: 'a. ({\"z\": int, \"b\": int}, 'a) => 'a = (_, x) => x",
    "@genType type o = {\"z\": int, @set \"b\": int, \"a\": Far.t}\n@genType type q<'a> = {...o, \"q\": 'a}\n@genType let f = (x: o, y: q<string>) => (x, y)",
    "@genType.import(\"./m\") external f: {\"z\": int, \"b\": Far.t, @set \"a\": int} => {\"q\": array<{\"z\": int, \"c\": int}>} = \"f\"\n@genType let g = f",
    "@genType let f = (x: {@set \"z\": int, \"b\": int}) => x\n@genType let v: {@set \"z\": int, \"b\": int} => int = _ => 1",
    "type o = {\"z\": int, \"b\": int}\n@genType let v: {...o, \"a\": int} => int = _ => 1\n@genType let f = (x: {...o, \"a\": int}) => x",
    "@genType let v = {\"z\": 1, \"b\": 2, \"z\": 3}\n@genType let w: {\"z\": int, \"b\": int} = {\"z\": 1, \"b\": 2, \"z\": 3}",
    "module M = {\n  type t = A\n  @genType let f = (x: {\"z\": t, \"b\": {\"y\": int, \"c\": t}}) => x\n  @genType let g: {\"z\": t, \"b\": int} => int = _ => 1\n}\n@genType let h = M.f\n@genType let x: {\"z\": M.t, \"b\": int} = {\"z\": M.A, \"b\": 1}",
    "%%private(let x = {\"z\": 1, \"b\": 2})\nlet y = {\"z\": 1, \"b\": 2}\n@genType let y = () => (x, y, [#z({\"z\": 1, \"b\": #q})])",
    // Beside an annotated item, and in an argument nobody reads.
    "@genType let x = 1\nlet y = {\"a\": x}",
    "@genType.import(\"./m\") external f: {\"x\": int} => int = \"f\"",
    "@genType.import(\"./m\") external f: Far.phantom<[#a], {\"x\": int}, int> => int = \"f\"",
    // A record in an object, a variant in it and it in a variant.
    "@genType type r = {o: {\"z\": [#z | #b], \"b\": option<int>}, p?: {\"q\": int}}\n@genType type v = A({\"z\": int, \"b\": int}) | B\n@genType let f = r => (r.o, A({\"z\": 1, \"b\": 2}))",
];

#[test]
fn an_object_compiles_as_todays() {
    let _alone = alone();
    let library = library();
    let mut wrong = Vec::new();
    for text in EXPRESSIONS.iter().chain(ANNOTATED) {
        for opens in [&[][..], &["Far"][..]] {
            let options = CompilerOptions {
                checker: CheckerChoice::Old,
                gentype_config: None,
                ..gentyped(opens)
            };
            match both(&library.registry, options, false, text) {
                Ok(same) if same.road != Road::Old => {}
                Ok(same) => wrong.push(format!("{text}\n--- by the old road: {:?}", same.answer)),
                Err(difference) => wrong.push(difference),
            }
        }
    }
    none_differs(&wrong);
}

#[test]
fn the_fields_of_an_object_are_generated_in_todays_order() {
    let _alone = alone();
    let library = library();
    annotated(&library, &gentyped(&[]), ANNOTATED, Road::New);
    // The checker declines it yet (`Declined::ObjectType`).
    let open = "@genType type p<'a> = {..\"z\": int} as 'a";
    annotated(&library, &gentyped(&[]), &[open], Road::Old);
}

/// A type of the generated programs.
#[derive(Clone)]
enum Kind {
    Int,
    Text,
    Far,
    Array(Rc<Kind>),
    Option(Rc<Kind>),
    /// The name, whether it can be set, the type.
    Object(Vec<(&'static str, bool, Kind)>),
    /// One tag with an argument, and one without; the order of tags is
    /// `r5c_gentype_module_tests`'s.
    Row(Rc<Kind>),
    /// A type of the program, and what it stands for.
    Named(String, Rc<Kind>),
}

impl Kind {
    fn settable(&self) -> bool {
        match self {
            Kind::Int | Kind::Text | Kind::Far => false,
            Kind::Array(of) | Kind::Option(of) | Kind::Row(of) | Kind::Named(_, of) => {
                of.settable()
            }
            Kind::Object(fields) => fields.iter().any(|(_, set, of)| *set || of.settable()),
        }
    }

    /// With no attribute before the first field: `external e: {@set ..` does not parse, for
    /// OCaml neither, at any depth.
    fn in_external(&self) -> Kind {
        let of = |of: &Rc<Kind>| Rc::new(of.in_external());
        match self {
            Kind::Array(it) => Kind::Array(of(it)),
            Kind::Option(it) => Kind::Option(of(it)),
            Kind::Row(it) => Kind::Row(of(it)),
            Kind::Object(fields) => {
                let fields = fields.iter().enumerate();
                let fields =
                    fields.map(|(at, (name, set, it))| (*name, *set && at > 0, it.in_external()));
                Kind::Object(fields.collect())
            }
            Kind::Int | Kind::Text | Kind::Far | Kind::Named(..) => self.clone(),
        }
    }

    fn fields(&self) -> Option<&Vec<(&'static str, bool, Kind)>> {
        match self {
            Kind::Object(fields) => Some(fields),
            Kind::Named(_, of) => of.fields(),
            _ => None,
        }
    }
}

/// Not in the order of their names, and in another one in the table of a written type.
const NAMES: [&str; 7] = ["z", "b", "Linear", "a", "y", "c", "Exponential"];

/// Units of object types, literals, functions that read, set and grow an object, externals and
/// modules, half of them annotated.
struct Program {
    rng: Rng,
    text: String,
    types: Vec<(String, Kind)>,
    /// Values that are generalized. One that is not is one node for the new checker, however
    /// it is read (CHECKER_DEPARTURES.md, Z-1), so it is read in its own module alone.
    values: Vec<(String, Kind)>,
    own: Vec<(String, Kind)>,
    /// Functions of one closed parameter.
    functions: Vec<(String, Kind)>,
    next: u32,
    /// The names in the one order all agree on, no growth: see [`Program::new`].
    by_name: bool,
    copied: bool,
}

impl Program {
    /// By name where today's checker departs from OCaml:
    /// `the_tags_of_a_module_with_an_alias_are_not_in_ocamls_order_today`.
    fn new(seed: u64) -> Program {
        match Program::written(seed, false) {
            program if program.copied => Program::written(seed, true),
            program => program,
        }
    }

    fn written(seed: u64, by_name: bool) -> Program {
        let mut program = Program {
            rng: Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) ^ 0x6F626A),
            text: "@val external any: unit => 'a = \"any\"\n".into(),
            types: Vec::new(),
            values: Vec::new(),
            own: Vec::new(),
            functions: Vec::new(),
            next: 0,
            by_name,
            copied: false,
        };
        let count = 4 + program.rng.below(6);
        program.items(count, 0);
        program
    }

    fn fresh(&mut self, stem: &str) -> String {
        self.next += 1;
        format!("{stem}{}", self.next)
    }

    fn names(&mut self) -> Vec<&'static str> {
        let count = 1 + self.rng.below(4) as usize;
        if self.by_name {
            return ["a", "b", "c"][..count.min(3)].to_vec();
        }
        let mut names = NAMES.to_vec();
        (0..count)
            .map(|_| names.remove(self.rng.below(names.len() as u64) as usize))
            .collect()
    }

    fn object(&mut self, depth: u32) -> Kind {
        let names = self.names();
        let fields = names.into_iter().map(|name| {
            let set = self.rng.below(5) == 0;
            (name, set, self.kind(depth + 1))
        });
        Kind::Object(fields.collect())
    }

    fn kind(&mut self, depth: u32) -> Kind {
        match self.rng.below(if depth < 3 { 11 } else { 4 }) {
            0 | 1 => Kind::Int,
            2 => Kind::Text,
            3 => Kind::Far,
            4 => Kind::Array(Rc::new(self.kind(depth + 1))),
            5 => Kind::Option(Rc::new(self.kind(depth + 1))),
            6 => Kind::Row(Rc::new(self.kind(depth + 1))),
            7 | 8 if !self.types.is_empty() => {
                let (name, of) =
                    self.types[self.rng.below(self.types.len() as u64) as usize].clone();
                Kind::Named(name, Rc::new(of))
            }
            _ => self.object(depth),
        }
    }

    fn field_texts(fields: &[(&'static str, bool, Kind)]) -> String {
        let fields = fields.iter().map(|(name, set, of)| {
            let set = if *set { "@set " } else { "" };
            format!("{set}\"{name}\": {}", Program::written_kind(of))
        });
        fields.collect::<Vec<_>>().join(", ")
    }

    fn written_kind(kind: &Kind) -> String {
        match kind {
            Kind::Int => "int".into(),
            Kind::Text => "string".into(),
            Kind::Far => "Far.t".into(),
            Kind::Array(of) => format!("array<{}>", Program::written_kind(of)),
            Kind::Option(of) => format!("option<{}>", Program::written_kind(of)),
            Kind::Object(fields) => format!("{{{}}}", Program::field_texts(fields)),
            Kind::Row(of) => format!("[#a({}) | #b]", Program::written_kind(of)),
            Kind::Named(name, _) => name.clone(),
        }
    }

    /// An expression of the type `kind`.
    fn value(&mut self, kind: &Kind) -> String {
        if kind.settable() {
            return format!("(any(): {})", Program::written_kind(kind));
        }
        match kind {
            Kind::Int => {
                ["1", "true ? 1 : 2", "{\"q\": 1}[\"q\"]"][self.rng.below(3) as usize].into()
            }
            Kind::Text => "\"s\"".into(),
            Kind::Far => ["Far.A", "Far.B(1)", "Far.one"][self.rng.below(3) as usize].into(),
            // Stated: `[None]` has a type that is not generalized.
            Kind::Array(of) => {
                let (value, of) = (self.value(of), Program::written_kind(of));
                format!("([{value}]: array<{of}>)")
            }
            Kind::Option(of) => match self.rng.below(3) {
                0 => "None".into(),
                _ => format!("Some({})", self.value(of)),
            },
            Kind::Row(of) => match self.rng.below(3) {
                0 => "#b".into(),
                _ => format!("#a({})", self.value(of)),
            },
            Kind::Named(_, of) => self.value(of),
            Kind::Object(fields) => {
                let mut parts: Vec<String> = Vec::new();
                for (name, _, of) in fields {
                    parts.push(format!("\"{name}\": {}", self.value(of)));
                }
                if !self.by_name && self.rng.below(6) == 0 {
                    let (name, _, of) = &fields[0];
                    parts.push(format!("\"{name}\": {}", self.value(of)));
                }
                format!("{{{}}}", parts.join(", "))
            }
        }
    }

    fn annotation(&mut self) -> &'static str {
        ["@genType ", "@genType ", "@genType.as(\"Said\") ", "", ""][self.rng.below(5) as usize]
    }

    fn line(&mut self, text: &str) {
        self.text.push_str(text);
        self.text.push('\n');
    }

    /// A function of an object that is read, set and, when it is open, grows.
    fn uses(&mut self) {
        let (name, note) = (self.fresh("f"), self.annotation());
        let how = self.rng.below(5);
        let shape = self.object(1);
        let mut fields = shape.fields().expect("an object").clone();
        let inside = Program::field_texts(&fields);
        let open = how >= 2;
        let param = match how {
            0 => format!("(x: {{{inside}}})"),
            1 => format!("(x: {{{inside}}} as 'k)"),
            2 => format!("(x: {{..{inside}}})"),
            3 => format!("(x: {{..{inside}}} as 'k)"),
            _ => {
                fields.clear();
                "x".into()
            }
        };
        let mut body = String::new();
        let mut read: Vec<String> = Vec::new();
        for _ in 0..1 + self.rng.below(4) {
            let known = (self.rng.below(fields.len() as u64 + 1)) as usize;
            let (field, set, of) = match fields.get(known) {
                Some(found) => found.clone(),
                None if open && !self.by_name => {
                    let free: Vec<_> = NAMES
                        .iter()
                        .filter(|name| fields.iter().all(|field| field.0 != **name))
                        .collect();
                    if free.is_empty() {
                        continue;
                    }
                    let name = *free[self.rng.below(free.len() as u64) as usize];
                    let field = (name, false, self.kind(2));
                    fields.push(field.clone());
                    field
                }
                None => continue,
            };
            if (open || set) && self.rng.below(3) == 0 {
                let value = self.value(&of);
                body.push_str(&format!("  x[\"{field}\"] = {value}\n"));
            } else {
                let local = self.fresh("l");
                let of = Program::written_kind(&of);
                let read_it = match self.rng.below(3) {
                    0 => format!("  let {local} = x[\"{field}\"]\n"),
                    1 => format!("  let {local} = (x[\"{field}\"]: {of})\n"),
                    _ => format!("  let {local}: {of} = x[\"{field}\"]\n"),
                };
                body.push_str(&read_it);
                read.push(local);
            }
        }
        let last = read.last().cloned().unwrap_or("1".into());
        let result = match self.rng.below(5) {
            0 => "x".into(),
            1 => format!("(x, {last})"),
            2 if self.by_name => format!("{{\"a\": x, \"b\": {last}}}"),
            2 => format!("{{\"z\": x, \"b\": {last}}}"),
            3 => format!("(Some([#q(x)]), {last})"),
            _ => last,
        };
        self.line(&format!(
            "{note}let {name} = {param} => {{\n{body}  {result}\n}}"
        ));
        if how == 0 {
            self.functions.push((name, shape));
        }
    }

    fn item(&mut self, depth: u32) {
        let note = self.annotation();
        match self.rng.below(if depth < 2 { 13 } else { 10 }) {
            0 | 1 => {
                let (name, of) = (self.fresh("t"), self.object(0));
                let inside = Program::field_texts(of.fields().expect("an object"));
                self.line(&format!("{note}type {name} = {{{inside}}}"));
                self.types.push((name, of));
            }
            2 => {
                // An inherited one, whose fields come first or last.
                let known = self.types.iter().filter(|known| known.1.fields().is_some());
                let known: Vec<_> = known.cloned().collect();
                let Some((from, of)) =
                    known.get(self.rng.below(known.len().max(1) as u64) as usize)
                else {
                    return;
                };
                let name = self.fresh("t");
                let mut fields = of.fields().expect("an object").clone();
                fields.push(("zz", false, Kind::Int));
                self.line(&format!("{note}type {name} = {{...{from}, \"zz\": int}}"));
                self.types.push((name, Kind::Object(fields)));
            }
            3 => {
                let (name, of) = (self.fresh("v"), self.object(0));
                let value = self.value(&of);
                let of_text = Program::written_kind(&of);
                match self.rng.below(2) {
                    0 => self.line(&format!("{note}let {name} = {value}")),
                    _ => self.line(&format!("{note}let {name}: {of_text} = {value}")),
                }
                self.own.push((name, of));
            }
            4 => {
                let (name, of) = (self.fresh("g"), self.object(0));
                let (value, text) = (self.value(&of), Program::written_kind(&of));
                match self.rng.below(4) {
                    0 => self.line(&format!("{note}let {name} = () => {value}")),
                    1 => self.line(&format!("{note}let {name}: unit => {text} = () => {value}")),
                    2 => self.line(&format!("{note}let {name} = (): {text} => {value}")),
                    _ => self.line(&format!(
                        "{note}let {name}: ({text} as 'k, int) => 'k = (x, _) => x"
                    )),
                }
            }
            5..=7 => self.uses(),
            8 => {
                let (name, a, b) = (self.fresh("e"), self.object(0), self.kind(0));
                let texts = [a, b].map(|of| Program::written_kind(&of.in_external()));
                let [a, b] = texts;
                let start = ["@genType.import(\"./m\") ", "@val "][self.rng.below(2) as usize];
                self.line(&format!("{start}external {name}: {a} => {b} = \"e\""));
                self.values.push((name, Kind::Int));
            }
            9 => {
                // What is known already, together.
                let name = self.fresh("w");
                let mut parts: Vec<String> = Vec::new();
                for known in [&self.values, &self.own] {
                    if !known.is_empty() {
                        let at = self.rng.below(known.len() as u64) as usize;
                        parts.push(known[at].0.clone());
                    }
                }
                if !self.functions.is_empty() {
                    let at = self.rng.below(self.functions.len() as u64) as usize;
                    let (function, of) = self.functions[at].clone();
                    let value = self.value(&of);
                    parts.push(format!("{function}({value})"));
                }
                parts.push("1".into());
                let parts = parts.join(", ");
                self.line(&format!("{note}let {name} = () => ({parts}, 2)"));
            }
            _ => {
                let name = self.fresh("M");
                let (types, values, functions) =
                    (self.types.len(), self.values.len(), self.functions.len());
                let own = std::mem::take(&mut self.own);
                self.line(&format!("{note}module {name} = {{").replace("(\"Said\")", "(\"Mod\")"));
                let count = 1 + self.rng.below(4);
                self.items(count, depth + 1);
                if self.rng.below(5) == 0 {
                    let alias = self.fresh("K");
                    self.line(&format!("module {alias} = Far.N"));
                    self.copied = true;
                }
                self.line("}");
                self.own = own;
                let outside = |known: &mut (String, Kind)| known.0 = format!("{name}.{}", known.0);
                self.types[types..].iter_mut().for_each(outside);
                self.values[values..].iter_mut().for_each(outside);
                self.functions[functions..].iter_mut().for_each(outside);
                // A type names those before it as they were named in the module.
                for (_, of) in &mut self.types[types..] {
                    *of = outside_of(of, &name);
                }
                for (_, of) in &mut self.functions[functions..] {
                    *of = outside_of(of, &name);
                }
            }
        }
    }

    fn items(&mut self, count: u64, depth: u32) {
        for _ in 0..count {
            self.item(depth);
        }
    }
}

/// `kind` with each name of the module `module` as it is outside: a name says which type it
/// is by its number.
fn outside_of(kind: &Kind, module: &str) -> Kind {
    let inside: u32 = number(module);
    let of = |of: &Rc<Kind>| Rc::new(outside_of(of, module));
    match kind {
        Kind::Int | Kind::Text | Kind::Far => kind.clone(),
        Kind::Array(it) => Kind::Array(of(it)),
        Kind::Option(it) => Kind::Option(of(it)),
        Kind::Row(it) => Kind::Row(of(it)),
        Kind::Object(fields) => {
            let fields = fields.iter();
            Kind::Object(
                fields
                    .map(|(name, set, it)| (*name, *set, outside_of(it, module)))
                    .collect(),
            )
        }
        Kind::Named(name, it) if number(name.split('.').next().expect("a part")) > inside => {
            Kind::Named(format!("{module}.{name}"), of(it))
        }
        Kind::Named(name, it) => Kind::Named(name.clone(), of(it)),
    }
}

fn number(name: &str) -> u32 {
    name[1..].parse().expect("a letter and a number")
}

#[test]
fn generated_objects_compile_as_todays() {
    let _alone = alone();
    let library = library();
    let (mut taken, mut wrong, mut by_name) = (Vec::new(), Vec::new(), 0);
    let mut old = 0;
    for seed in 0..3_000 {
        let program = Program::new(seed);
        by_name += u32::from(program.by_name);
        match both(&library.registry, gentyped(&[]), false, &program.text) {
            Ok(same) if same.road == Road::New => taken.push(program.text),
            Ok(same) => {
                old += 1;
                println!("{}\n--- old road: {:?}", program.text, same.answer);
            }
            Err(difference) => wrong.push(difference),
        }
    }
    println!("{} new, {old} old, {by_name} by name", taken.len());
    none_differs(&wrong);
    assert!(taken.len() >= 2_900, "{}", taken.len());
    for form in [
        "@set ",
        "{..",
        "as 'k",
        "{...",
        "[\"z\"] = ",
        "@genType.import",
        "module M",
        "Far.N",
        "[#a({",
        "\"q\": 1}[\"q\"]",
    ] {
        let with = taken.iter().filter(|text| text.contains(form)).count();
        println!("{form:?}: {with}");
        assert!(with >= 100, "{form:?}: {with}");
    }
}

/// 1 step a field, whatever makes the object, but for the names: a type that is written has
/// them sorted twice (`RowState::sort` and `Types::object`), which are no steps.
#[test]
fn long_objects_are_linear() {
    let _alone = alone();
    // The parser, and GenType on either road, recurse in the fields.
    let thread = std::thread::Builder::new().stack_size(1 << 30);
    thread
        .spawn(linear)
        .expect("a thread")
        .join()
        .expect("linear");
}

fn linear() {
    let library = library();
    let cost = |text: String| {
        [CheckerChoice::Old, CheckerChoice::New].map(|checker| {
            let on = CompilerOptions {
                checker,
                ..gentyped(&[])
            };
            steps::scope(|| {
                let registry = &library.registry;
                compile_source_in_process(&text, "Case.res", "Case", &on, registry, false, None)
                    .expect("it compiles");
                assert_eq!(compiled(), checker == CheckerChoice::New);
            })
        })
    };
    let costs = |count: usize| {
        let each = |line: &dyn Fn(usize) -> String| {
            let lines: Vec<_> = (0..count).map(line).collect();
            lines.join(", ")
        };
        // Neither by name nor by the table: 7919 is a prime.
        let name = |at: usize| (at * 7919) % count;
        let types = each(&|at| format!("\"f{}\": int", name(at)));
        let values = each(&|at| format!("\"f{}\": 1", name(at)));
        [
            format!("@genType let o = {{{values}}}"),
            format!("@genType let o: {{{types}}} = {{{values}}}"),
            format!("@genType type t = {{{types}}}\n@genType let f = (x: t) => x"),
            format!("@genType let f = (x: {{{types}}}) => x[\"f1\"]"),
            format!("let o = {{{}}}", each(&|_| "\"a\": 1".to_string())),
            format!("let o = [{}]", each(&|at| format!("{{\"a\": {at}}}"))),
        ]
        .map(cost)
    };
    let (small, large) = (costs(1_000), costs(10_000));
    println!("objects, old and new: {small:?} {large:?}");
    for (small, large) in small.into_iter().zip(large) {
        assert!(large[1] <= 10 * small[1] + 1_000, "{small:?} {large:?}");
    }
}
