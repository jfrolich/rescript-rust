//! The generated units of R5b-2 (CHECKER_REWRITE.md 10.22): constructors, records,
//! optional and polymorphic fields, tuples, arrays, `switch` and every pattern
//! below it, over types of the unit and of another one. A seed gives a unit
//! that is made for its types, with a fault here and there; `member_tests`
//! compares today's checker, the new one and OCaml.
//!
//! A unit is a tree that knows no grammar: [`Tree`] is text around parts of a
//! [`Sort`], so that one function makes it smaller.

use super::decl_oracle::Rng;

/// Where one part can stand for another.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Sort {
    Expression,
    Pattern,
    /// A case, a field, an item: it can only be left out.
    Part,
}

/// `open part sep part close`.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Tree {
    pub sort: Sort,
    open: String,
    sep: &'static str,
    close: &'static str,
    /// Fewer parts than this are another construct.
    least: usize,
    pub parts: Vec<Tree>,
}

fn leaf(sort: Sort, text: impl Into<String>) -> Tree {
    tree(sort, text, "", "", 0, vec![])
}

fn tree(
    sort: Sort,
    open: impl Into<String>,
    sep: &'static str,
    close: &'static str,
    least: usize,
    parts: Vec<Tree>,
) -> Tree {
    Tree {
        sort,
        open: open.into(),
        sep,
        close,
        least,
        parts,
    }
}

impl Tree {
    pub fn write(&self, out: &mut String) {
        out.push_str(&self.open);
        for (at, part) in self.parts.iter().enumerate() {
            out.push_str(if at == 0 { "" } else { self.sep });
            part.write(out);
        }
        out.push_str(self.close);
    }

    pub fn text(&self) -> String {
        let mut out = String::new();
        self.write(&mut out);
        out
    }

    /// Those inside it that can stand in its place.
    fn inside(&self, sort: Sort, out: &mut Vec<Tree>) {
        for part in &self.parts {
            if part.sort == sort {
                out.push(part.clone());
            } else {
                part.inside(sort, out);
            }
        }
    }

    /// Every tree one step smaller.
    pub fn smaller(&self) -> Vec<Tree> {
        let mut out = Vec::new();
        let least = match self.sort {
            Sort::Expression => "1",
            Sort::Pattern => "_",
            Sort::Part => "",
        };
        if self.sort != Sort::Part {
            if self.open != least {
                out.push(leaf(self.sort, least));
            }
            self.inside(self.sort, &mut out);
        }
        for at in 0..self.parts.len() {
            if self.parts.len() > self.least {
                let mut fewer = self.clone();
                fewer.parts.remove(at);
                out.push(fewer);
            }
            for part in self.parts[at].smaller() {
                let mut smaller = self.clone();
                smaller.parts[at] = part;
                out.push(smaller);
            }
        }
        out
    }
}

/// A type the generator makes values of.
#[derive(Clone, Debug, PartialEq)]
enum Of {
    Int,
    Text,
    Float,
    Bool,
    /// A parameter of a declaration.
    Var(u8),
    Tuple(Vec<Of>),
    Array(Box<Of>),
    Option(Box<Of>),
    List(Box<Of>),
    /// (R5b-6)
    Dict(Box<Of>),
    /// `'b. 'b => 'b`.
    Identity,
    /// `exn`. (R5b-6)
    Exception,
    Promise(Box<Of>),
    /// A row of [`DECLARED`], where it comes from, its arguments.
    Named(usize, From, Vec<Of>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum From {
    Unit,
    Library,
    /// By the other unit's alias of the library.
    Alias,
}

impl From {
    fn prefix(self) -> &'static str {
        match self {
            From::Unit => "",
            From::Library => "Shapes.",
            From::Alias => "Again.S.",
        }
    }
}

/// A declaration of the library, and of a unit that takes it over: its name with
/// its parameters, its body, and the rows it names. The members are read
/// from the text: one place says what a type is.
struct Declared {
    head: &'static str,
    body: &'static str,
    needs: &'static [usize],
}

const fn declared(head: &'static str, body: &'static str, needs: &'static [usize]) -> Declared {
    Declared { head, body, needs }
}

/// Names of constructors and labels come back in many of them.
const DECLARED: [Declared; 27] = [
    declared("num", "int", &[]),
    declared("text", "string", &[]),
    declared("real", "float", &[]),
    declared("flag", "bool", &[]),
    declared("row<'a>", "array<'a>", &[]),
    declared("maybe<'a>", "option<'a>", &[]),
    declared("two<'a>", "('a, 'a)", &[]),
    declared("v1", "A | B(int) | C(string, num)", &[0]),
    declared("v2<'a>", "A('a) | D | E('a, 'a)", &[]),
    declared("v3", "B | D(v1)", &[7]),
    declared("r1", "{x: int, y: string}", &[]),
    declared("r2", "{x: int, z: bool}", &[]),
    declared("r3<'a>", "{x: 'a, y: string, mutable m: 'a}", &[]),
    declared("o1", "{x: int, y?: string, w?: option<int>}", &[]),
    declared("o2", "{a?: int, b?: string}", &[]),
    declared("e1", "v1 = A | B(int) | C(string, num)", &[7, 0]),
    declared(
        "e2<'a>",
        "r3<'a> = {x: 'a, y: string, mutable m: 'a}",
        &[12],
    ),
    declared("pv", "private A | F(int)", &[]),
    declared("pr", "private {x: int, y: string}", &[]),
    declared("ab1", "v2<int>", &[8]),
    declared("ab2<'a>", "r3<array<'a>>", &[12]),
    declared("p1", "{id: 'b. 'b => 'b, n: int}", &[]),
    declared("deep<'a>", "Leaf | Node(deep<'a>, 'a, deep<'a>)", &[]),
    declared("pairs", "P((int, string)) | Q(int, string)", &[]),
    declared("r4", "{x: int, y: string}", &[]),
    declared("free<'a>", "{n: int, z: bool}", &[]),
    declared(
        "holds<'a>",
        "{v: v2<'a>, r: r1, t: ('a, flag)}",
        &[8, 10, 3],
    ),
];

/// The exceptions of the library, and of a unit that declares its own by these
/// names: a name, its arguments or the exception it is, and the type it names.
/// `B`, `D` and `Q` are constructors of variants too. (R5b-6)
const EXCEPTIONS: [(&str, &str, Option<usize>); 8] = [
    ("B", "(string)", None),
    ("Stop", "", None),
    ("D", "(int, string)", None),
    ("Q", "((int, string))", None),
    ("Held", "(r1)", Some(10)),
    ("Cause", "(exn, option<int>)", None),
    ("Other", " = Failure", None),
    ("Halt", " = Stop", None),
];

/// Those of every unit that have a value to be made.
const PREDEFINED_EXCEPTIONS: [(&str, &str); 6] = [
    ("Not_found", ""),
    ("Failure", "(string)"),
    ("End_of_file", ""),
    ("Invalid_argument", "(string)"),
    ("Division_by_zero", ""),
    ("Match_failure", "((string, int, int))"),
];

/// The types of the arguments of an exception written as in [`EXCEPTIONS`].
fn exception_arguments(text: &str, from: From) -> Vec<Of> {
    if let Some(other) = text.strip_prefix(" = ") {
        let predefined = PREDEFINED_EXCEPTIONS.iter().find(|row| row.0 == other);
        let own = EXCEPTIONS.iter().find(|row| row.0 == other);
        let text = match (predefined, own) {
            (Some(row), _) => row.1,
            (None, row) => row.expect("an exception").1,
        };
        return exception_arguments(text, from);
    }
    let Some(inner) = text.strip_prefix('(') else {
        return vec![];
    };
    let arguments = split(&inner[..inner.len() - 1], ',');
    let arguments = arguments.iter().map(|part| read_type(part, from));
    arguments.collect()
}

/// What a declaration is, read from its text.
#[derive(Clone, Debug)]
enum Body {
    Same(Of),
    Variant(Vec<(String, Vec<Of>)>),
    Record(Vec<Label>),
}

#[derive(Clone, Debug)]
struct Label {
    name: String,
    ty: Of,
    optional: bool,
    mutable: bool,
}

/// The parts of `text` between commas or bars that stand in no bracket.
fn split(text: &str, by: char) -> Vec<&str> {
    let (mut depth, mut from) = (0, 0);
    let mut out = Vec::new();
    let mut before = ' ';
    for (at, c) in text.char_indices() {
        match c {
            '(' | '<' | '{' => depth += 1,
            '>' if before == '=' => {}
            ')' | '>' | '}' => depth -= 1,
            _ if c == by && depth == 0 => {
                out.push(text[from..at].trim());
                from = at + 1;
            }
            _ => {}
        }
        before = c;
    }
    out.push(text[from..].trim());
    out
}

fn read_type(text: &str, from: From) -> Of {
    if text == "'b. 'b => 'b" {
        return Of::Identity;
    }
    if text == "'a" {
        return Of::Var(0);
    }
    if let Some(inner) = text.strip_prefix('(') {
        let parts = split(&inner[..inner.len() - 1], ',');
        return Of::Tuple(parts.iter().map(|part| read_type(part, from)).collect());
    }
    let (name, args) = match text.split_once('<') {
        Some((name, args)) => (name, split(&args[..args.len() - 1], ',')),
        None => (text, vec![]),
    };
    let mut args: Vec<Of> = args.iter().map(|arg| read_type(arg, from)).collect();
    let mut one = || Box::new(args.remove(0));
    match name {
        "int" => Of::Int,
        "string" => Of::Text,
        "float" => Of::Float,
        "exn" => Of::Exception,
        "bool" => Of::Bool,
        "array" => Of::Array(one()),
        "option" => Of::Option(one()),
        name => {
            let row = DECLARED
                .iter()
                .position(|row| row.head.split('<').next() == Some(name));
            Of::Named(row.expect("a type of the table"), from, args)
        }
    }
}

fn body_of(row: usize, from: From) -> Body {
    let text = DECLARED[row].body;
    let text = text.strip_prefix("private ").unwrap_or(text);
    // What follows the type it is declared equal to.
    let text = text.split_once(" = ").map_or(text, |(_, text)| text);
    if let Some(labels) = text.strip_prefix('{') {
        let labels = split(&labels[..labels.len() - 1], ',');
        return Body::Record(
            labels
                .iter()
                .map(|label| {
                    let (name, ty) = label.split_once(": ").expect("a label");
                    let mutable = name.starts_with("mutable ");
                    let name = name.trim_start_matches("mutable ");
                    Label {
                        name: name.trim_end_matches('?').to_string(),
                        ty: read_type(ty, from),
                        optional: name.ends_with('?'),
                        mutable,
                    }
                })
                .collect(),
        );
    }
    if !text.starts_with(|c: char| c.is_ascii_uppercase()) {
        return Body::Same(read_type(text, from));
    }
    let constructors = split(text, '|');
    Body::Variant(
        constructors
            .iter()
            .map(|constructor| match constructor.split_once('(') {
                None => (constructor.to_string(), vec![]),
                Some((name, args)) => {
                    let args = split(&args[..args.len() - 1], ',');
                    let args = args.iter().map(|arg| read_type(arg, from));
                    (name.to_string(), args.collect())
                }
            })
            .collect(),
    )
}

/// `ty` with the arguments of its declaration for its parameters.
fn applied(ty: &Of, args: &[Of]) -> Of {
    let all = |parts: &[Of]| parts.iter().map(|part| applied(part, args)).collect();
    let one = |part: &Of| Box::new(applied(part, args));
    match ty {
        Of::Var(at) => args[*at as usize].clone(),
        Of::Tuple(parts) => Of::Tuple(all(parts)),
        Of::Array(part) => Of::Array(one(part)),
        Of::Option(part) => Of::Option(one(part)),
        Of::List(part) => Of::List(one(part)),
        Of::Dict(part) => Of::Dict(one(part)),
        Of::Promise(part) => Of::Promise(one(part)),
        Of::Named(row, from, parts) => Of::Named(*row, *from, all(parts)),
        Of::Int | Of::Text | Of::Float | Of::Bool | Of::Identity | Of::Exception => ty.clone(),
    }
}

/// The text of the library, a declaration a line.
pub(crate) fn library() -> String {
    let mut out = String::new();
    for row in 0..DECLARED.len() {
        out += &declaration(row);
        out.push('\n');
    }
    for (name, arguments, _) in EXCEPTIONS {
        out += &format!("exception {name}{arguments}\n");
    }
    out
}

/// The unit with an alias of it.
pub(crate) const AGAIN: &str = "module S = Shapes\n";

/// `Primitive_promise` of the runtime, which `async` and `await` look up. (R5b-6)
pub(crate) const PROMISES: &str = "external unsafe_async: 'a => promise<'a> = \"%identity\"
external unsafe_await: promise<'a> => 'a = \"%await\"
";

fn declaration(row: usize) -> String {
    let Declared { head, body, .. } = &DECLARED[row];
    let name = head.split('<').next().expect("a name");
    let itself = body.contains(&format!("({name}<"));
    format!("type {}{head} = {body}", if itself { "rec " } else { "" })
}

/// A generated unit.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Case {
    /// Its items, one a line.
    pub items: Tree,
    /// It is compiled with `-open Shapes`.
    pub opened: bool,
}

struct Maker {
    rng: Rng,
    /// The values in scope, the innermost last.
    known: Vec<(String, Of)>,
    /// The rows the unit has declared.
    own: Vec<usize>,
    /// The rows of [`EXCEPTIONS`] it has declared.
    own_exceptions: Vec<usize>,
    opened: bool,
    /// `await` may stand here.
    awaits: bool,
    /// One in how many choices is a fault; 0: none.
    faults: u64,
    names: usize,
}

use Sort::{Expression, Part, Pattern};

impl Maker {
    fn one_in(&mut self, n: u64) -> bool {
        self.rng.below(n) == 0
    }

    fn fault(&mut self) -> bool {
        self.faults != 0 && self.one_in(self.faults)
    }

    fn pick(&mut self, count: usize) -> usize {
        self.rng.below(count as u64) as usize
    }

    /// A name for a value; one in ten hides another.
    fn name(&mut self) -> String {
        if self.names != 0 && self.one_in(10) {
            return format!("x{}", self.pick(self.names));
        }
        self.names += 1;
        format!("x{}", self.names - 1)
    }

    fn any_type(&mut self, depth: u32) -> Of {
        match self.rng.below(if depth == 0 { 5 } else { 20 }) {
            0 => Of::Int,
            1 => Of::Text,
            2 => Of::Bool,
            3 => Of::Float,
            4 => Of::Exception,
            5 => {
                let count = 2 + self.pick(2);
                Of::Tuple((0..count).map(|_| self.any_type(depth - 1)).collect())
            }
            6 => Of::Array(Box::new(self.any_type(depth - 1))),
            7 | 8 => Of::Option(Box::new(self.any_type(depth - 1))),
            19 => Of::Dict(Box::new(self.any_type(depth - 1))),
            18 => Of::Promise(Box::new(self.any_type(depth - 1))),
            9 => Of::List(Box::new(self.any_type(depth - 1))),
            _ => self.named(depth),
        }
    }

    /// A type of the unit, more often than one of the library.
    fn named(&mut self, depth: u32) -> Of {
        let (row, from) = if self.own.is_empty() || self.one_in(3) {
            let from = if self.one_in(3) {
                From::Alias
            } else {
                From::Library
            };
            (self.pick(DECLARED.len()), from)
        } else {
            let at = self.pick(self.own.len());
            (self.own[at], From::Unit)
        };
        let args = match DECLARED[row].head.contains('<') {
            true => vec![self.any_type(depth.saturating_sub(1))],
            false => vec![],
        };
        Of::Named(row, from, args)
    }

    /// An exception of the unit, of the library or of every unit: its name, where it
    /// comes from and its arguments. With `ends` one that has none.
    fn exception(&mut self, ends: bool) -> (&'static str, From, Vec<Of>) {
        if ends {
            return ("Not_found", From::Unit, vec![]);
        }
        let own = self.own_exceptions.len();
        match self.rng.below(4) {
            0 => {
                let (name, text) = PREDEFINED_EXCEPTIONS[self.pick(PREDEFINED_EXCEPTIONS.len())];
                (name, From::Unit, exception_arguments(text, From::Unit))
            }
            1 | 2 if own != 0 => {
                let picked = self.pick(own);
                let at = self.own_exceptions[picked];
                let (name, text, _) = EXCEPTIONS[at];
                (name, From::Unit, exception_arguments(text, From::Unit))
            }
            by => {
                let from = if by == 1 { From::Alias } else { From::Library };
                let (name, text, _) = EXCEPTIONS[self.pick(EXCEPTIONS.len())];
                (name, from, exception_arguments(text, from))
            }
        }
    }

    /// The name of a member as written: by its module, or without it, which is
    /// right only when its type is known, or with the library opened.
    fn member(&mut self, name: &str, from: From) -> String {
        let bare = match from {
            From::Unit => !self.fault(),
            From::Library | From::Alias => self.one_in(if self.opened { 2 } else { 4 }),
        };
        let prefix = match (bare, from) {
            (true, _) => "",
            (false, From::Unit) => "Shapes.",
            (false, _) => from.prefix(),
        };
        format!("{prefix}{name}")
    }

    // ----- Expressions -----

    /// An expression of type `ty`, or of another when there is a fault.
    fn value(&mut self, ty: &Of, depth: u32) -> Tree {
        if self.fault() {
            let other = self.any_type(1);
            return self.value_of(&other, depth.min(1));
        }
        let known: Vec<String> = {
            let same = self.known.iter().filter(|(_, known)| known == ty);
            same.map(|(name, _)| name.clone()).collect()
        };
        if !known.is_empty() && !self.one_in(4) {
            let at = self.pick(known.len());
            return leaf(Expression, known[at].clone());
        }
        if depth == 0 {
            return self.value_of(ty, 0);
        }
        match self.rng.below(14) {
            13 if self.awaits => {
                let promise = Of::Promise(Box::new(ty.clone()));
                let promise = self.value(&promise, depth - 1);
                tree(Expression, "(await ", "", ")", 1, vec![promise])
            }
            0 | 1 => self.switch(ty, depth - 1),
            12 => {
                // `(try (e) catch { | p => e .. })`. What throws is of no interest.
                let body = self.value(ty, depth - 1);
                let mut cases = Vec::new();
                for _ in 0..1 + self.pick(3) {
                    cases.push(self.case(&Of::Exception, ty, depth - 1, false));
                }
                let cases = tree(Part, "", " ", "})", 1, cases);
                tree(Expression, "(try (", ") catch { ", "", 2, vec![body, cases])
            }
            2 => {
                let bound = self.any_type(2);
                let body = self.value(&bound, depth - 1);
                let name = self.name();
                let mark = self.known.len();
                self.known.push((name.clone(), bound));
                let below = self.value(ty, depth - 1);
                self.known.truncate(mark);
                let open = format!("{{let {name} = ");
                tree(Expression, open, "; ", "}", 2, vec![body, below])
            }
            3 => {
                // `((x, ..) => e)(a, ..)`: the type of `x` comes from what is done
                // with it.
                let bound = self.any_type(2);
                let name = self.name();
                let mark = self.known.len();
                self.known.push((name.clone(), bound.clone()));
                let awaits = std::mem::replace(&mut self.awaits, false);
                let body = self.value(ty, depth - 1);
                self.awaits = awaits;
                self.known.truncate(mark);
                let argument = self.value(&bound, depth - 1);
                let open = format!("({name} => ");
                tree(Expression, open, ")(", ")", 2, vec![body, argument])
            }
            4 | 5 => self.read(ty, depth - 1),
            _ => self.value_of(ty, depth),
        }
    }

    /// `e.l` of a type that has a label of this type.
    fn read(&mut self, ty: &Of, depth: u32) -> Tree {
        for _ in 0..8 {
            let Of::Named(row, from, mut args) = self.named(1) else {
                continue;
            };
            let Body::Record(labels) = body_of(row, from) else {
                continue;
            };
            let label = labels[self.pick(labels.len())].clone();
            if label.ty == Of::Var(0) {
                args = vec![ty.clone()];
            }
            let mut found = applied(&label.ty, &args);
            if label.optional {
                found = Of::Option(Box::new(found));
            }
            if found != *ty {
                continue;
            }
            let record = self.value(&Of::Named(row, from, args), depth);
            let open = "(";
            let name = self.member(&label.name, from);
            let read = tree(Expression, open, "", ")", 1, vec![record]);
            // The label is a part of its own, which nothing can replace.
            let name = leaf(Part, format!(".{name}"));
            return tree(Expression, "", "", "", 2, vec![read, name]);
        }
        self.value_of(ty, depth)
    }

    /// An expression whose form says its type.
    fn value_of(&mut self, ty: &Of, depth: u32) -> Tree {
        let less = depth.saturating_sub(1);
        match ty {
            Of::Int | Of::Var(_) => {
                let text = ["0", "1", "2", "7"][self.pick(4)];
                leaf(Expression, text)
            }
            Of::Text => leaf(Expression, ["\"\"", "\"a\"", "\"b\""][self.pick(3)]),
            Of::Float => leaf(Expression, ["1.5", "2."][self.pick(2)]),
            Of::Bool => leaf(Expression, ["true", "false"][self.pick(2)]),
            Of::Identity => match self.rng.below(4) {
                0 if self.faults != 0 => leaf(Expression, "x => {let _ = x == 1; x}"),
                1 => leaf(Expression, "{let i = y => y; i}"),
                _ => leaf(Expression, "x => x"),
            },
            Of::Promise(part) => {
                let awaits = std::mem::replace(&mut self.awaits, true);
                let part = self.value(part, less);
                self.awaits = awaits;
                tree(Expression, "(async () => ", "", ")()", 1, vec![part])
            }
            Of::Exception => {
                let (name, from, types) = self.exception(depth == 0);
                let name = self.member(name, from);
                let mut parts: Vec<Tree> = types.iter().map(|ty| self.value(ty, less)).collect();
                if self.fault() {
                    parts.push(leaf(Expression, "1"));
                }
                constructed(Expression, name, parts, self.one_in(6))
            }
            Of::Tuple(parts) => {
                let mut parts: Vec<Tree> =
                    parts.iter().map(|part| self.value(part, less)).collect();
                if self.fault() {
                    parts.push(leaf(Expression, "1"));
                }
                tree(Expression, "(", ", ", ")", 2, parts)
            }
            Of::Array(part) => {
                let parts = self.elements(ty, part, "", less);
                tree(Expression, "[", ", ", "]", 0, parts)
            }
            Of::List(part) => {
                let parts = self.elements(ty, part, "", less);
                tree(Expression, "list{", ", ", "}", 0, parts)
            }
            Of::Dict(part) => {
                let parts = self.elements(ty, part, "\"k\": ", less);
                tree(Expression, "dict{", ", ", "}", 0, parts)
            }
            Of::Option(part) => match self.one_in(3) {
                true => leaf(Expression, "None"),
                false => {
                    let part = self.value(part, less);
                    tree(Expression, "Some(", "", ")", 1, vec![part])
                }
            },
            Of::Named(row, from, args) => match body_of(*row, *from) {
                Body::Same(ty) => self.value(&applied(&ty, args), depth),
                Body::Variant(constructors) => {
                    let mut at = self.pick(constructors.len());
                    if depth == 0 {
                        // One without arguments ends it.
                        let ends = constructors.iter().position(|row| row.1.is_empty());
                        at = ends.unwrap_or(at);
                    }
                    let (name, types) = constructors[at].clone();
                    let name = self.member(&name, *from);
                    let mut parts: Vec<Tree> = types
                        .iter()
                        .map(|ty| self.value(&applied(ty, args), less))
                        .collect();
                    if self.fault() {
                        parts.push(leaf(Expression, "1"));
                    }
                    constructed(Expression, name, parts, self.one_in(6))
                }
                Body::Record(labels) => self.record(ty, *from, &labels, args, less),
            },
        }
    }

    /// The parts of a literal of type `whole`: elements of type `ty` after `key`, and
    /// some a spread of another. (R5b-6)
    fn elements(&mut self, whole: &Of, ty: &Of, key: &str, depth: u32) -> Vec<Tree> {
        let mut parts = Vec::new();
        for _ in 0..self.pick(3) {
            if depth > 0 && self.one_in(4) {
                let spread = self.value(whole, depth);
                parts.push(tree(Part, "...", "", "", 1, vec![spread]));
                continue;
            }
            let part = self.value(ty, depth);
            parts.push(match key {
                "" => part,
                key => tree(Part, key, "", "", 1, vec![part]),
            });
        }
        parts
    }

    /// `{l: e, ..}` in any order, or `{...e, l: e, ..}`.
    fn record(&mut self, ty: &Of, from: From, labels: &[Label], args: &[Of], depth: u32) -> Tree {
        let spread = depth > 0 && self.one_in(4);
        let mut fields = Vec::new();
        for label in labels {
            let left_out = match (spread, label.optional) {
                (true, _) | (_, true) => self.one_in(2),
                _ => self.fault(),
            };
            if left_out {
                continue;
            }
            let mut ty = applied(&label.ty, args);
            let mut name = self.member(&label.name, from);
            let mut mark = "";
            if label.optional && self.one_in(3) || self.fault() {
                ty = Of::Option(Box::new(ty));
                mark = "?";
            }
            if self.faults != 0 && self.one_in(60) {
                name = ["x", "y", "n", "nowhere"][self.pick(4)].to_string();
            }
            let value = self.value(&ty, depth);
            fields.push(tree(
                Part,
                format!("{name}: {mark}"),
                "",
                "",
                1,
                vec![value],
            ));
            if self.fault() {
                let again = fields[fields.len() - 1].clone();
                fields.push(again);
            }
        }
        for at in (1..fields.len()).rev() {
            let other = self.pick(at + 1);
            fields.swap(at, other);
        }
        if !spread || fields.is_empty() {
            return tree(Expression, "{", ", ", "}", 0, fields);
        }
        let source = self.value(ty, depth);
        let source = tree(Part, "...", "", "", 1, vec![source]);
        fields.insert(0, source);
        tree(Expression, "{", ", ", "}", 1, fields)
    }

    /// `switch e { | p => e .. }`.
    fn switch(&mut self, ty: &Of, depth: u32) -> Tree {
        let matched = self.any_type(2);
        let value = self.value(&matched, depth);
        let mut cases = Vec::new();
        for _ in 0..1 + self.pick(3) {
            cases.push(self.case(&matched, ty, depth, false));
        }
        if !self.one_in(4) {
            cases.push(self.case(&matched, ty, depth, true));
        }
        if self.one_in(6) {
            let case = self.case(&Of::Exception, ty, depth, false);
            let Tree { parts, least, .. } = case;
            let at = self.pick(cases.len() + 1);
            cases.insert(
                at,
                tree(Part, "| exception (", "", "", least, closed(parts)),
            );
        }
        let cases = tree(Part, "", " ", "}", 1, cases);
        tree(Expression, "switch ", " { ", "", 2, vec![value, cases])
    }

    /// `| p if g => e`; with `last` a pattern that matches anything.
    fn case(&mut self, matched: &Of, ty: &Of, depth: u32, last: bool) -> Tree {
        let mut bound = Vec::new();
        let pattern = if last {
            match self.one_in(2) {
                true => leaf(Pattern, "_"),
                false => self.variable(matched, &mut bound),
            }
        } else {
            self.pattern(matched, 3, &mut bound)
        };
        let mark = self.known.len();
        self.known.extend(bound);
        let mut parts = vec![pattern];
        if !last && self.one_in(6) {
            let guard = self.value(&Of::Bool, depth.min(1));
            parts.push(tree(Part, " if ", "", "", 1, vec![guard]));
        }
        let body = self.value(ty, depth);
        self.known.truncate(mark);
        parts.push(tree(Part, " => ", "", "", 1, vec![body]));
        // A case without its body is none: the least is what it has.
        let least = parts.len();
        tree(Part, "| ", "", "", least, parts)
    }

    // ----- Patterns -----

    fn variable(&mut self, ty: &Of, bound: &mut Vec<(String, Of)>) -> Tree {
        let name = loop {
            let name = self.name();
            if !bound.iter().any(|(known, _)| *known == name) || self.fault() {
                break name;
            }
        };
        bound.push((name.clone(), ty.clone()));
        leaf(Pattern, name)
    }

    fn pattern(&mut self, ty: &Of, depth: u32, bound: &mut Vec<(String, Of)>) -> Tree {
        if self.fault() {
            let other = self.any_type(1);
            return self.pattern_of(&other, 1, bound);
        }
        match self.rng.below(if depth == 0 { 4 } else { 20 }) {
            0 => leaf(Pattern, "_"),
            1..=3 => self.variable(ty, bound),
            4 | 5 => {
                let below = self.pattern(ty, depth - 1, bound);
                let name = self.name();
                if bound.iter().any(|(known, _)| *known == name) && !self.fault() {
                    return below;
                }
                bound.push((name.clone(), ty.clone()));
                let name = leaf(Part, format!(" as {name})"));
                tree(Pattern, "(", "", "", 2, vec![below, name])
            }
            6..=8 => self.or_pattern(ty, depth, bound),
            _ => self.pattern_of(ty, depth, bound),
        }
    }

    /// `(p | q)`. The right part binds the names of the left one: its shape is
    /// that of the left with other literals, or none binds anything.
    fn or_pattern(&mut self, ty: &Of, depth: u32, bound: &mut Vec<(String, Of)>) -> Tree {
        let mark = bound.len();
        let left = self.pattern(ty, depth - 1, bound);
        let names = bound.len() - mark;
        let right = if self.fault() {
            let mut other = Vec::new();
            self.pattern(ty, depth - 1, &mut other)
        } else if names == 0 {
            // Without a name, by looking for one.
            let mut other = Vec::new();
            let found = (0..8).find_map(|_| {
                other.clear();
                let right = self.pattern(ty, depth - 1, &mut other);
                other.is_empty().then_some(right)
            });
            found.unwrap_or_else(|| leaf(Pattern, "_"))
        } else {
            left.clone()
        };
        tree(Pattern, "(", " | ", ")", 2, vec![left, right])
    }

    fn pattern_of(&mut self, ty: &Of, depth: u32, bound: &mut Vec<(String, Of)>) -> Tree {
        let less = depth.saturating_sub(1);
        match ty {
            Of::Int | Of::Var(_) => leaf(
                Pattern,
                ["0", "1", "-1", "2", "'a'..'c'", "7"][self.pick(6)],
            ),
            Of::Text => leaf(Pattern, ["\"\"", "\"a\"", "\"b\""][self.pick(3)]),
            Of::Float => leaf(Pattern, ["1.5", "2."][self.pick(2)]),
            Of::Bool => leaf(Pattern, ["true", "false"][self.pick(2)]),
            Of::Identity | Of::Promise(_) => self.variable(ty, bound),
            Of::Exception => {
                let (name, from, types) = self.exception(depth == 0);
                let name = self.member(name, from);
                if self.one_in(8) {
                    let any = vec![leaf(Pattern, "_")];
                    return constructed(Pattern, name, any, false);
                }
                let mut parts = Vec::new();
                for ty in &types {
                    parts.push(self.pattern(ty, less, bound));
                }
                if self.fault() {
                    parts.push(leaf(Pattern, "_"));
                }
                constructed(Pattern, name, parts, self.one_in(6))
            }
            Of::Tuple(parts) => {
                let mut patterns = Vec::new();
                for part in parts {
                    patterns.push(self.pattern(part, less, bound));
                }
                if self.fault() {
                    patterns.push(leaf(Pattern, "_"));
                }
                tree(Pattern, "(", ", ", ")", 2, patterns)
            }
            Of::Array(part) | Of::List(part) => {
                let mut patterns = Vec::new();
                for _ in 0..self.pick(3) {
                    patterns.push(self.pattern(part, less, bound));
                }
                let open = match ty {
                    Of::List(_) => "list{",
                    _ => "[",
                };
                let close = if open == "[" { "]" } else { "}" };
                tree(Pattern, open, ", ", close, 0, patterns)
            }
            Of::Dict(part) => {
                let mut entries = Vec::new();
                for key in ["a", "b"] {
                    if self.one_in(3) {
                        continue;
                    }
                    let key = if self.fault() { "a" } else { key };
                    let (mark, ty) = match self.one_in(3) {
                        true => ("?", Of::Option(part.clone())),
                        false => ("", (**part).clone()),
                    };
                    let pattern = self.pattern(&ty, less, bound);
                    let open = format!("\"{key}\": {mark}");
                    entries.push(tree(Part, open, "", "", 1, vec![pattern]));
                }
                tree(Pattern, "dict{", ", ", "}", 0, entries)
            }
            Of::Option(part) => match self.one_in(3) {
                true => leaf(Pattern, "None"),
                false => {
                    let part = self.pattern(part, less, bound);
                    tree(Pattern, "Some(", "", ")", 1, vec![part])
                }
            },
            Of::Named(row, from, args) => match body_of(*row, *from) {
                Body::Same(ty) => self.pattern(&applied(&ty, args), depth, bound),
                Body::Variant(constructors) => {
                    let (name, types) = constructors[self.pick(constructors.len())].clone();
                    let name = self.member(&name, *from);
                    if self.one_in(8) {
                        let any = vec![leaf(Pattern, "_")];
                        return constructed(Pattern, name, any, false);
                    }
                    let mut parts = Vec::new();
                    for ty in &types {
                        parts.push(self.pattern(&applied(ty, args), less, bound));
                    }
                    if self.fault() {
                        parts.push(leaf(Pattern, "_"));
                    }
                    constructed(Pattern, name, parts, self.one_in(6))
                }
                Body::Record(labels) => {
                    let mut fields = Vec::new();
                    for label in &labels {
                        if self.one_in(3)
                            && !(fields.is_empty() && label.name == labels[labels.len() - 1].name)
                        {
                            continue;
                        }
                        let mut ty = applied(&label.ty, args);
                        let name = self.member(&label.name, *from);
                        let mut mark = "";
                        if label.optional && self.one_in(2) || self.fault() {
                            ty = Of::Option(Box::new(ty));
                            mark = "?";
                        }
                        let pattern = self.pattern(&ty, less, bound);
                        let open = format!("{name}: {mark}");
                        fields.push(tree(Part, open, "", "", 1, vec![pattern]));
                        if self.faults != 0 && self.one_in(40) {
                            let any = leaf(Pattern, "_");
                            let open = format!("{}: ", label.name);
                            fields.push(tree(Part, open, "", "", 1, vec![any]));
                        }
                    }
                    if self.one_in(3) {
                        fields.push(leaf(Part, "_"));
                        return tree(Pattern, "{", ", ", "}", 2, fields);
                    }
                    tree(Pattern, "{", ", ", "}", 1, fields)
                }
            },
        }
    }

    // ----- Items -----

    /// Declare a type whose needs are declared, if it can be.
    fn declare(&mut self) -> Option<Tree> {
        let row = self.pick(DECLARED.len());
        // A private or re-exported type of the unit declines
        // (`Declined::PrivateType`, `Reexport`): those are the library's here.
        if DECLARED[row].body.starts_with("private ") || DECLARED[row].body.contains(" = ") {
            return None;
        }
        let ready = DECLARED[row]
            .needs
            .iter()
            .all(|need| self.own.contains(need));
        if self.own.contains(&row) || !ready {
            return None;
        }
        self.own.push(row);
        Some(leaf(Part, declaration(row)))
    }

    /// `exception E(..)` or `exception F = E`, seldom one the unit has.
    fn declare_exception(&mut self) -> Option<Tree> {
        let row = self.pick(EXCEPTIONS.len());
        let (name, arguments, need) = EXCEPTIONS[row];
        let known = self.own_exceptions.contains(&row) && !self.fault();
        if known || need.is_some_and(|need| !self.own.contains(&need)) {
            return None;
        }
        let arguments = match arguments.strip_prefix(" = ") {
            Some("Stop") if !self.own_exceptions.contains(&1) => {
                format!(" = {}Stop", From::Library.prefix())
            }
            // A constructor that is no exception, or one of any name.
            Some(_) if self.fault() => [" = Some", " = B", " = Nope"][self.pick(3)].to_string(),
            _ => arguments.to_string(),
        };
        self.own_exceptions.push(row);
        Some(leaf(Part, format!("exception {name}{arguments}")))
    }

    /// `v.l = e`, bound to `_`.
    fn assignment(&mut self) -> Option<Tree> {
        let ty = self.named(1);
        let Of::Named(row, from, args) = &ty else {
            return None;
        };
        let Body::Record(labels) = body_of(*row, *from) else {
            return None;
        };
        let known = self.known.iter().find(|(_, known)| *known == ty)?;
        let name = known.0.clone();
        let label = labels.iter().find(|label| label.mutable);
        let label = match label {
            Some(label) if !self.fault() => label,
            _ => &labels[0],
        };
        let member = self.member(&label.name, *from);
        let value = self.value(&applied(&label.ty, args), 2);
        let open = format!("let _ = () => {name}.{member} = ");
        Some(tree(Part, open, "", "", 1, vec![value]))
    }

    fn item(&mut self) -> Tree {
        if self.one_in(8)
            && let Some(item) = self.assignment()
        {
            return item;
        }
        let ty = self.any_type(3);
        if self.one_in(3) {
            // A function whose parameter says nothing: what is done with it does.
            let bound = self.any_type(2);
            let name = self.name();
            let mark = self.known.len();
            self.known.push((name.clone(), bound.clone()));
            let mut cases = Vec::new();
            for _ in 0..1 + self.pick(3) {
                cases.push(self.case(&bound, &ty, 2, false));
            }
            cases.push(self.case(&bound, &ty, 1, true));
            self.known.truncate(mark);
            let function = format!("let f{} = {name} => switch {name} {{ ", self.names);
            return tree(Part, function, " ", " }", 1, cases);
        }
        let value = self.value(&ty, 3);
        if self.one_in(8) {
            let mut bound = Vec::new();
            let pattern = self.pattern(&ty, 2, &mut bound);
            self.known.extend(bound);
            return tree(Part, "let ", " = ", "", 2, vec![pattern, value]);
        }
        let name = self.name();
        self.known.push((name.clone(), ty));
        tree(Part, format!("let {name} = "), "", "", 1, vec![value])
    }
}

/// The parts of a case with a parenthesis after its pattern.
fn closed(mut parts: Vec<Tree>) -> Vec<Tree> {
    let pattern = parts.remove(0);
    parts.insert(0, tree(Part, "", "", ")", 1, vec![pattern]));
    parts
}

/// `C`, `C(p, ..)`, and with `doubled` `C((p, ..))`.
fn constructed(sort: Sort, name: String, parts: Vec<Tree>, doubled: bool) -> Tree {
    match parts.len() {
        0 => leaf(sort, name),
        2.. if doubled => {
            let inner = tree(sort, "(", ", ", ")", 2, parts);
            tree(sort, format!("{name}("), ", ", ")", 1, vec![inner])
        }
        _ => tree(sort, format!("{name}("), ", ", ")", 1, parts),
    }
}

/// The unit of a seed. Three in five have faults, one in 25 choices to one
/// in 400; one in three is compiled with the library opened.
pub(crate) fn generate(seed: u64) -> Case {
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let faults = [0, 0, 400, 60, 25][rng.below(5) as usize];
    let opened = rng.below(3) == 0;
    let mut maker = Maker {
        rng,
        known: Vec::new(),
        own: Vec::new(),
        own_exceptions: Vec::new(),
        opened,
        awaits: false,
        faults,
        names: 0,
    };
    let mut items = Vec::new();
    for _ in 0..maker.pick(24) {
        items.extend(maker.declare());
        if maker.one_in(4) {
            items.extend(maker.declare_exception());
        }
    }
    for _ in 0..1 + maker.pick(6) {
        if maker.one_in(8) {
            items.extend(maker.declare());
        }
        if maker.one_in(8) {
            items.extend(maker.declare_exception());
        }
        items.push(maker.item());
    }
    Case {
        items: tree(Part, "", "\n", "\n", 0, items),
        opened,
    }
}

/// The smallest unit, a step after another, that still `differs`. The tree can
/// be a program that does not parse: `differs` answers `false` for one.
pub(crate) fn shrink(case: &Case, differs: &dyn Fn(&Case) -> bool) -> Case {
    let mut case = case.clone();
    'again: loop {
        for items in case.items.smaller() {
            let smaller = Case { items, ..case };
            if smaller.items.text().len() < case.items.text().len() && differs(&smaller) {
                case = smaller;
                continue 'again;
            }
        }
        return case;
    }
}

/// Which error of a unit: what `Case.res` line and columns it is at, and
/// one word for its kind. From the text of a report, OCaml's or today's
/// checker's, which are the same.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Report {
    pub kind: &'static str,
    pub place: String,
}

/// Words of a report (`report_error`, compiler/ml/typecore.ml and
/// typetexp.ml), and the one that stands for them. The first that fits.
pub(crate) const KINDS: [(&str, &str); 33] = [
    // The walk writes no error for a declaration (`Stop::Error` of
    // walk/typetexp.rs): only that one is refused is compared.
    ("This type constructor,", "declaration"),
    ("must occur on both sides", "or-pattern"),
    ("of this or-pattern has type", "or-clash"),
    ("is bound several times", "bound twice"),
    ("is defined several times", "label twice"),
    ("is matched several times in this dict", "key twice"),
    ("This variant constructor", "arity"),
    ("does not belong to type", "name"),
    ("but is mixed here with fields", "clash"),
    ("belongs to", "name"),
    ("Multiple definition of the extension", "repeated"),
    ("but was expected to be of type", "rebind"),
    ("can't be found", "unbound"),
    ("trying to access the record field", "unbound"),
    ("refers to a record field", "unbound"),
    ("is not optional in type", "optional"),
    ("is polymorphic.", "polymorphic"),
    ("is not mutable", "mutable"),
    ("required record fields are missing", "missing"),
    ("Empty record literal", "empty"),
    ("less general", "general"),
    ("Cannot create values of the private type", "private"),
    ("intervals are supported", "interval"),
    ("contains type variables", "weak"),
    ("a dict", "dict"),
    ("nteger literal", "literal"),
    ("Unknown modifier", "literal"),
    ("expected to have", "clash"),
    ("is expected to return", "clash"),
    ("must always be of type", "clash"),
    ("function argument is expecting", "clash"),
    ("But the record field is of type", "clash"),
    ("pattern was expected", "clash"),
];

/// The place of a report: the text after `Case.res:` or another file's name.
/// The kind is for the summary; the tests compare the new checker's
/// `ErrorKind` with the word through [`KINDS`].
pub(crate) fn report(text: &str) -> Report {
    // Colours and line breaks fall between any two words.
    let mut plain = String::new();
    let mut parts = text.split('\u{1b}');
    plain += parts.next().unwrap_or("");
    for part in parts {
        plain += part.split_once('m').map_or("", |(_, rest)| rest);
    }
    let words: Vec<&str> = plain.split_whitespace().collect();
    let words = words.join(" ");
    let place = text.lines().find_map(|line| {
        let at = line.find(".res:")? + 5;
        let end = line[at..].find(|c: char| !matches!(c, '0'..='9' | ':' | '-'));
        Some(
            line[at..]
                .get(..end.unwrap_or(line.len() - at))?
                .to_string(),
        )
    });
    let kind = KINDS.iter().find(|(known, _)| words.contains(known));
    Report {
        kind: kind.map_or("other", |(_, kind)| kind),
        place: place.unwrap_or_default(),
    }
}
