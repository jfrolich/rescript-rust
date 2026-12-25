//! The generated units of R6b (CHECKER_REWRITE.md, "R6b as designed", decisions 144
//! to 148): matches, parameters and `let`s over polymorphic variants, whose types
//! are closed at their end and narrowed later. One unit in three has a fault on
//! purpose. `r6b_tests` compares today's checker and the new one, and leaves the
//! units for a run of OCaml.
//!
//! A tag has one payload in a unit, so a unit without a fault is well typed.

use super::decl_oracle::Rng;
use super::member_oracle::{Case, Sort, Tree, leaf, tree};

/// The type of a payload.
#[derive(Clone, Debug, PartialEq)]
enum Of {
    Int,
    Text,
    Pair(Box<Of>, Box<Of>),
    Option(Box<Of>),
    Array(Box<Of>),
    /// These tags.
    Row(Vec<usize>),
}

/// What is wrong in a unit, once.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Fault {
    /// A pattern of another type than its tag's payload.
    Payload,
    /// An argument for a constant tag, or none for another.
    Argument,
    /// The value matched is given to a type without one of the tags.
    Narrowed,
    /// A tag the type matched has not.
    Unknown,
    /// Two types of one tag that are not one.
    Conjunction,
}

const FAULTS: [Fault; 5] = [
    Fault::Payload,
    Fault::Argument,
    Fault::Narrowed,
    Fault::Unknown,
    Fault::Conjunction,
];

const TAGS: [&str; 7] = ["a", "b", "c", "d", "e", "7", "long name"];

struct Maker {
    rng: Rng,
    /// By tag.
    payloads: Vec<Option<Of>>,
    /// The rows declared: their tags. `type t0 = [..]`, `type r0 = {s0: t0}`.
    rows: Vec<Vec<usize>>,
    fault: Option<Fault>,
    names: usize,
}

fn tag_name(tag: usize) -> String {
    match TAGS[tag] {
        name if name.contains(' ') => format!("#\"{name}\""),
        name => format!("#{name}"),
    }
}

impl Maker {
    fn pick(&mut self, n: usize) -> usize {
        self.rng.below(n as u64) as usize
    }

    fn one_in(&mut self, n: usize) -> bool {
        self.pick(n) == 0
    }

    fn name(&mut self, of: &str) -> String {
        self.names += 1;
        format!("{of}{}", self.names)
    }

    /// Whether `fault` is made here: the place is drawn, and it is made once.
    fn wrong(&mut self, fault: Fault) -> bool {
        let here = self.fault == Some(fault) && self.one_in(3);
        if here {
            self.fault = None;
        }
        here
    }

    /// One to `most` tags, each once.
    fn some_tags(&mut self, most: usize) -> Vec<usize> {
        let count = 1 + self.pick(most);
        let mut tags = Vec::new();
        for _ in 0..count {
            let tag = self.pick(TAGS.len());
            if !tags.contains(&tag) {
                tags.push(tag);
            }
        }
        tags
    }

    /// A payload may name tags after its own only: no type holds itself.
    fn payload(&mut self, tag: usize, depth: usize) -> Of {
        match self.pick(if depth == 0 { 2 } else { 7 }) {
            0 => Of::Int,
            1 => Of::Text,
            2 => {
                let first = self.payload(tag, depth - 1);
                Of::Pair(Box::new(first), Box::new(self.payload(tag, depth - 1)))
            }
            3 => Of::Option(Box::new(self.payload(tag, depth - 1))),
            4 => Of::Array(Box::new(self.payload(tag, depth - 1))),
            _ => {
                let tags = self.some_tags(3);
                let later: Vec<usize> = tags.into_iter().filter(|&each| each > tag).collect();
                match later.is_empty() {
                    true => Of::Int,
                    false => Of::Row(later),
                }
            }
        }
    }

    /// The text of a type, its rows closed.
    fn type_of(&self, ty: &Of) -> String {
        match ty {
            Of::Int => "int".into(),
            Of::Text => "string".into(),
            Of::Pair(left, right) => format!("({}, {})", self.type_of(left), self.type_of(right)),
            Of::Option(of) => format!("option<{}>", self.type_of(of)),
            Of::Array(of) => format!("array<{}>", self.type_of(of)),
            Of::Row(tags) => format!("[{}]", self.tags_of(tags)),
        }
    }

    fn tags_of(&self, tags: &[usize]) -> String {
        let one = |&tag: &usize| match &self.payloads[tag] {
            None => tag_name(tag),
            Some(ty) => format!("{}({})", tag_name(tag), self.type_of(ty)),
        };
        tags.iter().map(one).collect::<Vec<_>>().join(" | ")
    }

    /// A pattern of the type `ty`. With `bound` it may have variables, whose names
    /// are pushed.
    fn pattern(&mut self, ty: &Of, bound: &mut Option<&mut Vec<String>>) -> Tree {
        use Sort::Pattern;
        if self.wrong(Fault::Payload) {
            return leaf(Pattern, if *ty == Of::Text { "0" } else { "\"no\"" });
        }
        if self.one_in(6) {
            if let Some(bound) = bound {
                let name = self.name("v");
                bound.push(name.clone());
                return leaf(Pattern, name);
            }
            return leaf(Pattern, "_");
        }
        if let Some(names) = bound
            && self.one_in(12)
        {
            let name = self.name("v");
            let below = self.pattern(ty, &mut None);
            names.push(name.clone());
            return tree(Pattern, "(", "", format!(" as {name})"), 1, vec![below]);
        }
        match ty {
            Of::Int => leaf(Pattern, ["0", "1", "2"][self.pick(3)]),
            Of::Text => leaf(Pattern, ["\"\"", "\"x\""][self.pick(2)]),
            Of::Pair(left, right) => {
                let left = self.pattern(left, bound);
                let right = self.pattern(right, bound);
                tree(Pattern, "(", ", ", ")", 2, vec![left, right])
            }
            Of::Option(_) if self.one_in(3) => leaf(Pattern, "None"),
            Of::Option(of) => {
                let below = self.pattern(of, bound);
                tree(Pattern, "Some(", "", ")", 1, vec![below])
            }
            Of::Array(of) => {
                let parts = (0..self.pick(3)).map(|_| self.pattern(of, bound)).collect();
                tree(Pattern, "[", ", ", "]", 0, parts)
            }
            Of::Row(tags) => {
                let tag = tags[self.pick(tags.len())];
                if self.one_in(8) {
                    // Without variables: both sides need the same.
                    let left = self.tag(tag, &mut None);
                    let other = tags[self.pick(tags.len())];
                    let right = self.tag(other, &mut None);
                    return tree(Pattern, "(", " | ", ")", 2, vec![left, right]);
                }
                self.tag(tag, bound)
            }
        }
    }

    fn tag(&mut self, tag: usize, bound: &mut Option<&mut Vec<String>>) -> Tree {
        use Sort::Pattern;
        let name = tag_name(tag);
        let wrong = self.wrong(Fault::Argument);
        match self.payloads[tag].clone() {
            None if wrong => leaf(Pattern, format!("{name}(_)")),
            Some(_) if wrong => leaf(Pattern, name),
            None => leaf(Pattern, name),
            Some(Of::Pair(left, right)) if self.one_in(2) => {
                let left = self.pattern(&left, bound);
                let right = self.pattern(&right, bound);
                tree(Pattern, format!("{name}("), ", ", ")", 2, vec![left, right])
            }
            Some(ty) => {
                let below = self.pattern(&ty, bound);
                tree(Pattern, format!("{name}("), "", ")", 1, vec![below])
            }
        }
    }

    /// `| p => n` for the type `ty`; a row declared that is a part of it can
    /// stand as `#...t`.
    fn case(&mut self, ty: &Of, last: bool) -> Tree {
        let mut bound = Vec::new();
        let pattern = if last && self.one_in(2) {
            leaf(Sort::Pattern, "_")
        } else if let Of::Row(tags) = ty
            && let within = (0..self.rows.len())
                .filter(|&row| self.rows[row].iter().all(|tag| tags.contains(tag)))
                .collect::<Vec<_>>()
            && !within.is_empty()
            && self.one_in(6)
        {
            leaf(Sort::Pattern, format!("#...t{}", within[self.pick(within.len())]))
        } else {
            self.pattern(ty, &mut Some(&mut bound))
        };
        let guard = if self.one_in(8) { " if g()" } else { "" };
        let used = match bound.is_empty() {
            true => "[]".to_string(),
            false => format!("[u({})]", bound[self.pick(bound.len())]),
        };
        let close = format!("{guard} => {used} ");
        tree(Sort::Part, "| ", "", close, 1, vec![pattern])
    }

    fn switch(&mut self, matched: &str, ty: &Of) -> Tree {
        let count = 1 + self.pick(5);
        let cases = (0..count).map(|at| self.case(ty, at + 1 == count)).collect();
        let open = format!("switch {matched} {{ ");
        tree(Sort::Expression, open, "", "}", 1, cases)
    }

    /// The tags of a declared row, and with `fault` all the others too.
    fn declared(&mut self, row: usize, fault: Fault) -> Of {
        let mut tags = self.rows[row].clone();
        if self.wrong(fault) {
            tags.extend((0..TAGS.len()).filter(|tag| !self.rows[row].contains(tag)));
        }
        Of::Row(tags)
    }

    fn row(&mut self, most: usize) -> Of {
        Of::Row(self.some_tags(most))
    }

    /// A value of the type `ty`.
    fn value(&mut self, ty: &Of) -> String {
        match ty {
            Of::Int => "1".into(),
            Of::Text => "\"\"".into(),
            Of::Pair(left, right) => format!("({}, {})", self.value(left), self.value(right)),
            Of::Option(_) if self.one_in(2) => "None".into(),
            Of::Option(of) => format!("Some({})", self.value(of)),
            Of::Array(of) => format!("[{}]", self.value(of)),
            Of::Row(tags) => {
                let tag = tags[self.pick(tags.len())];
                match self.payloads[tag].clone() {
                    None => tag_name(tag),
                    Some(ty) => format!("{}({})", tag_name(tag), self.value(&ty)),
                }
            }
        }
    }

    /// A function that gives its own parameter back, alone or inside another
    /// type, and uses of it at two or three types: a match of the result, then the
    /// parameter given to a type of its own. An instance ties the two only when
    /// it copies the variants of one row variable once (compiler/ml/
    /// ctype.ml:806-812).
    fn given_back(&mut self, name: &str) -> Tree {
        let own = self.name("own");
        let row = self.pick(self.rows.len());
        let declared = self.rows[row].clone();
        // The row of the parameter: some of the tags declared, or all and more.
        let least = declared[self.pick(declared.len())];
        let mut most = declared.clone();
        for tag in self.some_tags(2) {
            if !most.contains(&tag) {
                most.push(tag);
            }
        }
        if most.len() > 1 && self.wrong(Fault::Narrowed) {
            most.remove(0);
        }
        let (parameter, first) = match self.pick(4) {
            0 => (format!("(x: [> {}])", self.tags_of(&[least])), None),
            1 => {
                let ty = Of::Row(most.clone());
                ("x".to_string(), Some(self.switch("x", &ty)))
            }
            2 if most.contains(&least) => {
                (format!("(x: [< {} > {}])", self.tags_of(&most), tag_name(least)), None)
            }
            _ => (format!("(x: [< {}])", self.tags_of(&most)), None),
        };
        // What it gives, how a use calls it, and how the use reads the result.
        let (parameters, gives, call, read) = match self.pick(7) {
            0 | 1 => ("", "x", "", ""),
            2 => ("", "(x, x)", "", "(_, y)"),
            3 => ("", "(x, 1, x)", "", "(y, _, _)"),
            4 => ("", "{l: x, r: x}", "", "{r: y}"),
            5 => (", k", "{let _ = k(x); x}", ", u", ""),
            _ => (", k", "k(x)", ", v => v", ""),
        };
        let local = self.one_in(3);
        let mut parts = Vec::new();
        let before = first.into_iter().collect::<Vec<_>>();
        let (open, close) = match before.is_empty() {
            true => (format!("let {own} = ({parameter}{parameters}) => "), gives.to_string()),
            false => (
                format!("let {own} = ({parameter}{parameters}) => {{ let _ = "),
                format!("; {gives} }}"),
            ),
        };
        let end = if local { "; " } else { "\n" };
        parts.push(tree(Sort::Part, open, "", close + end, before.len(), before));
        if !local {
            parts.push(leaf(Sort::Part, format!("let {name} = (x0, x1, x2) => {{ ")));
        }
        let uses = 1 + self.pick(3);
        let mut given = Vec::new();
        for at in 0..uses {
            let matched = Of::Row(match self.one_in(3) {
                true => most.clone(),
                false => declared.clone(),
            });
            let argument = match self.one_in(5) {
                true => {
                    let value = self.value(&Of::Row(vec![least]));
                    parts.push(leaf(Sort::Part, format!("let x{at} = {value}; ")));
                    given.push(format!("x{at}"));
                    format!("x{at}")
                }
                false => {
                    given.push(format!("{{s{row}: x{at}}}"));
                    format!("x{at}")
                }
            };
            let bound = if read.is_empty() { "y" } else { read };
            let body = self.switch("y", &matched);
            let open = format!("let {bound} = {own}({argument}{call}); let _ = ");
            parts.push(tree(Sort::Part, open, "", "; ", 1, vec![body]));
        }
        let all = given.join(", ");
        parts.push(leaf(Sort::Part, format!("({all}, 1) }}")));
        let open = match local {
            true => format!("let {name} = (x0, x1, x2) => {{ "),
            false => String::new(),
        };
        tree(Sort::Part, open, "", "", parts.len(), parts)
    }

    fn item(&mut self) -> Tree {
        let name = self.name("f");
        match self.pick(12) {
            // A value of a declared type.
            0 => {
                let row = self.pick(self.rows.len());
                let ty = self.declared(row, Fault::Unknown);
                let body = self.switch(&format!("r.s{row}"), &ty);
                tree(Sort::Part, format!("let {name} = r => "), "", "", 1, vec![body])
            }
            // Matches of one value, which then has a declared type (148).
            1 | 2 => {
                let row = self.pick(self.rows.len());
                let ty = self.declared(row, Fault::Narrowed);
                let count = 1 + self.pick(2);
                let matches = (0..count).map(|at| {
                    let body = self.switch("x", &ty);
                    tree(Sort::Part, format!("let w{at} = "), "", "; ", 1, vec![body])
                });
                let matches = matches.collect();
                let close = format!("{{s{row}: x}} }}");
                tree(Sort::Part, format!("let {name} = x => {{ "), "", close, 0, matches)
            }
            // An upper bound, with two types of a tag (146).
            3 => {
                let tags = self.some_tags(4);
                let wrong = self.wrong(Fault::Conjunction);
                let twice = self.pick(tags.len());
                let bound = tags.iter().enumerate().map(|(at, &tag)| {
                    let Some(ty) = &self.payloads[tag] else {
                        return tag_name(tag);
                    };
                    let ty = self.type_of(ty);
                    match at == twice {
                        true if wrong => format!("{}({ty}) & (float)", tag_name(tag)),
                        true => format!("{}({ty}) & ({ty})", tag_name(tag)),
                        false => format!("{}({ty})", tag_name(tag)),
                    }
                });
                let bound = bound.collect::<Vec<_>>().join(" | ");
                let body = self.switch(&format!("(x :> [< {bound}])"), &Of::Row(tags));
                tree(Sort::Part, format!("let {name} = x => "), "", "", 1, vec![body])
            }
            // A parameter, and a `let`.
            4 => {
                let ty = self.row(3);
                let mut bound = Vec::new();
                let pattern = self.pattern(&ty, &mut Some(&mut bound));
                let close = format!(") => [{}]", uses(&bound));
                tree(Sort::Part, format!("let {name} = ("), "", close, 1, vec![pattern])
            }
            5 => {
                let ty = self.row(3);
                let mut bound = Vec::new();
                let pattern = self.pattern(&ty, &mut Some(&mut bound));
                let close = format!(" = x; [{}] }}", uses(&bound));
                tree(Sort::Part, format!("let {name} = x => {{ let "), "", close, 1, vec![pattern])
            }
            // Two rows side by side, matched together.
            6 => {
                let ty = Of::Pair(Box::new(self.row(4)), Box::new(self.row(4)));
                let body = self.switch("(x, y)", &ty);
                tree(Sort::Part, format!("let {name} = (x, y) => "), "", "", 1, vec![body])
            }
            8.. => self.given_back(&name),
            _ => {
                let ty = match self.one_in(3) {
                    true => Of::Option(Box::new(self.row(4))),
                    false => self.row(6),
                };
                let body = self.switch("x", &ty);
                tree(Sort::Part, format!("let {name} = x => "), "", "", 1, vec![body])
            }
        }
    }
}

/// The variables of a pattern, each used.
fn uses(bound: &[String]) -> String {
    let uses: Vec<String> = bound.iter().map(|name| format!("u({name})")).collect();
    uses.join(", ")
}

/// The unit of a seed.
pub(crate) fn generate(seed: u64) -> Case {
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    rng.below(2);
    let fault = (seed % 3 == 0).then(|| FAULTS[rng.below(FAULTS.len() as u64) as usize]);
    let mut maker = Maker {
        rng,
        payloads: Vec::new(),
        rows: Vec::new(),
        fault,
        names: 0,
    };
    for tag in 0..TAGS.len() {
        let payload = match maker.one_in(3) {
            true => None,
            false => Some(maker.payload(tag, 2)),
        };
        maker.payloads.push(payload);
    }
    // `g` is a condition, `u` uses a value of any type.
    let mut items = vec![leaf(Sort::Part, "type two<'a> = {l: 'a, r: 'a}\nlet g = () => true\nlet u = _ => 1")];
    for at in 0..1 + maker.pick(3) {
        let tags = maker.some_tags(4);
        items.push(leaf(
            Sort::Part,
            format!("type t{at} = [{}]\ntype r{at} = {{s{at}: t{at}}}", maker.tags_of(&tags)),
        ));
        maker.rows.push(tags);
    }
    // A fault finds its place, or the unit has none.
    for at in 0..12 {
        if at >= 3 && maker.fault.is_none() {
            break;
        }
        items.push(maker.item());
    }
    Case {
        items: tree(Sort::Part, "", "\n", "\n", 0, items),
        opened: false,
    }
}
