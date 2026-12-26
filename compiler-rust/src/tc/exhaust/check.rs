//! The checks of a match, on the pool of patterns: warnings 4, 8, 11, 12, 56
//! and 57 (CHECKER_REWRITE.md 10.22, "R5b-4 as designed"). Line numbers are
//! compiler/ml/parmatch.ml's.

use super::matrix::*;
use super::{Case, Partial};
use crate::ocaml_float::float_of_string;
use crate::parse_arena::LocIdx;
use crate::tc::Stop;
use crate::tc::pattern::*;
#[cfg(test)]
use crate::tc::steps;
use crate::types::typecore::{hash_number_as_i32, is_valid_hash_number, parse_bigint_literal};
use std::cmp::Ordering;

/// The warnings of this file, for [`Host::is_on`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum On {
    Fragile,
    Partial,
    UnusedMatch,
    UnusedPattern,
    AllGuarded,
    Unreachable,
    Ambiguous,
}

impl On {
    /// O(1): its number (compiler/ext/warnings.ml:66-132).
    pub fn number(self) -> u8 {
        match self {
            On::Fragile => 4,
            On::Partial | On::AllGuarded => 8,
            On::UnusedMatch => 11,
            On::UnusedPattern => 12,
            On::Unreachable => 56,
            On::Ambiguous => 57,
        }
    }
}

/// A warning, with the texts it is printed with.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Found {
    /// 4: the declaration of the type.
    Fragile(u32),
    /// 8: a value no case matches, and what is said of it.
    Partial(String),
    /// 11, 12: why, or nothing.
    UnusedMatch(String),
    UnusedPattern(String),
    /// 8 too.
    AllGuarded,
    /// 56.
    Unreachable,
    /// 57: the names.
    Ambiguous(Vec<String>),
}

/// `Variant_runtime.literal_tag`, in the order of OCaml's `compare`: a
/// constructor without an argument comes before every one that has one.
#[derive(Clone, Copy, Debug, PartialEq, PartialOrd)]
pub enum Literal<'a> {
    Null,
    Undefined,
    String(&'a str),
    Int(i64),
    Float(&'a str),
    Bigint(&'a str),
    Bool(bool),
}

/// What a constructor is at run time.
#[derive(Clone, Copy, Debug)]
pub enum Runtime<'a> {
    Constant(Literal<'a>),
    /// Its argument itself.
    Untagged,
    Tagged,
}

/// Who asks for the checks: the types, the texts and the warnings.
pub trait Host: Types {
    fn pats(&self) -> &Pats;
    fn pats_mut(&mut self) -> &mut Pats;
    /// Of a `StrIdx` in a constant or a key.
    fn text(&self, text: u32) -> &str;
    fn add_text(&mut self, text: &str) -> u32;
    fn is_ghost(&self, loc: u32) -> bool;
    /// The declaration of a member, followed through re-exports that are not
    /// private, and the position in it; of a constructor of an extensible type,
    /// its number. O(1).
    fn constructor(&mut self, member: u32) -> (u32, u32);
    fn member(&mut self, owner: u32, position: u32) -> u32;
    /// The position of a label and how many its type has. O(1).
    fn label(&self, member: u32) -> (u32, u32);
    /// The label of that position in the type of `member`.
    fn label_like(&mut self, member: u32, position: u32) -> u32;
    fn is_optional(&self, member: u32) -> bool;
    fn label_name(&self, member: u32) -> &str;
    fn constructor_at(&self, owner: u32, position: u32) -> &str;
    fn constructor_name(&self, member: u32) -> &str;
    /// Also of [`SOME_OTHER_TAG`].
    fn tag_name(&self, tag: u32) -> &str;
    fn binder_name(&self, binder: u32) -> &str;
    /// Whether the row of a tag, a pattern of the pool, says it is absent.
    fn is_absent(&self, pat: u32) -> bool;
    /// Whether the declaration is an untagged variant.
    fn is_untagged(&self, owner: u32) -> bool;
    /// O(log declarations).
    fn runtime(&self, owner: u32, position: u32) -> Runtime<'_>;
    /// Whether the argument of an untagged constructor is `bool`, expanded.
    fn holds_bool(&mut self, owner: u32, position: u32) -> bool;
    /// The declaration of `bool`: `false`, then `true`.
    fn bool_owner(&self) -> u32;
    /// `extendable_path` (2165).
    fn is_extendable(&self, owner: u32) -> bool;
    fn is_on(&self, warning: On) -> bool;
    fn warn(&mut self, loc: u32, found: Found);
    /// `partial_pred` (compiler/ml/typecore.ml:1925).
    fn possible(&mut self, pat: u32, explode: u32, mode: PossibleMode)
    -> Result<Option<u32>, Stop>;
    /// `Pattern_printer.print_pattern` of a counterexample.
    fn print(&mut self, pat: u32) -> String;
}

/// What a match's patterns are made into.
#[derive(Clone, Copy, PartialEq, Eq)]
enum How {
    Plain,
    /// With the `bool` payloads an untagged literal covers (2519).
    Overlaps,
    /// The same, but the last is a counterexample, taken as it is.
    OverlapsAndValue,
    /// Each `_` and variable has a node, and its variables.
    Variables,
}

/// A pattern to be made into a node: 12 bytes.
#[derive(Clone, Copy)]
struct Todo {
    pat: u32,
    /// The word of `Matrix::lists` that gets it.
    slot: u32,
    /// The aliases around it, linked through `Matrix::bound`.
    variables: u32,
}

/// A shadowed payload (2256), linked: 16 bytes.
#[derive(Clone, Copy, Debug)]
struct Shadowed {
    payload: u32,
    owner: u32,
    literal: u32,
    next: u32,
}
/// A list of [`Shadowed`], or of dead sides: its ends.
#[derive(Clone, Copy, Debug)]
struct List {
    first: u32,
    last: u32,
}
const EMPTY_LIST: List = List {
    first: NONE,
    last: NONE,
};

/// `payload_liveness` (2261).
#[derive(Clone, Copy, Debug)]
enum Live {
    Never(List),
    /// But for these sides of or-patterns.
    Matches(List),
}

/// What waits for the answer of the pattern below it.
#[derive(Clone, Copy)]
enum LiveFrame {
    /// The first side of an or-pattern was asked.
    First {
        or: u32,
        around: u32,
    },
    Second {
        or: u32,
        first: Live,
    },
    /// Parts, from the next one on, `step` words apart.
    Parts {
        at: u32,
        end: u32,
        step: u32,
        sofar: List,
    },
}

/// What is left of making a counterexample's rows.
#[derive(Clone, Copy)]
enum Export {
    Visit(u32),
    Leave(u32),
}

/// The checks, with what they reuse from match to match.
#[derive(Default)]
pub struct Exhaust {
    m: Matrix,
    todo: Vec<Todo>,
    /// The constants of the match: the word of its text or value, the node.
    ints: Vec<(i64, i64, u32)>,
    strings: Vec<(u32, u32)>,
    /// The value, the text and the node.
    floats: Vec<(Option<f64>, u32, u32)>,
    bigints: Vec<(u32, u32)>,
    /// The key and first word of every dict entry, in the order met.
    keys: Vec<(u32, u32)>,
    /// By key: its text.
    key_texts: Vec<u32>,
    /// By dict entry: the first with its key.
    firsts: Vec<u32>,
    /// The fields of a dict, sorted.
    fields: Vec<(u32, u32)>,
    order: Vec<u32>,
    /// The nodes of the cases, and of the rows a case is asked against.
    cases: Vec<u32>,
    rows: Vec<u32>,
    dead: Vec<bool>,
    /// Where warning 12 was given for a shadowed payload.
    reported: Vec<u32>,
    verdicts: Vec<Verdict>,
    owners: Vec<u32>,
    untagged: bool,
    /// Whether the match has a dict pattern: `dict{}` has no key.
    any_dict: bool,
    shadowed: Vec<Shadowed>,
    /// A side and why, linked: the pattern, the list, the next.
    sides: Vec<(u32, List, u32)>,
    /// Untagged payload constructors around a pattern: owner, position, the next out.
    around: Vec<(u32, u32, u32)>,
    live: Vec<LiveFrame>,
    export: Vec<Export>,
    made: Vec<u32>,
}

impl Pats {
    /// How many children a pattern has. O(1).
    pub(crate) fn count(&self, pat: Pat) -> u32 {
        if pat.len == LONG {
            self.lists[pat.first as usize - 1]
        } else {
            u32::from(pat.len)
        }
    }

    /// The words of its children: from, to, how many apart, and which of them
    /// is the pattern. O(1).
    pub(crate) fn parts(&self, pat: Pat) -> (u32, u32, u32) {
        let step = match pat.kind {
            PatKind::Any
            | PatKind::Var
            | PatKind::Alias
            | PatKind::Constant
            | PatKind::Interval => return (0, 0, 1),
            PatKind::Tuple
            | PatKind::Construct
            | PatKind::Variant
            | PatKind::Array
            | PatKind::Or => 1,
            PatKind::Record => 2,
            PatKind::Dict => 3,
        };
        if pat.len == 0 {
            return (0, 0, step);
        }
        let first = pat.first + step - 1;
        (first, first + step * self.count(pat), step)
    }
}

/// A bigint's digits without what the value does not have: `_`, `+` and zeros
/// in front. A text made when it had some. O(digits).
fn normal_bigint(host: &mut impl Host, text: u32) -> u32 {
    let written = host.text(text);
    let (positive, digits) = parse_bigint_literal(written);
    let same = written.strip_prefix('-').unwrap_or(written) == digits;
    if same && positive != written.starts_with('-') {
        return text;
    }
    let normal = if positive {
        digits
    } else {
        format!("-{digits}")
    };
    host.add_text(&normal)
}

/// O(digits). Zero below 0 is another value than 0 (`Bigint_utils.compare`,
/// compiler/ml/bigint_utils.ml:77).
fn compare_bigints(left: &str, right: &str) -> Ordering {
    fn split(text: &str) -> (bool, usize, &str) {
        match text.strip_prefix('-') {
            Some(digits) => (false, digits.len(), digits),
            None => (true, text.len(), text),
        }
    }
    split(left).cmp(&split(right))
}

/// `const_compare` (317) of two floats. OCaml stops at a literal like `0b1.5`,
/// which `float_of_string` does not read; here it is its own value, as in
/// `types::parmatch::const_compare`. O(characters) for such a one, else O(1).
fn compare_floats(
    host: &impl Host,
    left: (Option<f64>, u32),
    right: (Option<f64>, u32),
) -> Ordering {
    match (left.0, right.0) {
        (Some(left), Some(right)) => left
            .partial_cmp(&right)
            .expect("a float literal is not nan"),
        (None, None) => host.text(left.1).cmp(host.text(right.1)),
        (left, right) => left.is_some().cmp(&right.is_some()),
    }
}

/// `Variant_runtime.same_literal_value` (compiler/ml/variant_runtime.ml:102).
fn same_value(left: Literal<'_>, right: Literal<'_>) -> bool {
    let number = |literal| match literal {
        // An int is emitted as a number of 32 bits.
        Literal::Int(value) => Some(f64::from(value as i32)),
        Literal::Float(text) => float_of_string(text),
        _ => None,
    };
    match (left, right) {
        (Literal::Bigint(left), Literal::Bigint(right)) => {
            let value = |text| match parse_bigint_literal(text) {
                (_, digits) if digits == "0" => (true, digits),
                value => value,
            };
            value(left) == value(right)
        }
        _ => match (number(left), number(right)) {
            (Some(left), Some(right)) => left == right,
            (None, None) => left == right,
            _ => false,
        },
    }
}

fn literal_text(literal: Literal<'_>) -> String {
    match literal {
        Literal::String(text) => format!("\"{text}\""),
        Literal::Int(value) => value.to_string(),
        Literal::Float(text) => text.to_owned(),
        Literal::Bigint(text) => format!("{text}n"),
        Literal::Bool(value) => value.to_string(),
        Literal::Null => "null".to_owned(),
        Literal::Undefined => "undefined".to_owned(),
    }
}

impl Exhaust {
    // ----- The nodes of a match -----

    /// The nodes of the patterns of `cases`, and their constants and keys
    /// numbered. One step a pattern, and a sort of each kind of constant and
    /// of the keys.
    fn import(&mut self, host: &mut impl Host, cases: &[Case], how: How) {
        self.m.clear();
        self.untagged = false;
        self.any_dict = false;
        self.cases.clear();
        self.m.lists.resize(cases.len(), ANY);
        for (slot, case) in cases.iter().enumerate() {
            self.todo.push(Todo {
                pat: case.pat,
                slot: slot as u32,
                variables: NONE,
            });
            let how = match how {
                How::OverlapsAndValue if slot + 1 == cases.len() => How::Plain,
                How::OverlapsAndValue => How::Overlaps,
                How::Plain | How::Overlaps | How::Variables => how,
            };
            while let Some(todo) = self.todo.pop() {
                #[cfg(test)]
                steps::tick();
                self.import_one(host, todo, how);
            }
        }
        self.cases.extend_from_slice(&self.m.lists[..cases.len()]);
        self.number_constants(host);
        self.number_keys(host);
        self.m.find_empty();
        if how == How::Variables {
            self.m.variables.resize(self.m.nodes.len(), NONE);
        }
    }

    /// A pattern without its parts, which are left to do.
    fn import_one(
        &mut self,
        host: &mut impl Host,
        Todo {
            pat,
            slot,
            mut variables,
        }: Todo,
        how: How,
    ) {
        let pats = host.pats();
        let row = pats.rows[pat as usize];
        let count = pats.count(row);
        let own = how == How::Variables;
        if own && matches!(row.kind, PatKind::Var | PatKind::Alias) {
            self.m.bound.push((row.a, variables));
            variables = self.m.bound.len() as u32 - 1;
        }
        let mut node = Node {
            kind: Kind::Any,
            flags: 0,
            len: 0,
            place: 0,
            owner: NONE,
            first: 0,
            source: pat,
        };
        // Two words a field; one a part of any other.
        let mut words = 1;
        match row.kind {
            PatKind::Alias => {
                self.todo.push(Todo {
                    pat: row.first,
                    slot,
                    variables,
                });
                return;
            }
            // The wildcard of a counterexample for an unknown constructor.
            PatKind::Any if row.flags & EXTENSION != 0 => node.flags = OTHER_EXTENSION,
            PatKind::Any | PatKind::Var if !own => return,
            PatKind::Any | PatKind::Var => {}
            PatKind::Constant => match host.pats().constants[row.a as usize] {
                PatConstant::Int(_) | PatConstant::Char(_) => {
                    self.import_range(host.pats(), row.a, row.a, &mut node);
                }
                PatConstant::String(text) => {
                    node.kind = Kind::String;
                    self.strings.push((text, self.m.nodes.len() as u32));
                }
                PatConstant::Float(text) => {
                    node.kind = Kind::Float;
                    self.floats.push((
                        float_of_string(host.text(text)),
                        text,
                        self.m.nodes.len() as u32,
                    ));
                }
                PatConstant::Bigint(text) => {
                    let text = normal_bigint(host, text);
                    node.kind = Kind::BigInt;
                    self.bigints.push((text, self.m.nodes.len() as u32));
                }
            },
            PatKind::Interval => self.import_range(host.pats(), row.a, row.first, &mut node),
            PatKind::Tuple => (node.kind, node.place, node.len) = (Kind::Tuple, count, count),
            PatKind::Array => (node.kind, node.place, node.len) = (Kind::Array, count, count),
            PatKind::Construct => {
                node.kind = if row.flags & EXTENSION == 0 {
                    Kind::Construct
                } else {
                    Kind::Extension
                };
                (node.owner, node.place) = host.constructor(row.a);
                node.len = count;
                if node.kind == Kind::Construct && host.is_untagged(node.owner) {
                    self.untagged = true;
                    if how == How::Overlaps && count == 0 && self.import_overlap(host, node, slot) {
                        return;
                    }
                }
            }
            PatKind::Variant => {
                (node.kind, node.place, node.len) = (Kind::Variant, row.a, count);
                if host.is_absent(pat) {
                    node.flags = ABSENT;
                }
            }
            PatKind::Record => {
                (node.kind, node.len, words) = (Kind::Record, count, 2);
                if count > 0 {
                    node.place = host
                        .label(host.pats().lists[row.first as usize] & !FIELD_OPTIONAL)
                        .1;
                }
            }
            PatKind::Dict => {
                (node.kind, node.len, words) = (Kind::Record, count, 2);
                // Every key of the match is a label: the types agree.
                (node.flags, node.place) = (DICT, NONE);
                self.any_dict = true;
            }
            PatKind::Or => {
                (node.kind, node.len) = (Kind::Or, 2);
                let pats = host.pats();
                let sides = row.first as usize;
                let ghost = |side: u32| host.is_ghost(pats.locs[side as usize]);
                if ghost(pats.lists[sides]) && ghost(pats.lists[sides + 1]) {
                    node.flags = GENERATED;
                }
            }
        }
        let pats = host.pats();
        node.first = self.m.lists.len() as u32;
        self.m
            .lists
            .resize((node.first + words * node.len) as usize, ANY);
        for field in 0..if words == 2 { count } else { 0 } {
            #[cfg(test)]
            steps::tick();
            let at = node.first + 2 * field;
            if row.kind == PatKind::Dict {
                let entry = (row.first + 3 * field) as usize;
                self.keys.push((pats.lists[entry], at));
                self.m.lists[at as usize] = if pats.lists[entry + 1] == 0 {
                    0
                } else {
                    OPTIONAL
                };
            } else {
                let member = pats.lists[(row.first + 2 * field) as usize];
                let position = host.label(member & !FIELD_OPTIONAL).0;
                self.m.lists[at as usize] = position
                    | if member & FIELD_OPTIONAL == 0 {
                        0
                    } else {
                        OPTIONAL
                    };
            }
        }
        // The first part is done first.
        let (from, _, step) = pats.parts(row);
        for part in (0..node.len).rev() {
            #[cfg(test)]
            steps::tick();
            self.todo.push(Todo {
                pat: pats.lists[(from + step * part) as usize],
                slot: node.first + words * part + words - 1,
                variables: NONE,
            });
        }
        let node = self.m.node(node);
        self.m.lists[slot as usize] = node;
        if own {
            self.m.variables.resize(node as usize + 1, NONE);
            self.m.variables[node as usize] = variables;
        }
    }

    fn import_range(&mut self, pats: &Pats, lo: u32, hi: u32, node: &mut Node) {
        let value = |at: u32| match pats.constants[at as usize] {
            PatConstant::Int(value) => (i64::from(value), 0),
            PatConstant::Char(value) => (i64::from(value), CHAR),
            PatConstant::String(_) | PatConstant::Float(_) | PatConstant::Bigint(_) => {
                unreachable!("the bound of a range")
            }
        };
        let (lo, char) = value(lo);
        (node.kind, node.flags) = (Kind::Int, char);
        self.ints.push((lo, value(hi).0, self.m.nodes.len() as u32));
    }

    /// `with_bool_payload_overlaps` (2519): `node`, a constant constructor
    /// whose literal is a `bool`, or the payload of that value. One step a
    /// constructor of the type.
    fn import_overlap(&mut self, host: &mut impl Host, node: Node, slot: u32) -> bool {
        let Runtime::Constant(Literal::Bool(value)) = host.runtime(node.owner, node.place) else {
            return false;
        };
        let payload = (0..host.constructors(node.owner)).find(|&position| {
            #[cfg(test)]
            steps::tick();
            matches!(host.runtime(node.owner, position), Runtime::Untagged)
                && host.holds_bool(node.owner, position)
        });
        let Some(payload) = payload else { return false };
        let first = self.m.lists.len() as u32;
        let at = self.m.nodes.len() as u32;
        self.m.lists.extend([at + 1, at + 2, at + 3]);
        self.m.lists[slot as usize] = at;
        self.m.node(Node {
            kind: Kind::Or,
            len: 2,
            place: 0,
            owner: NONE,
            first,
            ..node
        });
        self.m.node(node);
        // The row is that of `node`, so a counterexample has these two made.
        let node = Node {
            flags: node.flags | CHANGED,
            ..node
        };
        self.m.node(Node {
            len: 1,
            place: payload,
            first: first + 2,
            ..node
        });
        self.m.node(Node {
            place: u32::from(value),
            owner: host.bool_owner(),
            ..node
        });
        true
    }

    /// Every constant gets the number of its value (`const_compare`, 317),
    /// every range the place of its bounds. Sorts of the constants.
    fn number_constants(&mut self, host: &impl Host) {
        let m = &mut self.m;
        let tick = || {
            #[cfg(test)]
            steps::tick();
        };
        self.ints.sort_unstable();
        for &(lo, hi, node) in &self.ints {
            tick();
            if m.ranges.last() != Some(&(lo, hi)) {
                m.ranges.push((lo, hi));
            }
            m.nodes[node as usize].place = m.ranges.len() as u32 - 1;
        }
        self.ints.clear();
        self.strings
            .sort_by(|left, right| host.text(left.0).cmp(host.text(right.0)));
        for at in 0..self.strings.len() {
            tick();
            let (text, node) = self.strings[at];
            let text = host.text(text);
            if at == 0 || host.text(self.strings[at - 1].0) != text {
                // The text holds a character a byte, and the parser has refused
                // what is not UTF-8.
                let length =
                    crate::string_literal::utf16_length(text).expect("valid string literal");
                m.measures.push(length as u32);
            }
            m.nodes[node as usize].place = m.measures.len() as u32 - 1;
        }
        self.strings.clear();
        self.floats
            .sort_by(|left, right| compare_floats(host, (left.0, left.1), (right.0, right.1)));
        let mut before = None;
        for &(value, text, node) in &self.floats {
            tick();
            if before
                .is_none_or(|before| compare_floats(host, before, (value, text)) != Ordering::Equal)
            {
                let whole = |value: &f64| {
                    *value >= 0.0 && *value < f64::from(u32::MAX) && value.fract() == 0.0
                };
                m.measures
                    .push(value.filter(whole).map_or(NONE, |value| value as u32));
                before = Some((value, text));
            }
            m.nodes[node as usize].place = m.measures.len() as u32 - 1;
        }
        self.floats.clear();
        self.bigints
            .sort_by(|left, right| compare_bigints(host.text(left.0), host.text(right.0)));
        for at in 0..self.bigints.len() {
            tick();
            let (text, node) = self.bigints[at];
            let text = host.text(text);
            if at == 0 || host.text(self.bigints[at - 1].0) != text {
                m.measures.push(text.len() as u32);
            }
            m.nodes[node as usize].place = m.measures.len() as u32 - 1;
        }
        self.bigints.clear();
    }

    /// `Dict_pattern.lowering` (compiler/ml/dict_pattern.ml:81): the keys of
    /// the match get positions in the order met, and the fields of a dict are
    /// sorted by them. Sorts of the keys.
    fn number_keys(&mut self, host: &impl Host) {
        self.key_texts.clear();
        if self.keys.is_empty() {
            return;
        }
        let keys = &self.keys;
        self.order.clear();
        self.order.extend(0..keys.len() as u32);
        let text = |entry: u32| host.text(keys[entry as usize].0);
        self.order
            .sort_unstable_by(|&left, &right| text(left).cmp(text(right)).then(left.cmp(&right)));
        // By entry: the first one with its key.
        self.firsts.clear();
        self.firsts.resize(keys.len(), 0);
        let firsts = &mut self.firsts;
        let mut first = self.order[0];
        for &entry in &self.order {
            #[cfg(test)]
            steps::tick();
            if text(first) != text(entry) {
                first = entry;
            }
            firsts[entry as usize] = first;
        }
        for (entry, &(key, at)) in keys.iter().enumerate() {
            #[cfg(test)]
            steps::tick();
            if firsts[entry] == entry as u32 {
                // From here on `order` has the position of a first entry.
                self.order[entry] = self.key_texts.len() as u32;
                self.key_texts.push(key);
            }
            self.m.lists[at as usize] |= self.order[firsts[entry] as usize];
        }
        self.keys.clear();
        let fields = &mut self.fields;
        for node in &self.m.nodes {
            if node.flags & DICT == 0 {
                continue;
            }
            let range = node.first as usize..(node.first + 2 * node.len) as usize;
            fields.clear();
            fields.extend(
                self.m.lists[range.clone()]
                    .chunks_exact(2)
                    .map(|field| (field[0], field[1])),
            );
            fields.sort_unstable_by_key(|field| field.0 & !OPTIONAL);
            for (to, field) in self.m.lists[range].chunks_exact_mut(2).zip(fields.iter()) {
                #[cfg(test)]
                steps::tick();
                to.copy_from_slice(&[field.0, field.1]);
            }
        }
    }

    // ----- The counterexample in the pool -----

    /// The row of a node the matrices made, its parts before it: a pattern of
    /// the source is its own row. One step a node made and one a part.
    fn export(&mut self, host: &mut impl Host, node: u32) -> u32 {
        self.export.push(Export::Visit(node));
        while let Some(export) = self.export.pop() {
            #[cfg(test)]
            steps::tick();
            let (Export::Visit(at) | Export::Leave(at)) = export;
            let node = self.m.nodes[at as usize];
            let parts = if node.flags & MADE != 0 {
                &self.m.made
            } else {
                &self.m.lists
            };
            let words = if node.kind == Kind::Record { 2 } else { 1 };
            if let Export::Visit(_) = export {
                if node.flags & (MADE | CHANGED | OTHER_EXTENSION) == 0
                    && at != ANY
                    && node.source != NONE
                {
                    self.made.push(node.source);
                    continue;
                }
                self.export.push(Export::Leave(at));
                for part in (0..node.len).rev() {
                    #[cfg(test)]
                    steps::tick();
                    self.export.push(Export::Visit(
                        parts[(node.first + words * part + words - 1) as usize],
                    ));
                }
                continue;
            }
            let from = self.made.len() - node.len as usize;
            let source = host.pats().rows.get(node.source as usize).copied();
            let ty = source.map_or(crate::tc::graph::Ty(NONE), |source| source.ty);
            let mut pat = Pat {
                kind: PatKind::Any,
                flags: 0,
                len: node.len.min(u32::from(LONG)) as u16,
                a: NONE,
                first: NONE,
                ty,
            };
            match node.kind {
                Kind::Any => {
                    pat.flags = if node.flags & OTHER_EXTENSION != 0 {
                        EXTENSION
                    } else {
                        0
                    }
                }
                Kind::Int => {
                    let (lo, hi) = self.m.ranges[node.place as usize];
                    let constant = |value: i64| {
                        let value = value as i32;
                        if node.flags & CHAR != 0 {
                            PatConstant::Char(value)
                        } else {
                            PatConstant::Int(value)
                        }
                    };
                    let constants = &mut host.pats_mut().constants;
                    pat.kind = PatKind::Constant;
                    pat.a = constants.len() as u32;
                    constants.push(constant(lo));
                    if lo < hi {
                        pat.kind = PatKind::Interval;
                        pat.first = constants.len() as u32;
                        constants.push(constant(hi));
                    }
                }
                // `build_other` (1150-1172). `string_of_float` has a point.
                Kind::String | Kind::Float | Kind::BigInt => {
                    let text = match node.kind {
                        Kind::String => "*".repeat(node.place as usize),
                        Kind::Float => format!("{}.", node.place),
                        _ => node.place.to_string(),
                    };
                    let text = host.add_text(&text);
                    let constants = &mut host.pats_mut().constants;
                    (pat.kind, pat.a) = (PatKind::Constant, constants.len() as u32);
                    constants.push(match node.kind {
                        Kind::String => PatConstant::String(text),
                        Kind::Float => PatConstant::Float(text),
                        _ => PatConstant::Bigint(text),
                    });
                }
                Kind::Tuple => pat.kind = PatKind::Tuple,
                Kind::Array => pat.kind = PatKind::Array,
                Kind::Or => pat.kind = PatKind::Or,
                Kind::Variant => (pat.kind, pat.a) = (PatKind::Variant, node.place),
                Kind::Construct => {
                    (pat.kind, pat.a) = (PatKind::Construct, host.member(node.owner, node.place))
                }
                Kind::Extension => {
                    let member = source.expect("a constructor of the match").a;
                    (pat.kind, pat.flags, pat.a) = (PatKind::Construct, EXTENSION, member);
                }
                Kind::Record if node.flags & DICT != 0 => pat.kind = PatKind::Dict,
                Kind::Record => {
                    let source = source.expect("a record of the match");
                    pat.kind = PatKind::Record;
                    if source.flags & REST != 0 && self.keeps_rest(host, node, source) {
                        pat.flags = REST;
                    }
                }
            }
            if node.len > 0 {
                if pat.len == LONG {
                    host.pats_mut().lists.push(node.len);
                }
                pat.first = host.pats().lists.len() as u32;
                for part in 0..node.len {
                    #[cfg(test)]
                    steps::tick();
                    let child = self.made[from + part as usize];
                    if node.kind == Kind::Record {
                        let label = if node.flags & MADE != 0 {
                            &self.m.made
                        } else {
                            &self.m.lists
                        }[(node.first + 2 * part) as usize];
                        let position = label & !OPTIONAL;
                        let optional = label & OPTIONAL != 0;
                        if node.flags & DICT != 0 {
                            let key = self.key_texts[position as usize];
                            host.pats_mut().lists.extend([key, u32::from(optional)]);
                        } else {
                            let source = source.expect("a record of the match");
                            let like = host.pats().lists[source.first as usize] & !FIELD_OPTIONAL;
                            let member = host.label_like(like, position);
                            host.pats_mut()
                                .lists
                                .push(member | if optional { FIELD_OPTIONAL } else { 0 });
                        }
                    }
                    host.pats_mut().lists.push(child);
                }
            }
            if let Some(source) = source
                && pat.flags & REST != 0
            {
                if node.len == 0 {
                    pat.first = host.pats().lists.len() as u32;
                }
                let rest =
                    host.pats().lists[(source.first + 2 * host.pats().count(source)) as usize];
                host.pats_mut().lists.push(rest);
            }
            self.made.truncate(from);
            let loc = match source {
                Some(_) => host.pats().locs[node.source as usize],
                None => LocIdx::none().0,
            };
            let row = host.pats_mut().push(pat, loc);
            self.made.push(row);
        }
        self.made.pop().expect("the counterexample")
    }

    /// Whether the record `node` of a counterexample has the `...rest` of `source`, the
    /// pattern it comes from. It has the fields of every case, so it can name one of the
    /// rest: without `?` it would be no pattern, and the rest is left out; with `?` it is
    /// one, which gives warning 112. The rule of today's `conv_counter_example`
    /// (types/typecore.rs, `Tpat_record`). Both are in the order of the positions: 1 step a
    /// field of the two.
    fn keeps_rest(&self, host: &impl Host, node: Node, source: Pat) -> bool {
        let labels = if node.flags & MADE != 0 {
            &self.m.made
        } else {
            &self.m.lists
        };
        let pats = host.pats();
        let (mut at, end) = (source.first, source.first + 2 * pats.count(source));
        (0..node.len).all(|part| {
            let label = labels[(node.first + 2 * part) as usize];
            if label & OPTIONAL != 0 {
                return true;
            }
            loop {
                #[cfg(test)]
                steps::tick();
                if at == end {
                    return false;
                }
                let position = host.label(pats.lists[at as usize] & !FIELD_OPTIONAL).0;
                if position >= label {
                    return position == label;
                }
                at += 2;
            }
        })
    }

    // ----- Partial -----

    /// `check_partial` (compiler/ml/typecore.ml:1943) by way of
    /// `check_partial_gadt` (2562): warnings 8 and 25, and 4.
    ///
    /// The steps of the matrices; `Host::possible` once, when no case matches
    /// some value.
    pub fn partial(
        &mut self,
        host: &mut impl Host,
        loc: u32,
        cases: &[Case],
        hint: Option<&str>,
    ) -> Result<Partial, Stop> {
        self.import(host, cases, How::Overlaps);
        self.m
            .classify(&self.cases, |case| cases[case].guard == NONE);
        self.rows.clear();
        self.m.minimal(host, &self.cases, &mut self.rows);
        if self.rows.is_empty() {
            if !cases.is_empty() && host.is_on(On::AllGuarded) {
                host.warn(loc, Found::AllGuarded);
            }
            return Ok(Partial::Partial);
        }
        if let Some(value) = self.m.exhaust(host, &self.rows, NONE) {
            let pats = host.pats();
            let lengths = (pats.rows.len(), pats.lists.len(), pats.constants.len());
            let value = self.export(host, value);
            // compiler/ml/typecore.ml:1945-1949.
            let explode = if cases.len() == 1 { 5 } else { 0 };
            let value = host.possible(value, explode, PossibleMode::Normal);
            if let Ok(Some(value)) = value
                && host.is_on(On::Partial)
            {
                let text = self.partial_text(host, value, cases, hint);
                host.warn(loc, Found::Partial(text));
            }
            let pats = host.pats_mut();
            pats.rows.truncate(lengths.0);
            pats.locs.truncate(lengths.0);
            pats.lists.truncate(lengths.1);
            pats.constants.truncate(lengths.2);
            if value?.is_some() {
                return Ok(Partial::Partial);
            }
        }
        if host.is_on(On::Fragile) {
            self.fragile(host, loc);
        }
        Ok(Partial::Total)
    }

    /// The message of warning 8 (2100-2130) with `value`, a counterexample as
    /// typed again.
    fn partial_text(
        &mut self,
        host: &mut impl Host,
        value: u32,
        cases: &[Case],
        hint: Option<&str>,
    ) -> String {
        let mut text = format!("| {}", host.print(value));
        // `check_partial_all` (1957).
        if cases.iter().any(|case| case.guard != NONE) {
            let mut all = cases.to_vec();
            all.push(Case {
                pat: value,
                guard: NONE,
                loc: NONE,
            });
            self.import(host, &all, How::OverlapsAndValue);
            let value = self.cases.pop().expect("the value");
            match self.m.matches_value(&self.cases, value) {
                // `normalize_pat` stops at a dict (661), and
                // `do_check_partial` makes no text of what stops (2132), so
                // the warning has none, nor the hint. Nothing else it calls
                // there can stop: an or-pattern is split before (1932), and a
                // record only meets a record (589).
                None => return String::new(),
                Some(true) => {
                    text.push_str("\n(However, some guarded clause may match this value.)")
                }
                Some(false) => {}
            }
        }
        if self.has_other_extension(host, value) {
            text.push_str(
                "\nMatching over values of extensible variant types (the *extension* above)\n\
                 must include a wild card pattern in order to be exhaustive.",
            );
        }
        if let Some(hint) = hint
            && !hint.is_empty()
        {
            text.push_str("\n\n  ");
            text.push_str(hint);
        }
        text
    }

    /// `contains_extension` (2036). One step a pattern.
    fn has_other_extension(&mut self, host: &impl Host, value: u32) -> bool {
        let pats = host.pats();
        self.order.clear();
        self.order.push(value);
        while let Some(pat) = self.order.pop() {
            #[cfg(test)]
            steps::tick();
            let row = pats.rows[pat as usize];
            if row.kind == PatKind::Any && row.flags & EXTENSION != 0 {
                return true;
            }
            if row.kind == PatKind::Alias {
                self.order.push(row.first);
            }
            let (from, to, step) = pats.parts(row);
            self.order.extend(
                (from..to)
                    .step_by(step as usize)
                    .map(|at| pats.lists[at as usize]),
            );
        }
        false
    }

    /// `do_check_fragile_param` (2208): warning 4 for each type of which a
    /// constructor more would leave the match incomplete, in the order met. One
    /// step a pattern, and an exhaustiveness check a type.
    fn fragile(&mut self, host: &mut impl Host, loc: u32) {
        self.owners.clear();
        self.order.clear();
        for &case in &self.cases {
            self.order.push(case);
            while let Some(node) = self.order.pop() {
                #[cfg(test)]
                steps::tick();
                let Node {
                    kind,
                    len,
                    first,
                    owner,
                    ..
                } = self.m.nodes[node as usize];
                if kind == Kind::Construct
                    && host.is_extendable(owner)
                    && !self.owners.contains(&owner)
                {
                    self.owners.push(owner);
                }
                let words = if kind == Kind::Record { 2 } else { 1 };
                for part in (0..len).rev() {
                    self.order
                        .push(self.m.lists[(first + words * part + words - 1) as usize]);
                }
            }
        }
        for at in 0..self.owners.len() {
            let owner = self.owners[at];
            if self.m.exhaust(host, &self.rows, owner).is_none() {
                host.warn(loc, Found::Fragile(owner));
            }
        }
    }

    // ----- Unused -----

    /// `check_unused` (2410): warnings 11, 12 and 56.
    ///
    /// The steps of the matrices; `Host::possible` once a case.
    pub fn unused(&mut self, host: &mut impl Host, cases: &[Case]) -> Result<(), Stop> {
        let unused_match = host.is_on(On::UnusedMatch);
        if !unused_match && !host.is_on(On::UnusedPattern) {
            return Ok(());
        }
        self.import(host, cases, How::Plain);
        self.dead.clear();
        self.dead.resize(cases.len(), false);
        self.sides.clear();
        self.reported.clear();
        if self.untagged {
            self.shadowed_payloads(host, cases);
        }
        if !unused_match {
            return Ok(());
        }
        let dead = &self.dead;
        let counts = |case: usize| cases[case].guard == NONE && !dead[case];
        self.m.classify(&self.cases, counts);
        let mut others = false;
        for case in 0..cases.len() {
            if self.dead[case] {
                continue;
            }
            #[cfg(test)]
            steps::tick();
            self.unused_case(host, cases, case, others)?;
            others |= cases[case].guard == NONE;
        }
        Ok(())
    }

    /// One case of [`Exhaust::unused`]; `others`: a case before it counts.
    fn unused_case(
        &mut self,
        host: &mut impl Host,
        cases: &[Case],
        case: usize,
        others: bool,
    ) -> Result<(), Stop> {
        let node = self.cases[case];
        let loc = cases[case].loc;
        self.rows.clear();
        self.m
            .minimal_before(host, &self.cases, case, &mut self.rows);
        self.verdicts.clear();
        self.m.unused(host, &self.rows, node, &mut self.verdicts);
        if others && self.verdicts.first() != Some(&Verdict::Unused) && host.is_on(On::Unreachable)
        {
            // A dict pattern is no pattern `possible` types: such a case does
            // not count, and in this one it is `_` (2466-2480).
            let rows = self.rows.len();
            let mut value = node;
            if self.any_dict {
                let mut rows = std::mem::take(&mut self.rows);
                rows.retain(|&row| !self.has_dict(row));
                if self.has_dict(node) || rows.len() < self.rows.len() {
                    value = self.opaque(node);
                }
                self.rows = rows;
            }
            debug_assert!(self.rows.len() <= rows);
            match self.m.left_of(host, &self.rows, value) {
                None => {
                    self.verdicts.clear();
                    self.verdicts.push(Verdict::Unused);
                }
                Some(left) => {
                    let pats = host.pats();
                    let lengths = (pats.rows.len(), pats.lists.len(), pats.constants.len());
                    let left = self.export(host, left);
                    let possible = host.possible(left, 5, PossibleMode::SplitOr);
                    let pats = host.pats_mut();
                    pats.rows.truncate(lengths.0);
                    pats.locs.truncate(lengths.0);
                    pats.lists.truncate(lengths.1);
                    pats.constants.truncate(lengths.2);
                    if possible?.is_none() {
                        host.warn(loc, Found::Unreachable);
                        return Ok(());
                    }
                }
            }
        }
        for at in 0..self.verdicts.len() {
            match self.verdicts[at] {
                Verdict::Unused => host.warn(loc, Found::UnusedMatch(String::new())),
                Verdict::UnusedPart(node, side) => {
                    // The side as the source has it, with its aliases.
                    let or = host.pats().rows[self.m.nodes[node as usize].source as usize];
                    let part = host.pats().lists[(or.first + side) as usize] as usize;
                    let loc = host.pats().locs[part];
                    if host.pats().rows[part].flags & FROM_SPREAD == 0
                        && !self.reported.contains(&loc)
                    {
                        host.warn(loc, Found::UnusedPattern(String::new()));
                    }
                }
            }
        }
        Ok(())
    }

    /// `contains_dict_pattern` (2053). One step a pattern.
    fn has_dict(&mut self, node: u32) -> bool {
        self.order.clear();
        self.order.push(node);
        while let Some(node) = self.order.pop() {
            #[cfg(test)]
            steps::tick();
            let Node {
                kind,
                flags,
                len,
                first,
                ..
            } = self.m.nodes[node as usize];
            if flags & DICT != 0 {
                return true;
            }
            let words = if kind == Kind::Record { 2 } else { 1 };
            self.order.extend(
                (0..len).map(|part| self.m.lists[(first + words * part + words - 1) as usize]),
            );
        }
        false
    }

    /// `opaque_dict_patterns` (2063): the pattern with `_` for its dicts. One
    /// step a pattern.
    fn opaque(&mut self, node: u32) -> u32 {
        let slot = self.m.lists.len() as u32;
        self.m.lists.push(ANY);
        self.todo.push(Todo {
            pat: node,
            slot,
            variables: NONE,
        });
        while let Some(Todo {
            pat: node, slot, ..
        }) = self.todo.pop()
        {
            #[cfg(test)]
            steps::tick();
            let mut copy = self.m.nodes[node as usize];
            if copy.flags & DICT != 0 {
                continue;
            }
            if copy.len == 0 {
                self.m.lists[slot as usize] = node;
                continue;
            }
            let words = if copy.kind == Kind::Record { 2 } else { 1 };
            let first = self.m.lists.len() as u32;
            self.m
                .lists
                .extend_from_within(copy.first as usize..(copy.first + words * copy.len) as usize);
            for part in 0..copy.len {
                let slot = first + words * part + words - 1;
                self.todo.push(Todo {
                    pat: self.m.lists[slot as usize],
                    slot,
                    variables: NONE,
                });
                self.m.lists[slot as usize] = ANY;
            }
            (copy.first, copy.flags) = (first, copy.flags | CHANGED);
            self.m.lists[slot as usize] = self.m.node(copy);
        }
        self.m.lists[slot as usize]
    }

    // ----- Payloads an untagged literal shadows -----

    /// `check_shadowed_payloads` (2378): warnings 11 and 12 for the payloads
    /// that are the runtime value of a literal; the cases that match nothing
    /// are `dead`.
    fn shadowed_payloads(&mut self, host: &mut impl Host, cases: &[Case]) {
        self.shadowed.clear();
        for (at, case) in cases.iter().enumerate() {
            match self.liveness(host, self.cases[at]) {
                Live::Never(list) => {
                    self.dead[at] = true;
                    let reason = self.shadowed_reason(host, list);
                    host.warn(case.loc, Found::UnusedMatch(reason));
                }
                Live::Matches(list) => {
                    let mut at = list.first;
                    while at != NONE {
                        let (pat, why, next) = self.sides[at as usize];
                        let reason = self.shadowed_reason(host, why);
                        let loc = host.pats().locs[pat as usize];
                        self.reported.push(loc);
                        host.warn(loc, Found::UnusedPattern(reason));
                        at = next;
                    }
                }
            }
        }
    }

    /// `payload_liveness` (2309) and `shadowed_argument_liveness` (2337), the
    /// constructors around the pattern being those of `around`. One step a
    /// pattern, and for a literal in an untagged constructor one a constructor
    /// of the types around it. Over the nodes: the entries of a dict are looked
    /// at in the order of its keys in the match (`lower_cases`, 2374).
    fn liveness(&mut self, host: &impl Host, root: u32) -> Live {
        let pats = host.pats();
        let mut asked = Some((root, NONE));
        let mut answer = Live::Matches(EMPTY_LIST);
        loop {
            #[cfg(test)]
            steps::tick();
            if let Some((node, around)) = asked.take() {
                let Node {
                    kind,
                    len,
                    place,
                    owner,
                    first,
                    ..
                } = self.m.nodes[node as usize];
                if kind == Kind::Or {
                    self.live.push(LiveFrame::First { or: node, around });
                    asked = Some((self.m.lists[first as usize], around));
                    continue;
                }
                if kind == Kind::Construct
                    && len == 1
                    && let Runtime::Untagged = host.runtime(owner, place)
                {
                    self.around.push((owner, place, around));
                    asked = Some((self.m.lists[first as usize], self.around.len() as u32 - 1));
                    continue;
                }
                if around != NONE
                    && node != ANY
                    && let Some(shadowed) = self.shadowing(host, node, around)
                {
                    self.shadowed.push(shadowed);
                    let at = self.shadowed.len() as u32 - 1;
                    answer = Live::Never(List {
                        first: at,
                        last: at,
                    });
                } else {
                    let step = if kind == Kind::Record { 2 } else { 1 };
                    let at = first + step - 1;
                    self.live.push(LiveFrame::Parts {
                        at,
                        end: at + step * len,
                        step,
                        sofar: EMPTY_LIST,
                    });
                    answer = Live::Matches(EMPTY_LIST);
                }
            }
            let Some(frame) = self.live.pop() else {
                self.around.clear();
                return answer;
            };
            match frame {
                LiveFrame::First { or, around } => {
                    self.live.push(LiveFrame::Second { or, first: answer });
                    let second = self.m.nodes[or as usize].first + 1;
                    asked = Some((self.m.lists[second as usize], around));
                }
                LiveFrame::Second { or, first } => {
                    // The sides as the source has them, with their aliases.
                    let sides = pats.rows[self.m.nodes[or as usize].source as usize].first;
                    let side = |at: u32| pats.lists[(sides + at) as usize];
                    answer = match (first, answer) {
                        (Live::Never(left), Live::Never(right)) => {
                            let shadowed = &mut self.shadowed;
                            Live::Never(join(left, right, |last, next| {
                                shadowed[last as usize].next = next
                            }))
                        }
                        (Live::Matches(left), Live::Never(why)) => {
                            Live::Matches(self.add_side(left, side(1), why, false))
                        }
                        (Live::Never(why), Live::Matches(right)) => {
                            Live::Matches(self.add_side(right, side(0), why, true))
                        }
                        (Live::Matches(left), Live::Matches(right)) => {
                            Live::Matches(self.join_sides(left, right))
                        }
                    };
                }
                LiveFrame::Parts {
                    at,
                    end,
                    step,
                    sofar,
                } => {
                    let Live::Matches(more) = answer else {
                        continue;
                    };
                    let sofar = self.join_sides(sofar, more);
                    answer = Live::Matches(sofar);
                    if at < end {
                        self.live.push(LiveFrame::Parts {
                            at: at + step,
                            end,
                            step,
                            sofar,
                        });
                        asked = Some((self.m.lists[at as usize], NONE));
                    }
                }
            }
        }
    }

    fn join_sides(&mut self, left: List, right: List) -> List {
        let sides = &mut self.sides;
        join(left, right, |last, next| sides[last as usize].2 = next)
    }

    fn add_side(&mut self, list: List, side: u32, why: List, front: bool) -> List {
        self.sides.push((side, why, NONE));
        let at = self.sides.len() as u32 - 1;
        let one = List {
            first: at,
            last: at,
        };
        if front {
            self.join_sides(one, list)
        } else {
            self.join_sides(list, one)
        }
    }

    /// The literal case that has the value of `node`, of the outermost type
    /// around it that has one (2345). One step a constructor of each.
    fn shadowing(&mut self, host: &impl Host, node: u32, mut around: u32) -> Option<Shadowed> {
        let node = self.m.nodes[node as usize];
        let value = pattern_literal(host, node, host.pats().rows[node.source as usize])?;
        let mut found = None;
        while around != NONE {
            let (owner, payload, next) = self.around[around as usize];
            let literal = (0..host.constructors(owner)).find(|&position| {
                #[cfg(test)]
                steps::tick();
                matches!(host.runtime(owner, position), Runtime::Constant(literal) if same_value(value, literal))
            });
            if let Some(literal) = literal {
                found = Some(Shadowed {
                    payload,
                    owner,
                    literal,
                    next: NONE,
                });
            }
            around = next;
        }
        found
    }

    /// `shadowed_payload_reason` (2362); the printer of warnings indents its
    /// lines. A sort of the list.
    fn shadowed_reason(&self, host: &impl Host, list: List) -> String {
        let mut all = Vec::new();
        let mut at = list.first;
        while at != NONE {
            let Shadowed {
                payload,
                owner,
                literal,
                next,
            } = self.shadowed[at as usize];
            let name = |position| host.constructor_at(owner, position);
            let Runtime::Constant(value) = host.runtime(owner, literal) else {
                unreachable!("a literal case")
            };
            all.push((name(payload), value, name(literal)));
            at = next;
        }
        all.sort_by(|left, right| left.partial_cmp(right).unwrap_or(Ordering::Equal));
        all.dedup();
        let lines = all.iter().map(|(payload, value, literal)| {
            let value = literal_text(*value);
            format!("{value} is the runtime value of constructor {literal}, so it is always matched as {literal}, never as {payload}.")
        });
        lines.collect::<Vec<_>>().join("\n")
    }

    // ----- Ambiguous -----

    /// `check_ambiguous_bindings` (2885): warning 57 for the guarded cases. The keys
    /// of dicts have the order of the whole match (`lower_cases`), so all cases
    /// are imported, once, when a guard uses a variable.
    ///
    /// The steps of the matrices of each guarded case, once for every 64 variables
    /// of its guard.
    pub fn ambiguous(&mut self, host: &mut impl Host, cases: &[Case]) {
        let uses =
            |pats: &Pats, case: &Case| case.guard != NONE && pats.lists[case.guard as usize] != 0;
        if !host.is_on(On::Ambiguous) || !cases.iter().any(|case| uses(host.pats(), case)) {
            return;
        }
        self.import(host, cases, How::Variables);
        for (at, case) in cases.iter().enumerate() {
            let pats = host.pats();
            if !uses(pats, case) {
                continue;
            }
            let count = pats.lists[case.guard as usize] as usize;
            let from = case.guard as usize + 1;
            self.owners.clear();
            self.owners
                .extend_from_slice(&pats.lists[from..from + count]);
            self.owners.sort_unstable();
            // The nodes of a case are made one after the other, its own first.
            let nodes = self.m.nodes.len() as u32;
            let end = self.cases.get(at + 1).copied().unwrap_or(nodes);
            let mut names = Vec::new();
            for asked in self.owners.chunks(64) {
                let stable = self.m.stable(self.cases[at], end, asked);
                let unstable = asked
                    .iter()
                    .enumerate()
                    .filter(|&(at, _)| stable & 1 << at == 0);
                names.extend(unstable.map(|(_, &binder)| host.binder_name(binder).to_owned()));
            }
            if !names.is_empty() {
                host.warn(case.loc, Found::Ambiguous(names));
            }
        }
    }

    // ----- Closing polymorphic variants -----

    /// `Parmatch.pressure_variants` (1808) of the patterns of `cases`.
    pub fn close_variants(&mut self, host: &mut impl Host, cases: &[Case]) {
        self.import(host, cases, How::Plain);
        self.m.pressure(host, &self.cases);
    }
}

/// O(1).
fn join(left: List, right: List, link: impl FnOnce(u32, u32)) -> List {
    if left.first == NONE {
        return right;
    }
    if right.first == NONE {
        return left;
    }
    link(left.last, right.first);
    List {
        first: left.first,
        last: right.last,
    }
}

/// `pattern_literal` (2275). O(1): what an untagged constructor holds is asked
/// for before.
fn pattern_literal(host: &impl Host, node: Node, row: Pat) -> Option<Literal<'_>> {
    match row.kind {
        PatKind::Constant => Some(match host.pats().constants[row.a as usize] {
            PatConstant::Int(value) | PatConstant::Char(value) => Literal::Int(i64::from(value)),
            PatConstant::String(text) => Literal::String(host.text(text)),
            PatConstant::Float(text) => Literal::Float(host.text(text)),
            PatConstant::Bigint(text) => Literal::Bigint(host.text(text)),
        }),
        PatKind::Variant if row.len == 0 => {
            let name = host.tag_name(row.a);
            // As `Lambda.const_polyvar` has it: the number a name spells.
            let number = is_valid_hash_number(name)
                .then(|| hash_number_as_i32(name))
                .flatten();
            Some(number.map_or(Literal::String(name), |number| {
                Literal::Int(i64::from(number))
            }))
        }
        PatKind::Construct if row.flags & EXTENSION == 0 && row.len == 0 => {
            match host.runtime(node.owner, node.place) {
                Runtime::Constant(literal) => Some(literal),
                Runtime::Untagged | Runtime::Tagged => None,
            }
        }
        PatKind::Construct
        | PatKind::Variant
        | PatKind::Any
        | PatKind::Var
        | PatKind::Alias
        | PatKind::Interval
        | PatKind::Tuple
        | PatKind::Record
        | PatKind::Array
        | PatKind::Dict
        | PatKind::Or => None,
    }
}
