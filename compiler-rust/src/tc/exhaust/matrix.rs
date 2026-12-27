//! The matrices of compiler/ml/parmatch.ml: which value no case matches and
//! which case matches nothing (CHECKER_REWRITE.md 10.22, "R5b-4 as designed").
//! Line numbers are parmatch.ml's.
//!
//! A pattern of the match is a [`Node`], made once. A matrix is a range of
//! [`Row`]s, each a run of nodes and the row behind it, so specialising a
//! matrix writes one row a row and copies no pattern. What is OCaml's
//! recursion is a frame on a stack; the pools are cut back to where a frame
//! found them when it goes on.

#[cfg(test)]
use crate::tc::steps;

pub const NONE: u32 = u32::MAX;
/// [`Row::at`] of a run of wildcards.
const WILD: u32 = u32::MAX;
/// The node of `_`.
pub const ANY: u32 = 0;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Kind {
    Any,
    /// An int, a char or a range of them. `place`: a row of
    /// [`Matrix::ranges`].
    Int,
    /// `place`: the number of its value among the constants of the match.
    String,
    Float,
    BigInt,
    /// `place`: how many parts.
    Tuple,
    Array,
    /// `place`: its position in the declaration `owner`.
    Construct,
    /// A constructor of an extensible type. `place`: its number.
    Extension,
    /// `place`: the number of its tag.
    Variant,
    /// `first`: two words a field, by position: the position with
    /// [`OPTIONAL`], and the node. `place`: how many labels the type has.
    Record,
    /// `first`: its two sides.
    Or,
}

/// [`Node::flags`]: no value matches it, because of a tag its row says is
/// absent (`has_instance`, 1194). Known from the parts when a node is made.
pub const EMPTY: u8 = 1;
/// The tag of the node itself is absent (`is_absent_pat`).
pub const ABSENT: u8 = 2;
/// An or-pattern of which no side is in the source: its sides are not
/// reported (`every_satisfiables`).
pub const GENERATED: u8 = 4;
/// `_` for an unknown constructor of an extensible type.
pub const OTHER_EXTENSION: u8 = 8;
/// An int whose (lower) bound is written as a char.
pub const CHAR: u8 = 16;
/// Of a counterexample: its parts are in [`Matrix::made`]. A constant made up
/// has the least number, length or digits no case has in `place`.
pub const MADE: u8 = 32;
/// A record that is a dict: its labels are the keys of the match.
pub const DICT: u8 = 64;
/// Not the pattern `source` is, but one like it with these parts.
pub const CHANGED: u8 = 128;
/// The word of a field: written with `?`.
pub const OPTIONAL: u32 = 1 << 31;

/// A pattern: 24 bytes.
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Node {
    pub kind: Kind,
    pub flags: u8,
    /// Its parts; of a record its fields.
    pub len: u32,
    /// Of an or-pattern: whether its sides are compatible, once they are
    /// compared ([`Matrix::compare_sides`]).
    pub place: u32,
    /// Of a constructor the declaration. Of a record a member of its type, or [`NONE`]
    /// at no field until another record of a column says it ([`Matrix::column`]).
    pub owner: u32,
    /// The first of its parts in [`Matrix::lists`].
    pub first: u32,
    /// The pattern of the pool it is, or was made after: for its place and its
    /// type.
    pub source: u32,
}

/// `len` patterns, then the row `cells[next]`: 12 bytes. The row of no pattern
/// has nothing behind it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
struct Row {
    at: u32,
    /// With [`MARKED`].
    len: u32,
    next: u32,
}
/// [`Row::len`]: the row was marked by `mark_partial` (866). OCaml puts a
/// constant in a last column that is `_` in every row for it.
const MARKED: u32 = 1 << 31;

impl Row {
    fn is_empty(self) -> bool {
        self.len & !MARKED == 0
    }
}

/// A head of a first column, or-patterns taken apart, and what is behind it:
/// 24 bytes.
#[derive(Clone, Copy)]
#[repr(C)]
struct Entry {
    node: u32,
    /// The entry before it in its group; of a wildcard, the wildcard before.
    before: u32,
    /// The row it is of, or what is carried for that ([`Matrix::of_row`]).
    row: u32,
    rest: Row,
}

/// The rows of a column with one head: 8 bytes.
#[derive(Clone, Copy)]
#[repr(C)]
struct Group {
    head: u32,
    /// Its last entry.
    last: u32,
}

/// A first column taken apart: 44 bytes, in a frame.
#[derive(Clone, Copy)]
struct Column {
    entries: (u32, u32),
    groups: (u32, u32),
    /// The labels the column's records name, a run of `lists`.
    labels: (u32, u32),
    /// The last entry with a wildcard.
    wild: u32,
    /// What it is looked at for: the pattern asked about, else the first
    /// head; of records the last (`discr_pat`, 668).
    head: u32,
    coherent: bool,
}

/// How a column is grouped.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Grouping {
    /// Not: one head is looked for.
    No,
    /// `filter_all` (799): by equal heads.
    Equal,
    /// `filter_all` of the ambiguous variables (2690): an int goes to the
    /// first group whose head it covers.
    Covered,
    /// For [`Matrix::classify`]: an or-pattern or a range is a wildcard.
    Whole,
}

/// The lengths of the pools: 32 bytes.
#[derive(Clone, Copy, Default)]
struct Mark {
    lists: u32,
    cells: u32,
    rows: u32,
    entries: u32,
    groups: u32,
    cuts: u32,
    kept: u32,
    seen: u32,
}

/// A list of answers, linked through [`Matrix::found`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Found {
    first: u32,
    last: u32,
}
const NOTHING: Found = Found {
    first: NONE,
    last: NONE,
};

/// Some equal patterns of an answer and those behind: 12 bytes.
#[derive(Clone, Copy)]
#[repr(C)]
struct Link {
    node: u32,
    count: u32,
    next: u32,
}

/// What the types say.
pub trait Types {
    /// How many constructors a declaration has. O(1).
    fn constructors(&self, owner: u32) -> u32;
    /// How many arguments one takes. O(1).
    fn arity(&self, owner: u32, position: u32) -> u32;
    /// `row_of_pat` (905): the fields of the row a tag is of, in the row's
    /// order, pushed on `out`. O(fields).
    fn row(&mut self, node: Node, out: &mut Vec<Tag>) -> RowIs;
    /// `close_variant` (879).
    fn close(&mut self, node: Node);
}

#[derive(Clone, Copy, Debug)]
pub struct RowIs {
    pub closed: bool,
    pub fixed: bool,
}

/// A field of a polymorphic variant's row.
#[derive(Clone, Copy, Debug)]
pub struct Tag {
    pub number: u32,
    pub constant: bool,
    /// `Reither (_, _, false, _)`: no pattern names it.
    pub unmatched: bool,
    pub absent: bool,
}

/// `exhaust_gadt_limit` (1345).
const LIMIT: u32 = 1000;
/// [`Node::place`] of `some_other_tag` (1068).
pub const SOME_OTHER_TAG: u32 = NONE;

/// What `check_unused` (2410) says of a case.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Unused,
    /// A side of an or-pattern in it: the node, and 0 or 1.
    UnusedPart(u32, u32),
}

/// `answer` (1539).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Use {
    Used,
    Unused,
    /// The sides that are not, linked through [`Matrix::found`]: twice the
    /// or-pattern's node, and 1 for the second.
    Partly(Found),
}

/// A class of cases (see [`Matrix::classify`]): 16 bytes.
#[derive(Clone, Copy)]
#[repr(C)]
struct Class {
    /// The next one up in which a case stays, or [`NONE`].
    up: u32,
    /// Its own cases are `order[first..own]`, those below it `order[own..end]`.
    first: u32,
    own: u32,
    end: u32,
}

/// Patterns in classes, by their place in a list.
#[derive(Default)]
struct Classes {
    all: Vec<Class>,
    /// The patterns, those of a class in a run.
    order: Vec<u32>,
    /// By pattern.
    of: Vec<u32>,
    /// The patterns others are compared with, in their order.
    counting: Vec<u32>,
    /// By pattern: another that counts covers it (`Matrix::minimal_before`).
    covered: Vec<bool>,
}

/// What [`Matrix::compare_sides`] visits: a side, or an or-pattern (its row of
/// `or_sides`) of which the first or second side was visited. 8 bytes.
#[derive(Clone, Copy)]
enum Visit {
    Side(u32),
    Between(u32),
    After(u32),
}

/// An or-pattern, and the sides of its first part, `first..middle`, and of its
/// second, `middle..end`, or-patterns in them taken apart: 16 bytes.
#[derive(Clone, Copy)]
struct OrSides {
    or: u32,
    first: u32,
    middle: u32,
    end: u32,
}

/// The pools of the check of a match, kept from match to match.
#[derive(Default)]
pub struct Matrix {
    pub nodes: Vec<Node>,
    pub lists: Vec<u32>,
    /// The bounds of the ints of the match; a pair the source has is there
    /// once.
    pub ranges: Vec<(i64, i64)>,
    /// By the number of a string, float or bigint: what `build_other` counts
    /// up to, the UTF-16 length, the value when it is a whole number from 0
    /// up, the length of the digits; else [`NONE`].
    pub measures: Vec<u32>,
    /// The parts of the counterexample's nodes.
    pub made: Vec<u32>,
    cells: Vec<Row>,
    rows: Vec<Row>,
    /// By row, for [`Matrix::classify`] and [`Matrix::stable`]: the case it
    /// is, or the variables it has bound.
    of_row: Vec<u32>,
    entries: Vec<Entry>,
    groups: Vec<Group>,
    /// By `Node::place`: a generation and the group of the head.
    group_of: Vec<(u32, u32)>,
    /// By position: a generation and the label's place in the column's run.
    label_at: Vec<(u32, u32)>,
    generation: u32,
    /// The patterns of a row still to be taken apart.
    parts: Vec<u32>,
    cuts: Vec<i64>,
    bounds: Vec<(i64, i64)>,
    links: Vec<Link>,
    /// An answer and the next.
    found: Vec<(u32, u32)>,
    fields: Vec<(u32, u32)>,
    tags: Vec<Tag>,
    searches: Vec<Search>,
    witnesses: Vec<Witness>,
    pressures: Vec<Pressure>,
    uses: Vec<UseFrame>,
    use_rows: Vec<UseRow>,
    /// Columns that wait, linked.
    kept: Vec<(u32, u32)>,
    pairs: Vec<(u32, u32)>,
    relations: Vec<Relating>,
    /// The cases of the match in classes.
    classes: Classes,
    /// The sides of an or-pattern in classes.
    side_classes: Classes,
    /// Whether the match has an or-pattern.
    any_or: bool,
    /// The sides of an or-pattern, and what is left to visit of it.
    sides: Vec<u32>,
    visits: Vec<Visit>,
    /// The patterns whose or-patterns are still to be compared.
    unvisited: Vec<u32>,
    /// The or-patterns of one and where their sides are in `sides`.
    or_sides: Vec<OrSides>,
    splits: Vec<Split>,
    stables: Vec<Stable>,
    /// By case: a stamp and its place in `set`.
    rank: Vec<(u32, u32)>,
    stamp: u32,
    /// The cases looked at.
    set: Vec<u32>,
    /// By node: the variables bound there, linked through `bound`.
    pub variables: Vec<u32>,
    pub bound: Vec<(u32, u32)>,
    /// By node: those of `variables` looked at, as bits.
    masks: Vec<u64>,
    /// The variables a row has bound in a column, and the column before.
    seen: Vec<(u64, u32)>,
    /// Whether a node is [`EMPTY`].
    any_empty: bool,
}

/// What is left to try of [`Matrix::satisfiable`].
#[derive(Clone, Copy)]
struct Search {
    mark: Mark,
    kind: SearchKind,
}
#[derive(Clone, Copy)]
enum SearchKind {
    Ask {
        rows: (u32, u32),
        qs: Row,
    },
    Groups {
        column: Column,
        next: u32,
        qs: Row,
    },
    Pieces {
        column: Column,
        q: u32,
        cuts: (u32, u32),
        piece: u32,
        qs: Row,
    },
}

/// What is done with the answers of the question above it.
#[derive(Clone, Copy)]
struct Witness {
    mark: Mark,
    found: Found,
    kind: WitnessKind,
}
#[derive(Clone, Copy)]
enum WitnessKind {
    /// `satisfiables`: the second side is next.
    Second {
        rows: (u32, u32),
        qs: Row,
    },
    Join,
    /// A pattern goes in front.
    Front(u32),
    /// The same, then the groups are asked.
    Wild {
        column: Column,
        qs: Row,
        other: u32,
    },
    Groups {
        column: Column,
        qs: Row,
        next: u32,
    },
    Pieces {
        column: Column,
        q: u32,
        cuts: (u32, u32),
        piece: u32,
        qs: Row,
    },
    /// `exhaust_gadt_aux`: group `next`, from the last to the first.
    Specialized {
        column: Column,
        columns: u32,
        next: u32,
    },
    Default {
        column: Column,
    },
}
/// A question of which the answers are rows.
#[derive(Clone, Copy)]
enum Question {
    Useful { rows: (u32, u32), qs: Row },
    Exhaust { rows: (u32, u32), columns: u32 },
    Done(Found),
}

#[derive(Clone, Copy)]
struct Pressure {
    mark: Mark,
    column: Column,
    columns: u32,
    next: u32,
    closing: bool,
    /// The rows of a group are marked.
    marked: bool,
    /// The answers of the groups together.
    ok: bool,
    then: Then,
}
/// What follows the groups.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Then {
    Nothing,
    /// The default matrix is asked whether the row is to be closed.
    AskDefault,
    Close,
}

/// `'a row` (1548): 20 bytes.
#[derive(Clone, Copy)]
#[repr(C)]
struct UseRow {
    active: Row,
    no_ors: u32,
    ors: u32,
}

#[derive(Clone, Copy)]
struct UseFrame {
    mark: Mark,
    use_rows: u32,
    kind: UseKind,
}
#[derive(Clone, Copy)]
enum UseKind {
    /// The or-pattern `next` of `qs.ors` was checked.
    Elements {
        rows: (u32, u32),
        qs: UseRow,
        next: u32,
        sofar: Use,
    },
    /// `every_both`: the first side was asked.
    First {
        rows: (u32, u32),
        qs: UseRow,
        or: u32,
    },
    Second {
        first: Use,
        or: u32,
    },
    Pieces {
        rows: (u32, u32),
        qs: UseRow,
        column: Column,
        q: u32,
        cuts: (u32, u32),
        piece: u32,
        sofar: Use,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Relation {
    /// `compat` (484).
    Compatible,
    /// `le_pat` (1743): the first matches what the second does.
    Covers,
}
/// Pairs of which all must hold, or one: 16 bytes.
#[derive(Clone, Copy)]
struct Relating {
    first: u32,
    next: u32,
    all: bool,
}
enum Related {
    Is(bool),
    All,
    Either,
}

/// A column whose groups become classes, one after the other.
#[derive(Clone, Copy)]
struct Split {
    mark: Mark,
    column: Column,
    next: u32,
    /// The class of the cases that stay, or [`NONE`].
    class: u32,
    /// The class above those of the groups.
    up: u32,
}

/// The columns of [`Matrix::stable`] of which the groups are asked.
#[derive(Clone, Copy)]
struct Stable {
    mark: Mark,
    column: Column,
    next: u32,
}

/// A question of [`Matrix::press`].
#[derive(Clone, Copy)]
struct Pressed {
    rows: (u32, u32),
    columns: u32,
    /// `tdefs` is there.
    closing: bool,
}
enum Pressing {
    Is(bool),
    Ask(Pressed),
    /// A frame waits for its first group.
    Groups,
}
/// What [`Matrix::use_of`] comes down to.
enum Asked {
    Is(Use),
    More((u32, u32), UseRow),
}

/// The candidates of a case, one after the other.
#[derive(Clone, Copy)]
struct Candidates {
    at: u32,
    end: u32,
    up: u32,
}

impl Matrix {
    /// Forget the match before. O(1) a pool.
    pub fn clear(&mut self) {
        self.nodes.clear();
        self.lists.clear();
        self.ranges.clear();
        self.measures.clear();
        self.made.clear();
        self.links.clear();
        self.found.clear();
        self.variables.clear();
        self.bound.clear();
        self.any_empty = false;
        self.any_or = false;
        self.cut(Mark::default());
        self.nodes.push(Node {
            kind: Kind::Any,
            flags: 0,
            len: 0,
            place: 0,
            owner: NONE,
            first: 0,
            source: NONE,
        });
    }

    /// Find the nodes that no value matches; a parent comes before its parts.
    /// One step a node and one a part, when a tag is absent.
    pub fn find_empty(&mut self) {
        self.any_empty = self.nodes.iter().any(|node| node.flags & ABSENT != 0);
        if !self.any_empty {
            return;
        }
        for at in (0..self.nodes.len()).rev() {
            #[cfg(test)]
            steps::tick();
            let Node {
                kind,
                flags,
                len,
                first,
                ..
            } = self.nodes[at];
            let words = if kind == Kind::Record { 2 } else { 1 };
            let mut empty = 0;
            for part in 0..len {
                #[cfg(test)]
                steps::tick();
                let part = self.lists[(first + words * part + words - 1) as usize];
                empty += u32::from(self.nodes[part as usize].flags & EMPTY != 0);
            }
            if flags & ABSENT != 0
                || if kind == Kind::Or {
                    empty == 2
                } else {
                    empty > 0
                }
            {
                self.nodes[at].flags |= EMPTY;
            }
        }
    }

    /// Amortized O(1).
    pub fn node(&mut self, node: Node) -> u32 {
        self.any_or |= node.kind == Kind::Or;
        self.nodes.push(node);
        self.nodes.len() as u32 - 1
    }

    fn mark(&self) -> Mark {
        Mark {
            lists: self.lists.len() as u32,
            cells: self.cells.len() as u32,
            rows: self.rows.len() as u32,
            entries: self.entries.len() as u32,
            groups: self.groups.len() as u32,
            cuts: self.cuts.len() as u32,
            kept: self.kept.len() as u32,
            seen: self.seen.len() as u32,
        }
    }

    fn cut(&mut self, mark: Mark) {
        self.lists.truncate(mark.lists as usize);
        self.cells.truncate(mark.cells as usize);
        self.rows.truncate(mark.rows as usize);
        self.entries.truncate(mark.entries as usize);
        self.groups.truncate(mark.groups as usize);
        self.cuts.truncate(mark.cuts as usize);
        self.kept.truncate(mark.kept as usize);
        self.seen.truncate(mark.seen as usize);
        self.of_row.truncate(mark.rows as usize);
    }

    fn next_generation(&mut self) {
        self.generation = match self.generation.checked_add(1) {
            Some(generation) => generation,
            None => {
                self.group_of.fill((0, 0));
                self.label_at.fill((0, 0));
                1
            }
        };
    }

    // ----- Rows -----

    /// The first pattern of a row and the rest. O(1).
    fn pop(&self, row: Row) -> (u32, Row) {
        let marked = row.len & MARKED;
        let len = row.len & !MARKED;
        debug_assert!(len > 0);
        let head = if row.at == WILD {
            ANY
        } else {
            self.lists[row.at as usize]
        };
        let rest = if len > 1 {
            Row {
                at: if row.at == WILD { WILD } else { row.at + 1 },
                len: row.len - 1,
                next: row.next,
            }
        } else if row.next == NONE {
            Row {
                at: WILD,
                len: marked,
                next: NONE,
            }
        } else {
            let mut rest = self.cells[row.next as usize];
            rest.len |= marked;
            rest
        };
        (head, rest)
    }

    /// `len` patterns from `at` on, in front of `rest`. O(1), at most a cell.
    fn prepend(&mut self, at: u32, len: u32, rest: Row) -> Row {
        if len == 0 {
            return rest;
        }
        let next = if rest.is_empty() {
            NONE
        } else {
            self.cells.push(rest);
            self.cells.len() as u32 - 1
        };
        Row {
            at,
            len: len | rest.len & MARKED,
            next,
        }
    }

    /// A pattern in front of `rest`. O(1).
    fn cons(&mut self, node: u32, rest: Row) -> Row {
        if node == ANY {
            return self.prepend(WILD, 1, rest);
        }
        self.lists.push(node);
        self.prepend(self.lists.len() as u32 - 1, 1, rest)
    }

    fn row_of(&mut self, node: u32) -> Row {
        self.cons(
            node,
            Row {
                at: WILD,
                len: 0,
                next: NONE,
            },
        )
    }

    /// How many patterns a head stands for in its matrix. O(1).
    fn arity(&self, head: u32, labels: (u32, u32)) -> u32 {
        let node = &self.nodes[head as usize];
        match node.kind {
            Kind::Any | Kind::Int | Kind::String | Kind::Float | Kind::BigInt => 0,
            Kind::Tuple | Kind::Array | Kind::Construct | Kind::Extension | Kind::Variant => {
                node.len
            }
            Kind::Record => labels.1 - labels.0,
            Kind::Or => unreachable!("an or-pattern is taken apart"),
        }
    }

    /// `simple_match_args` (618): the parts of `node` in front of `rest`, in
    /// a matrix of `head`. O(1); of a record one step a label of the pattern
    /// and one word a label of the column. The labels have their places
    /// ([`Matrix::place_labels`]).
    fn specialize(&mut self, head: u32, labels: (u32, u32), node: u32, rest: Row) -> Row {
        let arity = self.arity(head, labels);
        let Node {
            kind, len, first, ..
        } = self.nodes[node as usize];
        match kind {
            Kind::Any => self.prepend(WILD, arity, rest),
            Kind::Record if arity == 0 => rest,
            Kind::Record => {
                let at = self.lists.len() as u32;
                self.lists.resize((at + arity) as usize, ANY);
                for field in 0..len {
                    #[cfg(test)]
                    steps::tick();
                    let word = (first + 2 * field) as usize;
                    let (generation, place) =
                        self.label_at[(self.lists[word] & !OPTIONAL) as usize];
                    // `do_filter_one` (1907) looks at the labels of one side.
                    if generation == self.generation {
                        self.lists[(at + place) as usize] = self.lists[word + 1];
                    }
                }
                self.prepend(at, arity, rest)
            }
            _ => self.prepend(first, arity, rest),
        }
    }

    // ----- Columns -----

    /// The labels of a run have their places in `label_at`. One step a label.
    fn place_labels(&mut self, labels: (u32, u32)) {
        if labels.0 == labels.1 {
            return;
        }
        self.next_generation();
        for at in labels.0..labels.1 {
            #[cfg(test)]
            steps::tick();
            let position = (self.lists[at as usize] & !OPTIONAL) as usize;
            self.label_at[position] = (self.generation, at - labels.0);
        }
    }

    /// The labels of a record that the run from `labels` on lacks, the last
    /// first. One step a label.
    fn name_labels(&mut self, record: u32) {
        let Node { len, first, .. } = self.nodes[record as usize];
        if len == 0 {
            return;
        }
        let last = (self.lists[(first + 2 * len) as usize - 2] & !OPTIONAL) as usize;
        if self.label_at.len() <= last {
            self.label_at.resize(last + 1, (0, 0));
        }
        for field in (0..len).rev() {
            #[cfg(test)]
            steps::tick();
            let label = self.lists[(first + 2 * field) as usize];
            let seen = &mut self.label_at[(label & !OPTIONAL) as usize];
            if seen.0 != self.generation {
                seen.0 = self.generation;
                self.lists.push(label);
            }
        }
    }

    /// `coherent_heads` (189): whether two heads can be of one type. O(1).
    fn coherent(&self, first: u32, other: u32) -> bool {
        let (p, q) = (&self.nodes[first as usize], &self.nodes[other as usize]);
        match (p.kind, q.kind) {
            (Kind::Any, _) | (_, Kind::Any) => true,
            (Kind::Construct | Kind::Extension, Kind::Construct | Kind::Extension) => {
                p.owner == q.owner
            }
            (Kind::Tuple, Kind::Tuple) => p.place == q.place,
            (Kind::Record, Kind::Record) => p.len == 0 || q.len == 0 || p.place == q.place,
            (p, q) => p == q,
        }
    }

    /// Whether the column takes a pattern apart, or as a wildcard.
    fn is_open(&self, node: Node) -> bool {
        node.kind == Kind::Or
            || node.kind == Kind::Int && {
                let (lo, hi) = self.ranges[node.place as usize];
                lo < hi
            }
    }

    /// `simplified_first_col`, `all_coherent` (187), `discr_pat` (668) and the
    /// groups of `filter_all` (799) of the first column of some rows. `q` is
    /// the head it is looked at for, or [`ANY`].
    ///
    /// One step a row, one a side of an or-pattern, one a label; for
    /// [`Grouping::Covered`] a sort of the labels.
    fn column(&mut self, q: u32, rows: (u32, u32), grouping: Grouping) -> Column {
        let entries = self.entries.len() as u32;
        let groups = self.groups.len() as u32;
        let labels = self.lists.len() as u32;
        self.next_generation();
        let mut first = q;
        let mut head = q;
        let mut coherent = true;
        let mut wild = NONE;
        let mut member = NONE;
        if self.nodes[q as usize].kind == Kind::Record {
            member = self.nodes[q as usize].owner;
            self.name_labels(q);
        }
        debug_assert!(self.parts.is_empty());
        for row in rows.0..rows.1 {
            let (node, rest) = self.pop(self.rows[row as usize]);
            self.parts.push(node);
            while let Some(node) = self.parts.pop() {
                #[cfg(test)]
                steps::tick();
                let part = self.nodes[node as usize];
                let entry = self.entries.len() as u32;
                let before = if part.kind == Kind::Any
                    || grouping == Grouping::Whole && self.is_open(part)
                {
                    std::mem::replace(&mut wild, entry)
                } else if part.kind == Kind::Or {
                    let sides = part.first as usize;
                    self.parts.push(self.lists[sides + 1]);
                    self.parts.push(self.lists[sides]);
                    continue;
                } else {
                    if first == ANY {
                        first = node;
                        head = node;
                    }
                    coherent &= self.coherent(first, node);
                    if part.kind == Kind::Record {
                        // An answer is like the last record, which may have no field.
                        match part.owner {
                            NONE => self.nodes[node as usize].owner = member,
                            known => member = known,
                        }
                        head = node;
                        self.name_labels(node);
                    }
                    if grouping != Grouping::No && coherent {
                        self.group(node, entry, groups, grouping)
                    } else {
                        NONE
                    }
                };
                self.entries.push(Entry {
                    node,
                    before,
                    row,
                    rest,
                });
            }
        }
        if grouping == Grouping::Covered {
            // `filter_all` of the ambiguous variables expands the first record to all
            // labels of its type (`all_record_args`, 602, 2691), so they are in the
            // order declared. The first without a field (`dict{}`) says no type to
            // expand to, and what the others have there is not looked at.
            if self.nodes[first as usize].len == 0 {
                self.lists.truncate(labels as usize);
            }
            self.lists[labels as usize..].sort_unstable_by_key(|label| label & !OPTIONAL);
        } else {
            // A new label goes in front of those before it (678).
            self.lists[labels as usize..].reverse();
        }
        let end = self.lists.len() as u32;
        Column {
            entries: (entries, self.entries.len() as u32),
            groups: (groups, self.groups.len() as u32),
            labels: (labels, end),
            wild,
            head,
            coherent,
        }
    }

    /// Put an entry into the group of its head: the entry before it there.
    /// O(1), but [`Grouping::Covered`]: one step a group.
    fn group(&mut self, node: u32, entry: u32, first: u32, grouping: Grouping) -> u32 {
        let part = self.nodes[node as usize];
        let place = part.place as usize;
        let known = match part.kind {
            Kind::Tuple | Kind::Record => (self.groups.len() as u32 > first).then_some(first),
            Kind::Int if grouping == Grouping::Covered => {
                (first..self.groups.len() as u32).find(|&group| {
                    #[cfg(test)]
                    steps::tick();
                    let head = self.groups[group as usize].head;
                    self.covers_head(
                        node,
                        head,
                        self.ranges[self.nodes[head as usize].place as usize],
                    )
                })
            }
            _ => {
                if self.group_of.len() <= place {
                    self.group_of.resize(place + 1, (0, 0));
                }
                let (generation, group) = self.group_of[place];
                (generation == self.generation).then_some(group)
            }
        };
        let Some(group) = known else {
            let group = self.groups.len() as u32;
            self.groups.push(Group {
                head: node,
                last: entry,
            });
            let by_place = match part.kind {
                Kind::Tuple | Kind::Record => false,
                Kind::Int => grouping != Grouping::Covered,
                _ => true,
            };
            if by_place {
                self.group_of[place] = (self.generation, group);
            }
            return NONE;
        };
        let group = &mut self.groups[group as usize];
        if part.kind == Kind::Record {
            group.head = node;
        }
        std::mem::replace(&mut group.last, entry)
    }

    /// The matrix of a group: the rows with a wildcard, unless `own`, then its
    /// own, each the last first, as OCaml's lists have them. The rows of the
    /// group are marked when `marked`. One step a row.
    fn group_rows(&mut self, column: &Column, group: u32, own: bool, marked: bool) -> (u32, u32) {
        let Group { head, last } = self.groups[group as usize];
        self.place_labels(column.labels);
        let first = self.rows.len() as u32;
        let carries = !self.of_row.is_empty();
        for (mut entry, mark) in [
            (if own { NONE } else { column.wild }, 0),
            (last, if marked { MARKED } else { 0 }),
        ] {
            while entry != NONE {
                #[cfg(test)]
                steps::tick();
                let Entry {
                    node,
                    before,
                    row,
                    mut rest,
                } = self.entries[entry as usize];
                rest.len |= mark;
                let specialized = self.specialize(head, column.labels, node, rest);
                self.rows.push(specialized);
                if carries {
                    self.of_row.push(row);
                }
                entry = before;
            }
        }
        (first, self.rows.len() as u32)
    }

    /// `filter_extra` (775): the rows with a wildcard, in order. One step an
    /// entry.
    fn default_rows(&mut self, column: &Column) -> (u32, u32) {
        let first = self.rows.len() as u32;
        for at in column.entries.0..column.entries.1 {
            #[cfg(test)]
            steps::tick();
            let Entry { node, rest, .. } = self.entries[at as usize];
            if self.nodes[node as usize].kind == Kind::Any {
                self.rows.push(rest);
            }
        }
        (first, self.rows.len() as u32)
    }

    /// `simple_match` (570) for heads of one type: whether `node` matches what
    /// `head` does, `bounds` being those of an int. O(1).
    fn covers_head(&self, node: u32, head: u32, bounds: (i64, i64)) -> bool {
        let (p, q) = (&self.nodes[node as usize], &self.nodes[head as usize]);
        if p.kind == Kind::Any {
            return true;
        }
        if p.kind != q.kind {
            return false;
        }
        match p.kind {
            Kind::Any | Kind::Tuple | Kind::Record => true,
            Kind::Int => {
                let (lo, hi) = self.ranges[p.place as usize];
                lo <= bounds.0 && bounds.1 <= hi
            }
            Kind::String
            | Kind::Float
            | Kind::BigInt
            | Kind::Array
            | Kind::Construct
            | Kind::Extension
            | Kind::Variant => p.place == q.place,
            Kind::Or => unreachable!("an or-pattern is taken apart"),
        }
    }

    /// `filter_one` (759): the rows that match a head, in order. One step an
    /// entry.
    fn matching_rows(&mut self, column: &Column, head: u32, bounds: (i64, i64)) -> (u32, u32) {
        self.place_labels(column.labels);
        let first = self.rows.len() as u32;
        for at in column.entries.0..column.entries.1 {
            #[cfg(test)]
            steps::tick();
            let Entry { node, rest, .. } = self.entries[at as usize];
            if self.covers_head(node, head, bounds) {
                let row = self.specialize(head, column.labels, node, rest);
                self.rows.push(row);
            }
        }
        (first, self.rows.len() as u32)
    }

    /// `split_int_range` (152): the lower bounds, sorted, of all pieces but the
    /// first of `q` cut at the bounds of the column, on `cuts`. One step an
    /// entry when `q` is a range, and a sort.
    fn pieces(&mut self, column: &Column, q: u32) -> (u32, u32) {
        let first = self.cuts.len();
        let node = self.nodes[q as usize];
        if self.is_open(node) {
            let (lo, hi) = self.ranges[node.place as usize];
            for at in column.entries.0..column.entries.1 {
                #[cfg(test)]
                steps::tick();
                let other = self.nodes[self.entries[at as usize].node as usize];
                if other.kind == Kind::Int {
                    let (a, b) = self.ranges[other.place as usize];
                    if lo < a && a <= hi {
                        self.cuts.push(a);
                    }
                    if b < hi && lo <= b {
                        self.cuts.push(b + 1);
                    }
                }
            }
            self.cuts[first..].sort_unstable();
            let mut end = first;
            for at in first..self.cuts.len() {
                if end == first || self.cuts[end - 1] != self.cuts[at] {
                    self.cuts[end] = self.cuts[at];
                    end += 1;
                }
            }
            self.cuts.truncate(end);
        }
        (first as u32, self.cuts.len() as u32)
    }

    /// The bounds of piece `piece` of `q`, from `cuts.0` to `cuts.1`. O(1).
    fn piece(&self, q: u32, cuts: (u32, u32), piece: u32) -> (i64, i64) {
        let node = &self.nodes[q as usize];
        if node.kind != Kind::Int {
            return (0, 0);
        }
        let (lo, hi) = self.ranges[node.place as usize];
        (
            if piece == cuts.0 {
                lo
            } else {
                self.cuts[piece as usize - 1]
            },
            if piece == cuts.1 {
                hi
            } else {
                self.cuts[piece as usize] - 1
            },
        )
    }

    /// The heads of the groups have the generation in `group_of`. One step a
    /// group.
    fn mark_groups(&mut self, column: &Column) {
        self.next_generation();
        for group in column.groups.0..column.groups.1 {
            #[cfg(test)]
            steps::tick();
            let place = self.nodes[self.groups[group as usize].head as usize].place as usize;
            self.group_of[place] = (self.generation, group);
        }
    }

    fn is_grouped(&self, place: u32) -> bool {
        self.group_of
            .get(place as usize)
            .is_some_and(|&(generation, _)| generation == self.generation)
    }

    /// `full_match` (915) of a column with groups. O(1); of tags one step a
    /// group and one a field of the row.
    fn full(&mut self, types: &mut impl Types, column: &Column, closing: bool) -> bool {
        let node = self.nodes[self.groups[column.groups.0 as usize].head as usize];
        match node.kind {
            Kind::Construct => column.groups.1 - column.groups.0 == types.constructors(node.owner),
            Kind::Tuple | Kind::Record => true,
            Kind::Variant => {
                self.tags.clear();
                let RowIs { closed, fixed } = types.row(node, &mut self.tags);
                self.mark_groups(column);
                let as_closed = closing && !fixed;
                (as_closed || closed)
                    && self.tags.iter().all(|tag| {
                        #[cfg(test)]
                        steps::tick();
                        tag.absent || as_closed && tag.unmatched || self.is_grouped(tag.number)
                    })
            }
            Kind::Extension
            | Kind::Int
            | Kind::String
            | Kind::Float
            | Kind::BigInt
            | Kind::Array => false,
            Kind::Any | Kind::Or => unreachable!("the head of a group"),
        }
    }

    /// `has_instances` (1210). One step a pattern when a tag of the match is
    /// absent, else O(1).
    fn has_instances(&self, mut row: Row) -> bool {
        while self.any_empty && !row.is_empty() {
            #[cfg(test)]
            steps::tick();
            let (node, rest) = self.pop(row);
            if self.nodes[node as usize].flags & EMPTY != 0 {
                return false;
            }
            row = rest;
        }
        true
    }

    // ----- Whether a value is left -----

    /// `satisfiable pss qs` (1236): whether a value matches `qs` and none of
    /// the rows. Every branch of OCaml's function is another way to a yes, so
    /// what is left to try is a stack.
    ///
    /// The steps of the columns it opens: at worst exponential in the number
    /// of columns, as OCaml's.
    fn satisfiable(&mut self, types: &mut impl Types, rows: (u32, u32), qs: Row) -> bool {
        let base = self.searches.len();
        let start = self.mark();
        self.searches.push(Search {
            mark: start,
            kind: SearchKind::Ask { rows, qs },
        });
        let mut answer = false;
        while self.searches.len() > base && !answer {
            #[cfg(test)]
            steps::tick();
            let Some(Search { mark, kind }) = self.searches.pop() else {
                break;
            };
            self.cut(mark);
            match kind {
                SearchKind::Ask { rows, qs } => answer = self.search(types, rows, qs),
                SearchKind::Groups { column, next, qs } => {
                    if next + 1 < column.groups.1 {
                        self.searches.push(Search {
                            mark,
                            kind: SearchKind::Groups {
                                column,
                                next: next + 1,
                                qs,
                            },
                        });
                    }
                    let head = self.groups[next as usize].head;
                    if self.nodes[head as usize].flags & ABSENT == 0 {
                        let rows = self.group_rows(&column, next, false, false);
                        let qs = self.prepend(WILD, self.arity(head, column.labels), qs);
                        self.searches.push(Search {
                            mark: self.mark(),
                            kind: SearchKind::Ask { rows, qs },
                        });
                    }
                }
                SearchKind::Pieces {
                    column,
                    q,
                    cuts,
                    piece,
                    qs,
                } => {
                    if piece < cuts.1 {
                        let kind = SearchKind::Pieces {
                            column,
                            q,
                            cuts,
                            piece: piece + 1,
                            qs,
                        };
                        self.searches.push(Search { mark, kind });
                    }
                    let rows = self.matching_rows(&column, q, self.piece(q, cuts, piece));
                    let qs = self.specialize(q, column.labels, q, qs);
                    self.searches.push(Search {
                        mark: self.mark(),
                        kind: SearchKind::Ask { rows, qs },
                    });
                }
            }
        }
        self.searches.truncate(base);
        self.cut(start);
        answer
    }

    /// One question of [`Matrix::satisfiable`]: a yes, or what it comes down
    /// to is pushed. The steps of one column.
    fn search(&mut self, types: &mut impl Types, rows: (u32, u32), qs: Row) -> bool {
        if rows.0 == rows.1 {
            return self.has_instances(qs);
        }
        if qs.is_empty() {
            return false;
        }
        let (q, rest) = self.pop(qs);
        let node = self.nodes[q as usize];
        match node.kind {
            Kind::Or => {
                let sides = node.first as usize;
                let (left, right) = (self.lists[sides], self.lists[sides + 1]);
                let (left, right) = (self.cons(left, rest), self.cons(right, rest));
                let mark = self.mark();
                self.searches.push(Search {
                    mark,
                    kind: SearchKind::Ask { rows, qs: right },
                });
                self.searches.push(Search {
                    mark,
                    kind: SearchKind::Ask { rows, qs: left },
                });
            }
            Kind::Any => {
                let column = self.column(ANY, rows, Grouping::Equal);
                if !column.coherent {
                    return false;
                }
                let kind = if column.groups.0 < column.groups.1 && self.full(types, &column, false)
                {
                    SearchKind::Groups {
                        column,
                        next: column.groups.0,
                        qs: rest,
                    }
                } else {
                    SearchKind::Ask {
                        rows: self.default_rows(&column),
                        qs: rest,
                    }
                };
                self.searches.push(Search {
                    mark: self.mark(),
                    kind,
                });
            }
            _ if node.flags & ABSENT != 0 => {}
            _ => {
                let column = self.column(q, rows, Grouping::No);
                if !column.coherent {
                    return false;
                }
                let cuts = self.pieces(&column, q);
                let kind = SearchKind::Pieces {
                    column,
                    q,
                    cuts,
                    piece: cuts.0,
                    qs: rest,
                };
                self.searches.push(Search {
                    mark: self.mark(),
                    kind,
                });
            }
        }
        false
    }

    // ----- Which values are left -----

    /// `make_int_range` (133). O(1).
    fn int_node(&mut self, like: u32, lo: i64, hi: i64) -> u32 {
        let is_char =
            |value: i64| u32::try_from(value).is_ok_and(|value| char::from_u32(value).is_some());
        let like = self.nodes[like as usize];
        let flags = MADE
            | if is_char(lo) && is_char(hi) {
                like.flags & CHAR
            } else {
                0
            };
        self.ranges.push((lo, hi));
        self.node(Node {
            kind: Kind::Int,
            flags,
            len: 0,
            place: self.ranges.len() as u32 - 1,
            ..like
        })
    }

    /// `orify_many` (991): one or-pattern of `parts[from..]`, which are taken.
    /// One step a part.
    fn or_of_parts(&mut self, from: usize) -> u32 {
        let mut all = self.parts.pop().expect("a pattern");
        while self.parts.len() > from {
            #[cfg(test)]
            steps::tick();
            let left = self.parts.pop().expect("a pattern");
            let first = self.made.len() as u32;
            self.made.extend([left, all]);
            let source = self.nodes[left as usize].source;
            all = self.node(Node {
                kind: Kind::Or,
                flags: MADE,
                len: 2,
                place: 0,
                owner: NONE,
                first,
                source,
            });
        }
        all
    }

    /// A constructor or tag with `len` wildcards.
    fn made_head(&mut self, like: Node, place: u32, len: u32) -> u32 {
        let first = self.made.len() as u32;
        self.made.resize((first + len) as usize, ANY);
        self.node(Node {
            flags: MADE,
            len,
            place,
            first,
            ..like
        })
    }

    /// `build_other_constrs` (1044): the constructors no group has, those
    /// without arguments first (1038). Two steps a constructor of the type.
    fn other_constructors(&mut self, types: &mut impl Types, column: &Column) -> u32 {
        let like = self.nodes[self.groups[column.groups.0 as usize].head as usize];
        if like.kind != Kind::Construct {
            return ANY;
        }
        self.mark_groups(column);
        let from = self.parts.len();
        for constant in [true, false] {
            for position in 0..types.constructors(like.owner) {
                #[cfg(test)]
                steps::tick();
                let arity = types.arity(like.owner, position);
                if (arity == 0) == constant && !self.is_grouped(position) {
                    let node = self.made_head(like, position, arity);
                    self.parts.push(node);
                }
            }
        }
        self.or_of_parts(from)
    }

    /// `build_other` (1070): what no head of the column matches. `extended` is
    /// the declaration taken to have more constructors. The steps of a group
    /// and of a constructor or tag of the type.
    fn build_other(&mut self, types: &mut impl Types, column: &Column, extended: u32) -> u32 {
        let first = self.groups[column.groups.0 as usize].head;
        let like = self.nodes[first as usize];
        match like.kind {
            Kind::Extension => self.node(Node {
                kind: Kind::Any,
                flags: OTHER_EXTENSION,
                len: 0,
                ..like
            }),
            Kind::Construct if like.owner == extended => ANY,
            Kind::Construct => self.other_constructors(types, column),
            Kind::Variant => {
                self.tags.clear();
                types.row(like, &mut self.tags);
                self.mark_groups(column);
                let from = self.parts.len();
                for at in 0..self.tags.len() {
                    #[cfg(test)]
                    steps::tick();
                    let tag = self.tags[at];
                    if !tag.absent && !self.is_grouped(tag.number) {
                        let node = self.made_head(like, tag.number, u32::from(!tag.constant));
                        self.parts.push(node);
                    }
                }
                if self.parts.len() == from {
                    return self.made_head(like, SOME_OTHER_TAG, 0);
                }
                self.or_of_parts(from)
            }
            Kind::Int => self.other_int(first, column),
            Kind::String | Kind::Float | Kind::BigInt | Kind::Array => {
                let place = self.least_free(column, like.kind);
                let len = if like.kind == Kind::Array { place } else { 0 };
                self.made_head(like, place, len)
            }
            Kind::Any | Kind::Tuple | Kind::Record | Kind::Or => unreachable!("a head that is all"),
        }
    }

    /// The least int from 0 up that no range of the column has, else the
    /// greatest below 0 (1115-1147). Two sorts of the groups.
    fn other_int(&mut self, first: u32, column: &Column) -> u32 {
        let mut ranges = std::mem::take(&mut self.bounds);
        ranges.clear();
        for group in column.groups.0..column.groups.1 {
            #[cfg(test)]
            steps::tick();
            ranges.push(
                self.ranges[self.nodes[self.groups[group as usize].head as usize].place as usize],
            );
        }
        ranges.sort_unstable_by_key(|&(lo, _)| lo);
        let up = ranges.iter().fold(
            0,
            |at, &(lo, hi)| if lo <= at && at <= hi { hi + 1 } else { at },
        );
        if up <= i64::from(i32::MAX) {
            self.bounds = ranges;
            return self.int_node(first, up, up);
        }
        ranges.sort_unstable_by_key(|&(_, hi)| std::cmp::Reverse(hi));
        let down = ranges.iter().fold(
            -1,
            |at, &(lo, hi)| if lo <= at && at <= hi { lo - 1 } else { at },
        );
        self.bounds = ranges;
        if down < i64::from(i32::MIN) {
            ANY
        } else {
            self.int_node(first, down, down)
        }
    }

    /// The least number that is the measure of no group (`build_other_constant`,
    /// 1055, and 1171). It is at most their number: one step a group.
    fn least_free(&mut self, column: &Column, kind: Kind) -> u32 {
        self.next_generation();
        let groups = column.groups.1 - column.groups.0;
        if self.group_of.len() <= groups as usize {
            self.group_of.resize(groups as usize + 1, (0, 0));
        }
        for group in column.groups.0..column.groups.1 {
            #[cfg(test)]
            steps::tick();
            let place = self.nodes[self.groups[group as usize].head as usize].place;
            let measure = if kind == Kind::Array {
                place
            } else {
                self.measures[place as usize]
            };
            if measure <= groups {
                self.group_of[measure as usize].0 = self.generation;
            }
        }
        (0..groups)
            .find(|&at| !self.is_grouped(at))
            .unwrap_or(groups)
    }

    /// A list of one answer.
    fn one(&mut self, link: u32) -> Found {
        self.found.push((link, NONE));
        let at = self.found.len() as u32 - 1;
        Found {
            first: at,
            last: at,
        }
    }

    /// O(1).
    fn join(&mut self, left: Found, right: Found) -> Found {
        if left == NOTHING {
            return right;
        }
        if right == NOTHING {
            return left;
        }
        self.found[left.last as usize].1 = right.first;
        Found {
            first: left.first,
            last: right.last,
        }
    }

    /// `node` in front of an answer. O(1).
    fn link(&mut self, node: u32, count: u32, next: u32) -> u32 {
        if count == 0 {
            return next;
        }
        let link = match self.links.get(next as usize) {
            Some(link) if node == ANY && link.node == ANY => Link {
                count: link.count + count,
                ..*link
            },
            _ => Link { node, count, next },
        };
        self.links.push(link);
        self.links.len() as u32 - 1
    }

    /// `node` in front of every answer. One step an answer.
    fn front(&mut self, node: u32, found: Found) {
        let mut at = found.first;
        while at != NONE {
            #[cfg(test)]
            steps::tick();
            let (link, next) = self.found[at as usize];
            self.found[at as usize].0 = self.link(node, 1, link);
            at = next;
        }
    }

    /// `set_args` (752): the first patterns of every answer become the parts
    /// of `head`. One step a part of an answer; a record's fields are sorted.
    fn set_args(&mut self, head: u32, labels: (u32, u32), found: Found) {
        let arity = self.arity(head, labels);
        let like = self.nodes[head as usize];
        if arity == 0 {
            return self.front(head, found);
        }
        let mut at = found.first;
        while at != NONE {
            let (mut link, next) = self.found[at as usize];
            let first = self.made.len() as u32;
            self.fields.clear();
            let mut taken = 0;
            while taken < arity {
                #[cfg(test)]
                steps::tick();
                let Link { node, count, next } = self.links[link as usize];
                let some = count.min(arity - taken);
                for part in taken..taken + some {
                    if like.kind == Kind::Record {
                        self.fields
                            .push((self.lists[(labels.0 + part) as usize], node));
                    } else {
                        self.made.push(node);
                    }
                }
                taken += some;
                link = if some == count {
                    next
                } else {
                    self.link(node, count - some, next)
                };
            }
            self.fields
                .sort_unstable_by_key(|field| field.0 & !OPTIONAL);
            for field in 0..self.fields.len() {
                let (label, node) = self.fields[field];
                self.made.extend([label, node]);
            }
            let node = self.node(Node {
                flags: like.flags & DICT | MADE,
                len: arity,
                first,
                ..like
            });
            self.found[at as usize].0 = self.link(node, 1, link);
            at = next;
        }
    }

    /// `exhaust_gadt` (1417): a pattern of values that no row matches, or
    /// `None`. After [`LIMIT`] questions the answer to each more is "none".
    /// The rows are cases of one pattern.
    pub fn exhaust(&mut self, types: &mut impl Types, cases: &[u32], extended: u32) -> Option<u32> {
        let start = self.mark();
        let rows = self.case_rows(cases);
        let found = self.answers(types, Question::Exhaust { rows, columns: 1 }, extended);
        self.cut(start);
        self.or_of_answers(found)
    }

    /// `satisfiables pss qs` (1284): a pattern of the values of `case` that no
    /// row matches.
    pub fn left_of(&mut self, types: &mut impl Types, rows: &[u32], case: u32) -> Option<u32> {
        let start = self.mark();
        let rows = self.case_rows(rows);
        let qs = self.row_of(case);
        let found = self.answers(types, Question::Useful { rows, qs }, NONE);
        self.cut(start);
        self.or_of_answers(found)
    }

    fn case_rows(&mut self, cases: &[u32]) -> (u32, u32) {
        let first = self.rows.len() as u32;
        for &case in cases {
            let row = self.row_of(case);
            self.rows.push(row);
        }
        (first, self.rows.len() as u32)
    }

    fn or_of_answers(&mut self, found: Found) -> Option<u32> {
        let from = self.parts.len();
        let mut at = found.first;
        while at != NONE {
            let (link, next) = self.found[at as usize];
            self.parts.push(self.links[link as usize].node);
            at = next;
        }
        (self.parts.len() > from).then(|| self.or_of_parts(from))
    }

    /// The answers to a question, in OCaml's order. Its cost is that of the
    /// questions it comes down to, at most `LIMIT + 1` of
    /// `exhaust_gadt_aux`, and one step an answer it puts a pattern into.
    fn answers(&mut self, types: &mut impl Types, question: Question, extended: u32) -> Found {
        let base = self.witnesses.len();
        let mut count = 0;
        let mut question = question;
        loop {
            #[cfg(test)]
            steps::tick();
            question = match question {
                Question::Useful { rows, qs } => self.ask_useful(types, rows, qs),
                Question::Exhaust { rows, columns } => {
                    if count > LIMIT {
                        Question::Done(NOTHING)
                    } else {
                        count += 1;
                        self.ask_exhaust(types, rows, columns, extended)
                    }
                }
                Question::Done(found) => {
                    if self.witnesses.len() == base {
                        return found;
                    }
                    self.go_on(types, found, extended)
                }
            };
        }
    }

    fn wait(&mut self, found: Found, kind: WitnessKind) {
        self.witnesses.push(Witness {
            mark: self.mark(),
            found,
            kind,
        });
    }

    /// `satisfiables` up to its first recursive call.
    fn ask_useful(&mut self, types: &mut impl Types, rows: (u32, u32), qs: Row) -> Question {
        if rows.0 == rows.1 {
            if !self.has_instances(qs) {
                return Question::Done(NOTHING);
            }
            // The row as a chain, made from its end.
            let from = self.parts.len();
            let mut row = qs;
            while !row.is_empty() {
                #[cfg(test)]
                steps::tick();
                let (node, rest) = self.pop(row);
                self.parts.push(node);
                row = rest;
            }
            let mut link = NONE;
            while self.parts.len() > from {
                let node = self.parts.pop().expect("a pattern");
                link = self.link(node, 1, link);
            }
            return Question::Done(self.one(link));
        }
        if qs.is_empty() {
            return Question::Done(NOTHING);
        }
        let (q, rest) = self.pop(qs);
        let node = self.nodes[q as usize];
        match node.kind {
            Kind::Or => {
                let sides = node.first as usize;
                let (left, right) = (self.lists[sides], self.lists[sides + 1]);
                let (left, right) = (self.cons(left, rest), self.cons(right, rest));
                self.wait(NOTHING, WitnessKind::Second { rows, qs: right });
                Question::Useful { rows, qs: left }
            }
            Kind::Any => {
                let column = self.column(ANY, rows, Grouping::Equal);
                if !column.coherent {
                    return Question::Done(NOTHING);
                }
                let grouped = column.groups.0 < column.groups.1;
                if grouped && self.full(types, &column, false) {
                    return self.useful_group(column, rest, column.groups.0, NOTHING);
                }
                if grouped
                    && matches!(
                        self.nodes[column.head as usize].kind,
                        Kind::Construct | Kind::Extension
                    )
                {
                    let other = self.other_constructors(types, &column);
                    self.wait(
                        NOTHING,
                        WitnessKind::Wild {
                            column,
                            qs: rest,
                            other,
                        },
                    );
                } else {
                    self.wait(NOTHING, WitnessKind::Front(ANY));
                }
                Question::Useful {
                    rows: self.default_rows(&column),
                    qs: rest,
                }
            }
            _ if node.flags & ABSENT != 0 => Question::Done(NOTHING),
            _ => {
                let column = self.column(q, rows, Grouping::No);
                if !column.coherent {
                    return Question::Done(NOTHING);
                }
                let cuts = self.pieces(&column, q);
                self.useful_piece(column, q, cuts, cuts.0, rest, NOTHING)
            }
        }
    }

    /// The next group from `next` on that a value can have is asked.
    fn useful_group(&mut self, column: Column, qs: Row, next: u32, found: Found) -> Question {
        for next in next..column.groups.1 {
            let head = self.groups[next as usize].head;
            if self.nodes[head as usize].flags & ABSENT == 0 {
                self.wait(found, WitnessKind::Groups { column, qs, next });
                let rows = self.group_rows(&column, next, false, false);
                let qs = self.prepend(WILD, self.arity(head, column.labels), qs);
                return Question::Useful { rows, qs };
            }
        }
        Question::Done(found)
    }

    fn useful_piece(
        &mut self,
        column: Column,
        q: u32,
        cuts: (u32, u32),
        piece: u32,
        qs: Row,
        found: Found,
    ) -> Question {
        if piece > cuts.1 {
            return Question::Done(found);
        }
        self.wait(
            found,
            WitnessKind::Pieces {
                column,
                q,
                cuts,
                piece,
                qs,
            },
        );
        let rows = self.matching_rows(&column, q, self.piece(q, cuts, piece));
        let qs = self.specialize(q, column.labels, q, qs);
        Question::Useful { rows, qs }
    }

    /// `exhaust_gadt_aux` (1347) up to its first recursive call.
    fn ask_exhaust(
        &mut self,
        types: &mut impl Types,
        rows: (u32, u32),
        columns: u32,
        extended: u32,
    ) -> Question {
        if rows.0 == rows.1 {
            let link = self.link(ANY, columns, NONE);
            return Question::Done(self.one(link));
        }
        if columns == 0 {
            return Question::Done(NOTHING);
        }
        let column = self.column(ANY, rows, Grouping::Equal);
        if !column.coherent {
            return Question::Done(NOTHING);
        }
        if column.groups.0 == column.groups.1 {
            self.wait(NOTHING, WitnessKind::Front(ANY));
            return Question::Exhaust {
                rows: self.default_rows(&column),
                columns: columns - 1,
            };
        }
        self.exhaust_group(types, column, columns, column.groups.1, NOTHING, extended)
    }

    /// The groups before `end` are asked from the last to the first: OCaml
    /// evaluates `rappend (f x) (try_many_gadt f rest)` (1335) from the
    /// right, which decides what the limit leaves out. Then the default.
    fn exhaust_group(
        &mut self,
        types: &mut impl Types,
        column: Column,
        columns: u32,
        end: u32,
        found: Found,
        extended: u32,
    ) -> Question {
        for next in (column.groups.0..end).rev() {
            let head = self.groups[next as usize].head;
            if self.nodes[head as usize].flags & ABSENT == 0 {
                self.wait(
                    found,
                    WitnessKind::Specialized {
                        column,
                        columns,
                        next,
                    },
                );
                let rows = self.group_rows(&column, next, false, false);
                return Question::Exhaust {
                    rows,
                    columns: self.arity(head, column.labels) + columns - 1,
                };
            }
        }
        // `should_extend` (954).
        let node = self.nodes[self.groups[column.groups.0 as usize].head as usize];
        let extends = node.kind == Kind::Construct && node.owner == extended;
        if !extends && self.full(types, &column, false) {
            return Question::Done(found);
        }
        self.wait(found, WitnessKind::Default { column });
        Question::Exhaust {
            rows: self.default_rows(&column),
            columns: columns - 1,
        }
    }

    /// What waits on top goes on with its answers.
    fn go_on(&mut self, types: &mut impl Types, answers: Found, extended: u32) -> Question {
        let Witness { mark, found, kind } = self.witnesses.pop().expect("a question waits");
        self.cut(mark);
        match kind {
            WitnessKind::Second { rows, qs } => {
                self.wait(answers, WitnessKind::Join);
                Question::Useful { rows, qs }
            }
            WitnessKind::Join => Question::Done(self.join(found, answers)),
            WitnessKind::Front(node) => {
                self.front(node, answers);
                Question::Done(answers)
            }
            WitnessKind::Wild { column, qs, other } => {
                self.front(other, answers);
                self.useful_group(column, qs, column.groups.0, answers)
            }
            WitnessKind::Groups { column, qs, next } => {
                self.set_args(self.groups[next as usize].head, column.labels, answers);
                let found = self.join(found, answers);
                self.useful_group(column, qs, next + 1, found)
            }
            WitnessKind::Pieces {
                column,
                q,
                cuts,
                piece,
                qs,
            } => {
                let head = if cuts.0 < cuts.1 && answers != NOTHING {
                    let (lo, hi) = self.piece(q, cuts, piece);
                    self.int_node(q, lo, hi)
                } else {
                    column.head
                };
                self.set_args(head, column.labels, answers);
                let found = self.join(found, answers);
                self.useful_piece(column, q, cuts, piece + 1, qs, found)
            }
            WitnessKind::Specialized {
                column,
                columns,
                next,
            } => {
                self.set_args(self.groups[next as usize].head, column.labels, answers);
                let found = self.join(answers, found);
                self.exhaust_group(types, column, columns, next, found, extended)
            }
            WitnessKind::Default { column } => {
                if answers != NOTHING {
                    let other = self.build_other(types, &column, extended);
                    self.front(other, answers);
                }
                Question::Done(self.join(found, answers))
            }
        }
    }

    // ----- Closing polymorphic variants -----

    /// `pressure_variants` (1468, 1808): close the rows of tags that the
    /// cases show to be complete. The last column OCaml adds is
    /// [`MARKED`]. Exponential at worst, as OCaml's.
    pub fn pressure(&mut self, types: &mut impl Types, cases: &[u32]) {
        let start = self.mark();
        let rows = self.case_rows(cases);
        self.press(types, rows, 1, true);
        self.cut(start);
    }

    fn press(&mut self, types: &mut impl Types, rows: (u32, u32), columns: u32, closing: bool) {
        let mut asked = Some(Pressed {
            rows,
            columns,
            closing,
        });
        let mut answer = true;
        loop {
            #[cfg(test)]
            steps::tick();
            if let Some(question) = asked.take() {
                match self.ask_pressure(types, question) {
                    Pressing::Is(known) => answer = known,
                    Pressing::Ask(next) => {
                        asked = Some(next);
                        continue;
                    }
                    Pressing::Groups => answer = true,
                }
            }
            let Some(mut frame) = self.pressures.pop() else {
                return;
            };
            self.cut(frame.mark);
            let Pressure {
                column,
                columns,
                next,
                ..
            } = frame;
            let first = self.nodes[self.groups[column.groups.0 as usize].head as usize];
            if frame.then == Then::Close {
                if !answer {
                    types.close(first);
                }
                answer = frame.ok;
                continue;
            }
            frame.ok &= answer;
            if next < column.groups.1 {
                frame.next += 1;
                self.pressures.push(frame);
                let rows = self.group_rows(&column, next, false, frame.marked);
                let columns =
                    self.arity(self.groups[next as usize].head, column.labels) + columns - 1;
                asked = Some(Pressed {
                    rows,
                    columns,
                    closing: frame.closing,
                });
                continue;
            }
            answer = frame.ok;
            if frame.then == Then::AskDefault && first.kind == Kind::Variant {
                self.tags.clear();
                if !types.row(first, &mut self.tags).fixed {
                    frame.then = Then::Close;
                    self.pressures.push(frame);
                    asked = Some(Pressed {
                        rows: self.default_rows(&column),
                        columns: columns - 1,
                        closing: false,
                    });
                }
            }
        }
    }

    fn ask_pressure(
        &mut self,
        types: &mut impl Types,
        Pressed {
            rows,
            columns,
            closing,
        }: Pressed,
    ) -> Pressing {
        if rows.0 == rows.1 {
            return Pressing::Is(false);
        }
        if columns == 0 {
            // OCaml's last column: a marked row has a constant there, which
            // completes nothing, so without `closing` the others count.
            let mut rows = self.rows[rows.0 as usize..rows.1 as usize].iter();
            return Pressing::Is(closing || rows.any(|row| row.len & MARKED == 0));
        }
        let column = self.column(ANY, rows, Grouping::Equal);
        if !column.coherent {
            return Pressing::Is(true);
        }
        let complete = column.groups.0 < column.groups.1 && self.full(types, &column, !closing);
        if column.groups.0 == column.groups.1 || !complete && !closing {
            return Pressing::Ask(Pressed {
                rows: self.default_rows(&column),
                columns: columns - 1,
                closing,
            });
        }
        let marked = !complete && !self.full(types, &column, true);
        let then = if complete {
            Then::Nothing
        } else {
            Then::AskDefault
        };
        let mark = self.mark();
        self.pressures.push(Pressure {
            mark,
            column,
            columns,
            next: column.groups.0,
            closing,
            marked,
            ok: true,
            then,
        });
        Pressing::Groups
    }

    // ----- Which side of an or-pattern is of use -----

    /// `every_satisfiables` (1645) of `case` against `rows`: whether it has a
    /// use, and the sides of its or-patterns that have none.
    ///
    /// The steps of the columns, of two questions a side, and of
    /// [`Matrix::compare_sides`].
    fn use_of(&mut self, types: &mut impl Types, rows: &[u32], case: u32) -> Use {
        if self.any_or {
            self.compare_sides(types, case);
        }
        let start = self.mark();
        let first = self.use_rows.len() as u32;
        for &row in rows {
            let active = self.row_of(row);
            self.use_rows.push(UseRow {
                active,
                no_ors: NONE,
                ors: NONE,
            });
        }
        let rows = (first, self.use_rows.len() as u32);
        let mut asked = Some((
            rows,
            UseRow {
                active: self.row_of(case),
                no_ors: NONE,
                ors: NONE,
            },
        ));
        let mut answer = Use::Used;
        loop {
            #[cfg(test)]
            steps::tick();
            if let Some((rows, qs)) = asked.take() {
                match self.ask_use(types, rows, qs) {
                    Asked::Is(known) => answer = known,
                    Asked::More(rows, qs) => {
                        asked = Some((rows, qs));
                        continue;
                    }
                }
            }
            let Some(UseFrame {
                mark,
                use_rows,
                kind,
            }) = self.uses.pop()
            else {
                break;
            };
            self.cut(mark);
            self.use_rows.truncate(use_rows as usize);
            match kind {
                UseKind::Elements {
                    rows,
                    qs,
                    next,
                    sofar,
                } => {
                    answer = self.together(sofar, answer);
                    if answer != Use::Unused && next > 0 {
                        asked = Some(self.element(rows, qs, next - 1, answer));
                    }
                }
                UseKind::First { rows, qs, or } => {
                    self.wait_use(UseKind::Second { first: answer, or });
                    let sides = self.sides(or);
                    let right = UseRow {
                        active: self.row_of(sides.1),
                        ..qs
                    };
                    if self.nodes[or as usize].place == 0 {
                        asked = Some((rows, right));
                        continue;
                    }
                    let first = self.use_rows.len() as u32;
                    let left = UseRow {
                        active: self.row_of(sides.0),
                        ..qs
                    };
                    self.use_rows.push(left);
                    self.use_rows
                        .extend_from_within(rows.0 as usize..rows.1 as usize);
                    asked = Some(((first, self.use_rows.len() as u32), right));
                }
                UseKind::Second { first, or } => answer = self.both(first, answer, or),
                UseKind::Pieces {
                    rows,
                    qs,
                    column,
                    q,
                    cuts,
                    piece,
                    sofar,
                } => {
                    let sofar = self.pieces_together(sofar, answer);
                    answer = sofar;
                    if piece < cuts.1 {
                        asked = Some(self.use_piece(rows, qs, column, q, cuts, piece + 1, sofar));
                    }
                }
            }
        }
        self.use_rows.truncate(first as usize);
        self.cut(start);
        answer
    }

    fn wait_use(&mut self, kind: UseKind) {
        self.uses.push(UseFrame {
            mark: self.mark(),
            use_rows: self.use_rows.len() as u32,
            kind,
        });
    }

    /// `every_satisfiables` up to its first recursive call. The steps of the
    /// first column.
    fn ask_use(&mut self, types: &mut impl Types, rows: (u32, u32), qs: UseRow) -> Asked {
        if qs.active.is_empty() {
            if qs.ors != NONE {
                let mut elements = 0;
                let mut at = qs.ors;
                while at != NONE {
                    elements += 1;
                    at = self.kept[at as usize].1;
                }
                let (rows, qs) = self.element(rows, qs, elements - 1, Use::Used);
                return Asked::More(rows, qs);
            }
            let first = self.rows.len() as u32;
            for at in rows.0..rows.1 {
                let row = self.vector(self.use_rows[at as usize].no_ors);
                self.rows.push(row);
            }
            let rows = (first, self.rows.len() as u32);
            let qs = self.vector(qs.no_ors);
            return Asked::Is(if self.satisfiable(types, rows, qs) {
                Use::Used
            } else {
                Use::Unused
            });
        }
        let (q, rest) = self.pop(qs.active);
        let node = self.nodes[q as usize];
        let real = node.kind == Kind::Or && node.flags & GENERATED == 0;
        if node.kind == Kind::Any || node.kind == Kind::Or {
            // `remove`, `push_or` and `push_no_or`.
            let drops = node.kind == Kind::Any
                && (rows.0..rows.1).all(|at| {
                    #[cfg(test)]
                    steps::tick();
                    let head = self.pop(self.use_rows[at as usize].active).0;
                    self.nodes[head as usize].kind == Kind::Any
                });
            let first = self.use_rows.len() as u32;
            for at in rows.0..rows.1 {
                #[cfg(test)]
                steps::tick();
                let row = self.use_rows[at as usize];
                let row = self.set_column_aside(row, drops, real);
                self.use_rows.push(row);
            }
            let rows = (first, self.use_rows.len() as u32);
            return Asked::More(rows, self.set_column_aside(qs, drops, real));
        }
        if node.flags & ABSENT != 0 {
            return Asked::Is(Use::Unused);
        }
        let first = self.rows.len() as u32;
        for at in rows.0..rows.1 {
            self.rows.push(self.use_rows[at as usize].active);
        }
        let column = self.column(q, (first, self.rows.len() as u32), Grouping::No);
        if !column.coherent {
            return Asked::Is(Use::Unused);
        }
        let cuts = self.pieces(&column, q);
        // The rows of the column are those of `rows`, from `first` on.
        let rows = (rows.0, first);
        let qs = UseRow { active: rest, ..qs };
        if cuts.0 == cuts.1 {
            let (rows, qs) = self.use_rows_of_piece(rows, qs, &column, q, cuts, cuts.0);
            return Asked::More(rows, qs);
        }
        let (rows, qs) = self.use_piece(rows, qs, column, q, cuts, cuts.0, Use::Unused);
        Asked::More(rows, qs)
    }

    /// The first pattern is dropped, or kept on one of the two lists. O(1).
    fn set_column_aside(&mut self, row: UseRow, drops: bool, real: bool) -> UseRow {
        let (head, active) = self.pop(row.active);
        if drops {
            return UseRow { active, ..row };
        }
        let list = if real { row.ors } else { row.no_ors };
        self.kept.push((head, list));
        let list = self.kept.len() as u32 - 1;
        if real {
            UseRow {
                active,
                ors: list,
                ..row
            }
        } else {
            UseRow {
                active,
                no_ors: list,
                ..row
            }
        }
    }

    /// `make_vector` (1650): what was set aside, in the order it was. One
    /// step a pattern.
    fn vector(&mut self, mut list: u32) -> Row {
        let at = self.lists.len();
        while list != NONE {
            #[cfg(test)]
            steps::tick();
            let (node, next) = self.kept[list as usize];
            self.lists.push(node);
            list = next;
        }
        self.lists[at..].reverse();
        self.prepend(
            at as u32,
            (self.lists.len() - at) as u32,
            Row {
                at: WILD,
                len: 0,
                next: NONE,
            },
        )
    }

    /// `extract_elements` and `extract_columns` (1605, 1622) for or-pattern
    /// `element`, counted from the last set aside, and the first question of
    /// `every_both` (1724) about it. One step an or-pattern of every row.
    fn element(
        &mut self,
        rows: (u32, u32),
        qs: UseRow,
        element: u32,
        sofar: Use,
    ) -> ((u32, u32), UseRow) {
        self.wait_use(UseKind::Elements {
            rows,
            qs,
            next: element,
            sofar,
        });
        let first = self.use_rows.len() as u32;
        // `transpose` turns the rows round.
        for at in (rows.0..rows.1).rev() {
            let row = self.take_element(self.use_rows[at as usize], element);
            self.use_rows.push(row);
        }
        let rows = (first, self.use_rows.len() as u32);
        let qs = self.take_element(qs, element);
        let or = self.pop(qs.active).0;
        self.wait_use(UseKind::First { rows, qs, or });
        let left = self.sides(or).0;
        (
            rows,
            UseRow {
                active: self.row_of(left),
                ..qs
            },
        )
    }

    fn sides(&self, or: u32) -> (u32, u32) {
        let first = self.nodes[or as usize].first as usize;
        (self.lists[first], self.lists[first + 1])
    }

    fn take_element(&mut self, row: UseRow, element: u32) -> UseRow {
        let from = self.parts.len();
        let mut at = row.ors;
        while at != NONE {
            #[cfg(test)]
            steps::tick();
            let (node, next) = self.kept[at as usize];
            self.parts.push(node);
            at = next;
        }
        let taken = self.parts.remove(from + element as usize);
        let mut no_ors = row.no_ors;
        while self.parts.len() > from {
            let node = self.parts.pop().expect("a pattern");
            self.kept.push((node, no_ors));
            no_ors = self.kept.len() as u32 - 1;
        }
        UseRow {
            active: self.row_of(taken),
            no_ors,
            ors: NONE,
        }
    }

    /// A piece of a range is asked about.
    #[allow(clippy::too_many_arguments)]
    fn use_piece(
        &mut self,
        rows: (u32, u32),
        qs: UseRow,
        column: Column,
        q: u32,
        cuts: (u32, u32),
        piece: u32,
        sofar: Use,
    ) -> ((u32, u32), UseRow) {
        self.wait_use(UseKind::Pieces {
            rows,
            qs,
            column,
            q,
            cuts,
            piece,
            sofar,
        });
        self.use_rows_of_piece(rows, qs, &column, q, cuts, piece)
    }

    /// `filter_one` (1572) on rows with columns set aside: `rows.0` is their
    /// first, `rows.1` the first row of the column. One step an entry.
    fn use_rows_of_piece(
        &mut self,
        rows: (u32, u32),
        qs: UseRow,
        column: &Column,
        q: u32,
        cuts: (u32, u32),
        piece: u32,
    ) -> ((u32, u32), UseRow) {
        let bounds = self.piece(q, cuts, piece);
        self.place_labels(column.labels);
        let first = self.use_rows.len() as u32;
        for at in column.entries.0..column.entries.1 {
            #[cfg(test)]
            steps::tick();
            let Entry {
                node, row, rest, ..
            } = self.entries[at as usize];
            if self.covers_head(node, q, bounds) {
                let active = self.specialize(q, column.labels, node, rest);
                let row = self.use_rows[(rows.0 + row - rows.1) as usize];
                self.use_rows.push(UseRow { active, ..row });
            }
        }
        let active = self.specialize(q, column.labels, q, qs.active);
        ((first, self.use_rows.len() as u32), UseRow { active, ..qs })
    }

    /// `union_res` (1572). O(1).
    fn together(&mut self, left: Use, right: Use) -> Use {
        match (left, right) {
            (Use::Unused, _) | (_, Use::Unused) => Use::Unused,
            (Use::Used, other) | (other, Use::Used) => other,
            (Use::Partly(left), Use::Partly(right)) => Use::Partly(self.join(left, right)),
        }
    }

    /// What `every_both` makes of its two answers. O(1).
    fn both(&mut self, left: Use, right: Use, or: u32) -> Use {
        let left_out = match left {
            Use::Unused => self.one(2 * or),
            Use::Used => NOTHING,
            Use::Partly(found) => found,
        };
        let right_out = match right {
            Use::Unused => self.one(2 * or + 1),
            Use::Used => NOTHING,
            Use::Partly(found) => found,
        };
        match (left, right) {
            (Use::Unused, Use::Unused) => Use::Unused,
            (Use::Used, Use::Used) => Use::Used,
            _ => Use::Partly(self.join(left_out, right_out)),
        }
    }

    /// `pieces_res` (1585), a piece at a time: `Unused` is where it starts.
    /// The first answer's sides times the second's.
    fn pieces_together(&mut self, sofar: Use, piece: Use) -> Use {
        match (sofar, piece) {
            (Use::Unused, other) | (other, Use::Unused) => other,
            (Use::Used, _) | (_, Use::Used) => Use::Used,
            (Use::Partly(left), Use::Partly(right)) => {
                let mut kept = NOTHING;
                let mut at = left.first;
                while at != NONE {
                    let (node, next) = self.found[at as usize];
                    let mut other = right.first;
                    while other != NONE && self.found[other as usize].0 != node {
                        #[cfg(test)]
                        steps::tick();
                        other = self.found[other as usize].1;
                    }
                    if other != NONE {
                        let one = self.one(node);
                        kept = self.join(kept, one);
                    }
                    at = next;
                }
                Use::Partly(kept)
            }
        }
    }

    // ----- Two patterns -----

    /// `compat` (484) or `le_pat` (1743). One step a pair of patterns that
    /// face each other; for `le_pat` where one of them is an or-pattern, or
    /// only the second a wildcard, those of [`Matrix::satisfiable`].
    fn relate(&mut self, types: &mut impl Types, relation: Relation, p: u32, q: u32) -> bool {
        let base = self.relations.len();
        let mut pair = (p, q);
        'pairs: loop {
            #[cfg(test)]
            steps::tick();
            let first = self.pairs.len() as u32;
            let related = self.related(types, relation, pair);
            let value = match related {
                Related::Is(value) => value,
                Related::All | Related::Either => {
                    let all = matches!(related, Related::All);
                    self.relations.push(Relating {
                        first,
                        next: first,
                        all,
                    });
                    all
                }
            };
            while self.relations.len() > base {
                let frame = self.relations.last_mut().expect("a frame");
                let Relating { first, next, all } = *frame;
                let left = self.pairs.len() as u32 - next;
                if value == all && left > 0 {
                    pair = self.pairs[next as usize];
                    frame.next += 1;
                    if left > 1 {
                        continue 'pairs;
                    }
                    // The answer to the last pair is the frame's.
                    self.relations.pop();
                    self.pairs.truncate(first as usize);
                    continue 'pairs;
                }
                self.relations.pop();
                self.pairs.truncate(first as usize);
            }
            return value;
        }
    }

    /// What a pair comes down to: pairs on `pairs`, or an answer.
    fn related(
        &mut self,
        types: &mut impl Types,
        relation: Relation,
        (p, q): (u32, u32),
    ) -> Related {
        let (left, right) = (self.nodes[p as usize], self.nodes[q as usize]);
        let covers = relation == Relation::Covers;
        if left.kind == Kind::Any || right.kind == Kind::Any && !covers {
            return Related::Is(true);
        }
        let either = left.kind == Kind::Or || right.kind == Kind::Or || right.kind == Kind::Any;
        if either && covers {
            let start = self.mark();
            let rows = self.case_rows(&[p]);
            let qs = self.row_of(q);
            let left = self.satisfiable(types, rows, qs);
            self.cut(start);
            return Related::Is(!left);
        }
        if either {
            let (or, swap) = if left.kind == Kind::Or {
                (left, false)
            } else {
                (right, true)
            };
            for side in 0..2 {
                let side = self.lists[(or.first + side) as usize];
                self.pairs.push(if swap { (p, side) } else { (side, q) });
            }
            return Related::Either;
        }
        match (left.kind, right.kind) {
            (Kind::Int, Kind::Int) => {
                let ((lo1, hi1), (lo2, hi2)) = (
                    self.ranges[left.place as usize],
                    self.ranges[right.place as usize],
                );
                Related::Is(if covers {
                    lo1 <= lo2 && hi2 <= hi1
                } else {
                    lo1 <= hi2 && lo2 <= hi1
                })
            }
            (Kind::Record, Kind::Record) => {
                // `records_args` (460): a label only one side has faces `_`.
                let mut to = 0;
                for at in 0..left.len {
                    let label = |node: Node, at: u32| {
                        self.lists[(node.first + 2 * at) as usize] & !OPTIONAL
                    };
                    let pattern =
                        |node: Node, at: u32| self.lists[(node.first + 2 * at) as usize + 1];
                    while to < right.len && label(right, to) < label(left, at) {
                        #[cfg(test)]
                        steps::tick();
                        to += 1;
                    }
                    #[cfg(test)]
                    steps::tick();
                    let same = to < right.len && label(right, to) == label(left, at);
                    let pair = (
                        pattern(left, at),
                        if same { pattern(right, to) } else { ANY },
                    );
                    self.pairs.push(pair);
                }
                Related::All
            }
            (kind, other) if kind == other => {
                if left.place != right.place || left.owner != right.owner || left.len != right.len {
                    return Related::Is(false);
                }
                for part in 0..left.len {
                    #[cfg(test)]
                    steps::tick();
                    let pair = (
                        self.lists[(left.first + part) as usize],
                        self.lists[(right.first + part) as usize],
                    );
                    self.pairs.push(pair);
                }
                Related::All
            }
            // `_, _` (1767) of two types: no value is left. Not of two
            // constants.
            _ => Related::Is(covers && !(is_constant(left.kind) && is_constant(right.kind))),
        }
    }

    // ----- Which cases are compared -----

    /// The cases in classes: a case has another head than every case it is not
    /// compared with, at a place where neither has a wildcard, an or-pattern or
    /// a range, and up to which their heads are equal.
    ///
    /// A class is split at the first column in which its cases differ; one
    /// that has a wildcard there stays above the split. So a case is compared
    /// with the cases of its own class and with those that stay above it: the
    /// cost of the comparisons is the pairs of which one covers part of the
    /// other, and those with a wildcard before the head in which they differ.
    /// This costs the steps of each case's columns, once.
    ///
    /// Only a case that `counts` is one another is compared with. One that does
    /// not, for its guard, has a class and is in no list, so it costs the cases
    /// after it nothing (`do_rec`, 2485).
    pub fn classify(&mut self, cases: &[u32], counts: impl Fn(usize) -> bool) {
        self.classes.all.clear();
        self.classes.order.clear();
        self.classes.of.clear();
        self.classes.of.resize(cases.len(), NONE);
        self.classes.covered.clear();
        self.classes.covered.resize(cases.len(), false);
        self.classes.counting.clear();
        self.classes
            .counting
            .extend((0..cases.len() as u32).filter(|&case| counts(case as usize)));
        self.rank.resize(self.rank.len().max(cases.len()), (0, 0));
        debug_assert!(self.rows.is_empty());
        let start = self.mark();
        let rows = self.case_rows(cases);
        self.of_row.extend(0..cases.len() as u32);
        let mut asked = Some((rows, NONE));
        loop {
            #[cfg(test)]
            steps::tick();
            if let Some((rows, up)) = asked.take() {
                if rows.1 - rows.0 < 2 || self.rows[rows.0 as usize].is_empty() {
                    self.class(rows, up, &counts);
                    continue;
                }
                let column = self.column(ANY, rows, Grouping::Whole);
                if !column.coherent {
                    self.class(rows, up, &counts);
                    continue;
                }
                self.carry(&column);
                let groups = column.groups.1 - column.groups.0;
                if groups == 0 {
                    asked = Some((self.all_rows(&column), up));
                } else if groups == 1 && column.wild == NONE {
                    asked = Some((self.group_rows(&column, column.groups.0, true, false), up));
                } else {
                    let class = if column.wild == NONE {
                        NONE
                    } else {
                        self.class_of_wild(&column, up, &counts)
                    };
                    // Not a class of which no case counts.
                    let up = match self.classes.all.get(class as usize) {
                        Some(wild) if wild.first < wild.own => class,
                        _ => up,
                    };
                    self.splits.push(Split {
                        mark: self.mark(),
                        column,
                        next: column.groups.0,
                        class,
                        up,
                    });
                }
                continue;
            }
            let Some(split) = self.splits.last_mut() else {
                break;
            };
            let Split {
                mark,
                column,
                next,
                class,
                up,
            } = *split;
            if next < column.groups.1 {
                split.next += 1;
                self.cut(mark);
                asked = Some((self.group_rows(&column, next, true, false), up));
            } else {
                self.splits.pop();
                if class != NONE {
                    self.classes.all[class as usize].end = self.classes.order.len() as u32;
                }
            }
        }
        self.cut(start);
    }

    /// A class of rows that are not split. One step a row.
    fn class(&mut self, rows: (u32, u32), up: u32, counts: &impl Fn(usize) -> bool) {
        let first = self.classes.order.len() as u32;
        for row in rows.0..rows.1 {
            #[cfg(test)]
            steps::tick();
            let case = self.of_row[row as usize];
            self.classes.of[case as usize] = self.classes.all.len() as u32;
            if counts(case as usize) {
                self.classes.order.push(case);
            }
        }
        let end = self.classes.order.len() as u32;
        self.classes.all.push(Class {
            up,
            first,
            own: end,
            end,
        });
    }

    /// The class of the cases with a wildcard in a column. One step each.
    fn class_of_wild(&mut self, column: &Column, up: u32, counts: &impl Fn(usize) -> bool) -> u32 {
        let class = self.classes.all.len() as u32;
        let first = self.classes.order.len() as u32;
        let mut at = column.wild;
        while at != NONE {
            #[cfg(test)]
            steps::tick();
            let Entry {
                before, row: case, ..
            } = self.entries[at as usize];
            self.classes.of[case as usize] = class;
            if counts(case as usize) {
                self.classes.order.push(case);
            }
            at = before;
        }
        let end = self.classes.order.len() as u32;
        self.classes.all.push(Class {
            up,
            first,
            own: end,
            end,
        });
        class
    }

    /// Every entry has what its row carries. One step an entry.
    fn carry(&mut self, column: &Column) {
        for at in column.entries.0..column.entries.1 {
            #[cfg(test)]
            steps::tick();
            let row = self.entries[at as usize].row;
            self.entries[at as usize].row = self.of_row[row as usize];
        }
    }

    /// The rest of every row of a column of wildcards. One step an entry.
    fn all_rows(&mut self, column: &Column) -> (u32, u32) {
        let first = self.rows.len() as u32;
        for at in column.entries.0..column.entries.1 {
            #[cfg(test)]
            steps::tick();
            let Entry { row, rest, .. } = self.entries[at as usize];
            self.rows.push(rest);
            self.of_row.push(row);
        }
        (first, self.rows.len() as u32)
    }

    /// Whether the two sides of each or-pattern of `case` are compatible
    /// (`every_both`, 1728), in its `place`.
    ///
    /// The sides of `A | B | C ..` are put in classes as the cases of a match
    /// are, so that one is compared with those that can be compatible: OCaml asks
    /// every pair of sides. The sides of the shorter part of an or-pattern ask
    /// those of the longer.
    ///
    /// One step a pattern of the case, the steps of [`Matrix::classify`], and
    /// those of the pairs asked, up to the first that is compatible.
    fn compare_sides(&mut self, types: &mut impl Types, case: u32) {
        self.unvisited.push(case);
        while let Some(pattern) = self.unvisited.pop() {
            #[cfg(test)]
            steps::tick();
            let Node {
                kind, len, first, ..
            } = self.nodes[pattern as usize];
            if kind != Kind::Or {
                let words = if kind == Kind::Record { 2 } else { 1 };
                for part in 0..len {
                    let part = self.lists[(first + words * part + words - 1) as usize];
                    if self.nodes[part as usize].len > 0 {
                        self.unvisited.push(part);
                    }
                }
                continue;
            }
            self.take_sides(pattern);
            let sides = std::mem::take(&mut self.sides);
            // Two sides are one pair.
            let many = sides.len() > 2;
            if many {
                std::mem::swap(&mut self.classes, &mut self.side_classes);
                self.classify(&sides, |_| true);
            }
            for at in 0..self.or_sides.len() {
                let or = self.or_sides[at];
                let compatible = if many {
                    self.are_compatible(types, &sides, or)
                } else {
                    self.relate(types, Relation::Compatible, sides[0], sides[1])
                };
                self.nodes[or.or as usize].place = u32::from(compatible);
            }
            if many {
                std::mem::swap(&mut self.classes, &mut self.side_classes);
            }
            // An or-pattern inside a side.
            for &side in &sides {
                if self.nodes[side as usize].len > 0 {
                    self.unvisited.push(side);
                }
            }
            self.sides = sides;
        }
    }

    /// The sides of `or` in `sides`, in order, and its or-patterns in
    /// `or_sides`. Three steps a side.
    fn take_sides(&mut self, or: u32) {
        self.sides.clear();
        self.or_sides.clear();
        self.visits.push(Visit::Side(or));
        while let Some(visit) = self.visits.pop() {
            #[cfg(test)]
            steps::tick();
            let count = self.sides.len() as u32;
            match visit {
                Visit::Side(side) if self.nodes[side as usize].kind == Kind::Or => {
                    let row = self.or_sides.len() as u32;
                    self.or_sides.push(OrSides {
                        or: side,
                        first: count,
                        middle: 0,
                        end: 0,
                    });
                    self.visits.push(Visit::Between(row));
                    self.visits.push(Visit::Side(self.sides(side).0));
                }
                Visit::Side(side) => self.sides.push(side),
                Visit::Between(row) => {
                    let or = &mut self.or_sides[row as usize];
                    or.middle = count;
                    let or = or.or;
                    self.visits.push(Visit::After(row));
                    self.visits.push(Visit::Side(self.sides(or).1));
                }
                Visit::After(row) => self.or_sides[row as usize].end = count,
            }
        }
    }

    /// Whether a side of the first part of `or` and one of the second are
    /// compatible. One step a candidate, and those of [`Matrix::relate`].
    fn are_compatible(&mut self, types: &mut impl Types, sides: &[u32], or: OrSides) -> bool {
        let OrSides {
            first, middle, end, ..
        } = or;
        let (few, others) = if middle - first < end - middle {
            (first..middle, middle..end)
        } else {
            (middle..end, first..middle)
        };
        for side in few {
            let mut candidates = self.candidates(side);
            while let Some(other) = self.next_candidate(&mut candidates) {
                #[cfg(test)]
                steps::tick();
                if others.contains(&other)
                    && self.relate(
                        types,
                        Relation::Compatible,
                        sides[side as usize],
                        sides[other as usize],
                    )
                {
                    return true;
                }
            }
        }
        false
    }

    fn candidates(&self, case: u32) -> Candidates {
        let Class { up, first, end, .. } =
            self.classes.all[self.classes.of[case as usize] as usize];
        Candidates { at: first, end, up }
    }

    /// O(1): every class above has a case of its own that counts.
    fn next_candidate(&self, candidates: &mut Candidates) -> Option<u32> {
        while candidates.at == candidates.end {
            if candidates.up == NONE {
                return None;
            }
            let Class { up, first, own, .. } = self.classes.all[candidates.up as usize];
            *candidates = Candidates {
                at: first,
                end: own,
                up,
            };
        }
        candidates.at += 1;
        Some(self.classes.order[candidates.at as usize - 1])
    }

    /// `get_mins le_pats` (1775) of the cases of `set`, which keep their
    /// order: a case goes when a later one covers it, then when one before it
    /// does that has not gone. `cases` has their nodes. One step a candidate
    /// of each, and those of [`Matrix::relate`].
    fn minimize(&mut self, types: &mut impl Types, cases: &[u32]) {
        self.stamp = self.stamp.checked_add(1).unwrap_or_else(|| {
            self.rank.fill((0, 0));
            1
        });
        let stamp = self.stamp;
        for (place, &case) in self.set.iter().enumerate() {
            #[cfg(test)]
            steps::tick();
            self.rank[case as usize] = (stamp, place as u32);
        }
        let count = self.set.len();
        for later in [true, false] {
            for step in 0..count {
                let place = if later { step } else { count - 1 - step };
                let case = self.set[place];
                if self.rank[case as usize].0 != stamp {
                    continue;
                }
                let mut candidates = self.candidates(case);
                while let Some(other) = self.next_candidate(&mut candidates) {
                    #[cfg(test)]
                    steps::tick();
                    let (known, at) = self.rank[other as usize];
                    let asks = known == stamp
                        && if later {
                            at > place as u32
                        } else {
                            at < place as u32
                        };
                    if asks
                        && self.relate(
                            types,
                            Relation::Covers,
                            cases[other as usize],
                            cases[case as usize],
                        )
                    {
                        self.rank[case as usize].0 = 0;
                        break;
                    }
                }
            }
        }
        let rank = &self.rank;
        self.set.retain(|&case| rank[case as usize].0 == stamp);
    }

    /// The patterns that count of `initial_matrix` (1819): those of the cases
    /// that count, by [`Matrix::classify`], and no other covers.
    pub fn minimal(&mut self, types: &mut impl Types, cases: &[u32], out: &mut Vec<u32>) {
        self.set.clear();
        self.set.extend_from_slice(&self.classes.counting);
        self.minimize(types, cases);
        out.extend(self.set.iter().map(|&case| cases[case as usize]));
    }

    /// The same of the cases before `case` that are compatible with it, the
    /// last first (`check_unused`, 2425). Asked of every case in order.
    ///
    /// OCaml looks among those for the ones that cover each other, for every case
    /// again. Here a case that another before it, or a later one before `case`,
    /// covers is marked once, in `Classes::covered`: what covers it matches all it
    /// does, so it is compatible with `case` whenever that one is, and would go each
    /// time. Of equal cases the first stays. The last case is not marked: none asks.
    ///
    /// With a tag that is absent this does not hold (`#a` covers `_`, which covers the
    /// absent `#b`, which `#a` does not), so such a match goes OCaml's way.
    /// That keeps the cases compared those of OCaml. No difference in what is said of a
    /// case is known: without it 1,005 cases of 20,000 generated matches were compared
    /// with others, and all were answered the same. Its price is OCaml's: the pairs
    /// of the cases before, for every case again.
    ///
    /// A step for each case before it that counts or for each candidate,
    /// whichever are fewer, and those of [`Matrix::relate`]: one question a case not
    /// covered, and at most two more for a compatible one.
    pub fn minimal_before(
        &mut self,
        types: &mut impl Types,
        cases: &[u32],
        case: usize,
        out: &mut Vec<u32>,
    ) {
        if self.any_empty {
            self.minimal_before_each(types, cases, case, out);
            return;
        }
        self.gather_before(case);
        let mut set = std::mem::take(&mut self.set);
        set.retain(|&other| {
            #[cfg(test)]
            steps::tick();
            !self.classes.covered[other as usize]
                && self.relate(
                    types,
                    Relation::Compatible,
                    cases[case],
                    cases[other as usize],
                )
        });
        set.sort_unstable_by_key(|&other| std::cmp::Reverse(other));
        out.extend(set.iter().map(|&other| cases[other as usize]));
        // One with a guard counts for none, but asks about those before it.
        if case + 1 < cases.len()
            && self
                .classes
                .counting
                .binary_search(&(case as u32))
                .is_ok()
        {
            self.mark_covered(types, cases, case, &set);
        }
        self.set = set;
    }

    /// `case` counts for those after it: mark it when one of `before`, those
    /// before it that are compatible with it, covers it, else those of them it covers.
    ///
    /// No case of `before` covers another one of them. So when `case` covers two, none
    /// covers `case`: it would cover both. That is not asked then: of a tag and a `_` the
    /// question reads the row of the type.
    ///
    /// A step for each, and those of [`Matrix::relate`], at most twice.
    fn mark_covered(
        &mut self,
        types: &mut impl Types,
        cases: &[u32],
        case: usize,
        before: &[u32],
    ) {
        let mut covered = 0;
        for &other in before {
            #[cfg(test)]
            steps::tick();
            if self.relate(types, Relation::Covers, cases[case], cases[other as usize]) {
                self.classes.covered[other as usize] = true;
                covered += 1;
            }
        }
        if covered > 1 {
            return;
        }
        for &other in before {
            #[cfg(test)]
            steps::tick();
            if self.relate(types, Relation::Covers, cases[other as usize], cases[case]) {
                // Of equal ones the first stays.
                self.classes.covered[other as usize] = false;
                self.classes.covered[case] = true;
                return;
            }
        }
    }

    /// The cases before `case` that count and can be compatible with it, into `set`.
    fn gather_before(&mut self, case: usize) {
        self.set.clear();
        let counting = &self.classes.counting;
        let before = counting.partition_point(|&other| (other as usize) < case);
        let mut candidates = self.candidates(case as u32);
        for visited in 0.. {
            let Some(other) = self.next_candidate(&mut candidates) else {
                break;
            };
            if visited == before {
                self.set.clear();
                self.set.extend_from_slice(&self.classes.counting[..before]);
                break;
            }
            #[cfg(test)]
            steps::tick();
            if (other as usize) < case {
                self.set.push(other);
            }
        }
    }

    /// What [`Matrix::minimal_before`] answers, as OCaml finds it: the covered ones are
    /// looked for among the compatible ones of each case, by [`Matrix::minimize`].
    pub fn minimal_before_each(
        &mut self,
        types: &mut impl Types,
        cases: &[u32],
        case: usize,
        out: &mut Vec<u32>,
    ) {
        self.gather_before(case);
        let mut set = std::mem::take(&mut self.set);
        set.retain(|&other| {
            #[cfg(test)]
            steps::tick();
            self.relate(
                types,
                Relation::Compatible,
                cases[case],
                cases[other as usize],
            )
        });
        set.sort_unstable_by_key(|&other| std::cmp::Reverse(other));
        self.set = set;
        self.minimize(types, cases);
        out.extend(self.set.iter().map(|&case| cases[case as usize]));
    }

    /// `every_satisfiables` of a case against `rows`: nothing when it is of
    /// use; else what is not, in OCaml's order.
    pub fn unused(
        &mut self,
        types: &mut impl Types,
        rows: &[u32],
        case: u32,
        out: &mut Vec<Verdict>,
    ) {
        match self.use_of(types, rows, case) {
            Use::Used => {}
            Use::Unused => out.push(Verdict::Unused),
            Use::Partly(found) => {
                let mut at = found.first;
                while at != NONE {
                    let (node, next) = self.found[at as usize];
                    out.push(Verdict::UnusedPart(node / 2, node % 2));
                    at = next;
                }
            }
        }
    }

    // ----- Whether a guarded case matches -----

    /// `check_partial_all` (1957): whether one of `cases` matches a value of
    /// `value`, the counterexample; `None` when a dict of it is met first,
    /// which OCaml has no head for. The steps of the columns it opens, for
    /// every choice of the or-patterns side by side.
    pub fn matches_value(&mut self, cases: &[u32], value: u32) -> Option<bool> {
        let start = self.mark();
        let rows = self.case_rows(cases);
        let qs = self.row_of(value);
        debug_assert!(self.searches.is_empty());
        self.searches.push(Search {
            mark: self.mark(),
            kind: SearchKind::Ask { rows, qs },
        });
        let mut answer = Some(false);
        while let Some(Search {
            mark,
            kind: SearchKind::Ask { rows, qs },
        }) = self.searches.pop()
        {
            #[cfg(test)]
            steps::tick();
            self.cut(mark);
            if qs.is_empty() {
                if rows.0 < rows.1 {
                    answer = Some(true);
                    break;
                }
                continue;
            }
            let (q, rest) = self.pop(qs);
            let node = self.nodes[q as usize];
            if node.flags & DICT != 0 {
                answer = None;
                break;
            }
            if node.kind == Kind::Or {
                let sides = node.first as usize;
                let (left, right) = (self.lists[sides], self.lists[sides + 1]);
                let (left, right) = (self.cons(left, rest), self.cons(right, rest));
                let mark = self.mark();
                self.searches.push(Search {
                    mark,
                    kind: SearchKind::Ask { rows, qs: right },
                });
                self.searches.push(Search {
                    mark,
                    kind: SearchKind::Ask { rows, qs: left },
                });
                continue;
            }
            let (rows, qs) = if node.kind == Kind::Any && node.flags & OTHER_EXTENSION == 0 {
                let first = self.rows.len() as u32;
                for row in rows.0..rows.1 {
                    #[cfg(test)]
                    steps::tick();
                    let rest = self.pop(self.rows[row as usize]).1;
                    self.rows.push(rest);
                }
                ((first, self.rows.len() as u32), rest)
            } else {
                let column = self.column(q, rows, Grouping::No);
                let rows = self.matching_rows(&column, q, self.bounds_of(q));
                (rows, self.specialize(q, column.labels, q, rest))
            };
            self.searches.push(Search {
                mark: self.mark(),
                kind: SearchKind::Ask { rows, qs },
            });
        }
        self.searches.clear();
        self.cut(start);
        answer
    }

    fn bounds_of(&self, node: u32) -> (i64, i64) {
        let node = &self.nodes[node as usize];
        if node.kind == Kind::Int {
            self.ranges[node.place as usize]
        } else {
            (0, 0)
        }
    }

    // ----- Ambiguous variables -----

    /// `stable` (2738) of a case: those of `asked`, at most 64 variables of
    /// it, that some place of the value gives in every way to match. The bits
    /// are by place in `asked`. Each `_` and variable of the case has a node of its own.
    ///
    /// The nodes of the case are those from `case` up to `end`.
    ///
    /// One step a node of the case, the steps of the columns it opens, and one a
    /// row and column at the end of each matrix.
    pub fn stable(&mut self, case: u32, end: u32, asked: &[u32]) -> u64 {
        debug_assert!(asked.len() <= 64 && self.rows.is_empty());
        if self.masks.len() < self.nodes.len() {
            self.masks.resize(self.nodes.len(), 0);
        }
        self.masks[case as usize..end as usize].fill(0);
        for node in case as usize..end as usize {
            #[cfg(test)]
            steps::tick();
            let mut at = self.variables[node];
            while at != NONE {
                #[cfg(test)]
                steps::tick();
                let (variable, next) = self.bound[at as usize];
                if let Ok(place) = asked.binary_search(&variable) {
                    self.masks[node] |= 1 << place;
                }
                at = next;
            }
            // `do_push` (2582) takes an alias to both sides. They come
            // after their parent.
            let Node { kind, first, .. } = self.nodes[node];
            if kind == Kind::Or {
                for side in 0..2 {
                    let side = self.lists[(first + side) as usize];
                    self.masks[side as usize] |= self.masks[node];
                }
            }
        }
        let start = self.mark();
        let rows = self.case_rows(&[case]);
        self.of_row.push(NONE);
        let mut stable = u64::MAX;
        let mut asked = Some(rows);
        loop {
            #[cfg(test)]
            steps::tick();
            if let Some(rows) = asked.take() {
                if self.rows[rows.0 as usize].is_empty() {
                    stable &= self.in_every_row(rows);
                    continue;
                }
                let column = self.column(ANY, rows, Grouping::Covered);
                for at in column.entries.0..column.entries.1 {
                    #[cfg(test)]
                    steps::tick();
                    let Entry { node, row, .. } = self.entries[at as usize];
                    self.seen
                        .push((self.masks[node as usize], self.of_row[row as usize]));
                    self.entries[at as usize].row = self.seen.len() as u32 - 1;
                }
                if !column.coherent {
                    stable &= self.in_some_row(&column);
                } else if column.groups.0 == column.groups.1 {
                    asked = Some(self.all_rows(&column));
                } else {
                    self.stables.push(Stable {
                        mark: self.mark(),
                        column,
                        next: column.groups.0,
                    });
                }
                continue;
            }
            let Some(frame) = self.stables.last_mut() else {
                break;
            };
            let Stable { mark, column, next } = *frame;
            if next == column.groups.1 {
                self.stables.pop();
                continue;
            }
            frame.next += 1;
            self.cut(mark);
            asked = Some(self.group_rows(&column, next, false, false));
        }
        self.cut(start);
        stable
    }

    /// `collect_stable` (2592): what every row has bound at one place, of all
    /// places. One step a row and place.
    fn in_every_row(&mut self, rows: (u32, u32)) -> u64 {
        let mut some = 0;
        while self.of_row[rows.0 as usize] != NONE {
            let mut every = u64::MAX;
            for row in &mut self.of_row[rows.0 as usize..rows.1 as usize] {
                #[cfg(test)]
                steps::tick();
                let (mask, before) = self.seen[*row as usize];
                every &= mask;
                *row = before;
            }
            some |= every;
        }
        some
    }

    /// All that the rows of a column have bound. One step a row and place.
    fn in_some_row(&self, column: &Column) -> u64 {
        let mut some = 0;
        for entry in &self.entries[column.entries.0 as usize..column.entries.1 as usize] {
            let mut at = entry.row;
            while at != NONE {
                #[cfg(test)]
                steps::tick();
                let (mask, before) = self.seen[at as usize];
                some |= mask;
                at = before;
            }
        }
        some
    }
}

fn is_constant(kind: Kind) -> bool {
    matches!(kind, Kind::Int | Kind::String | Kind::Float | Kind::BigInt)
}
