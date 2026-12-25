//! The builder over oxc nodes (THREE_TREES 11.4, "T6 design").
//!
//! A JavaScript expression in flight is a [`J`]: the oxc `Expression` by
//! value and the [`Row`] of facts the normalising rules read. The row of a
//! node that is already inside a parent is in [`Builder::rows`], dense by the
//! node's `node_id`. Nothing here walks an expression: a constructor reads
//! the rows of its operands (in the handles) and writes one node and one row.
//! A constructor builds the node it is asked for: the rules of
//! BACKEND_LOWERING 6 are not its work.
//!
//! Slices: T6a is the handle, the table, the leaves and the operators, calls
//! and members; T6b is statements and statement lists; T6c, the literals
//! whose form depends on their shape, is `emit/builder_shape.rs`; T6d, the
//! loops, `switch`, `try`, functions and raw JavaScript, is
//! `emit/builder_program.rs`, JSX `emit/builder_jsx.rs`, and the file they are printed as is
//! `emit/builder_file.rs`.
//!
//! # The flags of a node
//!
//! Those `bir/j/facts.rs` computes for the same J node (`purity`,
//! `delay_safe`, `subexpression`, `external_duplicable`), from the rows of
//! the operands, in O(arity). "Operand", "both", "all": the flag holds for
//! the node when it holds for those operands.
//!
//! | Kind | `PURE` and `STRICT` | `DELAY_SAFE` | `SUBEXPR` | `DUPLICABLE` |
//! | --- | --- | --- | --- | --- |
//! | `Var` | yes | not assigned and not a global | yes | not a global |
//! | `Named` | yes | no | yes | no |
//! | `Number`, `Str` | yes | yes | yes | yes |
//! | `Bool`, `Undefined` | yes | yes | no | yes |
//! | `Null` | yes | yes | no | no |
//! | `Bin` | not `=`, and both; the right operand of `**`, `/` and `%` is read as a literal instead (js_analyzer.ml:134): an integer that is not zero (any integer for `**`); any float; a bigint whose digits are not `0` (for `**`: with the positive sign); nothing else | not `=`, the node is `PURE`, and both | no | no |
//! | `Not`, `Bnot`, `Typeof`, `IsNullish` | operand | operand | no | no |
//! | `In` | both | no | no | no |
//! | `StrAppend` | both | both | no | no |
//! | `Cond` | all | all | no | all |
//! | `Seq` | both | no | both | no |
//! | `Dot` | operand | no | no | a position is given, and the operand |
//! | `Length` | operand | no | no | no |
//! | `Index` | both | no | both | both |
//! | `Call` | exactly one argument, and it; the callee is `Array.isArray`: a `Dot` named `isArray`, without position, not a tag, on a `Named` JavaScript identifier `Array` (B:164) | no | no | no |
//! | `New` | no | no | no | no |
//! | `Fun` | yes (a literal runs nothing, whatever its body is) | yes | no | no |
//!
//! The kinds of T6c have their table in `emit/builder_shape.rs`, those of
//! T6d in `emit/builder_program.rs`.
//!
//! `HAS_FUN`, `SEAL`, `HAS_GLOBAL` and `JSX` hold for a node, and for a statement,
//! when they hold for anything it is built from. `SEAL` is set where it
//! starts: by [`Builder::bin`] for an operation the seal may print in another
//! form ([`nests`]), and by [`Builder::seq`] when an operand is a `Seq`. `HAS_GLOBAL` starts at [`Builder::reference`] of a variable the
//! caller knows as a JavaScript global (`var::GLOBAL`). A statement's row
//! has no other flag.
pub(crate) use super::row::{Kind, Row, flag, num, var};
use super::builder_jsx::{each_part, each_part_mut};
use super::builder_copy::Scratch;
use super::builder_program::{Raw, ends_case};
use super::builder_shape::{self as shape, Omitted, Shape};
use super::raw::RawContext;
use super::literal;
use crate::js_ir::op::{BinOp, Number};
use crate::js_ir::printer::{is_prefix_operator, normalize_float_literal_for_js_into};
use oxc_allocator::{Allocator, CloneIn, GetAllocator, Vec as ArenaVec};
use oxc_ast::{ast::*, builder::AstBuilder};
use oxc_span::SPAN;
use oxc_syntax::{
    node::NodeId,
    number::{BigintBase, NumberBase},
    operator::{AssignmentOperator, BinaryOperator, LogicalOperator, UnaryOperator},
    reference::ReferenceId,
};

/// The five facts a literal has (`Number`, `Str`).
const LITERAL: u16 =
    flag::PURE | flag::STRICT | flag::DELAY_SAFE | flag::SUBEXPR | flag::DUPLICABLE;

/// [`Row::payload`] of a float literal whose text is `0.`: the one float
/// `0 - x` prints as `-x` for (OCaml
/// `compiler/core/js_dump.ml`, `Bin (Minus, Number (Float {f = "0."}), e)`).
/// Any other float has the place of its text in `Builder::floats` plus two.
const FLOAT_ZERO_TEXT: u32 = 1;

/// `PURE` and `STRICT`, which a node of the table takes from its operands
/// alike.
pub(super) const PURITY: u16 = flag::PURE | flag::STRICT;

/// `HAS_FUN`, `SEAL`, `HAS_GLOBAL` and `JSX`: what a node holds when an
/// operand holds it.
pub(super) const INHERITED: u16 = flag::HAS_FUN | flag::SEAL | flag::HAS_GLOBAL | flag::JSX;

/// The flags of a node with one operand whose `kept` flags hold when they
/// hold for the operand. O(1).
pub(super) fn of_operand(operand: Row, kept: u16) -> u16 {
    operand.flags & (kept | INHERITED)
}

/// The flags of a node with two operands whose `kept` flags hold when they
/// hold for both. O(1).
fn of_both(left: Row, right: Row, kept: u16) -> u16 {
    (left.flags & right.flags & kept) | ((left.flags | right.flags) & INHERITED)
}

/// The operators whose chains print without parentheses, however they nest:
/// both operands stand at the level of the operator (`js_op_util.ml:31`,
/// `op_prec`).
const CHAINED: [u8; 5] = [BinOp::And as u8, BinOp::Or as u8, BinOp::Bor as u8, BinOp::Bxor as u8, BinOp::Band as u8];

/// Whether a `Bin` is of an operator of [`CHAINED`]. O(1).
pub(super) fn chains(row: Row) -> bool {
    row.kind == Kind::Bin && CHAINED.contains(&row.aux)
}

/// Whether `row` is the zero that `0 - x` prints as `-x` for: `0` or a float
/// written `0.`. O(1).
pub(super) fn is_zero(row: Row) -> bool {
    row.int() == Some(0) || row.kind == Kind::Number && row.aux & num::CLASS == num::FLOAT && row.payload == FLOAT_ZERO_TEXT
}

/// Whether the node `row` is `left === right`. O(1).
pub(super) fn is_strict_equality(row: Row) -> bool {
    row.kind == Kind::Bin && row.aux == BinOp::EqEqEq as u8
}

/// Whether the node `parent` is not in print form over the operand `operand`:
/// a chain of one operator (its right operand; a left one is reported too and
/// costs a visit), also under a `Some` that prints as its value; a sequence in
/// a sequence; and what may be a print form of two nodes, the `===` of a
/// `||` (`x == null`) and the zero of a `-` (`-x`). O(1).
pub(super) fn nests(parent: Row, operand: Row) -> bool {
    match parent.kind {
        Kind::Bin if chains(parent) => {
            operand.kind == Kind::Bin && operand.aux == parent.aux
                || operand.kind == Kind::Optional && operand.aux == 1
                || parent.aux == BinOp::Or as u8 && is_strict_equality(operand)
        }
        Kind::Bin => parent.aux == BinOp::Minus as u8 && is_zero(operand),
        kind => kind == Kind::Seq && operand.kind == Kind::Seq,
    }
}

/// Whether `**`, `/` or `%` cannot throw on a bigint (js_analyzer.ml:134): the
/// right operand read as a literal (the table in the header). O(1).
fn safe_divisor(op: BinOp, right: Row) -> bool {
    if right.kind != Kind::Number {
        return false;
    }
    let power = op == BinOp::Pow;
    match right.aux & num::CLASS {
        num::INT => power || right.aux & num::NONZERO != 0,
        num::FLOAT => true,
        num::BIGINT => right.aux & if power { num::POSITIVE } else { num::NONZERO } != 0,
        _ => false,
    }
}

/// The flags of `left op right` (the `Bin` row of the table). O(1).
fn bin_flags(op: BinOp, left: Row, right: Row) -> u16 {
    let mut flags = (left.flags | right.flags) & INHERITED;
    if op == BinOp::Eq {
        return flags;
    }
    let right_is_pure = if matches!(op, BinOp::Pow | BinOp::Div | BinOp::Mod) {
        safe_divisor(op, right)
    } else {
        right.has(flag::PURE)
    };
    if left.has(flag::PURE) && right_is_pure {
        flags |= PURITY;
        if left.has(flag::DELAY_SAFE) && right.has(flag::DELAY_SAFE) {
            flags |= flag::DELAY_SAFE;
        }
    }
    flags
}

/// The oxc operator of a `BinOp` printed as a binary expression; `None`
/// for those that are not (`=`, `&&`, `||`, the binary bitwise-not). O(1).
fn binary_operator(op: BinOp) -> Option<BinaryOperator> {
    use BinaryOperator as B;
    Some(match op {
        BinOp::EqEqEq => B::StrictEquality,
        BinOp::NotEqEq => B::StrictInequality,
        BinOp::Lt | BinOp::FloatLt => B::LessThan,
        BinOp::Le | BinOp::FloatLe => B::LessEqualThan,
        BinOp::Gt | BinOp::FloatGt => B::GreaterThan,
        BinOp::Ge | BinOp::FloatGe => B::GreaterEqualThan,
        BinOp::Bor => B::BitwiseOR,
        BinOp::Bxor => B::BitwiseXOR,
        BinOp::Band => B::BitwiseAnd,
        BinOp::Lsl => B::ShiftLeft,
        BinOp::Lsr => B::ShiftRightZeroFill,
        BinOp::Asr => B::ShiftRight,
        BinOp::Plus => B::Addition,
        BinOp::Minus => B::Subtraction,
        BinOp::Mul => B::Multiplication,
        BinOp::Div => B::Division,
        BinOp::Mod => B::Remainder,
        BinOp::Pow => B::Exponential,
        BinOp::InstanceOf => B::Instanceof,
        BinOp::Eq | BinOp::Or | BinOp::And | BinOp::Bnot => return None,
    })
}

/// An expression in flight: the oxc node and its facts. 24 bytes. The node
/// is 16 (a tag and an arena box); the row beside it saves the load of the
/// node's `node_id` and of its table row for every operand a rule reads.
/// Not `Copy`: an operand is consumed by the constructor that attaches it.
pub(crate) struct J<'a> {
    pub expr: Expression<'a>,
    pub row: Row,
}

/// The first operand of a list a constructor consumes ([`Builder::mark`]).
#[derive(Clone, Copy)]
pub(crate) struct Mark(pub(super) u32);

/// A statement in flight, in the form the lowering's rules read (a `return`
/// always has its value, an `if` always has both blocks): the print form is
/// the seal's. 24 bytes, as [`J`]. Not `Copy`.
pub(crate) struct S<'a> {
    pub stmt: Statement<'a>,
    pub row: Row,
}

impl<'a> S<'a> {
    /// The expression the statement evaluates first, read in place: the
    /// value of an expression statement, of a `return`, of a `throw` and of
    /// a declaration that has one; the test of an `if` and of a `while`; the
    /// scrutinee of a `switch`. `None` for every other statement.
    /// Its row is [`Builder::row`] of it.
    /// O(1): the statement's node and one field of it.
    pub fn value(&self) -> Option<&Expression<'a>> {
        match &self.stmt {
            Statement::ExpressionStatement(statement) => Some(&statement.expression),
            Statement::ReturnStatement(statement) => statement.argument.as_ref(),
            Statement::ThrowStatement(statement) => Some(&statement.argument),
            Statement::VariableDeclaration(declaration) => declaration.declarations.first()?.init.as_ref(),
            Statement::IfStatement(statement) => Some(&statement.test),
            Statement::WhileStatement(statement) => Some(&statement.test),
            Statement::SwitchStatement(statement) => Some(&statement.discriminant),
            _ => None,
        }
    }
}

/// A statement list in flight: a run of [`Builder::pool`]. 8 bytes, `Copy`;
/// a statement is taken out of it at most once.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct List {
    start: u32,
    len: u32,
}

impl List {
    /// The list without statements. O(1).
    pub const EMPTY: List = List { start: 0, len: 0 };
    /// In [`Builder::literals`]: no function literal has this header.
    const NONE: List = List { start: u32::MAX, len: 0 };
    /// In [`Builder::literals`]: the body is out ([`Builder::literal_body`]).
    pub(super) const TAKEN: List = List { start: u32::MAX, len: 1 };
    /// The list in a pool `base` statements were put before. O(1).
    pub(super) fn after(self, base: u32) -> List {
        List { start: self.start + base, len: self.len }
    }
    /// Its first `len` statements. O(1).
    pub(super) fn first(self, len: usize) -> List {
        assert!(len <= self.len(), "{len} statements of a list of {}", self.len);
        List { start: self.start, len: len as u32 }
    }
    /// Its slots in `pool`. O(1).
    pub(super) fn of<T>(self, pool: &[T]) -> &[T] {
        &pool[self.start as usize..][..self.len as usize]
    }
    /// O(1).
    pub fn len(self) -> usize {
        self.len as usize
    }
    /// O(1).
    #[cfg_attr(not(test), expect(dead_code, reason = "the lowering calls it (T6v)"))]
    pub fn is_empty(self) -> bool {
        self.len == 0
    }
}

/// The builder of one compilation unit.
pub(crate) struct Builder<'a> {
    pub ast: AstBuilder<'a>,
    /// The row of every node built, dense by `node_id`; entry 0 is unused
    /// (`NodeId::DUMMY`).
    pub(super) rows: Vec<Row>,
    /// Operands of the list constructors, pushed by the caller.
    pub(super) operands: Vec<J<'a>>,
    /// Statements staged for the next [`Builder::list`].
    pub(super) staged: Vec<S<'a>>,
    /// The statements of the lists in flight; `None` once taken.
    pub(super) pool: Vec<Option<S<'a>>>,
    /// Unit operations: one per node built and one per operand of a list.
    pub steps: u64,
    /// The text a constructor normalizes before it is copied into the arena:
    /// a float or a bigint literal, a property name that is made (`_1`, a
    /// module's field). Cleared and reused: it grows to the longest text of
    /// the builder's life and allocates nothing after that.
    pub(super) text: String,
    /// The shape of each block literal, by the payload of its row
    /// (`emit/builder_shape.rs`). 16 bytes a block literal.
    pub(super) shapes: Vec<Shape>,
    /// The operands the block literals do not print, run after run
    /// ([`Shape`]). 4 bytes an operand omitted.
    pub(super) omitted: Vec<Omitted>,
    /// Constructors of variants print the name of the constructor under
    /// `[Symbol.for("name")]` (the `-bs-g` flag): a fact of
    /// the unit, set where the builder is made and kept by
    /// [`Builder::clear`].
    pub debug: bool,
    /// The unit prints JSX as JSX, set as
    /// [`Builder::debug`] is.
    pub preserve: bool,
    /// The raw JavaScript of the unit, by the payload of its row.
    pub(super) raws: Vec<Raw<'a>>,
    /// The spelling of each float literal, by its row's payload less two.
    floats: Vec<&'a str>,
    /// The numbers with a comment, as (`node_id`, the lowering's id of the
    /// comment), sorted by the first, since ids ascend.
    pub(super) comments: Vec<(u32, u32)>,
    /// Whether the hole of each piece was printed. Written by the text pass and
    /// kept.
    pub(super) seen: Vec<bool>,
    /// The longest run of the bell in the text the unit keeps as it was
    /// written ([`Builder::keep_verbatim`]).
    pub(super) bells: u32,
    /// The member reads [`Builder::copy_members`] has still to write, the
    /// innermost last: the copied property of each with the `aux` and the
    /// payload of its row. Empty between calls and kept, so that a copy
    /// allocates only when a chain is deeper than any before it.
    members: Vec<(Property<'a>, u8, u32)>,
    /// The declarations whose initialiser is a reference, as (`node_id` of
    /// the statement, variable of the reference), in the order they were
    /// made: sorted by id, since ids ascend. What [`Builder::alias_at`]
    /// reads.
    pub(super) aliases: Vec<(u32, u32)>,
    /// The ids of the nodes from the statement [`Builder::substitute`]
    /// walks down to the node it has in hand, and the depth of each node
    /// it has still to read (beside its work stack). Empty between calls
    /// and kept: they allocate only when a statement is deeper or wider
    /// than any before it.
    pub(super) path: Vec<u32>,
    /// The vectors of a try of J-E9.
    pub(super) attempts: super::rules_logic::Attempts,
    pub(super) depths: Vec<u32>,
    /// The body of each function literal, a list in flight, dense by the
    /// header [`Builder::function`] is given (the lowering's `FuncId`):
    /// the body stays a list until the print form of the literal is
    /// written, so that the replay takes it and puts it back in O(1)
    /// ([`Builder::literal_body`]). `List::NONE` for a header without a
    /// literal, `List::TAKEN` while the body is out. 8 bytes a header.
    pub(super) literals: Vec<List>,
    /// The allocation of the work stack of [`Builder::references`] and
    /// [`Builder::below`], kept between walks. Such a stack holds
    /// references into the tree, which borrow it for one walk, so the
    /// builder keeps the storage as words and each walk takes it as an
    /// empty vector of references ([`recycle`]). Always empty.
    pub(super) spare: Vec<usize>,
    /// The same for stacks whose entries are a reference with something
    /// beside it, 16 bytes: the seal's, a copy's and a release's.
    pub(super) tasks: Vec<[usize; 2]>,
    /// A reference of the unit prints as `globalThis.name`
    /// (`var::QUALIFIED`): only then does the seal look for them.
    pub(super) qualified: bool,
    /// The statements of blocks and the parts of sequences the seal has still
    /// to put in the list around them. Empty between calls and kept.
    pub(super) spliced: Vec<Statement<'a>>,
    pub(super) parts: Vec<Expression<'a>>,
    /// A line break and the deepest indentation written so far
    /// (`emit/builder_jsx.rs`, `line`).
    pub(super) indentation: &'a str,
    /// What a release and a copy keep (`emit/builder_copy.rs`).
    pub(super) scratch: Scratch<'a>,
}

/// What a builder keeps between units: the allocations of its vectors, empty.
/// The builder of a unit borrows its arena and cannot outlive it.
#[derive(Default)]
pub(crate) struct Storage {
    rows: Vec<Row>,
    text: String,
    shapes: Vec<Shape>,
    omitted: Vec<Omitted>,
    seen: Vec<bool>,
    aliases: Vec<(u32, u32)>,
    pub(super) path: Vec<u32>,
    /// The vectors of a try of J-E9.
    pub(super) attempts: super::rules_logic::Attempts,
    depths: Vec<u32>,
    literals: Vec<List>,
    spare: Vec<usize>,
    tasks: Vec<[usize; 2]>,
    operands: Vec<J<'static>>,
    staged: Vec<S<'static>>,
    pool: Vec<Option<S<'static>>>,
    raws: Vec<Raw<'static>>,
    floats: Vec<&'static str>,
    comments: Vec<(u32, u32)>,
    members: Vec<(Property<'static>, u8, u32)>,
    spliced: Vec<Statement<'static>>,
    parts: Vec<Expression<'static>>,
    scratch: Scratch<'static>,
}

/// An empty vector of `U` over the allocation of `from`, which is cleared:
/// how a walk keeps the storage of a stack of references whose lifetime
/// ends with it. No allocation when `T` and `U` have one size and one
/// alignment (the standard library collects a mapped `Vec` iterator into
/// the vector it came from); with other types the result is a new, empty
/// vector. O(1).
pub(super) fn recycle<T, U>(mut from: Vec<T>) -> Vec<U> {
    from.clear();
    from.into_iter().map(|_| unreachable!("the vector is empty")).collect()
}

/// What [`Builder::references`] finds: a reference to a variable or a name
/// the unit does not bind, with the `node_id` of the reference, or a
/// function literal by the header its row holds. 12 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Reference {
    Var { variable: u32, id: u32 },
    Named { id: u32 },
    Function(u32),
}

/// What [`Builder::below`] finds among the expressions of a statement: a
/// function literal by the header its row holds, or a reference to a
/// JavaScript global by its variable. 8 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Below {
    Function(u32),
    Global(u32),
}

/// In `Builder::aliases`: a declaration whose value is no reference any more,
/// or that was released.
const NO_ALIAS: u32 = u32::MAX;

/// What a debug build says of a [`Kind::Spread`] that is no element or
/// argument.
pub(super) const MISPLACED_SPREAD: &str = "a spread that is no element or argument";

/// The property of a member read, taken from the read it is copied from.
enum Property<'a> {
    /// `object.name`.
    Static(IdentifierName<'a>),
    /// `object[key]`.
    Computed(Expression<'a>),
}

/// What a walk of [`Builder::substitute`] has still to read.
enum Pending<'s, 'a> {
    Statement(&'s mut Statement<'a>),
    Expression(&'s mut Expression<'a>),
}

impl<'a> Builder<'a> {
    /// The first builder of a test.
    #[cfg(test)]
    pub fn new(allocator: &'a Allocator) -> Self {
        Self::reusing(allocator, Storage::default())
    }

    /// A builder with the storage of the last one, for a unit in the arena of
    /// `allocator`. O(1); no allocation but for the first unit.
    pub fn reusing(allocator: &'a Allocator, storage: Storage) -> Self {
        let mut b = Self {
            ast: AstBuilder::new(allocator),
            steps: 0,
            debug: false,
            preserve: false,
            bells: 0,
            qualified: false,
            indentation: "",
            rows: storage.rows,
            text: storage.text,
            shapes: storage.shapes,
            omitted: storage.omitted,
            seen: storage.seen,
            aliases: storage.aliases,
            path: storage.path,
            attempts: storage.attempts,
            depths: storage.depths,
            literals: storage.literals,
            spare: storage.spare,
            tasks: storage.tasks,
            operands: recycle(storage.operands),
            staged: recycle(storage.staged),
            pool: recycle(storage.pool),
            raws: recycle(storage.raws),
            floats: recycle(storage.floats),
            comments: storage.comments,
            members: recycle(storage.members),
            spliced: recycle(storage.spliced),
            parts: recycle(storage.parts),
            scratch: storage.scratch.emptied(),
        };
        b.clear();
        b
    }

    /// The storage of this builder, for the next. O(1), however large the unit
    /// was; no allocation.
    pub fn into_storage(self) -> Storage {
        Storage {
            rows: self.rows,
            text: self.text,
            shapes: self.shapes,
            omitted: self.omitted,
            seen: self.seen,
            aliases: self.aliases,
            path: self.path,
            attempts: self.attempts,
            depths: self.depths,
            literals: self.literals,
            spare: self.spare,
            tasks: self.tasks,
            operands: recycle(self.operands),
            staged: recycle(self.staged),
            pool: recycle(self.pool),
            raws: recycle(self.raws),
            floats: recycle(self.floats),
            comments: self.comments,
            members: recycle(self.members),
            spliced: recycle(self.spliced),
            parts: recycle(self.parts),
            scratch: self.scratch.emptied(),
        }
    }

    /// Room for `nodes` nodes and `operands` pending operands: at most two
    /// allocations, none when the capacity is there.
    #[cfg_attr(not(test), expect(dead_code, reason = "the lowering calls it (T6v)"))]
    pub fn reserve(&mut self, nodes: usize, operands: usize) {
        self.rows.reserve(nodes);
        self.operands.reserve(operands);
    }

    /// Start a unit with the capacity of the last one. O(1); no allocation.
    pub fn clear(&mut self) {
        self.rows.clear();
        self.rows.push(Row { flags: 0, kind: Kind::Null, aux: 0, payload: 0 });
        self.operands.clear();
        self.staged.clear();
        self.pool.clear();
        self.aliases.clear();
        self.literals.clear();
        self.shapes.clear();
        self.omitted.clear();
        self.raws.clear();
        self.floats.clear();
        self.comments.clear();
        self.bells = 0;
        self.qualified = false;
        self.spliced.clear();
        self.parts.clear();
        self.steps = 0;
    }

    /// Nodes built in this unit. O(1).
    #[cfg_attr(not(test), expect(dead_code, reason = "the lowering calls it (T6v)"))]
    pub fn nodes(&self) -> usize {
        self.rows.len() - 1
    }

    /// The row of a node that is inside a parent. O(1): the node's
    /// `node_id` and one indexed read.
    pub fn row(&self, expr: &Expression<'a>) -> Row {
        self.rows[expr.node_id().index()]
    }

    /// Give `expr` the next `node_id`, push its row and count the step.
    /// O(1): one store into the node and one push onto the table. A debug
    /// build reads the operands ([`Builder::operands_have_rows`],
    /// [`Builder::spreads_are_written`]): each has a row, or is a leaf of
    /// the printed form, and a spread stands where `...` is written. A JSON
    /// literal is one node of any size and an imported value one of two, whose
    /// parts have no row.
    pub(super) fn attach(&mut self, expr: Expression<'a>, row: Row) -> J<'a> {
        debug_assert!(
            matches!(row.kind, Kind::Json | Kind::Qualified) || Self::operands_have_rows(&expr),
            "an operand without a row that is no leaf of a printed form: the descent would stop at it"
        );
        debug_assert!(row.kind == Kind::Json || self.spreads_are_written(&expr), "{MISPLACED_SPREAD}");
        expr.set_node_id(NodeId::from_usize(self.rows.len()));
        self.rows.push(row);
        self.steps += 1;
        J { expr, row }
    }

    /// `-value`, a node of the printed form without a row of its own (the
    /// row is that of the constructor that writes it). O(1).
    pub(super) fn negation(&self, value: Expression<'a>) -> Expression<'a> {
        Expression::new_unary_expression(SPAN, UnaryOperator::UnaryNegation, value, &self.ast)
    }

    /// The numeric literal `value` (not negative). O(1).
    pub(super) fn numeric(&self, value: f64) -> Expression<'a> {
        Expression::new_numeric_literal(SPAN, value, None, NumberBase::Decimal, &self.ast)
    }

    /// `target`'s tag `name` (`printer::tag_after_dot`). O(length of the
    /// name).
    fn tag_read(&self, target: Expression<'a>, name: &str) -> Expression<'a> {
        match crate::js_ir::printer::tag_after_dot(name) {
            Some(name) => self.dot_member(target, &name),
            None => self.member(target, name),
        }
    }

    /// `target.name`. O(length of the name).
    fn dot_member(&self, target: Expression<'a>, name: &str) -> Expression<'a> {
        let property = IdentifierName::new(SPAN, self.ast.allocator().alloc_str(name), &self.ast);
        Expression::new_static_member_expression(SPAN, target, property, false, &self.ast)
    }

    /// `target.name`, or `target[name]` with a numeric or string key when
    /// the name is no identifier. O(length of the name):
    /// the name is copied into the arena.
    pub(super) fn member(&self, target: Expression<'a>, name: &str) -> Expression<'a> {
        let (name, dot) = literal::member_form(name);
        if dot {
            return self.dot_member(target, name);
        }
        let key = match literal::numeric_member(name) {
            Some(index) => {
                let value = self.numeric(index.unsigned_abs() as f64);
                if index < 0 { self.negation(value) } else { value }
            }
            None => {
                let text = literal::arena_string(name, self.ast.allocator());
                Expression::new_string_literal(SPAN, text, None, &self.ast)
            }
        };
        Expression::new_computed_member_expression(SPAN, target, key, false, &self.ast)
    }

    /// B:164 `is_array_is_array_callee`: `callee` is a `Dot` named
    /// `isArray`, without position, not a tag, on a `Named` JavaScript
    /// identifier `Array`. O(1): the callee's row, its node and the table
    /// row of its object.
    pub(super) fn is_array_is_array(&self, callee: &Expression<'a>) -> bool {
        let row = self.row(callee);
        if row.kind != Kind::Dot || row.payload != 0 || row.aux != 0 {
            return false;
        }
        let Expression::StaticMemberExpression(member) = callee else {
            return false;
        };
        if member.property.name != "isArray" {
            return false;
        }
        let object = self.row(&member.object);
        object.kind == Kind::Named
            && object.aux == 1
            && matches!(&member.object, Expression::Identifier(id) if id.name == "Array")
    }

    /// A reference to variable `var`, printed through the name table (the
    /// reference id is the variable's index). `known` is of [`var`]; a
    /// reference to a JavaScript global (`var::GLOBAL`) has `HAS_GLOBAL`,
    /// which every node and statement built over it inherits: it is what
    /// the replay's descent is pruned by ([`Builder::below`]). O(1).
    pub fn reference(&mut self, variable: u32, known: u8) -> J<'a> {
        let expr = Expression::new_identifier_with_reference_id(
            SPAN,
            "",
            ReferenceId::from_usize(variable as usize),
            &self.ast,
        );
        let mut flags = flag::PURE | flag::STRICT | flag::SUBEXPR;
        if known & (var::ASSIGNED | var::GLOBAL) == 0 {
            flags |= flag::DELAY_SAFE;
        }
        if known & var::GLOBAL == 0 {
            flags |= flag::DUPLICABLE;
        } else {
            flags |= flag::HAS_GLOBAL;
        }
        if known & var::OPERATOR != 0 {
            flags |= flag::SEAL;
        }
        self.attach(expr, Row { flags, kind: Kind::Var, aux: known, payload: variable })
    }

    /// An identifier printed as `name`: a name the unit does not bind. `js`
    /// says it is a JavaScript identifier (the `JS` flag, or a global of
    /// stamp zero): B:164 reads it. O(length of the name): the name is
    /// copied into the arena.
    pub fn named(&mut self, name: &str, js: bool) -> J<'a> {
        let operator = if is_prefix_operator(name) { flag::SEAL } else { 0 };
        let name = self.ast.allocator().alloc_str(name);
        let expr = Expression::new_identifier(SPAN, name, &self.ast);
        let flags = flag::PURE | flag::STRICT | flag::SUBEXPR | operator;
        self.attach(expr, Row { flags, kind: Kind::Named, aux: u8::from(js), payload: 0 })
    }

    /// `undefined`; `unit` marks the unit value. O(1).
    pub fn undefined(&mut self, unit: bool) -> J<'a> {
        let expr = Expression::new_identifier(SPAN, "undefined", &self.ast);
        let flags = flag::PURE | flag::STRICT | flag::DELAY_SAFE | flag::DUPLICABLE;
        self.attach(expr, Row { flags, kind: Kind::Undefined, aux: u8::from(unit), payload: 0 })
    }

    /// `null`. O(1).
    pub fn null(&mut self) -> J<'a> {
        let expr = Expression::new_null_literal(SPAN, &self.ast);
        let flags = flag::PURE | flag::STRICT | flag::DELAY_SAFE;
        self.attach(expr, Row { flags, kind: Kind::Null, aux: 0, payload: 0 })
    }

    /// A boolean literal. O(1).
    pub fn boolean(&mut self, value: bool) -> J<'a> {
        let expr = Expression::new_boolean_literal(SPAN, value, &self.ast);
        let flags = flag::PURE | flag::STRICT | flag::DELAY_SAFE | flag::DUPLICABLE;
        self.attach(expr, Row { flags, kind: Kind::Bool, aux: u8::from(value), payload: 0 })
    }

    /// The string literal `value`, `id` its id in the lowering's pool, which
    /// the row holds: the rules on strings read it. O(length): the text is
    /// copied into the arena.
    pub fn string(&mut self, value: &str, id: u32) -> J<'a> {
        let text = literal::arena_string(value, self.ast.allocator());
        let expr = Expression::new_string_literal(SPAN, text, None, &self.ast);
        self.attach(expr, Row { flags: LITERAL, kind: Kind::Str, aux: 0, payload: id })
    }

    /// An integer literal; a negative one is `-n`. O(1).
    pub fn int(&mut self, value: i32) -> J<'a> {
        let literal = self.numeric(f64::from(value.unsigned_abs()));
        let expr = if value < 0 { self.negation(literal) } else { literal };
        let aux = num::INT | if value != 0 { num::NONZERO } else { 0 };
        self.attach(expr, Row { flags: LITERAL, kind: Kind::Number, aux, payload: value as u32 })
    }

    /// A number literal as the printer spells it (A.7, number spelling):
    /// `NaN`, `Infinity`, a leading `-` as a negation. O(length of the
    /// literal's text).
    pub fn number(&mut self, n: &Number) -> J<'a> {
        let row = |aux, payload| Row { flags: LITERAL, kind: Kind::Number, aux, payload };
        match n {
            Number::Int { i, c } => {
                let mut value = self.int(*i);
                if c.is_some() {
                    value.row.flags |= flag::CHAR;
                    self.rows[value.expr.node_id().index()].flags = value.row.flags;
                }
                value
            }
            Number::BigInt(n) => {
                // The parser gives the digits of any other spelling.
                assert!(n.value.chars().all(|c| c.is_ascii_digit()), "a bigint that is not decimal");
                let mut aux = num::BIGINT;
                if n.value != "0" {
                    aux |= num::NONZERO;
                }
                if n.positive {
                    aux |= num::POSITIVE;
                }
                let expr = self.bigint_literal(n.positive, &n.value);
                self.attach(expr, row(aux, 0))
            }
            Number::Float(f) => {
                let expr = self.float_literal(&f.f);
                let payload = if f.f == "0." {
                    FLOAT_ZERO_TEXT
                } else {
                    self.floats.push(self.ast.allocator().alloc_str(&f.f));
                    self.floats.len() as u32 + FLOAT_ZERO_TEXT
                };
                self.attach(expr, row(num::FLOAT, payload))
            }
        }
    }

    /// `number`, which was just made, with the comment `id`: `/* A */0` is not
    /// `0` to OCaml's `=`, and prints as it. O(1).
    pub fn commented(&mut self, mut number: J<'a>, id: u32) -> J<'a> {
        let node = number.expr.node_id().index();
        assert!(number.row.kind == Kind::Number && node + 1 == self.rows.len(), "a comment of no new number");
        number.row.flags |= flag::COMMENT;
        self.rows[node] = number.row;
        self.comments.push((node as u32, id));
        number
    }

    /// The id of the comment of a number that has one. O(log of the numbers
    /// with one).
    pub(super) fn comment_of(&self, number: &Expression<'a>) -> u32 {
        let node = number.node_id().index() as u32;
        let at = self.comments.binary_search_by_key(&node, |comment| comment.0).expect("the comment of a number");
        self.comments[at].1
    }

    /// The spelling of the float literal `row`: `1.50` is not `1.5` to OCaml's
    /// `=`, though both print as `1.5`. O(1).
    pub(super) fn float_text(&self, row: Row) -> &'a str {
        match row.payload {
            FLOAT_ZERO_TEXT => "0.",
            payload => self.floats[(payload - FLOAT_ZERO_TEXT - 1) as usize],
        }
    }

    /// The bigint of `digits`, under a negation when it is not positive: the
    /// printed form, without a row. O(length): copied into the arena.
    pub(super) fn bigint_literal(&self, positive: bool, digits: &str) -> Expression<'a> {
        let digits = self.ast.allocator().alloc_str(digits);
        let literal =
            Expression::new_big_int_literal(SPAN, digits, None, BigintBase::Decimal, &self.ast);
        if positive { literal } else { self.negation(literal) }
    }

    /// The float spelled `text` in the source, as [`Builder::number`] prints
    /// it: the printed form, without a row. A literal of digits that is too
    /// large for a float (`1e400`) stays a number, as it is written; only one
    /// spelled as the infinity is the name. A point or an exponent behind the
    /// prefix `0b` or `0o`, which the parser lets through, leaves text that is
    /// no number (`0b1.5` is `b1.5`): it is written as OCaml writes it
    /// (THREE_TREES 11.4, "forms where OCaml's program does not run").
    /// O(length of the text).
    pub(super) fn float_literal(&mut self, text: &str) -> Expression<'a> {
        self.text.clear();
        normalize_float_literal_for_js_into(text, &mut self.text);
        let Ok(value) = self.text.parse::<f64>() else {
            return Expression::new_identifier(SPAN, self.ast.allocator().alloc_str(&self.text), &self.ast);
        };
        let literal = if value.is_nan() {
            Expression::new_identifier(SPAN, "NaN", &self.ast)
        } else if value.is_infinite() && !self.text.contains(|c: char| c.is_ascii_digit()) {
            Expression::new_identifier(SPAN, "Infinity", &self.ast)
        } else {
            self.numeric(value.abs())
        };
        if value.is_sign_negative() { self.negation(literal) } else { literal }
    }

    /// `!value`, as given (J-E8 is a rule, not this constructor). O(1).
    pub fn not(&mut self, value: J<'a>) -> J<'a> {
        let row = Row {
            flags: of_operand(value.row, PURITY | flag::DELAY_SAFE),
            kind: Kind::Not,
            aux: 0,
            payload: 0,
        };
        let expr = Expression::new_unary_expression(
            SPAN,
            UnaryOperator::LogicalNot,
            value.expr,
            &self.ast,
        );
        self.attach(expr, row)
    }

    /// `~value`. O(1).
    pub fn bnot(&mut self, value: J<'a>) -> J<'a> {
        let row = Row {
            flags: of_operand(value.row, PURITY | flag::DELAY_SAFE),
            kind: Kind::Bnot,
            aux: 0,
            payload: 0,
        };
        let expr = Expression::new_unary_expression(
            SPAN,
            UnaryOperator::BitwiseNot,
            value.expr,
            &self.ast,
        );
        self.attach(expr, row)
    }

    /// `typeof value`. O(1).
    pub fn typeof_(&mut self, value: J<'a>) -> J<'a> {
        let row = Row {
            flags: of_operand(value.row, PURITY | flag::DELAY_SAFE),
            kind: Kind::Typeof,
            aux: 0,
            payload: 0,
        };
        let expr =
            Expression::new_unary_expression(SPAN, UnaryOperator::Typeof, value.expr, &self.ast);
        self.attach(expr, row)
    }

    /// The nullish test, printed `value == null` (A.7). O(1).
    pub fn is_nullish(&mut self, value: J<'a>) -> J<'a> {
        let row = Row {
            flags: of_operand(value.row, PURITY | flag::DELAY_SAFE),
            kind: Kind::IsNullish,
            aux: 0,
            payload: 0,
        };
        let null = Expression::new_null_literal(SPAN, &self.ast);
        let expr = Expression::new_binary_expression(
            SPAN,
            value.expr,
            BinaryOperator::Equality,
            null,
            &self.ast,
        );
        self.attach(expr, row)
    }

    /// `left in right`. O(1).
    pub fn in_(&mut self, left: J<'a>, right: J<'a>) -> J<'a> {
        let row =
            Row { flags: of_both(left.row, right.row, PURITY), kind: Kind::In, aux: 0, payload: 0 };
        let expr = Expression::new_binary_expression(
            SPAN,
            left.expr,
            BinaryOperator::In,
            right.expr,
            &self.ast,
        );
        self.attach(expr, row)
    }

    /// The string concatenation `left + right`, as given (J-E1 is a rule).
    /// O(1).
    pub fn str_append(&mut self, left: J<'a>, right: J<'a>) -> J<'a> {
        let flags = of_both(left.row, right.row, PURITY | flag::DELAY_SAFE);
        let row = Row { flags, kind: Kind::StrAppend, aux: 0, payload: 0 };
        let expr = Expression::new_binary_expression(
            SPAN,
            left.expr,
            BinaryOperator::Addition,
            right.expr,
            &self.ast,
        );
        self.attach(expr, row)
    }

    /// The binary operation as given (J-E4 is a rule, not this constructor);
    /// `=` is an assignment. What prints in another form is marked for the
    /// seal, which writes it, since a substitution can still complete it: a
    /// chain whose right operand is a chain of the same operator, `0 - x` and
    /// `x === null || x === undefined`. Panics on an assignment to what is
    /// neither a name nor a member, and on the binary bitwise-not: the lowering
    /// makes neither. O(1).
    pub fn bin(&mut self, op: BinOp, left: J<'a>, right: J<'a>) -> J<'a> {
        debug_assert!(left.row.kind != Kind::Spread && right.row.kind != Kind::Spread, "{MISPLACED_SPREAD}");
        let row = Self::bin_row(op, left.row, right.row);
        let expr = match op {
            BinOp::And | BinOp::Or => {
                let operator =
                    if op == BinOp::And { LogicalOperator::And } else { LogicalOperator::Or };
                Expression::new_logical_expression(SPAN, left.expr, operator, right.expr, &self.ast)
            }
            BinOp::Eq => {
                let target = match left.expr {
                    Expression::StaticMemberExpression(m) => {
                        AssignmentTarget::StaticMemberExpression(m)
                    }
                    Expression::ComputedMemberExpression(m) => {
                        AssignmentTarget::ComputedMemberExpression(m)
                    }
                    Expression::Identifier(id) => AssignmentTarget::AssignmentTargetIdentifier(id),
                    _ => panic!("an assignment to what is neither a name nor a member"),
                };
                Expression::new_assignment_expression(
                    SPAN,
                    AssignmentOperator::Assign,
                    target,
                    right.expr,
                    &self.ast,
                )
            }
            _ => {
                let operator = binary_operator(op).expect("an operator of two operands");
                Expression::new_binary_expression(SPAN, left.expr, operator, right.expr, &self.ast)
            }
        };
        self.attach(expr, row)
    }

    /// The row of `left op right` ([`Builder::bin`]). O(1).
    pub(super) fn bin_row(op: BinOp, left: Row, right: Row) -> Row {
        let mut row = Row { flags: bin_flags(op, left, right), kind: Kind::Bin, aux: op as u8, payload: 0 };
        if nests(row, right) || op == BinOp::Minus && is_zero(left) {
            row.flags |= flag::SEAL;
        }
        row
    }

    /// `test ? then : otherwise`, as given (J-E7 is a rule). O(1).
    pub fn cond(&mut self, test: J<'a>, then: J<'a>, otherwise: J<'a>) -> J<'a> {
        let all = test.row.flags & then.row.flags & otherwise.row.flags;
        let any = test.row.flags | then.row.flags | otherwise.row.flags;
        let flags = (all & (PURITY | flag::DELAY_SAFE | flag::DUPLICABLE)) | (any & INHERITED);
        let row = Row { flags, kind: Kind::Cond, aux: 0, payload: 0 };
        let expr = Expression::new_conditional_expression(
            SPAN,
            test.expr,
            then.expr,
            otherwise.expr,
            &self.ast,
        );
        self.attach(expr, row)
    }

    /// `first, second`, as given (J-M1 is a rule): a sequence of two. A
    /// sequence with a sequence as operand is marked for the seal, which
    /// writes one flat list. O(1).
    pub fn seq(&mut self, first: J<'a>, second: J<'a>) -> J<'a> {
        let mut flags = of_both(first.row, second.row, PURITY | flag::SUBEXPR);
        if first.row.kind == Kind::Seq || second.row.kind == Kind::Seq {
            flags |= flag::SEAL;
        }
        let mut expressions = ArenaVec::with_capacity_in(2, &self.ast);
        expressions.push(first.expr);
        expressions.push(second.expr);
        let expr = Expression::new_sequence_expression(SPAN, expressions, &self.ast);
        self.attach(expr, Row { flags, kind: Kind::Seq, aux: 0, payload: 0 })
    }

    /// `object.name`, or `object["name"]` when the name is no identifier
    /// (A.7, property access). `position` is the field's position in its
    /// block; `tag` says the read is of a block's tag. O(length of the
    /// name).
    pub fn dot(&mut self, object: J<'a>, name: &str, position: Option<u32>, tag: bool) -> J<'a> {
        let row = Self::dot_row(object.row, position.map_or(0, |p| p + 1), u8::from(tag));
        let expr = if tag { self.tag_read(object.expr, name) } else { self.member(object.expr, name) };
        self.attach(expr, row)
    }

    /// The row of a member read of `object` (the `Dot` row of the table):
    /// `payload` is the position plus one, zero for none; `aux` the tag
    /// bit. O(1).
    fn dot_row(object: Row, payload: u32, aux: u8) -> Row {
        let mut flags = of_operand(object, PURITY);
        if payload != 0 && object.has(flag::DUPLICABLE) {
            flags |= flag::DUPLICABLE;
        }
        Row { flags, kind: Kind::Dot, aux, payload }
    }

    /// The id of the node built last: a key (the lowering's `Js::id`).
    /// O(1).
    fn last_id(&self) -> u32 {
        self.rows.len() as u32 - 1
    }

    /// A new leaf with the node and the row of the leaf `leaf`, which
    /// stays where it is (the lowering's `Js::copy_leaf`). The row is the
    /// original's: a leaf has every flag from its constructor, and no
    /// function of the builder changes a row afterwards. O(1) but for a
    /// string, a bigint, a name, a JSON literal and a template without
    /// interpolation, whose text is copied into the arena: O(length). The
    /// tree of a JSON literal is copied by recursion on its nesting, as
    /// [`Builder::json`] parses it.
    /// Panics when `leaf` is not a `Var`, `Named`, `Qualified`, `Number`, `Str`, `Bool`,
    /// `Null`, `Undefined`, `Json` or a `Template` without interpolation.
    #[cfg_attr(not(test), expect(dead_code, reason = "the lowering calls it (T6v)"))]
    pub fn copy_leaf(&mut self, leaf: &Expression<'a>) -> J<'a> {
        let row = self.row(leaf);
        assert!(
            matches!(
                row.kind,
                Kind::Var | Kind::Named | Kind::Qualified | Kind::Number | Kind::Str | Kind::Bool | Kind::Null | Kind::Undefined | Kind::Json
            ) || (row.kind == Kind::Template && row.aux == 1),
            "a copy of a leaf that is a {:?}",
            row.kind
        );
        // With its semantic ids: a reference is printed through its
        // reference id, which a plain clone leaves out.
        let expr = leaf.clone_in_with_semantic_ids(self.ast.allocator());
        let copy = self.attach(expr, row);
        if row.has(flag::COMMENT) { self.commented(copy, self.comment_of(leaf)) } else { copy }
    }

    /// A copy of a chain of member reads (the lowering's
    /// `Js::copy_members`): of the reads from `chain` down to the first
    /// node that is not a `Dot`, and of that node, a leaf
    /// ([`Builder::copy_leaf`]). Each read is written again from the
    /// innermost out with the property, the position and the tag bit of
    /// its original, and its row is computed from the row of the copy
    /// below it, as [`Builder::dot`] computes it. `made` is given the id
    /// of each node made, in that order. `chain` is the caller's node (a
    /// handle's, or one inside a statement it holds) and stays whole.
    ///
    /// One step per node made; the chain is read once more on the way
    /// down, which counts nothing. A property is copied into the arena
    /// (O(length of its name)). Allocates outside the arena only when the
    /// chain is deeper than any copied before (`Builder::members`).
    #[cfg_attr(not(test), expect(dead_code, reason = "the lowering calls it (T6v)"))]
    pub fn copy_members(&mut self, chain: &Expression<'a>, mut made: impl FnMut(u32)) -> J<'a> {
        let base = self.members.len();
        let mut at = chain;
        loop {
            let row = self.row(at);
            if row.kind != Kind::Dot {
                break;
            }
            let (property, object) = match at {
                Expression::StaticMemberExpression(member) => (
                    Property::Static(member.property.clone_in(self.ast.allocator())),
                    &member.object,
                ),
                Expression::ComputedMemberExpression(member) => (
                    Property::Computed(member.expression.clone_in(self.ast.allocator())),
                    &member.object,
                ),
                _ => unreachable!("a `Dot` is built as a member expression"),
            };
            self.members.push((property, row.aux, row.payload));
            at = object;
        }
        let mut copy = self.copy_leaf(at);
        made(self.last_id());
        while self.members.len() > base {
            let (property, aux, payload) = self.members.pop().expect("a member read");
            let row = Self::dot_row(copy.row, payload, aux);
            let expr = match property {
                Property::Static(property) => {
                    Expression::new_static_member_expression(SPAN, copy.expr, property, false, &self.ast)
                }
                Property::Computed(key) => {
                    Expression::new_computed_member_expression(SPAN, copy.expr, key, false, &self.ast)
                }
            };
            copy = self.attach(expr, row);
            made(self.last_id());
        }
        copy
    }

    /// `value.length`. O(1).
    pub fn length(&mut self, value: J<'a>) -> J<'a> {
        let row =
            Row { flags: of_operand(value.row, PURITY), kind: Kind::Length, aux: 0, payload: 0 };
        let property = IdentifierName::new(SPAN, "length", &self.ast);
        let expr =
            Expression::new_static_member_expression(SPAN, value.expr, property, false, &self.ast);
        self.attach(expr, row)
    }

    /// `object[index]`. O(1).
    pub fn index(&mut self, object: J<'a>, index: J<'a>) -> J<'a> {
        let flags = of_both(object.row, index.row, PURITY | flag::SUBEXPR | flag::DUPLICABLE);
        let row = Row { flags, kind: Kind::Index, aux: 0, payload: 0 };
        let expr = Expression::new_computed_member_expression(
            SPAN,
            object.expr,
            index.expr,
            false,
            &self.ast,
        );
        self.attach(expr, row)
    }

    /// The operands pushed from here on belong to the next list
    /// constructor. O(1).
    pub fn mark(&self) -> Mark {
        Mark(self.operands.len() as u32)
    }

    /// One operand of the list being collected. O(1): a move of 24 bytes
    /// onto the builder's stack.
    pub fn push(&mut self, operand: J<'a>) {
        self.operands.push(operand);
    }

    /// `callee(arguments since mark)`. `info` is the lowering's call
    /// information; `pure` writes the pure annotation. A call is pure only
    /// as `Array.isArray(x)` over a pure `x` (B:164). The row's `aux` is 1
    /// when the one argument is the unit value, which is not printed: it is
    /// what tells `f(())` from `f` without an argument. One step per
    /// argument.
    pub fn call(&mut self, callee: J<'a>, mark: Mark, info: u32, pure: bool) -> J<'a> {
        let start = mark.0 as usize;
        let count = self.operands.len() - start;
        let is_array = self.is_array_is_array(&callee.expr);
        // A call whose only argument is the unit value prints `f()`.
        let unit = count == 1 && {
            let row = self.operands[start].row;
            row.kind == Kind::Undefined && row.aux == 1
        };
        let mut arguments = ArenaVec::with_capacity_in(if unit { 0 } else { count }, &self.ast);
        let mut flags = callee.row.flags & INHERITED;
        let mut argument_purity = PURITY;
        for operand in self.operands.drain(start..) {
            flags |= operand.row.flags & INHERITED;
            argument_purity &= operand.row.flags;
            if !unit {
                arguments.push(shape::argument(operand, &self.ast));
            }
        }
        self.steps += count as u64;
        if count == 1 && is_array {
            flags |= argument_purity;
        }
        let mut node = CallExpression::new(SPAN, callee.expr, None, arguments, false, &self.ast);
        node.pure = pure;
        let expr = Expression::CallExpression(oxc_allocator::Box::new_in(node, &self.ast));
        self.attach(expr, Row { flags, kind: Kind::Call, aux: u8::from(unit), payload: info })
    }

    /// `new callee(arguments since mark)`. One step per argument.
    pub fn new_(&mut self, callee: J<'a>, mark: Mark) -> J<'a> {
        let start = mark.0 as usize;
        let count = self.operands.len() - start;
        let mut arguments = ArenaVec::with_capacity_in(count, &self.ast);
        let mut flags = callee.row.flags & INHERITED;
        for operand in self.operands.drain(start..) {
            flags |= operand.row.flags & INHERITED;
            arguments.push(shape::argument(operand, &self.ast));
        }
        self.steps += count as u64;
        let expr = Expression::new_new_expression(SPAN, callee.expr, None, arguments, &self.ast);
        self.attach(expr, Row { flags, kind: Kind::New, aux: 0, payload: 0 })
    }
}

/// T6b: statements and statement lists.
impl<'a> Builder<'a> {
    /// Room for `statements` statements in lists in flight and `staged`
    /// staged ones: at most two allocations, none when the capacity is
    /// there.
    #[cfg_attr(not(test), expect(dead_code, reason = "the lowering calls it (T6v)"))]
    pub fn reserve_statements(&mut self, statements: usize, staged: usize) {
        self.pool.reserve(statements);
        self.staged.reserve(staged);
    }

    /// The row of a statement that is inside a list of the tree. O(1).
    pub fn statement_row(&self, stmt: &Statement<'a>) -> Row {
        self.rows[stmt.node_id().index()]
    }

    /// Give `stmt` the next `node_id`, push its row and count the step: the
    /// statement twin of [`Builder::attach`]. O(1).
    pub(super) fn attach_statement(&mut self, stmt: Statement<'a>, row: Row) -> S<'a> {
        debug_assert!(
            {
                let mut placed = true;
                Self::each_own(&stmt, |value| placed &= self.row(value).kind != Kind::Spread);
                placed
            },
            "{MISPLACED_SPREAD}"
        );
        stmt.set_node_id(NodeId::from_usize(self.rows.len()));
        self.rows.push(row);
        self.steps += 1;
        S { stmt, row }
    }

    /// The statements of `list` moved out of the pool into an arena vector
    /// of exactly that length, and the union of their rows' flags (read in
    /// the pool, not the table). One step and one move of 24 bytes per
    /// statement; panics on a statement taken before.
    pub(super) fn drain(&mut self, list: List) -> (ArenaVec<'a, Statement<'a>>, u16) {
        let mut body = ArenaVec::with_capacity_in(list.len(), &self.ast);
        let mut flags = 0;
        let start = list.start as usize;
        for slot in &mut self.pool[start..start + list.len()] {
            let statement = slot.take().expect("a statement taken twice");
            flags |= statement.row.flags;
            body.push(statement.stmt);
        }
        self.steps += list.len() as u64;
        (body, flags)
    }

    /// `{ list }` as a block statement of the print form, without a row of
    /// its own (the row is that of the constructor that writes it), and the
    /// union of its statements' flags. As [`Builder::drain`].
    pub(super) fn block_of(&mut self, list: List) -> (Statement<'a>, u16) {
        let (body, flags) = self.drain(list);
        (Statement::new_block_statement(SPAN, body, &self.ast), flags)
    }

    /// The row of a statement of `kind` that holds what has `flags`: their
    /// `HAS_FUN`, `SEAL` and `HAS_GLOBAL`, and no other flag. O(1).
    pub(super) fn statement(kind: Kind, flags: u16) -> Row {
        Row { flags: flags & INHERITED, kind, aux: 0, payload: 0 }
    }

    /// The slot of statement `index` of `list` in the pool. O(1). Panics
    /// when the index is outside the list.
    fn slot(&self, list: List, index: usize) -> &Option<S<'a>> {
        assert!(index < list.len(), "statement {index} of a list of {}", list.len());
        &self.pool[list.start as usize + index]
    }

    /// The statements staged from here on belong to the next
    /// [`Builder::list`]. O(1).
    pub fn stage_mark(&self) -> Mark {
        Mark(self.staged.len() as u32)
    }

    /// One statement of the list being collected. O(1): a move of 24 bytes.
    pub fn stage(&mut self, statement: S<'a>) {
        self.staged.push(statement);
    }

    /// The statements staged since `mark`, as a list in flight. One step
    /// and one move of 24 bytes per statement.
    pub fn list(&mut self, mark: Mark) -> List {
        let start = self.pool.len() as u32;
        let len = (self.staged.len() - mark.0 as usize) as u32;
        self.pool.extend(self.staged.drain(mark.0 as usize..).map(Some));
        self.steps += u64::from(len);
        List { start, len }
    }

    /// The row of statement `index` of `list`. O(1). Panics when the
    /// statement was taken.
    #[cfg_attr(not(test), expect(dead_code, reason = "the lowering calls it (T6v)"))]
    pub fn row_at(&self, list: List, index: usize) -> Row {
        self.statement_at(list, index).row
    }

    /// The row of the last statement of `list`: what "ends in `return`"
    /// reads (J-S3, rule 6). O(1).
    #[cfg_attr(not(test), expect(dead_code, reason = "the lowering calls it (T6v)"))]
    pub fn last_row(&self, list: List) -> Option<Row> {
        (!list.is_empty()).then(|| self.row_at(list, list.len() - 1))
    }

    /// Statement `index` of `list`, by reference: the statement stays in
    /// the list, and no other statement of it is read. It is what the
    /// lowering's `JsStmt::with_stmt_at` gives its reader on the builder.
    /// O(1): one indexed read of the pool; counts no step. Panics when the
    /// statement was taken.
    pub fn statement_at(&self, list: List, index: usize) -> &S<'a> {
        self.slot(list, index).as_ref().expect("a statement taken twice")
    }

    /// Take statement `index` out of `list`. O(1): a move of 24 bytes.
    /// Panics when it was taken before.
    pub fn take(&mut self, list: List, index: usize) -> S<'a> {
        assert!(index < list.len(), "statement {index} of a list of {}", list.len());
        self.pool[list.start as usize + index].take().expect("a statement taken twice")
    }

    /// Put `statement` where statement `index` of `list` was taken. O(1).
    /// Panics when it was not.
    pub(super) fn put(&mut self, list: List, index: usize, statement: S<'a>) {
        assert!(index < list.len(), "statement {index} of a list of {}", list.len());
        let old = self.pool[list.start as usize + index].replace(statement);
        assert!(old.is_none(), "a statement put where one is");
    }

    /// The statements of `list` as the body of a program or a function,
    /// consuming the list. One step per statement.
    pub fn statements_of(&mut self, list: List) -> ArenaVec<'a, Statement<'a>> {
        self.drain(list).0
    }

    /// The expression statement `value;`, as given (J-S1 is a rule). Raw
    /// JavaScript is written as a statement there. O(1).
    pub fn exp(&mut self, value: J<'a>) -> S<'a> {
        self.place(value.row, RawContext::Statement);
        let row = Self::statement(Kind::Exp, value.row.flags);
        let stmt = Statement::new_expression_statement(SPAN, value.expr, &self.ast);
        self.attach_statement(stmt, row)
    }

    /// `return value;`. The value is always written: a unit function's
    /// final `return` is dropped by the seal. O(1).
    pub fn return_(&mut self, value: J<'a>) -> S<'a> {
        let row = Self::statement(Kind::Return, value.row.flags);
        let stmt = Statement::new_return_statement(SPAN, Some(value.expr), &self.ast);
        self.attach_statement(stmt, row)
    }

    /// `throw value;`; an exception block gets the field `Error: new
    /// Error()` ([`Builder::with_stack`]). O(1).
    pub fn throw(&mut self, value: J<'a>) -> S<'a> {
        let value = self.with_stack(value);
        let row = Self::statement(Kind::Throw, value.row.flags);
        let stmt = Statement::new_throw_statement(SPAN, value.expr, &self.ast);
        self.attach_statement(stmt, row)
    }

    /// `let variable = value;`, the binder printed through the name table
    /// (the symbol id is the variable's index). `kind` is the `aux` of a
    /// `Declare`: the `LetKind` in its low two bits and the `UsedStats`
    /// above them ([`Builder::status`]). Whether the declaration prints,
    /// and as what, is the seal's. O(1).
    pub fn declare(&mut self, variable: u32, kind: u8, value: Option<J<'a>>) -> S<'a> {
        let flags = value.as_ref().map_or(0, |value| value.row.flags);
        if let Some(value) = &value {
            if value.row.kind == Kind::Var {
                // The id `attach_statement` gives this declaration.
                self.aliases.push((self.rows.len() as u32, value.row.payload));
            }
        }
        let row = Row { aux: kind, payload: variable, ..Self::statement(Kind::Declare, flags) };
        let declarator = self.declarator(variable, value.map(|value| value.expr));
        let mut declarations = ArenaVec::with_capacity_in(1, &self.ast);
        declarations.push(declarator);
        let stmt = Statement::new_variable_declaration(
            SPAN,
            VariableDeclarationKind::Let,
            declarations,
            false,
            &self.ast,
        );
        self.attach_statement(stmt, row)
    }

    /// `if (test) { then } else { otherwise }`, as given (J-S3 is a rule):
    /// both blocks are written, an empty one too. One step per statement
    /// of the two lists.
    pub fn if_(&mut self, test: J<'a>, then: List, otherwise: List) -> S<'a> {
        let (consequent, then_flags) = self.block_of(then);
        let (alternate, otherwise_flags) = self.block_of(otherwise);
        let row = Self::statement(Kind::If, test.row.flags | then_flags | otherwise_flags);
        let stmt =
            Statement::new_if_statement(SPAN, test.expr, consequent, Some(alternate), &self.ast);
        self.attach_statement(stmt, row)
    }

    /// The block statement `{ list }`. One step per statement.
    pub fn block(&mut self, list: List) -> S<'a> {
        let (stmt, flags) = self.block_of(list);
        self.attach_statement(stmt, Self::statement(Kind::Block, flags))
    }

    /// `while (test) { body }`, under the label of the id `label` when given
    /// ([`Builder::write_label`]). One step per statement of the body.
    pub fn while_(&mut self, label: Option<u32>, test: J<'a>, body: List) -> S<'a> {
        let (body, body_flags) = self.block_of(body);
        let row = Self::statement(Kind::While, test.row.flags | body_flags);
        let stmt = Statement::new_while_statement(SPAN, test.expr, body, &self.ast);
        let stmt = self.labelled(label, stmt);
        self.attach_statement(stmt, row)
    }

    /// `break;` or `break label;`, the label by its id
    /// ([`Builder::write_label`]). O(1).
    pub fn break_(&mut self, label: Option<u32>) -> S<'a> {
        let label = label.map(|label| self.label(label));
        let stmt = Statement::new_break_statement(SPAN, label, &self.ast);
        self.attach_statement(stmt, Self::statement(Kind::Break, 0))
    }

    /// `continue;` or `continue label;`, as [`Builder::break_`]. O(1).
    pub fn continue_(&mut self, label: Option<u32>) -> S<'a> {
        let label = label.map(|label| self.label(label));
        let stmt = Statement::new_continue_statement(SPAN, label, &self.ast);
        self.attach_statement(stmt, Self::statement(Kind::Continue, 0))
    }

    /// `debugger;`. O(1).
    pub fn debugger(&mut self) -> S<'a> {
        let stmt = Statement::new_debugger_statement(SPAN, &self.ast);
        self.attach_statement(stmt, Self::statement(Kind::Debugger, 0))
    }
}

/// What the lowering's export fold reads and edits where its rows are
/// (THREE_TREES 11.4, "T6x-e and T6x-f: the fold reads where its rows
/// are"): the statements of a block the caller holds, the references to a
/// variable in a statement, and the alias of a declaration.
///
/// A statement inside a block is the node alone: its row is in the table
/// ([`Builder::statement_row`]). So the read by reference gives the node,
/// and the lowering's `JsStmt::with_block_stmt`, which lends a statement
/// handle, needs a handle that is the node (T6v, decision 3 there).
#[cfg_attr(not(test), expect(dead_code, reason = "the lowering calls it (T6v)"))]
impl<'a> Builder<'a> {
    /// The statements of the block statement `block`. O(1). Panics on a
    /// statement that is not a block.
    fn body<'s>(block: &'s S<'a>) -> &'s ArenaVec<'a, Statement<'a>> {
        let Statement::BlockStatement(node) = &block.stmt else { panic!("not a block statement") };
        &node.body
    }

    /// [`Builder::body`], to be changed. O(1).
    fn body_mut<'s>(block: &'s mut S<'a>) -> &'s mut ArenaVec<'a, Statement<'a>> {
        let Statement::BlockStatement(node) = &mut block.stmt else { panic!("not a block statement") };
        &mut node.body
    }

    /// The number of statements of the block statement `block`, a hole
    /// counted (the lowering's `JsStmt::block_len`). O(1); counts no step.
    pub fn block_len(&self, block: &S<'a>) -> usize {
        Self::body(block).len()
    }

    /// Statement `index` of the block statement `block`, read where it is
    /// (the lowering's `JsStmt::with_block_stmt`): the node by reference;
    /// its row is [`Builder::statement_row`] of it. O(1): one indexed
    /// read; counts no step. Panics on an index outside the block and on a
    /// hole.
    pub fn block_statement<'s>(&self, block: &'s S<'a>, index: usize) -> &'s Statement<'a> {
        let statement = &Self::body(block)[index];
        assert!(!matches!(statement, Statement::EmptyStatement(_)), "a statement taken out of its block");
        statement
    }

    /// Statement `index` of the block statement `block`, lent to be
    /// changed where it is (the lowering's `JsStmt::lend_block_stmt`).
    /// O(1); counts no step. Panics as [`Builder::block_statement`] does.
    pub fn block_statement_mut<'s>(&mut self, block: &'s mut S<'a>, index: usize) -> &'s mut Statement<'a> {
        let statement = &mut Self::body_mut(block)[index];
        assert!(!matches!(statement, Statement::EmptyStatement(_)), "a statement taken out of its block");
        statement
    }

    /// Statement `index` of the block statement `block` moved out (the
    /// lowering's `JsStmt::take_block_stmt`). The slot keeps a hole: an
    /// empty statement, which no constructor of the builder makes, so the
    /// statements after it keep their indexes and a hole is told from a
    /// statement. A block with a hole is read by the functions of this
    /// block and released; it is not given to a list, so the hole is never
    /// printed. One step; O(1): a move of 16 bytes and one node of the
    /// arena for the hole. Panics on an index outside the block and on a
    /// hole.
    pub fn take_from_block(&mut self, block: &mut S<'a>, index: usize) -> S<'a> {
        let hole = Statement::new_empty_statement(SPAN, &self.ast);
        let slot = &mut Self::body_mut(block)[index];
        assert!(!matches!(slot, Statement::EmptyStatement(_)), "a statement taken out of its block");
        let stmt = std::mem::replace(slot, hole);
        self.steps += 1;
        let row = self.statement_row(&stmt);
        S { stmt, row }
    }

    /// The variable the declaration with the id `id` binds its own to,
    /// when its initialiser is a reference (the lowering's
    /// `JsStmt::alias_at`). The id is a key: the node is not found. A
    /// binary search among the declarations whose initialiser is a
    /// reference: O(log of their number); counts no step.
    pub fn alias_at(&self, id: u32) -> Option<u32> {
        let at = self.aliases.binary_search_by_key(&id, |&(declaration, _)| declaration).ok()?;
        Some(self.aliases[at].1).filter(|variable| *variable != NO_ALIAS)
    }

    /// The declaration `id` binds no alias any more. O(log of the alias
    /// declarations): its entry stays, dead.
    pub(super) fn forget_alias(&mut self, id: u32) {
        if let Ok(at) = self.aliases.binary_search_by_key(&id, |&(declaration, _)| declaration) {
            self.aliases[at].1 = NO_ALIAS;
        }
    }

    /// Record that the initialiser of the declaration `id` is now `value`:
    /// what [`Builder::substitute`] does when it replaces one. O(log of
    /// the alias declarations).
    fn realias(&mut self, id: u32, value: Row) {
        if let Ok(at) = self.aliases.binary_search_by_key(&id, |&(declaration, _)| declaration) {
            self.aliases[at].1 = if value.kind == Kind::Var { value.payload } else { NO_ALIAS };
        }
    }

    /// Replace references to `variable` inside the statement `statement`,
    /// which the caller holds, each by what `make` gives: at most `uses`,
    /// and the walk stops at the last (the lowering's
    /// `JsStmt::substitute`). Returns the number replaced. A reference is
    /// a `Var` node of exactly that variable; what replaces it is not
    /// entered. The statement stays where it is and keeps its id. Of the
    /// rows of the nodes above a replaced reference the facts the rules
    /// read are not written again: the lowering replaces a strictly pure
    /// reference by a strictly pure expression after the last rule that
    /// reads them ran. (One can be out of date then, to the safe side: a
    /// division is pure once its divisor is a literal.) The flags a node holds when an operand holds them
    /// (`HAS_FUN`, `SEAL`, `HAS_GLOBAL`) are written: what replaces a
    /// reference can be a reference to a JavaScript global, and the
    /// replay's descent, which runs after the fold, is pruned by the flag
    /// ([`Builder::below`]). They go into the row of every node and
    /// statement from the reference up to `statement`, and into the
    /// handle's row.
    ///
    /// Where the form of a node depends on whether its direct operand is
    /// `undefined`, the node gets the form its constructor gives it, since
    /// OCaml decides when it prints: an optional field of a block is left
    /// out ([`Builder::leave_out`]), and the one argument of a call or of
    /// `Primitive_option.some` is dropped when it is the unit value. These
    /// references are replaced where their parent is read, so with fewer
    /// `uses` than references they come before the others below it.
    ///
    /// One step per node the walk reads, until the last reference
    /// replaced: O(nodes of the statement); and, for a replacement that
    /// brings such a flag, one store per node above it; for a block that
    /// leaves a field out, one step per operand it leaves out then (the path from the
    /// statement to the node in hand is kept in [`Builder::path`], one
    /// entry a level). The work stack is one vector of the call (its
    /// references borrow the statement, so the builder cannot keep it):
    /// one allocation a call that has a use to replace, none per node.
    /// Panics on a node no constructor of the builder makes: the slice
    /// that adds a constructor adds its arm.
    pub fn substitute(
        &mut self,
        statement: &mut S<'a>,
        variable: u32,
        uses: u32,
        mut make: impl FnMut(&mut Self) -> J<'a>,
    ) -> u32 {
        let mut replaced = 0;
        if uses == 0 {
            return replaced;
        }
        let (mut path, mut depths) = (std::mem::take(&mut self.path), std::mem::take(&mut self.depths));
        // The inherited flags the replacements brought, and the depth of
        // what was pushed since the last pop: one below the node read.
        let (mut added, mut below) = (0, 0);
        let mut work = vec![Pending::Statement(&mut statement.stmt)];
        while !work.is_empty() {
            depths.resize(work.len(), below);
            let (pending, depth) = (work.pop().expect("a pending node"), depths.pop().expect("its depth") as usize);
            below = depth as u32 + 1;
            path.truncate(depth);
            self.steps += 1;
            let expr = match pending {
                Pending::Statement(statement) => {
                    let id = statement.node_id().index() as u32;
                    path.push(id);
                    match statement {
                        Statement::ExpressionStatement(node) => {
                            // Raw JavaScript is written as a statement here.
                            if self.is_reference(&node.expression, variable) {
                                let copy = make(self);
                                self.place(copy.row, RawContext::Statement);
                                added |= self.inherit(&path, copy.row);
                                node.expression = copy.expr;
                                replaced += 1;
                            } else {
                                work.push(Pending::Expression(&mut node.expression));
                            }
                        }
                        Statement::ReturnStatement(node) => {
                            work.extend(node.argument.as_mut().map(Pending::Expression))
                        }
                        Statement::ThrowStatement(node) => work.push(Pending::Expression(&mut node.argument)),
                        Statement::VariableDeclaration(node) => {
                            for declarator in node.declarations.iter_mut() {
                                let Some(init) = &mut declarator.init else { continue };
                                // The initialiser itself: the alias table
                                // names this declaration.
                                if self.is_reference(init, variable) {
                                    let copy = make(self);
                                    self.realias(id, copy.row);
                                    // The declaration is above it too.
                                    added |= self.inherit(&path, copy.row);
                                    *init = copy.expr;
                                    replaced += 1;
                                } else {
                                    work.push(Pending::Expression(init));
                                }
                            }
                        }
                        Statement::IfStatement(node) => {
                            let node = &mut **node;
                            work.push(Pending::Expression(&mut node.test));
                            work.push(Pending::Statement(&mut node.consequent));
                            work.extend(node.alternate.as_mut().map(Pending::Statement));
                        }
                        Statement::BlockStatement(node) => work.extend(node.body.iter_mut().map(Pending::Statement)),
                        Statement::WhileStatement(node) => {
                            let node = &mut **node;
                            work.push(Pending::Expression(&mut node.test));
                            work.push(Pending::Statement(&mut node.body));
                        }
                        Statement::LabeledStatement(node) => work.push(Pending::Statement(&mut node.body)),
                        Statement::ForStatement(node) => {
                            let node = &mut **node;
                            // The row of a labelled loop is its label's.
                            let row = path.iter().rev().find(|id| **id != 0).copied().expect("the row of the loop");
                            let replace = |b: &mut Self| {
                                (replaced < uses).then(|| {
                                    let copy = make(b);
                                    added |= b.inherit(&path, copy.row);
                                    replaced += 1;
                                    copy
                                })
                            };
                            let made = self.rows.len();
                            self.substitute_range(node, row as usize, variable, replace);
                            Self::each_of_range_mut(&mut node.init, &mut node.test, |value| {
                                // What `make` gave is not entered.
                                if value.node_id().index() < made {
                                    work.push(Pending::Expression(value));
                                }
                            });
                            work.push(Pending::Statement(&mut node.body));
                        }
                        Statement::ForOfStatement(node) => {
                            let node = &mut **node;
                            work.push(Pending::Expression(&mut node.right));
                            work.push(Pending::Statement(&mut node.body));
                        }
                        Statement::SwitchStatement(node) => {
                            let node = &mut **node;
                            work.push(Pending::Expression(&mut node.discriminant));
                            let statements = node.cases.iter_mut().flat_map(|case| case.consequent.iter_mut());
                            work.extend(statements.filter(|statement| !ends_case(statement)).map(Pending::Statement));
                        }
                        Statement::TryStatement(node) => {
                            let node = &mut **node;
                            let handler = node.handler.as_mut().map(|handler| &mut handler.body);
                            for block in [Some(&mut node.block), handler, node.finalizer.as_mut()].into_iter().flatten() {
                                work.extend(block.body.iter_mut().map(Pending::Statement));
                            }
                        }
                        Statement::BreakStatement(_)
                        | Statement::ContinueStatement(_)
                        | Statement::DebuggerStatement(_)
                        | Statement::EmptyStatement(_) => {}
                        _ => unreachable!("a statement no constructor of the builder makes"),
                    }
                    if replaced == uses {
                        break;
                    }
                    continue;
                }
                Pending::Expression(expr) => expr,
            };
            if self.is_reference(expr, variable) {
                let copy = make(self);
                added |= self.inherit(&path, copy.row);
                *expr = copy.expr;
                replaced += 1;
                if replaced == uses {
                    break;
                }
                continue;
            }
            let row = self.row(expr);
            if matches!(row.kind, Kind::Json | Kind::Qualified) {
                continue;
            }
            // The nodes from here on are what `make` gives: not entered.
            let made = self.rows.len();
            path.push(expr.node_id().index() as u32);
            match expr {
                Expression::UnaryExpression(node) => work.push(Pending::Expression(&mut node.argument)),
                Expression::BinaryExpression(node) => {
                    let node = &mut **node;
                    work.push(Pending::Expression(&mut node.left));
                    work.push(Pending::Expression(&mut node.right));
                }
                Expression::LogicalExpression(node) => {
                    let node = &mut **node;
                    work.push(Pending::Expression(&mut node.left));
                    work.push(Pending::Expression(&mut node.right));
                }
                Expression::ConditionalExpression(node) => {
                    let node = &mut **node;
                    work.push(Pending::Expression(&mut node.test));
                    work.push(Pending::Expression(&mut node.consequent));
                    work.push(Pending::Expression(&mut node.alternate));
                }
                Expression::SequenceExpression(node) => {
                    work.extend(node.expressions.iter_mut().map(Pending::Expression))
                }
                Expression::StaticMemberExpression(node) => work.push(Pending::Expression(&mut node.object)),
                Expression::ComputedMemberExpression(node) => {
                    let node = &mut **node;
                    work.push(Pending::Expression(&mut node.object));
                    work.push(Pending::Expression(&mut node.expression));
                }
                Expression::AssignmentExpression(node) => {
                    let node = &mut **node;
                    match &mut node.left {
                        AssignmentTarget::StaticMemberExpression(target) => {
                            work.push(Pending::Expression(&mut target.object))
                        }
                        AssignmentTarget::ComputedMemberExpression(target) => {
                            let target = &mut **target;
                            work.push(Pending::Expression(&mut target.object));
                            work.push(Pending::Expression(&mut target.expression));
                        }
                        // The target of an assignment is not a reference
                        // the lowering replaces: a moved variable is never
                        // assigned.
                        AssignmentTarget::AssignmentTargetIdentifier(_) => {}
                        _ => unreachable!("an assignment target no constructor of the builder makes"),
                    }
                    work.push(Pending::Expression(&mut node.right));
                }
                Expression::CallExpression(node) => {
                    let node = &mut **node;
                    if matches!(row.kind, Kind::Call | Kind::Optional)
                        && let [argument] = node.arguments.as_mut_slice()
                        && self.is_reference(shape::argument_value(argument), variable)
                    {
                        self.steps += 1;
                        let copy = make(self);
                        added |= self.inherit(&path, copy.row);
                        replaced += 1;
                        if copy.row.kind == Kind::Undefined && copy.row.aux == 1 {
                            node.arguments.clear();
                            if row.kind == Kind::Call {
                                self.rows[node.node_id.get().index()].aux = 1;
                            }
                        } else {
                            *shape::argument_value_mut(argument) = copy.expr;
                        }
                        if replaced == uses {
                            break;
                        }
                        work.push(Pending::Expression(&mut node.callee));
                        continue;
                    }
                    work.push(Pending::Expression(&mut node.callee));
                    for argument in node.arguments.iter_mut() {
                        each_part_mut(shape::argument_value_mut(argument), &mut |value| work.push(Pending::Expression(value)));
                    }
                }
                Expression::NewExpression(node) => {
                    let node = &mut **node;
                    work.push(Pending::Expression(&mut node.callee));
                    work.extend(node.arguments.iter_mut().map(|argument| Pending::Expression(shape::argument_value_mut(argument))));
                }
                Expression::Identifier(_)
                | Expression::NullLiteral(_)
                | Expression::BooleanLiteral(_)
                | Expression::StringLiteral(_)
                | Expression::NumericLiteral(_)
                | Expression::BigIntLiteral(_) => {}
                Expression::ParenthesizedExpression(node) => work.push(Pending::Expression(&mut node.expression)),
                Expression::AwaitExpression(node) => work.push(Pending::Expression(&mut node.argument)),
                Expression::ArrayExpression(node) => {
                    work.extend(node.elements.iter_mut().map(|element| Pending::Expression(shape::element_value_mut(element))))
                }
                Expression::ObjectExpression(node) => {
                    let node = &mut **node;
                    let mut undefined = false;
                    for field in node.properties.iter_mut().rev().filter(|field| shape::is_optional(field)) {
                        let value = shape::property_value_mut(field);
                        if replaced == uses || !self.is_reference(value, variable) {
                            continue;
                        }
                        self.steps += 1;
                        let copy = make(self);
                        added |= self.inherit(&path, copy.row);
                        replaced += 1;
                        undefined |= copy.row.kind == Kind::Undefined;
                        *value = copy.expr;
                    }
                    if undefined {
                        self.leave_out(node);
                    }
                    if replaced == uses {
                        break;
                    }
                    work.extend(
                        node.properties
                            .iter_mut()
                            .map(shape::property_value_mut)
                            .filter(|value| value.node_id().index() < made)
                            .map(Pending::Expression),
                    )
                }
                Expression::TemplateLiteral(node) => work.extend(node.expressions.iter_mut().map(Pending::Expression)),
                Expression::TaggedTemplateExpression(node) => {
                    let node = &mut **node;
                    work.push(Pending::Expression(&mut node.tag));
                    work.extend(node.quasi.expressions.iter_mut().map(Pending::Expression));
                }
                // The arrow a record rest calls: it holds no operand.
                Expression::ArrowFunctionExpression(node) if node.node_id.get() == NodeId::DUMMY => {}
                // The body of a function literal is a list by header, not
                // below its node ([`Builder::function`]): the walk that
                // enters it, as rows enter a `JFun`, is T6v's.
                Expression::ArrowFunctionExpression(_) => {
                    panic!("a substitution in a statement with a function literal is not built (T6v)")
                }
                _ => unreachable!("an expression no constructor of the builder makes"),
            }
        }
        drop(work);
        // A loop whose bound was replaced has another kind of bound.
        statement.row = self.statement_row(&statement.stmt);
        path.clear();
        depths.clear();
        (self.path, self.depths) = (path, depths);
        replaced
    }

    /// Give the rows of the nodes of `path` the flags a node holds when
    /// an operand holds them, of the row `brought` of an expression put
    /// below them ([`Builder::substitute`]); returns those flags. A node
    /// of a printed form without a row of its own (id 0) is passed. `SEAL`
    /// starts here when the node above the expression is not in print form
    /// over it, as in the node's constructor ([`nests`]). O(1)
    /// when there is no flag to give; else one store per
    /// node of the path.
    fn inherit(&mut self, path: &[u32], brought: Row) -> u16 {
        let parent = path.iter().rev().find(|id| **id != 0).map(|id| self.rows[*id as usize]);
        let seal = if parent.is_some_and(|parent| nests(parent, brought)) { flag::SEAL } else { 0 };
        let flags = brought.flags & INHERITED | seal;
        if flags != 0 {
            for &id in path {
                if id != 0 {
                    self.rows[id as usize].flags |= flags;
                }
            }
        }
        flags
    }

    /// The operands of `expr`, pushed on `out` in order: what a walk that
    /// reads an expression enters ([`Builder::each_operand`]). O(arity).
    fn operands_into<'s>(expr: &'s Expression<'a>, out: &mut Vec<&'s Expression<'a>>) {
        Self::each_operand(expr, |operand| out.push(operand));
    }

    /// The operands of `expr`, each given to `each` in order. Nothing for
    /// a leaf, and nothing for the identifier an assignment writes, which
    /// is no expression ([`Builder::assigned`]). O(arity); no allocation.
    /// A literal the printed form adds (the tag of a variant) is given like
    /// an operand: it has no row. A JSON literal is not given to this
    /// function: its parts are no operands, and its row's kind tells it.
    /// Panics on a node no constructor of the builder makes: the slice
    /// that adds a constructor adds its arm.
    pub(super) fn each_operand<'s>(expr: &'s Expression<'a>, mut each: impl FnMut(&'s Expression<'a>)) {
        match expr {
            Expression::UnaryExpression(node) => each(&node.argument),
            Expression::BinaryExpression(node) => {
                each(&node.left);
                each(&node.right);
            }
            Expression::LogicalExpression(node) => {
                each(&node.left);
                each(&node.right);
            }
            Expression::ConditionalExpression(node) => {
                each(&node.test);
                each(&node.consequent);
                each(&node.alternate);
            }
            Expression::SequenceExpression(node) => node.expressions.iter().for_each(each),
            Expression::StaticMemberExpression(node) => each(&node.object),
            Expression::ComputedMemberExpression(node) => {
                each(&node.object);
                each(&node.expression);
            }
            Expression::AssignmentExpression(node) => {
                match &node.left {
                    AssignmentTarget::StaticMemberExpression(target) => each(&target.object),
                    AssignmentTarget::ComputedMemberExpression(target) => {
                        each(&target.object);
                        each(&target.expression);
                    }
                    AssignmentTarget::AssignmentTargetIdentifier(_) => {}
                    _ => unreachable!("an assignment target no constructor of the builder makes"),
                }
                each(&node.right);
            }
            Expression::CallExpression(node) => {
                if let Some(callee) = shape::callee(&node.callee) {
                    each(callee);
                }
                for argument in &node.arguments {
                    each_part(shape::argument_value(argument), &mut each);
                }
            }
            Expression::NewExpression(node) => {
                each(&node.callee);
                for argument in &node.arguments {
                    each(shape::argument_value(argument));
                }
            }
            Expression::ParenthesizedExpression(node) => each(&node.expression),
            Expression::AwaitExpression(node) => each(&node.argument),
            Expression::ArrayExpression(node) => node.elements.iter().map(shape::element_value).for_each(each),
            Expression::ObjectExpression(node) => node.properties.iter().map(shape::property_value).for_each(each),
            Expression::TemplateLiteral(node) => node.expressions.iter().for_each(each),
            Expression::TaggedTemplateExpression(node) => {
                each(&node.tag);
                node.quasi.expressions.iter().for_each(each);
            }
            // A function literal has no operand: its body is a list by
            // header ([`Builder::function`]).
            Expression::Identifier(_)
            | Expression::NullLiteral(_)
            | Expression::BooleanLiteral(_)
            | Expression::StringLiteral(_)
            | Expression::NumericLiteral(_)
            | Expression::BigIntLiteral(_)
            | Expression::ArrowFunctionExpression(_) => {}
            _ => unreachable!("an expression no constructor of the builder makes"),
        }
    }

    /// Whether every operand of `expr` has a row of its own or is a leaf
    /// of a printed form: a literal the constructor writes beside its
    /// operands (the `null` of a nullish test, the key of a member read
    /// that is no identifier, the digits, `NaN` or `Infinity` under a
    /// negative literal, the tag of a variant). A
    /// node without a row reads the unused row 0, which has no flag, so
    /// the walks that are pruned by a flag ([`Builder::below`]) stop at
    /// it: an operand with `HAS_FUN` or `HAS_GLOBAL` wrapped in such a
    /// node would be hidden. What [`Builder::attach`] asserts in a debug
    /// build. O(arity); no allocation.
    fn operands_have_rows(expr: &Expression<'a>) -> bool {
        fn printed_leaf(expr: &Expression<'_>) -> bool {
            match expr {
                // An identifier without a row is `NaN` or `Infinity`.
                Expression::NullLiteral(_)
                | Expression::BooleanLiteral(_)
                | Expression::NumericLiteral(_)
                | Expression::BigIntLiteral(_)
                | Expression::StringLiteral(_)
                | Expression::Identifier(_) => true,
                // A negative numeric key of a member read; the negative
                // number a variant is tagged with.
                Expression::UnaryExpression(node) => {
                    node.operator == UnaryOperator::UnaryNegation
                        && node.argument.node_id() == NodeId::DUMMY
                        && matches!(
                            node.argument,
                            Expression::NumericLiteral(_) | Expression::BigIntLiteral(_) | Expression::Identifier(_)
                        )
                }
                _ => false,
            }
        }
        let mut all = true;
        Self::each_operand(expr, |operand| all &= operand.node_id() != NodeId::DUMMY || printed_leaf(operand));
        all
    }

    /// Whether every operand of `expr` that is a [`Kind::Spread`] is an
    /// element or an argument, where `...` is written: anywhere else it
    /// would print as the value it spreads. What [`Builder::attach`]
    /// asserts in a debug build; the constructors that return a `Result`
    /// refuse such an operand before. O(arity); no allocation.
    fn spreads_are_written(&self, expr: &Expression<'a>) -> bool {
        let arguments = |list: &ArenaVec<'a, Argument<'a>>| list.iter().filter(|a| a.is_spread()).count();
        let written = match expr {
            Expression::ArrayExpression(node) => node.elements.iter().filter(|e| e.is_spread()).count(),
            Expression::CallExpression(node) => arguments(&node.arguments),
            Expression::NewExpression(node) => arguments(&node.arguments),
            _ => 0,
        };
        let mut held = 0;
        Self::each_operand(expr, |operand| held += usize::from(self.row(operand).kind == Kind::Spread));
        held == written
    }

    /// Every reference and every function literal at or below `e`, each
    /// given to `visit` once with the builder, to read a row by id (the
    /// lowering's `Js::references`); a function literal is not entered. `e` is the caller's and is not changed.
    /// The identifier an assignment writes is a reference like any other,
    /// given before what the assigned value holds ([`Builder::assigned`]).
    /// Returns the number of nodes read. One read per node at or below `e`
    /// outside function literals, a node of a printed form without a row
    /// of its own (the operand of a negative literal) counted: O(nodes);
    /// counts no step. The work stack is the builder's kept storage
    /// ([`recycle`]): nothing is allocated once it has held an expression
    /// as wide and as deep.
    pub fn references(&mut self, e: &J<'a>, mut visit: impl FnMut(&Self, Reference)) -> u32 {
        let mut work: Vec<&Expression<'a>> = recycle(std::mem::take(&mut self.spare));
        let mut read = 0;
        work.push(&e.expr);
        while let Some(expr) = work.pop() {
            read += 1;
            let id = expr.node_id().index() as u32;
            let row = self.rows[id as usize];
            match row.kind {
                Kind::Var => visit(self, Reference::Var { variable: row.payload, id }),
                Kind::Named => visit(self, Reference::Named { id }),
                Kind::Fun => visit(self, Reference::Function(row.payload)),
                Kind::Json | Kind::Qualified | Kind::Raw => {}
                _ => {
                    // The identifier an assignment writes is no operand
                    // of the node: it is read here, before the value.
                    if let Some(target) = self.assigned(expr, row) {
                        read += 1;
                        visit(self, Reference::Var { variable: self.rows[target as usize].payload, id: target });
                    }
                    Self::operands_into(expr, &mut work);
                }
            }
        }
        self.spare = recycle(work);
        read
    }

    /// The id of the reference an assignment writes, when the node `expr`
    /// of row `row` is an assignment to an identifier: [`Builder::bin`]
    /// turns the reference it is given into the assignment's target,
    /// which keeps its `node_id` and its row but is no expression, so
    /// [`Builder::operands_into`] cannot give it. The walks that find
    /// references ([`Builder::references`], [`Builder::below`]) read it by
    /// this id, before the assigned value, as rows read the `Var` child of
    /// the assignment. O(1): two comparisons for a node that is no
    /// assignment, the node and its target for one that is.
    ///
    /// The target's row is a `Var`, asserted in a debug build: the walks
    /// read its payload as a variable, and the payload of a `Named` row
    /// is zero, so a named target would be reported as variable 0. Every
    /// assignment to an identifier of the lowering is made by
    /// `JsStmt::assign` from a variable (THREE_TREES 11.4, "T6r",
    /// decision 27, lists the sites); [`Builder::bin`] itself takes any
    /// identifier.
    pub(super) fn assigned(&self, expr: &Expression<'a>, row: Row) -> Option<u32> {
        if row.kind != Kind::Bin || row.aux != BinOp::Eq as u8 {
            return None;
        }
        let Expression::AssignmentExpression(node) = expr else { return None };
        let AssignmentTarget::AssignmentTargetIdentifier(target) = &node.left else { return None };
        let id = target.node_id.get().index();
        if self.rows[id].kind == Kind::Qualified {
            return None;
        }
        debug_assert!(self.rows[id].kind == Kind::Var, "an assignment to an identifier that is no reference to a variable");
        Some(id as u32)
    }

    /// Whether `expr` is a reference to `variable`: a `Var` row of that
    /// variable. O(1): the node's `node_id` and its row.
    pub(super) fn is_reference(&self, expr: &Expression<'a>, variable: u32) -> bool {
        let row = self.row(expr);
        row.kind == Kind::Var && row.payload == variable
    }
}

/// What the lowering's naming replay reads of a statement and takes out
/// of it (THREE_TREES 11.4, "T6r: the naming replay behind the
/// interface", decisions 1, 2, 7 and 12 to 16; slice T6r-c).
///
/// The readers of a statement in hand answer from its row alone
/// ([`S::row`]): a constructor writes the row as [`Kind`] says for its
/// kind.
#[cfg_attr(not(test), expect(dead_code, reason = "the lowering calls it (T6v)"))]
impl<'a> Builder<'a> {
    /// The variable the statement binds (the lowering's `JsStmt::binder`):
    /// the payload of a `Declare`, a `Rest`, a `ForRange`, a `ForOf` and a
    /// `ForAwaitOf`; the exception variable of a `Try` that has a handler
    /// (its payload less one). `None` for every other statement. O(1): the
    /// row in the handle, no node; counts no step.
    pub fn binder(&self, statement: &S<'a>) -> Option<u32> {
        let row = statement.row;
        match row.kind {
            Kind::Declare | Kind::Rest | Kind::ForRange | Kind::ForOf | Kind::ForAwaitOf => Some(row.payload),
            Kind::Try => row.payload.checked_sub(1),
            _ => None,
        }
    }

    /// The status of a `Declare` or a `Rest` (the lowering's
    /// `JsStmt::status`): the bits of the row's `aux` above the two of the
    /// `LetKind`. O(1): the row in the handle; counts no step. Panics on a
    /// statement that is neither.
    pub fn status(&self, statement: &S<'a>) -> u8 {
        let row = statement.row;
        assert!(matches!(row.kind, Kind::Declare | Kind::Rest), "not a declaration");
        row.aux >> 2
    }

    /// Of a range loop, the variable it runs over and the kind of its
    /// bound (the lowering's `JsStmt::range_of`): of a `ForRange` the
    /// payload, of a `ForRangeExisting` the payload less one (`None` when
    /// its target is no reference), with the kind whose number the row's
    /// `aux` holds. `None` for every other statement. O(1): the row in the
    /// handle; counts no step.
    pub fn range_of(&self, statement: &S<'a>) -> Option<(Option<u32>, Kind)> {
        let row = statement.row;
        let variable = match row.kind {
            Kind::ForRange => Some(row.payload),
            Kind::ForRangeExisting => row.payload.checked_sub(1),
            _ => return None,
        };
        Some((variable, Kind::ALL[row.aux as usize]))
    }

    /// The number of statement lists the statement holds (the lowering's
    /// `JsStmt::bodies`): one for a block and a `while`, labelled or not;
    /// one or two for an `if` (the builder writes both blocks, so two);
    /// none for a statement without a list. O(1): the node and, for a
    /// labelled statement, the node below the label; counts no step.
    /// Panics on a statement no constructor of the builder makes: the
    /// slice that adds a constructor adds its arm.
    pub fn bodies(&self, statement: &S<'a>) -> u32 {
        let mut stmt = &statement.stmt;
        if let Statement::LabeledStatement(node) = stmt {
            stmt = &node.body;
        }
        match stmt {
            Statement::BlockStatement(_)
            | Statement::WhileStatement(_)
            | Statement::ForStatement(_)
            | Statement::ForOfStatement(_) => 1,
            Statement::IfStatement(node) => 1 + u32::from(node.alternate.is_some()),
            Statement::TryStatement(node) => {
                1 + u32::from(node.handler.is_some()) + u32::from(node.finalizer.is_some())
            }
            Statement::SwitchStatement(node) => node.cases.len() as u32,
            Statement::ExpressionStatement(_)
            | Statement::ReturnStatement(_)
            | Statement::ThrowStatement(_)
            | Statement::VariableDeclaration(_)
            | Statement::BreakStatement(_)
            | Statement::ContinueStatement(_)
            | Statement::DebuggerStatement(_) => 0,
            _ => unreachable!("a statement no constructor of the builder makes"),
        }
    }

    /// The statements of list `index` of the statement `stmt`
    /// ([`Builder::bodies`]), in the node that holds them. O(1). Panics
    /// when the statement has no such list.
    fn list_of<'s>(stmt: &'s mut Statement<'a>, index: usize) -> &'s mut ArenaVec<'a, Statement<'a>> {
        let mut stmt = stmt;
        if let Statement::LabeledStatement(node) = stmt {
            stmt = &mut node.body;
        }
        let block = match (stmt, index) {
            (block @ Statement::BlockStatement(_), 0) => Some(block),
            (Statement::IfStatement(node), 0) => Some(&mut node.consequent),
            (Statement::IfStatement(node), 1) => node.alternate.as_mut(),
            (Statement::WhileStatement(node), 0) => Some(&mut node.body),
            (Statement::ForStatement(node), 0) => Some(&mut node.body),
            (Statement::ForOfStatement(node), 0) => Some(&mut node.body),
            (Statement::SwitchStatement(node), index) => return &mut node.cases[index].consequent,
            (Statement::TryStatement(node), index) => {
                let handler = node.handler.is_some();
                return match index {
                    0 => &mut node.block.body,
                    1 if handler => &mut node.handler.as_mut().expect("a handler").body.body,
                    index if index == 1 + usize::from(handler) && node.finalizer.is_some() => {
                        &mut node.finalizer.as_mut().expect("a finaliser").body
                    }
                    _ => panic!("statement list {index} of a statement that has no such list"),
                };
            }
            _ => None,
        };
        match block {
            Some(Statement::BlockStatement(node)) => &mut node.body,
            _ => panic!("statement list {index} of a statement that has no such list"),
        }
    }

    /// List `index` of the statement `statement` taken out of it as a
    /// list in flight (the lowering's `JsStmt::body`): its statements are
    /// moved from the node into the pool, each with its row from the
    /// table, and the node keeps an empty vector with its capacity, which
    /// [`Builder::set_body`] fills again. One step, and one step and one
    /// move of 16 bytes per statement: the builder keeps a compound
    /// statement as a node (T6b). The statements are appended to the pool
    /// of lists in flight, which is cleared a unit and not before: a list
    /// taken k times in a unit leaves k times its length there, and the
    /// pool allocates when it grows. Panics when the statement has no
    /// such list. (Named
    /// `take_body`: `Builder::body` is the reader of a block's statements.)
    pub fn take_body(&mut self, statement: &mut S<'a>, index: usize) -> List {
        let Self { rows, pool, .. } = self;
        let body = Self::list_of(&mut statement.stmt, index);
        // The `break` of a case is no statement of its list: it stays.
        let count = body.len() - usize::from(body.last().is_some_and(ends_case));
        let (start, len) = (pool.len() as u32, count as u32);
        pool.extend(body.drain(..count).map(|stmt| {
            let row = rows[stmt.node_id().index()];
            Some(S { stmt, row })
        }));
        self.steps += 1 + u64::from(len);
        List { start, len }
    }

    /// `list` becomes list `index` of the statement `statement`, in place
    /// of the one [`Builder::take_body`] took (the lowering's
    /// `JsStmt::set_body`); the list is consumed. The statements are moved
    /// into the vector the taken ones came from: nothing is allocated in
    /// the arena when the list is no longer than that one. The row of
    /// `statement` is not written again. One step, and one step and one
    /// move of 24 bytes per statement. Panics when the statement has no
    /// such list, when that list was not taken, and on a statement of
    /// `list` taken before.
    pub fn set_body(&mut self, statement: &mut S<'a>, index: usize, list: List) {
        let body = Self::list_of(&mut statement.stmt, index);
        let exit = if body.last().is_some_and(ends_case) { body.pop() } else { None };
        assert!(body.is_empty(), "a statement list put back that was not taken");
        let start = list.start as usize;
        body.extend(self.pool[start..start + list.len()].iter_mut().map(|slot| slot.take().expect("a statement taken twice").stmt));
        body.extend(exit);
        self.steps += 1 + list.len() as u64;
    }

    /// `body` is the body of the new function literal of `header`
    /// ([`Builder::function`]). O(1), but for the growth of the table. Panics
    /// on a header that has a literal.
    pub(super) fn adopt_literal(&mut self, header: u32, body: List) {
        let at = header as usize;
        if self.literals.len() <= at {
            self.literals.resize(at + 1, List::NONE);
        }
        assert!(self.literals[at] == List::NONE, "two function literals of one header");
        self.literals[at] = body;
    }

    /// Room for the bodies of the function literals with a header below
    /// `headers`: at most one allocation, none when the capacity is there.
    pub fn reserve_literals(&mut self, headers: usize) {
        self.literals.reserve(headers.saturating_sub(self.literals.len()));
    }

    /// The body of the function literal of `header`, taken out as a list
    /// in flight (the lowering's `JsStmt::literal_body`). One step; O(1):
    /// one indexed read and one store. Panics when no literal has the
    /// header and when its body is out.
    pub fn literal_body(&mut self, header: u32) -> List {
        let slot = self.literals.get_mut(header as usize).expect("a function literal that is not there");
        assert!(*slot != List::NONE, "a function literal that is not there");
        assert!(*slot != List::TAKEN, "the body of a function literal taken twice");
        self.steps += 1;
        std::mem::replace(slot, List::TAKEN)
    }

    /// `body` becomes the body of the function literal of `header`, in
    /// place of the one [`Builder::literal_body`] took (the lowering's
    /// `JsStmt::set_literal_body`). One step; O(1). Panics when the body
    /// of that literal is not out.
    pub fn set_literal_body(&mut self, header: u32, body: List) {
        let slot = self.literals.get_mut(header as usize).expect("a function literal that is not there");
        assert!(*slot == List::TAKEN, "the body of a function literal put back that was not taken");
        self.steps += 1;
        *slot = body;
    }

    /// The statement `statement`, taken out of a list in flight, is the
    /// caller's own (the lowering's `JsStmt::own`): it may be taken apart
    /// or dropped, and what is made of it goes back with
    /// [`Builder::set_body_adopting`]. The builder moved the statement out
    /// of the pool when it was taken ([`Builder::take`]) and no node
    /// names it, so nothing is done: the function is the place the
    /// lowering's call lands, and says so. O(1); counts no step. (Named
    /// `own_statement`: `Builder::own` is the reader of a statement's own
    /// expression.)
    pub fn own_statement(&mut self, statement: &mut S<'a>) {
        debug_assert_eq!(self.rows[statement.stmt.node_id().index()], statement.row, "a statement in hand has the row of its node");
    }

    /// [`Builder::set_body`] for a list the caller changed (the
    /// lowering's `JsStmt::set_body_adopting`): the statements of `list`
    /// are those [`Builder::take_body`] gave that the caller put back and
    /// statements made since, in any number. The row of `statement` gains
    /// the `HAS_FUN`, `SEAL` and `HAS_GLOBAL` of the statements put back,
    /// in the handle and in the table, and loses no flag: a flag of a
    /// statement says "may hold", so a list that lost its last function
    /// literal leaves a flag a descent follows and finds nothing under.
    /// One step, and one step, one move of 24 bytes and one flag read per
    /// statement; one store of the row. The node's vector grows in the
    /// arena when the list is longer than the one taken. Panics as
    /// [`Builder::set_body`] does.
    pub fn set_body_adopting(&mut self, statement: &mut S<'a>, index: usize, list: List) {
        let start = list.start as usize;
        let mut flags = 0;
        for slot in &self.pool[start..start + list.len()] {
            flags |= slot.as_ref().expect("a statement taken twice").row.flags;
        }
        self.set_body(statement, index, list);
        statement.row.flags |= flags & INHERITED;
        self.rows[statement.stmt.node_id().index()] = statement.row;
    }

    /// [`Builder::set_literal_body`] for a list the caller changed (the
    /// lowering's `JsStmt::set_literal_body_adopting`). The row of a
    /// function literal has none of its body's flags
    /// ([`Builder::function`]), so there is nothing to bring up to date:
    /// the list is stored as [`Builder::set_literal_body`] stores it. One
    /// step; O(1). Panics as it does.
    pub fn set_literal_body_adopting(&mut self, header: u32, body: List) {
        self.set_literal_body(header, body);
    }

    /// The expressions of the statement `stmt` itself, as apart from the
    /// statements of its lists, each given to `each` in the order they are
    /// evaluated: the value of an expression statement, a `return`, a `throw`
    /// and a declaration that has one; the test of an `if` and of a `while`,
    /// the scrutinee of a `switch`, the iterable of a `for of`; those of a
    /// range loop ([`Builder::each_of_range`]). Of a labelled loop those of
    /// the loop. O(1). Panics on a statement no constructor of the builder
    /// makes.
    pub(super) fn each_own<'s>(stmt: &'s Statement<'a>, mut each: impl FnMut(&'s Expression<'a>)) {
        let mut stmt = stmt;
        if let Statement::LabeledStatement(node) = stmt {
            stmt = &node.body;
        }
        match stmt {
            Statement::ExpressionStatement(node) => each(&node.expression),
            Statement::ReturnStatement(node) => node.argument.iter().for_each(each),
            Statement::ThrowStatement(node) => each(&node.argument),
            Statement::VariableDeclaration(node) => node.declarations[0].init.iter().for_each(each),
            Statement::IfStatement(node) => each(&node.test),
            Statement::WhileStatement(node) => each(&node.test),
            Statement::SwitchStatement(node) => each(&node.discriminant),
            Statement::ForOfStatement(node) => each(&node.right),
            Statement::ForStatement(node) => Self::each_of_range(node, each),
            Statement::BlockStatement(_)
            | Statement::TryStatement(_)
            | Statement::BreakStatement(_)
            | Statement::ContinueStatement(_)
            | Statement::DebuggerStatement(_) => {}
            _ => unreachable!("a statement no constructor of the builder makes"),
        }
    }

    /// The function literals and the references to JavaScript globals
    /// among the expressions of `statement` itself, in operand order (the
    /// lowering's `JsStmt::below`): `want` is `flag::HAS_FUN`,
    /// `flag::HAS_GLOBAL` or both. The statements of its lists are not
    /// read and a function literal is not entered (its body is a list by
    /// header). For a global reference `visit` returns whether it prints
    /// as `globalThis.name`, which is then written into the reference's
    /// row (`var::QUALIFIED`); what it returns for a function literal is
    /// not read. `visit` is given no builder: it can start no walk. The
    /// identifier an assignment writes is read by its row, before the
    /// assigned value ([`Builder::assigned`]): a global there is found as
    /// rows find the `Var` child of the assignment.
    /// Returns the number of rows read.
    ///
    /// Pruned by the flags: a statement whose row has none of the flags
    /// wanted is not read at all, and that is O(1): the row is in the
    /// handle. Of any other, the row of its expression and of each
    /// operand of each node that has a flag wanted; an operand without
    /// one is not entered. So one call costs the operands of the nodes on
    /// the way to what it finds, not the size of the statement. Counts no
    /// step. The work stack is the builder's kept storage ([`recycle`]):
    /// nothing is allocated once it has held an expression as wide and as
    /// deep. Panics when `want` has another flag.
    pub fn below(&mut self, statement: &S<'a>, want: u16, mut visit: impl FnMut(Below) -> bool) -> u32 {
        assert!(want & !(flag::HAS_FUN | flag::HAS_GLOBAL) == 0, "a descent for a flag that is neither HAS_FUN nor HAS_GLOBAL");
        if statement.row.flags & want == 0 {
            return 0;
        }
        let mut work: Vec<&Expression<'a>> = recycle(std::mem::take(&mut self.spare));
        let mut read = 0;
        Self::each_own(&statement.stmt, |value| work.push(value));
        work.reverse();
        while let Some(expr) = work.pop() {
            read += 1;
            // A node of a printed form without a row of its own has the
            // unused row 0, which has no flag.
            let id = expr.node_id().index();
            let row = self.rows[id];
            if row.flags & want == 0 {
                continue;
            }
            match row.kind {
                Kind::Fun => {
                    visit(Below::Function(row.payload));
                }
                Kind::Var => {
                    if visit(Below::Global(row.payload)) {
                        self.qualified = true;
                        self.rows[id].aux |= var::QUALIFIED;
                    }
                }
                _ => {
                    // The identifier an assignment writes is no operand
                    // of the node: its row is read here, before the
                    // value's, and it is a `Var` when it has the flag.
                    if let Some(target) = self.assigned(expr, row) {
                        read += 1;
                        let reference = self.rows[target as usize];
                        if reference.flags & want != 0 && visit(Below::Global(reference.payload)) {
                            self.qualified = true;
                            self.rows[target as usize].aux |= var::QUALIFIED;
                        }
                    }
                    // The last operand is popped first: turn the run
                    // around so that the operands are read in order.
                    let from = work.len();
                    Self::operands_into(expr, &mut work);
                    work[from..].reverse();
                }
            }
        }
        self.spare = recycle(work);
        read
    }

    /// Room for [`Builder::below`] of any statement built so far (the
    /// lowering's `JsStmt::reserve_below`): the kept storage of the
    /// walks' stack gets one entry per node built, so that no descent
    /// grows it. O(1): at most one allocation, none when the capacity is
    /// there (it is kept between units); counts no step.
    pub fn reserve_below(&mut self) {
        self.spare.reserve_exact(self.rows.len());
    }

    /// The declarations the list in flight `list` binds once the blocks
    /// among its statements are spliced into it (the lowering's
    /// `JsStmt::declarations`): each `Declare` and each `Rest` of the
    /// list and of the block statements among its statements, to any
    /// depth of blocks in blocks, given to `visit` with its row, in the
    /// order of print. The lists of any other statement are not read,
    /// and no expression is. A hole of a block
    /// ([`Builder::take_from_block`]) is passed over. Returns the number
    /// of statements read.
    ///
    /// One read per statement of the list and of the blocks spliced into
    /// it: the row of a statement of the list is in its handle, that of
    /// a statement of a block in the table. Counts no step. No
    /// recursion: the work stack is the builder's kept storage
    /// ([`recycle`]), and nothing is allocated once it has the room
    /// ([`Builder::reserve_below`]: a statement has a row, so a list has
    /// at most as many as the table). `visit` holds the builder by shared
    /// reference: it can start no walk. Panics on a statement of the
    /// list that was taken.
    pub fn declarations(&mut self, list: List, mut visit: impl FnMut(&Self, &Statement<'a>, Row)) -> u32 {
        let mut work: Vec<&Statement<'a>> = recycle(std::mem::take(&mut self.spare));
        for index in (0..list.len()).rev() {
            work.push(&self.statement_at(list, index).stmt);
        }
        let mut read = 0;
        while let Some(stmt) = work.pop() {
            read += 1;
            let row = self.statement_row(stmt);
            match (row.kind, stmt) {
                (Kind::Declare | Kind::Rest, _) => visit(self, stmt, row),
                (Kind::Block, Statement::BlockStatement(node)) => {
                    work.extend(node.body.iter().rev().filter(|inner| !matches!(inner, Statement::EmptyStatement(_))));
                }
                _ => {}
            }
        }
        self.spare = recycle(work);
        read
    }
}

#[cfg(test)]
#[path = "builder_tests.rs"]
pub(crate) mod tests;
