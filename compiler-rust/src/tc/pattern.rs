use super::graph::Ty;
/// What a pattern of the pool is. The text gives what `a` and `first` hold;
/// a kind that is not named there leaves them [`NONE`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum PatKind {
    Any,
    /// `a`: the binder.
    Var,
    /// `P as x`. `a`: the binder. `first`: the pattern `P`, a pool index and
    /// no list slot.
    Alias,
    /// `a`: a row of [`Pats::constants`].
    Constant,
    /// `a` and `first`: the rows of the lower and the upper bound.
    Interval,
    /// `first`: the components, one word each.
    Tuple,
    /// `a`: the member, which gives the declaration and the position in it.
    /// `first`: the arguments, one word each.
    Construct,
    /// `a`: the name of the tag. `first`: the argument, when `len` is 1.
    Variant,
    /// `first`: two words a field, by position in the declaration: the
    /// member with [`FIELD_OPTIONAL`], and the pattern. With [`REST`] one
    /// more word at the end, the binder of the rest.
    Record,
    /// `first`: the elements, one word each.
    Array,
    /// `first`: three words an entry: the key (a `StrIdx`), 1 for `?`, the
    /// pattern.
    Dict,
    /// `first`: the two sides. A variable both have is one binder.
    Or,
}

/// [`Pat::flags`]: a part of the spread of a variant type (`...t`), never
/// reported as unused.
pub const FROM_SPREAD: u8 = 1;
/// [`Pat::flags`]: a constructor of an extensible type. (R5b-6)
pub const EXTENSION: u8 = 2;
/// [`Pat::flags`]: a record pattern with `...rest`.
pub const REST: u8 = 4;
pub const IMPLICIT_OPTION: u8 = 8;
/// The bit of a record field's member word: `?` is written.
pub const FIELD_OPTIONAL: u32 = 1 << 31;
/// [`Pat::len`]: the count is the word of [`Pats::lists`] before `first`.
pub const LONG: u16 = u16::MAX;

/// A pattern of the pool: 16 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Pat {
    pub kind: PatKind,
    /// [`FROM_SPREAD`], [`EXTENSION`], [`REST`].
    pub flags: u8,
    /// How many children it has (fields and entries, not words), or
    /// [`LONG`].
    pub len: u16,
    pub a: u32,
    pub first: u32,
    /// The type the pattern was expected to have, on every row.
    pub ty: Ty,
}

/// A constant by value, with its kind: a text is a `StrIdx` of the unit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PatConstant {
    /// The 32-bit value (compiler/ml/typecore.ml:348-355).
    Int(i32),
    Char(i32),
    /// The meaning of the literal, not its spelling.
    String(u32),
    /// A float keeps its text.
    Float(u32),
    Bigint(u32),
}

/// The patterns of a unit. The rows a call of [`Walker::pattern`] pushes are
/// a run that ends with its root: children come before their parent. They
/// live until the delayed checks have run.
#[derive(Default)]
pub struct Pats {
    pub rows: Vec<Pat>,
    /// The children of the rows, and the runs of `exhaust::Case::guard`.
    pub lists: Vec<u32>,
    /// By row: its location. A pattern the checker made has a ghost one.
    pub locs: Vec<u32>,
    pub constants: Vec<PatConstant>,
}

impl Pats {
    /// Amortized O(1), no step: a row and its location.
    pub fn push(&mut self, pat: Pat, loc: u32) -> u32 {
        let at = self.rows.len() as u32;
        self.rows.push(pat);
        self.locs.push(loc);
        at
    }

    /// O(1): forget the unit. The pattern names every field.
    pub fn reset(&mut self) {
        let Pats {
            rows,
            lists,
            locs,
            constants,
        } = self;
        rows.clear();
        lists.clear();
        locs.clear();
        constants.clear();
    }
}

/// How [`Walker::possible`] types a pattern (`mode` of `type_pat`,
/// compiler/ml/typecore.ml:1925-1941).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum PossibleMode {
    /// For `check_partial`.
    Normal,
    /// `Split_or`, for `check_unused`: one side of an or-pattern is enough.
    SplitOr,
}

