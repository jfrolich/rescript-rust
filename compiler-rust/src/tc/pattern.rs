//! Patterns: the pool that the exhaustiveness checks and, later, match
//! compilation read, and the walk that fills it (CHECKER_REWRITE.md 10.22,
//! decisions 88, 94 and 95). (R5b-2)

use super::decl::{
    MEMBER_ARGS_SHIFT, MEMBER_INLINE, MEMBER_LITERAL, MEMBER_MUTABLE, MEMBER_OPTIONAL,
    MEMBER_RESULT, RECORD, predefined_index, variable,
};
use super::decl_constraints::is_polymorphic;
use super::expand::ExpandMode;
use super::graph::{CONSTR, GENERIC, Graph, NONE, Node, TUPLE, Ty, VAR};
use super::rest::Matched;
use super::scope::{Binder, BinderKind, Key, Namespace, PATTERN, WarningKind};
use super::segment::EXTENDED;
use super::tag_pattern::{RowIndexes, TagPattern, Tagged};
use super::unify::Clash;
use super::walk::attributes::Messages;
use super::walk::rows::PatRow;
use super::walk::{ErrorKind, Scheme, UNUSED, Walker};
use super::{Declined, Stop};
use crate::parse_arena::{CoreTypeIdx, ParseArena, PatIdx};
use crate::parser::ast::{
    ClosedFlag, Constant, CoreTypeDesc, DictPatternEntry, PatternDesc, PatternRecordField,
    StringConst, StringLoc,
};
use crate::types::decl::parse_ocaml_int_constant;

const INT: u32 = predefined_index("int");
const CHAR: u32 = predefined_index("char");
const FLOAT: u32 = predefined_index("float");
const BIGINT: u32 = predefined_index("bigint");
const STRING: u32 = predefined_index("string");
const ARRAY: u32 = predefined_index("array");
const DICT: u32 = predefined_index("dict");
const OPTION: u32 = predefined_index("option");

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
    /// `a`: the name of the tag. `first`: the argument, when `len` is 1; with
    /// [`TAGGED`] the word before it is a row of [`Pats::tags`].
    Variant,
    /// `first`: two words a field, by position in the declaration: the
    /// member with [`FIELD_OPTIONAL`], and the pattern. With [`REST`] one
    /// more word at the end, the binder of the rest, which is `a` too.
    Record,
    /// `first`: the elements, one word each.
    Array,
    /// `first`: three words an entry: the key (a `StrIdx`), 1 for `?`, the
    /// pattern.
    Dict,
    /// `first`: the two sides. A variable both have is one binder. With
    /// [`TYPE_SPREAD`] `a` is the type `as` gives it.
    Or,
}

/// [`Pat::flags`]: a part of the spread of a variant type (`...t`), never
/// reported as unused.
pub const FROM_SPREAD: u8 = 1;
/// [`Pat::flags`]: a constructor of an extensible type. (R5b-6)
pub const EXTENSION: u8 = 2;
/// [`Pat::flags`]: a record pattern with `...rest`.
pub const REST: u8 = 4;
/// [`Pat::flags`]: the `Some` an optional field written without `?` stands
/// for (`wrap_some`, compiler/ml/typecore.ml:1337).
pub const IMPLICIT_OPTION: u8 = 8;
/// [`Pat::flags`]: a tag of the source, or of the `#...t` in it.
pub const TAGGED: u8 = 16;
/// [`Pat::flags`]: an or-pattern that is `#...t`.
pub const TYPE_SPREAD: u8 = 32;
/// The bit of a record field's member word: `?` is written.
pub const FIELD_OPTIONAL: u32 = 1 << 31;
/// [`Pat::len`]: the count is the word of [`Pats::lists`] before `first`.
pub const LONG: u16 = u16::MAX;

/// A pattern of the pool: 16 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Pat {
    pub kind: PatKind,
    /// [`FROM_SPREAD`], [`EXTENSION`], [`REST`], [`IMPLICIT_OPTION`], [`TAGGED`],
    /// [`TYPE_SPREAD`].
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
    /// The meaning of the literal, not its spelling. [`NONE`]: a literal the
    /// parser could not read, which means the empty text.
    String(u32),
    /// A float keeps its text.
    Float(u32),
    /// The digits as written: two spellings can be one value
    /// (`typecore::parse_bigint_literal`).
    Bigint(u32),
}

/// What a literal is: its predefined type and its value (`constant`,
/// compiler/ml/typecore.ml:346-364), or why it is none. O(digits), no step.
pub fn literal(arena: &ParseArena, constant: Constant) -> Result<(u32, PatConstant), ErrorKind> {
    Ok(match constant {
        Constant::Integer(digits, Some('n')) => (BIGINT, PatConstant::Bigint(digits.0)),
        Constant::Integer(digits, suffix) => {
            let known = match suffix {
                None => true,
                Some('l') => !arena.integer_suffix_kept(),
                Some(_) => false,
            };
            if !known {
                return Err(ErrorKind::UnknownLiteral);
            }
            let Some(value) = parse_ocaml_int_constant(arena.get_string(digits)) else {
                return Err(ErrorKind::LiteralOverflow);
            };
            // `Int32.of_int` keeps the low bits (355).
            (INT, PatConstant::Int(value as i32))
        }
        Constant::Char { semantic, .. } => (CHAR, PatConstant::Char(semantic)),
        Constant::String(StringConst::Valid { semantic, .. }) => {
            (STRING, PatConstant::String(semantic.0))
        }
        Constant::String(StringConst::InvalidSource(_)) => (STRING, PatConstant::String(NONE)),
        Constant::Float(text, None) => (FLOAT, PatConstant::Float(text.0)),
        Constant::Float(_, Some(_)) => return Err(ErrorKind::UnknownLiteral),
    })
}

/// The predefined type of a constant (`type_constant`,
/// compiler/ml/typecore.ml:339-344). O(1).
pub fn constant_index(constant: PatConstant) -> u32 {
    match constant {
        PatConstant::Int(_) => INT,
        PatConstant::Char(_) => CHAR,
        PatConstant::String(_) => STRING,
        PatConstant::Float(_) => FLOAT,
        PatConstant::Bigint(_) => BIGINT,
    }
}

/// A pattern whose parts are being typed: 16 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
struct PatFrame {
    node: PatIdx,
    /// Which part was asked for.
    state: u32,
    expected: Ty,
    /// Its first slot in `WalkState::values`.
    base: u32,
}

/// What an arm of the pattern walk did: 12 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum PatFlow {
    /// It asks for this part, against this type.
    Child(PatIdx, Ty),
    /// The pattern is typed: its pool index.
    Done(u32),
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
    /// The tags of the patterns, a parent before the tags below it and those in
    /// the order written: `iter_pattern`'s.
    pub tags: Vec<TagPattern>,
    /// The matches whose patterns name a tag, by their first pattern, ascending.
    pub tagged: Vec<Tagged>,
    pub indexes: RowIndexes,
    /// The type of each occurrence in `WalkState::variables`: that of its scheme
    /// but in the right part of an or-pattern.
    types: Vec<Ty>,
    /// By `Name`: the binder the left part of an or-pattern made, read when
    /// `WalkState::named` says that its right part is being typed. Kept for the
    /// worker, as `named` is.
    left: Vec<u32>,
    /// The patterns of the group were typed before (decision 100): their
    /// variables have binders, which are armed.
    again: bool,
    frames: Vec<PatFrame>,
    /// The record patterns with a `...rest`: the row and the binder of the rest, in the
    /// order of the rows.
    pub rests: Vec<[u32; 2]>,
    /// The place in `WalkState::variables` kept for the rest of each open record
    /// pattern of a `let` ([`Walker::keep_rest`]), the innermost last.
    kept: Vec<u32>,
    /// What rows of `WarningKind::RestOverlap` say: a count and that many names.
    pub overlaps: Vec<u32>,
    /// Scratch of [`Walker::as_type`]: patterns to look at, and in order.
    pub work: Vec<u32>,
    order: Vec<u32>,
}

impl Pats {
    /// Where the children of a pattern are in [`Pats::lists`], and how many. O(1).
    pub fn children(&self, pat: Pat) -> (usize, usize) {
        let first = match pat.first {
            NONE => 0,
            first => first as usize,
        };
        match pat.len {
            LONG => (first, self.lists[first - 1] as usize),
            len => (first, len as usize),
        }
    }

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
            tags,
            tagged,
            indexes,
            types,
            left: _,
            again,
            frames,
            rests,
            kept,
            overlaps,
            work,
            order,
        } = self;
        rows.clear();
        lists.clear();
        locs.clear();
        constants.clear();
        tags.clear();
        tagged.clear();
        indexes.reset();
        types.clear();
        *again = false;
        frames.clear();
        rests.clear();
        kept.clear();
        overlaps.clear();
        work.clear();
        order.clear();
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

impl<'a> Walker<'a> {
    /// `type_pattern` (compiler/ml/typecore.ml:1977) without the binding: the
    /// pool index of `node` typed against `expected`, a row written for each
    /// node. The variables are pushed on `WalkState::variables` as binders of
    /// kind `binds`, in the order met; [`Walker::begin_patterns`] comes first,
    /// [`Walker::bind_variables`] puts them in scope. A name met twice since is
    /// `Stop::Error` (`Multiply_bound_variable`, 549-553).
    ///
    /// With `Ty(NONE)` the type of a pattern that is a variable or `_` only
    /// (`is_var`, 4041) is given later, by [`Walker::settle_pattern`]: it is that
    /// of what it is bound to. Any other pattern gets a variable to be
    /// unified with, which is the type of its row.
    ///
    /// Cost: 1 step a node, and what each kind says. No function here calls
    /// itself.
    #[inline]
    pub fn pattern(&mut self, node: PatIdx, expected: Ty, binds: BinderKind) -> Result<u32, Stop> {
        match self.leaf(node, expected, binds)? {
            Some(pat) => Ok(pat),
            None => self.composite(node, expected, binds),
        }
    }

    /// A variable or `_`: its pool index, 1 step and no frame. `None` for any other
    /// pattern, of which nothing is read but its kind.
    #[inline]
    pub fn leaf(
        &mut self,
        node: PatIdx,
        expected: Ty,
        binds: BinderKind,
    ) -> Result<Option<u32>, Stop> {
        let depth = self.annot.scopes.warning_sets.depth();
        let pat = self.open_leaf(node, expected, binds)?;
        self.annot.scopes.warning_sets.leave_to(depth);
        Ok(pat)
    }

    /// [`Walker::leaf`], after which the scope of its attributes is still open.
    #[inline]
    fn open_leaf(
        &mut self,
        node: PatIdx,
        expected: Ty,
        binds: BinderKind,
    ) -> Result<Option<u32>, Stop> {
        let pattern = self.annot.arena.get_pat(node);
        let name = match &pattern.ppat_desc {
            PatternDesc::Ppat_any => None,
            PatternDesc::Ppat_var(name) => Some(name),
            _ => return Ok(None),
        };
        #[cfg(test)]
        super::steps::tick();
        self.annot
            .open_warnings(&pattern.ppat_attributes, Messages::Say)?;
        let loc = pattern.ppat_loc.0;
        let (kind, binder) = match name {
            Some(name) => {
                let binder = self.variable(node, name, loc, expected, binds)?;
                (PatKind::Var, binder.0)
            }
            None => (PatKind::Any, NONE),
        };
        let pat = self.row(kind, 0, binder, NONE, 0, expected, loc);
        self.written(node, pat, expected, NONE);
        Ok(Some(pat))
    }

    /// [`Walker::pattern`] of one that has parts or is a constant.
    fn composite(&mut self, node: PatIdx, expected: Ty, binds: BinderKind) -> Result<u32, Stop> {
        let expected = if expected.0 == NONE && !is_var(self.annot.arena, node) {
            variable(&mut self.annot.c.g)
        } else {
            expected
        };
        let bottom = self.w.pats.frames.len();
        let result = self.patterns(bottom, node, expected, binds);
        if result.is_err() {
            self.w.pats.frames.truncate(bottom);
        }
        result
    }

    /// The loop of [`Walker::composite`] over the frames above `bottom`.
    ///
    /// The attributes of a part hold for what is typed after it too, to the end of the
    /// pattern, of the side of an or-pattern or of the record it is a field of: OCaml
    /// types the rest in the continuation of the part, inside its scope (`type_pat`,
    /// compiler/ml/typecore.ml:1349-1353; 1817 and 1825 for the sides, 1782-1787 for a
    /// record, whose own attributes hold on).
    fn patterns(
        &mut self,
        bottom: usize,
        root: PatIdx,
        expected: Ty,
        binds: BinderKind,
    ) -> Result<u32, Stop> {
        let depth = self.annot.scopes.warning_sets.depth();
        let mut flow = PatFlow::Child(root, expected);
        loop {
            flow = match flow {
                PatFlow::Child(node, expected) => self.enter_pattern(node, expected, binds)?,
                PatFlow::Done(pat) if self.w.pats.frames.len() == bottom => {
                    self.annot.scopes.warning_sets.leave_to(depth);
                    return Ok(pat);
                }
                PatFlow::Done(pat) => self.resume_pattern(pat, binds)?,
            };
        }
    }

    /// Enter `node`: 1 step. A leaf is typed; any other pattern pushes its
    /// frame and asks for its first part.
    fn enter_pattern(
        &mut self,
        node: PatIdx,
        expected: Ty,
        binds: BinderKind,
    ) -> Result<PatFlow, Stop> {
        if let Some(pat) = self.open_leaf(node, expected, binds)? {
            return Ok(PatFlow::Done(pat));
        }
        #[cfg(test)]
        super::steps::tick();
        let arena = self.annot.arena;
        let pattern = arena.get_pat(node);
        let loc = pattern.ppat_loc.0;
        let base = self.w.values.len() as u32;
        self.annot
            .open_warnings(&pattern.ppat_attributes, Messages::Say)?;
        let frame = PatFrame {
            node,
            state: 0,
            expected,
            base,
        };
        let reason = match &pattern.ppat_desc {
            PatternDesc::Ppat_any | PatternDesc::Ppat_var(_) => unreachable!("a leaf"),
            PatternDesc::Ppat_constant(constant) => {
                let (type_index, value) = self.constant(*constant, loc)?;
                self.constant_type(type_index, expected)
                    .map_err(|_clash| self.pattern_clash(loc))?;
                let row = self.w.pats.constants.len() as u32;
                self.w.pats.constants.push(value);
                return Ok(self.typed(node, PatKind::Constant, row, NONE, 0, expected));
            }
            PatternDesc::Ppat_interval(bounds) => {
                return self.interval(node, bounds.0, bounds.1, loc, expected);
            }
            PatternDesc::Ppat_alias(inner, name) => {
                // 1436-1442: `...t as x` gives `x` the type `t`.
                if let PatternDesc::Ppat_variant_spread(lid) = &arena.get_pat(*inner).ppat_desc {
                    let (part, ty) = self.spread_pattern(lid, expected)?;
                    self.written(*inner, part, expected, NONE);
                    return self.alias(node, name, part, ty, binds);
                }
                self.w.pats.frames.push(frame);
                return Ok(PatFlow::Child(*inner, expected));
            }
            PatternDesc::Ppat_or(left, _) => {
                self.w.pats.frames.push(frame);
                let mark = self.w.variables.len() as u32;
                let depth = self.annot.scopes.warning_sets.depth();
                self.w.values.extend([mark, depth]);
                return Ok(PatFlow::Child(*left, expected));
            }
            PatternDesc::Ppat_tuple(parts) => {
                let parts = arena.pat_list(*parts);
                self.w.pats.frames.push(frame);
                let level = self.annot.c.g.level;
                self.tuple_types(parts.len(), expected, level)
                    .map_err(|_clash| self.pattern_clash(loc))?;
                return self.next_part();
            }
            PatternDesc::Ppat_array(parts) => {
                let parts = arena.pat_list(*parts);
                self.w.pats.frames.push(frame);
                let level = self.annot.c.g.level;
                let element = self
                    .element_type(ARRAY, expected, level)
                    .map_err(|_clash| self.pattern_clash(loc))?;
                for _ in parts {
                    self.w.values.push(element.0);
                }
                return self.next_part();
            }
            PatternDesc::Ppat_constraint(parts) => {
                return self.enter_annotated(frame, parts.0, parts.1, loc, binds);
            }
            PatternDesc::Ppat_construct(..) => {
                self.w.pats.frames.push(frame);
                return self.enter_construct_pattern(node, expected, loc);
            }
            PatternDesc::Ppat_record(record) => {
                self.w.pats.frames.push(frame);
                if record.2.is_some() && binds == BinderKind::Let {
                    self.keep_rest();
                }
                let fields = arena.pat_field_list(record.0);
                return self.enter_record_pattern(fields, expected, loc, binds);
            }
            PatternDesc::Ppat_variant(tag) => {
                self.w.pats.frames.push(frame);
                return self.enter_tag_pattern(tag, expected, loc);
            }
            PatternDesc::Ppat_type(lid) => {
                let (pat, resolved) = self.type_pattern(lid, expected, loc)?;
                return Ok(self.written(node, pat, expected, resolved));
            }
            PatternDesc::Ppat_variant_spread(lid) => {
                let (pat, _) = self.spread_pattern(lid, expected)?;
                return Ok(self.written(node, pat, expected, NONE));
            }
            PatternDesc::Ppat_dict(entries) => {
                self.w.pats.frames.push(frame);
                return self.enter_dict_pattern(entries, loc);
            }
            PatternDesc::Ppat_unpack(_) => Declined::Pack,
            // One at the top of a case of a `switch` is taken off there.
            PatternDesc::Ppat_exception(_) => {
                return Err(self.refuse(ErrorKind::ExceptionPatternBelowToplevel, loc, NONE));
            }
            PatternDesc::Ppat_extension(_) => Declined::ExtensionItem,
        };
        Err(Stop::Declined(reason))
    }

    /// The innermost frame's part is typed: the next one, or the pattern.
    /// O(1) beside what its kind says.
    fn resume_pattern(&mut self, part: u32, binds: BinderKind) -> Result<PatFlow, Stop> {
        let at = self.w.pats.frames.len() - 1;
        let frame = self.w.pats.frames[at];
        let arena = self.annot.arena;
        let pattern = arena.get_pat(frame.node);
        match &pattern.ppat_desc {
            PatternDesc::Ppat_alias(_, name) => {
                // `build_as_type`, 1450-1456; a type that is given later is
                // the variable's too.
                let mut ty = frame.expected;
                if ty.0 != NONE {
                    self.annot.c.g.begin_def();
                    ty = self.as_type(part)?;
                    self.annot.c.g.end_def();
                    self.annot.c.generalize(ty);
                }
                self.w.pats.frames.pop();
                self.alias(frame.node, name, part, ty, binds)
            }
            PatternDesc::Ppat_or(_, right) => {
                let depth = self.w.values[frame.base as usize + 1];
                self.annot.scopes.warning_sets.leave_to(depth);
                if frame.state == 0 {
                    self.w.pats.frames[at].state = 1;
                    self.leave_left_part(frame.base as usize, part);
                    return Ok(PatFlow::Child(*right, frame.expected));
                }
                self.leave_right_part(frame.base as usize, pattern.ppat_loc.0)?;
                let first = self.w.pats.lists.len() as u32;
                let left = self.w.values[frame.base as usize + 2];
                self.w.pats.lists.extend_from_slice(&[left, part]);
                self.leave_pattern();
                Ok(self.typed(frame.node, PatKind::Or, NONE, first, 2, frame.expected))
            }
            PatternDesc::Ppat_record(..) => self.resume_record_pattern(at, part, binds),
            PatternDesc::Ppat_dict(entries) => self.resume_dict_pattern(at, entries, part),
            PatternDesc::Ppat_constraint(parts) => Ok(self.resume_annotated(frame, parts.0, part)),
            _ => {
                let named = matches!(
                    pattern.ppat_desc,
                    PatternDesc::Ppat_construct(..) | PatternDesc::Ppat_variant(_)
                );
                let slot = frame.base as usize + CONSTRUCT_PARTS * usize::from(named);
                self.w.values[slot + frame.state as usize] = part;
                self.w.pats.frames[at].state += 1;
                self.next_part()
            }
        }
    }

    /// The pattern `part` of the alias `node` is typed, and `ty` is what `as`
    /// gives `name` (1455-1469). O(1).
    fn alias(
        &mut self,
        node: PatIdx,
        name: &StringLoc,
        part: u32,
        ty: Ty,
        binds: BinderKind,
    ) -> Result<PatFlow, Stop> {
        let kind = match binds {
            BinderKind::Let => BinderKind::Let,
            _ => BinderKind::Alias,
        };
        let loc = self.annot.arena.get_pat(node).ppat_loc.0;
        let binder = self.variable(node, name, loc, ty, kind)?;
        let expected = self.w.pats.rows[part as usize].ty;
        Ok(self.typed(node, PatKind::Alias, binder.0, part, 0, expected))
    }

    /// `Ppat_constraint` (compiler/ml/typecore.ml:1859-1873) up to the pattern in
    /// it: one instance of the annotation is the pattern's type, another is
    /// expected of what is in it. Slots: the first, and where the variables of the
    /// annotation are held: they are forced before those in the pattern. A variable with a polymorphic
    /// annotation (1418-1443) is typed at once: its scheme is an instance of the
    /// type, generalized; the pattern has the type itself.
    ///
    /// Cost: `Annot::transl_delayed`, one unification, and 1 step a node for the
    /// generalization and each instance.
    fn enter_annotated(
        &mut self,
        frame: PatFrame,
        inner: PatIdx,
        annotation: CoreTypeIdx,
        loc: u32,
        binds: BinderKind,
    ) -> Result<PatFlow, Stop> {
        let arena = self.annot.arena;
        let pattern = arena.get_pat(inner);
        let quantified = matches!(
            arena.get_core_type(annotation).ptyp_desc,
            CoreTypeDesc::Ptyp_poly(_)
        );
        if let (PatternDesc::Ppat_var(name), true) = (&pattern.ppat_desc, quantified) {
            let place = pattern.ppat_loc.0;
            let ty = self.annot.transl_delayed(annotation);
            let ty = self.annotated(ty)?;
            if self.annot.c.unify(ty, frame.expected).is_err() {
                return Err(self.pattern_clash(place));
            }
            if self.w.speculations.len() > 1 {
                self.used_in_first_attempt(Binder(0), ty);
            }
            let slots = self.w.values.len();
            self.annot.c.g.begin_def();
            let poly = self.polymorphic(ty).expect("a quantified annotation");
            let scheme = self.instance_poly(false, poly);
            self.annot.c.g.end_def();
            self.w.values.truncate(slots);
            self.annot.c.generalize(scheme);
            let binder = self.variable(inner, name, place, scheme, binds)?;
            let pat = self.row(PatKind::Var, 0, binder.0, NONE, 0, ty, place);
            self.written(inner, pat, ty, NONE);
            return Ok(self.written(frame.node, pat, ty, NONE));
        }
        self.annot.c.g.begin_def();
        let waiting = self.annot.waiting();
        let ty = self.annot.transl_delayed(annotation);
        let ty = self.annotated(ty)?;
        let held = self.annot.hold(waiting);
        let ty = self.leave_annotation(ty);
        let own = self.instance_of(ty);
        let expected = self.instance_of(ty);
        if self.annot.c.unify(own, frame.expected).is_err() {
            return Err(self.pattern_clash(loc));
        }
        self.w.pats.frames.push(frame);
        self.w.values.extend([own.0, held]);
        Ok(PatFlow::Child(inner, expected))
    }

    /// The pattern of an annotation is typed (1873-1891): it gets the type of the
    /// annotation. A variable becomes `_ as x`, the `_` with the type that was
    /// expected, which is what [`Walker::as_type`] reads. O(1), and 1 step an
    /// annotation right around that variable.
    fn resume_annotated(&mut self, frame: PatFrame, inner: PatIdx, part: u32) -> PatFlow {
        let own = Ty(self.w.values[frame.base as usize]);
        self.annot.release(self.w.values[frame.base as usize + 1]);
        self.leave_pattern();
        let mut pat = part;
        let row = &mut self.w.pats.rows[part as usize];
        if row.kind == PatKind::Var {
            let binder = std::mem::replace(&mut row.a, NONE);
            row.kind = PatKind::Any;
            let loc = self.w.pats.locs[part as usize];
            pat = self.row(PatKind::Alias, 0, binder, part, 0, own, loc);
            // The variable's node finds its binder when it is typed again.
            let mut node = inner;
            loop {
                #[cfg(test)]
                super::steps::tick();
                self.w.rows.pats[node.0 as usize].pat = pat;
                match &self.annot.arena.get_pat(node).ppat_desc {
                    PatternDesc::Ppat_constraint(parts) => node = parts.0,
                    _ => break,
                }
            }
        } else {
            row.ty = own;
        }
        self.written(frame.node, pat, own, NONE)
    }

    /// The node of `ty` when it is a polymorphic type (`Tpoly`). O(1).
    pub fn polymorphic(&mut self, ty: Ty) -> Option<Ty> {
        if ty.0 == NONE {
            return None;
        }
        let ty = self.annot.c.g.repr(ty);
        let node = self.annot.c.g.nodes[ty.0 as usize];
        is_polymorphic(self.annot.c, node).then_some(ty)
    }

    /// `Checker::instance_poly`, the new variables, with the names of the old
    /// ones, pushed on `WalkState::values`.
    pub fn instance_poly(&mut self, fixed: bool, poly: Ty) -> Ty {
        let mut vars = std::mem::take(&mut self.decls.uses.copies);
        vars.clear();
        let ty = self.annot.c.instance_poly(fixed, true, poly, &mut vars);
        self.w.values.extend(vars.iter().map(|ty| ty.0));
        self.decls.uses.copies = vars;
        ty
    }

    /// Whether a typed pattern is a variable or `_` under `as` and annotations:
    /// it matches every value, and as the only case it is needed. 1 step an
    /// `as`.
    pub fn matches_all(&self, mut pat: u32) -> bool {
        loop {
            #[cfg(test)]
            super::steps::tick();
            let row = self.w.pats.rows[pat as usize];
            match row.kind {
                PatKind::Any | PatKind::Var => return true,
                PatKind::Alias => pat = row.first,
                _ => return false,
            }
        }
    }

    /// The next part of the innermost frame, a tuple, an array, a constructor or a tag,
    /// or its row when there is none left. The slots of the frame hold the type of
    /// each part, and its pool index once it is typed. O(1); the last time O(parts),
    /// no step.
    pub(super) fn next_part(&mut self) -> Result<PatFlow, Stop> {
        let arena = self.annot.arena;
        let frame = *self.w.pats.frames.last().expect("a frame is open");
        let (state, base) = (frame.state as usize, frame.base as usize);
        let (kind, slots, parts) = match &arena.get_pat(frame.node).ppat_desc {
            PatternDesc::Ppat_tuple(parts) => (PatKind::Tuple, base, arena.pat_list(*parts)),
            PatternDesc::Ppat_array(parts) => (PatKind::Array, base, arena.pat_list(*parts)),
            PatternDesc::Ppat_construct(_, parts) => {
                let parts = arena.pat_list(parts.txt);
                let slots = base + CONSTRUCT_PARTS;
                (PatKind::Construct, slots, parts)
            }
            PatternDesc::Ppat_variant(tag) => {
                let parts = arena.pat_list(tag.1.txt);
                (PatKind::Variant, base + CONSTRUCT_PARTS, parts)
            }
            _ => unreachable!("a pattern with a list of parts"),
        };
        let count = self.w.values.len() - slots;
        if state < count {
            // `C((a, b))` for two arguments (`normalize_constructor_pat_args`,
            // 1318-1322), and `C(_)` for any number (1571).
            let part = match parts {
                [one] if count > 1 => match &arena.get_pat(*one).ppat_desc {
                    PatternDesc::Ppat_tuple(parts) => arena.pat_list(*parts)[state],
                    _ => {
                        if state > 0 {
                            // The `_` of the argument before, still in its one place
                            // (`Rows::shared_node`).
                            self.w.rows.pats[one.0 as usize].pat = NONE;
                        }
                        *one
                    }
                },
                parts => parts[state],
            };
            return Ok(PatFlow::Child(part, Ty(self.w.values[slots + state])));
        }
        let mut first = self.children(slots);
        let mut len = count;
        let mut member = NONE;
        let mut flags = 0;
        if matches!(kind, PatKind::Construct | PatKind::Variant) {
            member = self.w.values[base];
            if kind == PatKind::Construct && self.decls.is_extension(member) {
                flags = EXTENSION;
            }
            let tuple = self.w.values[base + 1];
            if tuple != NONE {
                // `C(a, b)` where the one argument is a tuple (1321), and
                // `#a(b, c)`, where it always is (1630): the row of the tuple
                // nobody wrote.
                let loc = match &arena.get_pat(frame.node).ppat_desc {
                    PatternDesc::Ppat_construct(_, parts) => parts.loc.0,
                    PatternDesc::Ppat_variant(tag) => tag.1.loc.0,
                    _ => unreachable!("a constructor or a tag"),
                };
                let pat = self.row(PatKind::Tuple, 0, NONE, first, len, Ty(tuple), loc);
                first = self.w.pats.lists.len() as u32;
                self.w.pats.lists.push(pat);
                len = 1;
            }
        }
        self.leave_pattern();
        let loc = arena.get_pat(frame.node).ppat_loc.0;
        if kind == PatKind::Variant {
            let part = match len {
                0 => NONE,
                _ => self.w.pats.lists[first as usize],
            };
            let pat = self.tagged_row(member, part, frame.expected, loc);
            return Ok(self.written(frame.node, pat, frame.expected, NONE));
        }
        let pat = self.row(kind, flags, member, first, len, frame.expected, loc);
        Ok(self.written(frame.node, pat, frame.expected, member))
    }

    /// The slots from `slots` on become a run of [`Pats::lists`], after its
    /// length when that is [`LONG`]. O(parts), no step.
    pub(super) fn children(&mut self, slots: usize) -> u32 {
        let parts = &self.w.values[slots..];
        if parts.is_empty() {
            return NONE;
        }
        let lists = &mut self.w.pats.lists;
        if parts.len() >= LONG as usize {
            lists.push(parts.len() as u32);
        }
        let first = lists.len() as u32;
        lists.extend_from_slice(parts);
        first
    }

    /// O(1): the innermost frame is left and its slots are taken off.
    fn leave_pattern(&mut self) {
        let frame = self.w.pats.frames.pop().expect("a frame is open");
        self.w.values.truncate(frame.base as usize);
    }

    /// Amortized O(1): a row of the pool.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn row(
        &mut self,
        kind: PatKind,
        flags: u8,
        a: u32,
        first: u32,
        len: usize,
        ty: Ty,
        loc: u32,
    ) -> u32 {
        let pat = Pat {
            kind,
            flags,
            len: len.min(LONG as usize) as u16,
            a,
            first,
            ty,
        };
        self.w.pats.push(pat, loc)
    }

    /// The row of `node` in the pool and its own. O(1).
    fn typed(
        &mut self,
        node: PatIdx,
        kind: PatKind,
        a: u32,
        first: u32,
        len: usize,
        ty: Ty,
    ) -> PatFlow {
        let loc = self.annot.arena.get_pat(node).ppat_loc.0;
        let pat = self.row(kind, 0, a, first, len, ty, loc);
        self.written(node, pat, ty, NONE)
    }

    /// The row of `node`. O(1).
    fn written(&mut self, node: PatIdx, pat: u32, ty: Ty, resolved: u32) -> PatFlow {
        let before = self.w.rows.set_pat(node, PatRow { ty, pat, resolved });
        self.met_before(before);
        PatFlow::Done(pat)
    }

    /// `Pattern_type_clash` at `loc`. O(1).
    #[cold]
    pub(super) fn pattern_clash(&mut self, loc: u32) -> Stop {
        self.refuse(ErrorKind::PatternTypeClash, loc, NONE)
    }

    /// `constant_or_raise` (366-369). O(digits), no step.
    fn constant(&mut self, constant: Constant, loc: u32) -> Result<(u32, PatConstant), Stop> {
        literal(self.annot.arena, constant).map_err(|kind| self.refuse(kind, loc, NONE))
    }

    /// `Ppat_interval` (1476-1512): the bounds in order, a constant when they are
    /// one. `char` is an `int`, so they may be mixed.
    fn interval(
        &mut self,
        node: PatIdx,
        low: Constant,
        high: Constant,
        loc: u32,
        expected: Ty,
    ) -> Result<PatFlow, Stop> {
        let (_, mut low) = self.constant(low, loc)?;
        let (_, mut high) = self.constant(high, loc)?;
        let value = |constant| match constant {
            PatConstant::Int(value) | PatConstant::Char(value) => Some(value),
            PatConstant::String(_) | PatConstant::Float(_) | PatConstant::Bigint(_) => None,
        };
        let (Some(from), Some(to)) = (value(low), value(high)) else {
            return Err(self.refuse(ErrorKind::InvalidInterval, loc, NONE));
        };
        if from > to {
            std::mem::swap(&mut low, &mut high);
        }
        let type_index = match (low, high) {
            (PatConstant::Char(_), PatConstant::Char(_)) => CHAR,
            _ => INT,
        };
        self.constant_type(type_index, expected)
            .map_err(|_clash| self.pattern_clash(loc))?;
        let constants = &mut self.w.pats.constants;
        let row = constants.len() as u32;
        constants.push(low);
        if from == to {
            return Ok(self.typed(node, PatKind::Constant, row, NONE, 0, expected));
        }
        constants.push(high);
        Ok(self.typed(node, PatKind::Interval, row, row + 1, 0, expected))
    }

    // ----- What a kind of pattern asks of its type, for both drivers -----

    /// The type of a literal, a predefined one without parameters, unified with
    /// `expected`. O(1) when that is the very type at a level that needs no
    /// lowering, else one unification.
    pub fn constant_type(&mut self, type_index: u32, expected: Ty) -> Result<(), Clash> {
        if self.is_constructor(type_index, expected) {
            return Ok(());
        }
        let ty = constructor(&mut self.annot.c.g, type_index, &[]);
        self.annot.c.unify(ty, expected)
    }

    /// Whether `ty` is the type `type_index`, unexpanded, at a level that needs
    /// no lowering: then unifying it with an instance on variables of its own
    /// changes nothing. O(1).
    fn is_constructor(&mut self, type_index: u32, ty: Ty) -> bool {
        let node = self.node_of(ty);
        let level = self.annot.c.g.level;
        node.tag() == CONSTR && node.a == type_index && node.level <= level
    }

    /// `Ppat_tuple` (1514-1518): the types of the parts pushed on
    /// `WalkState::values`. OCaml unifies a tuple of new variables with
    /// `expected`; when that is a tuple of the arity this only lowers its parts,
    /// and they are taken as they are, as `Walker::commit_function` takes those
    /// of an arrow. One head expansion and the lowering, or `arity + 1` nodes and
    /// one unification. `level` is that of the new variables: [`GENERIC`] in an
    /// expression (`newgenvar`, 2943), which lowers nothing.
    pub fn tuple_types(&mut self, arity: usize, expected: Ty, level: u32) -> Result<(), Clash> {
        let c = &mut *self.annot.c;
        let head = c.expand_head(expected, ExpandMode::Safe)?;
        let node = c.g.nodes[head.0 as usize];
        // A polymorphic type is a node of the same tag, and no tuple.
        let plain = node.tag() == TUPLE && node.head & EXTENDED == 0;
        if plain && node.arity() as usize == arity {
            if level != GENERIC {
                c.lower(expected, level)?;
                c.lower(head, level)?;
            }
            let parts = node.b as usize..node.b as usize + arity;
            let parts = c.g.lists[parts].iter().map(|part| part.0);
            self.w.values.extend(parts);
            return Ok(());
        }
        let slots = self.w.values.len();
        for _ in 0..arity {
            let ty = variable(&mut c.g);
            c.g.nodes[ty.0 as usize].level = level;
            self.w.values.push(ty.0);
        }
        let g = &mut c.g;
        let b = g.lists.len() as u32;
        g.lists
            .extend(self.w.values[slots..].iter().map(|&part| Ty(part)));
        let tuple = Node {
            head: TUPLE | (arity as u32) << 8,
            level,
            a: NONE,
            b,
        };
        let tuple = g.push(tuple);
        c.unify(tuple, expected)
    }

    /// `Ppat_array` (1773-1777), and the same for the other types of one argument:
    /// the type of the elements of a `container` (`array`, `list` or `dict`), taken
    /// from `expected` when that is one, as in [`Walker::tuple_types`].
    pub fn element_type(&mut self, container: u32, expected: Ty, level: u32) -> Result<Ty, Clash> {
        let c = &mut *self.annot.c;
        let head = c.expand_head(expected, ExpandMode::Safe)?;
        let node = c.g.nodes[head.0 as usize];
        if node.tag() == CONSTR && node.a == container {
            if level != GENERIC {
                c.lower(expected, level)?;
                c.lower(head, level)?;
            }
            return Ok(c.g.lists[node.b as usize + 1]);
        }
        let element = variable(&mut c.g);
        c.g.nodes[element.0 as usize].level = level;
        let whole = constructor(&mut c.g, container, &[element]);
        c.g.nodes[whole.0 as usize].level = level;
        c.unify(whole, expected)?;
        Ok(element)
    }

    /// `Ppat_construct` (1606-1611): the types of the member's arguments pushed on
    /// `WalkState::values`, its result unified with `expected`. One instance of
    /// the member and one unification; O(1) for a constant constructor whose type
    /// is written there and which states no result. Answers the type, the member's own when `expected` is
    /// `Ty(NONE)`.
    pub fn construct_types(&mut self, member: u32, expected: Ty) -> Result<Ty, Clash> {
        let row = self.decls.members[member as usize];
        let count = (row.flags >> MEMBER_ARGS_SHIFT) as usize;
        let own = self.annot.c.g.nodes[row.result.0 as usize].a;
        if count == 0
            && row.flags & MEMBER_RESULT == 0
            && expected.0 != NONE
            && self.is_constructor(own, expected)
        {
            if self.node_of(expected).arity() != 0 {
                // `unify` expands both, but links two names without arguments
                // (compiler/ml/ctype.ml:2249-2257, 2279).
                self.annot.c.check_env();
            }
            return Ok(expected);
        }
        let mut copies = std::mem::take(&mut self.decls.uses.copies);
        copies.clear();
        let arguments = &self.decls.types[row.types as usize..row.types as usize + count];
        let c = &mut *self.annot.c;
        let result = c.instance_constructor(arguments, row.result, &mut copies);
        self.w.values.extend(copies.iter().map(|ty| ty.0));
        self.decls.uses.copies = copies;
        if expected.0 == NONE {
            return Ok(result);
        }
        c.unify(result, expected)?;
        Ok(expected)
    }

    /// `type_label_pat` (1728-1733): the type of the label, its record unified
    /// with `record`. The variables of a polymorphic one are pushed on
    /// `WalkState::values`; when there are any the level is one more, until
    /// [`Walker::leave_label`]. `fixed` for a value the field is given (4309): the
    /// variables may not be bound. One instance and one unification.
    pub fn label_types(&mut self, fixed: bool, member: u32, record: Ty) -> Result<Ty, Clash> {
        let row = self.decls.members[member as usize];
        let argument = self.decls.types[row.types as usize];
        let mut vars = std::mem::take(&mut self.decls.uses.copies);
        vars.clear();
        let c = &mut *self.annot.c;
        c.g.begin_def();
        let (argument, result) = c.instance_label(fixed, argument, row.result, &mut vars);
        if vars.is_empty() {
            c.g.end_def();
        }
        self.w.values.extend(vars.iter().map(|ty| ty.0));
        self.decls.uses.copies = vars;
        c.unify(result, record)?;
        Ok(argument)
    }

    /// The pattern of a label is typed (1734-1743): the variables from slot
    /// `vars` on are taken off. Whether one of them is no longer a variable of its
    /// own: then the label is not polymorphic any more. O(1) without variables.
    fn leave_label(&mut self, vars: usize, argument: Ty) -> bool {
        if self.w.values.len() == vars {
            return false;
        }
        let c = &mut *self.annot.c;
        c.g.end_def();
        c.generalize(argument);
        for &var in &self.w.values[vars..] {
            c.generalize(Ty(var));
        }
        let mut instantiated = false;
        for at in vars..self.w.values.len() {
            let node = self.head_of(Ty(self.w.values[at]));
            instantiated |= node.tag() != VAR || node.level != GENERIC;
        }
        self.w.values.truncate(vars);
        instantiated
    }

    // ----- Constructors -----

    /// `Ppat_construct` (1534-1630) up to its first argument. Slots: the member;
    /// the type of the tuple nobody wrote ([`NONE`] when there is none); a part
    /// each.
    fn enter_construct_pattern(
        &mut self,
        node: PatIdx,
        expected: Ty,
        loc: u32,
    ) -> Result<PatFlow, Stop> {
        let arena = self.annot.arena;
        let PatternDesc::Ppat_construct(lid, arguments) = &arena.get_pat(node).ppat_desc else {
            unreachable!("a constructor");
        };
        let member = self.constructor(lid, expected, PATTERN, loc)?;
        let flags = self.decls.members[member as usize].flags;
        if flags & MEMBER_RESULT != 0 {
            return Err(Stop::Declined(Declined::GadtMatch));
        }
        let arity = (flags >> MEMBER_ARGS_SHIFT) as usize;
        let written = arena.pat_list(arguments.txt);
        let mut provided = written.len();
        // The shape of the arguments is known once the constructor is
        // (1318-1322, 1567-1579).
        if let [one] = written {
            let argument = arena.get_pat(*one);
            match &argument.ppat_desc {
                PatternDesc::Ppat_tuple(parts) if arity > 1 => provided = parts.len(),
                PatternDesc::Ppat_any if arity != 1 => {
                    if arity == 0 {
                        self.warn(WarningKind::WildcardOfConstant, argument.ppat_loc.0, NONE);
                    }
                    provided = arity;
                }
                PatternDesc::Ppat_constant(_) if flags & MEMBER_LITERAL != 0 && arity == 1 => {
                    self.warn(WarningKind::FragileLiteral, argument.ppat_loc.0, NONE);
                }
                _ => {}
            }
        }
        let tuple = provided > 1 && arity == 1;
        if provided != arity && !tuple {
            let count = provided as u32;
            return Err(self.refuse(ErrorKind::ConstructorArityMismatch, loc, count));
        }
        if flags & MEMBER_INLINE != 0 {
            self.no_constraint(written[0])?;
        }
        self.w.values.extend_from_slice(&[member, NONE]);
        self.construct_types(member, expected)
            .map_err(|_clash| self.pattern_clash(loc))?;
        if tuple {
            let ty = self.w.values.pop().expect("one argument");
            let slot = self.w.values.len() - 1;
            self.w.values[slot] = ty;
            let level = self.annot.c.g.level;
            self.tuple_types(provided, Ty(ty), level)
                .map_err(|_clash| self.pattern_clash(arguments.loc.0))?;
        }
        self.next_part()
    }

    /// `check_non_escaping` (compiler/ml/typecore.ml:1600-1610) of the payload of a
    /// constructor with an inline record, whose type nobody may write. 1 step an
    /// alternative and an alias. (R6e)
    fn no_constraint(&mut self, pattern: PatIdx) -> Result<(), Stop> {
        let arena = self.annot.arena;
        let mut waiting = vec![pattern];
        while let Some(pattern) = waiting.pop() {
            #[cfg(test)]
            super::steps::tick();
            let pattern = arena.get_pat(pattern);
            match &pattern.ppat_desc {
                PatternDesc::Ppat_or(left, right) => waiting.extend([*right, *left]),
                PatternDesc::Ppat_alias(below, _) => waiting.push(*below),
                PatternDesc::Ppat_constraint(..) => {
                    let loc = pattern.ppat_loc.0;
                    return Err(self.refuse(ErrorKind::InlinedRecordEscape, loc, NONE));
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// A warning at `loc`. O(1).
    pub fn warn(&mut self, kind: WarningKind, loc: u32, a: u32) {
        self.annot.scopes.warn(kind, loc, a, 0);
    }

    // ----- Records -----

    /// `Ppat_record` (1702-1771) up to its first field. Slots: the type of the
    /// record; the type of the field being typed; how many scopes of warnings were
    /// open before the fields; two a field in the order of the
    /// declaration, its member and its place among the fields written, which its
    /// pool index replaces; the variables of the field being typed.
    ///
    /// Cost: [`Walker::labels`] and a sort of the fields.
    fn enter_record_pattern(
        &mut self,
        fields: &'a [PatternRecordField],
        expected: Ty,
        loc: u32,
        binds: BinderKind,
    ) -> Result<PatFlow, Stop> {
        self.no_record_on_dict(expected, fields.is_empty(), loc)?;
        let known = match self.concrete(expected) {
            Some(known) if self.members_of(known.declaration).kind == RECORD => Some(known),
            Some(_) | None => None,
        };
        let record = match known {
            Some(_) => expected,
            None => variable(&mut self.annot.c.g),
        };
        self.labels(fields.iter().map(|field| field.lid), known, false, loc)?;
        let depth = self.annot.scopes.warning_sets.depth();
        self.w.values.extend_from_slice(&[record.0, NONE, depth]);
        self.sort_labels();
        for at in (self.field_slots()..self.w.values.len()).step_by(2) {
            if fields[self.w.values[at + 1] as usize].opt {
                self.w.values[at] |= FIELD_OPTIONAL;
            }
        }
        self.next_field(fields, loc, binds)
    }

    /// The names of a `let` are in the order of `Typedtree.bound_idents`
    /// (compiler/ml/typedtree.ml:494-513), which its unit and its module export them
    /// in. That is the order they are typed in, but for the rest of a record: it is
    /// typed after the fields and comes before their names. So its place is kept
    /// before the first field. The variables of a case stay in the order typed. O(1).
    fn keep_rest(&mut self) {
        self.w.pats.kept.push(self.w.variables.len() as u32);
        self.w.variables.push(Binder(NONE));
        self.w.pats.types.push(Ty(NONE));
    }

    /// The rest is typed, the last variable: it goes to the place kept. O(1).
    fn place_rest(&mut self) {
        let at = self.w.pats.kept.pop().expect("a place is kept") as usize;
        self.w.variables.swap_remove(at);
        self.w.pats.types.swap_remove(at);
    }

    /// The first slot of the fields of the innermost frame. O(1).
    fn field_slots(&self) -> usize {
        let frame = self.w.pats.frames.last().expect("a frame is open");
        frame.base as usize + RECORD_FIELDS
    }

    /// The node a type is now. O(links).
    pub fn node_of(&mut self, ty: Ty) -> Node {
        let g = &mut self.annot.c.g;
        let ty = g.repr(ty);
        g.nodes[ty.0 as usize]
    }

    /// The node of `expand_head env ty`. One head expansion.
    pub fn head_of(&mut self, ty: Ty) -> Node {
        let head = self.annot.c.expand_head(ty, ExpandMode::Safe);
        self.node_of(head.unwrap_or(ty))
    }

    /// `check_no_record_syntax_on_dict` (1064-1070), which allows a record that is
    /// `empty`. One head expansion.
    pub fn no_record_on_dict(&mut self, ty: Ty, empty: bool, loc: u32) -> Result<(), Stop> {
        let node = self.head_of(ty);
        if !empty && node.tag() == CONSTR && node.a == DICT {
            return Err(self.refuse(ErrorKind::RecordSyntaxOnDict, loc, NONE));
        }
        Ok(())
    }

    /// The labels just chosen (`Members::chosen`) pushed on `WalkState::values` in
    /// the order of the declaration, those of one position in the order written
    /// (`List.sort`, 1227-1231): the member, then its place among those written. A
    /// record written in the order of its declaration, one comparison a label,
    /// is not sorted.
    pub fn sort_labels(&mut self) {
        let chosen = &self.decls.uses.chosen;
        let first = self.w.values.len();
        for (at, &member) in chosen.iter().enumerate() {
            self.w.values.extend_from_slice(&[member, at as u32]);
        }
        // Members of one type are in the order of its declaration. Those of
        // two types do not unify; the positions still decide which is typed
        // first.
        let g = &mut self.annot.c.g;
        let members = &self.decls.members;
        let mut owner = |member: u32| {
            let result = g.repr(members[member as usize].result);
            g.nodes[result.0 as usize].a
        };
        let in_order = chosen
            .windows(2)
            .all(|pair| pair[0] <= pair[1] && owner(pair[0]) == owner(pair[1]));
        if in_order {
            return;
        }
        let mut order = std::mem::take(&mut self.decls.uses.order);
        order.clear();
        for at in 0..self.decls.uses.chosen.len() {
            let member = self.decls.uses.chosen[at];
            order.push([self.owner(member).1, at as u32]);
        }
        order.sort_unstable();
        self.w.values.truncate(first);
        for &[_, at] in &order {
            let member = self.decls.uses.chosen[at as usize];
            self.w.values.extend_from_slice(&[member, at]);
        }
        self.decls.uses.order = order;
    }

    /// The field of the innermost frame's state, or the record's row (1713-1771).
    fn next_field(
        &mut self,
        fields: &'a [PatternRecordField],
        loc: u32,
        binds: BinderKind,
    ) -> Result<PatFlow, Stop> {
        let arena = self.annot.arena;
        let frame = *self.w.pats.frames.last().expect("a frame is open");
        let (base, state) = (frame.base as usize, frame.state as usize);
        let record = Ty(self.w.values[base]);
        if let Some(&written) = self.w.values.get(base + RECORD_FIELDS + 2 * state + 1) {
            let word = self.w.values[base + RECORD_FIELDS + 2 * state];
            let member = word & !FIELD_OPTIONAL;
            let field = &fields[written as usize];
            let place = arena.get_pat(field.pat).ppat_loc.0;
            let optional = self.decls.members[member as usize].flags & MEMBER_OPTIONAL != 0;
            if field.opt && !optional {
                return Err(self.refuse(ErrorKind::FieldNotOptional, place, member));
            }
            let ty = self
                .label_types(false, member, record)
                .map_err(|_clash| self.pattern_clash(loc))?;
            self.w.values[base + 1] = ty.0;
            let ty = match optional && !field.opt {
                true => self.option_payload(ty, ErrorKind::PatternTypeClash, place)?,
                false => ty,
            };
            return Ok(PatFlow::Child(field.pat, ty));
        }
        // `check_recordpat_labels` (1201-1240): two of one position are
        // neighbours, and the error is at the first label of all.
        for at in 1..state {
            let slot = base + RECORD_FIELDS + 2 * at;
            let (this, before) = (self.w.values[slot], self.w.values[slot - 2]);
            if self.label_position(this) == self.label_position(before) {
                let member = this & !FIELD_OPTIONAL;
                let first = self.first_label(fields);
                return Err(self.refuse(ErrorKind::LabelMultiplyDefined, first, member));
            }
        }
        if state != 0 {
            let member = self.w.values[base + RECORD_FIELDS] & !FIELD_OPTIONAL;
            let (owner, _) = self.owner(member);
            if (state as u32) < self.members_of(owner).len && self.is_closed(frame.node) {
                // The pattern that will be pushed says which are missing.
                let pat = self.w.pats.rows.len() as u32;
                self.annot
                    .scopes
                    .warn(WarningKind::MissingFields, loc, pat, owner);
            }
        }
        self.annot
            .c
            .unify(record, frame.expected)
            .map_err(|_clash| self.pattern_clash(loc))?;
        let PatternDesc::Ppat_record(written) = &arena.get_pat(frame.node).ppat_desc else {
            unreachable!("a record");
        };
        let (mut flags, mut binder) = (0, NONE);
        if let Some(rest) = &written.2 {
            let matched = Matched {
                node: frame.node,
                loc,
                record,
                slots: base + RECORD_FIELDS,
                count: state,
            };
            (flags, binder) = (REST, self.record_rest(rest, matched, binds)?.0);
            if binds == BinderKind::Let {
                self.place_rest();
            }
        }
        let mut first = self.fields(base + RECORD_FIELDS, state, 2);
        if flags & REST != 0 {
            if first == NONE {
                first = self.w.pats.lists.len() as u32;
            }
            self.w.pats.lists.push(binder);
        }
        let depth = self.w.values[base + 2];
        self.annot.scopes.warning_sets.leave_to(depth);
        self.leave_pattern();
        let pat = self.row(
            PatKind::Record,
            flags,
            binder,
            first,
            state,
            frame.expected,
            loc,
        );
        if flags & REST != 0 {
            self.w.pats.rests.push([pat, binder]);
        }
        Ok(self.written(frame.node, pat, frame.expected, NONE))
    }

    /// Whether a record pattern is written without `_` and `...rest` (1746). O(1).
    fn is_closed(&self, node: PatIdx) -> bool {
        match &self.annot.arena.get_pat(node).ppat_desc {
            PatternDesc::Ppat_record(record) => {
                record.1 == ClosedFlag::Closed && record.2.is_none()
            }
            _ => false,
        }
    }

    /// Where the label of the lowest position is, the first written of those.
    /// Only for an error: O(fields).
    #[cold]
    fn first_label(&mut self, fields: &[PatternRecordField]) -> u32 {
        // The slots have forgotten the order written: the row of each field's
        // pattern has it.
        let slot = self.field_slots();
        let pat = self.w.values[slot + 1];
        let field = fields.iter().find(|field| {
            let typed = self.w.rows.pats[field.pat.0 as usize].pat;
            typed == pat || {
                // Under the `Some` of an optional field.
                let row = self.w.pats.rows[pat as usize];
                row.flags & IMPLICIT_OPTION != 0 && self.w.pats.lists[row.first as usize] == typed
            }
        });
        field.expect("a field was typed").lid.loc.0
    }

    /// The slots of `count` fields become a run of [`Pats::lists`], as in
    /// [`Walker::children`]; `words` each. O(fields), no step.
    fn fields(&mut self, slots: usize, count: usize, words: usize) -> u32 {
        if count == 0 {
            return NONE;
        }
        let lists = &mut self.w.pats.lists;
        if count >= LONG as usize {
            lists.push(count as u32);
        }
        let first = lists.len() as u32;
        lists.extend_from_slice(&self.w.values[slots..slots + words * count]);
        first
    }

    /// The pattern of a field is typed.
    fn resume_record_pattern(
        &mut self,
        at: usize,
        part: u32,
        binds: BinderKind,
    ) -> Result<PatFlow, Stop> {
        let arena = self.annot.arena;
        let frame = self.w.pats.frames[at];
        let pattern = arena.get_pat(frame.node);
        let PatternDesc::Ppat_record(record) = &pattern.ppat_desc else {
            unreachable!("a record");
        };
        let fields = arena.pat_field_list(record.0);
        let base = frame.base as usize;
        let slot = base + RECORD_FIELDS + 2 * frame.state as usize;
        let ty = Ty(self.w.values[base + 1]);
        let vars = base + RECORD_FIELDS + 2 * fields.len();
        if self.leave_label(vars, ty) {
            let label = &fields[self.w.values[slot + 1] as usize];
            let name = self.decls.members[(self.w.values[slot] & !FIELD_OPTIONAL) as usize].name;
            return Err(self.refuse(ErrorKind::PolymorphicLabel, label.lid.loc.0, name.0));
        }
        let word = self.w.values[slot];
        let member = word & !FIELD_OPTIONAL;
        let optional = self.decls.members[member as usize].flags & MEMBER_OPTIONAL != 0;
        self.w.values[slot + 1] = if optional && word & FIELD_OPTIONAL == 0 {
            let loc = self.w.pats.locs[part as usize];
            self.implicit_some(part, ty, loc)
        } else {
            part
        };
        self.w.pats.frames[at].state += 1;
        self.next_field(fields, pattern.ppat_loc.0, binds)
    }

    /// `wrap_some` (1337-1341): the `Some` around the typed pattern `part`, a row
    /// at `loc` of the type `ty`. O(1).
    pub fn implicit_some(&mut self, part: u32, ty: Ty, loc: u32) -> u32 {
        let first = self.w.pats.lists.len() as u32;
        self.w.pats.lists.push(part);
        let some = self.some_member();
        self.row(PatKind::Construct, IMPLICIT_OPTION, some, first, 1, ty, loc)
    }

    // ----- Dicts -----

    /// `Ppat_dict` (1666-1701) up to its first entry. All keys are looked at
    /// first. Slots: the type of the values; `option` of it; three an entry, as in
    /// [`PatKind::Dict`]. (R5b-6)
    ///
    /// What the entries are matched with does not depend on the expected type:
    /// that is unified last. O(entries) and 2 nodes, no step. That last
    /// unification looks for the variable in all that is below, as `occur` does in
    /// OCaml (ctype.ml:2218, 2240): patterns n deep cost O(n^2).
    fn enter_dict_pattern(
        &mut self,
        entries: &'a [DictPatternEntry],
        loc: u32,
    ) -> Result<PatFlow, Stop> {
        if entries.len() > 1 {
            self.no_key_twice(entries)?;
        }
        let g = &mut self.annot.c.g;
        let value = variable(g);
        let option = constructor(g, OPTION, &[value]);
        self.w.values.extend_from_slice(&[value.0, option.0]);
        for entry in entries {
            let optional = u32::from(entry.pdp_optional);
            self.w
                .values
                .extend_from_slice(&[entry.pdp_key.txt.raw(), optional, NONE]);
        }
        self.next_entry(entries, loc)
    }

    /// The second of two equal keys is `Dict_key_multiply_defined` (1670-1676): of
    /// several the one written first. The keys are compared as they are written.
    /// A sort of the entries' keys, no step.
    fn no_key_twice(&mut self, entries: &[DictPatternEntry]) -> Result<(), Stop> {
        let mut order = std::mem::take(&mut self.decls.uses.order);
        order.clear();
        for (at, entry) in entries.iter().enumerate() {
            let name = self.name(entry.pdp_key.txt);
            order.push([name.0, at as u32]);
        }
        order.sort_unstable();
        let again = order.windows(2).filter(|pair| pair[0][0] == pair[1][0]);
        let again = again.map(|pair| pair[1]).min_by_key(|&[_, at]| at);
        self.decls.uses.order = order;
        match again {
            None => Ok(()),
            Some([name, at]) => {
                let loc = entries[at as usize].pdp_key.loc.0;
                Err(self.refuse(ErrorKind::DictKeyMultiplyDefined, loc, name))
            }
        }
    }

    /// The entry of the innermost frame's state, or the dict's row (1681-1701).
    /// O(1); the last time O(entries), no step, and one unification.
    fn next_entry(&mut self, entries: &'a [DictPatternEntry], loc: u32) -> Result<PatFlow, Stop> {
        let frame = *self.w.pats.frames.last().expect("a frame is open");
        let (base, state) = (frame.base as usize, frame.state as usize);
        if let Some(entry) = entries.get(state) {
            // Without `?` the pattern stands in a `Some`: `option<'v>` with an
            // instance of its result leaves the pattern `'v`.
            let ty = self.w.values[base + usize::from(entry.pdp_optional)];
            return Ok(PatFlow::Child(entry.pdp_pattern, Ty(ty)));
        }
        let value = Ty(self.w.values[base]);
        let dict = constructor(&mut self.annot.c.g, DICT, &[value]);
        self.annot
            .c
            .unify(dict, frame.expected)
            .map_err(|_clash| self.pattern_clash(loc))?;
        let first = self.fields(base + DICT_ENTRIES, state, 3);
        self.leave_pattern();
        Ok(self.typed(
            frame.node,
            PatKind::Dict,
            NONE,
            first,
            state,
            frame.expected,
        ))
    }

    /// The pattern of an entry is typed.
    fn resume_dict_pattern(
        &mut self,
        at: usize,
        entries: &'a [DictPatternEntry],
        part: u32,
    ) -> Result<PatFlow, Stop> {
        let frame = self.w.pats.frames[at];
        let base = frame.base as usize;
        let slot = base + DICT_ENTRIES + 3 * frame.state as usize;
        self.w.values[slot + 2] = if self.w.values[slot + 1] == 0 {
            let loc = self.w.pats.locs[part as usize];
            let option = Ty(self.w.values[base + 1]);
            self.implicit_some(part, option, loc)
        } else {
            part
        };
        self.w.pats.frames[at].state += 1;
        let loc = self.annot.arena.get_pat(frame.node).ppat_loc.0;
        self.next_entry(entries, loc)
    }

    /// The member of the predefined `Some`. O(1).
    pub fn some_member(&self) -> u32 {
        self.decls.rows[OPTION as usize].members + 1
    }

    /// The type a value has inside the `Some` that an optional field stands
    /// for (`wrap_some`, 1337-1341): the argument of the predefined `option`. Of
    /// a field whose `option` is another type of the unit (decision 99) the
    /// predefined `Some` is not one, an error without a place, and of one that
    /// is no variant the clash is at `loc`. O(1), and for an abbreviation
    /// [`Walker::concrete`] and one unification.
    pub fn option_payload(&mut self, ty: Ty, clash: ErrorKind, loc: u32) -> Result<Ty, Stop> {
        let node = self.node_of(ty);
        if node.tag() == CONSTR && node.a == OPTION {
            return Ok(self.annot.c.g.lists[node.b as usize + 1]);
        }
        if let Some(known) = self.concrete(ty)
            && self.members_of(known.declaration).kind == super::decl::VARIANT
            && !self.same_type(known.declaration, OPTION)
        {
            return Err(self.refuse(ErrorKind::NameTypeMismatch, NONE, NONE));
        }
        let some = self.some_member();
        self.construct_types(some, ty)
            .map_err(|_clash| self.refuse(clash, loc, NONE))?;
        Ok(Ty(self.w.values.pop().expect("one argument")))
    }

    // ----- The variables of an or-pattern -----

    /// The left part of an or-pattern is typed (1787-1799): its slots are the
    /// length `WalkState::variables` had, the scopes of warnings that were open, the pool
    /// index `part`, and the binder and
    /// type of each variable of the part, which are taken off the list. Their
    /// names may be bound again, to the same binders. 1 step a variable.
    fn leave_left_part(&mut self, base: usize, part: u32) {
        let mark = self.w.values[base] as usize;
        self.w.values.push(part);
        for at in mark..self.w.variables.len() {
            #[cfg(test)]
            super::steps::tick();
            let binder = self.w.variables[at];
            self.w
                .values
                .extend_from_slice(&[binder.0, self.w.pats.types[at].0]);
            let name = Key(self.annot.scopes.binders.key[binder.0 as usize])
                .name()
                .0 as usize;
            self.w.named[name] = self.w.pattern_group | LEFT_PART;
            let left = &mut self.w.pats.left;
            if name >= left.len() {
                left.resize(self.w.named.len(), NONE);
            }
            left[name] = binder.0;
        }
        self.w.variables.truncate(mark);
        self.w.pats.types.truncate(mark);
    }

    /// `enter_orpat_variables` (572-609): the two parts must bind the same names,
    /// and the types of each are unified in the order of the names. The variables are
    /// then those of the left part. 1 step a variable, a sort of each part by the
    /// text of the names when it has two or more.
    fn leave_right_part(&mut self, base: usize, loc: u32) -> Result<(), Stop> {
        let mark = self.w.values[base] as usize;
        let slots = base + 3;
        let count = (self.w.values.len() - slots) / 2;
        let found = self.w.variables.len() - mark;
        if count == 0 && found == 0 {
            return Ok(());
        }
        // The places of each part's variables, by name.
        let first = self.w.values.len();
        self.w.values.extend(0..count as u32);
        self.w.values.extend(0..found as u32);
        {
            let binders = &self.annot.scopes.binders;
            let names = &self.annot.scopes.names;
            let text = |binder: u32| names.text(Key(binders.key[binder as usize]).name());
            let (done, places) = self.w.values.split_at_mut(first);
            let (left, right) = places.split_at_mut(count);
            if count > 1 {
                left.sort_unstable_by_key(|&at| text(done[slots + 2 * at as usize]));
            }
            if found > 1 {
                let variables = &self.w.variables[mark..];
                right.sort_unstable_by_key(|&at| text(variables[at as usize].0));
            }
        }
        for at in 0..count.max(found) {
            #[cfg(test)]
            super::steps::tick();
            let left = (at < count).then(|| {
                let slot = slots + 2 * self.w.values[first + at] as usize;
                (self.w.values[slot], Ty(self.w.values[slot + 1]))
            });
            let right = (at < found).then(|| {
                let at = mark + self.w.values[first + count + at] as usize;
                (self.w.variables[at].0, self.w.pats.types[at])
            });
            let name = |binder: u32| Key(self.annot.scopes.binders.key[binder as usize]).name();
            let missing = match (left, right) {
                (Some((left, left_ty)), Some((right, right_ty))) => {
                    let (left, right) = (name(left), name(right));
                    if left == right {
                        if self.annot.c.unify(left_ty, right_ty).is_err() {
                            return Err(self.refuse(ErrorKind::OrPatternTypeClash, loc, left.0));
                        }
                        continue;
                    }
                    let names = &self.annot.scopes.names;
                    if names.text(left) < names.text(right) {
                        left
                    } else {
                        right
                    }
                }
                (Some((only, _)), None) | (None, Some((only, _))) => name(only),
                (None, None) => unreachable!("up to the longer list"),
            };
            return Err(self.refuse(ErrorKind::OrPatternVariables, loc, missing.0));
        }
        // 1799-1800: the variables of the left part, in its order.
        self.w.variables.truncate(mark);
        self.w.pats.types.truncate(mark);
        for at in 0..count {
            let slot = slots + 2 * at;
            self.w.variables.push(Binder(self.w.values[slot]));
            self.w.pats.types.push(Ty(self.w.values[slot + 1]));
        }
        Ok(())
    }

    // ----- The type of `as` -----

    /// `build_as_type` (611-657) of a typed pattern: what `P as x` gives `x`, which
    /// may be more general than the type matched. A pattern below which nothing can
    /// refine it has its own type. The error of a part is at the part.
    ///
    /// OCaml goes down into an `as` below; here its variable has the answer,
    /// and an instance of that is taken, so nested ones cost one walk.
    ///
    /// Cost: 2 steps a pattern up to the first that cannot be refined or is
    /// itself an `as`; for a constructor or record of these an instance of it and a
    /// unification a part, for a record one or two of each a label of its TYPE.
    fn as_type(&mut self, root: u32) -> Result<Ty, Stop> {
        debug_assert!(self.w.pats.work.is_empty());
        self.w.pats.order.clear();
        self.w.pats.work.push(root);
        while let Some(at) = self.w.pats.work.pop() {
            #[cfg(test)]
            super::steps::tick();
            self.w.pats.order.push(at);
            let pats = &mut self.w.pats;
            let pat = pats.rows[at as usize];
            let (first, len) = pats.children(pat);
            match pat.kind {
                PatKind::Tuple | PatKind::Construct | PatKind::Variant | PatKind::Or => {
                    if pat.flags & TYPE_SPREAD != 0 || self.keeps_type(at) {
                        continue;
                    }
                    let pats = &mut self.w.pats;
                    let parts = &pats.lists[first..first + len];
                    pats.work.extend(parts.iter().rev());
                }
                PatKind::Record => {
                    if self.keeps_type(at) {
                        continue;
                    }
                    for field in (0..len).rev() {
                        let member = self.w.pats.lists[first + 2 * field] & !FIELD_OPTIONAL;
                        if self.refinable(member) {
                            let part = self.w.pats.lists[first + 2 * field + 1];
                            self.w.pats.work.push(part);
                        }
                    }
                }
                PatKind::Any
                | PatKind::Var
                | PatKind::Alias
                | PatKind::Constant
                | PatKind::Interval
                | PatKind::Array
                | PatKind::Dict => {}
            }
        }
        // Parts after their pattern in `order`: taken from its end, each finds
        // the types of its parts on the top of the slots, the first on top.
        let bottom = self.w.values.len();
        while let Some(at) = self.w.pats.order.pop() {
            #[cfg(test)]
            super::steps::tick();
            let ty = self.as_type_of(at)?;
            self.w.values.push(ty.0);
        }
        debug_assert_eq!(self.w.values.len(), bottom + 1);
        Ok(Ty(self.w.values.pop().expect("the root's")))
    }

    /// Whether a constructor or record keeps its type under `as`, being private
    /// (618, 636) or without fields (633). O(1).
    fn keeps_type(&mut self, at: u32) -> bool {
        let pat = self.w.pats.rows[at as usize];
        let member = match pat.kind {
            PatKind::Construct => pat.a,
            PatKind::Record if pat.len == 0 => return true,
            PatKind::Record => self.w.pats.lists[pat.first as usize] & !FIELD_OPTIONAL,
            _ => return false,
        };
        let (owner, _) = self.owner(member);
        self.members_of(owner).private
    }

    /// Whether the pattern of a field gives the record a type: not of a mutable
    /// field, nor of a polymorphic one (642-649). O(1).
    fn refinable(&mut self, member: u32) -> bool {
        let row = self.decls.members[member as usize];
        if row.flags & MEMBER_MUTABLE != 0 {
            return false;
        }
        let node = self.node_of(self.decls.types[row.types as usize]);
        !is_polymorphic(self.annot.c, node)
    }

    /// The type under `as` of one pattern, whose parts' types are on the top of
    /// `WalkState::values` and are taken off.
    fn as_type_of(&mut self, at: u32) -> Result<Ty, Stop> {
        let pat = self.w.pats.rows[at as usize];
        let (first, len) = self.w.pats.children(pat);
        match pat.kind {
            PatKind::Tuple => {
                let g = &mut self.annot.c.g;
                let b = g.lists.len() as u32;
                for _ in 0..len {
                    g.lists.push(Ty(self.w.values.pop().expect("a part")));
                }
                let level = g.level;
                Ok(g.push(Node {
                    head: TUPLE | (len as u32) << 8,
                    level,
                    a: NONE,
                    b,
                }))
            }
            PatKind::Construct => {
                if self.keeps_type(at) {
                    return Ok(pat.ty);
                }
                let row = self.decls.members[pat.a as usize];
                let mut copies = std::mem::take(&mut self.decls.uses.copies);
                copies.clear();
                let arguments = row.types as usize..row.types as usize + len;
                let arguments = &self.decls.types[arguments];
                let c = &mut *self.annot.c;
                let result = c.instance_constructor(arguments, row.result, &mut copies);
                let mut clash = None;
                for (part, &argument) in copies.iter().enumerate() {
                    let ty = Ty(self.w.values.pop().expect("a part"));
                    if clash.is_none() && self.annot.c.unify(ty, argument).is_err() {
                        clash = Some(self.w.pats.lists[first + part]);
                    }
                }
                self.decls.uses.copies = copies;
                match clash {
                    Some(part) => Err(self.pattern_clash(self.w.pats.locs[part as usize])),
                    None => Ok(result),
                }
            }
            // 625-635.
            PatKind::Variant => {
                let payload = match len {
                    0 => NONE,
                    _ => self.w.values.pop().expect("a part"),
                };
                Ok(self.annot.c.tag_row(pat.a, Ty(payload)))
            }
            // 673-675.
            PatKind::Or if pat.flags & TYPE_SPREAD != 0 => Ok(self.annot.c.open_copy(Ty(pat.a))),
            PatKind::Or => {
                let left = Ty(self.w.values.pop().expect("a part"));
                let right = Ty(self.w.values.pop().expect("a part"));
                if self.annot.c.unify(right, left).is_err() {
                    let part = self.w.pats.lists[first + 1];
                    return Err(self.pattern_clash(self.w.pats.locs[part as usize]));
                }
                Ok(left)
            }
            PatKind::Record => {
                if self.keeps_type(at) {
                    return Ok(pat.ty);
                }
                self.as_type_of_record(at, first, len)
            }
            // The answer for the pattern below, generalized: OCaml makes it anew.
            PatKind::Alias => {
                let scheme = self.annot.scopes.binders.payload[pat.a as usize];
                let ty = self.w.schemes[scheme as usize].ty;
                Ok(self.instance_of(ty))
            }
            PatKind::Any
            | PatKind::Var
            | PatKind::Constant
            | PatKind::Interval
            | PatKind::Array
            | PatKind::Dict => Ok(pat.ty),
        }
    }

    /// `do_label` (639-656) for each label of the type, in the order declared.
    /// 1 step a label.
    fn as_type_of_record(&mut self, at: u32, first: usize, len: usize) -> Result<Ty, Stop> {
        let loc = self.w.pats.locs[at as usize];
        let whole = self.w.pats.rows[at as usize].ty;
        let (owner, _) = self.owner(self.w.pats.lists[first] & !FIELD_OPTIONAL);
        let count = self.members_of(owner).len;
        let ty = variable(&mut self.annot.c.g);
        let mut field = 0;
        for position in 0..count {
            #[cfg(test)]
            super::steps::tick();
            let member = self.member(owner, position)?;
            let (argument, result) = self.plain_label(member);
            if self.annot.c.unify(ty, result).is_err() {
                return Err(self.pattern_clash(loc));
            }
            let slot = first + 2 * field;
            if field < len && self.label_position(self.w.pats.lists[slot]) == position {
                field += 1;
                if self.refinable(member) {
                    let part = Ty(self.w.values.pop().expect("a part"));
                    if self.annot.c.unify(part, argument).is_err() {
                        let part = self.w.pats.lists[slot + 1];
                        return Err(self.pattern_clash(self.w.pats.locs[part as usize]));
                    }
                    continue;
                }
            }
            // Not matched: the type of the field is that of the record matched.
            let (other, record) = self.plain_label(member);
            if self.annot.c.unify(argument, other).is_err()
                || self.annot.c.unify(whole, record).is_err()
            {
                return Err(self.pattern_clash(loc));
            }
        }
        Ok(ty)
    }

    /// `instance_label false` without its variables: the type of the label and
    /// that of its record. One instance.
    pub fn plain_label(&mut self, member: u32) -> (Ty, Ty) {
        let row = self.decls.members[member as usize];
        let argument = self.decls.types[row.types as usize];
        let mut vars = std::mem::take(&mut self.decls.uses.copies);
        vars.clear();
        let types = self
            .annot
            .c
            .instance_label(false, argument, row.result, &mut vars);
        self.decls.uses.copies = vars;
        types
    }

    /// `reset_pattern` (compiler/ml/typecore.ml:1978, 1994): the next patterns
    /// are one group, in which a variable has one name. O(1).
    pub fn begin_patterns(&mut self) {
        self.w.pats.again = false;
        self.w.pattern_group = match self.w.pattern_group.checked_add(2) {
            Some(group) => group,
            None => {
                self.w.named.fill(0);
                2
            }
        };
    }

    /// `enter_variable` (compiler/ml/typecore.ml:548-562): a binder of the
    /// name with a monomorphic scheme of type `ty`, not in scope yet. In the right
    /// part of an or-pattern it is the binder the left part made; when `node`
    /// was typed before, the one it got then, with the new type.
    /// Amortized O(1), 1 step for a binder made.
    pub(super) fn variable(
        &mut self,
        node: PatIdx,
        name: &StringLoc,
        loc: u32,
        ty: Ty,
        kind: BinderKind,
    ) -> Result<Binder, Stop> {
        let name = self.name(name.txt);
        let at = name.0 as usize;
        if at >= self.w.named.len() {
            self.w
                .named
                .resize(self.annot.scopes.names.len() as usize, 0);
        }
        let bound = self.w.named[at];
        if bound == self.w.pattern_group {
            return Err(self.refuse(ErrorKind::MultiplyBoundVariable, loc, name.0));
        }
        self.w.named[at] = self.w.pattern_group;
        let binder = if bound == self.w.pattern_group | LEFT_PART {
            Binder(self.w.pats.left[at])
        } else {
            let before = self.w.rows.pats.get(node.0 as usize);
            let before = before.map_or(NONE, |row| row.pat);
            let scheme = self.w.schemes.len() as u32;
            self.w.schemes.push(Scheme {
                ty,
                template: UNUSED,
            });
            if before == NONE || kind == BinderKind::Let {
                let key = Key::new(name, Namespace::Value);
                self.annot.scopes.binders.push(key, scheme, loc, kind)
            } else {
                let binder = self.w.pats.rows[before as usize].a;
                self.w.pats.again = true;
                self.annot.scopes.binders.payload[binder as usize] = scheme;
                Binder(binder)
            }
        };
        self.w.variables.push(binder);
        self.w.pats.types.push(ty);
        Ok(binder)
    }

    /// The type of a pattern that was typed with `Ty(NONE)`: written to its
    /// pool row, its own row and its variable's scheme, and to those of the
    /// patterns below an `as`. 1 step a pattern.
    pub fn settle_pattern(&mut self, mut node: PatIdx, mut pat: u32, ty: Ty) {
        loop {
            #[cfg(test)]
            super::steps::tick();
            let row = &mut self.w.pats.rows[pat as usize];
            debug_assert_eq!(row.ty, Ty(NONE), "a pattern is settled once");
            row.ty = ty;
            let row = *row;
            if matches!(row.kind, PatKind::Var | PatKind::Alias) {
                let scheme = self.annot.scopes.binders.payload[row.a as usize];
                self.w.schemes[scheme as usize].ty = ty;
            }
            self.w.rows.pats[node.0 as usize].ty = ty;
            let PatternDesc::Ppat_alias(below, _) = &self.annot.arena.get_pat(node).ppat_desc
            else {
                break;
            };
            (node, pat) = (*below, row.first);
        }
    }

    /// `add_pattern_variables` (compiler/ml/typecore.ml:1961-1975): the
    /// variables from `mark` on enter the current scope and are taken off the
    /// list. 1 step each.
    pub fn bind_variables(&mut self, mark: u32) {
        self.bind_case(mark, self.w.variables.len() as u32);
        self.drop_variables(mark);
    }

    /// The variables of one case, from `first` to `end`, enter the current scope.
    /// 1 step each.
    pub fn bind_case(&mut self, first: u32, end: u32) {
        for at in first..end {
            let binder = self.w.variables[at as usize];
            self.annot.scopes.bind(binder);
        }
        self.set_environment();
    }

    /// The variables from `mark` on are taken off the list. O(1).
    pub fn drop_variables(&mut self, mark: u32) {
        self.w.variables.truncate(mark as usize);
        self.w.pats.types.truncate(mark as usize);
    }

    /// Ask for the unused warning of each variable from `mark` on, but of a
    /// parameter with a ghost location (`check_usage`, compiler/ml/env.ml:1774; the
    /// variables of a `let` have a check of their own, typecore.ml:5023-5051). Its
    /// name is read by `Scopes::finish_entry`, when it is unused. Patterns that are
    /// typed again arm nothing: a variable is known by its place (1774).
    /// O(variables), no step.
    pub fn arm_variables(&mut self, mark: u32) {
        if self.w.pats.again {
            return;
        }
        for at in mark as usize..self.w.variables.len() {
            self.arm_variable(self.w.variables[at]);
        }
    }

    /// [`Walker::arm_variables`] of one pattern of a `let`: the last variable first
    /// (`pat_bound_idents`, compiler/ml/typedtree.ml, puts each before those it has).
    pub fn arm_binding(&mut self, mark: u32) {
        if self.w.pats.again {
            return;
        }
        for at in (mark as usize..self.w.variables.len()).rev() {
            self.arm_variable(self.w.variables[at]);
        }
    }

    /// One variable of [`Walker::arm_variables`]. O(1).
    fn arm_variable(&mut self, binder: Binder) {
        let scopes = &mut *self.annot.scopes;
        let at = binder.0 as usize;
        let written = scopes.binders.kind[at] == BinderKind::Let || {
            let loc = crate::parse_arena::LocIdx(scopes.binders.loc[at]);
            !self.annot.arena.loc_ghost(loc)
        };
        if written {
            scopes.arm(binder);
        }
    }
}

/// `is_var` (compiler/ml/typecore.ml:4803-4808): a variable or `_`, under any
/// number of `as`. 1 step an `as`.
pub fn is_var(arena: &ParseArena, mut node: PatIdx) -> bool {
    loop {
        #[cfg(test)]
        super::steps::tick();
        match &arena.get_pat(node).ppat_desc {
            PatternDesc::Ppat_any | PatternDesc::Ppat_var(_) => return true,
            PatternDesc::Ppat_alias(below, _) => node = *below,
            _ => return false,
        }
    }
}

/// O(1), one node: the type `type_index` of `arguments` at the current level.
pub fn constructor(g: &mut Graph, type_index: u32, arguments: &[Ty]) -> Ty {
    let b = g.lists.len() as u32;
    g.lists.push(Ty(NONE));
    g.lists.extend_from_slice(arguments);
    let level = g.level;
    g.push(Node {
        head: CONSTR | (arguments.len() as u32) << 8,
        level,
        a: type_index,
        b,
    })
}

/// The slots of a constructor's or a tag's frame before its parts.
const CONSTRUCT_PARTS: usize = 2;
/// The slots of a record's frame before its fields.
const RECORD_FIELDS: usize = 3;
/// The slots of a dict's frame before its entries.
const DICT_ENTRIES: usize = 2;
/// The bit of `WalkState::named`: the name is bound in the left part of an
/// or-pattern whose right part is being typed, or whose variables were taken
/// off. `pattern_group` is even.
const LEFT_PART: u32 = 1;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<PatKind>(), 1);
        assert_eq!(std::mem::size_of::<Pat>(), 16);
        assert_eq!(std::mem::size_of::<PatFrame>(), 16);
        assert_eq!(std::mem::size_of::<PatFlow>(), 12);
        assert_eq!(std::mem::size_of::<PatConstant>(), 8);
    }
}
