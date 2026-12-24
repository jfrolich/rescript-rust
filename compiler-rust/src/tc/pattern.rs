//! Patterns: the pool that the exhaustiveness checks and, later, match
//! compilation read, and the walk that fills it (CHECKER_REWRITE.md 10.22,
//! decision 88). R5b-2 owns the file; the skeleton has the leaf patterns.

use super::graph::{NONE, Ty};
use super::name_table::Name;
use super::scope::{Binder, BinderKind, Key, Namespace};
use super::walk::rows::PatRow;
use super::walk::{ErrorKind, Scheme, UNUSED, Walker};
use super::{Declined, Stop};
use crate::parse_arena::PatIdx;
use crate::parser::ast::PatternDesc;
use crate::parser::ast::StringLoc;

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
/// [`Pat::flags`]: the `Some` or `None` that typing put around the pattern of an
/// optional field (`wrap_some`, compiler/ml/typecore.ml:1339).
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

impl Walker<'_> {
    /// `type_pattern` (compiler/ml/typecore.ml:1977) without the binding: the
    /// pool index of `node` typed against `expected`, a row written for each
    /// node. The variables are pushed on `WalkState::variables` as binders of
    /// kind `binds`, in the order met; [`Walker::begin_patterns`] comes first,
    /// [`Walker::bind_variables`] puts them in scope. A name met twice since is
    /// `Stop::Error` (`Multiply_bound_variable`, 549-553).
    ///
    /// With `Ty(NONE)` the type is given later, by [`Walker::settle_pattern`]:
    /// for a pattern that is a variable or `_` only (`is_var`, 4041), whose type
    /// is that of what it is bound to.
    ///
    /// 1 step a node, 1 a binder made.
    pub fn pattern(&mut self, node: PatIdx, expected: Ty, binds: BinderKind) -> Result<u32, Stop> {
        #[cfg(test)]
        super::steps::tick();
        let arena = self.annot.arena;
        let pattern = arena.get_pat(node);
        self.no_warning_scope(&pattern.ppat_attributes)?;
        let (kind, a) = match &pattern.ppat_desc {
            PatternDesc::Ppat_any => (PatKind::Any, NONE),
            PatternDesc::Ppat_var(name) => {
                let binder = self.variable(name, pattern.ppat_loc.0, expected, binds)?;
                (PatKind::Var, binder.0)
            }
            PatternDesc::Ppat_alias(..)
            | PatternDesc::Ppat_constant(_)
            | PatternDesc::Ppat_interval(_)
            | PatternDesc::Ppat_or(..) => return Err(Stop::Declined(Declined::Match)),
            PatternDesc::Ppat_tuple(_) | PatternDesc::Ppat_array(_) => {
                return Err(Stop::Declined(Declined::Collection));
            }
            PatternDesc::Ppat_dict(_) => return Err(Stop::Declined(Declined::Dict)),
            PatternDesc::Ppat_construct(..) | PatternDesc::Ppat_variant_spread(_) => {
                return Err(Stop::Declined(Declined::Constructor));
            }
            PatternDesc::Ppat_record(_) => return Err(Stop::Declined(Declined::RecordExpression)),
            PatternDesc::Ppat_variant(_) | PatternDesc::Ppat_type(_) => {
                return Err(Stop::Declined(Declined::VariantExpression));
            }
            PatternDesc::Ppat_constraint(_) => return Err(Stop::Declined(Declined::Expression)),
            PatternDesc::Ppat_unpack(_) => return Err(Stop::Declined(Declined::Pack)),
            PatternDesc::Ppat_exception(_) => return Err(Stop::Declined(Declined::Try)),
            PatternDesc::Ppat_extension(_) => return Err(Stop::Declined(Declined::ExtensionItem)),
        };
        let pat = self.w.pats.push(
            Pat {
                kind,
                flags: 0,
                len: 0,
                a,
                first: NONE,
                ty: expected,
            },
            pattern.ppat_loc.0,
        );
        self.w.rows.set_pat(
            node,
            PatRow {
                ty: expected,
                pat,
                resolved: NONE,
            },
        );
        Ok(pat)
    }

    /// `reset_pattern` (compiler/ml/typecore.ml:1978, 1994): the next patterns
    /// are one group, in which a variable has one name. O(1).
    pub fn begin_patterns(&mut self) {
        self.w.pattern_group = match self.w.pattern_group.checked_add(1) {
            Some(group) => group,
            None => {
                self.w.named.fill(0);
                1
            }
        };
    }

    /// `enter_variable` (compiler/ml/typecore.ml:548-562): a binder of the
    /// name with a monomorphic scheme of type `ty`, not in scope yet.
    /// Amortized O(1), 1 step for the binder.
    fn variable(
        &mut self,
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
        if self.w.named[at] == self.w.pattern_group {
            return Err(self.refuse(ErrorKind::MultiplyBoundVariable, loc, name.0));
        }
        self.w.named[at] = self.w.pattern_group;
        let scheme = self.w.schemes.len() as u32;
        self.w.schemes.push(Scheme {
            ty,
            template: UNUSED,
        });
        let key = Key::new(name, Namespace::Value);
        let binder = self.annot.scopes.binders.push(key, scheme, loc, kind);
        self.w.variables.push(binder);
        Ok(binder)
    }

    /// The type of a pattern that was typed with `Ty(NONE)`: written to its
    /// pool row, its own row and its variable's scheme. O(1).
    pub fn settle_pattern(&mut self, node: PatIdx, pat: u32, ty: Ty) {
        let row = &mut self.w.pats.rows[pat as usize];
        debug_assert_eq!(row.ty, Ty(NONE), "a pattern is settled once");
        row.ty = ty;
        if row.kind == PatKind::Var {
            let scheme = self.annot.scopes.binders.payload[row.a as usize];
            self.w.schemes[scheme as usize].ty = ty;
        }
        self.w.rows.pats[node.0 as usize].ty = ty;
    }

    /// `add_pattern_variables` (compiler/ml/typecore.ml:1961-1975): the
    /// variables from `mark` on enter the current scope and are taken off the
    /// list. 1 step each.
    pub fn bind_variables(&mut self, mark: u32) {
        for at in mark as usize..self.w.variables.len() {
            let binder = self.w.variables[at];
            self.annot.scopes.bind(binder);
        }
        self.w.variables.truncate(mark as usize);
        self.set_environment();
    }

    /// Ask for the unused warning of each variable from `mark` on, but of one
    /// whose name starts with `_` or `#`, and of a parameter with a ghost
    /// location (`check_usage`, compiler/ml/env.ml:1562-1576; the variables of a
    /// `let` have a check of their own, typecore.ml:5023-5051). O(variables), no
    /// step.
    pub fn arm_variables(&mut self, mark: u32) {
        for &binder in &self.w.variables[mark as usize..] {
            let scopes = &mut *self.annot.scopes;
            let at = binder.0 as usize;
            let name: Name = Key(scopes.binders.key[at]).name();
            let named = !matches!(
                scopes.names.text(name).as_bytes().first(),
                None | Some(b'_' | b'#')
            );
            let written = scopes.binders.kind[at] == BinderKind::Let || {
                let loc = crate::parse_arena::LocIdx(scopes.binders.loc[at]);
                !self.annot.arena.loc_ghost(loc)
            };
            if named && written {
                scopes.arm(binder);
            }
        }
    }

    /// `partial_pred` (compiler/ml/typecore.ml:1925-1941): the pool index of
    /// pattern `pat` typed again against `expected`, or `None` when no value of
    /// the type matches it. The unifications are undone: the rows it pushes, which
    /// the caller cuts off when it has read them, have types that no longer mean
    /// anything. `explode` is how deep `_` is split into the constructors of
    /// its type. (R5b-2; declines until then)
    pub fn possible(
        &mut self,
        _pat: u32,
        _expected: Ty,
        _explode: u32,
        _mode: PossibleMode,
    ) -> Result<Option<u32>, Stop> {
        Err(Stop::Declined(Declined::Exhaustiveness))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<PatKind>(), 1);
        assert_eq!(std::mem::size_of::<Pat>(), 16);
        assert_eq!(std::mem::size_of::<PatConstant>(), 8);
    }
}
