//! R5a skeleton: type annotations to nodes (`transl_type`,
//! compiler/ml/typetexp.ml:281-588), the type variables of an item and the
//! row of an annotation node. Bodies are built by slices R5a-1 and R5a-2
//! (CHECKER_REWRITE.md, "R5a as designed"); every signature, size and
//! stated cost here is fixed.
//!
//! An annotation node is a `CoreTypeIdx` of the unit's parse arena. Its
//! translation is one loop over two stacks ([`Frame`] and results), with
//! no recursion: a node is entered once and left once, children in source
//! order, and its [`CoreTypeRow`] is written when it is left.

use super::super::Stop;
use super::super::graph::{NONE, Ty};
use super::super::name_table::{Name, NameTable};
use super::super::scope::Scopes;
use super::super::unify::Checker;
use crate::intern::StrIdx;
use crate::parse_arena::{CoreTypeIdx, ParseArena};

/// What the walk leaves for one annotation node, indexed by its
/// `CoreTypeIdx` (CHECKER_REWRITE 3.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct CoreTypeRow {
    /// The node the annotation was translated to (`ctyp_type`). For the
    /// one `_` that stands for every argument of a constructor
    /// (compiler/ml/typetexp.ml:360-365) it is the last of them.
    pub ty: Ty,
    /// For a constructor: the `Resolved` of its path (`Ttyp_constr`'s
    /// path). [`NONE`] for every other node.
    pub resolved: u32,
}

/// The row of a node that was not translated.
pub const NO_ROW: CoreTypeRow = CoreTypeRow {
    ty: Ty(NONE),
    resolved: NONE,
};

/// `policy` of `transl_type` (compiler/ml/typetexp.ml:279).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Policy {
    /// `_` is an error.
    Fixed,
    /// `_` and an unknown variable are new variables.
    Extensible,
    /// Inside a polymorphic type: new variables are candidates for
    /// universal variables. (R5a-2)
    Univars,
}

/// A type variable an item has named (`used_variables`,
/// compiler/ml/typetexp.ml:211: name to type and the location of its
/// first use).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct UsedVar {
    pub name: Name,
    pub ty: Ty,
    /// The `ptyp_loc` of the first use.
    pub loc: u32,
}

/// The type-variable scope of an item (compiler/ml/typetexp.ml:209-221).
#[derive(Default)]
pub struct TypeVars {
    /// By [`Name`]: the row of `used` that holds the name, or [`NONE`].
    /// A name beyond the end has no row. Rows are taken back by
    /// [`TypeVars::forget_used`], so the table is never cleared whole.
    pub heads: Vec<u32>,
    /// `used_variables`, in the order of first use.
    pub used: Vec<UsedVar>,
    /// `type_variables` (the declared parameters and the globalized
    /// variables of the item), by [`Name`] as `heads`. (R5a-2)
    pub declared_heads: Vec<u32>,
    /// `type_variables`, in the order declared. (R5a-2)
    pub declared: Vec<UsedVar>,
    /// `univars`, innermost last. (R5a-2)
    pub univars: Vec<UsedVar>,
}

impl TypeVars {
    /// `used_variables () := Tbl.empty` (compiler/ml/typetexp.ml:738,
    /// 746): forget every used variable. O(variables the item used), 1
    /// step each: one head taken back per row of `used`, then `used`
    /// cleared. `heads` is as long as the worker's name table and is
    /// NOT cleared or filled whole: that would cost the table's length
    /// per item and no step test would see it (a fill counts no step).
    /// No allocation. (R5a-1)
    pub fn forget_used(&mut self) {
        for used in &self.used {
            #[cfg(test)]
            super::super::steps::tick();
            self.heads[used.name.0 as usize] = NONE;
        }
        self.used.clear();
    }

    /// `Tbl.find name !(used_variables ())` (compiler/ml/typetexp.ml:310):
    /// the node of a used variable, or `Ty(NONE)`. O(1): one bounds test
    /// and two loads (the head, then the row). (R5a-1)
    #[inline]
    pub fn used(&self, name: Name) -> Ty {
        match self.heads.get(name.0 as usize) {
            Some(&row) if row != NONE => self.used[row as usize].ty,
            _ => Ty(NONE),
        }
    }

    /// `used_variables () := Tbl.add name (v, loc)`
    /// (compiler/ml/typetexp.ml:316-317). Amortized O(1): one row and one
    /// head; `heads` grows to the name when it is beyond the end. The
    /// name must have no row. (R5a-1)
    pub fn add_used(&mut self, name: Name, ty: Ty, loc: u32) {
        let at = name.0 as usize;
        if at >= self.heads.len() {
            self.heads.resize(at + 1, NONE);
        }
        debug_assert_eq!(self.heads[at], NONE, "a used variable is added once");
        self.heads[at] = self.used.len() as u32;
        self.used.push(UsedVar { name, ty, loc });
    }

    /// `reset_type_variables` (compiler/ml/typetexp.ml:213-216) and the
    /// used variables with it. O(variables of the item). (R5a-2)
    pub fn reset(&mut self) {
        todo!("R5a-2")
    }
}

/// The join of the parse arena's strings and the worker's names: one
/// [`Name`] per `StrIdx`, filled at first use (CHECKER_REWRITE 10.2,
/// decision 9).
#[derive(Default)]
pub struct StrNames {
    /// By `StrIdx`: the `Name`, or [`NONE`] while the string was not asked
    /// for.
    pub by_str: Vec<u32>,
}

impl StrNames {
    /// The [`Name`] of a string of the unit's arena. One load when the
    /// string was asked for before; else one `NameTable::intern` (one
    /// hash of the text: no index joins a unit's arena and a worker's
    /// table) and one store. The table grows to the string's index.
    /// (R5a-1)
    pub fn name(&mut self, arena: &ParseArena, names: &mut NameTable, text: StrIdx) -> Name {
        let at = text.raw() as usize;
        if let Some(&name) = self.by_str.get(at)
            && name != NONE
        {
            return Name(name);
        }
        let name = names.intern(arena.get_string(text));
        if at >= self.by_str.len() {
            self.by_str.resize(at + 1, NONE);
        }
        self.by_str[at] = name.0;
        name
    }

    /// O(1): forget the unit's strings, keeping the capacity. (R5a-1)
    pub fn reset(&mut self) {
        self.by_str.clear();
    }
}

/// An annotation node whose children are being translated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Frame {
    /// The node (`CoreTypeIdx`).
    pub node: u32,
    /// The child to translate next, counted in source order (for an
    /// arrow: the parameters, then the result).
    pub next: u32,
    /// Where the results of its children start in [`AnnotState::values`].
    pub base: u32,
}

/// What the translation of annotations keeps for a worker; the pools are
/// emptied between units and keep their capacity.
#[derive(Default)]
pub struct AnnotState {
    pub vars: TypeVars,
    pub strs: StrNames,
    /// By `CoreTypeIdx`. Grown to the node when it is beyond the end.
    pub rows: Vec<CoreTypeRow>,
    /// The explicit stack of [`Annot::transl_type`]. Empty between calls.
    pub frames: Vec<Frame>,
    /// The results of the children translated so far. Empty between calls.
    pub values: Vec<Ty>,
    /// The type index of `option` (`Predef.path_option`), written by
    /// `decl::Decls::predefine`.
    pub option: u32,
    /// By type index: where the declared parameters of the type start in
    /// `params`, or [`NONE`]; a type beyond the end has none. Written
    /// only for a type whose row has no `expand::PLAIN_PARAMS`: by
    /// `decl::Decls::install` for a declaration of the unit (first
    /// reachable in R5a-8: before it a constraint declines) and by R5a-2
    /// for a type of another unit. Read by [`Annot::unify_params`]: one
    /// load. Here and not in `decl::Decls`, whose functions hold it
    /// mutably while they call the annotation walk.
    pub params_of: Vec<u32>,
    /// The generic parameter nodes `params_of` names.
    pub params: Vec<Ty>,
}

/// The translation of annotations, borrowed for an item: 40 bytes of
/// references, passed by `&mut self`.
pub struct Annot<'a> {
    pub c: &'a mut Checker,
    pub scopes: &'a mut Scopes,
    pub arena: &'a ParseArena,
    pub st: &'a mut AnnotState,
}

impl Annot<'_> {
    /// `transl_type env policy styp` (compiler/ml/typetexp.ml:281-588):
    /// the node of annotation `root`, every node made at the current
    /// level, the row of every annotation node written.
    ///
    /// The arms R5a-1 builds, each as OCaml has it:
    ///
    /// - `_` (296-303): a new variable without a name; `Stop::Error`
    ///   under [`Policy::Fixed`].
    /// - a variable (304-320): `Stop::Error` when the name starts with
    ///   `_`; the node of [`TypeVars::used`] when the item used the name
    ///   (a node that is generic is copied with `Checker::copy`,
    ///   `instance env`); else a new variable, added with
    ///   [`TypeVars::add_used`] under its name at the node's location.
    ///   The new variable holds the name only when the name's first
    ///   character is `_` or an ASCII letter (`validate_name`, 224-231;
    ///   a source program can write another: `'\"1a"`); else it has no
    ///   name and is still found by the name at its next use.
    /// - an arrow (321-352): the parameters in order, then the result;
    ///   an optional parameter's type is a constructor node of
    ///   [`AnnotState::option`] around it; one `Param` a parameter, its
    ///   label `name << 1 | optional` with the [`Name`] of the label, or
    ///   [`NONE`]; one arrow node of all the parameters the parser
    ///   grouped (`ParseArena::nary_arrow_args_slice`). A fixed argument
    ///   is `Stop::Error` when the walk reaches it (`Location.raise_errorf`,
    ///   335: not one of the 53 constructors). The `option` node of an
    ///   optional parameter may be made when the arrow is left
    ///   (CHECKER_REWRITE 10.2, decision 12).
    /// - a tuple (353-357): the components in order, one node.
    /// - a constructor (358-390): the type is found first
    ///   ([`Annot::find_type`]); one `_` for a type of two or more
    ///   parameters stands for each of them and is translated once per
    ///   parameter (360-365); another count than the type's arity is
    ///   `Stop::Error` (366-371), before any argument is translated;
    ///   a type whose row has no `expand::PLAIN_PARAMS` stops here with
    ///   `Declined::NotBuilt` (its road is [`Annot::unify_params`],
    ///   R5a-2), before any argument is translated; then the arguments
    ///   in order; then, per argument, `Checker::lower` to the current
    ///   level (CHECKER_REWRITE 10.2, decision 5; a clash is
    ///   `Stop::Error`); then one constructor node with an empty memo
    ///   slot.
    ///
    /// Everything else stops with the `Declined` variant of
    /// CHECKER_REWRITE 10.5 when the node is ENTERED, before its children:
    /// [`Policy::Univars`] and a polymorphic type (`PolyType`), an alias
    /// (`AliasType`), a path of more than one component (`TypePath`), an
    /// object, a polymorphic variant, a package, an extension, a node or
    /// a parameter with an attribute (`TypeAttribute`), and a constructor
    /// whose type's row has no `expand::PLAIN_PARAMS` (`NotBuilt`: R5a-2).
    /// The test is one bit of the `TypeInfo` row the arm has loaded for
    /// the arity, whatever the number of parameters.
    ///
    /// On `Err` the two stacks are emptied; nodes and rows made so far
    /// stay (the unit is dropped).
    ///
    /// Cost: 1 step an annotation node entered (a repeated `_` counts
    /// each time), plus per arrow parameter one `Param` and one read of
    /// the arena's table of grouped arrows per step of the arrow's frame,
    /// and per constructor one [`Annot::find_type`] (3 steps) and one
    /// level test an argument (1 step in `Checker::lower`): 4 steps a
    /// constructor without arguments, 5 a constructor of one argument
    /// nested in another. No recursion: an annotation 10,000 deep uses the two
    /// stacks. No allocation beyond the growth of the pools. (R5a-1)
    pub fn transl_type(&mut self, root: CoreTypeIdx, policy: Policy) -> Result<Ty, Stop> {
        todo!("R5a-1")
    }

    /// `find_type env lid.loc lid.txt` (compiler/ml/typetexp.ml:98-107)
    /// for a name of one component: `Scopes::find` in the type
    /// namespace, then `Scopes::use_found` at `loc` (the open's usage,
    /// the deprecation and shadowing warnings as rows of
    /// `Scopes::warnings`), then `Scopes::mark` of the binder with
    /// `USED` (`Env.lookup_type` marks the type used). Answers the
    /// `Resolved` and the type index (the binder's payload). No binding
    /// is `Stop::Error` (`Unbound_type_constructor`); a resolution that
    /// is not a type binder of this unit is `Declined::TypePath`
    /// (R5a-2). O(1) plus the open layers: 3 steps, one in each of the
    /// three calls. (R5a-1)
    pub fn find_type(&mut self, name: Name, loc: u32) -> Result<(u32, u32), Stop> {
        todo!("R5a-1")
    }

    /// The parameters of a constructor against its arguments, for a type
    /// whose row has no `expand::PLAIN_PARAMS` (a parameter that is not
    /// a variable, or two parameters that are one variable):
    /// `instance_list decl.type_params` (ONE copy of all the parameters,
    /// compiler/ml/ctype.ml:891-894, so parameters that are one node are
    /// one instance), then `unify_param` an argument, in order
    /// (compiler/ml/typetexp.ml:373-385: `unify_var` when the type has
    /// no manifest or a generic one, else `unify`), then
    /// `enforce_constraints` on the node (387-389; ctype.ml:1333-1342).
    /// The declared parameters are the `arity` nodes of
    /// [`AnnotState::params`] from `AnnotState::params_of[type_index]`
    /// on, generic. `args` is where the translated arguments start in
    /// [`AnnotState::values`], `node` the constructor node. A clash is
    /// `Stop::Error` (`Type_mismatch`, at the ARGUMENT's location for
    /// `unify_param`). O(parameters) plus the copy and the unifications.
    /// (R5a-2)
    pub fn unify_params(&mut self, type_index: u32, args: u32, node: Ty) -> Result<(), Stop> {
        todo!("R5a-2")
    }

    /// `globalize_used_variables env fixed` (compiler/ml/typetexp.ml:
    /// 705-734), both halves: the used variables in the increasing
    /// order of their names' bytes (`Tbl.iter`; CHECKER_REWRITE 10.2,
    /// decision 8); a variable whose unification with its new global
    /// variable fails is skipped without an error (712-717).
    /// O(v log v) for the v variables the item used. (R5a-2)
    pub fn globalize(&mut self, fixed: bool) -> Result<(), Stop> {
        todo!("R5a-2")
    }

    /// `transl_simple_type env fixed styp` (compiler/ml/typetexp.ml:
    /// 736-742), `make_fixed_univars` (741) included. O(1) plus
    /// [`Annot::transl_type`] and [`Annot::globalize`]. (R5a-2)
    pub fn transl_simple_type(&mut self, root: CoreTypeIdx, fixed: bool) -> Result<Ty, Stop> {
        todo!("R5a-2")
    }

    /// `transl_type_scheme env styp` (compiler/ml/typetexp.ml:751-756):
    /// the variables reset, the annotation translated one level up and
    /// generalized. O(1) plus [`Annot::transl_simple_type`] and
    /// `Checker::generalize`. (R5a-2)
    pub fn transl_type_scheme(&mut self, root: CoreTypeIdx) -> Result<Ty, Stop> {
        todo!("R5a-2")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<CoreTypeRow>(), 8);
        assert_eq!(std::mem::size_of::<UsedVar>(), 12);
        assert_eq!(std::mem::size_of::<Frame>(), 12);
        assert_eq!(std::mem::size_of::<Policy>(), 1);
        // Passed by `&mut self`; the value a call passes down is the node
        // and the policy, 5 bytes.
        assert!(std::mem::size_of::<(CoreTypeIdx, Policy)>() <= 16);
    }
}
