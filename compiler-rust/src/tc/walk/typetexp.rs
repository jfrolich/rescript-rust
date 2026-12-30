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

use super::super::Declined;
use super::super::decl_constraints::same_head;
use super::super::expand::PLAIN_PARAMS;
use super::super::foreign::{self, DeclaredParams, ForeignTypes, Named, Pattern};
use super::super::graph::{ARROW, CONSTR, GENERIC, NONE, Node, Param, TUPLE, Ty, VAR};
use super::super::name_table::{Name, NameTable};
use super::super::names::{PathError, PathErrorKind};
use super::super::scope::{BinderKind, Found, Key, Namespace, ResolvedKind, Scopes, UnitSource};
use super::super::segment::{EXTENDED, ExtraDescriptor};
use super::super::unify::{Checker, Clash};
use super::attributes::Messages;
use super::rowtype::RowState;
use super::{Error, ErrorKind};
use crate::intern::StrIdx;
use crate::parse_arena::{CoreTypeIdx, ParseArena};
use crate::parser::ast::{ArgLabel, ClosedFlag, CoreTypeDesc, TypeArg};
use crate::parser::longident::Longident;

/// What the walk leaves for one annotation node, indexed by its
/// `CoreTypeIdx` (CHECKER_REWRITE 3.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct CoreTypeRow {
    /// The node the annotation was translated to (`ctyp_type`). For the
    /// one `_` that stands for every argument of a constructor
    /// (compiler/ml/typetexp.ml:360-365) it is the last of them.
    pub ty: Ty,
    /// For a constructor: the type its path names, as [`Annot::find_type`]
    /// found it, whose path is that of `Ttyp_constr`. `ty` cannot say it: a
    /// unification may have made it a link to a node of another type.
    /// [`NONE`] for every other node.
    pub type_index: u32,
}

/// The row of a node that was not translated.
pub const NO_ROW: CoreTypeRow = CoreTypeRow {
    ty: Ty(NONE),
    type_index: NONE,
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
    /// The declared variables around the local modules being walked
    /// ([`TypeVars::narrow`]), the outermost first. (R5b-5)
    pub aside: Vec<UsedVar>,
    /// `univars`, innermost last. A row's `loc` is not a location: it
    /// is the entry of `univar_heads` the row replaced, put back when
    /// its binder is left. (R5a-2)
    pub univars: Vec<UsedVar>,
    /// By [`Name`]: the row of `univars` a variable of that name finds
    /// (`List.assoc name !univars`, compiler/ml/typetexp.ml:308: the
    /// innermost binder, and in one binder the first of two variables
    /// of one name), or [`NONE`]; a name beyond the end has none. Every
    /// entry is [`NONE`] while `univars` is empty. (R5a-2)
    pub univar_heads: Vec<u32>,
    /// `global_level` (compiler/ml/ctype.ml:120, 157): the level of the
    /// variables [`Annot::globalize`] makes. Written by
    /// [`TypeVars::reset`]; 1 before the first item (ctype.ml:120), which
    /// is what a reset at level 0 gives. (R5a-2)
    pub global_level: u32,
}

impl Default for TypeVars {
    /// O(1), allocates nothing: no variable, at the level a unit starts
    /// with, the state [`AnnotState::reset`] puts back.
    fn default() -> Self {
        TypeVars {
            heads: Vec::new(),
            used: Vec::new(),
            declared_heads: Vec::new(),
            declared: Vec::new(),
            aside: Vec::new(),
            univars: Vec::new(),
            univar_heads: Vec::new(),
            global_level: 1,
        }
    }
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
    /// used variables with it: the head of every declared
    /// variable is taken back row by row (1 step each;
    /// `declared_heads` is never cleared or filled whole), then
    /// [`TypeVars::forget_used`]. No universal variable is left by any way
    /// out of `Annot::transl_type`, here and in OCaml, which does not touch
    /// them here either; `global_level` becomes `level + 1`
    /// (`reset_global_level`, compiler/ml/ctype.ml:157), `level` being
    /// the graph's current level. O(variables of the item). No
    /// allocation. (R5a-2)
    pub fn reset(&mut self, level: u32) {
        self.forget_declared(false);
        self.forget_used();
        self.global_level = level + 1;
    }

    /// `narrow` (compiler/ml/typetexp.ml:218): the declared variables are put aside,
    /// for the items of a local module. The answer and `global_level` are for
    /// [`TypeVars::widen`]. 1 step a variable. (R5b-5)
    pub fn narrow(&mut self) -> u32 {
        let mark = self.aside.len() as u32;
        self.forget_declared(true);
        mark
    }

    /// `widen`: the declared variables are what they were at the [`TypeVars::narrow`]
    /// that answered `mark`. 1 step a variable of the last item inside and one put
    /// back. (R5b-5)
    pub fn widen(&mut self, global_level: u32, mark: u32) {
        self.forget_declared(false);
        for declared in self.aside.drain(mark as usize..) {
            #[cfg(test)]
            super::super::steps::tick();
            self.declared_heads[declared.name.0 as usize] = self.declared.len() as u32;
            self.declared.push(declared);
        }
        self.global_level = global_level;
    }

    /// `type_variables () := Tbl.empty`; the rows go to `aside` when they come back.
    fn forget_declared(&mut self, aside: bool) {
        for declared in self.declared.drain(..) {
            #[cfg(test)]
            super::super::steps::tick();
            self.declared_heads[declared.name.0 as usize] = NONE;
            if aside {
                self.aside.push(declared);
            }
        }
    }

    /// `univars () := []` (compiler/ml/typetexp.ml:737, 745): forget the
    /// universal variables of every open binder. O(rows of `univars`), 1
    /// step each: the head of each row's name taken back, then `univars`
    /// cleared. Every head is [`NONE`] afterwards: a head that is not
    /// names a row. No allocation.
    fn drop_univars(&mut self) {
        for univar in &self.univars {
            #[cfg(test)]
            super::super::steps::tick();
            self.univar_heads[univar.name.0 as usize] = NONE;
        }
        self.univars.clear();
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
    /// table) and one store. The table grows once a unit, to the arena's
    /// strings: an identifier has a string of its own at each place it stands.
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
            let len = arena.string_count().max(at + 1);
            self.by_str.resize(len, NONE);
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
    /// The type index of a constructor, as `find_type` found it; [`NONE`]
    /// for any other node.
    pub type_index: u32,
}

/// Why an annotation has no type: 12 bytes. The error is in it, so that none can be
/// answered without its kind and its place; what a caller makes of it is written there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// It needs what is not built.
    Declined(Declined),
    Error(Error),
}

#[cfg(test)]
impl Refusal {
    /// What it is without its error.
    pub fn stop(self) -> super::super::Stop {
        match self {
            Refusal::Declined(declined) => super::super::Stop::Declined(declined),
            Refusal::Error(_) => super::super::Stop::Error,
        }
    }
}

impl From<Declined> for Refusal {
    fn from(declined: Declined) -> Refusal {
        Refusal::Declined(declined)
    }
}

/// The error `kind` at `loc`. O(1).
#[cold]
pub(super) fn refused(kind: ErrorKind, loc: u32) -> Refusal {
    Refusal::Error(Error { kind, loc, a: NONE })
}

/// The arguments of a constructor do not fit its parameters: which one, or [`NONE`] when
/// it is the type with all of them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Misfit(u32);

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
    /// The variants and objects that are open, and their tags and fields.
    /// (R6b)
    pub rows_open: RowState,
    /// The type index of `option` (`Predef.path_option`), written by
    /// `decl::Decls::predefine`.
    pub option: u32,
    /// The [`Name`] of `_`, which a parameter written `_` is named by
    /// (compiler/ml/typetexp.ml:237), written with `option`: names are the
    /// worker's. (R5a-3)
    pub underscore: u32,
    /// The [`Name`] of `option`, which the type of an optional field is found
    /// by ([`Annot::transl_optional`]). (R5b-2)
    pub option_name: u32,
    /// The [`Name`] of `Primitive_promise`, which `async` and `await` look up.
    /// (R5b-6)
    pub promise_unit: u32,
    /// The declared parameters that are no distinct variables. Here and not
    /// in `decl::Decls`, whose functions hold it mutably while they call the
    /// annotation walk.
    pub declared: DeclaredParams,
    /// The types of other units the unit names. (R5a-2b)
    pub foreign: ForeignTypes,
    /// The components of the path being looked up, and the modules it goes
    /// through: scratch of [`Annot::find_type`]. (R5a-2b)
    pub path: Vec<Name>,
    pub modules: Vec<Found>,
    /// The recursive group being translated named a type whose parameters are
    /// no distinct variables (`Declined::ConstrainedRecursion`). Cleared by
    /// `Decls::enter`. (R5a-8)
    pub tied: bool,
    /// The variables of the annotations of the patterns being typed, whose
    /// second half waits ([`Annot::force`]). (R5b-1)
    delayed: Vec<UsedVar>,
    /// Those of the coercions whose source is being typed ([`Annot::set_aside`]) and of
    /// the annotations whose pattern is ([`Annot::hold`]).
    set_aside: Vec<UsedVar>,
}

impl AnnotState {
    /// Forget the unit: the rows of its annotations, the two stacks, the
    /// declared parameters of its types (no predefined type has a row: all
    /// have `PLAIN_PARAMS`), its strings and the variables of its last item.
    /// `option`, `option_name`, `promise_unit` and `underscore` are the worker's. The pattern names every
    /// field. O(1) a pool plus [`TypeVars::reset`] and
    /// [`ForeignTypes::reset`]. (R5a-3)
    pub fn reset(&mut self) {
        let AnnotState {
            vars,
            strs,
            rows,
            frames,
            values,
            rows_open,
            option: _,
            underscore: _,
            option_name: _,
            promise_unit: _,
            declared,
            foreign,
            path,
            modules,
            tied,
            delayed,
            set_aside,
        } = self;
        vars.reset(0);
        vars.aside.clear();
        strs.reset();
        rows.clear();
        frames.clear();
        values.clear();
        rows_open.clear();
        declared.clear();
        foreign.reset();
        path.clear();
        modules.clear();
        *tied = false;
        delayed.clear();
        set_aside.clear();
    }
}

/// The translation of annotations, borrowed for an item: 48 bytes of
/// references, passed by `&mut self`.
pub struct Annot<'a> {
    pub c: &'a mut Checker,
    pub scopes: &'a mut Scopes,
    pub arena: &'a ParseArena,
    pub st: &'a mut AnnotState,
    /// Where a unit this worker has not read comes from. (R5a-2b)
    pub units: &'a mut dyn UnitSource,
}

impl Annot<'_> {
    /// `transl_type env policy styp` (compiler/ml/typetexp.ml:281-588):
    /// the node of annotation `root`, every node made at the current
    /// level, the row of every annotation node written.
    ///
    /// The arms, each as OCaml has it:
    ///
    /// - `_` (296-303): a new variable without a name; `Refusal::Error`
    ///   under [`Policy::Fixed`].
    /// - a variable (304-320): `Refusal::Error` when the name starts with
    ///   `_`; the node of [`Annot::univar`] when a binder that is open
    ///   has the name, else of [`TypeVars::used`] when the item used the
    ///   name (either one, when it is generic, copied with
    ///   `Checker::copy`, `instance env`); else a new variable, added with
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
    ///   is `Refusal::Error` when the walk reaches it (`Location.raise_errorf`,
    ///   335: not one of the 53 constructors). The `option` node of an
    ///   optional parameter may be made when the arrow is left
    ///   (CHECKER_REWRITE 10.2, decision 12).
    /// - a tuple (353-357): the components in order, one node.
    /// - a constructor (358-390): the type is found first
    ///   ([`Annot::find_type`]); one `_` for a type of two or more
    ///   parameters stands for each of them and is translated once per
    ///   parameter (360-365); another count than the type's arity is
    ///   `Refusal::Error` (366-371), before any argument is translated;
    ///   then the arguments in order. For a type whose row has
    ///   `expand::PLAIN_PARAMS` (one bit of the `TypeInfo` row, loaded
    ///   again when the node is left), per argument `Checker::lower` to
    ///   the current level (CHECKER_REWRITE 10.2, decision 5; a clash is
    ///   `Refusal::Error`), then one constructor node with an empty memo
    ///   slot; for any other type the node, then
    ///   [`Annot::unify_params`] (372-389; 10.12, decision 19).
    /// - an alias (394-428; 10.12, decision 14): when the node is
    ///   entered, the alias's variable is the universal variable of its
    ///   name (no instance, 398), or the instance of the used variable
    ///   (400), or a new variable without a name entered with
    ///   [`TypeVars::add_used`] at the ALIAS node's location (409-411),
    ///   before the aliased type; then the aliased type, the frame's one
    ///   child; when the frame is left, `Checker::unify_var` of the
    ///   variable with the aliased type's node (a clash, a self-alias
    ///   the occurrence test refuses included, is `Refusal::Error`,
    ///   `Alias_type_mismatch`). A used name answers the aliased type's
    ///   node; a new alias answers its variable and gives the
    ///   representative, when it is a variable without a name, the
    ///   alias's name as written (417-426, no `validate_name`).
    /// - a polymorphic type (545-571; 10.12, decision 18): when the node
    ///   is entered, `Graph::begin_def` and a variable a name of the
    ///   binder (named when `validate_name` keeps it), each a row of
    ///   [`TypeVars::univars`] found through [`TypeVars::univar_heads`];
    ///   then the body, the frame's one child; when the frame is left
    ///   the heads put back, `Graph::end_def`, `Checker::generalize` of
    ///   the body, one marking walk of the body for the `deep_occur` of
    ///   every variable of the binder, each variable that occurs made a
    ///   universal variable (one that is not a generic variable is
    ///   `Refusal::Error`, `Cannot_quantify`), one generic `Poly` node of
    ///   the body and the bound variables, lowered to the current level.
    ///
    /// Everything else stops with the `Declined` variant of
    /// CHECKER_REWRITE 10.5 when the node is ENTERED, before its children:
    /// [`Policy::Univars`] (`PolyType`; 10.12, decision 20), a path
    /// [`Annot::find_type`] cannot follow or whose type it cannot enter, a
    /// package and an extension. A polymorphic variant and an object are in
    /// `walk/rowtype.rs`.
    ///
    /// On `Err` the two stacks are emptied, the graph's level is put back
    /// to what it was at entry (a binder raised it) and the universal
    /// variables of the binders still open are dropped with their heads
    /// (10.12, decision 21); nodes and rows made so far stay (the unit is
    /// dropped).
    ///
    /// Cost: 1 step an annotation node entered (a repeated `_` counts
    /// each time), plus per arrow parameter one `Param` and one read of
    /// the arena's table of grouped arrows per step of the arrow's frame,
    /// and per constructor one [`Annot::find_type`] (3 steps) and one
    /// level test an argument (1 step in `Checker::lower`): 4 steps a
    /// constructor without arguments, 5 a constructor of one argument
    /// nested in another. An alias: 1 step entered, one
    /// `NameTable::intern` and one `Checker::unify_var` (a new variable
    /// against a node without a child walks nothing); a use of an
    /// alias's name: 1 step and one link followed. A variable or an alias
    /// inside or outside a binder pays the test `univars.is_empty()`. A
    /// binder of u variables over a body of n nodes: 1 step a variable
    /// entered, n for `generalize`, n for the marking walk, 1 a variable
    /// to bind, n for the last lowering. A constructor of a type without
    /// `PLAIN_PARAMS`: [`Annot::unify_params`]. No recursion: an
    /// annotation 10,000 deep uses the two stacks. No allocation beyond
    /// the growth of the pools. (R5a-1, R5a-2)
    pub fn transl_type(&mut self, root: CoreTypeIdx, policy: Policy) -> Result<Ty, Refusal> {
        let level = self.c.g.level;
        let result = self.walk(root, policy);
        if result.is_err() {
            self.st.frames.clear();
            self.st.values.clear();
            self.st.rows_open.clear();
            // CHECKER_REWRITE 10.12, decision 21: the level a binder
            // raised, and the binders still open.
            self.c.g.level = level;
            self.st.vars.drop_univars();
        }
        result
    }

    /// `find_type env lid.loc lid.txt` (compiler/ml/typetexp.ml:98-107):
    /// what the path names in the type namespace, its uses, and its type
    /// index: `(Resolved, type index)`.
    ///
    /// - *Find.* A name of one component is `Scopes::find`. A longer path is
    ///   `Scopes::lookup_path`: the first component a binder, a member of an
    ///   open or a unit, each later one a search in the table of the module
    ///   before it, aliases followed.
    /// - *Use.* `Scopes::use_modules` of the modules on the way, then
    ///   `Scopes::use_found` of the type, all at `loc` (the usage of an open,
    ///   the deprecation of a module, then of the type, and the shadowing
    ///   warnings, as rows of `Scopes::warnings`; the read of an imported
    ///   type), then `Scopes::mark_type` of a type of this unit
    ///   (`Env.lookup_type` marks it used; inside a recursive group the use
    ///   waits for the declaration it stands in).
    /// - *Type index.* The payload of the binder, or
    ///   `ForeignTypes::enter` of another unit's declaration, noted in
    ///   `ForeignTypes::named` as a read of the unit, with the
    ///   spelling of its module when the path goes through an alias, and
    ///   `ForeignTypes::own_type` of one of this unit read through an alias.
    ///
    /// A path that names nothing is `Refusal::Error` at `loc`, with its kind and the
    /// failing component (`narrow_unbound_lid_error`, 65-85). What the lookup or the type
    /// needs that is not built declines (`foreign::declined`).
    ///
    /// Cost: 3 steps for one component, one in each of the three calls, plus
    /// the open layers. For n components n steps for the walk, n - 1 for the
    /// uses of the modules, one search each in a table of m members (log m),
    /// 1 step an alias, and `ForeignTypes::module_instance`. For a type of another unit `ForeignTypes::enter`: 1
    /// step when this unit has it. (R5a-1, R5a-2b)
    pub fn find_type(&mut self, lid: &Longident, loc: u32) -> Result<(u32, u32), Refusal> {
        let last = Key::new(self.component(lid)?, Namespace::Type);
        let found = if let Longident::Lident(_) = lid {
            self.st.modules.clear();
            self.find_in_scope(last, loc)?
        } else {
            self.find_path(Namespace::Type, lid, loc)?
        };
        self.use_type(found, last, loc)
    }

    /// The type a name alone finds in scope. 1 step, plus the open layers.
    pub(super) fn find_in_scope(&mut self, key: Key, loc: u32) -> Result<Found, Refusal> {
        let unbound = PathError {
            kind: PathErrorKind::Unbound,
            component: 0,
        };
        match self.scopes.find(key) {
            Some(found) => Ok(found),
            None => Err(unbound_path(key, unbound, loc)),
        }
    }

    /// The end of [`Annot::find_type`]: the uses of what was found for the
    /// path whose last component is `last` and whose modules are
    /// [`AnnotState::modules`], and its type index.
    fn use_type(&mut self, found: Found, last: Key, loc: u32) -> Result<(u32, u32), Refusal> {
        // What the open hides is not read here: `find_type` reports
        // nothing of it (the shadowing warning is a row of `use_found`).
        self.scopes.use_path(&self.st.modules, found, last, loc);
        match found.item.kind() {
            ResolvedKind::Binder(binder)
                if self.scopes.binders.kind[binder.0 as usize] == BinderKind::Type =>
            {
                self.scopes.mark_type(binder);
                let type_index = self.scopes.binders.payload[binder.0 as usize];
                if found.layer != NONE || !self.st.modules.is_empty() {
                    let type_index = self.named_through(found.layer, type_index)?;
                    return Ok((found.item.0, type_index));
                }
                Ok((found.item.0, type_index))
            }
            ResolvedKind::Import(row) => {
                let AnnotState {
                    declared,
                    foreign,
                    modules,
                    ..
                } = &mut *self.st;
                let instance =
                    foreign.module_instance(self.scopes, self.units, modules, found.layer);
                let named = Named {
                    target: self.scopes.imported_type(row),
                    instance,
                };
                let type_index = foreign
                    .enter(self.c, declared, self.scopes, self.units, named)
                    .map_err(Refusal::Declined)?;
                foreign.named.push(type_index);
                Ok((found.item.0, type_index))
            }
            _ => unreachable!("{NOT_A_FRAME}"),
        }
    }

    /// The type `type_index` of this unit as the path just found names it, its modules in
    /// [`AnnotState::modules`]: `ForeignTypes::own_type` of one below an alias, any other
    /// itself. The cost of these and of `ForeignTypes::module_instance`.
    pub(in crate::tc) fn named_through(
        &mut self,
        layer: u32,
        type_index: u32,
    ) -> Result<u32, Declined> {
        let AnnotState {
            declared,
            foreign,
            modules,
            ..
        } = &mut *self.st;
        let instance = foreign.module_instance(self.scopes, self.units, modules, layer);
        if instance == NONE {
            return Ok(type_index);
        }
        foreign.own_type(
            self.c,
            declared,
            self.scopes,
            self.units,
            instance,
            type_index,
        )
    }

    /// The [`Name`] of the last component of a path; a functor application
    /// declines (`Declined::FunctorApplication`). O(1): one
    /// [`StrNames::name`].
    pub(super) fn component(&mut self, lid: &Longident) -> Result<Name, Declined> {
        match lid {
            Longident::Lident(text) | Longident::Ldot(_, text) => {
                Ok(self.st.strs.name(self.arena, &mut self.scopes.names, *text))
            }
            Longident::Lapply(..) => Err(Declined::FunctorApplication),
        }
    }

    /// The components of `lid` into [`AnnotState::path`]. A loop, one
    /// [`Annot::component`] each.
    pub(super) fn spell(&mut self, lid: &Longident) -> Result<(), Declined> {
        self.st.path.clear();
        let mut rest = lid;
        loop {
            let name = self.component(rest)?;
            self.st.path.push(name);
            match rest {
                Longident::Ldot(prefix, _) => rest = prefix,
                _ => break,
            }
        }
        self.st.path.reverse();
        Ok(())
    }

    /// The type or value a path of two or more components names, its modules used at
    /// `loc`; the answer has no layer (the open the path starts in is used
    /// with its first module). 1 step a component to spell the path into
    /// [`AnnotState::path`], then `Scopes::lookup_path` and
    /// `Scopes::use_modules`. A loop: a path of n components uses no stack.
    pub(super) fn find_path(
        &mut self,
        ns: Namespace,
        lid: &Longident,
        loc: u32,
    ) -> Result<Found, Refusal> {
        self.spell(lid)?;
        let AnnotState { path, modules, .. } = &mut *self.st;
        match self.scopes.lookup_path(ns, path, modules, self.units) {
            Ok(found) => {
                self.scopes
                    .use_modules(modules, &path[..path.len() - 1], loc);
                Ok(found)
            }
            Err(error) => {
                // The modules before the failing one are used, and reported when
                // deprecated, before the error.
                self.scopes
                    .use_modules(modules, &path[..modules.len()], loc);
                Err(match error.kind {
                    PathErrorKind::Abstract
                    | PathErrorKind::Application
                    | PathErrorKind::Unsupported => {
                        Refusal::Declined(foreign::declined(error.kind))
                    }
                    PathErrorKind::Unbound
                    | PathErrorKind::UnboundModule
                    | PathErrorKind::Functor
                    | PathErrorKind::MissingAlias
                    | PathErrorKind::RecursiveModule => {
                        let last = path[path.len() - 1];
                        unbound_path(Key::new(last, ns), error, loc)
                    }
                })
            }
        }
    }

    /// The parameters of a constructor against its arguments, for a type
    /// whose row has no `expand::PLAIN_PARAMS` (a parameter that is not
    /// a variable, or two parameters that are one variable):
    /// `instance_list decl.type_params` (ONE copy session of all the
    /// parameters, compiler/ml/ctype.ml:891-894, so parameters that are
    /// one node are one instance), then `Checker::unify_var` of each
    /// instance with its argument, in order
    /// (compiler/ml/typetexp.ml:373-385; the `unify` of 377-379 is for a
    /// manifest that is not generic, which only a stub of a recursive
    /// group has, and a stub's row has `PLAIN_PARAMS`: CHECKER_REWRITE
    /// 10.12, decision 19), then `enforce_constraints` on the node
    /// (387-389; ctype.ml:1333-1342): a second copy session of the
    /// parameters at the node's level and `Checker::unify_var` of each
    /// instance with its argument (`subst`'s `!unify'`, ctype.ml:1129-1130,
    /// which is `unify_var`, 2767).
    ///
    /// The declared parameters are the `arity` nodes of
    /// [`AnnotState::declared`] for `type_index` on, generic: every row
    /// without `PLAIN_PARAMS` has them. `args` is where the translated arguments
    /// start in [`AnnotState::values`], `node` the constructor node,
    /// which the caller has made (nothing can tell that it is made
    /// before the unifications: CHECKER_REWRITE 10.2, decision 12). The
    /// instances are pushed on [`AnnotState::values`] above the
    /// arguments and taken off again on both ways out. A clash is a
    /// [`Misfit`] (`Type_mismatch`, at the ARGUMENT's location for
    /// `unify_param`).
    ///
    /// Arguments that are an instance as they stand ([`Annot::fits`]) are
    /// only lowered: the unifications would bind new variables to parts of
    /// them, each after an occurrence test of all that is below, which for
    /// uses nested n deep is n * n.
    ///
    /// Cost: [`Annot::fits`]. For other arguments two copies of the
    /// declared parameters (1 step a generic
    /// node copied), 1 step a parameter in each of the two loops, and
    /// the unifications. No allocation beyond the growth of the pools.
    /// (R5a-2, R5a-8)
    pub fn unify_params(&mut self, type_index: u32, args: u32, node: Ty) -> Result<(), Misfit> {
        let start = self.st.declared.of[type_index as usize];
        debug_assert!(
            start != NONE,
            "a type without PLAIN_PARAMS has its parameters"
        );
        let arity = u32::from(self.c.types.info(type_index).arity);
        let mark = self.st.values.len();
        let fits = self.fits(type_index, arity, args).is_some();
        self.st.values.truncate(mark);
        if fits {
            for at in args..args + arity {
                let arg = self.st.values[at as usize];
                let level = self.c.g.level;
                if self.c.lower(arg, level).is_err() {
                    return Err(Misfit(at - args));
                }
            }
            return Ok(());
        }
        // typetexp.ml:373-385: `instance_list decl.type_params`, then
        // `unify_var` of each instance with its argument.
        let result = self.unify_instances(start, arity, args);
        self.st.values.truncate(mark);
        result?;
        // `enforce_constraints` (ctype.ml:1333-1342): `subst` at the
        // node's level (1115-1116), whose `!unify'` is `unify_var`
        // (1129-1130, 2767).
        let level = std::mem::replace(&mut self.c.g.level, self.c.g.nodes[node.0 as usize].level);
        let result = self.unify_instances(start, arity, args);
        self.c.g.level = level;
        self.st.values.truncate(mark);
        result.map_err(|_of_an_argument| Misfit(NONE))
    }

    /// The label and the location `graph::Param` has for a label: the name
    /// shifted left with the bit of an optional one, or [`NONE`]. One
    /// `StrNames::name`.
    pub fn label(&mut self, label: &ArgLabel) -> (u32, u32) {
        let (label, optional) = match label {
            ArgLabel::Nolabel => return (NONE, NONE),
            ArgLabel::Labelled(label) => (label, 0),
            ArgLabel::Optional(label) => (label, 1),
        };
        let name = self
            .st
            .strs
            .name(self.arena, &mut self.scopes.names, label.txt);
        (name.0 << 1 | optional, label.loc.0)
    }

    /// The arguments of `node` unified with an instance of the parameters of
    /// its type, for `Decls::settle_parameters`: whether that was done, `false`
    /// for arguments that are an instance as they stand and in which
    /// [`Annot::fits`] joined no nodes. Undone when they clash. The cost of
    /// [`Annot::fits`]; for arguments that are no instance as they stand, of
    /// [`Annot::unify_instances`]. (R5a-8)
    pub fn settle(&mut self, node: Node) -> Result<bool, Clash> {
        let mark = self.st.values.len();
        let first = node.b as usize + 1;
        let arguments = first..first + node.arity() as usize;
        self.st.values.extend_from_slice(&self.c.g.lists[arguments]);
        let fits = self.fits(node.a, node.arity(), mark as u32);
        self.st.values.truncate(mark + node.arity() as usize);
        if let Some(joined) = fits {
            self.st.values.truncate(mark);
            return Ok(joined);
        }
        let start = self.st.declared.of[node.a as usize];
        let trace = self.c.trace.len();
        let token = self.c.g.speculate();
        let settled = self.unify_instances(start, node.arity(), mark as u32);
        if settled.is_ok() {
            self.c.g.keep(token);
        } else {
            self.c.restore(token);
            self.c.trace.truncate(trace);
        }
        self.st.values.truncate(mark);
        settled.map(|()| true).map_err(|_misfit| Clash)
    }

    /// Whether the `arity` arguments at `args` have, without an expansion,
    /// the structure of the declared parameters, and one node, or one
    /// constructor without arguments, wherever those have one; two nodes of
    /// that become one, and `Some(true)` says that some did. Not asked below a binder: a universal variable there clashes
    /// (`occur_univar`, compiler/ml/ctype.ml:1570-1615). The parts are left on
    /// [`AnnotState::values`]. 1 step a node of the parameters. (R5a-8)
    fn fits(&mut self, type_index: u32, arity: u32, args: u32) -> Option<bool> {
        if !self.st.vars.univars.is_empty() {
            return None;
        }
        let mut joined = false;
        let rows = self.st.declared.patterns(self.c, type_index, arity);
        let first = self.st.values.len();
        for row in rows.clone() {
            #[cfg(test)]
            super::super::steps::tick();
            let Pattern {
                node,
                parent,
                at,
                same,
            } = self.st.declared.patterns[row];
            let value = if parent == NONE {
                self.st.values[(args + at) as usize]
            } else {
                let above = self.st.values[first + parent as usize];
                let above = self.c.g.nodes[above.0 as usize];
                self.c
                    .child(above, at)
                    .expect("a structure of the shape has the child")
            };
            let value = self.c.g.repr(value);
            self.st.values.push(value);
            let declared = self.c.g.nodes[node.0 as usize];
            let fits = if same != NONE {
                let other = self.st.values[first + same as usize];
                let [left, right] = [other, value].map(|ty| self.c.g.nodes[ty.0 as usize]);
                let one =
                    left.tag() == CONSTR && left.arity() == 0 && same_head(self.c, left, right);
                if one && other != value {
                    // What the unification of the two leaves.
                    self.c.g.link(value, other);
                    joined = true;
                    if left.level > right.level && self.c.lower(other, right.level).is_err() {
                        return None;
                    }
                }
                other == value || one
            } else {
                declared.tag() == VAR
                    || same_head(self.c, self.c.g.nodes[value.0 as usize], declared)
            };
            if !fits {
                return None;
            }
        }
        (!rows.is_empty()).then_some(joined)
    }

    /// `globalize_used_variables env fixed` (compiler/ml/typetexp.ml:
    /// 705-734), both halves, one after the other.
    ///
    /// First half, over the used variables in the increasing order of
    /// their names' bytes (`Tbl.iter`; CHECKER_REWRITE 10.2, decision 8;
    /// `TypeVars::used` is sorted in place, and not at all when it has
    /// one row or none): a new variable at `TypeVars::global_level` is
    /// unified with the used variable's node inside ONE speculation
    /// (`Graph::speculate`); when that fails the speculation is
    /// restored (`Checker::restore`) and the answer is
    /// `Declined::PolyType`: OCaml skips the variable silently
    /// (712-717), which leaves a universal variable outside its binder
    /// (CHECKER_REWRITE 10.12, decision 16). Then: the name is a
    /// declared variable ([`Annot::declared`]): nothing more here; else
    /// under `fixed`, when the used variable's node is still a
    /// variable, `Refusal::Error` (`Unbound_type_variable`, 721-722); else
    /// a second new variable at the global level is entered with
    /// [`Annot::add_declared`].
    ///
    /// Second half (727-733), over the same rows from the LAST to the
    /// first (`r` is a list consed in the first half's order):
    /// `Checker::unify` of the used variable's node (one node with the
    /// first new variable by now) with the declared variable of its
    /// name; a clash is `Refusal::Error` (`Type_mismatch`). Then
    /// [`TypeVars::forget_used`].
    ///
    /// Cost: O(v log v) comparisons of names for the v variables the
    /// item used, each O(the shorter name); 1 step a variable in each
    /// half, two nodes a variable at most, and the unifications. No
    /// allocation but the growth of `AnnotState::delayed`.
    /// (R5a-2)
    pub fn globalize(&mut self, fixed: bool) -> Result<(), Refusal> {
        self.delay(fixed)?;
        self.force()
    }

    /// The first half of [`Annot::globalize`]: its rows wait in
    /// `AnnotState::delayed`.
    fn delay(&mut self, fixed: bool) -> Result<(), Refusal> {
        let result = self.globalize_rows(fixed);
        if result.is_ok() {
            self.st.delayed.extend_from_slice(&self.st.vars.used);
        }
        // On every way out: the sort left `TypeVars::heads` naming rows
        // by their old order, and `forget_used` goes by the names.
        self.st.vars.forget_used();
        result
    }

    /// The second half of `globalize_used_variables`
    /// (compiler/ml/typetexp.ml:727-733) for the rows of
    /// `AnnotState::delayed`, which are taken off: each variable is unified with the
    /// declared variable of its name, the last row first. So of several annotations the last one is first
    /// (`pattern_force`, compiler/ml/typecore.ml:1426, 1874, 4851), and in one the
    /// last name. A clash is `TypeMismatch` where the variable was first
    /// used. 1 step and one unification a row.
    pub fn force(&mut self) -> Result<(), Refusal> {
        while let Some(used) = self.st.delayed.pop() {
            #[cfg(test)]
            super::super::steps::tick();
            let declared = self.declared(used.name);
            if self.c.unify(used.ty, declared).is_err() {
                return Err(refused(ErrorKind::TypeMismatch, used.loc));
            }
        }
        Ok(())
    }

    /// `transl_simple_type_delayed env styp` (compiler/ml/typetexp.ml:744-749):
    /// [`Annot::transl_simple_type`] without the second half of `globalize`,
    /// which waits for [`Annot::force`]. (R5b-1)
    pub fn transl_delayed(&mut self, root: CoreTypeIdx) -> Result<Ty, Refusal> {
        self.st.vars.drop_univars();
        self.st.vars.forget_used();
        let before = self.sizes();
        let ty = self.transl_type(root, Policy::Extensible)?;
        self.delay(false)?;
        if self.may_fix(before) {
            self.fix_univars(before[0]);
        }
        Ok(ty)
    }

    /// The variables of the target of a coercion wait on a stack of their own
    /// while its source is typed: the annotations and matches in the source
    /// [`force`](Annot::force) what waits in `AnnotState::delayed`, which is empty
    /// where an expression is typed. The answer is where they start. O(variables
    /// of the target).
    pub fn set_aside(&mut self) -> u32 {
        let start = self.st.set_aside.len() as u32;
        self.st.set_aside.append(&mut self.st.delayed);
        start
    }

    /// How many variables wait. O(1).
    pub fn waiting(&self) -> usize {
        self.st.delayed.len()
    }

    /// Those of a pattern's annotation, which wait from `from` on, are set aside while
    /// the pattern in it is typed. The answer is for [`Annot::release`]. O(variables of
    /// the annotation).
    pub fn hold(&mut self, from: usize) -> u32 {
        let start = self.st.set_aside.len() as u32;
        self.st.set_aside.extend(self.st.delayed.drain(from..));
        start
    }

    /// They wait again, now the last ones, so the first that [`Annot::force`] takes
    /// (compiler/ml/typecore.ml:1874). O(variables of the annotation).
    pub fn release(&mut self, start: u32) {
        self.st
            .delayed
            .extend(self.st.set_aside.drain(start as usize..));
    }

    /// [`Annot::force`] of the variables set aside from `start` on, which stay:
    /// both ways of a coercion ask for it (compiler/ml/typecore.ml:3598, 3609).
    pub fn force_aside(&mut self, start: u32) -> Result<(), Refusal> {
        debug_assert!(
            self.st.delayed.is_empty(),
            "an expression leaves nothing waiting"
        );
        let from = start as usize;
        self.st
            .delayed
            .extend_from_slice(&self.st.set_aside[from..]);
        self.force()
    }

    /// The coercion that set aside what is from `start` on is typed. O(1).
    pub fn drop_aside(&mut self, start: u32) {
        self.st.set_aside.truncate(start as usize);
    }

    /// `transl_simple_type env fixed styp` (compiler/ml/typetexp.ml:
    /// 736-742): the universal variables and the used variables are
    /// emptied, the annotation translated ([`Policy::Fixed`] or
    /// [`Policy::Extensible`]), then [`Annot::globalize`].
    /// Then `make_fixed_univars` (741): [`Annot::fix_univars`], when a binder
    /// made a universal variable. O(1) plus these. (R5a-2, R6b)
    pub fn transl_simple_type(&mut self, root: CoreTypeIdx, fixed: bool) -> Result<Ty, Refusal> {
        // 737-738.
        self.st.vars.drop_univars();
        self.st.vars.forget_used();
        let policy = if fixed {
            Policy::Fixed
        } else {
            Policy::Extensible
        };
        let before = self.sizes();
        let ty = self.transl_type(root, policy)?;
        self.globalize(fixed)?;
        // 741: only a binder makes a universal variable.
        if self.may_fix(before) {
            self.fix_univars(before[0]);
        }
        Ok(ty)
    }

    /// The type of an optional field `x?: styp` of a declaration
    /// (compiler/ml/typedecl.ml:648-665, 1692): [`Annot::transl_simple_type`] of
    /// `option<styp>`, written by the compiler with the NAME `option`. So the
    /// type is the `option` in scope, which the program may have declared
    /// itself: `type option<'a> = Mine('a)` makes the field a `Mine`, and
    /// `type option = int` makes `x?: int` an error. No node of the tree is
    /// made. `loc` is that of `styp` (`typ.ptyp_loc`). `{typ with ptyp_desc}` has the
    /// attributes of `styp` too (656), so their scope is opened twice, and `option` is
    /// looked up in it.
    ///
    /// Cost: that of the annotation, the 3 steps of [`Annot::find_type`],
    /// [`Annot::open_warnings`] and one node.
    pub fn transl_optional(&mut self, root: CoreTypeIdx, fixed: bool) -> Result<Ty, Refusal> {
        self.st.vars.drop_univars();
        self.st.vars.forget_used();
        let written = self.arena.get_core_type(root);
        self.open_warnings(&written.ptyp_attributes, Messages::Say)?;
        let loc = written.ptyp_loc.0;
        let last = Key::new(Name(self.st.option_name), Namespace::Type);
        self.st.modules.clear();
        let found = self.find_in_scope(last, loc)?;
        let (_, type_index) = self.use_type(found, last, loc)?;
        // One argument is given. For a type of two parameters or more an `_`
        // would stand for all, and a declaration refuses it (typetexp.ml:300).
        let arity = self.c.types.info(type_index).arity;
        if arity != 1 {
            let any = arity > 1 && matches!(written.ptyp_desc, CoreTypeDesc::Ptyp_any);
            let kind = match any {
                true => ErrorKind::UnboundTypeVariable,
                false => ErrorKind::TypeArityMismatch,
            };
            return Err(refused(kind, loc));
        }
        let policy = if fixed {
            Policy::Fixed
        } else {
            Policy::Extensible
        };
        let before = self.sizes();
        let ty = self.transl_type(root, policy)?;
        let base = self.st.values.len();
        self.st.values.push(ty);
        let result = self.constructor(type_index, base);
        self.close_warnings(&written.ptyp_attributes);
        self.st.values.truncate(base);
        // The argument and the whole stand at `styp`.
        let ty = result.map_err(|_misfit| refused(ErrorKind::TypeMismatch, loc))?;
        self.globalize(fixed)?;
        if self.may_fix(before) {
            self.fix_univars(before[0]);
        }
        Ok(ty)
    }

    /// The object that a record of spreads alone is when one of them is of no
    /// record (compiler/ml/typedecl.ml:706-728): `{..t, ..u}` with each of
    /// `spread` inherited, translated as [`Annot::transl_simple_type`] does under
    /// the fixed policy. The tree has no such node. The cost of the annotations and
    /// of `Annot::inherit_fields`. (R6e)
    pub fn transl_spread_object(
        &mut self,
        spread: &[CoreTypeIdx],
        fixed: bool,
    ) -> Result<Ty, Refusal> {
        self.st.vars.drop_univars();
        self.st.vars.forget_used();
        let policy = if fixed {
            Policy::Fixed
        } else {
            Policy::Extensible
        };
        let before = self.sizes();
        let base = self.st.values.len();
        self.enter_row(&[]);
        for &written in spread {
            let ty = self.transl_type(written, policy)?;
            self.st.values.push(ty);
            let loc = self.arena.get_core_type(written).ptyp_loc.0;
            if let Err(stop) = self.inherit_fields(loc) {
                self.st.values.clear();
                self.st.rows_open.clear();
                return Err(stop);
            }
            self.next_item();
        }
        let ty = self.leave_object(ClosedFlag::Closed);
        self.st.values.truncate(base);
        self.globalize(fixed)?;
        if self.may_fix(before) {
            self.fix_univars(before[0]);
        }
        Ok(ty)
    }

    /// `transl_type_scheme env styp` (compiler/ml/typetexp.ml:751-756):
    /// [`TypeVars::reset`] at the current level, `begin_def`,
    /// [`Annot::transl_simple_type`] without the fixed policy,
    /// `end_def`, `Checker::generalize`. The level is given back on
    /// `Err` too. O(1) plus [`Annot::transl_simple_type`] and
    /// `Checker::generalize`. (R5a-2)
    pub fn transl_type_scheme(&mut self, root: CoreTypeIdx) -> Result<Ty, Refusal> {
        self.st.vars.reset(self.c.g.level);
        self.c.g.begin_def();
        let result = self.transl_simple_type(root, false);
        self.c.g.end_def();
        let ty = result?;
        self.c.generalize(ty);
        Ok(ty)
    }

    /// `transl_type_param env styp` (compiler/ml/typetexp.ml:233-264), one
    /// parameter of a declaration: a new variable at the global level
    /// (`new_global_var`), its row written.
    ///
    /// - `_` (235-244): a variable named `_`, not declared: two of them are
    ///   two parameters.
    /// - a variable (245-263): `Refusal::Error` when the name starts with `_`
    ///   (`Invalid_variable_name`, 247-248), then `Refusal::Error` when the
    ///   declaration has a parameter of the name (`Already_bound`, 249-250,
    ///   which `make_params` reports as `Repeated_parameter`,
    ///   compiler/ml/typedecl.ml:165-170); else declared under its name as
    ///   written ([`Annot::add_declared`]) and named through
    ///   `validate_name`.
    ///
    /// The parser writes nothing else there (264, `assert false`). A
    /// parameter whose attribute changes the warnings (266-270) comes from a ppx only:
    /// the grammar has no attribute there. The names a
    /// declaration has are found by index: 1 step a parameter, whatever
    /// their number. (R5a-3)
    pub fn transl_type_param(&mut self, node: CoreTypeIdx) -> Result<Ty, Refusal> {
        #[cfg(test)]
        super::super::steps::tick();
        let arena = self.arena;
        let core = arena.get_core_type(node);
        self.open_warnings(&core.ptyp_attributes, Messages::Say)?;
        self.close_warnings(&core.ptyp_attributes);
        let global = self.st.vars.global_level;
        let ty = match &core.ptyp_desc {
            CoreTypeDesc::Ptyp_any => {
                let name = validate_name("_", Name(self.st.underscore));
                self.var_at(name, global)
            }
            CoreTypeDesc::Ptyp_var(text) => {
                let spelled = arena.get_string(*text);
                if spelled.starts_with('_') {
                    return Err(refused(ErrorKind::InvalidVariableName, core.ptyp_loc.0));
                }
                let name = self.st.strs.name(arena, &mut self.scopes.names, *text);
                if self.declared(name).0 != NONE {
                    return Err(refused(ErrorKind::RepeatedParameter, core.ptyp_loc.0));
                }
                let ty = self.var_at(validate_name(spelled, name), global);
                self.add_declared(name, ty, core.ptyp_loc.0);
                ty
            }
            _ => unreachable!("{NOT_A_FRAME}"),
        };
        self.set_row(
            node,
            CoreTypeRow {
                ty,
                type_index: NONE,
            },
        );
        Ok(ty)
    }

    /// `List.assoc name !(univars ())` (compiler/ml/typetexp.ml:308,
    /// 398): the node of the universal variable `name` finds, or
    /// `Ty(NONE)`. O(1): one test of `TypeVars::univars` for empty (all
    /// an annotation outside a binder pays), then one bounds test and
    /// two loads. (R5a-2)
    #[inline]
    pub fn univar(&self, name: Name) -> Ty {
        let vars = &self.st.vars;
        if vars.univars.is_empty() {
            return Ty(NONE);
        }
        match vars.univar_heads.get(name.0 as usize) {
            Some(&row) if row != NONE => vars.univars[row as usize].ty,
            _ => Ty(NONE),
        }
    }

    /// `Tbl.find name !(type_variables ())` (compiler/ml/typetexp.ml:
    /// 719): the node of a declared variable (a parameter of the
    /// declaration, a variable an earlier annotation of the item
    /// globalized), or `Ty(NONE)`. O(1): one bounds test and two loads.
    /// (R5a-2)
    #[inline]
    pub fn declared(&self, name: Name) -> Ty {
        let vars = &self.st.vars;
        match vars.declared_heads.get(name.0 as usize) {
            Some(&row) if row != NONE => vars.declared[row as usize].ty,
            _ => Ty(NONE),
        }
    }

    /// `type_variables () := Tbl.add name v` (compiler/ml/typetexp.ml:
    /// 254, 725). Amortized O(1): one row of `TypeVars::declared` and
    /// one head; `declared_heads` grows to the name when it is beyond
    /// the end. The name must have no row (`transl_type_param` raises
    /// `Already_bound` first, 250-251; R5a-3 tests it with
    /// [`Annot::declared`]). (R5a-2)
    pub fn add_declared(&mut self, name: Name, ty: Ty, loc: u32) {
        let vars = &mut self.st.vars;
        let at = name.0 as usize;
        if at >= vars.declared_heads.len() {
            vars.declared_heads.resize(at + 1, NONE);
        }
        debug_assert_eq!(
            vars.declared_heads[at], NONE,
            "a declared variable is added once"
        );
        vars.declared_heads[at] = vars.declared.len() as u32;
        vars.declared.push(UsedVar { name, ty, loc });
    }
}

/// The error of a path to `last` that names nothing, at `lid.loc` whatever the component
/// (`narrow_unbound_lid_error`, compiler/ml/typetexp.ml:65-85). O(1).
#[cold]
fn unbound_path(last: Key, error: PathError, loc: u32) -> Refusal {
    let (kind, a) = match (error.kind, last.namespace()) {
        (PathErrorKind::Unbound, ns) if ns == Namespace::Value as u32 => {
            (ErrorKind::UnboundValue, last.name().0)
        }
        (PathErrorKind::Unbound, ns) if ns == Namespace::ModuleType as u32 => {
            (ErrorKind::UnboundModuleType, error.word())
        }
        (PathErrorKind::Unbound, _) => (ErrorKind::UnboundType, error.word()),
        _ => (ErrorKind::UnboundModule, error.word()),
    };
    Refusal::Error(Error { kind, loc, a })
}

/// Why the helpers of [`Annot::transl_type`] meet no other node: `Annot::enter`
/// pushes a frame for a tuple, a constructor, an arrow, an alias, a binder, a
/// variant and an object only, and a name in the type namespace is a type.
const NOT_A_FRAME: &str = "a node without a frame";

/// `validate_name` (compiler/ml/typetexp.ml:224-231): the name field of a
/// new variable written `text`, whose [`Name`] is `name`: the name when its
/// first byte is `_` or an ASCII letter (`strict_ident`), else [`NONE`].
/// The one place of the rule: the variable arm and a declaration's
/// parameter refuse a leading `_` before they ask (308-309, 247-248), a
/// binder's variable does not (548), and `_` as a parameter is a variable
/// named `_` (237). O(1).
fn validate_name(text: &str, name: Name) -> u32 {
    match text.as_bytes().first() {
        Some(&first) if first == b'_' || first.is_ascii_alphabetic() => name.0,
        _ => NONE,
    }
}

/// The parameters of an arrow node's description: the list the parser
/// grouped (one read of the arena's table of grouped arrows,
/// `ParseArena::nary_arrow_args_slice`), or the one parameter. O(1)
/// plus that read; no step.
pub(in crate::tc) fn arrow_params<'p>(arena: &'p ParseArena, first: &'p TypeArg) -> &'p [TypeArg] {
    arena
        .nary_arrow_args_slice(first)
        .unwrap_or(std::slice::from_ref(first))
}

impl Annot<'_> {
    /// The node of type `type_index` over the values from `base` on, its
    /// arguments (compiler/ml/typetexp.ml:372-389). O(arguments), the lowering
    /// of each, and [`Annot::unify_params`] for a type without `PLAIN_PARAMS`.
    fn constructor(&mut self, type_index: u32, base: usize) -> Result<Ty, Misfit> {
        let level = self.c.g.level;
        let plain = self.c.types.info(type_index).reserved & PLAIN_PARAMS != 0;
        if plain {
            for at in base..self.st.values.len() {
                let arg = self.st.values[at];
                if self.c.lower(arg, level).is_err() {
                    return Err(Misfit((at - base) as u32));
                }
            }
        }
        let count = (self.st.values.len() - base) as u32;
        let b = self.c.g.lists.len() as u32;
        self.c.g.lists.push(Ty(NONE));
        self.c.g.lists.extend_from_slice(&self.st.values[base..]);
        let constr = self.c.g.push(Node {
            head: CONSTR | count << 8,
            level,
            a: type_index,
            b,
        });
        if !plain {
            self.st.tied |= self.c.types.open_group;
            self.unify_params(type_index, base as u32, constr)?;
        }
        Ok(constr)
    }

    /// The loop of [`Annot::transl_type`]: the root entered, then while a
    /// frame is on the stack its next child entered or, when it has none
    /// left, the frame left and its node pushed in place of its
    /// children's results. O(nodes entered) iterations, each the cost of
    /// [`Annot::child`] and [`Annot::enter`] or of [`Annot::leave`]; no
    /// recursion. The loop over frames is what
    /// `a_constructor_nested_ten_thousand_deep` runs 10,000 deep.
    fn walk(&mut self, root: CoreTypeIdx, policy: Policy) -> Result<Ty, Refusal> {
        if policy == Policy::Univars {
            return Err(Refusal::Declined(Declined::PolyType));
        }
        self.enter(root, policy)?;
        while let Some(&frame) = self.st.frames.last() {
            match self.child(frame)? {
                Some(child) => {
                    self.st.frames.last_mut().expect("the frame just read").next += 1;
                    self.enter(child, policy)?;
                }
                None => {
                    self.st.frames.pop();
                    let ty = self.leave(frame)?;
                    let node = CoreTypeIdx(frame.node);
                    self.close_warnings(&self.arena.get_core_type(node).ptyp_attributes);
                    self.st.rows[frame.node as usize].ty = ty;
                    self.st.values.truncate(frame.base as usize);
                    self.st.values.push(ty);
                }
            }
        }
        Ok(self.st.values.pop().expect("the root's node"))
    }

    /// Write the row of `node`, growing [`AnnotState::rows`] to it when it
    /// is beyond the end. Amortized O(1), no step.
    fn set_row(&mut self, node: CoreTypeIdx, row: CoreTypeRow) {
        let at = node.0 as usize;
        if at >= self.st.rows.len() {
            self.st.rows.resize(at + 1, NO_ROW);
        }
        self.st.rows[at] = row;
    }

    /// `newvar ?name ()` (compiler/ml/ctype.ml `newvar`): a variable at
    /// the current level whose serial is its index, named by the [`Name`]
    /// in `name` or by none ([`NONE`]). O(1): one node.
    pub(super) fn new_var(&mut self, name: u32) -> Ty {
        let level = self.c.g.level;
        self.var_at(name, level)
    }

    /// A variable at `level` whose serial is its index, named by the
    /// [`Name`] in `name` or by none ([`NONE`]): [`Annot::new_var`], and
    /// `new_global_var ()` (compiler/ml/ctype.ml:213) at
    /// `TypeVars::global_level`. O(1): one node.
    fn var_at(&mut self, name: u32, level: u32) -> Ty {
        let serial = self.c.g.nodes.len() as u32;
        self.c.g.push(Node {
            head: VAR,
            level,
            a: name,
            b: serial,
        })
    }

    /// Push the frame of a tuple, a constructor or an arrow whose children
    /// start at the top of [`AnnotState::values`]. Amortized O(1).
    fn push_frame(&mut self, node: CoreTypeIdx, type_index: u32) {
        self.st.frames.push(Frame {
            node: node.0,
            next: 0,
            base: self.st.values.len() as u32,
            type_index,
        });
    }

    /// Enter annotation node `node` (1 step): a leaf (`_`, a variable)
    /// is translated, its row written and its node pushed on
    /// [`AnnotState::values`]; a tuple, an arrow or a constructor gets
    /// its row (a constructor's with its `Resolved`, found here before
    /// any argument) and a frame. Every other description declines here, before its
    /// children. O(1) plus,
    /// for a variable, one [`StrNames::name`] and one
    /// [`TypeVars::used`] (and `Checker::copy` of a generic node), for a
    /// constructor one [`StrNames::name`] and [`Annot::find_type`] (3
    /// steps) and one `TypeInfo` load.
    fn enter(&mut self, node: CoreTypeIdx, policy: Policy) -> Result<(), Refusal> {
        #[cfg(test)]
        super::super::steps::tick();
        let arena = self.arena;
        let core = arena.get_core_type(node);
        // Closed when a leaf is translated, or the frame is left.
        self.open_warnings(&core.ptyp_attributes, Messages::Say)?;
        let leaf = match &core.ptyp_desc {
            // typetexp.ml:296-303.
            CoreTypeDesc::Ptyp_any => {
                if policy == Policy::Fixed {
                    return Err(refused(ErrorKind::UnboundTypeVariable, core.ptyp_loc.0));
                }
                self.new_var(NONE)
            }
            // typetexp.ml:304-320.
            CoreTypeDesc::Ptyp_var(text) => {
                let spelled = arena.get_string(*text);
                if spelled.starts_with('_') {
                    return Err(refused(ErrorKind::InvalidVariableName, core.ptyp_loc.0));
                }
                let name = self.st.strs.name(arena, &mut self.scopes.names, *text);
                // A universal variable first, then a used one (308-310).
                let universal = self.univar(name);
                let found = if universal.0 != NONE {
                    universal
                } else {
                    self.st.vars.used(name)
                };
                if found.0 != NONE {
                    self.instance(found)
                } else {
                    // `newvar ~name` drops a name that `validate_name`
                    // refuses (typetexp.ml:224-231, 231). The used variable
                    // has the name as written (316-317).
                    let ty = self.new_var(validate_name(spelled, name));
                    self.st.vars.add_used(name, ty, core.ptyp_loc.0);
                    ty
                }
            }
            // typetexp.ml:358-371: the type found first, then the count.
            CoreTypeDesc::Ptyp_constr((lid, list)) => {
                let path = arena.get_longident(lid.txt);
                let (_, type_index) = self.find_type(path, lid.loc.0)?;
                let info = self.c.types.info(type_index);
                let arity = u32::from(info.arity);
                let args = arena.type_list(*list);
                let repeated = arity > 1
                    && args.len() == 1
                    && matches!(
                        arena.get_core_type(args[0]).ptyp_desc,
                        CoreTypeDesc::Ptyp_any
                    );
                if !repeated && args.len() != arity as usize {
                    return Err(refused(ErrorKind::TypeArityMismatch, core.ptyp_loc.0));
                }
                self.set_row(
                    node,
                    CoreTypeRow {
                        ty: Ty(NONE),
                        type_index,
                    },
                );
                self.push_frame(node, type_index);
                return Ok(());
            }
            CoreTypeDesc::Ptyp_tuple(_) | CoreTypeDesc::Ptyp_arrow(_) => {
                self.set_row(node, NO_ROW);
                self.push_frame(node, NONE);
                return Ok(());
            }
            CoreTypeDesc::Ptyp_object(_) => {
                self.set_row(node, NO_ROW);
                self.push_frame(node, NONE);
                self.enter_row(&[]);
                return Ok(());
            }
            // typetexp.ml:394-428 up to the aliased type: the alias's
            // variable is found or made BEFORE the aliased type is
            // translated (409-411), so the aliased type's uses of the name
            // are that variable. It goes on the value stack above `base`,
            // and for a new alias its `Name` above it: the frame's leave
            // tells the two branches apart by its count of slots.
            CoreTypeDesc::Ptyp_alias(alias) => {
                let name = self.scopes.names.intern(&alias.1);
                // 398: a universal variable is taken as it is, no instance.
                let universal = self.univar(name);
                let (var, new) = if universal.0 != NONE {
                    (universal, false)
                } else {
                    let used = self.st.vars.used(name);
                    if used.0 != NONE {
                        // 400: `instance env` of the used variable's node.
                        (self.instance(used), false)
                    } else {
                        // 409-411: a variable without a name, entered at the
                        // alias node's location.
                        let var = self.new_var(NONE);
                        self.st.vars.add_used(name, var, core.ptyp_loc.0);
                        (var, true)
                    }
                };
                self.set_row(node, NO_ROW);
                self.push_frame(node, NONE);
                self.st.values.push(var);
                if new {
                    self.st.values.push(Ty(name.0));
                }
                return Ok(());
            }
            CoreTypeDesc::Ptyp_variant(variant) => {
                self.set_row(node, NO_ROW);
                self.push_frame(node, NONE);
                self.enter_row(variant.2.as_deref().unwrap_or_default());
                return Ok(());
            }
            // typetexp.ml:545-550 up to the body: `begin_def`, then a
            // variable a name (through `validate_name`, 548), each a row of
            // `univars`; then the heads, from the last variable to the
            // first, so that the first of two variables of one name is the
            // one found (`List.assoc`, 308).
            CoreTypeDesc::Ptyp_poly(poly) => {
                self.c.g.begin_def();
                let first = self.st.vars.univars.len();
                for var in &poly.0 {
                    #[cfg(test)]
                    super::super::steps::tick();
                    let name = self.st.strs.name(arena, &mut self.scopes.names, var.txt);
                    let ty = self.new_var(validate_name(arena.get_string(var.txt), name));
                    // `loc` is written with the head the row replaces below.
                    self.st.vars.univars.push(UsedVar {
                        name,
                        ty,
                        loc: NONE,
                    });
                }
                let vars = &mut self.st.vars;
                for row in (first..vars.univars.len()).rev() {
                    let at = vars.univars[row].name.0 as usize;
                    if at >= vars.univar_heads.len() {
                        vars.univar_heads.resize(at + 1, NONE);
                    }
                    vars.univars[row].loc = vars.univar_heads[at];
                    vars.univar_heads[at] = row as u32;
                }
                self.set_row(node, NO_ROW);
                self.push_frame(node, NONE);
                return Ok(());
            }
            CoreTypeDesc::Ptyp_package(_) => return Err(Refusal::Declined(Declined::PackageType)),
            CoreTypeDesc::Ptyp_extension(_) => {
                return Err(Refusal::Declined(Declined::ExtensionType));
            }
        };
        self.set_row(
            node,
            CoreTypeRow {
                ty: leaf,
                type_index: NONE,
            },
        );
        self.st.values.push(leaf);
        self.close_warnings(&core.ptyp_attributes);
        Ok(())
    }

    /// The child of `frame` to enter next, or `None` when it has none
    /// left: a tuple's components in order (typetexp.ml:353-357), a
    /// constructor's arguments in order with the one `_` of a type of two
    /// or more parameters given once per parameter (360-365), an arrow's
    /// parameters in order and then its result (321-352). A fixed
    /// parameter is `Refusal::Error` (`Location.raise_errorf`, 335) when the
    /// walk reaches it; a parameter's own attributes are not read (326-332). O(1): for an arrow one read of the arena's
    /// table of grouped arrows; for a repeated `_` one `TypeInfo` load.
    fn child(&mut self, frame: Frame) -> Result<Option<CoreTypeIdx>, Refusal> {
        let arena = self.arena;
        let next = frame.next as usize;
        Ok(
            match &arena.get_core_type(CoreTypeIdx(frame.node)).ptyp_desc {
                CoreTypeDesc::Ptyp_alias(alias) => (next == 0).then_some(alias.0),
                CoreTypeDesc::Ptyp_poly(poly) => (next == 0).then_some(poly.1),
                CoreTypeDesc::Ptyp_variant(variant) => {
                    let loc = arena.get_core_type(CoreTypeIdx(frame.node)).ptyp_loc.0;
                    return self.row_child(&variant.0, variant.2.is_some(), loc);
                }
                CoreTypeDesc::Ptyp_object(object) => return self.object_child(&object.0),
                CoreTypeDesc::Ptyp_tuple(list) => arena.type_list(*list).get(next).copied(),
                CoreTypeDesc::Ptyp_constr((_, list)) => match arena.type_list(*list) {
                    // One `_`: as many times as the type has parameters (the
                    // arity was checked when the node was entered).
                    [any]
                        if matches!(
                            arena.get_core_type(*any).ptyp_desc,
                            CoreTypeDesc::Ptyp_any
                        ) =>
                    {
                        let arity = usize::from(self.c.types.info(frame.type_index).arity);
                        (next < arity).then_some(*any)
                    }
                    args => args.get(next).copied(),
                },
                CoreTypeDesc::Ptyp_arrow(arrow) => {
                    let (first, ret, _) = &**arrow;
                    let params = arrow_params(arena, first);
                    match params.get(next) {
                        Some(param) => {
                            if param.fixed.is_some() {
                                let loc = arena.get_core_type(param.typ).ptyp_loc.0;
                                return Err(refused(ErrorKind::FixedArgument, loc));
                            }
                            Some(param.typ)
                        }
                        None => (next == params.len()).then_some(*ret),
                    }
                }
                _ => unreachable!("{NOT_A_FRAME}"),
            },
        )
    }

    /// Leave `frame`, whose children's nodes are the top of
    /// [`AnnotState::values`] from its `base`: the node of a tuple, of a
    /// constructor (each argument first lowered to the current level with
    /// `Checker::lower`, 1 step each and a clash `Refusal::Error`; then a
    /// list with an empty memo slot), or of an arrow (one `Param` a
    /// parameter, its label the [`Name`] of the label shifted left with
    /// the optional bit). The `option` node of an optional parameter is
    /// made here, when the arrow is left, and not right after the
    /// parameter's type as OCaml makes it (typetexp.ml:326-331): nothing
    /// can tell the two orders apart (CHECKER_REWRITE 10.2, decision 12).
    /// O(children): one list slot or one `Param` each, one more node an
    /// optional parameter, one `StrNames::name` a label, and for an arrow
    /// one read of the arena's table of grouped arrows; no allocation
    /// beyond the growth of the graph's pools. The loops are those of
    /// `a_tuple_of_ten_thousand` (a tuple's components),
    /// `an_arrow_of_ten_thousand_parameters` (an arrow's parameters) and
    /// `a_constructor_nested_ten_thousand_deep` (a constructor's
    /// arguments, one a level).
    fn leave(&mut self, frame: Frame) -> Result<Ty, Refusal> {
        let arena = self.arena;
        let level = self.c.g.level;
        let base = frame.base as usize;
        let count = (self.st.values.len() - base) as u32;
        Ok(
            match &arena.get_core_type(CoreTypeIdx(frame.node)).ptyp_desc {
                CoreTypeDesc::Ptyp_tuple(_) => {
                    let b = self.c.g.lists.len() as u32;
                    self.c.g.lists.extend_from_slice(&self.st.values[base..]);
                    self.c.g.push(Node {
                        head: TUPLE | count << 8,
                        level,
                        a: 0,
                        b,
                    })
                }
                // typetexp.ml:372-385 for a type with `PLAIN_PARAMS`: the
                // instance of each parameter is a fresh variable, and
                // `unify_var` of it with the argument is `update_level`
                // (compiler/ml/ctype.ml:2748-2767, 584-640). No node is made
                // for the instance (CHECKER_REWRITE 10.2, decision 5).
                // Without the bit (CHECKER_REWRITE 10.2, decision 5) the node
                // is made and then `Annot::unify_params` runs (typetexp.ml:
                // 373-389).
                CoreTypeDesc::Ptyp_constr((_, list)) => {
                    self.constructor(frame.type_index, base)
                        .map_err(|Misfit(at)| {
                            // One `_` stands for every argument.
                            let args = arena.type_list(*list);
                            let at = match at {
                                NONE => CoreTypeIdx(frame.node),
                                at => args[(at as usize).min(args.len() - 1)],
                            };
                            refused(ErrorKind::TypeMismatch, arena.get_core_type(at).ptyp_loc.0)
                        })?
                }
                CoreTypeDesc::Ptyp_arrow(arrow) => {
                    let (first, _, _) = &**arrow;
                    let params = arrow_params(arena, first);
                    let b = self.c.g.params.len() as u32;
                    for (at, param) in params.iter().enumerate() {
                        let mut ty = self.st.values[base + at];
                        let (label, loc) = self.label(&param.lbl);
                        if matches!(param.lbl, ArgLabel::Optional(_)) {
                            let list = self.c.g.lists.len() as u32;
                            self.c.g.lists.push(Ty(NONE));
                            self.c.g.lists.push(ty);
                            ty = self.c.g.push(Node {
                                head: CONSTR | 1 << 8,
                                level,
                                a: self.st.option,
                                b: list,
                            });
                        }
                        self.c.g.params.push(Param { ty, label, loc });
                    }
                    let result = self.st.values[base + params.len()];
                    self.c.g.push(Node {
                        head: ARROW | (params.len() as u32) << 8,
                        level,
                        a: result.0,
                        b,
                    })
                }
                // typetexp.ml:402-427 after the aliased type: the slots are
                // the variable, for a new alias its `Name`, then the aliased
                // type's node.
                CoreTypeDesc::Ptyp_alias(_) => {
                    let var = self.st.values[base];
                    let ty = self.st.values[self.st.values.len() - 1];
                    // 403, 413: a clash is `Alias_type_mismatch`.
                    if self.c.unify_var(var, ty).is_err() {
                        let loc = arena.get_core_type(CoreTypeIdx(frame.node)).ptyp_loc.0;
                        return Err(refused(ErrorKind::AliasTypeMismatch, loc));
                    }
                    if count == 2 {
                        // 407: the used name's branch answers the aliased type.
                        ty
                    } else {
                        // 417-426: `instance env t`, and its proxy, when it is
                        // a variable without a name, or a universal one, takes
                        // the alias's name as written (no `validate_name`).
                        let name = self.st.values[base + 1].0;
                        let var = self.instance(var);
                        let proxy = self.proxy(var);
                        let found = self.c.g.nodes[proxy.0 as usize];
                        if found.tag() == VAR && found.a == NONE {
                            self.c.g.write(proxy, Node { a: name, ..found });
                        } else if found.head & EXTENDED != 0
                            && self.c.extras.descriptors[found.a as usize]
                                == ExtraDescriptor::Univar(NONE)
                        {
                            let a = self.c.extras.univar(name);
                            self.c.g.write(proxy, Node { a, ..found });
                        }
                        var
                    }
                }
                CoreTypeDesc::Ptyp_poly(poly) => {
                    let loc = arena.get_core_type(CoreTypeIdx(frame.node)).ptyp_loc.0;
                    self.leave_poly(base, poly.0.len(), loc)?
                }
                CoreTypeDesc::Ptyp_variant(variant) => {
                    let loc = arena.get_core_type(CoreTypeIdx(frame.node)).ptyp_loc.0;
                    self.leave_row(variant.1, loc)?
                }
                CoreTypeDesc::Ptyp_object(object) => self.leave_object(object.1),
                _ => unreachable!("{NOT_A_FRAME}"),
            },
        )
    }

    /// typetexp.ml:550-571, the polymorphic arm after its body, whose
    /// node is `values[base]`; the binder's `count` variables are the last
    /// rows of `TypeVars::univars`. The heads are put back from the first
    /// variable to the last (553), `end_def` and `Checker::generalize` of
    /// the body (554-555); then `deep_occur v ty` for every variable of
    /// the binder (560) is ONE walk of the body that marks every node it
    /// reaches (`Checker::fresh_marks`, `Graph::work` as the stack), and
    /// per variable one load of the mark of its [`Annot::proxy`]: a marked
    /// generic variable becomes a universal variable in place (561-563),
    /// marked and anything else is `Cannot_quantify` (`Refusal::Error`,
    /// 565), unmarked is dropped. One `Poly` node, generic, slot 0 the
    /// body and then the bound variables in the binder's order (569),
    /// lowered to the current level with `Checker::lower`: what
    /// `unify_var env (newvar ()) ty'` (570) does, without the variable
    /// nothing holds. Cost: 1 step a node of the body in the marking
    /// walk, 1 step a variable of the binder, plus `generalize` and the
    /// lowering (1 step a node each) and one `Extras::univar` a bound
    /// variable; no allocation beyond the growth of the pools.
    fn leave_poly(&mut self, base: usize, count: usize, loc: u32) -> Result<Ty, Refusal> {
        let body = self.st.values[base];
        let vars = &mut self.st.vars;
        let first = vars.univars.len() - count;
        for univar in &vars.univars[first..] {
            vars.univar_heads[univar.name.0 as usize] = univar.loc;
        }
        self.c.g.end_def();
        self.c.generalize(body);
        let generation = self.c.fresh_marks();
        self.c.g.work.clear();
        self.c.g.work.push(body);
        while let Some(ty) = self.c.g.work.pop() {
            let ty = self.c.g.repr(ty);
            if self.c.marks[ty.0 as usize] == generation {
                continue;
            }
            #[cfg(test)]
            super::super::steps::tick();
            self.c.marks[ty.0 as usize] = generation;
            let reached = self.c.g.nodes[ty.0 as usize];
            self.c.g.children(reached, false);
        }
        let b = self.c.g.lists.len() as u32;
        self.c.g.lists.push(body);
        let mut bound = 0;
        for row in first..self.st.vars.univars.len() {
            #[cfg(test)]
            super::super::steps::tick();
            let var = self.proxy(self.st.vars.univars[row].ty);
            if self.c.marks[var.0 as usize] != generation {
                continue;
            }
            let found = self.c.g.nodes[var.0 as usize];
            if found.tag() != VAR || found.level != GENERIC {
                return Err(refused(ErrorKind::CannotQuantify, loc));
            }
            let a = self.c.extras.univar(found.a);
            self.c.g.write(
                var,
                Node {
                    head: TUPLE | EXTENDED,
                    level: GENERIC,
                    a,
                    b: 0,
                },
            );
            self.c.g.lists.push(var);
            bound += 1;
        }
        self.st.vars.univars.truncate(first);
        let a = self.c.extras.descriptors.len() as u32;
        self.c.extras.descriptors.push(ExtraDescriptor::Poly);
        let poly = self.c.g.push(Node {
            head: TUPLE | EXTENDED | (bound + 1) << 8,
            level: GENERIC,
            a,
            b,
        });
        let level = self.c.g.level;
        if self.c.lower(poly, level).is_err() {
            return Err(refused(ErrorKind::TypeMismatch, loc));
        }
        Ok(poly)
    }

    /// The first loop of [`Annot::globalize`] (typetexp.ml:707-726). The rows are sorted in place by
    /// their names' bytes when there are two or more (`Tbl.iter`;
    /// CHECKER_REWRITE 10.2, decision 8; `sort_unstable_by` allocates
    /// nothing, and no two rows have one name). A row in that
    /// order: a new global variable unified with the row's node inside
    /// one speculation, kept on success and restored on failure
    /// (`Declined::PolyType`, 10.12 decision 16); then the declared
    /// variable of the name, or under `fixed` with the node still a
    /// variable `Refusal::Error` (721-722), or a second new global variable
    /// entered as declared (723-725). [`Annot::force`] is the second loop.
    /// Cost: the sort, 1 step a row, two nodes and one unification each.
    fn globalize_rows(&mut self, fixed: bool) -> Result<(), Refusal> {
        if self.st.vars.used.len() > 1 {
            let names = &self.scopes.names;
            self.st.vars.used.sort_unstable_by(|left, right| {
                names
                    .text(left.name)
                    .as_bytes()
                    .cmp(names.text(right.name).as_bytes())
            });
        }
        let global = self.st.vars.global_level;
        for row in 0..self.st.vars.used.len() {
            #[cfg(test)]
            super::super::steps::tick();
            let used = self.st.vars.used[row];
            // 709-717: `unify env v ty` under a snapshot.
            let var = self.var_at(NONE, global);
            let token = self.c.g.speculate();
            if self.c.unify(var, used.ty).is_err() {
                self.c.restore(token);
                return Err(Refusal::Declined(Declined::PolyType));
            }
            self.c.g.keep(token);
            if self.declared(used.name).0 != NONE {
                continue;
            }
            let repr = self.c.g.repr(used.ty);
            if fixed && self.c.g.nodes[repr.0 as usize].tag() == VAR {
                return Err(refused(ErrorKind::UnboundTypeVariable, used.loc));
            }
            let declared = self.var_at(NONE, global);
            self.add_declared(used.name, declared, used.loc);
        }
        Ok(())
    }

    /// One loop of [`Annot::unify_params`]: `instance_list` of the
    /// `arity` declared parameters from `start` (compiler/ml/ctype.ml:
    /// 891-894: ONE copy session, `Graph::copy_begin`, a
    /// `Graph::copy_ref` a parameter, `Graph::copy_drain`, then the pass
    /// `Checker::copy` runs after its own session), the instances pushed
    /// on [`AnnotState::values`]; then `Checker::unify_var` of each
    /// instance with the argument at `args + i` of the value stack, a
    /// clash is the [`Misfit`] of that one. The caller takes the instances off. Cost: 1
    /// step a generic node copied, 1 step a parameter, and the
    /// unifications; no allocation beyond the growth of the pools.
    fn unify_instances(&mut self, start: u32, arity: u32, args: u32) -> Result<(), Misfit> {
        let mark = self.st.values.len();
        self.copy_params(start, arity);
        for at in 0..arity as usize {
            #[cfg(test)]
            super::super::steps::tick();
            let param = self.st.values[mark + at];
            let arg = self.st.values[args as usize + at];
            self.c
                .unify_var(param, arg)
                .map_err(|_clash| Misfit(at as u32))?;
        }
        Ok(())
    }

    /// The `arity` declared parameters from `start` of
    /// [`AnnotState::declared`], copied in one session and pushed on
    /// [`AnnotState::values`]. 1 step a generic node copied.
    fn copy_params(&mut self, start: u32, arity: u32) {
        let first = self.c.g.nodes.len();
        self.c.g.copy_begin();
        for at in start..start + arity {
            let param = self.st.declared.nodes[at as usize];
            let copy = self.c.g.copy_ref(param);
            self.st.values.push(copy);
        }
        self.c.g.copy_drain();
        self.copied(first);
    }

    /// The pass `Checker::copy` runs after `Graph::copy` (expand.rs), over the
    /// nodes a copy session made from `first` on. O(1) when no name is
    /// memorized and no type has a descriptor, else 1 step a node made.
    pub(crate) fn copied(&mut self, first: usize) {
        let cells = !self.c.extras.descriptors.is_empty();
        if self.c.memo.live != 0 || cells {
            self.c.extras.copying = true;
            self.c.link_memorized(first, NONE, cells);
            self.c.extras.copying = false;
        }
    }

    /// An instance of the declared parameters of a type without
    /// `expand::PLAIN_PARAMS`, on [`AnnotState::values`].
    /// The cost of [`Annot::copy_params`]. (R5a-8)
    pub fn instance_params(&mut self, type_index: u32) {
        let arity = u32::from(self.c.types.info(type_index).arity);
        self.copy_params(self.st.declared.of[type_index as usize], arity);
    }

    /// `instance env ty` of a variable's node (compiler/ml/ctype.ml:
    /// 879-887): a generic node is copied with `Checker::copy`, any
    /// other is itself (`copy`, 744-797). The variable arm and the alias
    /// arm share it. O(1) plus the representative's links, and the copy
    /// of a generic node.
    fn instance(&mut self, ty: Ty) -> Ty {
        let repr = self.c.g.repr(ty);
        if self.c.g.nodes[repr.0 as usize].level == GENERIC {
            self.c.copy(ty)
        } else {
            ty
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<CoreTypeRow>(), 8);
        assert_eq!(std::mem::size_of::<UsedVar>(), 12);
        assert_eq!(std::mem::size_of::<Refusal>(), 12);
        assert_eq!(std::mem::size_of::<Annot<'_>>(), 48);
        assert_eq!(std::mem::size_of::<Frame>(), 16);
        assert_eq!(std::mem::size_of::<Policy>(), 1);
        // Passed by `&mut self`; the value a call passes down is the node
        // and the policy, 5 bytes.
        assert!(std::mem::size_of::<(CoreTypeIdx, Policy)>() <= 16);
    }

    /// The loop of `TypeVars::drop_univars`, which the way out of
    /// `Annot::transl_type` on `Err` runs: 1 step a
    /// universal variable of the open binders, n of them at 1,000 and at
    /// 10,000.
    #[test]
    fn ten_thousand_universal_variables_dropped() {
        let steps_at = |n: u32| {
            let mut vars = TypeVars::default();
            vars.univar_heads.resize(n as usize, NONE);
            for at in 0..n {
                vars.univar_heads[at as usize] = at;
                vars.univars.push(UsedVar {
                    name: Name(at),
                    ty: Ty(at),
                    loc: NONE,
                });
            }
            let steps = crate::tc::steps::scope(|| vars.drop_univars());
            assert!(vars.univars.is_empty());
            assert!(vars.univar_heads.iter().all(|&head| head == NONE));
            steps
        };
        let (small, large) = (steps_at(1_000), steps_at(10_000));
        assert!(small >= 1_000, "{small} steps at 1,000");
        assert!(large <= 11 * small, "{small} at 1,000, {large} at 10,000");
        assert!(large <= 10_000 + 100, "{large} steps at 10,000");
    }
}
